"""Streaming transports and a crash-durable, per-call Gate 1 ledger."""

from contextlib import contextmanager
from decimal import Decimal
from email.utils import parsedate_to_datetime
import hashlib
import http.client
import json
import math
import os
from pathlib import Path
import random
import re
import tempfile
import time
from urllib.parse import urlsplit

OUTPUT_CAP = 128000
MILLION = Decimal(10) ** 6
NATIVE = {"openai": "https://api.openai.com/v1/responses",
          "anthropic": "https://api.anthropic.com/v1/messages",
          "openrouter": "https://openrouter.ai/api/v1/chat/completions"}


def money(value):
    n = Decimal(str(value))
    if not n.is_finite() or n < 0:
        raise ValueError("expected a finite nonnegative price or cap")
    return n


def count(value):
    if type(value) is not int or value < 0:
        raise ValueError("invalid or missing token count")
    return value


def digest(data):
    return hashlib.sha256(data).hexdigest()


def output_cap(cfg):
    cap = count(cfg.get("max_output_tokens", OUTPUT_CAP))
    if not 1 <= cap <= OUTPUT_CAP:
        raise ValueError(f"max_output_tokens must be in 1..{OUTPUT_CAP}")
    return cap


def request_spec(model, cfg, messages, key):
    api = cfg["api"]
    api_model = cfg.get("model", model)
    for ident in (model, api_model):
        if not re.fullmatch(r"[\w./:-]+", ident) or ".." in ident:
            raise ValueError("invalid model ID")
    family = api_model.lower().split("/")[-1]
    for pattern, vendor in ((r"^(gpt-(?!oss-)|chatgpt-|o[134]($|-))", "openai"), (r"^claude-", "anthropic"),
                            (r"^gemini-", "gemini")):
        if re.match(pattern, family) and api != vendor:
            raise ValueError(f"{api_model} requires its native {vendor} API")
    max_out = output_cap(cfg)
    headers = {"Accept": "text/event-stream", "Content-Type": "application/json"}
    if api == "openai":
        effort = cfg.get("reasoning_effort", "xhigh")
        url = NATIVE[api]
        headers["Authorization"] = "Bearer " + key
        body = {"model": api_model, "input": messages, "max_output_tokens": max_out, "stream": True,
                "reasoning": {"effort": effort, "summary": "auto"}}
    elif api == "gemini":
        level = cfg.get("thinking_level", "HIGH")
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{api_model}:streamGenerateContent?alt=sse"
        headers["x-goog-api-key"] = key
        body = {"contents": [{"role": "model" if m["role"] == "assistant" else "user",
                              "parts": [{"text": m["content"]}]} for m in messages],
                "generationConfig": {"maxOutputTokens": max_out, "thinkingConfig": {"thinkingLevel": level}}}
    elif api == "anthropic":
        effort = cfg.get("effort") or os.environ.get("ANTHROPIC_EFFORT", "high")
        if effort not in ("low", "medium", "high", "xhigh", "max"):
            raise ValueError("invalid ANTHROPIC_EFFORT")
        url = NATIVE[api]
        headers.update({"x-api-key": key, "anthropic-version": "2023-06-01"})
        body = {"model": api_model, "messages": messages, "stream": True, "max_tokens": max_out,
                "thinking": {"type": "adaptive"}, "output_config": {"effort": effort}}
    else:
        url = cfg["endpoint"] if api == "openai-compatible" else NATIVE[api]
        if api == "openai-compatible":
            endpoint = urlsplit(url)
            if endpoint.username or endpoint.password or endpoint.query or endpoint.fragment:
                raise ValueError("put endpoint credentials in key_env")
        headers["Authorization"] = "Bearer " + key
        body = {"model": api_model, "messages": messages, "stream": True, "stream_options": {"include_usage": True}}
        if api == "openrouter":
            if api_model.startswith("openrouter/"):
                raise ValueError("select a specific open-weight model")
            if not cfg.get("providers"):
                raise ValueError("OpenRouter requires pinned providers")
            effort = cfg.get("reasoning_effort", "xhigh")
            body.update(max_tokens=max_out, reasoning={"effort": effort},
                        provider={"order": cfg["providers"], "allow_fallbacks": False, "require_parameters": True,
                                  "max_price": {"prompt": float(money(cfg["input_usd_per_million"])),
                                                "completion": float(money(cfg["output_usd_per_million"])),
                                                "request": 0}})
        else:
            body.update(max_tokens=max_out)
            if cfg.get("reasoning_effort", "xhigh") is not None:
                body["reasoning_effort"] = cfg.get("reasoning_effort", "xhigh")
    return url, headers, body


TRANSIENT_HTTP = {408, 409, 425, 429, 500, 502, 503, 504, 529}
TRANSIENT_CODES = {"server_error", "internal_server_error", "api_error", "overloaded_error",
                   "rate_limit_error", "rate_limit_exceeded", "resource_exhausted", "unavailable",
                   "deadline_exceeded", "internal", "service_tier_capacity_exceeded",
                   "upstream_error", "timeout", "1300", "3505"}
PERMANENT_CODES = {"invalid_request_error", "authentication_error", "permission_error",
                   "invalid_api_key", "insufficient_quota", "invalid_argument", "unauthenticated",
                   "billing_hard_limit_reached", "billing_not_active", "account_deactivated",
                   "permission_denied", "not_found_error", "model_not_found", "context_length_exceeded"}


class RequestFailure(ValueError):
    """Transport outcome with an explicit billing boundary."""

    def __init__(self, message, *, accepted, retryable, retry_after=0):
        super().__init__(message)
        self.accepted = accepted
        self.retryable = retryable
        self.retry_after = retry_after


def error_kind(error):
    """Return a safe diagnostic and retry decision without echoing provider text."""
    if not isinstance(error, dict):
        return "unspecified", True
    typed = False
    for key in ("code", "status", "type"):
        value = error.get(key)
        if isinstance(value, int) and str(value) in TRANSIENT_CODES:
            return str(value), True
        if isinstance(value, str):
            value = value.lower()
            if value in TRANSIENT_CODES or value in PERMANENT_CODES:
                return value, value in TRANSIENT_CODES
            if value.isascii() and value.isdigit() and len(value) == 3:
                value = int(value)
            elif value not in ("", "error"):
                typed = True
        if isinstance(value, int) and 400 <= value <= 599:
            return str(value), value in TRANSIENT_HTTP
    return "unspecified", not typed


def retry_after_seconds(header):
    if not header:
        return 0
    try:
        if re.fullmatch(r"[0-9]+", header.strip()):
            return float(header)
        when = parsedate_to_datetime(header)
        if when.tzinfo is not None:
            return max(0, when.timestamp() - time.time())
    except (ValueError, TypeError, OverflowError, OSError):
        pass
    return 0


def sse_events(lines):
    """Yield the event name and joined data for each complete SSE frame."""
    data = []
    event_name = ""
    for raw in lines:
        if not raw.endswith((b"\n", b"\r")):
            raise RequestFailure("incomplete SSE event", accepted=True, retryable=True)
        line = raw.decode("utf-8").rstrip("\r\n")
        if line == "":
            if data:
                yield event_name, "\n".join(data)
                data.clear()
            event_name = ""
        elif line.startswith("event:"):
            event_name = line[6:].strip()
        elif line.startswith("data:"):
            data.append(line[5:].removeprefix(" "))
    if data:
        raise RequestFailure("incomplete SSE event", accepted=True, retryable=True)


def decode_stream(api, lines):
    content, reasoning, usage = [], [], {}
    model = generation = provider = finish = None
    complete = False
    for name, data in sse_events(lines):
        if data == "[DONE]" and api in ("openai-compatible", "openrouter"):
            complete = True
            break
        event = json.loads(data)
        if name == "error" or "error" in event or event.get("type") in ("error", "response.failed"):
            details = event.get("response", event)
            code, retryable = error_kind(details.get("error", details))
            raise RequestFailure(f"SSE error ({code})", accepted=True, retryable=(code == "unspecified" or retryable))
        if api == "openai":
            kind = event["type"]
            if kind in ("response.output_text.delta", "response.refusal.delta"):
                content.append(event["delta"])
            elif kind == "response.reasoning_summary_text.delta":
                reasoning.append(event["delta"])
            elif kind in ("response.completed", "response.incomplete"):
                response = event["response"]
                model, generation = response["model"], response["id"]
                usage = response["usage"]
                finish = (response.get("incomplete_details") or {}).get("reason") or response["status"]
                complete = True
                break
        elif api == "anthropic":
            chunk = event.get("message", {})
            model, generation = chunk.get("model", model), chunk.get("id", generation)
            usage.update(chunk.get("usage", {}))
            if event["type"] == "message_delta":
                count(event["usage"]["output_tokens"])
                usage.update(event["usage"])
            delta = event.get("delta", {})
            content.append(delta.get("text", ""))
            reasoning.append(delta.get("thinking", ""))
            finish = delta.get("stop_reason", finish)
            if event["type"] == "message_stop":
                complete = True
                break
        elif api == "gemini":
            model, generation = event.get("modelVersion", model), event.get("responseId", generation)
            usage.update(event.get("usageMetadata", {}))
            for candidate in event.get("candidates", []):
                for part in candidate.get("content", {}).get("parts", []):
                    (reasoning if part.get("thought") else content).append(part.get("text", ""))
                finish = candidate.get("finishReason", finish)
            complete = finish is not None
        else:
            model, generation = event.get("model", model), event.get("id", generation)
            provider = event.get("provider", provider)
            usage.update(event.get("usage") or {})
            for choice in event.get("choices", []):
                delta = choice["delta"]
                raw_c = delta.get("content")
                if isinstance(raw_c, list):
                    for block in raw_c:
                        if not isinstance(block, dict):
                            raise ValueError("invalid content block")
                        btype = block.get("type")
                        if btype == "thinking":
                            for part in block.get("thinking") or []:
                                if not isinstance(part, dict):
                                    raise ValueError("invalid thinking part")
                                reasoning.append(part.get("text") or "")
                        elif btype == "text":
                            content.append(block.get("text") or "")
                        else:
                            raise ValueError("unsupported content block")
                else:
                    content.append(raw_c or "")
                reasoning.append(delta.get("reasoning_content") or delta.get("reasoning") or "")
                finish = choice.get("finish_reason") or finish
    if not complete or not finish:
        raise RequestFailure("generation stream ended before completion", accepted=True, retryable=True)
    return {"content": "".join(content), "reasoning": "".join(reasoning), "usage": usage,
            "served_by": provider or api, "served_model": model, "generation_id": generation, "finish_reason": finish}


def stream_request(api, url, headers, body):
    accepted = False
    conn = None
    try:
        target = urlsplit(url)
        if target.scheme == "https":
            transport = http.client.HTTPSConnection
        elif target.scheme == "http" and api == "openai-compatible" and target.hostname in ("localhost", "::1", "127.0.0.1"):
            transport = http.client.HTTPConnection
        else:
            raise RequestFailure("endpoint requires HTTPS or a loopback compatible server",
                                 accepted=False, retryable=False)
        conn = transport(target.hostname, target.port, timeout=600)
        conn.request("POST", target.path + ("?" + target.query if target.query else ""),
                     json.dumps(body).encode(), headers)
        with conn.getresponse() as response:
            if response.status != 200 or response.headers.get_content_type() != "text/event-stream":
                status = response.status
                code, code_retryable = "unspecified", True
                try:
                    payload = json.loads(response.read(8192))
                    if isinstance(payload, dict):
                        code, code_retryable = error_kind(payload.get("error", payload))
                except (ValueError, OSError, http.client.HTTPException):
                    pass  # The HTTP status still governs a truncated or non-JSON error body.
                retryable = status in TRANSIENT_HTTP and (code == "unspecified" or code_retryable)
                delay = 0
                if retryable and status in (429, 503, 529):
                    delay = (retry_after_seconds(response.getheader("Retry-After"))
                             or retry_after_seconds(response.getheader("x-ratelimit-reset"))
                             or retry_after_seconds(response.getheader("ratelimitbysize-reset")))
                raise RequestFailure(f"expected an SSE response, got HTTP {status} ({code})",
                                     accepted=False, retryable=retryable, retry_after=delay)
            accepted = True
            return decode_stream(api, response)
    except RequestFailure:
        raise
    except (http.client.InvalidURL, ValueError, KeyError, TypeError, AttributeError):
        raise RequestFailure("invalid generation request or response schema", accepted=accepted, retryable=False) from None
    except (OSError, http.client.HTTPException) as exc:
        raise RequestFailure(type(exc).__name__, accepted=accepted, retryable=True) from None
    finally:
        if conn is not None:
            conn.close()


def charge(api, cfg, usage):
    if api == "openrouter":
        return money(usage["cost"])
    if api == "openai":
        cached = count((usage.get("input_tokens_details") or {}).get("cached_tokens", 0))
        incoming, outgoing = count(usage["input_tokens"]) - cached, count(usage["output_tokens"])
    elif api == "anthropic":
        incoming, outgoing = count(usage["input_tokens"]), count(usage["output_tokens"])
        cached = count(usage.get("cache_read_input_tokens", 0))
        if usage.get("cache_creation_input_tokens"):
            raise ValueError("unexpected cache write charge")
    elif api == "gemini":
        incoming, outgoing = count(usage["promptTokenCount"]), count(usage["totalTokenCount"]) - count(usage["promptTokenCount"])
        cached = count(usage.get("cachedContentTokenCount", 0))
        incoming -= cached
    else:
        incoming, outgoing = count(usage["prompt_tokens"]), count(usage["completion_tokens"])
        cached = count((usage.get("prompt_tokens_details") or {}).get("cached_tokens", 0))
        incoming -= cached
    total = count(incoming) * money(cfg["input_usd_per_million"]) + count(outgoing) * money(cfg["output_usd_per_million"])
    if cached:
        total += cached * money(cfg["cached_input_usd_per_million"])
    return total / MILLION


def durable_write(path, record):
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(record, f, ensure_ascii=False, allow_nan=False)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.chmod(tmp, 0o644)
        os.replace(tmp, path)
        if os.name == "posix":
            fd = os.open(path.parent, os.O_RDONLY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)
    finally:
        tmp.unlink(missing_ok=True)


@contextmanager
def ledger_lock(folder):
    with (folder / ".lock").open("a+b") as f:
        if os.name == "posix":
            import fcntl
            fcntl.flock(f, fcntl.LOCK_EX)
        else:
            import msvcrt
            f.seek(0)
            msvcrt.locking(f.fileno(), msvcrt.LK_LOCK, 1)
        yield


class Client:
    def __init__(self, models, cap, ledger, template_hashes, *, max_attempts=5, base_delay=1.0,
                 max_delay=60.0, sleep=time.sleep, rng=random.uniform, provider_caps=None, credentials=None):
        if type(max_attempts) is not int or max_attempts < 1:
            raise ValueError("max_attempts must be a positive integer")
        if not all(math.isfinite(d) and d >= 0 for d in (base_delay, max_delay)):
            raise ValueError("retry delays must be finite and nonnegative")
        self.max_attempts, self.base_delay, self.max_delay = max_attempts, base_delay, max_delay
        self.sleep, self.rng = sleep, rng
        self.credentials = credentials or {}
        self.provider_caps = {api: money(value) for api, value in (provider_caps or {}).items()}
        self.models, self.cap = models, money(cap)
        self.ledger, self.template_hashes = Path(ledger), template_hashes

    def totals(self, api=None):
        spent = reserved = Decimal(0)
        for path in self.ledger.glob("*.json"):
            row = json.loads(path.read_text(), parse_float=Decimal)
            # Untagged historical charges count against every provider limit.
            if api is not None and row.get("api") not in (None, api):
                continue
            if row.get("state") == "in_flight":
                reserved += money(row["reserved_usd"])
            else:
                reserved += money(row.get("unreconciled_usd", 0))
                spent += money(row["cost_usd"] if "cost_usd" in row else row["usage"]["cost"])
        return spent, reserved

    def _cap_problem(self, api, worst):
        for scope, cap in ((None, self.cap), (api, self.provider_caps.get(api))):
            if cap is not None:
                spent, reserved = self.totals(scope)
                if spent + reserved + worst > cap:
                    return f"{scope or 'run'} cap {cap} exceeded: spent {spent}, reserved {reserved}, next {worst}"
        return None

    def call(self, model, prompt, path):
        path = Path(path)
        if path.parent != self.ledger:
            raise ValueError("call must be in the run ledger")
        messages = prompt if isinstance(prompt, list) else [{"role": "user", "content": prompt}]
        cfg = self.models[model]
        api = cfg["api"]
        key_name = cfg["key_env"]
        key = os.environ.get(key_name) or self.credentials.get(key_name)
        if not key:
            raise ValueError(f"missing credential for {api}")
        url, headers, body = request_spec(model, cfg, messages, key)
        settings = {k: v for k, v in body.items() if k not in ("messages", "contents", "input")}
        identity = {"api": api, "model": model, "request": settings, "endpoint": url,
                    "template_sha256": self.template_hashes,
                    "prompt_sha256": digest(messages[-1]["content"].encode()),
                    "conversation_sha256": digest(json.dumps(messages, ensure_ascii=False).encode())}
        # The provider's full billable input window bounds its tokenizer, role
        # framing and every repair turn. Prices cover the selected context tier.
        input_rate = max(money(cfg["input_usd_per_million"]), money(cfg.get("cached_input_usd_per_million", 0)))
        window = count(cfg["max_input_tokens"])
        if not window:
            raise ValueError("max_input_tokens must be the provider's full input window")
        worst = (window * input_rate + output_cap(cfg) * money(cfg["output_usd_per_million"])) / MILLION
        row = dict(identity, max_input_tokens=window, cap_usd=str(self.cap),
                   pricing={k: v for k, v in cfg.items() if k.endswith("_per_million")},
                   state="in_flight", attempts=1, interrupted_streams=0, unreconciled_usd="0", reserved_usd=str(worst))
        with ledger_lock(self.ledger):
            if path.exists():
                old = json.loads(path.read_text())
                if old.get("state") == "in_flight":
                    raise ValueError(f"{path.name} has an unresolved reservation")
                if any(old.get(k) != v for k, v in identity.items()):
                    raise ValueError(f"{path.name} belongs to different request settings")
                if old.get("state") not in ("failed_pre_stream", "failed_unpriced"):
                    return old
                row["attempts"] += old["attempts"]
                if old.get("state") == "failed_unpriced":
                    prev_int = int(old.get("interrupted_streams", 0))
                    row["interrupted_streams"] = prev_int
                    row["unreconciled_usd"] = str(prev_int * worst)
                    row["reserved_usd"] = str((prev_int + 1) * worst)
            problem = self._cap_problem(api, worst)
            if problem:
                raise ValueError(problem)
            durable_write(path, row)

        start = time.monotonic()
        delay_cap = min(self.base_delay, self.max_delay)
        for attempt in range(1, self.max_attempts + 1):
            try:
                result = stream_request(api, url, headers, body)
                try:
                    actual = charge(api, cfg, result["usage"])
                except (KeyError, ValueError, TypeError, ArithmeticError, AttributeError):
                    raise RequestFailure("invalid final usage", accepted=True, retryable=False) from None
                break
            except RequestFailure as failure:
                self._reserve_retry(path, row, failure, worst, attempt)
                delay = min(self.max_delay, max(failure.retry_after, self.rng(0, delay_cap)))
                self.sleep(delay)
                delay_cap = min(self.max_delay, 2 * delay_cap)
                with ledger_lock(self.ledger):
                    row["attempts"] += 1
                    durable_write(path, row)

        result["usage"]["cost"] = float(actual)
        row.update(result, state="complete", cost_usd=str(actual), reserved_usd="0",
                   seconds=round(time.monotonic() - start, 1))
        with ledger_lock(self.ledger):
            durable_write(path, row)
        if actual > worst:
            raise ValueError("reported charge exceeds configured worst case; verify model pricing")
        return row

    def _reserve_retry(self, path, row, failure, worst, attempt):
        """Settle the failed attempt and hold enough credit for the next connection."""
        retry = failure.retryable and attempt < self.max_attempts
        reason = str(failure)
        with ledger_lock(self.ledger):
            if failure.accepted:
                row["interrupted_streams"] += 1
                row["unreconciled_usd"] = str(row["interrupted_streams"] * worst)
                if retry:
                    problem = self._cap_problem(row["api"], worst)
                    if problem:
                        reason += f"; {problem}"
                        retry = False
                    else:
                        row["reserved_usd"] = str(money(row["reserved_usd"]) + worst)
            if not retry:
                state = "failed_unpriced" if row["interrupted_streams"] else "failed_pre_stream"
                row.update(state=state, cost_usd="0", reserved_usd="0")
            durable_write(path, row)
        if not retry:
            unit = "attempt" if attempt == 1 else "attempts"
            raise ValueError(f"{reason} after {attempt} {unit}") from None
