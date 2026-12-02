"""Stage 0 (account gate) and stages 6 and 7 (S4, S5) of the grader.

Tokens. The design asks for Lean tokens. This module uses a fixed
approximation of Lean's tokenizer, which is enough to measure copying and
size: an identifier (letters, digits, `_`, `'`, `!`, `?`, subscripts, dots
between parts, or a «quoted» name) is one token, a numeral is one token, and
every other visible character is one token. In an account, a code span
that holds a single name (`Foo.bar`, `@Foo.bar`) counts as one token, as the
design says; any other code span is tokenized like the rest of the text, so
code copied into backticks is still counted. Comments and docstrings are
removed from Lean source before counting.

S4 counts the file's body only: the header (imports) is set by the harness,
and the candidate's header necessarily differs from the original's.
"""

import re
import unicodedata

from .lean_lex import body as lean_body, scrub

IDENT = r"(?:«[^»]*»|[A-Za-z_À-ɏͰ-Ͽᴀ-ᶿἀ-῿℀-⅏𝒜-𝓩𝔄-𝔷𝕜-𝕫][\w'!?À-ɏͰ-Ͽ₀-ₜᵢ-ᵪ]*)"
TOKEN = re.compile(r"%s(?:\.%s)*|\d+(?:\.\d+)?|\S" % (IDENT, IDENT))
# A Markdown code span: a run of backticks, its content, and a closing run of
# the same length, on one line.
CODE_SPAN = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)")
NAME_ONLY = re.compile(r"@?%s(?:\.%s)*" % (IDENT, IDENT))
# Fenced code blocks open with three or more backticks or tildes.
# Fenced code blocks open with three or more backticks or tildes, at the
# start of a line or after any indentation, blockquote or list markers.
FENCE = re.compile(r"(?m)^[ \t>*+\-]*(?:\d+[.)][ \t]*)*[ \t>]*(?:`{3,}|~{3,})")


def lean_tokens(text):
    return TOKEN.findall(scrub(text))


def code_spans(text):
    return list(CODE_SPAN.finditer(text))


def account_tokens(text):
    """Tokens of an English account. A code span holding one name is one
    token; other code spans are tokenized normally."""
    out = []
    pos = 0
    for m in code_spans(text):
        out += TOKEN.findall(text[pos:m.start()])
        inner = m.group(2).strip()
        if NAME_ONLY.fullmatch(inner):
            out.append(inner.lstrip("@"))
        else:
            out += TOKEN.findall(inner)
        pos = m.end()
    out += TOKEN.findall(text[pos:])
    return out


MOD = (1 << 61) - 1
BASE = 1000003


def _common_run_of(a, b, k):
    """Whether some run of k consecutive tokens occurs in both id lists
    (rolling hashes, every hash hit confirmed by comparing the runs)."""
    p = pow(BASE, k, MOD)
    seen = {}
    h = 0
    for i, x in enumerate(a):
        h = (h * BASE + x) % MOD
        if i >= k:
            h = (h - a[i - k] * p) % MOD
        if i >= k - 1:
            seen.setdefault(h, []).append(i - k + 1)
    h = 0
    for j, x in enumerate(b):
        h = (h * BASE + x) % MOD
        if j >= k:
            h = (h - b[j - k] * p) % MOD
        if j >= k - 1 and h in seen:
            t = j - k + 1
            if any(a[s:s + k] == b[t:t + k] for s in seen[h]):
                return True
    return False


def longest_common_run(a, b):
    """Length of the longest run of consecutive tokens that occurs in both
    sequences: binary search on the length, O((n + m) log(min(n, m)))."""
    if not a or not b:
        return 0
    ids = {}
    ia = [ids.setdefault(t, len(ids) + 1) for t in a]
    ib = [ids.setdefault(t, len(ids) + 1) for t in b]
    lo, hi = 0, min(len(ia), len(ib))
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if _common_run_of(ia, ib, mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


# Unicode's Default_Ignorable_Code_Point ranges (DerivedCoreProperties), with
# the Braille blank, which also shows nothing.
IGNORABLE = [(0x00AD, 0x00AD), (0x034F, 0x034F), (0x061C, 0x061C), (0x115F, 0x1160), (0x17B4, 0x17B5),
             (0x180B, 0x180F), (0x200B, 0x200F), (0x202A, 0x202E), (0x2060, 0x206F), (0x2800, 0x2800),
             (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0), (0xFFF0, 0xFFF8),
             (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A), (0xE0000, 0xE0FFF)]


def _invisible(c):
    v = ord(c)
    return unicodedata.category(c) == "Cf" or any(a <= v <= b for a, b in IGNORABLE)


def gate_normal(text, invisible):
    """Text as the gate compares it: NFKC-normalized, with invisible
    characters (zero-width spaces and joiners, soft hyphens, variation
    selectors and the other default-ignorable code points) replaced by
    `invisible`."""
    t = unicodedata.normalize("NFKC", text)
    return "".join(invisible if _invisible(c) else c for c in t)


def account_gate(account, source, limit):
    """Stage 0. Returns a dict with admissible, the reason if not, the
    longest copied run and the backtick share. Invisible characters are read
    both as nothing and as spaces, and the longer copied run counts, so they
    can neither split a run inside a word nor between words."""
    run = 0
    for invisible in ("", " "):
        a, src = gate_normal(account, invisible), gate_normal(source, invisible)
        run = max(run, longest_common_run(account_tokens(a), lean_tokens(src)))
    account = gate_normal(account, "")
    inside = sum(len(m.group(0)) for m in code_spans(account))
    share = round(inside / len(account), 4) if account else 0.0
    reason = None
    if not account_tokens(account):
        reason = "account is empty"
    elif FENCE.search(account):
        reason = "contains a fenced code block"
    elif run > limit:
        reason = "copies a run of %d Lean tokens from the source (limit %d)" % (run, limit)
    return {"admissible": reason is None, "reason": reason, "longest_copied_run": run, "backtick_share": share}


def code_lines(text):
    """Non-blank lines of the body, after comments and docstrings are
    removed."""
    return sum(1 for l in lean_body(text).split("\n") if l.strip())


def body_tokens(text):
    return TOKEN.findall(lean_body(text))


def size_ratios(candidate, original):
    """S4: line ratio and token ratio of the bodies, candidate over original."""
    cl, ol = code_lines(candidate), code_lines(original)
    ct, ot = len(body_tokens(candidate)), len(body_tokens(original))
    return {"line_ratio": round(cl / ol, 4) if ol else None,
            "token_ratio": round(ct / ot, 4) if ot else None,
            "candidate_lines": cl, "original_lines": ol,
            "candidate_tokens": ct, "original_tokens": ot}


def mathlib_imports(text):
    from .lean_lex import header
    imports = header(text)[0]["imports"]
    return sorted(m for m in imports if m == "Mathlib" or m.startswith("Mathlib."))


def import_relation(candidate_imports, original_imports):
    """S5a: same, narrower, wider or different."""
    c, o = set(candidate_imports), set(original_imports)
    if c == o:
        return "same"
    if c < o:
        return "narrower"
    if c > o:
        return "wider"
    return "different"


def jaccard(a, b):
    a, b = set(a), set(b)
    if not a and not b:
        return 1.0
    return round(len(a & b) / len(a | b), 4)
