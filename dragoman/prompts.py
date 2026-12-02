"""Prompt templates and content hashes."""

import hashlib
import os

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROMPTS_DIR = os.path.join(REPO_ROOT, "prompts")
PROMPT_FILES = ("informalize.txt", "reformalize.txt", "account_repair.txt")


def load_templates(prompts_dir=None):
    base = prompts_dir or PROMPTS_DIR
    out = {}
    for name in PROMPT_FILES:
        stem = os.path.splitext(name)[0]
        with open(os.path.join(base, name), encoding="utf-8") as f:
            out[stem] = f.read()
    return out


def template_hashes(prompts_dir=None):
    base = prompts_dir or PROMPTS_DIR
    out = {}
    for name in PROMPT_FILES:
        stem = os.path.splitext(name)[0]
        raw = open(os.path.join(base, name), "rb").read()
        out[stem] = hashlib.sha256(raw).hexdigest()
    return out


def prompt_version(prompts_dir=None):
    hashes = template_hashes(prompts_dir)
    h = hashlib.sha256()
    for k in sorted(hashes):
        h.update(f"{k}:{hashes[k]}\n".encode("utf-8"))
    return h.hexdigest()[:16]
