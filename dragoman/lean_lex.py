"""A small Lean lexer for the grader and the input tools.

scrub() removes comments and docstrings (nested block comments included) and
keeps everything else in place, so that a later scan cannot mistake a comment
for code or code for a comment. It reads tokens by Lean's own rules:
identifiers (with Lean's identifier characters, «quoted» parts and dotted
names), numerals, string literals (with escapes, and with the code inside
`{...}` read as code, as in `s!"..."`), raw strings (r"..." and r#"..."#),
character literals ('a', '\\n', '"', also after a numeral or `!`), and the
`]'` token of `xs[i]'h`. With blank_strings=True the contents of string and
character literals are replaced by spaces, for the admission lint, so that a
word inside a string is never read as a keyword; code inside `{...}` stays.

header() reads a file's header by Lean's grammar: an optional `module`, an
optional `prelude`, then `import` commands, each `[public] [meta] import
[all] Name`, with any line breaks and comments between the words.
"""

import re

CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|[^\n])|[^\\'\n])'")
RAW_OPEN = re.compile(r'r(#*)"')
NUMERAL = re.compile(r"[0-9][0-9a-zA-Z_]*(?:\.[0-9]+(?:[eE][+-]?[0-9]+)?)?")


def _letter_like(c):
    v = ord(c)
    return ((0x3b1 <= v <= 0x3c9 and v != 0x3bb) or (0x391 <= v <= 0x3a9 and v not in (0x3a0, 0x3a3))
            or 0x3ca <= v <= 0x3fb or 0x1f00 <= v <= 0x1ffe or 0x2100 <= v <= 0x214f
            or 0x1d49c <= v <= 0x1d59f or (0xc0 <= v <= 0xff and v not in (0xd7, 0xf7))
            or 0x100 <= v <= 0x17f)


def _subscript(c):
    v = ord(c)
    return 0x2080 <= v <= 0x2089 or 0x2090 <= v <= 0x209c or 0x1d62 <= v <= 0x1d6a or v == 0x2c7c


def id_first(c):
    """Lean's isIdFirst: ASCII letters, `_` and letter-like characters."""
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or _letter_like(c)


def id_rest(c):
    """Lean's isIdRest."""
    return id_first(c) or ("0" <= c <= "9") or c in "'!?" or _subscript(c)


def _identifier_end(text, i):
    """End of the identifier starting at i (parts joined by dots)."""
    n = len(text)
    while True:
        if i < n and text[i] == "«":
            j = text.find("»", i + 1)
            i = n if j < 0 else j + 1
        elif i < n and id_first(text[i]):
            i += 1
            while i < n and id_rest(text[i]):
                i += 1
        else:
            return i
        if i + 1 < n and text[i] == "." and (id_first(text[i + 1]) or text[i + 1] == "«"):
            i += 1
            continue
        return i


def _string_end(text, i, blank, out):
    """Scan the string literal opening at text[i] == '"'. Code inside {...}
    (interpolation) is scanned as code, so a comment or keyword there is
    seen; the rest is copied, or blanked if `blank`."""
    n = len(text)
    out.append('"')
    i += 1
    while i < n and text[i] != '"':
        c = text[i]
        if c == "\\" and i + 1 < n:
            out.append(text[i:i + 2] if not blank else ("  " if text[i + 1] != "\n" else " \n"))
            i += 2
        elif c == "{":
            out.append("{")
            i = _code(text, i + 1, blank, out, stop="}")
            if i < n and text[i] == "}":
                out.append("}")
                i += 1
        else:
            out.append(c if not blank or c == "\n" else " ")
            i += 1
    if i < n:
        out.append('"')
        i += 1
    return i


def _code(text, i, blank, out, stop=None):
    """Scan code from i. With `stop`, return at an unmatched `stop` brace."""
    n = len(text)
    depth = 0
    while i < n:
        c = text[i]
        if stop is not None:
            if c == "{":
                depth += 1
            elif c == "}":
                if depth == 0:
                    return i
                depth -= 1
        if text.startswith("/-", i):
            d = 1
            i += 2
            while i < n and d > 0:
                if text.startswith("/-", i):
                    d += 1
                    i += 2
                elif text.startswith("-/", i):
                    d -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == '"':
            i = _string_end(text, i, blank, out)
        elif c == "r" and RAW_OPEN.match(text, i):
            m = RAW_OPEN.match(text, i)
            close = '"' + m.group(1)
            j = text.find(close, m.end())
            j = n if j < 0 else j + len(close)
            lit = text[i:j]
            if blank:
                pre = m.end() - i
                suf = len(close) if lit.endswith(close) and len(lit) >= pre + len(close) else 0
                lit = lit[:pre] + re.sub(r"[^\n]", " ", lit[pre:len(lit) - suf]) + lit[len(lit) - suf:]
            out.append(lit)
            i = j
        elif c == "«" or id_first(c):
            j = _identifier_end(text, i)
            out.append(text[i:j])
            i = j
        elif "0" <= c <= "9":
            j = NUMERAL.match(text, i).end()
            out.append(text[i:j])
            i = j
        elif c == "]" and text.startswith("]'", i):
            # `xs[i]'h`: the `]'` token, not a character literal.
            out.append("]'")
            i += 2
        elif c == "'" and CHAR_LIT.match(text, i):
            lit = CHAR_LIT.match(text, i).group(0)
            out.append(_blank(lit) if blank else lit)
            i += len(lit)
        else:
            out.append(c)
            i += 1
    return i


def _blank(lit):
    """Keep the delimiters and line breaks, blank the rest."""
    return lit[0] + re.sub(r"[^\n]", " ", lit[1:-1]) + lit[-1] if len(lit) >= 2 else lit


def scrub(text, blank_strings=False):
    out = []
    _code(text, 0, blank_strings, out)
    return "".join(out)


WORD = re.compile(r"«[^»]*»|[^\s]+")
MODIFIERS = ("public", "meta", "private")


def header(text):
    """(info, scrubbed, end): info has 'module', 'prelude' and 'imports'
    (module names in order); scrubbed is scrub(text); end is the offset in
    scrubbed where the body starts."""
    s = scrub(text)
    words = [(m.group(0), m.start(), m.end()) for m in WORD.finditer(s)]
    info = {"module": False, "prelude": False, "imports": []}
    k = 0
    end = 0
    if k < len(words) and words[k][0] == "module":
        info["module"] = True
        end = words[k][2]
        k += 1
    if k < len(words) and words[k][0] == "prelude":
        info["prelude"] = True
        end = words[k][2]
        k += 1
    while k < len(words):
        j = k
        while j < len(words) and words[j][0] in MODIFIERS:
            j += 1
        if j >= len(words) or words[j][0] != "import":
            break
        j += 1
        if j < len(words) and words[j][0] == "all":
            j += 1
        if j >= len(words):
            break
        info["imports"].append(words[j][0])
        end = words[j][2]
        k = j + 1
    return info, s, end


def body(text):
    """The scrubbed text after the header."""
    _, s, end = header(text)
    return s[end:]
