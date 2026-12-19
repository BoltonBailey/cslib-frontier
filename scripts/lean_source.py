"""Offset-preserving Lean source helpers for source-only checks.

These readers use the repository's command layout. Only Lean can determine the full set
of elaborated names, including generated certificates and projection rules.
"""

from __future__ import annotations

import re

# Lean's identifiers (`Lean.isIdFirst`, `Lean.isIdRest`), with `«…»` escapes; dot-separated.
ID_FIRST = ("A-Za-z_α-κμ-ωΑ-ΟΡ-΢Τ-Ω"
             "ϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f")
ID_REST = ID_FIRST + "0-9'!?₀-₉ₐ-ₜᵢ-ᵪⱼ"
_COMPONENT = f"(?:[{ID_FIRST}][{ID_REST}]*|«[^»\n]*»)"
NAME = re.compile(rf"{_COMPONENT}(?:\.{_COMPONENT})*")

# Lean.Parser.charLitFnAux/quotedCharCoreFn: one character, or a supported escape.
# Apostrophes inside identifiers are primes, not the start of character literals.
CHAR_LITERAL = re.compile(r"(?<![\w'!?])'(?:\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'")
MODIFIERS = r"(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*"

NORMAL_SPECIAL = re.compile(r"--|/-|['\"]|(?<![\w'!?.])r#*\"")
COMMENT_SPECIAL = re.compile(r"/-|-/")
STRING_SPECIAL = re.compile(r'[\\"]')
COMMENT_RE = re.compile(r"/-|--")
# Interpolation is parser syntax. Recognize the project's term, trace and error
# forms, leaving ordinary literals alone even if their contents look like terms.
INTERPOLATION_PREFIX = re.compile(
    r"(?<![\w'!?.])(?:[smf]!|dbg_trace|trace\[[^\[\]]+\]|"
    r"throwError(?:At\s+(?:\([^()]*\)|\S+))?)\s*\Z"
)
INTERPOLATED_SPECIAL = re.compile(r'[\\"{]')
TERM_SPECIAL = re.compile(NORMAL_SPECIAL.pattern + r"|[{}]")


def masks(text: str, *, interpolate: bool = False) -> tuple[str, str]:
    """Preserve offsets and newlines while masking nested comments, then string, raw-string
    and character literals. With interpolate=True, leave executable terms in s!"{…}"
    and related strings visible to syntax checks."""
    code, syntax = list(text), list(text)
    size = len(text)

    def blank(target: list[str], start: int, end: int) -> None:
        for j in range(start, end):
            if text[j] != "\n":
                target[j] = " "

    depth, quoted, i = 0, False, 0
    interpolated = False
    prefix_start = 0
    holes: list[int] = []  # Unclosed braces per nested interpolation.
    while i < size:
        if depth:
            match = COMMENT_SPECIAL.search(text, i)
            if not match:
                break
            blank(code, i, match.end())
            blank(syntax, i, match.end())
            depth += 1 if match[0] == "/-" else -1
            i = match.end()
        elif quoted:
            match = (INTERPOLATED_SPECIAL if interpolated else STRING_SPECIAL).search(text, i)
            if not match:
                break
            j = match.start()
            blank(syntax, i, j)
            if text[j] == "\\" and j + 1 < size:
                blank(syntax, j, j + 2)  # Keeps the newline of a string gap.
                i = j + 2
            elif text[j] == "{":
                # Lean escapes a literal brace with \{. In {{…}}, the term starts with {.
                holes.append(1)
                quoted, i = False, j + 1
            else:
                syntax[j], quoted, i = " ", text[j] != '"', j + 1
        else:
            match = (TERM_SPECIAL if holes else NORMAL_SPECIAL).search(text, i)
            if not match:
                break
            j = match.start()
            if match[0] == "--":
                end = text.find("\n", j)
                end = size if end < 0 else end
                code[j:end] = syntax[j:end] = [" "] * (end - j)
                i = end
            elif match[0] == "/-":
                code[j:j + 2] = syntax[j:j + 2] = [" ", " "]
                depth, i = 1, j + 2
            elif match[0] == "'":
                literal = CHAR_LITERAL.match(text, j)
                if literal:
                    blank(syntax, j, literal.end())
                i = literal.end() if literal else j + 1
            elif match[0] in "{}":
                holes[-1] += 1 if match[0] == "{" else -1
                if not holes[-1]:
                    holes.pop()
                    quoted = interpolated = True
                i = j + 1
            elif match[0] != '"':
                # A raw string `r#"…"#` ends at the first quote followed by as many hashes.
                close = '"' + match[0][1:-1]
                end = text.find(close, match.end())
                if end < 0:
                    raise ValueError("Unterminated comment or string")
                blank(syntax, j, end + len(close))
                i = end + len(close)
            else:
                if interpolate:
                    # Comments and whitespace can separate the prefix from its quote.
                    # Only inspect the span since the previous quote, once.
                    interpolated = INTERPOLATION_PREFIX.search("".join(code[prefix_start:j])) is not None
                    prefix_start = j + 1
                syntax[j], quoted, i = " ", True, j + 1
    if depth or quoted or holes:
        raise ValueError("Unterminated comment or string")
    return "".join(code), "".join(syntax)


def comment_spans(text: str, code: str | None = None) -> list[tuple[int, int]]:
    """Locate whole comments using the shared lexer to exclude comment-like literals."""
    code = masks(text)[0] if code is None else code
    spans = []
    end = 0
    for match in COMMENT_RE.finditer(text):
        start = match.start()
        if start < end or code[start] != " ":
            continue
        if match[0] == "--":
            end = text.find("\n", start)
            end = len(text) if end < 0 else end
        else:
            depth = 1
            end = len(text)
            for delimiter in COMMENT_SPECIAL.finditer(text, match.end()):
                depth += 1 if delimiter[0] == "/-" else -1
                if depth == 0:
                    end = delimiter.end()
                    break
        spans.append((start, end))
    return spans


# One tuple of predictable suffixes per explicitly supplied name. The namespace
# ratchet needs only these name arguments, while PR text can cite generated companions.
CODEC_COMMANDS = {
    "enc_structure": (("", "Fields", "_apply"),),
    "word_enc_structure": (("", "Fields", "_apply", "_fits"),),
    "enc_inductive": (("", "Payload", "_apply", "_toSum", "_elim"),),
    "dec_structure": (("", "Fields", "_apply"), ("",)),
    "dec_inductive": (("", "Payload", "_apply", "_toSum", "_toSum_symm", "_elim"), ("",), ("",)),
    "port_equiv": (("",),),
}
CODEC_HEAD = "|".join(CODEC_COMMANDS)
COMMAND = re.compile(
    r"^(?:@\[|#|" + MODIFIERS
    + r"(?:theorem|lemma|def|abbrev|opaque|axiom|constant|instance|structure|class|inductive|"
    r"example|namespace|section|end|open|universe|variable|include|omit|attribute|set_option|"
    r"unseal|seal|syntax|macro|macro_rules|elab|elab_rules|notation|infixl|infixr|infix|prefix|"
    r"postfix|initialize|builtin_initialize|mutual|export|alias|irreducible_def|add_decl_doc|"
    rf"(?:{CODEC_HEAD})(?=\s|$)|run_cmd|deriving\s+instance)\b)", re.M
)
# `open Foo in`, `set_option … in` and `#guard_msgs in` prefix the command that follows.
COMMAND_PREFIX = re.compile(r"(?<![\w'.!?])in\Z")
PREFIX_CMD = re.compile(
    r"^(?:open(?:[ \t]+scoped)?|set_option|attribute|universe|variable|include|omit)(?![\w'!?])")
IN_OR_BRACKET = re.compile(r"[([{⟨⦃)\]}⟩⦄]|(?<![\w'!?«.`])in(?![\w'!?»])")


def codec_names(kind: str, rest: str, lines: list[str], line_no: int) -> list[str]:
    """Read a custom command's explicit names, looking past line breaks in masked source."""
    names = []
    rest = rest.lstrip()
    for _ in CODEC_COMMANDS[kind]:
        while not rest and line_no < len(lines):
            rest = lines[line_no].strip()
            line_no += 1
            if COMMAND.match(rest):
                return names
        match = NAME.match(rest)
        if not match or match[0] in {"_", "where"}:
            break
        names.append(match[0])
        rest = rest[match.end():].lstrip()
    return names


def split_scope_name(name: str) -> list[str]:
    """Split a dotted Lean scope name on `.` outside `«…»` guillemet escapes."""
    parts: list[str] = []
    start, in_guillemet = 0, False
    for idx, ch in enumerate(name):
        if ch == "«":
            in_guillemet = True
        elif ch == "»":
            in_guillemet = False
        elif ch == "." and not in_guillemet:
            parts.append(name[start:idx])
            start = idx + 1
    parts.append(name[start:])
    return [p for p in parts if p]


def find_top_level_in(s: str) -> tuple[int, int] | None:
    """Find the first standalone `in` keyword in `s` outside `()`, `[]`, `{}`, `⟨⟩`, `⦃⦄`."""
    depth = 0
    for m in IN_OR_BRACKET.finditer(s):
        tok = m.group(0)
        if tok in "([{⟨⦃":
            depth += 1
        elif tok in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            return m.start(), m.end()
    return None


def strip_in_prefixes(line: str) -> str:
    """Strip same-line command prefixes, ignoring `in` inside brackets."""
    rest = line.lstrip()
    while PREFIX_CMD.match(rest) and (span := find_top_level_in(rest)):
        rest = rest[span[1]:].lstrip()
    return rest


def command_starts(syntax: str) -> list[int]:
    """Return the offsets of the top-level commands in masked source (see `masks`).

    A command begins at column 0 with a `COMMAND` keyword or attribute. Its attribute and
    modifier prefixes, and `… in` prefix commands, belong to the command they precede. Blank
    lines are not boundaries, and masked docstrings and comments never contain one.
    """
    starts, header_end = [], -1
    for match in COMMAND.finditer(syntax):
        start = match.start()
        if start <= header_end:
            continue
        header_end = start
        while syntax.startswith("@[", header_end):
            depth, header_end = 1, header_end + 2
            while header_end < len(syntax) and depth:
                depth += (syntax[header_end] == "[") - (syntax[header_end] == "]")
                header_end += 1
            while header_end < len(syntax) and syntax[header_end].isspace():
                header_end += 1
        if not starts:
            starts.append(start)
            continue
        prev = starts[-1]
        k = start
        while k > prev and syntax[k - 1].isspace():
            k -= 1
        if not COMMAND_PREFIX.search(syntax[max(prev, k - 4):k]):
            starts.append(start)
    return starts
