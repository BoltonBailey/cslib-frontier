#!/usr/bin/env python3
"""Static proof-hygiene and module-template checks for cslib-frontier Lean files.

Checks enforced by default (see AGENTS.md):
1. Every module under CslibFrontier/ has a valid standalone `-- upstream:` line comment.
2. No `sorry`, custom `axiom`, or `native_decide` in CslibFrontier/ or the test library
   (CslibFrontierTests/), and no top-level `opaque` declarations in CslibFrontier/.
   (Lean 4's `admit` tactic macro expands to `sorry` and is rejected at compile time by
   `lake build --wfail` and `CslibFrontierTests/Axioms.lean`.)
3. Every `set_option maxHeartbeats` or `set_option maxRecDepth` has an explanatory comment
   on the same line, within the preceding 3 lines, or (for `set_option ... in`) on the next
   line, where Mathlib's `linter.style.maxHeartbeats` expects it.
4. Docstrings in `CslibFrontier/` contain only root-qualified or external Markdown links
   (`[text](target)`, where external means `http://` or `https://` and anchors start with `#`,
   matching `doc-gen4`'s `extendLink`) and root-qualified slash-containing `.lean` code tokens
   (`CslibFrontier/.../*.lean`, `Cslib/...`, `Mathlib/...`) in inline code spans and fenced Lean code
   blocks. `CslibFrontier/...` targets are checked for file existence on disk; dependency roots
   (`Cslib/`, `Mathlib/`, `Batteries/`) are checked on disk when `.lake/packages` is present locally
   and by root prefix in CI (where `check_hygiene.py` runs before `.lake` is restored) or for
   toolchain roots (`Std/`, `Init/`, `Lean/`). Reference-link definitions (`[label]: target`, with
   an optional single-line title and the destination on the same or next line) use the same
   target check.
   Citation-shaped labels followed by a bare prose word remain citation prose.
   Nested block-container definitions and indented (4-space) code blocks are not scanned;
   `scripts/check_docs.py` in `docs.yml` remains the full HTML backstop.
5. (Default selection or `--check-metadata`.) `references.bib` keys are unique and its entries are sorted by key,
   both compared case-insensitively as BibTeX does, so that PRs adding entries rarely conflict.
6. Every citation key in a docstring is a `references.bib` key. A citation is a bracketed segment
   (`[Key]`, `[Key, Theorem 2]`, `[Key; Other]`, or the reference in `[text][Key]`) that has the
   shape of the repository's keys: letters, a two- to four-digit year or number, and an optional
   letter suffix (`AroraBarak09`, `NISTFIPS203`, `Ilango2020FOCS`), opened at the start of a
   line or after whitespace or punctuation, not after a word character (`xs[i10]`). Code spans,
   fenced code, math, escaped brackets, inline links `[text](target)` and block quotes (`> ...`,
   which quote a source's own citations) are not scanned. Keys without digits are not recognized.

7. (Default selection and explicit paths.) No `set_option maxHeartbeats N` exceeds the 200000
   default unless its file is listed in `scripts/heartbeat_allowlist.txt` with a cap of at least
   `N`, and no `set_option maxRecDepth N` exceeds the 512 default unless its file is listed in
   `scripts/rec_depth_allowlist.txt` with a cap of at least `N` (one `<path> <cap>` entry per
   line, `#` comments allowed). Zero means unlimited in Lean and requires an explicit zero cap;
   finite caps never permit it. Unparsed values fail closed. Inline and multiline settings and
   decimal/hexadecimal numerals are checked. With the default selection, an entry whose file no
   longer needs it (no budget above the default, or a cap above the largest budget) is reported as
   stale, so each allowlist only shrinks as budgets are reduced (#1528).
8. (Default selection or `--check-metadata`.) `ROADMAP.md` and the per-area files under `roadmap/` list
   directions by scope only (CONTRIBUTING.md, Documentation): they have no link reference
   definitions (`[label]: https://…`), since every PR
   appending one to a shared tail block conflicted with the others in the merge queue, so every
   link, including each `[#N]`, is written inline. Each top-level entry has no nested bullets
   and at most `ROADMAP_ENTRY_MAX` characters of Markdown (a link counts as its text), which
   keeps status and progress notes on issues, where the file says they belong.
9. (Default selection or `--check-metadata`.) `AGENTS.md` is at most `AGENTS_MAX_BYTES` bytes
   after `CRLF`→`LF` normalization (matching the committed Git blob across LF and CRLF checkouts),
   since some agent clients load only that much of it; every subtree `CslibFrontier/**/AGENTS.md`
   is at most `SUBTREE_AGENTS_MAX_BYTES` bytes after the same normalization so nested agent contexts
   stay lean.

10. (Heuristic, on by default as in CI; `--no-check-simp` skips it.) Flag non-terminal bare `simp`
   tactics in `-- upstream: candidate` modules under CslibFrontier/.
11. No bare umbrella `import Mathlib` or bare `import Mathlib.Tactic` (#12239) in Lean module
   headers (parsed via `scripts/ci/select_guide.py`, covering `public`/`private`/`meta`/`all`
   import variants, comments, multiline imports, and guillemet-escaped identifiers). With the
   default selection, umbrella imports are checked across all maintained Lean source sets
   (`CslibFrontier`, `CslibFrontierTests`, `CslibFrontierResults`,
   `guide`, `scripts`, `tools`, plus top-level root aggregates) while other hygiene checks keep
   their current scope. Import specific `Mathlib.*` or `Mathlib.Tactic.*` modules instead.

Opt-in checks:
12. (`--max-lines N`) Flag Lean files exceeding N lines (combine with
    `--added-only --base REF --lines-only` to check only line counts on newly added Lean files
    without re-running the other hygiene checks or failing pre-existing files).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
for _dir in (str(_SCRIPTS_DIR / "ci"), str(_SCRIPTS_DIR)):
    if _dir not in sys.path:
        sys.path.insert(0, _dir)
from proof_lengths import (  # noqa: E402
    CHAR_LITERAL,
    COMMAND,
    COMMENT_SPECIAL,
    MODIFIERS,
    NORMAL_SPECIAL,
    STRING_SPECIAL,
    _DeclMatcher,
    masks,
)
from select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402
from upstream import upstream_markers  # noqa: E402
try:
    from ci.select_checks import is_subtree_agents_md  # noqa: E402
except ModuleNotFoundError:
    from scripts.ci.select_checks import is_subtree_agents_md  # noqa: E402

UPSTREAM_STATUS_RE = re.compile(
    r"(?:"
    r"candidate(?:\s+.*)?|"
    r"submitted\s+#\d+(?:\s+@[0-9a-f]{7,40})?(?:\s+.*)?|"
    r"(?:vendored|subset of)\s+\S+(?:\s+@[0-9a-f]{7,40})?(?:\s+.*)?|"
    r"merged\s+@[0-9a-f]{7,40}(?:\s+.*)?|"
    r"local-only\s+\([^)]+\)"
    r")",
)

FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|native_decide)\b")
CUSTOM_AXIOM_RE = re.compile(
    r"^\s*(?:@\[(?:[^\[\]\n]|\[[^\[\]\n]*\])*\]\s*)*(?:(?:public|private|protected|noncomputable|scoped|local)\s+)*axiom\b",
    re.M,
)
OPAQUE_DECL = _DeclMatcher(re.compile(MODIFIERS + r"opaque(?![\w'!?])"))
SET_OPTION_RE = re.compile(r"\bset_option\s+(maxHeartbeats|maxRecDepth)\b(?:\s+\S+)?")
HEARTBEAT_VALUE_RE = re.compile(r"\bset_option\s+maxHeartbeats\b\s*([^\s;,)]+)?")
DEFAULT_MAX_HEARTBEATS = 200000
HEARTBEAT_ALLOWLIST = ROOT / "scripts" / "heartbeat_allowlist.txt"
REC_DEPTH_VALUE_RE = re.compile(r"\bset_option\s+maxRecDepth\b\s*([^\s;,)]+)?")
DEFAULT_MAX_REC_DEPTH = 512
REC_DEPTH_ALLOWLIST = ROOT / "scripts" / "rec_depth_allowlist.txt"


@dataclass(frozen=True)
class OptionLimit:
    option: str
    default: int
    allowlist_rel: str
    value_re: re.Pattern[str]
    advice: str


HEARTBEAT_LIMIT = OptionLimit(
    "maxHeartbeats",
    DEFAULT_MAX_HEARTBEATS,
    "scripts/heartbeat_allowlist.txt",
    HEARTBEAT_VALUE_RE,
    "reduce the proof's cost",
)
REC_DEPTH_LIMIT = OptionLimit(
    "maxRecDepth",
    DEFAULT_MAX_REC_DEPTH,
    "scripts/rec_depth_allowlist.txt",
    REC_DEPTH_VALUE_RE,
    "reduce recursion depth",
)
AGENTS_MAX_BYTES = 20 * 1024
SUBTREE_AGENTS_MAX_BYTES = 4 * 1024
DEFAULT_TARGETS = (
    "CslibFrontier",
    "CslibFrontierTests",
)
# Additional maintained Lean source sets checked for umbrella Mathlib imports on default runs
# while keeping the other hygiene checks scoped to `DEFAULT_TARGETS`.
EXTRA_UMBRELLA_IMPORT_DIRS = (
    "CslibFrontierResults",
    "guide",
    "scripts",
    "tools",
)
EXTRA_UMBRELLA_IMPORT_FILES = (
    "CslibFrontier.lean",
)
_SKIP_DIRS = frozenset({".lake", ".git", "node_modules"})
UMBRELLA_MATHLIB_IMPORTS = frozenset({"Mathlib", "Mathlib.Tactic"})
# cslib pads some keys with spaces.
BIB_KEY_RE = re.compile(r"^@\w+\s*\{\s*([^,\s]+)\s*,", re.M)

DOC_DEP_ROOTS = ("Cslib", "Mathlib", "Batteries", "Std", "Init", "Lean")
DOC_FENCE_RE = re.compile(
    r"^[ \t]*(?P<fence>`{3,}|~{3,})(?P<info>[^\n]*)\n(?P<body>.*?)(?:\n[ \t]*(?P=fence)[ \t]*(?=\n|$)|\Z)",
    re.M | re.S,
)
DOC_INLINE_RE = re.compile(
    r"(?P<escape>\\.)"
    r"|(?P<math>\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)"
    r"|(?P<link>(?<!!)\[(?:`+[^`\n]*`+|\\.|[^\[\]`\\])*\]\(\s*"
    r"(?:<(?P<angle_target>[^>\s]+)>|(?P<target>[^)\s\"']+))"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)\n]*\)))?\s*\))"
    r"|(?P<code_fence>`+)(?P<code>(?:(?!\n[ \t]*\n)[\s\S])+?)(?<!`)(?P=code_fence)(?!`)"
)
DOC_REFERENCE_RE = re.compile(
    r"^[ ]{0,3}\[(?P<label>(?:\\.|[^\[\]\\\n])+)\]:[ \t]*(?:\n[ ]{0,3})?"
    r"(?:<(?P<angle_target>[^<>\n]*)>|(?P<target>[^\s<>]+))"
    r"(?:[ \t]+(?:\"[^\"\n]*\"|'[^'\n]*'|\([^)\n]*\)))?[ \t]*$",
    re.M,
)
WHITESPACE_RUN_RE = re.compile(r"\S+")
# The shape of every `references.bib` key except the year-less `MilewskiDao`.
CITATION_KEY_RE = re.compile(r"[A-Za-z]+[0-9]{2,4}[A-Za-z]*")
# A bracketed span that starts a line or follows whitespace or punctuation other than `\` and
# `!`, so that indexing such as `xs[i10]` is not a citation, and is not followed by `(` (a link
# the masks missed).
DOC_BRACKET_RE = re.compile(r"(?<![\w\\!])\[([^\[\]]*)\](?!\()")
DOC_BLOCKQUOTE_RE = re.compile(r"^[ \t]*>.*$", re.M)
CITATION_SEGMENT_RE = re.compile(r"[^;,]+")


def extract_docstrings(text: str) -> list[tuple[int, str]]:
    """Return `(start_offset, body)` for every top-level `/-! ... -/` or `/-- ... -/` docstring."""
    docstrings: list[tuple[int, str]] = []
    size = len(text)
    depth, quoted, i = 0, False, 0
    doc_start: int | None = None
    while i < size:
        if depth:
            match = COMMENT_SPECIAL.search(text, i)
            if not match:
                break
            if match[0] == "/-":
                depth += 1
            else:
                depth -= 1
                if depth == 0 and doc_start is not None:
                    docstrings.append((doc_start, text[doc_start:match.start()]))
                    doc_start = None
            i = match.end()
        elif quoted:
            match = STRING_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            if text[j] == "\\" and j + 1 < size:
                i = j + 2
            else:
                quoted = text[j] != '"'
                i = j + 1
        else:
            match = NORMAL_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            if match[0] == "--":
                end = text.find("\n", j)
                i = size if end < 0 else end
            elif match[0] == "/-":
                if text.startswith(("/--", "/-!"), j) and not text.startswith("/---", j):
                    doc_start = j + 3
                depth, i = 1, j + 2
            elif match[0] == "'":
                literal = CHAR_LITERAL.match(text, j)
                i = literal.end() if literal else j + 1
            elif match[0] != '"':
                close = '"' + match[0][1:-1]
                end = text.find(close, match.end())
                i = size if end < 0 else end + len(close)
            else:
                quoted, i = True, j + 1
    return docstrings


def validate_doc_module_path(part: str, root: pathlib.Path) -> str | None:
    """Validate a slash-containing `.lean` code token that `doc-gen4` auto-links from doc root."""
    if any(ch in part for ch in "{}\\") or part.startswith("/") or "//" in part:
        return "use a clean repository-root `CslibFrontier/.../*.lean` path or a full URL link"
    segments = part.split("/")
    if any(seg in ("", ".", "..") for seg in segments):
        return "path must not contain `.` or `..` segments"
    top = segments[0]
    if top == "CslibFrontier":
        if not (root / part).is_file():
            return f"local module `{part}` does not exist"
        return None
    if top in DOC_DEP_ROOTS:
        if top in ("Cslib", "Mathlib", "Batteries"):
            pkg_dir = root / ".lake" / "packages" / top.lower()
            if pkg_dir.is_dir() and not (pkg_dir / part).is_file() and not (root / part).is_file():
                return f"dependency module `{part}` does not exist"
        return None
    return (
        "slash-qualified `.lean` code token is auto-linked by doc-gen4; "
        "prefix with `CslibFrontier/` or link to a full URL"
    )


def validate_doc_markdown_target(target: str, root: pathlib.Path) -> str | None:
    """Validate an inline or reference Markdown link target in a `CslibFrontier/` docstring."""
    if target.startswith(("https://", "http://", "#")):
        return None
    path_part, _, _ = target.partition("#")
    if (
        path_part.endswith(".html")
        and "/" in path_part
        and not path_part.startswith("/")
        and "//" not in path_part
        and not any(ch in path_part for ch in "{}\\")
    ):
        segments = path_part.split("/")
        if not any(seg in ("", ".", "..") for seg in segments):
            lean_rel = path_part[:-5] + ".lean"
            top = segments[0]
            if top == "CslibFrontier":
                if (root / lean_rel).is_file():
                    return None
                return f"target module `{lean_rel}` does not exist"
            if top in DOC_DEP_ROOTS:
                if top in ("Cslib", "Mathlib", "Batteries"):
                    pkg_dir = root / ".lake" / "packages" / top.lower()
                    if (
                        pkg_dir.is_dir()
                        and not (pkg_dir / lean_rel).is_file()
                        and not (root / lean_rel).is_file()
                    ):
                        return f"target dependency module `{lean_rel}` does not exist"
                return None
    return (
        "use a root-qualified `CslibFrontier/.../*.html` path, `#anchor`, or `https://` URL "
        "(or escape `\\[...\\]` if not a link)"
    )


def check_docstring_links(
    raw: str,
    rel: pathlib.Path,
    root: pathlib.Path,
    docstrings: list[tuple[int, str]] | None = None,
) -> list[str]:
    """Check Markdown links and auto-linked `.lean` code tokens in `CslibFrontier/` docstrings."""
    errors: list[str] = []
    for doc_start, doc in (extract_docstrings(raw) if docstrings is None else docstrings):
        chars = list(doc)
        for m in DOC_FENCE_RE.finditer(doc):
            info = m.group("info").strip()
            lang = info.split()[0] if info else ""
            if lang in ("", "lean"):
                body = m.group("body")
                body_offset = doc_start + m.start("body")
                for tm in WHITESPACE_RUN_RE.finditer(body):
                    tok = tm.group(0)
                    if "/" in tok and tok.endswith(".lean"):
                        reason = validate_doc_module_path(tok, root)
                        if reason:
                            line_no = raw.count("\n", 0, body_offset + tm.start()) + 1
                            errors.append(
                                f"{rel}:{line_no}: invalid docstring module path `{tok}` ({reason})"
                            )
            for j in range(m.start(), m.end()):
                if chars[j] != "\n":
                    chars[j] = " "
        masked_doc = "".join(chars)
        for m in DOC_INLINE_RE.finditer(masked_doc):
            target = m.group("angle_target") or m.group("target")
            if target is not None:
                reason = validate_doc_markdown_target(target, root)
                if reason:
                    line_no = raw.count("\n", 0, doc_start + m.start()) + 1
                    errors.append(
                        f"{rel}:{line_no}: invalid docstring Markdown link target `{target}` ({reason})"
                    )
            elif m.group("code") is not None:
                code_body = m.group("code")
                code_offset = doc_start + m.start("code")
                for tm in WHITESPACE_RUN_RE.finditer(code_body):
                    tok = tm.group(0)
                    if "/" in tok and tok.endswith(".lean"):
                        reason = validate_doc_module_path(tok, root)
                        if reason:
                            line_no = raw.count("\n", 0, code_offset + tm.start()) + 1
                            errors.append(
                                f"{rel}:{line_no}: invalid docstring module path `{tok}` ({reason})"
                            )
            # Reference definitions inside inline code, math or escaped brackets are examples,
            # not links. Preserve offsets while hiding them from the line-based scan below.
            mask_span(chars, m.start(), m.end())
        for m in DOC_REFERENCE_RE.finditer(masked_doc):
            label_start = m.start() + len(m[0]) - len(m[0].lstrip(" "))
            if chars[label_start] != "[":
                continue
            target = m.group("angle_target")
            if target is None:
                target = m.group("target")
                # A citation sentence may wrap just after "[Key, locator]: if". Preserve
                # citation prose, but still validate explicit angle/path/URL destinations.
                if target.isalpha() and docstring_citations("[" + m.group("label") + "]"):
                    continue
            reason = validate_doc_markdown_target(target, root)
            if reason:
                line_no = raw.count("\n", 0, doc_start + m.start()) + 1
                errors.append(
                    f"{rel}:{line_no}: invalid docstring Markdown link target `{target}` ({reason})"
                )
    return errors


def mask_span(chars: list[str], start: int, end: int) -> None:
    for j in range(start, end):
        if chars[j] != "\n":
            chars[j] = " "


def docstring_citations(doc: str) -> list[tuple[int, str]]:
    """Return `(offset, key)` for every citation-shaped key in a docstring body (check 6)."""
    chars = list(doc)
    for m in DOC_FENCE_RE.finditer(doc):
        mask_span(chars, m.start(), m.end())
    for m in DOC_BLOCKQUOTE_RE.finditer(doc):
        mask_span(chars, m.start(), m.end())
    masked = "".join(chars)
    for m in DOC_INLINE_RE.finditer(masked):
        mask_span(chars, m.start(), m.end())
    masked = "".join(chars)
    citations: list[tuple[int, str]] = []
    for bracket in DOC_BRACKET_RE.finditer(masked):
        for segment in CITATION_SEGMENT_RE.finditer(bracket.group(1)):
            key = segment.group(0).strip()
            if CITATION_KEY_RE.fullmatch(key):
                offset = bracket.start(1) + segment.start() + segment.group(0).index(key)
                citations.append((offset, key))
    return citations


def check_docstring_citations(
    raw: str,
    rel: pathlib.Path,
    bib_keys: frozenset[str],
    docstrings: list[tuple[int, str]] | None = None,
) -> list[str]:
    """Report docstring citation keys that `references.bib` does not define."""
    errors: list[str] = []
    for doc_start, doc in (extract_docstrings(raw) if docstrings is None else docstrings):
        if "[" not in doc:
            continue
        for offset, key in docstring_citations(doc):
            if key not in bib_keys:
                line_no = raw.count("\n", 0, doc_start + offset) + 1
                errors.append(
                    f"{rel}:{line_no}: docstring cites `{key}`, which is not a key in "
                    "references.bib (add the entry, or escape the brackets `\\[...\\]` if it is "
                    "not a citation)"
                )
    return errors


def bibliography_keys(text: str) -> frozenset[str]:
    return frozenset(m.group(1) for m in BIB_KEY_RE.finditer(text))


def has_nearby_comment(raw_lines: list[str], code_lines: list[str], idx_0based: int) -> bool:
    start = max(0, idx_0based - 3)
    end = idx_0based + 1
    # Mathlib's `linter.style.maxHeartbeats` wants the reason right after `set_option ... in`.
    if code_lines[idx_0based].rstrip().endswith(" in") and idx_0based + 1 < len(code_lines):
        end = idx_0based + 2
    for j in range(start, end):
        # If masking comments changed the line, a comment is present on line j.
        if raw_lines[j] != code_lines[j]:
            return True
    return False


BARE_SIMP_RE = re.compile(
    r"^simp(?!\s*(?:\?\s*)?(?:(?:\+\w+|\([^)]*\))\s*)*only\b|_all\b|_arith\b|_rw\b|a\b|\w)"
)


# Finishing tactics that do not depend on the exact shape of a `simp` normal form: the built-in
# and Mathlib tactics accepted by Mathlib's `linter.flexible`, plus CDCL-mode `lrat_tauto`
# (excluding query `lrat_tauto?` and fixed-certificate `lrat_tauto ... using`). Note that
# `linter.flexible` (enabled via `lakefile.toml`) does not list `lrat_tauto` and still flags bare
# `simp` on the goal or on a hypothesis named in `lrat_tauto [...]`; only `simp at h` followed by
# `lrat_tauto` without naming `h` compiles under `--wfail`.
FINISHING_RE = re.compile(
    r"^(?:(?:omega|linarith|nlinarith|norm_num|ring|grind|tauto)\b"
    r"|lrat_tauto(?![\w'!?])(?!.*\busing\b))"
)


def closes_block(lines: list[str], j: int) -> bool:
    """Whether line `j` is a finishing tactic and the last tactic of its block."""
    if not FINISHING_RE.match(lines[j].strip()):
        return False
    indent = len(lines[j]) - len(lines[j].lstrip(" "))
    k = j + 1
    while k < len(lines) and not lines[k].strip():
        k += 1
    if k >= len(lines) or COMMAND.match(lines[k]):
        return True
    return len(lines[k]) - len(lines[k].lstrip(" ")) < indent


def find_nonterminal_bare_simps(code: str) -> list[int]:
    """Return 1-based line numbers of non-terminal bare `simp` tactics in masked code. A `simp`
    followed only by a finishing tactic (`FINISHING_RE`) that ends its block is terminal."""
    lines = code.split("\n")
    violations: list[int] = []
    for i, line in enumerate(lines):
        stripped = line.strip()
        if not stripped:
            continue
        # Only inspect lines that start with a bare `simp` (or `· simp`).
        bullet_stripped = re.sub(r"^[·•*-]\s*", "", stripped)
        if not BARE_SIMP_RE.match(bullet_stripped):
            continue
        if "<;>" in bullet_stripped or ";" in bullet_stripped or bullet_stripped.endswith(","):
            continue
        indent = len(line) - len(line.lstrip(" "))
        has_bullet = stripped.startswith(("·", "•"))
        # Scan subsequent non-empty lines to see if another tactic follows in the same block.
        j = i + 1
        while j < len(lines) and not lines[j].strip():
            j += 1
        if j >= len(lines):
            continue
        next_line = lines[j]
        next_stripped = next_line.strip()
        if COMMAND.match(next_line):
            continue
        if re.match(r"^\|(\s|$)", next_stripped) or re.match(r"^case\s+", next_stripped):
            continue
        next_indent = len(next_line) - len(next_line.lstrip(" "))
        next_has_bullet = next_stripped.startswith(("·", "•"))
        if has_bullet:
            # Inside a `· simp` line, a following tactic at indent > bullet indent is non-terminal.
            if next_indent > indent and not next_has_bullet and not closes_block(lines, j):
                violations.append(i + 1)
        else:
            if next_indent == indent and not next_has_bullet and not closes_block(lines, j):
                violations.append(i + 1)
    return violations


def load_option_allowlist(path: pathlib.Path) -> dict[str, int]:
    """Parse `<path> <cap>` lines (blank lines and `#` comments ignored) into a cap per file."""
    caps: dict[str, int] = {}
    if not path.exists():
        return caps
    for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        entry = line.split("#", 1)[0].split()
        if not entry:
            continue
        if len(entry) != 2 or not entry[1].isdigit():
            raise ValueError(f"{path}:{line_no}: expected `<path> <cap>`, got {line!r}")
        caps[entry[0]] = int(entry[1])
    return caps


def load_heartbeat_allowlist(path: pathlib.Path = HEARTBEAT_ALLOWLIST) -> dict[str, int]:
    """Parse `scripts/heartbeat_allowlist.txt` into a maxHeartbeats cap per file."""
    return load_option_allowlist(path)


def load_rec_depth_allowlist(path: pathlib.Path = REC_DEPTH_ALLOWLIST) -> dict[str, int]:
    """Parse `scripts/rec_depth_allowlist.txt` into a maxRecDepth cap per file."""
    return load_option_allowlist(path)


def option_budgets(code_lines: list[str], value_re: re.Pattern[str]) -> list[tuple[int, int | None]]:
    """Find inline/multiline `set_option` budgets in masked code; None denotes an unparsed value."""
    code = "\n".join(code_lines)
    budgets: list[tuple[int, int | None]] = []
    for match in value_re.finditer(code):
        token = (match.group(1) or "").replace("_", "")
        try:
            value = int(token, 16 if token.lower().startswith("0x") else 10)
            if value < 0:
                value = None
        except ValueError:
            value = None
        budgets.append((code.count("\n", 0, match.start()) + 1, value))
    return budgets


def check_option_allowlist_stale(
    spec: OptionLimit,
    caps: dict[str, int],
    root: pathlib.Path = ROOT,
) -> list[str]:
    """Report allowlist entries whose file no longer needs them, so the list only shrinks."""
    errors: list[str] = []
    for rel, cap in sorted(caps.items()):
        path = root / rel
        if not path.exists():
            errors.append(f"{spec.allowlist_rel}: `{rel}` does not exist; remove it")
            continue
        code, _ = masks(path.read_text(encoding="utf-8"))
        values = [v for _, v in option_budgets(code.split("\n"), spec.value_re) if v is not None]
        # Lean's zero means unlimited, above every finite cap.
        if 0 in values:
            continue
        largest = max(values, default=0)
        if largest <= spec.default:
            errors.append(f"{spec.allowlist_rel}: `{rel}` has no budget above "
                          f"{spec.default}; remove its entry")
        elif cap == 0 or cap > largest:
            errors.append(f"{spec.allowlist_rel}: `{rel}` cap {cap} exceeds its "
                          f"largest budget {largest}; lower the cap to {largest}")
    return errors


def check_heartbeat_allowlist_stale(caps: dict[str, int], root: pathlib.Path = ROOT) -> list[str]:
    """Report `heartbeat_allowlist.txt` entries whose file no longer needs them."""
    return check_option_allowlist_stale(HEARTBEAT_LIMIT, caps, root)


def check_rec_depth_allowlist_stale(caps: dict[str, int], root: pathlib.Path = ROOT) -> list[str]:
    """Report `rec_depth_allowlist.txt` entries whose file no longer needs them."""
    return check_option_allowlist_stale(REC_DEPTH_LIMIT, caps, root)


def check_option_budgets(
    spec: OptionLimit,
    rel: pathlib.Path,
    code: str,
    code_lines: list[str],
    caps: dict[str, int],
) -> list[str]:
    if spec.option not in code:
        return []
    errors: list[str] = []
    cap = caps.get(rel.as_posix(), spec.default)
    for line_no, value in option_budgets(code_lines, spec.value_re):
        if value is None:
            errors.append(f"{rel}:{line_no}: cannot parse `set_option {spec.option}` budget")
        elif cap != 0 and (value == 0 or value > cap):
            errors.append(
                f"{rel}:{line_no}: `set_option {spec.option} {value}` exceeds "
                + (f"its allowlisted cap {cap}" if cap > spec.default else
                   f"the {spec.default} default; {spec.advice}, or add "
                   f"the file to {spec.allowlist_rel} with review")
            )
    return errors


def find_umbrella_mathlib_imports(raw: str) -> list[tuple[int, str]]:
    """Return `(line_no, module)` for bare `Mathlib` or `Mathlib.Tactic` header imports in Lean
    source, delegating header parsing to `scripts/ci/select_guide.parse_header_spans_text`."""
    _, spans = parse_header_spans_text(raw, resolve_module_paths=False)
    return [
        (raw.count("\n", 0, start) + 1, imp.module)
        for start, imp in spans
        if imp.module in UMBRELLA_MATHLIB_IMPORTS
    ]


def check_umbrella_mathlib_imports(rel: pathlib.Path, raw: str) -> list[str]:
    """Reject bare `Mathlib` and bare `Mathlib.Tactic` umbrella imports."""
    if "Mathlib" not in raw or "import" not in raw:
        return []
    try:
        found = find_umbrella_mathlib_imports(raw)
    except AmbiguousHeader as err:
        return [f"{rel}: cannot parse module header for umbrella import check ({err})"]
    errors: list[str] = []
    for line_no, mod in found:
        replacement = "Mathlib.Tactic.*" if mod == "Mathlib.Tactic" else "Mathlib.*"
        errors.append(
            f"{rel}:{line_no}: forbidden umbrella import `{mod}` "
            f"(import specific `{replacement}` modules instead)"
        )
    return errors


def check_extra_umbrella_imports(root: pathlib.Path = ROOT) -> list[str]:
    """Scan additional maintained Lean source sets for forbidden umbrella Mathlib imports."""
    errors: list[str] = []
    for rel_file in EXTRA_UMBRELLA_IMPORT_FILES:
        path = root / rel_file
        if path.is_file() and not path.is_symlink():
            errors.extend(
                check_umbrella_mathlib_imports(
                    pathlib.Path(rel_file),
                    path.read_text(encoding="utf-8"),
                )
            )
    for rel_dir in EXTRA_UMBRELLA_IMPORT_DIRS:
        base = root / rel_dir
        if not base.is_dir() or base.is_symlink():
            continue
        for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
            current = pathlib.Path(dirpath)
            dirnames[:] = sorted(
                d for d in dirnames
                if d not in _SKIP_DIRS and not (current / d).is_symlink()
            )
            for fname in sorted(filenames):
                if not fname.endswith(".lean"):
                    continue
                path = current / fname
                if path.is_symlink():
                    continue
                errors.extend(
                    check_umbrella_mathlib_imports(
                        path.relative_to(root),
                        path.read_text(encoding="utf-8"),
                    )
                )
    return errors


def _find_repo_root(
    path: pathlib.Path, stop_at: pathlib.Path | None = None
) -> pathlib.Path | None:
    """Return the innermost enclosing checkout root for `path`, stopping before `stop_at.parent`."""
    resolved = path.resolve()
    start = resolved if resolved.is_dir() else resolved.parent
    limit = stop_at.resolve() if stop_at is not None else None
    for anc in (start, *start.parents):
        if limit is not None and anc != limit and not anc.is_relative_to(limit):
            break
        if (anc / "references.bib").is_file() and (
            (anc / "lakefile.toml").is_file() or (anc / "CslibFrontier").is_dir()
        ):
            return anc
        if limit is not None and anc == limit:
            break
    return None


def _resolve_rel_and_root(
    path: pathlib.Path,
    root: pathlib.Path,
) -> tuple[pathlib.Path, pathlib.Path]:
    """Resolve `path` relative to its innermost checkout or `DEFAULT_TARGETS` root."""
    resolved_root = root.resolve()
    resolved_path = path.resolve()
    if resolved_path.is_relative_to(resolved_root):
        rel_to_root = resolved_path.relative_to(resolved_root)
        if rel_to_root.parts and rel_to_root.parts[0] in DEFAULT_TARGETS:
            return rel_to_root, resolved_root
        nested_root = _find_repo_root(resolved_path, stop_at=resolved_root)
        if nested_root is not None:
            return resolved_path.relative_to(nested_root), nested_root
        return rel_to_root, resolved_root
    target_root = _find_repo_root(resolved_path)
    if target_root is not None:
        return resolved_path.relative_to(target_root), target_root
    dir_parts = resolved_path.parts[:-1]
    for idx in range(len(dir_parts) - 1, -1, -1):
        if dir_parts[idx] in DEFAULT_TARGETS:
            return pathlib.Path(*resolved_path.parts[idx:]), pathlib.Path(*resolved_path.parts[:idx])
    return path, root


def check_file(
    path: pathlib.Path,
    root: pathlib.Path = ROOT,
    check_simp: bool = False,
    max_lines: int | None = None,
    bib_keys: frozenset[str] | None = None,
    heartbeat_caps: dict[str, int] | None = None,
    rec_depth_caps: dict[str, int] | None = None,
) -> list[str]:
    rel, root = _resolve_rel_and_root(path, root)
    raw = path.read_text(encoding="utf-8")
    code, syntax = masks(raw)
    raw_lines = raw.split("\n")
    code_lines = code.split("\n")
    errors: list[str] = []

    in_complexity = rel.parts and rel.parts[0] == "CslibFrontier"
    markers = upstream_markers(raw) if in_complexity else []
    if in_complexity and not any(UPSTREAM_STATUS_RE.fullmatch(status) for status in markers):
        errors.append(f"{rel}: missing or invalid `-- upstream:` marker")
    docstrings: list[tuple[int, str]] | None = None
    if in_complexity or bib_keys is not None:
        docstrings = extract_docstrings(raw) if ("/-!" in raw or "/--" in raw) else []
    if in_complexity and docstrings:
        errors.extend(check_docstring_links(raw, rel, root, docstrings=docstrings))
    if bib_keys is not None and docstrings:
        errors.extend(check_docstring_citations(raw, rel, bib_keys, docstrings=docstrings))

    errors.extend(check_umbrella_mathlib_imports(rel, raw))

    if "sorry" in syntax or "native_decide" in syntax:
        for m in FORBIDDEN_TOKEN_RE.finditer(syntax):
            idx = syntax.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{idx}: forbidden `{m.group(1)}`")

    if "axiom" in syntax:
        for m in CUSTOM_AXIOM_RE.finditer(syntax):
            line_no = syntax.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line_no}: forbidden custom `axiom` declaration")

    if in_complexity and "opaque" in syntax:
        for m in OPAQUE_DECL.finditer(syntax):
            line_no = syntax.count("\n", 0, m.end()) + 1
            errors.append(f"{rel}:{line_no}: forbidden `opaque` declaration")

    if "set_option" in code:
        for match in SET_OPTION_RE.finditer(code):
            idx = code.count("\n", 0, match.start())
            value_idx = code.count("\n", 0, match.end())
            if not any(has_nearby_comment(raw_lines, code_lines, line)
                       for line in range(idx, value_idx + 1)):
                errors.append(
                    f"{rel}:{idx + 1}: `set_option {match.group(1)}` requires a justifying comment"
                )

    if heartbeat_caps is not None:
        errors.extend(check_option_budgets(HEARTBEAT_LIMIT, rel, code, code_lines, heartbeat_caps))
    if rec_depth_caps is not None:
        errors.extend(check_option_budgets(REC_DEPTH_LIMIT, rel, code, code_lines, rec_depth_caps))

    if check_simp and "simp" in syntax and any(re.match(r"candidate\b", status) for status in markers):
        for line_no in find_nonterminal_bare_simps(syntax):
            errors.append(f"{rel}:{line_no}: non-terminal bare `simp` (use `simp only`)")

    line_count = len(raw.splitlines())
    if max_lines is not None and line_count > max_lines:
        errors.append(f"{rel}: file has {line_count} lines (exceeds limit of {max_lines})")

    return errors


def check_bibliography(text: str, rel: str = "references.bib") -> list[str]:
    """Keys are unique and entries sorted by key, compared case-insensitively."""
    errors: list[str] = []
    entries = [(m.group(1), m.group(1).casefold(), text.count("\n", 0, m.start()) + 1)
               for m in BIB_KEY_RE.finditer(text)]
    seen: dict[str, int] = {}
    for key, folded, line in entries:
        if folded in seen:
            errors.append(f"{rel}:{line}: duplicate key `{key}` (first at line {seen[folded]})")
        seen.setdefault(folded, line)
    for (before, folded_before, _), (key, folded, line) in zip(entries, entries[1:]):
        if folded < folded_before:
            errors.append(f"{rel}:{line}: entry `{key}` comes after `{before}`; keep entries "
                          "sorted by key")
    return errors


# The visible-text budget of one top-level `ROADMAP.md` entry: room for a direction's scope in a
# few sentences, not for its status (#2943).
ROADMAP_ENTRY_MAX = 600
# A link reference definition `[label]: target` (CommonMark allows up to three leading spaces).
# It only counts at the start of a block: CommonMark does not let a definition interrupt a
# paragraph, so a continuation line such as `  [Lemma 3]: the key step.` is ordinary text.
ROADMAP_DEFINITION_RE = re.compile(r"^ {0,3}\[([^\]\n]+)\]:[ \t]*\S")
# A use `[#N]` of an issue label that is not an inline link: a shortcut, collapsed or full
# reference; a definition is reported as such. This is a plain scan, not a Markdown parse, so
# `[#N]` in code spans or fenced blocks, as nested link text (`[text [#N]](url)`) or after an
# escape (`\[#N]`) is also reported.
ROADMAP_ISSUE_REFERENCE_RE = re.compile(r"\[#(\d+)\](?!\()")
# Entries are top-level bullet or ordered list items.
ROADMAP_ENTRY_RE = re.compile(r"^(?:[-*+]|\d+[.)])[ \t]")
ROADMAP_NESTED_RE = re.compile(r"^[ \t]+(?:[-*+]|\d+[.)])[ \t]")
# Unindented lines that start a new block rather than continue an entry lazily.
ROADMAP_BLOCK_RE = re.compile(r"^(?:#|\||>|```|~~~)")
ROADMAP_INLINE_LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")


def roadmap_entries(text: str) -> list[tuple[int, list[str]]]:
    """Top-level list items with their continuation lines, by starting line number.

    An entry continues through indented lines, also across blank lines (a loose list item's
    later paragraphs or sub-lists), and through lazy unindented continuation lines; it ends at
    the next item, at a heading, table, quote or fence, or at an unindented line after a blank."""
    entries: list[tuple[int, list[str]]] = []
    current: list[str] | None = None
    after_blank = False
    for number, line in enumerate(text.split("\n"), start=1):
        if ROADMAP_ENTRY_RE.match(line):
            current = [line]
            entries.append((number, current))
            after_blank = False
        elif current is None:
            continue
        elif not line.strip():
            after_blank = True
        elif line[:1] in (" ", "\t"):
            current.append(line)
            after_blank = False
        elif after_blank or ROADMAP_BLOCK_RE.match(line):
            current = None
        else:
            current.append(line)
    return entries


def roadmap_definitions(text: str) -> list[tuple[int, str]]:
    """Link reference definitions that start a block: line number and label."""
    found: list[tuple[int, str]] = []
    block_start = True
    for number, line in enumerate(text.split("\n"), start=1):
        m = ROADMAP_DEFINITION_RE.match(line)
        is_definition = bool(m) and block_start
        if is_definition:
            found.append((number, m.group(1)))
        block_start = not line.strip() or is_definition or line.startswith("#")
    return found


def roadmap_files(root: Path = ROOT) -> list[Path]:
    """`ROADMAP.md`, the index, and the per-area files under `roadmap/`."""
    return [root / "ROADMAP.md", *sorted((root / "roadmap").glob("*.md"))]


def check_roadmap(text: str, rel: str = "ROADMAP.md") -> list[str]:
    """Inline links only, and short top-level entries without nested bullets."""
    errors: list[str] = []
    issues = "https://github.com/cslib-community/cslib-frontier/issues/"
    definitions = roadmap_definitions(text)
    defined_lines = {number for number, _ in definitions}
    for number, label in definitions:
        errors.append(
            f"{rel}:{number}: reference definition `[{label}]:`; write the link inline instead, "
            "since definitions collected at the end of the file conflict across queued PRs "
            "(CONTRIBUTING.md, Documentation)")
    for m in ROADMAP_ISSUE_REFERENCE_RE.finditer(text):
        line = text.count("\n", 0, m.start()) + 1
        line_start = text.rfind("\n", 0, m.start()) + 1
        if line in defined_lines and not text[line_start:m.start()].strip():
            continue
        number = m.group(1)
        errors.append(
            f"{rel}:{line}: `[#{number}]` is not an inline link; write it as "
            f"`[#{number}]({issues}{number})`")
    for number, lines in roadmap_entries(text):
        for line in lines[1:]:
            if ROADMAP_NESTED_RE.match(line):
                errors.append(
                    f"{rel}:{number}: nested list item in this entry; state the direction's scope "
                    "in the entry's own sentences, or list a separate direction as its own entry")
                break
        visible = ROADMAP_INLINE_LINK_RE.sub(r"\1", " ".join(part.strip() for part in lines))
        if len(visible) > ROADMAP_ENTRY_MAX:
            errors.append(
                f"{rel}:{number}: entry has {len(visible)} characters of Markdown, counting links "
                f"as their text (limit {ROADMAP_ENTRY_MAX}); state the direction's scope only, and "
                "keep status and progress on its issue (CONTRIBUTING.md, Documentation)")
    return errors


_WORKER_STATE: dict[str, object] = {}


def check_agents_size(path: pathlib.Path = ROOT / "AGENTS.md") -> list[str]:
    """Check 9: `AGENTS.md` fits in what the most limited agent clients load.

    Line endings are normalized (`CRLF` to `LF`) before measuring so the check matches the
    committed Git blob consistently across LF and CRLF checkouts.
    """
    size = len(path.read_bytes().replace(b"\r\n", b"\n"))
    if size <= AGENTS_MAX_BYTES:
        return []
    return [f"AGENTS.md: {size} LF-normalized bytes exceeds the {AGENTS_MAX_BYTES}-byte limit; "
            "shorten it and move detail to `policy/`"]


def subtree_agents_files(root: pathlib.Path = ROOT) -> list[pathlib.Path]:
    """Subtree `AGENTS.md` files under `CslibFrontier/<Area>/...`."""
    lib_dir = root / "CslibFrontier"
    if not lib_dir.is_dir():
        return []
    return sorted(
        p for p in lib_dir.rglob("AGENTS.md")
        if is_subtree_agents_md(p.relative_to(root).as_posix())
    )


def check_subtree_agents_sizes(root: pathlib.Path = ROOT) -> list[str]:
    """Check 9 (subtree): each `CslibFrontier/<Area>/.../AGENTS.md` fits in
    `SUBTREE_AGENTS_MAX_BYTES` LF-normalized bytes so nested instructions stay concise."""
    errors: list[str] = []
    for path in subtree_agents_files(root):
        if not path.is_file():
            continue
        size = len(path.read_bytes().replace(b"\r\n", b"\n"))
        if size > SUBTREE_AGENTS_MAX_BYTES:
            rel = path.relative_to(root).as_posix()
            errors.append(
                f"{rel}: {size} LF-normalized bytes exceeds the {SUBTREE_AGENTS_MAX_BYTES}-byte "
                "limit; keep subtree AGENTS.md concise and link to `policy/` or `manual/`")
    return errors


def _init_worker(
    root: pathlib.Path,
    check_simp: bool,
    max_lines: int | None,
    bib_keys: frozenset[str] | None,
    heartbeat_caps: dict[str, int] | None,
    rec_depth_caps: dict[str, int] | None,
) -> None:
    _WORKER_STATE["root"] = root
    _WORKER_STATE["check_simp"] = check_simp
    _WORKER_STATE["max_lines"] = max_lines
    _WORKER_STATE["bib_keys"] = bib_keys
    _WORKER_STATE["heartbeat_caps"] = heartbeat_caps
    _WORKER_STATE["rec_depth_caps"] = rec_depth_caps


def _check_file_worker(path: pathlib.Path) -> list[str]:
    return check_file(
        path,
        root=_WORKER_STATE["root"],  # type: ignore[arg-type]
        check_simp=_WORKER_STATE["check_simp"],  # type: ignore[arg-type]
        max_lines=_WORKER_STATE["max_lines"],  # type: ignore[arg-type]
        bib_keys=_WORKER_STATE["bib_keys"],  # type: ignore[arg-type]
        heartbeat_caps=_WORKER_STATE["heartbeat_caps"],  # type: ignore[arg-type]
        rec_depth_caps=_WORKER_STATE["rec_depth_caps"],  # type: ignore[arg-type]
    )


def default_jobs() -> int:
    return min(8, max(1, os.cpu_count() or 1))


def check_paths(
    paths: list[pathlib.Path],
    root: pathlib.Path = ROOT,
    check_simp: bool = False,
    max_lines: int | None = None,
    bib_keys: frozenset[str] | None = None,
    heartbeat_caps: dict[str, int] | None = None,
    jobs: int | None = None,
    rec_depth_caps: dict[str, int] | None = None,
) -> list[str]:
    errors: list[str] = []
    files: list[pathlib.Path] = []
    for p in paths:
        if not p.exists():
            errors.append(f"{p}: input path does not exist")
            continue
        if p.is_dir():
            files.extend(sorted(p.rglob("*.lean")))
        else:
            files.append(p)
    if not files and not errors:
        errors.append("no source files found in selected paths")
        return errors
    worker_count = default_jobs() if jobs is None else max(1, jobs)
    if worker_count > 1 and len(files) >= 256 and sys.platform.startswith("linux"):
        import multiprocessing
        workers = min(worker_count, len(files))
        try:
            ctx = multiprocessing.get_context("fork")
            pool_errors: list[str] = []
            with ProcessPoolExecutor(
                max_workers=workers,
                mp_context=ctx,
                initializer=_init_worker,
                initargs=(
                    root,
                    check_simp,
                    max_lines,
                    bib_keys,
                    heartbeat_caps,
                    rec_depth_caps,
                ),
            ) as pool:
                for file_errors in pool.map(_check_file_worker, files, chunksize=64):
                    pool_errors.extend(file_errors)
            errors.extend(pool_errors)
            return errors
        except (OSError, PermissionError, RuntimeError):
            pass
    for f in files:
        errors.extend(check_file(f, root=root, check_simp=check_simp, max_lines=max_lines,
                                 bib_keys=bib_keys, heartbeat_caps=heartbeat_caps,
                                 rec_depth_caps=rec_depth_caps))
    return errors


def added_lean_files(root: pathlib.Path, base_ref: str) -> list[pathlib.Path]:
    """Return newly added (including untracked, excluding renamed) `.lean` files under
    `DEFAULT_TARGETS` relative to the merge base of `base_ref` and `HEAD`."""
    def _git(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["git", *args], cwd=root, capture_output=True, text=True, encoding="utf-8"
        )

    resolved = _git("rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {base_ref}: {resolved.stderr.strip()}")
    commit = resolved.stdout.strip()
    merge_base = _git("merge-base", commit, "HEAD")
    cmp_base = (
        merge_base.stdout.strip()
        if merge_base.returncode == 0 and merge_base.stdout.strip()
        else commit
    )
    diff = _git(
        "diff", "--no-ext-diff", "-M", "--diff-filter=A", "--name-only", "-z",
        cmp_base, "--", *DEFAULT_TARGETS,
    )
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    untracked = _git(
        "ls-files", "--others", "--exclude-standard", "-z", "--", *DEFAULT_TARGETS
    )
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    rels = {
        rel for rel in (*diff.stdout.split("\0"), *untracked.stdout.split("\0"))
        if rel.endswith(".lean")
    }
    return [
        root / rel for rel in sorted(rels)
        if (root / rel).is_file() and not (root / rel).is_symlink()
    ]


def check_line_counts(
    paths: list[pathlib.Path],
    root: pathlib.Path,
    max_lines: int,
) -> list[str]:
    """Check only the `--max-lines` limit on `paths`, skipping all other hygiene checks."""
    errors: list[str] = []
    for p in paths:
        if not p.exists():
            errors.append(f"{p}: input path does not exist")
            continue
        files = sorted(p.rglob("*.lean")) if p.is_dir() else [p]
        for f in files:
            rel, _ = _resolve_rel_and_root(f, root)
            line_count = len(f.read_text(encoding="utf-8").splitlines())
            if line_count > max_lines:
                errors.append(f"{rel}: file has {line_count} lines (exceeds limit of {max_lines})")
    return errors


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "paths",
        nargs="*",
        help="Files or directories to check (defaults to library and test sources); "
             "the selection must contain at least one source file",
    )
    parser.add_argument(
        "--check-simp",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Flag non-terminal bare `simp` calls in candidate modules (default: on, as in CI)",
    )
    parser.add_argument(
        "--max-lines",
        type=int,
        default=None,
        help="Optional maximum line count per Lean file",
    )
    parser.add_argument(
        "--added-only",
        action="store_true",
        help="Check only `.lean` files under CslibFrontier/ and CslibFrontierTests/ newly added "
             "since --base (renames excluded)",
    )
    parser.add_argument(
        "--base",
        default=None,
        help="Comparison ref for --added-only (default: origin/main)",
    )
    parser.add_argument(
        "--lines-only",
        action="store_true",
        help="Check only --max-lines on the selected files (skipping other hygiene checks)",
    )
    parser.add_argument("--check-metadata", action="store_true",
                        help="check bibliography and roadmaps, plus any explicitly selected sources")
    parser.add_argument("--jobs", type=int, default=None,
                        help="worker processes for large file batches (default: up to 8 CPUs)")
    args = parser.parse_args(argv)
    if args.added_only and args.paths:
        parser.error("--added-only does not combine with explicit paths")
    if args.base is not None and not args.added_only:
        parser.error("--base requires --added-only")
    if args.lines_only and args.max_lines is None:
        parser.error("--lines-only requires --max-lines")
    return args


def main(
    argv: list[str] | None = None,
    root: pathlib.Path = ROOT,
) -> int:
    args = parse_args(argv)

    root = root.resolve()
    if args.added_only:
        targets = added_lean_files(root, args.base or "origin/main")
    elif args.paths:
        targets = [pathlib.Path(p).resolve() for p in args.paths]
        target_roots: set[pathlib.Path] = set()
        for t in targets:
            if t.is_relative_to(root):
                rel_inside = t.relative_to(root)
                if rel_inside.parts and rel_inside.parts[0] in DEFAULT_TARGETS:
                    target_roots.add(root)
                    continue
                found = _find_repo_root(t, stop_at=root)
            else:
                found = _find_repo_root(t)
            if found is None:
                target_roots.clear()
                break
            target_roots.add(found)
        if len(target_roots) == 1:
            root = next(iter(target_roots))
    elif args.check_metadata:
        targets = []
    else:
        targets = [root / name for name in DEFAULT_TARGETS]

    full_selection = not args.paths and not args.added_only and not args.lines_only
    if args.lines_only:
        errors = check_line_counts(targets, root=root, max_lines=args.max_lines) if targets else []
        bibliography = (
            (root / "references.bib").read_text(encoding="utf-8") if args.check_metadata else ""
        )
    else:
        bibliography = (
            (root / "references.bib").read_text(encoding="utf-8")
            if targets or full_selection or args.check_metadata
            else ""
        )
        heartbeat_caps = load_heartbeat_allowlist(root / HEARTBEAT_LIMIT.allowlist_rel)
        rec_depth_caps = load_rec_depth_allowlist(root / REC_DEPTH_LIMIT.allowlist_rel)
        errors = check_paths(
            targets,
            root=root,
            check_simp=args.check_simp,
            max_lines=args.max_lines,
            bib_keys=bibliography_keys(bibliography),
            heartbeat_caps=heartbeat_caps,
            rec_depth_caps=rec_depth_caps,
            jobs=args.jobs,
        ) if targets else []
        if full_selection and not args.check_metadata:
            errors += check_extra_umbrella_imports(root=root)
            errors += check_heartbeat_allowlist_stale(heartbeat_caps, root=root)
            errors += check_rec_depth_allowlist_stale(rec_depth_caps, root=root)
    if full_selection or args.check_metadata:
        errors += check_bibliography(bibliography)
        errors += check_agents_size(root / "AGENTS.md")
        errors += check_subtree_agents_sizes(root)
        for roadmap in roadmap_files(root):
            errors += check_roadmap(roadmap.read_text(encoding="utf-8"),
                                    roadmap.relative_to(root).as_posix())
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    print("All hygiene checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
