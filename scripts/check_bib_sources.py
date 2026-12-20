#!/usr/bin/env python3
"""Cross-index `references.bib` (and optional `bib/*.bib` shards) with `manual/sources.md` (#9550).

Usage: python3 scripts/check_bib_sources.py [--check | --report]
           [--export-json FILE] [--summary-json]
           [--bib FILE] [--bib-dir DIR] [--sources FILE] [--sources-dir DIR] [--root DIR]

`references.bib` (together with any optional area shards under `bib/*.bib`) is the repository's
canonical citation database: module docstrings, the results registry (`CslibFrontierResults/`),
the guide (`guide/`), and the cryptographic assumptions inventory
(`manual/programs-crypto-and-probability/assumptions.md`) cite its keys directly.
`manual/sources.md` holds companion prose provenance and source-inspection reading notes for the
Operator's Manual, formatted one sentence per line (`scripts/sources_format.py`).

This script parses both files in pure Python stdlib, checks bibliography invariants, matches
`manual/sources.md` entries deterministically to `references.bib` keys, counts citing library
modules and results-registry entries, and exports a unified machine-readable bibliography JSON
for downstream documentation, domain maps, and source-audit tooling.

Modes:
* `--check` (default when no mode or `--export-json` is given): fast CI non-regression check.
  Verifies that `references.bib` parses cleanly with balanced braces/quotes, standard entry types,
  no duplicate fields within an entry, unique case-folded keys in sorted order, non-empty titles,
  well-formed years, DOIs, and arXiv `eprint` identifiers, and no unallowlisted duplicate DOIs,
  primary arXiv IDs, or IACR ePrint IDs; and that `manual/sources.md` has unique well-formed
  `<a id="key"></a>` / `## key` entries, valid explicit bibliography-key mentions, valid internal
  `#key` cross-references, and no new literature entry without a matching `references.bib` key.
* `--report`: prints a concise Markdown alignment, hygiene, and citation-coverage report and
  succeeds.
* `--export-json FILE` (or `-` for stdout): writes the unified bibliography JSON joining every
  `references.bib` entry's parsed metadata, edition/locator note, matched `manual/sources.md`
  reading notes, and citing `CslibFrontier/` module and `CslibFrontierResults/` result counts,
  alongside any unmatched `manual/sources.md` entries and summary statistics.
* `--summary-json`: prints the compact JSON summary object to stdout.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from collections.abc import Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import bib_loader  # noqa: E402
import check_hygiene as ch  # noqa: E402
import check_security_premises as csp  # noqa: E402
from lean_source import masks  # noqa: E402
import sources_format  # noqa: E402

DEFAULT_BIB = ROOT / "references.bib"
DEFAULT_BIB_DIR = ROOT / "bib"
DEFAULT_SOURCES = ROOT / "manual" / "sources.md"
ASSUMPTIONS_DOC = "manual/programs-crypto-and-probability/assumptions.md"

STANDARD_ENTRY_TYPES = frozenset({
    "article",
    "book",
    "booklet",
    "conference",
    "inbook",
    "incollection",
    "inproceedings",
    "manual",
    "mastersthesis",
    "misc",
    "online",
    "phdthesis",
    "proceedings",
    "report",
    "techreport",
    "unpublished",
})

# Legitimate multi-entry identifier pairs (for example, distinct parts sharing a volume DOI or
# separate conference and journal entries referencing a common preprint), mapped to justifications.
ALLOWED_DUPLICATE_DOIS: dict[str, str] = {}
ALLOWED_DUPLICATE_ARXIV: dict[str, str] = {}
ALLOWED_DUPLICATE_IACR: dict[str, str] = {}

# Pinned repository and toolchain documentation anchors in `manual/sources.md` that record
# software provenance rather than academic works in `references.bib`.
NON_BIB_SOURCE_ANCHORS = frozenset({
    "complexitylib",
    "cslib",
    "lean-validation",
    "mathlib",
})

# Pre-existing `manual/sources.md` literature entries that do not yet have a `references.bib`
# entry. New `manual/sources.md` entries must match `references.bib`; removing one of these once
# its BibTeX entry is added needs no edit to pass `--check` (and `--report` lists any stale IDs).
LEGACY_UNMATCHED_SOURCES = frozenset({
    "barrett26",
    "henson26",
    "liupass2022ccc",
})

ENTRY_HEADER_RE = re.compile(r"@([A-Za-z]+)\s*\{\s*([^,\s{}]+)\s*,")
FIELD_NAME_RE = re.compile(r"([A-Za-z][A-Za-z0-9_:-]*)\s*=\s*")
BARE_VALUE_RE = re.compile(r"[^,}\s]+")

DOI_FORMAT_RE = re.compile(r"^10\.\d{4,9}/[^\s]+$")
DOI_IN_TEXT_RE = re.compile(
    r"(?:https?://(?:dx\.)?doi\.org/|doi:\s*)(10\.\d{4,9}/[^\s,;<>\"'`]+)",
    re.I,
)
DOI_URL_RE = re.compile(r"^https?://(?:dx\.)?doi\.org/(10\.\d{4,9}/\S+)$", re.I)

ARXIV_CORE = r"(?:\d{4}\.\d{4,5}|[a-z]+(?:-[a-z]+)*(?:\.[a-z]+(?:-[a-z]+)*)?/\d{7})"
ARXIV_ID_RE = re.compile(rf"^({ARXIV_CORE})(v\d+)?$", re.I)
ARXIV_URL_RE = re.compile(
    rf"^https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|html)/({ARXIV_CORE})(v\d+)?(?:\.pdf)?/?$",
    re.I,
)
ARXIV_LOCATOR_RE = re.compile(
    rf"\blocators?\s+follow\s+arxiv:\s*({ARXIV_CORE})(v\d+)?\b",
    re.I,
)
ARXIV_IN_TEXT_RE = re.compile(
    rf"(?:arxiv[:/\s]+(?:abs/|pdf/|html/)?|10\.48550/arxiv\.)({ARXIV_CORE})(v\d+)?(?:\.pdf)?",
    re.I,
)

IACR_ID_RE = re.compile(r"^(?:19|20)\d{2}/\d+$")
IACR_IN_TEXT_RE = re.compile(r"eprint\.iacr\.org/((?:19|20)\d{2}/\d+)", re.I)
ECCC_IN_TEXT_RE = re.compile(
    r"(?:\bTR(\d{2,4})-(\d{1,4})\b|eccc\.weizmann\.ac\.il/(?:report/)?(?:19|20)?(\d{2})/(\d{1,4})\b)",
    re.I,
)
ISBN_IN_TEXT_RE = re.compile(r"\bISBN(?:-1[03])?[:\s]+([0-9Xx -]{10,20})")
URL_IN_TEXT_RE = re.compile(r"https?://[^\s<>)\"'`\]]+")
YEAR_RE = re.compile(r"^\d{4}$")
DATE_YEAR_RE = re.compile(r"^(\d{4})(?:-\d{2}(?:-\d{2})?)?$")
YEAR_IN_TEXT_RE = re.compile(r"\b((?:18|19|20)\d{2})\b")

SOURCE_ANCHOR_RE = re.compile(r'^<a id="([^"]+)"></a>$')
SOURCE_HEADING_RE = re.compile(r"^##\s+(\S.*)$")
EXPLICIT_BIB_KEY_RE = re.compile(
    r"(?:(?:bibliography|BibTeX|`?references\.bib`?)\s+keys?\s+`([A-Za-z][A-Za-z0-9_:-]*)`"
    r"|(?:^|[.(]\s*)Key\s+`([A-Za-z][A-Za-z0-9_:-]*)`)",
    re.M,
)
INTERNAL_SOURCE_LINK_RE = re.compile(r"\]\(#([A-Za-z0-9_:-]+)\)")
SOURCE_TITLE_SPAN_RE = re.compile(r'["“]([^"”\n]{5,})["”]|\*([^*\n]{5,})\*')
EDITION_SUFFIX_RE = re.compile(
    r"\s*(?:\((?:\d+(?:st|nd|rd|th)|first|second|third|fourth|fifth|revised)\s+ed(?:ition|\.)?\)"
    r"|,\s*(?:\d+(?:st|nd|rd|th)|first|second|third|fourth|fifth|revised)\s+ed(?:ition|\.)?)\s*$",
    re.I,
)

REGISTER_RESULT_RE = re.compile(r'\bregister_result\s+"([^"]+)"')
RESULT_PAPER_RE = re.compile(r"\bpaper\s*:=\s*([A-Za-z][A-Za-z0-9_:-]*)")

LBRACE_SENTINEL = "\x00"
RBRACE_SENTINEL = "\x01"
# Letter macros are matched with `(?![A-Za-z])` so `\l` never eats `\le`/`\leq`/`\log` and `\ne`
# never eats `\neg`/`\neq`.
LATEX_MACRO_SUBS: tuple[tuple[re.Pattern[str], str], ...] = tuple(
    (re.compile(rf"\\{re.escape(cmd)}(?![A-Za-z])"), repl)
    for cmd, repl in (
        ("leq", " <= "),
        ("le", " <= "),
        ("geq", " >= "),
        ("ge", " >= "),
        ("neq", " != "),
        ("ne", " != "),
        ("cdot", " · "),
        ("times", " × "),
        ("ldots", "..."),
        ("dots", "..."),
        ("ell", "l"),
        ("ss", "ss"),
        ("ae", "ae"),
        ("AE", "AE"),
        ("oe", "oe"),
        ("OE", "OE"),
        ("aa", "a"),
        ("AA", "A"),
        ("l", "l"),
        ("L", "L"),
        ("o", "o"),
        ("O", "O"),
    )
)
LATEX_PUNCT_SPECIALS = (
    (r"\\", " "),
    (r"\{", LBRACE_SENTINEL),
    (r"\}", RBRACE_SENTINEL),
    (r"\_", "_"),
    (r"\&", " and "),
    (r"\%", "%"),
    (r"\#", "#"),
    (r"\$", "$"),
    (r"\|", "||"),
    (r"\,", " "),
    (r"\:", " "),
    (r"\;", " "),
    (r"\!", ""),
    (r"\ ", " "),
    ("---", " "),
    ("--", "-"),
    ("~", " "),
)
# Symbol accents (`\'e`, `{\'E}`) may precede a bare letter; letter accents (`\v{S}`, `\c{c}`,
# `\v s`) require `{...}` or whitespace so multi-letter commands (`\cdot`, `\vee`, `\cap`, `\rho`,
# `\delta`) are never treated as accents.
# Dotless `\i` / `\j` inside accented macros such as `V\'{\i}ctor` or `Fra\"{\i}sse`.
LATEX_DOTLESS_IJ_RE = re.compile(r"\\([ij])(?![A-Za-z])")
LATEX_SYMBOL_ACCENT_RE = re.compile(r"""\\['"`^~=.](?:\s*\{([A-Za-z])\}|([A-Za-z]))""")
LATEX_LETTER_ACCENT_RE = re.compile(
    r"""\\[uvHcdbkr](?:\s*\{([A-Za-z])\}|\s+([A-Za-z])(?![A-Za-z]))"""
)
LATEX_HREF_RE = re.compile(r"\\href(?![A-Za-z])\s*\{")
LATEX_CMD_ARG_RE = re.compile(
    r"\\(?:url|emph|textit|textbf|textrm|textsf|texttt|textsc|text|mathrm|mathsf|mathbf"
    r"|mathcal|mathbb|mathit|operatorname)\s*\{([^{}]*)\}"
)
# Matches any remaining `\command` even before `_` or `^` (e.g. `$\ell_2$`, `$\log\log n$`).
LATEX_GENERIC_CMD_RE = re.compile(r"\\([A-Za-z]+)(?![A-Za-z])")


@dataclass(frozen=True)
class BibEntry:
    """A parsed BibTeX entry from `references.bib`."""

    key: str
    entry_type: str
    line: int
    title: str
    authors: tuple[str, ...]
    editors: tuple[str, ...]
    year: str
    venue: str
    publisher: str
    edition: str
    doi: str
    arxiv: str
    arxiv_version: str
    iacr: str
    eccc: str
    isbn: str
    url: str
    note: str
    locator_note: str
    fields: dict[str, str]
    source_file: str = "references.bib"


@dataclass(frozen=True)
class SourceEntry:
    """A parsed prose entry from `manual/sources.md`."""

    source_id: str
    heading: str
    line: int
    body: str
    sentences: tuple[str, ...]
    explicit_keys: tuple[str, ...]
    dois: tuple[str, ...]
    arxiv_ids: tuple[str, ...]
    iacr_ids: tuple[str, ...]
    eccc_ids: tuple[str, ...]
    isbns: tuple[str, ...]
    urls: tuple[str, ...]
    internal_refs: tuple[str, ...]
    checked_firsthand: bool
    source_file: str = "manual/sources.md"


@dataclass(frozen=True)
class SourceMatch:
    """A deterministic match from a `manual/sources.md` entry to a `references.bib` key."""

    source_id: str
    bib_key: str
    method: str
    evidence: str


@dataclass(frozen=True)
class CitationCounts:
    """Repository citations per `references.bib` key."""

    modules: dict[str, tuple[str, ...]] = field(default_factory=dict)
    results: dict[str, tuple[str, ...]] = field(default_factory=dict)
    guide_modules: dict[str, tuple[str, ...]] = field(default_factory=dict)
    assumptions: frozenset[str] = field(default_factory=frozenset)


@dataclass(frozen=True)
class IndexReport:
    """Full parsed, validated, and cross-indexed bibliography state."""

    bib_entries: list[BibEntry]
    source_entries: list[SourceEntry]
    matches: dict[str, SourceMatch]
    unmatched_non_bib: list[str]
    unmatched_legacy: list[str]
    unmatched_new: list[str]
    stale_legacy_allowlist: list[str]
    errors: list[str]
    warnings: list[str]
    citations: CitationCounts | None = None
    bib_files: tuple[str, ...] = ("references.bib",)
    sources_files: tuple[str, ...] = ("manual/sources.md",)


def _unwrap_href(s: str) -> str:
    """Replace 2-argument `\\href{url}{text}` with `text`, handling nested braces in linear time."""
    if r"\href" not in s:
        return s
    out: list[str] = []
    suppress_close_depths: list[int] = []
    depth, i, n = 0, 0, len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and s.startswith(r"\href", i):
            m = LATEX_HREF_RE.match(s, i)
            if m:
                arg1_depth, j = 1, m.end()
                while j < n and arg1_depth > 0:
                    if s[j] == "{":
                        arg1_depth += 1
                    elif s[j] == "}":
                        arg1_depth -= 1
                    j += 1
                if arg1_depth != 0:
                    out.append(s[i:])
                    break
                k = j
                while k < n and s[k].isspace():
                    k += 1
                if k < n and s[k] == "{":
                    suppress_close_depths.append(depth)
                    depth += 1
                    i = k + 1
                    continue
                out.append(s[m.end() : j - 1])
                i = j
                continue
        if ch == "{":
            depth += 1
            out.append(ch)
        elif ch == "}":
            if depth > 0:
                depth -= 1
                if suppress_close_depths and suppress_close_depths[-1] == depth:
                    suppress_close_depths.pop()
                    i += 1
                    continue
            out.append(ch)
        else:
            out.append(ch)
        i += 1
    return "".join(out)


def clean_latex(text: str) -> str:
    """Convert common BibTeX/LaTeX markup into readable plain text."""
    # Protect escaped literal braces (`\{`, `\}`) before unwrapping command/grouping braces.
    s = text.replace(r"\\", " ").replace(r"\{", LBRACE_SENTINEL).replace(r"\}", RBRACE_SENTINEL)
    s = _unwrap_href(s)
    for _ in range(3):
        updated = LATEX_CMD_ARG_RE.sub(r"\1", s)
        if updated == s:
            break
        s = updated
    s = LATEX_DOTLESS_IJ_RE.sub(r"\1", s)
    s = LATEX_SYMBOL_ACCENT_RE.sub(lambda m: m.group(1) or m.group(2), s)
    s = LATEX_LETTER_ACCENT_RE.sub(lambda m: m.group(1) or m.group(2), s)
    for pattern, repl in LATEX_MACRO_SUBS:
        s = pattern.sub(repl, s)
    for src, dst in LATEX_PUNCT_SPECIALS[3:]:
        s = s.replace(src, dst)
    # Keep remaining math/symbol command names (`\omega`, `\vee`, `\cap`), separating adjacent ones
    # such as `\log\log` -> `log log`.
    s = LATEX_GENERIC_CMD_RE.sub(
        lambda m: (
            (" " if m.start() > 0 and s[m.start() - 1].isalnum() else "") + m.group(1)
        ),
        s,
    )
    s = s.replace("$", "").replace("{", "").replace("}", "")
    s = s.replace(LBRACE_SENTINEL, "{").replace(RBRACE_SENTINEL, "}")
    s = re.sub(r"\s+([,;:?)\]]|!(?!=)|\.(?!\.))", r"\1", s)
    s = re.sub(r"([(\[])\s+", r"\1", s)
    return " ".join(s.split())


UNICODE_FOLDS = str.maketrans({
    "–": "-",
    "—": " ",
    "−": "-",
    "·": " ",
    "ø": "o",
    "Ø": "O",
    "ł": "l",
    "Ł": "L",
    "đ": "d",
    "Đ": "D",
    "ß": "ss",
    "æ": "ae",
    "Æ": "AE",
    "œ": "oe",
    "Œ": "OE",
})


def fold_ascii(text: str) -> str:
    """Strip combining accents and fold non-decomposing Latin letters and dashes to ASCII."""
    decomposed = unicodedata.normalize("NFKD", text.translate(UNICODE_FOLDS))
    return "".join(ch for ch in decomposed if not unicodedata.combining(ch))


def normalize_title(text: str, *, strip_edition: bool = False) -> str:
    """Canonical lowercase alphanumeric title key for deterministic matching."""
    cleaned = fold_ascii(clean_latex(text))
    if strip_edition:
        cleaned = EDITION_SUFFIX_RE.sub("", cleaned)
    cleaned = cleaned.lower().replace("&", " and ")
    return re.sub(r"[^a-z0-9]+", " ", cleaned).strip()


def normalize_doi(raw: str) -> str:
    """Canonical lowercase DOI (`10.xxxx/...`) without URL prefix or LaTeX `\\_`."""
    d = raw.strip().replace(r"\_", "_").replace("{", "").replace("}", "")
    d = re.sub(r"^https?://(?:dx\.)?doi\.org/", "", d, flags=re.I)
    d = re.sub(r"^doi:\s*", "", d, flags=re.I)
    return d.rstrip(".,;:)`").lower()


def normalize_isbn(raw: str) -> str:
    """Digits (plus trailing X) of an ISBN-10 or ISBN-13, normalized to ISBN-10 core if needed."""
    digits = re.sub(r"[^0-9Xx]", "", raw).upper()
    if len(digits) == 13 and digits.startswith("978"):
        return digits[3:12]  # 9-digit book identifier shared between ISBN-10 and 978 ISBN-13
    if len(digits) == 10:
        return digits[:9]
    return digits


def normalize_eccc(match: re.Match[str]) -> str:
    """Canonical ECCC identifier `YY-NNN` (two-digit year, unpadded report number)."""
    yr = match.group(1) or match.group(3)
    num = match.group(2) or match.group(4)
    return f"{yr[-2:]}-{int(num)}"


def normalize_url(raw: str) -> str:
    """Canonical host/path URL key (scheme, `www.`, and trailing slash stripped)."""
    u = raw.strip().rstrip(".,;:)>\"'`]")
    u = re.sub(r"^https?://(?:www\.)?", "", u, flags=re.I).rstrip("/")
    return u.lower()


def split_people(raw: str) -> tuple[str, ...]:
    """Split a BibTeX `author` or `editor` field on brace-depth-0 ` and `, keeping braced
    corporate names such as `{{National Institute of Standards and Technology}}` intact."""
    if not raw.strip():
        return ()
    parts: list[str] = []
    depth, start, i, n = 0, 0, 0, len(raw)
    while i < n:
        ch = raw[i]
        if ch == "\\" and i + 1 < n and raw[i + 1] in "\\{}":
            i += 2
            continue
        if ch == "{":
            depth += 1
            i += 1
            continue
        if ch == "}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if (
            depth == 0
            and ch.isspace()
            and raw[i + 1 : i + 4].lower() == "and"
            and i + 4 < n
            and raw[i + 4].isspace()
        ):
            cleaned = clean_latex(raw[start:i])
            if cleaned:
                parts.append(cleaned)
            i += 5
            while i < n and raw[i].isspace():
                i += 1
            start = i
            continue
        i += 1
    tail = clean_latex(raw[start:])
    if tail:
        parts.append(tail)
    return tuple(parts)


def clean_url(text: str) -> str:
    """Unwrap LaTeX escapes in a URL while preserving literal `~` and `_`."""
    s = (
        text.strip()
        .replace(r"\_", "_")
        .replace(r"\&", "&")
        .replace(r"\%", "%")
        .replace(r"\#", "#")
        .replace(r"\~{}", "~")
        .replace(r"\textasciitilde{}", "~")
        .replace(r"\textasciitilde", "~")
    )
    s = re.sub(r"^\\url\s*\{([^{}]*)\}$", r"\1", s)
    s = s.replace("{", "").replace("}", "")
    return "".join(s.split())


def extract_urls(raw_field: str) -> list[str]:
    """Extract URLs from a raw BibTeX field without breaking `~` paths."""
    unwrapped = re.sub(r"\\url\s*\{([^{}]*)\}", r"\1", raw_field)
    unwrapped = (
        unwrapped.replace(r"\_", "_")
        .replace(r"\&", "&")
        .replace(r"\%", "%")
        .replace(r"\#", "#")
        .replace(r"\~{}", "~")
        .replace(r"\textasciitilde{}", "~")
        .replace(r"\textasciitilde", "~")
    )
    return [m.group(0).rstrip("}") for m in URL_IN_TEXT_RE.finditer(unwrapped)]


def person_surname(person: str) -> str:
    """Normalized surname phrase for author verification in title+author+year matching."""
    folded = fold_ascii(person).strip()
    if "," in folded:
        surname = folded.split(",", 1)[0]
    else:
        tokens = folded.split()
        surname = tokens[-1] if tokens else ""
    return re.sub(r"[^a-z0-9]+", " ", surname.lower()).strip()


def extract_locator_note(note: str, edition: str) -> str:
    """Extract locator/version/edition guidance from a BibTeX entry."""
    parts: list[str] = []
    if edition:
        parts.append(f"edition: {edition}")
    if note and any(
        kw in note.lower()
        for kw in ("locator", "numbering", "edition", "version", "draft", "eccc", "eprint", "arxiv", "section", "page", "commit", "revision")
    ):
        parts.append(note)
    return "; ".join(parts)


def parse_bibtex(text: str, rel: str = "references.bib") -> tuple[list[BibEntry], list[str]]:
    """Parse all BibTeX entries in `text` and collect syntax and field-format errors."""
    entries: list[BibEntry] = []
    errors: list[str] = []
    pos, size = 0, len(text)
    newlines = [m.start() for m in re.finditer("\n", text)]

    def line_at(offset: int) -> int:
        return bisect_right(newlines, offset - 1) + 1

    def skip_ws_and_comments(idx: int) -> int:
        while idx < size:
            if text[idx].isspace():
                idx += 1
            elif text[idx] == "%":
                nl = text.find("\n", idx)
                idx = size if nl == -1 else nl + 1
            else:
                break
        return idx

    while pos < size:
        pos = skip_ws_and_comments(pos)
        if pos >= size:
            break
        line = line_at(pos)
        if text[pos] != "@":
            snippet = text[pos : pos + 40].splitlines()[0]
            errors.append(f"{rel}:{line}: unexpected text outside BibTeX entry: {snippet!r}")
            next_at = text.find("\n@", pos)
            pos = size if next_at == -1 else next_at + 1
            continue
        header = ENTRY_HEADER_RE.match(text, pos)
        if not header:
            snippet = text[pos : pos + 50].splitlines()[0]
            errors.append(f"{rel}:{line}: malformed entry header: {snippet!r}")
            next_at = text.find("\n@", pos + 1)
            pos = size if next_at == -1 else next_at + 1
            continue

        entry_type = header.group(1).lower()
        key = header.group(2)
        if entry_type not in STANDARD_ENTRY_TYPES:
            errors.append(f"{rel}:{line}: entry `{key}` has non-standard type `@{entry_type}`")

        cur = header.end()
        fields: dict[str, str] = {}
        closed = False
        aborted = False
        while cur < size:
            cur = skip_ws_and_comments(cur)
            if cur >= size:
                break
            if text[cur] == "}":
                cur += 1
                closed = True
                break
            fmatch = FIELD_NAME_RE.match(text, cur)
            if not fmatch:
                fline = line_at(cur)
                snippet = text[cur : cur + 40].splitlines()[0]
                errors.append(f"{rel}:{fline}: entry `{key}` has malformed field syntax: {snippet!r}")
                next_at = text.find("\n@", cur)
                cur = size if next_at == -1 else next_at + 1
                aborted = True
                break
            fname = fmatch.group(1).lower()
            fline = line_at(cur)
            cur = fmatch.end()
            if cur >= size:
                errors.append(f"{rel}:{fline}: entry `{key}` ends mid-field `{fname}`")
                aborted = True
                break
            if text[cur] == "{":
                depth, scan = 1, cur + 1
                while scan < size and depth > 0:
                    ch = text[scan]
                    if ch == "\\" and scan + 1 < size and text[scan + 1] in "\\{}":
                        scan += 2
                        continue
                    if ch == "{":
                        depth += 1
                    elif ch == "}":
                        depth -= 1
                    scan += 1
                if depth != 0:
                    errors.append(f"{rel}:{fline}: entry `{key}` has unbalanced braces in `{fname}`")
                    cur = size
                    aborted = True
                    break
                raw_val = text[cur + 1 : scan - 1]
                cur = scan
            elif text[cur] == '"':
                depth, scan, found_quote = 0, cur + 1, False
                while scan < size:
                    ch = text[scan]
                    if ch == "\\" and scan + 1 < size:
                        scan += 2
                        continue
                    if ch == "{":
                        depth += 1
                    elif ch == "}":
                        if depth == 0:
                            break
                        depth -= 1
                    elif ch == '"' and depth == 0:
                        found_quote = True
                        break
                    scan += 1
                if not found_quote:
                    errors.append(f"{rel}:{fline}: entry `{key}` has unclosed quote in `{fname}`")
                    cur = size
                    aborted = True
                    break
                raw_val = text[cur + 1 : scan]
                cur = scan + 1
            else:
                bmatch = BARE_VALUE_RE.match(text, cur)
                if not bmatch:
                    errors.append(f"{rel}:{fline}: entry `{key}` has empty value for `{fname}`")
                    aborted = True
                    break
                raw_val = bmatch.group(0)
                cur = bmatch.end()

            norm_val = " ".join(raw_val.split())
            if fname in fields:
                errors.append(f"{rel}:{fline}: entry `{key}` repeats field `{fname}`")
            fields[fname] = norm_val

            cur = skip_ws_and_comments(cur)
            if cur < size and text[cur] == ",":
                cur += 1
            elif cur < size and text[cur] != "}":
                sline = line_at(cur)
                errors.append(f"{rel}:{sline}: entry `{key}` is missing a comma after `{fname}`")

        if not closed and not aborted:
            errors.append(f"{rel}:{line}: entry `{key}` is missing its closing `}}`")
        pos = cur

        entries.append(_build_bib_entry(key, entry_type, line, fields, rel, errors))

    # Check unique case-folded keys and alphabetical sort order.
    seen_keys: dict[str, tuple[str, int]] = {}
    for entry in entries:
        folded = entry.key.casefold()
        if folded in seen_keys:
            first_key, first_line = seen_keys[folded]
            errors.append(
                f"{rel}:{entry.line}: duplicate key `{entry.key}` "
                f"(conflicts with `{first_key}` at line {first_line})"
            )
        else:
            seen_keys[folded] = (entry.key, entry.line)
    for prev, curr in zip(entries, entries[1:]):
        if curr.key.casefold() < prev.key.casefold():
            errors.append(
                f"{rel}:{curr.line}: entry `{curr.key}` comes after `{prev.key}`; "
                "keep entries sorted case-insensitively by key"
            )

    return entries, errors


def discover_bib_files(
    root: Path = ROOT,
    bib_path: Path | None = None,
    bib_dir: Path | None = None,
) -> tuple[list[Path], list[str]]:
    """Discover `references.bib` plus sorted `bib/*.bib` shards under `root`."""
    return bib_loader.discover_bib_files(root=root, bib_path=bib_path, bib_dir=bib_dir)


def parse_bibtex_files(
    bib_files: Sequence[Path],
    *,
    root: Path = ROOT,
) -> tuple[list[BibEntry], list[str]]:
    """Parse one or more BibTeX files, enforcing per-file order and global key uniqueness.

    Each file is validated independently by `parse_bibtex` (syntax, field formats, intra-file
    uniqueness, and case-insensitive key sorting). Merged entries are checked for cross-file
    case-folded duplicate keys and returned in deterministic case-insensitive key order.
    """
    all_entries: list[BibEntry] = []
    errors: list[str] = []
    seen_global: dict[str, BibEntry] = {}

    for path in bib_files:
        rel = path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)
        entries, file_errors = parse_bibtex(path.read_text(encoding="utf-8"), rel=rel)
        errors.extend(file_errors)
        for entry in entries:
            folded = entry.key.casefold()
            prev = seen_global.get(folded)
            if prev is None:
                seen_global[folded] = entry
            elif prev.source_file != entry.source_file:
                errors.append(
                    f"{entry.source_file}:{entry.line}: duplicate key `{entry.key}` "
                    f"(conflicts with `{prev.key}` in {prev.source_file}:{prev.line})"
                )
        all_entries.extend(entries)

    all_entries.sort(key=lambda e: (e.key.casefold(), e.key, e.source_file, e.line))
    return all_entries, errors


def _build_bib_entry(
    key: str,
    entry_type: str,
    line: int,
    fields: dict[str, str],
    rel: str,
    errors: list[str],
) -> BibEntry:
    raw_title = fields.get("title", "")
    title = clean_latex(raw_title)
    if not title:
        errors.append(f"{rel}:{line}: entry `{key}` is missing a non-empty `title`")

    year = ""
    if "year" in fields:
        y = fields["year"].strip()
        if not YEAR_RE.fullmatch(y):
            errors.append(f"{rel}:{line}: entry `{key}` has malformed `year` `{y}` (expected YYYY)")
        year = y
    elif "date" in fields:
        dm = DATE_YEAR_RE.fullmatch(fields["date"].strip())
        if not dm:
            errors.append(
                f"{rel}:{line}: entry `{key}` has malformed `date` `{fields['date']}`"
            )
        else:
            year = dm.group(1)

    url = clean_url(fields["url"]) if "url" in fields else ""

    # Validate and normalize DOI.
    doi = ""
    if "doi" in fields:
        raw_doi = fields["doi"].strip()
        unescaped = raw_doi.replace(r"\_", "_")
        if raw_doi.lower().startswith(("http://", "https://", "doi:")):
            errors.append(
                f"{rel}:{line}: entry `{key}` has URL/prefix in `doi` (`{raw_doi}`); "
                "write the bare `10.xxxx/...` identifier"
            )
        elif not DOI_FORMAT_RE.fullmatch(unescaped):
            errors.append(f"{rel}:{line}: entry `{key}` has malformed `doi` `{raw_doi}`")
        doi = normalize_doi(raw_doi)
    elif url and (um := DOI_URL_RE.fullmatch(url)):
        doi = normalize_doi(um.group(1))

    # Validate and extract the entry's own primary arXiv identifier.
    arxiv, arxiv_version = "", ""
    eprint = fields.get("eprint", "").strip()
    archive_prefix = fields.get("archiveprefix", fields.get("eprinttype", "")).strip().lower()
    if archive_prefix == "arxiv":
        if not eprint:
            errors.append(f"{rel}:{line}: entry `{key}` sets `archivePrefix = arXiv` without `eprint`")
        elif eprint.lower().startswith("arxiv:"):
            errors.append(
                f"{rel}:{line}: entry `{key}` includes `arXiv:` prefix in `eprint` (`{eprint}`); "
                "write the bare identifier"
            )
        else:
            am = ARXIV_ID_RE.fullmatch(eprint)
            if not am:
                errors.append(f"{rel}:{line}: entry `{key}` has malformed arXiv `eprint` `{eprint}`")
            else:
                arxiv = am.group(1).lower()
                arxiv_version = (am.group(2) or "").lower()
    elif eprint and not archive_prefix and (am := ARXIV_ID_RE.fullmatch(eprint)):
        arxiv = am.group(1).lower()
        arxiv_version = (am.group(2) or "").lower()

    if not arxiv and url and (um := ARXIV_URL_RE.fullmatch(url)):
        arxiv = um.group(1).lower()
        arxiv_version = (um.group(2) or "").lower()
    elif not arxiv and doi.startswith("10.48550/arxiv."):
        suffix = doi.removeprefix("10.48550/arxiv.")
        if am := ARXIV_ID_RE.fullmatch(suffix):
            arxiv = am.group(1).lower()
            arxiv_version = (am.group(2) or "").lower()
    elif not arxiv and "note" in fields and (nm := ARXIV_LOCATOR_RE.search(fields["note"])):
        arxiv = nm.group(1).lower()
        arxiv_version = (nm.group(2) or "").lower()

    if arxiv and not arxiv_version and "note" in fields:
        for nm in ARXIV_IN_TEXT_RE.finditer(fields["note"]):
            if nm.group(1).lower() == arxiv and nm.group(2):
                arxiv_version = nm.group(2).lower()
                break

    # Extract IACR ePrint ID.
    iacr = ""
    if eprint and (archive_prefix == "iacr" or (not archive_prefix and IACR_ID_RE.fullmatch(eprint))):
        iacr = eprint
    else:
        for fn in ("url", "howpublished"):
            if fn in fields and (im := IACR_IN_TEXT_RE.search(fields[fn])):
                iacr = im.group(1)
                break
        if not iacr and "note" in fields:
            # Avoid taking another paper's IACR ID when note says "Cited by ...".
            note_l = fields["note"].lower()
            if "cited by" not in note_l and "linked from" not in note_l:
                if im := IACR_IN_TEXT_RE.search(fields["note"]):
                    iacr = im.group(1)

    # Extract ECCC report identifier.
    eccc = ""
    inst = fields.get("institution", "").lower()
    if ("electronic colloquium on computational complexity" in inst or "eccc" in inst) and "number" in fields:
        if em := ECCC_IN_TEXT_RE.search(fields["number"]):
            eccc = normalize_eccc(em)
    if not eccc:
        for fn in ("url", "howpublished", "note"):
            if fn in fields and (em := ECCC_IN_TEXT_RE.search(fields[fn])):
                eccc = normalize_eccc(em)
                break

    isbn = normalize_isbn(fields["isbn"]) if "isbn" in fields else ""
    venue_raw = (
        fields.get("journal")
        or fields.get("booktitle")
        or fields.get("series")
        or fields.get("institution")
        or fields.get("school")
        or fields.get("howpublished")
        or ""
    )
    venue = clean_latex(venue_raw)
    publisher = clean_latex(fields.get("publisher", ""))
    edition = clean_latex(fields.get("edition", ""))
    note = clean_latex(fields.get("note", ""))

    return BibEntry(
        key=key,
        entry_type=entry_type,
        line=line,
        title=title,
        authors=split_people(fields.get("author", "")),
        editors=split_people(fields.get("editor", "")),
        year=year,
        venue=venue,
        publisher=publisher,
        edition=edition,
        doi=doi,
        arxiv=arxiv,
        arxiv_version=arxiv_version,
        iacr=iacr,
        eccc=eccc,
        isbn=isbn,
        url=url,
        note=note,
        locator_note=extract_locator_note(note, edition),
        fields=fields,
        source_file=rel,
    )


def check_bib_duplicates(
    entries: list[BibEntry],
    rel: str = "references.bib",
    allowed_dois: dict[str, str] = ALLOWED_DUPLICATE_DOIS,
    allowed_arxiv: dict[str, str] = ALLOWED_DUPLICATE_ARXIV,
    allowed_iacr: dict[str, str] = ALLOWED_DUPLICATE_IACR,
) -> tuple[list[str], list[str]]:
    """Report duplicate DOIs, primary arXiv IDs, and IACR ePrint IDs across `entries`."""
    errors: list[str] = []
    warnings: list[str] = []

    by_doi: dict[str, list[BibEntry]] = defaultdict(list)
    by_arxiv: dict[str, list[BibEntry]] = defaultdict(list)
    by_iacr: dict[str, list[BibEntry]] = defaultdict(list)
    for entry in entries:
        if entry.doi:
            by_doi[entry.doi].append(entry)
        if entry.arxiv:
            by_arxiv[entry.arxiv].append(entry)
        if entry.iacr:
            by_iacr[entry.iacr].append(entry)

    for label, index, allowed, allowlist_name in (
        ("DOI", by_doi, allowed_dois, "ALLOWED_DUPLICATE_DOIS"),
        ("arXiv ID", by_arxiv, allowed_arxiv, "ALLOWED_DUPLICATE_ARXIV"),
        ("IACR ePrint", by_iacr, allowed_iacr, "ALLOWED_DUPLICATE_IACR"),
    ):
        for ident, group in sorted(index.items()):
            if len(group) > 1:
                keys = ", ".join(
                    f"`{e.key}` ({e.source_file}:L{e.line})"
                    if e.source_file != rel
                    else f"`{e.key}` (L{e.line})"
                    for e in group
                )
                if ident in allowed:
                    warnings.append(f"{rel}: allowlisted duplicate {label} `{ident}`: {keys}")
                else:
                    errors.append(
                        f"{rel}: duplicate {label} `{ident}` shared by {keys}; merge the "
                        "duplicate entry, remove the redundant preprint identifier from one "
                        "entry, or add a justified multi-part/conference+journal allowlist entry "
                        f"to `{allowlist_name}` in scripts/check_bib_sources.py"
                    )
        for ident in sorted(allowed):
            if len(index.get(ident, ())) <= 1:
                warnings.append(f"{rel}: stale allowlisted duplicate {label} `{ident}`")

    return errors, warnings


def parse_sources_md(text: str, rel: str = "manual/sources.md") -> tuple[list[SourceEntry], list[str]]:
    """Parse `manual/sources.md` entries (`<a id="key"></a>` followed by `## key` and body)."""
    lines = text.splitlines()
    errors: list[str] = []
    anchors: list[tuple[int, str]] = []
    seen: dict[str, int] = {}

    for idx, line in enumerate(lines):
        m = SOURCE_ANCHOR_RE.fullmatch(line)
        if m:
            sid = m.group(1)
            if sid in seen:
                errors.append(
                    f"{rel}:{idx + 1}: duplicate source anchor `{sid}` (first at line {seen[sid]})"
                )
            else:
                seen[sid] = idx + 1
            anchors.append((idx, sid))
        elif "<a id=" in line:
            errors.append(f"{rel}:{idx + 1}: anchor tag must sit alone on its own line")

    entries: list[SourceEntry] = []
    for pos, (start, sid) in enumerate(anchors):
        end = anchors[pos + 1][0] if pos + 1 < len(anchors) else len(lines)
        heading = ""
        if start + 1 >= end or not (hm := SOURCE_HEADING_RE.fullmatch(lines[start + 1])):
            errors.append(f"{rel}:{start + 1}: anchor `{sid}` must be followed by `## {sid}`")
            body_lines = lines[start + 1 : end]
        else:
            heading = hm.group(1).strip()
            if heading != sid:
                errors.append(
                    f"{rel}:{start + 2}: heading `## {heading}` does not match anchor `{sid}`"
                )
            body_lines = lines[start + 2 : end]

        while body_lines and not body_lines[0].strip():
            body_lines = body_lines[1:]
        while body_lines and not body_lines[-1].strip():
            body_lines = body_lines[:-1]
        body = "\n".join(body_lines)
        if not body.strip():
            errors.append(f"{rel}:{start + 1}: source entry `{sid}` has an empty body")

        sentences = tuple(s.strip() for s in body_lines if s.strip())
        # Bibliographic header lines come before secondary "Cited in..." / related-paper notes.
        bib_head = "\n".join(sentences[:4])

        explicit = tuple(
            dict.fromkeys(m.group(1) or m.group(2) for m in EXPLICIT_BIB_KEY_RE.finditer(body))
        )
        # Put header identifiers first so an entry matches its own DOI/arXiv before any related work
        # mentioned later in its provenance prose.
        dois = tuple(
            dict.fromkeys(
                normalize_doi(m.group(1))
                for src in (bib_head, body)
                for m in DOI_IN_TEXT_RE.finditer(src)
            )
        )
        arxivs = tuple(
            dict.fromkeys(
                m.group(1).lower()
                for src in (bib_head, body)
                for m in ARXIV_IN_TEXT_RE.finditer(src)
            )
        )
        iacrs = tuple(
            dict.fromkeys(
                m.group(1)
                for src in (bib_head, body)
                for m in IACR_IN_TEXT_RE.finditer(src)
            )
        )
        ecccs = tuple(
            dict.fromkeys(
                normalize_eccc(m)
                for src in (bib_head, body)
                for m in ECCC_IN_TEXT_RE.finditer(src)
            )
        )
        isbns = tuple(
            dict.fromkeys(normalize_isbn(m.group(1)) for m in ISBN_IN_TEXT_RE.finditer(body))
        )
        urls = tuple(
            dict.fromkeys(
                u
                for src in (bib_head, body)
                for m in URL_IN_TEXT_RE.finditer(src)
                if not any(
                    host in (u := normalize_url(m.group(0)))
                    for host in ("doi.org/", "arxiv.org/", "eprint.iacr.org/", "github.com/cslib-community/cslib-frontier/issues/", "github.com/cslib-community/cslib-frontier/pull/")
                )
            )
        )
        internal_refs = tuple(
            dict.fromkeys(m.group(1) for m in INTERNAL_SOURCE_LINK_RE.finditer(body))
        )
        body_lower = body.lower()
        not_inspected = any(
            phrase in body_lower
            for phrase in (
                "not inspected",
                "metadata only",
                "locators remain unverified",
                "secondary search summaries",
                "secondary course material",
                "bibliographic metadata taken from",
                "was unavailable",
            )
        )
        checked_firsthand = not not_inspected and any(
            phrase in body_lower
            for phrase in (
                "checked firsthand",
                "checked against",
                "inspected the",
                "read in the",
                "source (`",
                "sha-256",
            )
        )

        entries.append(
            SourceEntry(
                source_id=sid,
                heading=heading,
                line=start + 1,
                body=body,
                sentences=sentences,
                explicit_keys=explicit,
                dois=dois,
                arxiv_ids=arxivs,
                iacr_ids=iacrs,
                eccc_ids=ecccs,
                isbns=isbns,
                urls=urls,
                internal_refs=internal_refs,
                checked_firsthand=checked_firsthand,
                source_file=rel,
            )
        )

    known_ids = {e.source_id for e in entries}
    for entry in entries:
        for ref in entry.internal_refs:
            if ref not in known_ids:
                errors.append(
                    f"{rel}:{entry.line}: source entry `{entry.source_id}` links to missing "
                    f"anchor `#{ref}`"
                )

    return entries, errors


def discover_sources_files(
    root: Path = ROOT,
    sources_path: Path | None = None,
    sources_dir: Path | None = None,
) -> tuple[list[Path], list[str]]:
    """Discover `manual/sources.md` plus sorted flat `manual/sources/*.md` shards under `root`."""
    return sources_format.discover_sources_files(
        root=root, sources_path=sources_path, sources_dir=sources_dir
    )


def parse_sources_md_files(
    sources_files: Sequence[Path],
    *,
    root: Path = ROOT,
) -> tuple[list[SourceEntry], list[str]]:
    """Parse one or more sources Markdown files, enforcing global unique `<a id="...">` keys."""
    all_entries: list[SourceEntry] = []
    errors: list[str] = []
    seen_global: dict[str, SourceEntry] = {}

    for path in sources_files:
        rel = path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)
        entries, file_errors = parse_sources_md(path.read_text(encoding="utf-8"), rel=rel)
        errors.extend(file_errors)
        for entry in entries:
            prev = seen_global.get(entry.source_id)
            if prev is None:
                seen_global[entry.source_id] = entry
            elif prev.source_file != entry.source_file:
                errors.append(
                    f"{entry.source_file}:{entry.line}: duplicate source anchor `{entry.source_id}` "
                    f"(conflicts with {prev.source_file}:{prev.line})"
                )
        all_entries.extend(entries)

    return all_entries, errors


def _author_matches(bib: BibEntry, header_folded: str) -> bool:
    """Whether `bib`'s first author/editor surname appears in the source entry's opening line(s)."""
    people = bib.authors or bib.editors
    if not people:
        return True
    surname = person_surname(people[0])
    if not surname:
        return True
    words = re.sub(r"[^a-z0-9]+", " ", header_folded).strip()
    return f" {surname} " in f" {words} "


def match_sources_to_bib(
    bib_entries: list[BibEntry],
    source_entries: list[SourceEntry],
    sources_rel: str = "manual/sources.md",
) -> tuple[dict[str, SourceMatch], list[str]]:
    """Deterministically match `manual/sources.md` entries to `references.bib` keys.

    Signal precedence (most specific first):
    1. Explicit bibliography-key declaration in the entry (``Key `Foo` `` / ``bibliography key `Foo` ``).
    2. Primary DOI on the entry's bibliographic header line(s).
    3. Primary arXiv ID on the entry's bibliographic header line(s).
    4. Exact case-folded key equality (`source_id.casefold() == bib_key.casefold()`).
    5. Primary IACR ePrint or ECCC report number on the header line(s).
    6. Exact ISBN match (normalizing ISBN-10 and 978 ISBN-13).
    7. Exact canonical URL match (author page, MathNet, NIST/RFC/spec URL, repo commit).
    8. Normalized title + first-author surname + year (with edition-suffix fallback).
    9. Normalized title + first-author surname (for preprint/journal year offsets of <= 2 years).
    """
    errors: list[str] = []
    bib_by_key = {e.key: e for e in bib_entries}
    bib_by_folded = {e.key.casefold(): e.key for e in bib_entries}
    by_doi: dict[str, list[BibEntry]] = defaultdict(list)
    by_arxiv: dict[str, list[BibEntry]] = defaultdict(list)
    by_iacr: dict[str, list[BibEntry]] = defaultdict(list)
    by_eccc: dict[str, list[BibEntry]] = defaultdict(list)
    by_isbn: dict[str, list[BibEntry]] = defaultdict(list)
    by_url: dict[str, list[BibEntry]] = defaultdict(list)
    by_title: dict[str, list[BibEntry]] = defaultdict(list)
    by_base_title: dict[str, list[BibEntry]] = defaultdict(list)

    for entry in bib_entries:
        if entry.doi:
            by_doi[entry.doi].append(entry)
        if entry.arxiv:
            by_arxiv[entry.arxiv].append(entry)
        if entry.iacr:
            by_iacr[entry.iacr].append(entry)
        if entry.eccc:
            by_eccc[entry.eccc].append(entry)
        if entry.isbn:
            by_isbn[entry.isbn].append(entry)
        for field_name in ("url", "note", "howpublished"):
            for raw_u in extract_urls(entry.fields.get(field_name, "")):
                u = normalize_url(raw_u)
                if not any(h in u for h in ("doi.org/", "arxiv.org/", "eprint.iacr.org/")):
                    if entry not in by_url[u]:
                        by_url[u].append(entry)
        nt = normalize_title(entry.title)
        if nt:
            by_title[nt].append(entry)
        bt = normalize_title(entry.title, strip_edition=True)
        if bt:
            by_base_title[bt].append(entry)

    matches: dict[str, SourceMatch] = {}
    for src in source_entries:
        src_loc = (
            src.source_file
            if src.source_file
            and (src.source_file != "manual/sources.md" or sources_rel == "manual/sources.md")
            else sources_rel
        )
        for exp_key in src.explicit_keys:
            if exp_key not in bib_by_key:
                errors.append(
                    f"{src_loc}:{src.line}: entry `{src.source_id}` names bibliography key "
                    f"`{exp_key}`, which is not in references.bib"
                )
        if src.source_id in NON_BIB_SOURCE_ANCHORS:
            continue

        header_text = "\n".join(src.sentences[:4])
        author_line = fold_ascii(src.sentences[0]).lower() if src.sentences else ""
        header_dois = [normalize_doi(m.group(1)) for m in DOI_IN_TEXT_RE.finditer(header_text)]
        header_arxiv = [m.group(1).lower() for m in ARXIV_IN_TEXT_RE.finditer(header_text)]
        header_iacr = [m.group(1) for m in IACR_IN_TEXT_RE.finditer(header_text)]
        header_eccc = [normalize_eccc(m) for m in ECCC_IN_TEXT_RE.finditer(header_text)]
        years = set(YEAR_IN_TEXT_RE.findall(header_text))
        title_spans = [m.group(1) or m.group(2) for m in SOURCE_TITLE_SPAN_RE.finditer(header_text)]

        def record(key: str, method: str, evidence: str) -> None:
            matches[src.source_id] = SourceMatch(src.source_id, key, method, evidence)

        valid_explicit = [k for k in src.explicit_keys if k in bib_by_key]
        if valid_explicit:
            record(valid_explicit[0], "explicit_key", valid_explicit[0])
            continue
        if hit := next((by_doi[d][0].key for d in header_dois if d in by_doi), None):
            d = next(d for d in header_dois if d in by_doi)
            record(hit, "doi", d)
            continue
        if hit := next((by_arxiv[a][0].key for a in header_arxiv if a in by_arxiv), None):
            a = next(a for a in header_arxiv if a in by_arxiv)
            record(hit, "arxiv", a)
            continue
        if src.source_id.casefold() in bib_by_folded:
            k = bib_by_folded[src.source_id.casefold()]
            record(k, "key", k)
            continue
        if hit := next((by_iacr[x][0].key for x in header_iacr if x in by_iacr), None):
            x = next(x for x in header_iacr if x in by_iacr)
            record(hit, "iacr", x)
            continue
        if hit := next((by_eccc[x][0].key for x in header_eccc if x in by_eccc), None):
            x = next(x for x in header_eccc if x in by_eccc)
            record(hit, "eccc", f"TR{x}")
            continue
        url_match = next(
            (
                (cand.key, u)
                for u in src.urls
                for cand in by_url.get(u, ())
                if len(by_url[u]) == 1 or _author_matches(cand, author_line)
            ),
            None,
        )
        if url_match is not None:
            record(url_match[0], "url", url_match[1])
            continue

        # Normalized title + first-line author + year (exact title first, then edition-stripped).
        matched_title = False
        for strip_ed, index in ((False, by_title), (True, by_base_title)):
            for span in title_spans:
                nt = normalize_title(span, strip_edition=strip_ed)
                for cand in index.get(nt, ()):
                    if cand.year in years and _author_matches(cand, author_line):
                        record(cand.key, "title_author_year", f"{cand.title} ({cand.year})")
                        matched_title = True
                        break
                if matched_title:
                    break
            if matched_title:
                break
        if matched_title:
            continue

        # ISBN identifies whole books when the opening line names the book's author/editor.
        isbn_match = next(
            (
                (cand.key, x)
                for x in src.isbns
                for cand in by_isbn.get(x, ())
                if cand.entry_type in ("book", "proceedings", "manual")
                and _author_matches(cand, author_line)
            ),
            None,
        )
        if isbn_match is not None:
            record(isbn_match[0], "isbn", isbn_match[1])
            continue

        # Normalized title + first-line author with small year delta (<= 2 years) or undated.
        year_ints = [int(y) for y in years]
        for span in title_spans:
            nt = normalize_title(span, strip_edition=True)
            for cand in by_base_title.get(nt, ()):
                if not _author_matches(cand, author_line):
                    continue
                if not cand.year or not year_ints or any(abs(int(cand.year) - y) <= 2 for y in year_ints):
                    record(cand.key, "title_author", cand.title)
                    matched_title = True
                    break
            if matched_title:
                break

    return matches, errors


def _masked_bracket_keys(text: str, bib_keys: frozenset[str]) -> set[str]:
    """Return all `bib_keys` cited in `[Key]` / `[Key, ...]` / `[A; B]` outside fenced code,
    blockquotes, inline code spans, math, escaped brackets, and inline links."""
    if "[" not in text:
        return set()
    chars = list(text)
    for m in ch.DOC_FENCE_RE.finditer(text):
        ch.mask_span(chars, m.start(), m.end())
    for m in ch.DOC_BLOCKQUOTE_RE.finditer(text):
        ch.mask_span(chars, m.start(), m.end())
    masked = "".join(chars)
    for m in ch.DOC_INLINE_RE.finditer(masked):
        ch.mask_span(chars, m.start(), m.end())
    masked = "".join(chars)
    found: set[str] = set()
    for bm in ch.DOC_BRACKET_RE.finditer(masked):
        for part in bm.group(1).split(";"):
            key = part.split(",", 1)[0].strip()
            if key in bib_keys:
                found.add(key)
    return found


def _docstring_cited_keys(text: str, bib_keys: frozenset[str]) -> set[str]:
    """Return all `bib_keys` cited in top-level Lean docstrings (reusing `check_hygiene`'s
    string-literal- and nested-comment-aware lexer)."""
    if "[" not in text or "/-" not in text:
        return set()
    found: set[str] = set()
    for _, doc in ch.extract_docstrings(text):
        found.update(_masked_bracket_keys(doc, bib_keys))
    return found


def _scan_module_batch(args: tuple[str, list[str], frozenset[str]]) -> list[tuple[str, list[str]]]:
    """Worker helper: scan a batch of relative `.lean` paths under `root_str` for citations."""
    root_path = Path(args[0])
    bib_keys = args[2]
    hits: list[tuple[str, list[str]]] = []
    for rel in args[1]:
        raw = (root_path / rel).read_bytes()
        if b"[" not in raw:
            continue
        cited = _docstring_cited_keys(raw.decode("utf-8"), bib_keys)
        if cited:
            hits.append((rel, sorted(cited)))
    return hits


def scan_citations(root: Path, bib_keys: frozenset[str]) -> CitationCounts:
    """Count citing `CslibFrontier/` modules, `CslibFrontierResults/` entries, `guide/` chapters,
    and `assumptions.md` rows for every key in `bib_keys`."""
    modules: dict[str, list[str]] = defaultdict(list)
    lib_dir = root / "CslibFrontier"
    if lib_dir.is_dir():
        root_str = str(root)
        rels: list[str] = []
        for dirpath, _, filenames in os.walk(lib_dir):
            prefix = os.path.relpath(dirpath, root_str).replace(os.sep, "/")
            for fname in filenames:
                if fname.endswith(".lean"):
                    rels.append(f"{prefix}/{fname}")
        rels.sort()
        workers = min(8, os.cpu_count() or 1)
        if workers > 1 and len(rels) >= 256:
            step = (len(rels) + workers - 1) // workers
            batches = [(root_str, rels[i : i + step], bib_keys) for i in range(0, len(rels), step)]
            with ProcessPoolExecutor(max_workers=workers) as pool:
                for batch_hits in pool.map(_scan_module_batch, batches):
                    for rel, cited in batch_hits:
                        for key in cited:
                            modules[key].append(rel)
        else:
            for rel, cited in _scan_module_batch((root_str, rels, bib_keys)):
                for key in cited:
                    modules[key].append(rel)

    results: dict[str, list[str]] = defaultdict(list)
    res_dir = root / "CslibFrontierResults"
    if res_dir.is_dir():
        for path in sorted(res_dir.rglob("*.lean")):
            txt = path.read_text(encoding="utf-8")
            code, masked = masks(txt)
            regs = [
                rm
                for rm in REGISTER_RESULT_RE.finditer(code)
                if masked[rm.start()] != " "
            ]
            for idx, rm in enumerate(regs):
                rid = rm.group(1)
                end = regs[idx + 1].start() if idx + 1 < len(regs) else len(masked)
                chunk = masked[rm.start() : end]
                seen_in_reg: set[str] = set()
                for pm in RESULT_PAPER_RE.finditer(chunk):
                    key = pm.group(1)
                    if key in bib_keys and key not in seen_in_reg:
                        seen_in_reg.add(key)
                        results[key].append(rid)

    guide_modules: dict[str, list[str]] = defaultdict(list)
    guide_dir = root / "guide"
    if guide_dir.is_dir():
        for path in sorted(guide_dir.rglob("*.lean")):
            txt = path.read_text(encoding="utf-8")
            rel = path.relative_to(root).as_posix()
            for key in _masked_bracket_keys(txt, bib_keys):
                guide_modules[key].append(rel)

    assumptions: set[str] = set()
    assumptions_path = root / ASSUMPTIONS_DOC
    if assumptions_path.is_file():
        assumptions = _masked_bracket_keys(assumptions_path.read_text(encoding="utf-8"), bib_keys)

    return CitationCounts(
        modules={k: tuple(sorted(v)) for k, v in modules.items()},
        results={k: tuple(sorted(dict.fromkeys(v))) for k, v in results.items()},
        guide_modules={k: tuple(sorted(v)) for k, v in guide_modules.items()},
        assumptions=frozenset(assumptions),
    )


def analyze(
    root: Path = ROOT,
    bib_path: Path | None = None,
    sources_path: Path | None = None,
    *,
    bib_dir: Path | None = None,
    sources_dir: Path | None = None,
    include_citations: bool = False,
    legacy_unmatched: frozenset[str] = LEGACY_UNMATCHED_SOURCES,
    non_bib_anchors: frozenset[str] = NON_BIB_SOURCE_ANCHORS,
) -> IndexReport:
    """Parse, validate, and cross-index bibliography (`references.bib` + `bib/*.bib`) and sources."""
    bib_files, discover_errors = discover_bib_files(root=root, bib_path=bib_path, bib_dir=bib_dir)
    src_files, src_discover_errors = discover_sources_files(
        root=root, sources_path=sources_path, sources_dir=sources_dir
    )
    bib_rels = tuple(
        path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)
        for path in bib_files
    )
    src_rels = tuple(
        path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)
        for path in src_files
    )
    bib_rel = bib_rels[0] if len(bib_rels) == 1 else "references.bib / bib/*.bib"
    dup_rel = bib_rels[0] if len(bib_rels) == 1 else "bibliography"
    src_rel = src_rels[0] if len(src_rels) == 1 else "manual/sources.md / manual/sources/*.md"

    bib_entries, bib_errors = parse_bibtex_files(bib_files, root=root) if bib_files else ([], [])
    dup_errors, warnings = check_bib_duplicates(bib_entries, rel=dup_rel)
    source_entries, src_errors = (
        parse_sources_md_files(src_files, root=root) if src_files else ([], [])
    )
    matches, match_errors = match_sources_to_bib(bib_entries, source_entries, sources_rel=src_rel)

    errors = [
        *discover_errors, *src_discover_errors, *bib_errors, *dup_errors, *src_errors, *match_errors
    ]
    unmatched_non_bib: list[str] = []
    unmatched_legacy: list[str] = []
    unmatched_new: list[str] = []

    for src in source_entries:
        sid = src.source_id
        if sid in non_bib_anchors:
            unmatched_non_bib.append(sid)
        elif sid not in matches:
            if sid in legacy_unmatched:
                unmatched_legacy.append(sid)
            else:
                unmatched_new.append(sid)
                errors.append(
                    f"{src.source_file}:{src.line}: entry `{sid}` does not match any entry in "
                    f"{bib_rel}; add its BibTeX entry to {bib_rel} (sorted by key) or note "
                    "`bibliography key `BibKey`` in the entry"
                )

    present_ids = {s.source_id for s in source_entries}
    stale_legacy = sorted(
        sid for sid in legacy_unmatched if sid not in present_ids or sid in matches
    )
    for sid in stale_legacy:
        warnings.append(
            f"{src_rel}: legacy unmatched entry `{sid}` is now resolved and can be removed from "
            "LEGACY_UNMATCHED_SOURCES"
        )

    citations = (
        scan_citations(root, frozenset(e.key for e in bib_entries)) if include_citations else None
    )
    return IndexReport(
        bib_entries=bib_entries,
        source_entries=source_entries,
        matches=matches,
        unmatched_non_bib=unmatched_non_bib,
        unmatched_legacy=unmatched_legacy,
        unmatched_new=unmatched_new,
        stale_legacy_allowlist=stale_legacy,
        errors=errors,
        warnings=warnings,
        citations=citations,
        bib_files=bib_rels,
        sources_files=src_rels,
    )


def build_summary(index: IndexReport) -> dict:
    """Compact machine-readable summary statistics for CI and observatory dashboards."""
    method_counts = Counter(m.method for m in index.matches.values())
    type_counts = Counter(e.entry_type for e in index.bib_entries)
    matched_bib_keys = {m.bib_key for m in index.matches.values()}
    firsthand_count = sum(1 for s in index.source_entries if s.checked_firsthand)

    summary: dict = {
        "bib_entries": len(index.bib_entries),
        "bib_files": list(index.bib_files),
        "bib_by_type": dict(sorted(type_counts.items())),
        "bib_with_doi": sum(1 for e in index.bib_entries if e.doi),
        "bib_with_arxiv": sum(1 for e in index.bib_entries if e.arxiv),
        "bib_with_url": sum(1 for e in index.bib_entries if e.url),
        "bib_with_locator_note": sum(1 for e in index.bib_entries if e.locator_note),
        "bib_with_source_notes": len(matched_bib_keys),
        "sources_entries": len(index.source_entries),
        "sources_files": list(index.sources_files),
        "sources_matched": len(index.matches),
        "sources_match_methods": dict(sorted(method_counts.items())),
        "sources_checked_firsthand": firsthand_count,
        "sources_non_bib_anchors": len(index.unmatched_non_bib),
        "sources_unmatched_legacy": len(index.unmatched_legacy),
        "sources_unmatched_new": len(index.unmatched_new),
        "stale_legacy_allowlist": index.stale_legacy_allowlist,
        "errors_count": len(index.errors),
        "warnings_count": len(index.warnings),
        "ok": not index.errors,
    }
    if index.citations is not None:
        c = index.citations
        cited_any = (
            set(c.modules) | set(c.results) | set(c.guide_modules) | set(c.assumptions)
        )
        unused = sorted(e.key for e in index.bib_entries if e.key not in cited_any)
        summary.update({
            "bib_cited_in_library": len(c.modules),
            "bib_cited_in_results": len(c.results),
            "bib_cited_in_guide": len(c.guide_modules),
            "bib_cited_in_assumptions": len(c.assumptions),
            "bib_cited_anywhere": len(cited_any),
            "bib_unused_count": len(unused),
        })
    return summary


def build_export_json(index: IndexReport) -> dict:
    """Build the unified machine-readable bibliography JSON joining `references.bib`,
    `manual/sources.md`, and repository citation counts."""
    sources_by_id = {s.source_id: s for s in index.source_entries}
    sources_for_bib: dict[str, list[SourceMatch]] = defaultdict(list)
    for m in index.matches.values():
        sources_for_bib[m.bib_key].append(m)

    citations = index.citations or CitationCounts()
    unified_entries = []
    unused_keys: list[str] = []

    for entry in index.bib_entries:
        linked_matches = sorted(sources_for_bib.get(entry.key, ()), key=lambda m: m.source_id)
        source_notes = []
        for m in linked_matches:
            s = sources_by_id[m.source_id]
            source_notes.append({
                "source_id": s.source_id,
                "file": s.source_file,
                "line": s.line,
                "match_method": m.method,
                "match_evidence": m.evidence,
                "checked_firsthand": s.checked_firsthand,
                "text": " ".join(s.sentences),
                "sentences": list(s.sentences),
            })

        mods = list(citations.modules.get(entry.key, ()))
        res = list(citations.results.get(entry.key, ()))
        guides = list(citations.guide_modules.get(entry.key, ()))
        in_assumptions = entry.key in citations.assumptions
        if index.citations is not None and not (mods or res or guides or in_assumptions):
            unused_keys.append(entry.key)

        record = {
            "key": entry.key,
            "entry_type": entry.entry_type,
            "file": entry.source_file,
            "line": entry.line,
            "title": entry.title,
            "authors": list(entry.authors),
            "editors": list(entry.editors),
            "year": entry.year or None,
            "venue": entry.venue or None,
            "publisher": entry.publisher or None,
            "edition": entry.edition or None,
            "doi": entry.doi or None,
            "arxiv": (f"{entry.arxiv}{entry.arxiv_version}" if entry.arxiv else None),
            "arxiv_base": entry.arxiv or None,
            "iacr": entry.iacr or None,
            "eccc": (f"TR{entry.eccc}" if entry.eccc else None),
            "isbn": entry.fields.get("isbn") or None,
            "url": entry.url or None,
            "note": entry.note or None,
            "locator_note": entry.locator_note or None,
            "citing_module_count": len(mods),
            "citing_modules": mods,
            "citing_result_count": len(res),
            "citing_results": res,
            "citing_guide_modules": guides,
            "cited_in_assumptions": in_assumptions,
            "source_notes": source_notes,
        }
        unified_entries.append(record)

    unmatched_sources = []
    for sid in [*index.unmatched_new, *index.unmatched_legacy, *index.unmatched_non_bib]:
        s = sources_by_id[sid]
        kind = (
            "non_bib_anchor"
            if sid in index.unmatched_non_bib
            else ("legacy_missing_from_bib" if sid in index.unmatched_legacy else "missing_from_bib")
        )
        unmatched_sources.append({
            "source_id": s.source_id,
            "file": s.source_file,
            "line": s.line,
            "kind": kind,
            "checked_firsthand": s.checked_firsthand,
            "dois": list(s.dois),
            "arxiv_ids": list(s.arxiv_ids),
            "text": " ".join(s.sentences),
        })

    return {
        "schema_version": 1,
        "tool": "check_bib_sources",
        "summary": build_summary(index),
        "entries": unified_entries,
        "unmatched_sources": unmatched_sources,
        "unused_bib_keys": unused_keys,
        "errors": list(index.errors),
        "warnings": list(index.warnings),
    }


def format_report(index: IndexReport) -> str:
    """Render a concise Markdown alignment, hygiene, and citation-coverage report."""
    s = build_summary(index)
    lines = [
        "# Bibliography Cross-Index Report",
        "",
        f"- **`references.bib` entries:** {s['bib_entries']} "
        f"({s['bib_with_doi']} with DOI, {s['bib_with_arxiv']} with arXiv, "
        f"{s['bib_with_locator_note']} with edition/locator notes)",
        f"- **`manual/sources.md` entries:** {s['sources_entries']} "
        f"({s['sources_matched']} matched to `references.bib` covering "
        f"{s['bib_with_source_notes']} distinct BibTeX keys; "
        f"{s['sources_checked_firsthand']} with firsthand inspection notes; "
        f"{s['sources_non_bib_anchors']} non-BibTeX repository/docs anchors; "
        f"{s['sources_unmatched_legacy']} legacy missing; "
        f"{s['sources_unmatched_new']} new unmatched)",
    ]
    methods = ", ".join(f"`{k}`: {v}" for k, v in s["sources_match_methods"].items())
    if methods:
        lines.append(f"- **Match signals:** {methods}")

    if index.citations is not None:
        lines.append(
            f"- **Citation coverage:** {s['bib_cited_in_library']} cited in `CslibFrontier/`, "
            f"{s['bib_cited_in_results']} in `CslibFrontierResults/`, "
            f"{s['bib_cited_in_guide']} in `guide/`, "
            f"{s['bib_cited_in_assumptions']} in `assumptions.md`, "
            f"{s['bib_unused_count']} uncited in repository sources"
        )
    verdict = "clean" if s["ok"] else f"{s['errors_count']} error(s)"
    warn_suffix = f" ({s['warnings_count']} warning(s))" if s["warnings_count"] else ""
    lines.append(f"- **Hygiene verdict:** {verdict}{warn_suffix}")

    if index.errors:
        lines += ["", "## Errors", ""]
        lines += [f"- {err}" for err in index.errors]

    if index.warnings:
        lines += ["", "## Warnings", ""]
        lines += [f"- {warn}" for warn in index.warnings]

    if index.unmatched_legacy:
        sources_by_id = {e.source_id: e for e in index.source_entries}
        lines += ["", "## Legacy `manual/sources.md` entries absent from `references.bib`", ""]
        for sid in index.unmatched_legacy:
            src = sources_by_id[sid]
            preview = " ".join(src.sentences[:2])
            lines.append(f"- `{sid}` (`{src.source_file}:{src.line}`): {preview}")

    shared_bib: dict[str, list[str]] = defaultdict(list)
    for m in index.matches.values():
        shared_bib[m.bib_key].append(m.source_id)
    dup_sources = {k: sorted(v) for k, v in sorted(shared_bib.items()) if len(v) > 1}
    if dup_sources:
        lines += ["", "## Multiple `manual/sources.md` entries targeting one `references.bib` key", ""]
        for bkey, sids in dup_sources.items():
            joined = ", ".join(f"`{sid}`" for sid in sids)
            lines.append(f"- `{bkey}` <- {joined}")

    if index.citations is not None:
        c = index.citations
        cited_any = set(c.modules) | set(c.results) | set(c.guide_modules) | set(c.assumptions)
        unused = [e.key for e in index.bib_entries if e.key not in cited_any]
        if unused:
            shown = ", ".join(f"`{k}`" for k in unused[:20])
            more = f", and {len(unused) - 20} more" if len(unused) > 20 else ""
            lines += [
                "",
                f"## Uncited `references.bib` keys ({len(unused)}, including inherited CSLib entries)",
                "",
                f"{shown}{more}.",
            ]
        top_cited = sorted(
            index.bib_entries,
            key=lambda e: (-len(c.modules.get(e.key, ())), -len(c.results.get(e.key, ())), e.key),
        )[:10]
        if top_cited and c.modules:
            lines += ["", "## Most-cited works in `CslibFrontier/`", ""]
            for e in top_cited:
                mc = len(c.modules.get(e.key, ()))
                rc = len(c.results.get(e.key, ()))
                if not mc:
                    break
                note_tag = (
                    " (has `sources.md` note)"
                    if any(m.bib_key == e.key for m in index.matches.values())
                    else ""
                )
                lines.append(f"- `{e.key}`: {mc} module(s), {rc} result(s) — *{e.title}*{note_tag}")

    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="validate bibliography hygiene and cross-index invariants (CI fast gate)",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="print a concise Markdown alignment and citation-coverage report and succeed",
    )
    parser.add_argument(
        "--export-json",
        metavar="FILE",
        help="write unified bibliography + sources + citation-count JSON to FILE (or `-`)",
    )
    parser.add_argument(
        "--summary-json",
        action="store_true",
        help="print compact JSON summary metrics to stdout",
    )
    parser.add_argument(
        "--with-citations",
        action="store_true",
        help="include repository citation counts even in `--check` or `--summary-json` mode",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root directory")
    parser.add_argument("--bib", type=Path, help="override path to references.bib")
    parser.add_argument("--bib-dir", type=Path, help="override path to sharded bib/ directory")
    parser.add_argument("--sources", type=Path, help="override path to manual/sources.md")
    parser.add_argument("--sources-dir", type=Path, help="override path to sharded manual/sources/ dir")
    args = parser.parse_args(argv)

    if args.export_json == "-" and args.summary_json:
        parser.error("--export-json - and --summary-json both write JSON to stdout")

    run_check = args.check or not (args.report or args.export_json or args.summary_json)
    need_citations = bool(args.report or args.export_json or args.with_citations)
    index = analyze(
        root=args.root,
        bib_path=args.bib,
        sources_path=args.sources,
        bib_dir=args.bib_dir,
        sources_dir=args.sources_dir,
        include_citations=need_citations,
    )

    if args.export_json:
        csp.write_json(args.export_json, build_export_json(index))

    stdout_taken = args.export_json == "-" or args.summary_json
    if args.summary_json:
        csp.write_json("-", build_summary(index))
    elif args.report and not stdout_taken:
        print(format_report(index))

    if run_check:
        if index.errors:
            print("\n".join(index.errors), file=sys.stderr)
            return 1
        if not stdout_taken and not args.report:
            s = build_summary(index)
            bib_desc = (
                f"{s['bib_entries']} references.bib entries"
                if len(index.bib_files) <= 1
                else f"{s['bib_entries']} bibliography entries ({len(index.bib_files)} files)"
            )
            src_desc = (
                f"{s['sources_entries']} manual/sources.md entries"
                if len(index.sources_files) <= 1
                else f"{s['sources_entries']} sources entries ({len(index.sources_files)} files)"
            )
            print(
                f"{bib_desc}, {src_desc} ({s['sources_matched']} matched, "
                f"{s['sources_non_bib_anchors']} non-bib anchors, "
                f"{s['sources_unmatched_legacy']} legacy unmatched); bibliography hygiene ok."
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
