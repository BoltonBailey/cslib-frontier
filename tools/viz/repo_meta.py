# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Rich repository metadata for statement-first explorers and honest trust badges.

Reads Lean source files, `references.bib`, `CslibFrontierResults/`, `assumptions.md`,
`guide/CslibFrontierGuide/`, `CslibFrontierTests/`, and (when present in nightly docs builds)
`docbuild/.lake/build/api-docs.db` and `declaration-data.bmp` in strictly read-only mode.
Every extractor degrades gracefully to fast pure-Python source scanning when build artifacts
are absent.
"""

from __future__ import annotations

from collections import defaultdict
from contextlib import closing
from functools import partial
import json
from pathlib import Path
import re
import sqlite3
import sys
import unicodedata

import history as h

_TOOLS_DIR = str(Path(__file__).resolve().parent.parent)
if _TOOLS_DIR not in sys.path:
    sys.path.append(_TOOLS_DIR)

_SCRIPTS_DIR = str(Path(__file__).resolve().parents[2] / "scripts")
if _SCRIPTS_DIR not in sys.path:
    sys.path.append(_SCRIPTS_DIR)
import bib_loader  # noqa: E402
import results_registry as registry  # noqa: E402
from _md_links import search_md_link as _search_md_link_base  # noqa: E402
from _md_links import strip_md_links as _strip_md_links_base  # noqa: E402

# --------------------------------------------------------------------------------------------
# BibTeX parser (`references.bib`)

_TEX_ACCENTS: dict[tuple[str, str], str] = {
    ("'", "a"): "á", ("'", "e"): "é", ("'", "i"): "í", ("'", "o"): "ó", ("'", "u"): "ú",
    ("'", "y"): "ý", ("'", "c"): "ć", ("'", "n"): "ń", ("'", "s"): "ś", ("'", "z"): "ź",
    ("'", "r"): "ŕ", ("'", "l"): "ĺ", ("'", "g"): "ǵ",
    ("'", "A"): "Á", ("'", "E"): "É", ("'", "I"): "Í", ("'", "O"): "Ó", ("'", "U"): "Ú",
    ("'", "Y"): "Ý", ("'", "S"): "Ś", ("'", "Z"): "Ź", ("'", "C"): "Ć", ("'", "N"): "Ń",
    ("'", "\\i"): "í", ("`", "\\i"): "ì", ('"', "\\i"): "ï", ("^", "\\i"): "î", ("=", "\\i"): "ī",
    ("`", "a"): "à", ("`", "e"): "è", ("`", "i"): "ì", ("`", "o"): "ò", ("`", "u"): "ù",
    ("`", "A"): "À", ("`", "E"): "È", ("`", "I"): "Ì", ("`", "O"): "Ò", ("`", "U"): "Ù",
    ('"', "a"): "ä", ('"', "e"): "ë", ('"', "i"): "ï", ('"', "o"): "ö", ('"', "u"): "ü",
    ('"', "y"): "ÿ", ('"', "A"): "Ä", ('"', "E"): "Ë", ('"', "I"): "Ï", ('"', "O"): "Ö",
    ('"', "U"): "Ü",
    ("^", "a"): "â", ("^", "e"): "ê", ("^", "i"): "î", ("^", "o"): "ô", ("^", "u"): "û",
    ("^", "c"): "ĉ", ("^", "g"): "ĝ", ("^", "s"): "ŝ", ("^", "w"): "ŵ", ("^", "y"): "ŷ",
    ("^", "A"): "Â", ("^", "E"): "Ê", ("^", "I"): "Î", ("^", "O"): "Ô", ("^", "U"): "Û",
    ("~", "a"): "ã", ("~", "n"): "ñ", ("~", "o"): "õ", ("~", "i"): "ĩ", ("~", "u"): "ũ",
    ("~", "A"): "Ã", ("~", "N"): "Ñ", ("~", "O"): "Õ",
    ("c", "c"): "ç", ("c", "C"): "Ç", ("c", "s"): "ş", ("c", "S"): "Ş",
    ("c", "t"): "ţ", ("c", "T"): "Ţ", ("c", "e"): "ȩ", ("c", "k"): "ķ", ("c", "l"): "ļ",
    ("c", "n"): "ņ", ("c", "r"): "ŗ",
    ("v", "c"): "č", ("v", "C"): "Č", ("v", "s"): "š", ("v", "S"): "Š",
    ("v", "z"): "ž", ("v", "Z"): "Ž", ("v", "r"): "ř", ("v", "R"): "Ř",
    ("v", "e"): "ě", ("v", "E"): "Ě", ("v", "n"): "ň", ("v", "N"): "Ň",
    ("v", "d"): "ď", ("v", "D"): "Ď", ("v", "t"): "ť", ("v", "T"): "Ť",
    ("v", "a"): "ǎ", ("v", "i"): "ǐ", ("v", "o"): "ǒ", ("v", "u"): "ǔ", ("v", "\\i"): "ǐ",
    ("u", "a"): "ă", ("u", "A"): "Ă", ("u", "e"): "ĕ", ("u", "g"): "ğ", ("u", "G"): "Ğ",
    ("u", "i"): "ĭ", ("u", "\\i"): "ĭ", ("u", "o"): "ŏ", ("u", "u"): "ŭ",
    ("H", "o"): "ő", ("H", "O"): "Ő", ("H", "u"): "ű", ("H", "U"): "Ű",
    ("k", "a"): "ą", ("k", "A"): "Ą", ("k", "e"): "ę", ("k", "E"): "Ę",
    ("r", "u"): "ů", ("r", "U"): "Ů", ("r", "a"): "å", ("r", "A"): "Å",
    ("=", "a"): "ā", ("=", "A"): "Ā", ("=", "e"): "ē", ("=", "E"): "Ē",
    ("=", "i"): "ī", ("=", "I"): "Ī", ("=", "o"): "ō", ("=", "O"): "Ō",
    ("=", "u"): "ū", ("=", "U"): "Ū",
    (".", "z"): "ż", (".", "Z"): "Ż", (".", "I"): "İ", (".", "c"): "ċ", (".", "e"): "ė",
    (".", "g"): "ġ",
}
_TEX_ESCAPED_PUNCT = {
    r"\&": "&", r"\%": "%", r"\_": "_", r"\#": "#",
}
# Exact control-word replacements (matched ONLY on full command name `\<word>(?![A-Za-z])`, so
# `\l` and `\o` never corrupt `\log`, `\le`, `\lambda`, `\ln`, `\lor`, `\ldots`, or `\omega`).
_TEX_LETTER_CMDS: dict[str, str] = {
    "l": "ł", "L": "Ł", "o": "ø", "O": "Ø", "i": "ı", "j": "ȷ",
    "ss": "ß", "aa": "å", "AA": "Å", "ae": "æ", "AE": "Æ", "oe": "œ", "OE": "Œ",
    "dh": "ð", "DH": "Ð", "th": "þ", "TH": "Þ", "ng": "ŋ", "NG": "Ŋ",
}
_TEX_MATH_WORDS: set[str] = {
    "log", "ln", "exp", "sin", "cos", "tan", "min", "max", "sup", "inf",
    "det", "dim", "deg", "gcd", "lcm", "Pr", "poly", "polylog", "mod",
}
_TEX_MATH_SYMBOLS: dict[str, str] = {
    "cdot": "·", "times": "×", "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥",
    "neq": "≠", "ne": "≠", "approx": "≈", "equiv": "≡", "sim": "∼", "simeq": "≃",
    "cong": "≅", "propto": "∝", "ll": "≪", "gg": "≫", "prec": "≺", "preceq": "≼",
    "succ": "≻", "succeq": "≽",
    "to": "→", "rightarrow": "→", "leftarrow": "←", "leftrightarrow": "↔",
    "Rightarrow": "⇒", "Leftarrow": "⇐", "Leftrightarrow": "⇔", "mapsto": "↦",
    "in": "∈", "notin": "∉", "subset": "⊂", "subseteq": "⊆", "subsetneq": "⊊",
    "supset": "⊃", "supseteq": "⊇", "cup": "∪", "cap": "∩", "setminus": "∖",
    "emptyset": "∅", "varnothing": "∅",
    "wedge": "∧", "land": "∧", "vee": "∨", "lor": "∨", "neg": "¬", "lnot": "¬",
    "oplus": "⊕", "otimes": "⊗", "vdash": "⊢", "models": "⊨", "perp": "⊥", "top": "⊤",
    "forall": "∀", "exists": "∃", "infty": "∞", "pm": "±", "mp": "∓", "partial": "∂",
    "ldots": "…", "cdots": "⋯", "dots": "…", "ell": "ℓ",
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε",
    "varepsilon": "ε", "zeta": "ζ", "eta": "η", "theta": "θ", "vartheta": "ϑ",
    "iota": "ι", "kappa": "κ", "lambda": "λ", "mu": "μ", "nu": "ν", "xi": "ξ",
    "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "upsilon": "υ", "phi": "φ",
    "varphi": "φ", "chi": "χ", "psi": "ψ", "omega": "ω",
    "Gamma": "Γ", "Delta": "Δ", "Theta": "Θ", "Lambda": "Λ", "Xi": "Ξ", "Pi": "Π",
    "Sigma": "Σ", "Upsilon": "Υ", "Phi": "Φ", "Psi": "Ψ", "Omega": "Ω",
}
_SUBSCRIPT_MAP = str.maketrans("0123456789+-=()aehijklmnoprstuvx", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ")
_SUPERSCRIPT_MAP = str.maketrans("0123456789+-=()ni", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ")
# Punctuation accents (`\'e`, `\"o`, `\'{\i}`) vs. letter accents (`\v{s}`, `\r{u}`, `\c c`):
# letter accents require either `{...}` or explicit whitespace + single letter, never matching
# multi-letter commands such as `\cdot`, `\cap`, or `\vee`.
_PUNCT_ACCENT_RE = re.compile(
    r"\\(['`\"^~=.])\s*(?:\{\s*(\\[ij]|[A-Za-z])\s*\}|(\\[ij]|[A-Za-z]))"
)
_LETTER_ACCENT_RE = re.compile(
    r"\\([cvuHkr])(?:\s*\{\s*(\\[ij]|[A-Za-z])\s*\}|\s+(\\[ij]|[A-Za-z])(?![A-Za-z]))"
)
_BLACKBOARD_MAP = {
    "R": "ℝ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "C": "ℂ", "F": "𝔽", "E": "𝔼", "P": "ℙ", "B": "𝔹",
}
_MATHBB_RE = re.compile(r"\\mathbb\s*\{([A-Z])\}")
# A styling command's argument may itself hold brace groups, as in `\emph{J. R. B{\"u}chi}`; allow
# two levels of them, since `clean_tex` would otherwise leave the bare command word behind.
_BRACED_ARG = r"(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*"
_STYLE_CMD_RE = re.compile(
    r"\\(?:emph|textit|textbf|textrm|textsc|texttt|textsf|textnormal|text|"
    r"mathrm|mathsf|mathbf|mathit|mathtt|mathcal|mathbb|mathfrak|operatorname|mbox)\s*\{("
    + _BRACED_ARG + r")\}"
)
# Math accents (`\tilde{O}`, `\bar d`) become a combining mark on a single letter; a longer
# argument is only unwrapped. The lookahead keeps `\dot` from matching `\dots`.
_MATH_ACCENT_MARKS = {
    "tilde": "\u0303", "widetilde": "\u0303", "bar": "\u0304", "overline": "\u0304",
    "hat": "\u0302", "widehat": "\u0302", "vec": "\u20d7", "dot": "\u0307", "ddot": "\u0308",
}
_MATH_ACCENT_RE = re.compile(
    r"\\(" + "|".join(_MATH_ACCENT_MARKS) + r")(?![A-Za-z])\s*(?:\{([^{}]*)\}|([A-Za-z]))"
)
_PMOD_RE = re.compile(r"\\pmod(?![A-Za-z])\s*(?:\{([^{}]*)\}|([A-Za-z0-9]))")
_SUB_CMD_RE = re.compile(r"\\textsubscript\s*\{([^{}]*)\}")
_SUP_CMD_RE = re.compile(r"\\textsuperscript\s*\{([^{}]*)\}")
_CTRL_WORD_RE = re.compile(r"\\([A-Za-z]+)(?![A-Za-z])")
_URL_IN_TEXT_RE = re.compile(r"https?://[^\s,}<>\"')]+")
_ARXIV_IN_TEXT_RE = re.compile(
    r"\barXiv:(\d{4}\.\d{4,5}(?:v\d+)?|[a-z-]+/\d{7}(?:v\d+)?)\b", re.IGNORECASE
)
_IACR_IN_TEXT_RE = re.compile(r"\bePrint\s+(?:Archive,?\s*(?:Report\s*)?)?(\d{4}/\d{3,5})\b", re.I)


def _fmt_sub(m: re.Match) -> str:
    txt = m.group(1).strip()
    return txt.translate(_SUBSCRIPT_MAP) if all(c in "0123456789+-=()aehijklmnoprstuvx" for c in txt) else f"_{txt}"


def _fmt_math_accent(m: re.Match) -> str:
    arg = (m.group(2) if m.group(2) is not None else m.group(3)).strip()
    if len(arg) != 1:
        return "{" + arg + "}"
    return unicodedata.normalize("NFC", arg + _MATH_ACCENT_MARKS[m.group(1)])


def _fmt_sup(m: re.Match) -> str:
    txt = m.group(1).strip()
    return txt.translate(_SUPERSCRIPT_MAP) if all(c in "0123456789+-=()ni" for c in txt) else f"^{txt}"


def clean_tex(raw: str) -> str:
    """Convert BibTeX accents, formatting commands, and inline math into clean readable Unicode."""
    if not raw:
        return ""
    s = re.sub(r"\\url\{([^{}]*)\}", r"\1", raw)
    s = re.sub(r"\\href\{[^{}]*\}\{([^{}]*)\}", r"\1", s)
    # Protect literal URLs so `~`, `--`, `_`, and `#` inside links stay intact.
    urls: list[str] = []

    def _stash_url(m: re.Match) -> str:
        idx = len(urls)
        urls.append(m.group(0))
        return f"\x00URL{idx}\x00"

    s = _URL_IN_TEXT_RE.sub(_stash_url, s)
    s = (s.replace(r"\$", "\x00DOLLAR\x00")
          .replace(r"\{", "\x00LBRACE\x00")
          .replace(r"\}", "\x00RBRACE\x00"))
    for k, v in _TEX_ESCAPED_PUNCT.items():
        s = s.replace(k, v)

    def _rep_acc(m: re.Match) -> str:
        cmd = m.group(1)
        ch = m.group(2) or m.group(3) or ""
        return _TEX_ACCENTS.get((cmd, ch), ch.lstrip("\\"))

    s = _PUNCT_ACCENT_RE.sub(_rep_acc, s)
    s = _LETTER_ACCENT_RE.sub(_rep_acc, s)
    s = _MATH_ACCENT_RE.sub(_fmt_math_accent, s)
    s = _PMOD_RE.sub(lambda m: f"(mod {m.group(1) or m.group(2)})", s).replace(r"\bmod", r"\mod")
    s = _SUB_CMD_RE.sub(_fmt_sub, s)
    s = _SUP_CMD_RE.sub(_fmt_sup, s)
    s = _MATHBB_RE.sub(lambda m: _BLACKBOARD_MAP.get(m.group(1), m.group(1)), s)
    # Unwrap styling commands while keeping `{...}` temporarily as a boundary so `\exists\mathcal{X}`
    # never fuses into `\existsX` before control-word substitution.
    for _ in range(3):
        nxt = _STYLE_CMD_RE.sub(r"{\1}", s)
        if nxt == s:
            break
        s = nxt

    # Replace remaining control words on exact word boundaries (`\l` != `\log`, `\o` != `\omega`).
    def _rep_ctrl(m: re.Match) -> str:
        w = m.group(1)
        if w in _TEX_LETTER_CMDS:
            # Consume `{}` immediately following `{\l}` / `\aa{}` via later brace removal;
            # keep surrounding letters intact (e.g. `{\L}ukasiewicz` -> `Łukasiewicz`).
            return _TEX_LETTER_CMDS[w]
        if w in _TEX_MATH_WORDS:
            end = m.end()
            # Separate adjacent commands like `\log\log` -> `log log`.
            sep = " " if (end < len(s) and s[end] == "\\") else ""
            return w + sep
        if w in _TEX_MATH_SYMBOLS:
            sym = _TEX_MATH_SYMBOLS[w]
            end = m.end()
            sep = " " if (end < len(s) and s[end] == "\\") else ""
            return sym + sep
        return m.group(0)

    s = _CTRL_WORD_RE.sub(_rep_ctrl, s)
    # Remove spaces swallowed after letter commands when written `\l a` inside `{\l}` (braces fix it),
    # decode TeX dashes, non-breaking spaces, inline math `$`, and grouping braces.
    s = s.replace(r"\,", " ").replace(r"\;", " ").replace(r"\ ", " ")
    s = s.replace("---", "—").replace("--", "–").replace("~", " ")
    s = s.replace("$", "").replace("{", "").replace("}", "")
    s = (s.replace("\x00DOLLAR\x00", "$")
          .replace("\x00LBRACE\x00", "{")
          .replace("\x00RBRACE\x00", "}"))
    for idx, u in enumerate(urls):
        s = s.replace(f"\x00URL{idx}\x00", u)
    return re.sub(r"\s+", " ", s).strip()


def _is_corporate_author(part: str) -> bool:
    """True when a single author token is wholly enclosed in protective `{...}` (e.g. `{NIST}`,
    `{National Institute of Standards and Technology}`, `{MIT Hardness Group}`), as opposed to
    an accented initial like `{\\v{S}}tefankovi{\\v{c}}`."""
    p = part.strip()
    if len(p) < 3 or p[0] != "{" or p[-1] != "}":
        return False
    depth = 0
    for idx, ch in enumerate(p):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return idx == len(p) - 1
    return False


def _split_bibtex_authors(raw: str) -> list[str]:
    """Split a BibTeX `author` field on whitespace-bounded `and` at brace depth 0 only."""
    parts: list[str] = []
    depth = 0
    start = 0
    i, n = 0, len(raw)
    while i < n:
        ch = raw[i]
        if ch == "{":
            depth += 1
            i += 1
        elif ch == "}":
            depth = max(0, depth - 1)
            i += 1
        elif depth == 0 and ch in " \t\r\n":
            j = i
            while j < n and raw[j].isspace():
                j += 1
            if (
                j + 3 < n
                and raw[j : j + 3].lower() == "and"
                and raw[j + 3].isspace()
            ):
                k = j + 3
                while k < n and raw[k].isspace():
                    k += 1
                seg = raw[start:i].strip()
                if seg:
                    parts.append(seg)
                i = k
                start = i
                continue
            i = j
        else:
            i += 1
    tail = raw[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def _format_authors(raw: str) -> str:
    parts = _split_bibtex_authors(raw)
    if not parts:
        return ""
    cleaned: list[tuple[str, str]] = []
    for p in parts:
        corp = _is_corporate_author(p)
        cp = clean_tex(p)
        if not cp:
            continue
        if corp:
            cleaned.append((cp, cp))
        elif "," in cp:
            last, first = [x.strip() for x in cp.split(",", 1)]
            full = f"{first} {last}".strip()
            cleaned.append((full, last or full))
        else:
            toks = cp.split()
            last = toks[-1] if toks else cp
            cleaned.append((cp, last))
    if not cleaned:
        return ""
    if len(cleaned) == 1:
        return cleaned[0][0]
    if len(cleaned) == 2:
        return f"{cleaned[0][1]} & {cleaned[1][1]}"
    if len(cleaned) == 3:
        return f"{cleaned[0][1]}, {cleaned[1][1]} & {cleaned[2][1]}"
    return f"{cleaned[0][1]}, {cleaned[1][1]}, {cleaned[2][1]} et al."


def parse_bib(repo: Path) -> dict[str, dict]:
    """Parse `references.bib` and optional `bib/*.bib` shards into formatted citation records.

    Loads `references.bib` (if present) followed by `bib/*.bib` in deterministic filename order,
    rejects duplicate case-folded keys across files, records each entry's `file` and `line`, and
    returns entries sorted deterministically by case-folded BibTeX key.
    """
    raw_entries = bib_loader.iter_raw_entries(repo, reject_duplicates=True, errors="replace")
    if not raw_entries:
        return {}
    out: dict[str, dict] = {}
    for raw in raw_entries:
        key, rel, line_no = raw.key, raw.source_file, raw.line
        fields = bib_loader.parse_bib_fields(raw.body)
        authors = _format_authors(fields.get("author") or fields.get("editor") or "")
        title = clean_tex(fields.get("title", ""))
        year = clean_tex(fields.get("year", ""))
        venue_raw = (
            fields.get("journal")
            or fields.get("booktitle")
            or fields.get("series")
            or fields.get("publisher")
            or fields.get("school")
            or fields.get("institution")
            or fields.get("howpublished")
            or ""
        )
        venue = clean_tex(venue_raw)
        doi = re.sub(r"^https?://(?:dx\.)?doi\.org/", "", fields.get("doi", "").strip()).strip()
        eprint = fields.get("eprint", "").strip()
        arch = fields.get("archiveprefix", "").strip().lower()
        note_raw = fields.get("note", "")
        note = clean_tex(note_raw)
        arxiv = ""
        iacr = ""
        if eprint and (arch == "arxiv" or re.match(r"^(\d{4}\.\d{4,5}|[a-z-]+/\d{7})", eprint)):
            arxiv = re.sub(r"^arXiv:", "", eprint, flags=re.I)
        elif eprint and arch in ("iacr", "cryptology eprint archive"):
            iacr = eprint
        if not arxiv:
            am = _ARXIV_IN_TEXT_RE.search(fields.get("howpublished", "") + " " + note_raw)
            if am:
                arxiv = am.group(1)
        if not iacr:
            im = _IACR_IN_TEXT_RE.search(fields.get("howpublished", "") + " " + note_raw)
            if im:
                iacr = im.group(1)
        url = clean_tex(fields.get("url", ""))
        if not url and not doi and not arxiv and not iacr:
            um = _URL_IN_TEXT_RE.search(fields.get("howpublished", "") + " " + note_raw)
            if um:
                url = um.group(0).rstrip(".;:")
        rec: dict = {
            "file": rel,
            "line": line_no,
            "authors": authors,
            "title": title,
            "year": year,
            "ref": f"ref_{key}",
        }
        if venue:
            rec["venue"] = venue
        if doi:
            rec["doi"] = doi
        if arxiv:
            rec["arxiv"] = arxiv
        if iacr:
            rec["iacr"] = iacr
        if url and url.startswith(("https://", "http://")):
            rec["url"] = url
        if note:
            rec["note"] = note
        out[key] = rec
    return {k: out[k] for k in sorted(out, key=lambda k: (k.casefold(), k))}


# --------------------------------------------------------------------------------------------
# Registry source scanner (`CslibFrontierResults/`)

_LEAN_IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.']+)", re.M)
_LEAN_OPEN_RE = re.compile(r"^open\s+([^\n]+)", re.M)


def scan_registry_sources(repo: Path) -> dict[str, dict]:
    """Use the registry reader for metadata, adding file-local name resolution hints."""
    out: dict[str, dict] = {}
    by_file: dict[str, list[str]] = {}
    for entry in registry.parse_source_registry(repo):
        rel = entry["registry_file"]
        if rel not in by_file:
            opens = []
            for om in _LEAN_OPEN_RE.findall((repo / rel).read_text(encoding="utf-8")):
                chunk = om.split(" in ")[0].split("(")[0].strip()
                opens.extend(ns for ns in chunk.split() if ns[0].isupper())
            by_file[rel] = opens
        entry["opens"] = by_file[rel]
        entry["file_imports"] = entry.pop("candidate_modules")
        out[entry["id"]] = entry
    return out


# --------------------------------------------------------------------------------------------
# Cryptographic assumptions parser (`manual/programs-crypto-and-probability/assumptions.md`)

_CODE_SPAN_RE = re.compile(r"`([^`]+)`")
_BRACKET_CAND_RE = re.compile(r"\[([A-Za-z][A-Za-z0-9_:-]*)\]")
_TWO_DIGITS_RE = re.compile(r"\d{2}")


def _find_bracket_keys(text: str) -> list[str]:
    """Return citation keys `[Key2026]` in O(n) time without quantifier overlap."""
    return [k for k in _BRACKET_CAND_RE.findall(text) if _TWO_DIGITS_RE.search(k)]


_strip_md_links = partial(_strip_md_links_base, allow_ws=False)
_search_md_link = partial(_search_md_link_base, allow_ws=False)


def _md_cells(line: str) -> list[str]:
    out, cur, in_code = [], [], False
    for ch in line.strip().strip("|"):
        if ch == "`":
            in_code = not in_code
        if ch == "|" and not in_code:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    out.append("".join(cur).strip())
    return out


def _clean_md_inline(text: str) -> str:
    s = _strip_md_links(text)
    s = s.replace("`", "").replace("**", "").replace("*", "")
    return re.sub(r"\s+", " ", s).strip()


def parse_assumptions(repo: Path) -> list[dict]:
    """Parse `manual/programs-crypto-and-probability/assumptions.md` rows."""
    rel_path = "manual/programs-crypto-and-probability/assumptions.md"
    path = repo / rel_path
    if not path.is_file():
        return []
    out: list[dict] = []
    in_table = False
    section = ""
    for line_no, raw in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        stripped = raw.strip()
        if stripped.startswith("## "):
            section = stripped[3:].strip()
            in_table = False
            continue
        if not stripped.startswith("|"):
            in_table = False
            continue
        cols = _md_cells(stripped)
        if len(cols) < 5:
            continue
        if cols[0] == "Assumption" and cols[1] == "Status":
            in_table = True
            continue
        if not in_table or set(cols[0]) <= {"-", ":", " "}:
            continue
        cm = _CODE_SPAN_RE.search(cols[0])
        if not cm:
            continue
        short = cm.group(1).strip()
        full = short if short.startswith("Cslib.") else f"Cslib.Crypto.{short}"
        status_raw = _clean_md_inline(cols[1]).lower()
        status = (
            "standard" if "standard" in status_raw
            else "novel" if "novel" in status_raw
            else "vocabulary" if "vocabulary" in status_raw
            else status_raw
        )
        src_raw = cols[2]
        loc_verified = (
            "locator not verified" not in src_raw.lower()
            and "status pending" not in status_raw
        )
        bib_keys = list(dict.fromkeys(_find_bracket_keys(src_raw)))
        nonvac_raw = cols[4]
        nonvac_file = ""
        nonvac_decl = ""
        lm = _search_md_link(nonvac_raw)
        if lm:
            href = lm[1].split("#", 1)[0]
            while href.startswith("../"):
                href = href[3:]
            if href.startswith("CslibFrontierTests/"):
                nonvac_file = href
        dm = _CODE_SPAN_RE.search(nonvac_raw)
        if dm:
            nonvac_decl = dm.group(1).strip()
        src_clean = _clean_md_inline(src_raw)
        if len(src_clean) > 200:
            src_clean = src_clean[:197].rstrip() + "…"
        # Precompile identifier-boundary regexes (including Lean dot-notation `F.DDH` when the
        # receiver's structure type `PrimeOrderGroupFamily` also appears in the theorem header).
        dot_re = owner_re = None
        if "." in short:
            owner_part, leaf = short.rsplit(".", 1)
            owner_tail = owner_part.rsplit(".", 1)[-1]
            # Avoid overly generic leaf names like `.Secure` unless paired with specific owner.
            if len(leaf) >= 3 and len(owner_tail) >= 3:
                dot_re = re.compile(rf"\.{re.escape(leaf)}(?![A-Za-z0-9_'])")
                owner_re = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(owner_tail)}(?![A-Za-z0-9_'])")
        out.append({
            "name": short,
            "full": full,
            "status": status,
            "locator_verified": loc_verified,
            "source": src_clean,
            "bib_keys": bib_keys,
            "nonvacuity_file": nonvac_file,
            "nonvacuity_decl": nonvac_decl,
            "section": section,
            "file": rel_path,
            "line": line_no,
            "_short_re": re.compile(rf"(?<![A-Za-z0-9_.']){re.escape(short)}(?![A-Za-z0-9_'])"),
            "_full_re": re.compile(rf"(?<![A-Za-z0-9_.']){re.escape(full)}(?![A-Za-z0-9_'])"),
            "_dot_re": dot_re,
            "_owner_re": owner_re,
        })
    return out


def match_assumptions(assumptions: list[dict], short_mod: str, topic: str, scope: str,
                      signatures: list[str]) -> list[dict]:
    """Match registered hardness assumptions referenced by a result's theorem statements or scope."""
    if not assumptions:
        return []
    sig_text = "\n".join(signatures)
    combined = sig_text + "\n" + scope
    is_crypto = (
        short_mod.startswith("Crypto.")
        or short_mod == "Crypto"
        or "crypto" in topic.lower()
        or "Cslib.Crypto." in combined
    )
    if not is_crypto:
        return []
    matched: list[dict] = []
    seen: set[str] = set()
    for a in assumptions:
        hit = bool(a["_full_re"].search(combined))
        if not hit and (short_mod.startswith("Crypto.") or "crypto" in topic.lower()):
            # Match short assumption name in theorem signature, or (for non-vocabulary specific
            # assumptions) in the registry scope note.
            if a["_short_re"].search(sig_text):
                hit = True
            elif a["_dot_re"] and a["_owner_re"] and a["_dot_re"].search(sig_text) and (
                a["_owner_re"].search(combined)
            ):
                hit = True
            elif a["status"] != "vocabulary" and a["_short_re"].search(scope):
                hit = True
        if hit and a["name"] not in seen:
            seen.add(a["name"])
            pub = {k: v for k, v in a.items() if not k.startswith("_")}
            matched.append(pub)
    # Prefer standard/novel concrete hardness assumptions before generic vocabulary notions,
    # and drop generic vocabulary noise if a concrete assumption already matched and the vocabulary
    # notion wasn't in the headline signature itself.
    has_concrete = any(m["status"] in ("standard", "novel") for m in matched)
    if has_concrete:
        matched = [m for m in matched if m["status"] != "vocabulary" or m["name"] in sig_text]
    order = {"novel": 0, "standard": 1, "vocabulary": 2}
    matched.sort(key=lambda m: (order.get(m["status"], 3), m["name"]))
    return matched[:6]


# --------------------------------------------------------------------------------------------
# Guide & Test-witness scanners

_GUIDE_DOC_RE = re.compile(r'^#doc\s*\(Manual\)\s*"([^"]+)"', re.M)
_GUIDE_TAG_RE = re.compile(r'^\s*tag\s*:=\s*"([^"]+)"', re.M)
_GUIDE_NAME_RE = re.compile(r"\{name\}`([^`]+)`")


def verso_slug(title: str) -> str:
    """Verso's multi-page chapter directory slug for a `#doc (Manual)` title."""
    return re.sub(r"[^A-Za-z0-9]+", "-", title).strip("-")


def scan_guide(repo: Path) -> tuple[list[dict], dict[str, list[int]], dict[str, list[int]]]:
    """Scan `guide/CslibFrontierGuide/*.lean` for bidirectional module & declaration links.

    Returns `(chapters, mod_to_chapters, decl_to_chapters)` where `chapters[i]` is
    `{"title": ..., "url": "guide/<Slug>/#<tag>"}` (relative to `meta.apiRoot`)."""
    gdir = repo / "guide" / "CslibFrontierGuide"
    if not gdir.is_dir():
        return [], {}, {}
    built_root = repo / "guide" / ".lake" / "build" / "site" / "html-multi"
    built_dirs = (
        {p.name.lower(): p.name for p in built_root.iterdir() if p.is_dir()}
        if built_root.is_dir()
        else {}
    )
    chapters: list[dict] = []
    mod_map: dict[str, list[int]] = defaultdict(list)
    decl_map: dict[str, list[int]] = defaultdict(list)

    for fpath in sorted(gdir.glob("*.lean")):
        if fpath.name == "ApiDocs.lean":
            continue
        text = fpath.read_text(encoding="utf-8", errors="replace")
        dm = _GUIDE_DOC_RE.search(text)
        if not dm:
            continue
        title = dm.group(1).strip()
        # Look for the document-level `%%% tag := "..." %%%` immediately following `#doc`.
        after = text[dm.end():dm.end() + 400]
        tm = _GUIDE_TAG_RE.search(after)
        tag = tm.group(1).strip() if tm else ""
        slug = verso_slug(title)
        if built_dirs:
            slug = built_dirs.get(slug.lower(), slug)
        url = f"guide/{slug}/#{tag}" if tag else f"guide/{slug}/"
        ci = len(chapters)
        chapters.append({"title": title, "url": url})
        for imp in _LEAN_IMPORT_RE.findall(text):
            if imp.startswith("CslibFrontier."):
                short_m = imp.removeprefix("CslibFrontier.")
                if ci not in mod_map[short_m]:
                    mod_map[short_m].append(ci)
        for dname in _GUIDE_NAME_RE.findall(text):
            dname = dname.strip()
            if dname and ci not in decl_map[dname]:
                decl_map[dname].append(ci)
    return chapters, dict(mod_map), dict(decl_map)


def scan_tests(repo: Path, lib_short_mods: set[str], max_imports_per_test: int = 25,
               max_tests_per_mod: int = 5) -> dict[str, list[str]]:
    """Map library short module names to focused `CslibFrontierTests/` files that test them."""
    tdir = repo / "CslibFrontierTests"
    if not tdir.is_dir():
        return {}
    by_mod: dict[str, list[str]] = defaultdict(list)
    for tf in sorted(tdir.rglob("*.lean")):
        rel = tf.relative_to(repo).as_posix()
        # Check exact mirrored path first (`CslibFrontierTests/X/Y.lean` -> `X.Y`).
        mirror = tf.relative_to(tdir).with_suffix("").as_posix().replace("/", ".")
        if mirror in lib_short_mods:
            by_mod[mirror].insert(0, rel)
        try:
            with tf.open("rb") as fh:
                head = fh.read(12288)
        except OSError:
            continue
        imps = [
            h.normalize_module(m.decode("utf-8", "ignore")).removeprefix("CslibFrontier.")
            for m in re.findall(rb"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(CslibFrontier\.[\w.']+)",
                                head, re.M)
        ]
        if not imps or len(imps) > max_imports_per_test:
            continue
        for sm in imps:
            if sm in lib_short_mods and rel not in by_mod[sm]:
                by_mod[sm].append(rel)
    return {sm: paths[:max_tests_per_mod] for sm, paths in by_mod.items() if paths}


# --------------------------------------------------------------------------------------------
# Library declaration, docstring & signature extraction (optional api-docs.db + pure Python)

_DECL_HEADER_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*"
    r"((?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|scoped|local|irreducible_def)\s+)*)"
    r"(theorem|lemma|def|abbrev|opaque|structure|inductive|class|irreducible_def)\s+"
    r"(?:«([^»]+)»|([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*))"
)
_SCOPE_RE = re.compile(r"^(namespace|section|end)(?:\s+([A-Za-z_][\w.'₀-₉]*))?\s*(?:--.*)?$")
_KIND_CODE = {
    "theorem": "t",
    "lemma": "t",
    "thm": "t",
    "def": "d",
    "abbrev": "a",
    "opaque": "d",
    "structure": "s",
    "class": "c",
    "inductive": "i",
}
_KIND_PRIORITY = {"t": 0, "s": 1, "c": 1, "i": 1, "d": 2, "a": 3}

# Execution-model clue bitmask stored per module.
HINT_COMPUTABLE_DEF = 1
HINT_WORDRAM = 2
HINT_PROBCOMP = 4
HINT_FREEM_QUERY = 8
HINT_TM = 16
HINT_CIRCUIT = 32


def summarize_module_doc(raw: str, max_len: int = 140) -> str:
    """Extract a crisp one-line summary from a module's `/-! ... -/` docstring."""
    if not raw:
        return ""
    lines = raw.strip().splitlines()
    heading = ""
    body_lines: list[str] = []
    started = False
    for ln in lines:
        s = ln.strip()
        if not heading and s.startswith("# "):
            heading = _clean_md_inline(s[2:].strip())
            continue
        if s.startswith("## "):
            break
        if not s:
            if started:
                break
            continue
        if s.startswith(("- ", "* ", "|", "```")):
            if started:
                break
            continue
        started = True
        body_lines.append(s)
        if sum(len(x) for x in body_lines) > max_len + 40:
            break
    para = _clean_md_inline(" ".join(body_lines))
    # Take the first sentence when concise.
    if para:
        sm = re.search(r"(?<=[a-z0-9)\]`])\.\s+[A-Z]", para)
        first = para[:sm.start() + 1] if sm else para
        out = first
    else:
        out = heading
    if len(out) > max_len:
        out = out[:max_len - 1].rstrip(" ,;:") + "…"
    return out


def clean_decl_doc(raw: str, max_len: int = 560) -> str:
    """Clean a Lean `/-- ... -/` docstring for readable display."""
    if not raw:
        return ""
    # Preserve paragraph breaks as single newlines, collapse intra-paragraph whitespace.
    paras: list[str] = []
    cur: list[str] = []
    for ln in raw.strip().splitlines():
        s = ln.strip()
        if not s:
            if cur:
                paras.append(re.sub(r"\s+", " ", " ".join(cur)).strip())
                cur = []
        else:
            cur.append(s)
    if cur:
        paras.append(re.sub(r"\s+", " ", " ".join(cur)).strip())
    out = "\n\n".join(paras[:3])
    if len(out) > max_len:
        out = out[:max_len - 1].rstrip(" ,;:") + "…"
    return out


def _scan_lean_file(text: str) -> tuple[str, list[tuple[str, str, int, bool]], int]:
    """Fast single-pass scan of a Lean module returning `(mod_doc_summary, decls, model_hints)`.

    Each entry in `decls` is `(full_name, kind_code, line_1based, is_private)`."""
    mod_doc = ""
    md_start = text.find("/-!")
    if 0 <= md_start < 4000:
        # Find matching `-/` tracking nested block comments.
        i = md_start + 3
        depth = 1
        n = len(text)
        while i < n and depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                if depth == 0:
                    mod_doc = summarize_module_doc(text[md_start + 3:i])
                    break
                i += 2
            else:
                i += 1

    hints = 0
    head_sample = text[:16000]
    if "WordRAM" in head_sample or "WramProgram" in head_sample:
        hints |= HINT_WORDRAM
    if any(k in head_sample for k in ("ProbComp", "OracleComp", "IsPPT", "IsOraclePPT", "Cslib.Crypto")):
        hints |= HINT_PROBCOMP
    if any(k in head_sample for k in ("FreeM", "DecisionTree", "QueryTree", "QueryComplex")):
        hints |= HINT_FREEM_QUERY
    if any(k in head_sample for k in ("Turing.TM", "PolyTime", "LogSpace", "NPComplete",
                                      "InDTIME", "InNTIME", "InDSPACE")):
        hints |= HINT_TM
    if any(k in head_sample for k in ("BooleanCircuit", "Cslib.Circuits", "CircuitFamily",
                                      "DeMorgan", "ThresholdCircuit")):
        hints |= HINT_CIRCUIT

    # Scope stack: list of `(kind, raw_label, added_ns_parts)`.
    scopes: list[tuple[str, str, list[str]]] = []
    ns_parts: list[str] = []
    in_private_section = False
    block_depth = 0
    decls: list[tuple[str, str, int, bool]] = []

    for line_no, raw_line in enumerate(text.splitlines(), 1):
        # Update block-comment depth across the line; track whether line starts outside comments.
        starts_outside = block_depth == 0
        i, n = 0, len(raw_line)
        while i < n:
            if block_depth > 0:
                k = raw_line.find("/-", i)
                j = raw_line.find("-/", i)
                if k != -1 and (j == -1 or k < j):
                    block_depth += 1
                    i = k + 2
                elif j != -1:
                    block_depth -= 1
                    i = j + 2
                else:
                    break
            else:
                c = raw_line.find("--", i)
                k = raw_line.find("/-", i)
                if c != -1 and (k == -1 or c < k):
                    break
                if k != -1:
                    block_depth = 1
                    i = k + 2
                else:
                    break

        if not starts_outside or not raw_line or raw_line[0] in (" ", "\t", "-", "/"):
            continue
        stripped = raw_line.strip()
        if stripped.startswith("private section"):
            in_private_section = True
            scopes.append(("section", "", []))
            continue
        if stripped.startswith("public section"):
            in_private_section = False
            scopes.append(("section", "", []))
            continue
        sm = _SCOPE_RE.match(raw_line)
        if sm:
            kw, label = sm.group(1), sm.group(2) or ""
            if kw == "namespace" and label:
                parts = [p for p in label.split(".") if p]
                scopes.append(("namespace", label, parts))
                ns_parts.extend(parts)
            elif kw == "section":
                scopes.append(("section", label, []))
            elif kw == "end":
                if not label:
                    if scopes:
                        _, _, added = scopes.pop()
                        if added:
                            del ns_parts[-len(added):]
                    in_private_section = False
                else:
                    # Pop frames matching `label` (which may close multi-part `Foo.Bar`).
                    rem = [p for p in label.split(".") if p]
                    while scopes and rem:
                        sk, sl, added = scopes.pop()
                        if added:
                            del ns_parts[-len(added):]
                        if sl == label:
                            break
                        if sk == "section" and sl == rem[-1]:
                            break
                        if added and len(added) <= len(rem) and rem[-len(added):] == added:
                            rem = rem[:-len(added)]
                        else:
                            break
                    if not scopes:
                        in_private_section = False
            continue

        dm = _DECL_HEADER_RE.match(raw_line)
        if not dm:
            continue
        mods_str, kw = dm.group(1) or "", dm.group(2)
        raw_name = (dm.group(3) or dm.group(4) or "").strip()
        if not raw_name:
            continue
        is_priv = in_private_section or ("private" in mods_str.split()) or ("local" in mods_str.split())
        if kw == "def" and not is_priv and "noncomputable" not in mods_str.split():
            hints |= HINT_COMPUTABLE_DEF
        if raw_name.startswith("_root_."):
            full = raw_name[len("_root_."):]
        elif ns_parts:
            full = ".".join(ns_parts) + "." + raw_name
        else:
            full = raw_name
        decls.append((full, _KIND_CODE.get(kw, "d"), line_no, is_priv))

    return mod_doc, decls, hints


def _load_api_docs_db(db_path: Path) -> tuple[dict[str, str], dict[str, tuple[str, str, int, str]]]:
    """Read `docbuild/.lake/build/api-docs.db` strictly read-only if present and compatible."""
    if not db_path.is_file():
        return {}, {}
    mod_docs: dict[str, str] = {}
    decl_info: dict[str, tuple[str, str, int, str]] = {}
    try:
        uri = f"file:{db_path.resolve().as_posix()}?mode=ro"
        with closing(sqlite3.connect(uri, uri=True, timeout=5.0)) as db:
            tables = {r[0] for r in db.execute(
                "SELECT name FROM sqlite_master WHERE type = 'table'"
            )}
            if "module_docs_markdown" in tables:
                cur = db.execute(
                    "SELECT module_name, text FROM module_docs_markdown "
                    "WHERE module_name LIKE 'CslibFrontier.%' ORDER BY module_name, position"
                )
                for mname, txt in cur:
                    sm = mname.removeprefix("CslibFrontier.")
                    if sm not in mod_docs and txt:
                        s = summarize_module_doc(txt)
                        if s:
                            mod_docs[sm] = s
            if "name_info" in tables:
                has_ranges = "declaration_ranges" in tables
                has_docs = "declaration_markdown_docstrings" in tables
                cols = {r[1] for r in db.execute("PRAGMA table_info(name_info)")}
                if {"module_name", "position", "name"} <= cols:
                    kind_expr = "n.kind" if "kind" in cols else "'def'"
                    render_filter = "AND n.render = 1" if "render" in cols else ""
                    line_expr = "COALESCE(r.start_line, 0)" if has_ranges else "0"
                    doc_expr = "COALESCE(d.text, '')" if has_docs else "''"
                    joins = ""
                    if has_ranges:
                        joins += (" LEFT JOIN declaration_ranges r "
                                  "ON r.module_name = n.module_name AND r.position = n.position")
                    if has_docs:
                        joins += (" LEFT JOIN declaration_markdown_docstrings d "
                                  "ON d.module_name = n.module_name AND d.position = n.position")
                    sql = (f"SELECT n.name, n.module_name, {kind_expr}, {line_expr}, {doc_expr} "
                           f"FROM name_info n{joins} "
                           f"WHERE n.module_name LIKE 'CslibFrontier.%' {render_filter}")
                    for name, mname, kind, sline, doc in db.execute(sql):
                        kc = _KIND_CODE.get((kind or "").lower())
                        if kc is None:
                            continue
                        decl_info[name] = (mname, kc, int(sline or 0), doc or "")
    except (sqlite3.Error, OSError):
        return {}, {}
    return mod_docs, decl_info


def _load_decl_bmp(bmp_path: Path) -> dict[str, str]:
    """Read `declaration-data.bmp` if present: returns `decl_name -> full_module_name`."""
    if not bmp_path.is_file():
        return {}
    try:
        raw = json.loads(bmp_path.read_text(encoding="utf-8", errors="replace"))
        decls = raw.get("declarations")
        if not isinstance(decls, dict):
            return {}
        out: dict[str, str] = {}
        for name, info in decls.items():
            link = info.get("docLink", "") if isinstance(info, dict) else ""
            if link.startswith("./CslibFrontier/") and ".html" in link:
                mod = link[2:].split(".html", 1)[0].replace("/", ".")
                out[name] = mod
        return out
    except (OSError, json.JSONDecodeError):
        return {}


class LibraryIndex:
    """Indexed declaration, module docstring, and model-clue metadata across `CslibFrontier/`."""

    def __init__(self, repo: Path, lib_paths: list[str], api_db: Path | None = None,
                 decl_bmp: Path | None = None):
        self.repo = repo
        self.mod_doc: dict[str, str] = {}
        self.mod_headlines: dict[str, list[list]] = {}
        self.mod_hints: dict[str, int] = {}
        # full_name -> (full_module, kind_code, line_1based)
        self.decl_map: dict[str, tuple[str, str, int]] = {}
        self.ambiguous_full: set[str] = set()
        self.db_docs: dict[str, str] = {}
        # tail_name -> list[(full_module, full_name)]
        self.tail_map: dict[str, list[tuple[str, str]]] = defaultdict(list)

        db_path = api_db or (repo / "docbuild" / ".lake" / "build" / "api-docs.db")
        bmp_path = decl_bmp or (
            repo / "docbuild" / ".lake" / "build" / "doc" / "declarations" / "declaration-data.bmp"
        )
        db_mod_docs, db_decls = _load_api_docs_db(db_path)
        bmp_decls = _load_decl_bmp(bmp_path)
        self.has_api_db = bool(db_decls)

        db_by_mod: dict[str, list[tuple[str, str, int]]] = defaultdict(list)
        for name, (mname, kc, sline, doc) in db_decls.items():
            self.decl_map[name] = (mname, kc, sline)
            if doc:
                self.db_docs[name] = doc
            sm = mname.removeprefix("CslibFrontier.")
            db_by_mod[sm].append((name, kc, sline))
            tail = name.rsplit(".", 1)[-1]
            self.tail_map[tail].append((mname, name))

        for rel in lib_paths:
            fpath = repo / rel
            full_mod = h.module_of(rel)
            short_mod = full_mod.removeprefix("CslibFrontier.")
            if not fpath.is_file():
                continue
            try:
                text = fpath.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            doc, decls, hints = _scan_lean_file(text)
            self.mod_hints[short_mod] = hints
            chosen_doc = db_mod_docs.get(short_mod) or doc
            if chosen_doc:
                self.mod_doc[short_mod] = chosen_doc

            pub_decls: list[tuple[str, str, int]] = []
            scanned_line: dict[str, int] = {}
            for fname, kc, line_no, is_priv in decls:
                if is_priv:
                    continue
                pub_decls.append((fname, kc, line_no))
                scanned_line[fname] = line_no
                tail = fname.rsplit(".", 1)[-1]
                prev = self.decl_map.get(fname)
                if prev is None:
                    self.decl_map[fname] = (full_mod, kc, line_no)
                    self.tail_map[tail].append((full_mod, fname))
                elif prev[0] == full_mod:
                    # Normalize `api-docs.db` `declaration_ranges.start_line` (which points at
                    # leading docstrings / standalone `@[...]` attributes) to the header line.
                    self.decl_map[fname] = (prev[0], prev[1], line_no)
                else:
                    self.ambiguous_full.add(fname)
                    self.tail_map[tail].append((full_mod, fname))

            db_entries = db_by_mod.get(short_mod)
            if db_entries:
                src_lines: list[str] | None = None
                norm_db: list[tuple[str, str, int]] = []
                for dname, dkc, dline in db_entries:
                    nline = scanned_line.get(dname)
                    if nline is None and dline > 0:
                        if src_lines is None:
                            src_lines = text.splitlines()
                        if dline <= len(src_lines):
                            adv = _advance_to_decl_line(src_lines, dline - 1)
                            nline = adv + 1 if adv < len(src_lines) else dline
                    final_line = nline if nline is not None else dline
                    if dname in self.decl_map and self.decl_map[dname][0] == full_mod:
                        self.decl_map[dname] = (full_mod, self.decl_map[dname][1], final_line)
                    norm_db.append((dname, dkc, final_line))
                source_for_headlines = norm_db
            else:
                source_for_headlines = pub_decls
            if source_for_headlines:
                # Pick up to 8 representative public declarations: theorems & main types/defs first,
                # keeping later (endpoint) theorems in a module well-represented.
                theorems = [d for d in source_for_headlines if d[1] == "t"]
                defs = [d for d in source_for_headlines if d[1] != "t"]
                defs.sort(key=lambda d: (_KIND_PRIORITY.get(d[1], 9), d[2]))
                picked: list[tuple[str, str, int]] = []
                # Endpoint theorems typically sit at the bottom of a Lean file.
                if theorems:
                    picked.extend(theorems[-5:][::-1])
                picked.extend(defs[:max(0, 8 - len(picked))])
                if len(picked) < 8 and len(theorems) > 5:
                    picked.extend(theorems[:-5][-max(0, 8 - len(picked)):][::-1])
                self.mod_headlines[short_mod] = [[n, kc, ln] for n, kc, ln in picked[:8]]

        for name, mname in bmp_decls.items():
            if name not in self.decl_map:
                self.decl_map[name] = (mname, "t", 0)
                tail = name.rsplit(".", 1)[-1]
                self.tail_map[tail].append((mname, name))

    def resolve_decl(
        self,
        ident: str,
        hint_modules: list[str] | None = None,
        opens: list[str] | None = None,
        *,
        require_unique: bool = False,
    ) -> tuple[str, str, int] | None:
        """Resolve a full or partially-qualified Lean identifier to `(full_module, full_name, line)`.

        When `require_unique` is set (used by textbook audit backtick linking), ambiguous short
        or colliding identifiers return `None` unless `hint_modules` pins them down to one module."""
        if ident in self.decl_map and ident not in self.ambiguous_full:
            m, _, ln = self.decl_map[ident]
            return m, ident, ln
        if ident in self.decl_map and not require_unique and not hint_modules:
            m, _, ln = self.decl_map[ident]
            return m, ident, ln
        if not require_unique:
            for ns in (opens or ()):
                cand = f"{ns}.{ident}"
                if cand in self.decl_map:
                    m, _, ln = self.decl_map[cand]
                    return m, cand, ln
            for pfx in ("Cslib.", "Cslib.Complexity.", "Cslib.Crypto.", "Cslib.Algorithms.",
                        "Cslib.GameTheory.", "Turing."):
                cand = pfx + ident
                if cand in self.decl_map:
                    m, _, ln = self.decl_map[cand]
                    return m, cand, ln
        tail = ident.rsplit(".", 1)[-1]
        cands = self.tail_map.get(tail, [])
        if not cands:
            return None
        suffix = "." + ident
        # Deduplicate `(module, full_name)` pairs preserving order.
        matching = list(dict.fromkeys(
            (m, fn) for m, fn in cands if fn == ident or fn.endswith(suffix)
        ))
        if not matching:
            return None
        if hint_modules:
            hset = set(hint_modules)
            in_hint = [(m, fn) for m, fn in matching if m in hset]
            if len(in_hint) == 1:
                m, fn = in_hint[0]
                return m, fn, self.decl_map[fn][2]
            if in_hint and not require_unique:
                m, fn = in_hint[0]
                return m, fn, self.decl_map[fn][2]
        if len(matching) == 1:
            m, fn = matching[0]
            return m, fn, self.decl_map[fn][2]
        if require_unique:
            return None
        # Prefer exact match on fewer extra namespace segments.
        matching.sort(key=lambda pair: (pair[1].count("."), pair[0], pair[1]))
        m, fn = matching[0]
        return m, fn, self.decl_map[fn][2]


def _is_standalone_attr_line(line: str) -> bool:
    """True when `line` contains only `@[...]` attribute block(s) (and optional `--` comment)."""
    s = line.lstrip()
    if not s.startswith("@["):
        return False
    k, n = 0, len(s)
    depth = 0
    in_str = False
    while k < n:
        if in_str:
            if s[k] == "\\":
                k += 2
                continue
            if s[k] == '"':
                in_str = False
            k += 1
            continue
        if s[k] == '"':
            in_str = True
            k += 1
            continue
        if depth == 0:
            while k < n and s[k] in " \t":
                k += 1
            if k >= n or s.startswith("--", k):
                return True
            if s.startswith("@[", k):
                depth = 1
                k += 2
                continue
            return False
        if s[k] == "[":
            depth += 1
        elif s[k] == "]":
            depth -= 1
        k += 1
    return depth == 0


def _extract_preceding_docstring(lines: list[str], decl_idx: int) -> str:
    """Extract `/-- ... -/` docstring immediately above 0-based `decl_idx` (skipping standalone `@[...]` attrs)."""
    j = decl_idx - 1
    while j >= 0:
        s = lines[j].strip()
        if not s or _is_standalone_attr_line(lines[j]):
            j -= 1
            continue
        break
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return ""
    end_line = j
    while j >= 0:
        pos = lines[j].find("/--")
        if pos != -1:
            chunk = "\n".join([lines[j][pos + 3:]] + lines[j + 1:end_line + 1])
            if chunk.rstrip().endswith("-/"):
                chunk = chunk.rstrip()[:-2]
            return clean_decl_doc(chunk)
        # Abort if we hit a plain comment or code line before seeing `/--`.
        if j < end_line and lines[j].strip().startswith("/-!"):
            return ""
        j -= 1
    return ""


_SIG_KW_RE = re.compile(
    r"(theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance)\b"
)
_DECL_LEAD_RE = re.compile(
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\b"
)
_SIG_NEXT_DECL_RE = re.compile(
    r"(?:/--|/-!|@\[|private\b|protected\b|public\b|noncomputable\b|unsafe\b|partial\b|"
    r"theorem\b|lemma\b|def\b|abbrev\b|opaque\b|structure\b|inductive\b|class\b|instance\b|"
    r"axiom\b|end\b|namespace\b|section\b)"
)
_EQ_ARM_HEADER_KWS = frozenset({"def", "abbrev", "theorem", "lemma", "instance"})


def _advance_to_decl_line(lines: list[str], start_idx: int) -> int:
    """Advance past leading blank lines, comments, docstrings, and standalone `@[...]` blocks.

    Stops immediately on a line that already carries a declaration keyword (including
    inline-attributed headers such as `@[simp] theorem ...` or `@[expose] def ...`).
    """
    i = start_idx
    n = len(lines)
    while i < n:
        s = lines[i].lstrip()
        if not s or s.startswith("--"):
            i += 1
            continue
        if s.startswith("/-"):
            # In Lean 4, `"` inside `/- ... -/` comments is ordinary prose, not a string literal.
            depth = 0
            j = i
            while j < n:
                ln = lines[j]
                k = 0
                while k < len(ln):
                    if ln.startswith("/-", k):
                        depth += 1
                        k += 2
                        continue
                    if ln.startswith("-/", k):
                        depth -= 1
                        k += 2
                        if depth <= 0:
                            rest = ln[k:].lstrip()
                            if rest and not rest.startswith("--") and _DECL_LEAD_RE.match(rest):
                                return j
                            break
                        continue
                    k += 1
                j += 1
                if depth <= 0:
                    break
            i = j
            continue
        if s.startswith("@["):
            j = i
            pos = lines[i].find("@[")
            depth = 0
            in_str = False
            while j < n:
                ln = lines[j]
                k = pos if j == i else 0
                while k < len(ln):
                    if in_str:
                        if ln[k] == "\\":
                            k += 2
                            continue
                        if ln[k] == '"':
                            in_str = False
                        k += 1
                        continue
                    if ln[k] == '"':
                        in_str = True
                        k += 1
                        continue
                    if depth == 0:
                        while k < len(ln) and ln[k] in " \t":
                            k += 1
                        if k >= len(ln) or ln.startswith("--", k):
                            break
                        if ln.startswith("@[", k):
                            depth = 1
                            k += 2
                            continue
                        return i
                    if ln[k] == "[":
                        depth += 1
                    elif ln[k] == "]":
                        depth -= 1
                    k += 1
                if depth == 0:
                    i = j + 1
                    break
                j += 1
            else:
                return start_idx
            continue
        return i
    return start_idx


_NON_PAT_TWO = (":=", "->", "<-", "<=", ">=", "!=", "==", "&&", "||", "|>")
_NON_PAT_ONE = frozenset("=<>≤≥≠↔→←∧∨∈∉⊆⊂∀∃")


def _looks_like_eq_arm(chunk: str, pipe_pos: int) -> bool:
    """True when `|` at `pipe_pos` opens a top-level equation-compiler arm `| pat => rhs`.

    Accepts single-line (`| .zero | .epsilon => 0`) and multi-line (`| .a | .b\\n  | .c => ...`)
    or-pattern arms while rejecting continuation expressions like `|x| ≤ 1` or spaced `| x | ≤ 1`.
    """
    n = len(chunk)
    if pipe_pos >= n or chunk[pipe_pos] != "|":
        return False
    # Equation-compiler arms separate `|` from the pattern with whitespace; `|x|` norm/abs bars do not.
    if pipe_pos + 1 >= n or chunk[pipe_pos + 1] not in " \t\r\n":
        return False
    paren = brack = brace = angle = 0
    in_str = False
    block_c = 0
    k = pipe_pos + 1
    while k < n:
        if block_c > 0:
            if chunk.startswith("/-", k):
                block_c += 1
                k += 2
            elif chunk.startswith("-/", k):
                block_c -= 1
                k += 2
            else:
                k += 1
            continue
        if in_str:
            if chunk[k] == "\\":
                k += 2
                continue
            if chunk[k] == '"':
                in_str = False
            k += 1
            continue
        if chunk.startswith("--", k):
            nl = chunk.find("\n", k)
            k = n if nl < 0 else nl + 1
            continue
        if chunk.startswith("/-", k):
            block_c = 1
            k += 2
            continue
        ch = chunk[k]
        if ch == '"':
            in_str = True
            k += 1
            continue
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            brack += 1
        elif ch == "]":
            brack = max(0, brack - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            angle = max(0, angle - 1)
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0:
            if chunk.startswith("=>", k):
                return True
            # Relations, arrows, and boolean/definition operators cannot occur at depth 0
            # inside a Lean 4 equation-compiler pattern before `=>`.
            if chunk[k:k + 2] in _NON_PAT_TWO or ch in _NON_PAT_ONE:
                return False
            if ch == "|":
                # In an or-pattern `| pat1 | pat2 =>`, each subsequent `|` is followed by
                # whitespace and another pattern on the same line, whereas a closing bar in
                # `| x |` is flush with a following token or sits at EOL.
                if k + 1 >= n or chunk[k + 1] not in " \t":
                    return False
                q = k + 1
                while q < n and chunk[q] in " \t":
                    q += 1
                if q >= n or chunk[q] in "\r\n":
                    return False
            if ch == "\n" and k + 1 < n and chunk[k + 1] not in (" ", "\t", "\r", "\n"):
                if _SIG_NEXT_DECL_RE.match(chunk, k + 1):
                    return False
        k += 1
    return False


def _extract_signature_at(lines: list[str], decl_idx: int, max_chars: int = 1100) -> str:
    """Extract the Lean declaration header starting at 0-based `decl_idx` up to its proof/body."""
    chunk = "\n".join(lines[decl_idx:min(len(lines), decl_idx + 45)])
    # Scan forward at delimiter depth 0 until top-level `:=`, `where`, equation-compiler arm, or next decl.
    paren = brack = brace = angle = 0
    in_str = False
    block_c = 0
    i, n = 0, len(chunk)
    end = n
    header_kw = ""
    saw_top_match = False
    while i < n:
        if block_c > 0:
            if chunk.startswith("/-", i):
                block_c += 1
                i += 2
            elif chunk.startswith("-/", i):
                block_c -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            if chunk[i] == "\\":
                i += 2
                continue
            if chunk[i] == '"':
                in_str = False
            i += 1
            continue
        if chunk.startswith("--", i):
            nl = chunk.find("\n", i)
            i = n if nl < 0 else nl + 1
            continue
        if chunk.startswith("/-", i):
            block_c = 1
            i += 2
            continue
        ch = chunk[i]
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            brack += 1
        elif ch == "]":
            brack = max(0, brack - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            angle = max(0, angle - 1)
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0:
            if not header_kw:
                if i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] in "_.'"):
                    m_kw = _SIG_KW_RE.match(chunk, i)
                    if m_kw:
                        header_kw = m_kw.group(1)
            else:
                if (
                    chunk.startswith("match", i)
                    and (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] in "_.'"))
                    and (i + 5 >= n or not (chunk[i + 5].isalnum() or chunk[i + 5] in "_.'"))
                ):
                    saw_top_match = True
                if chunk.startswith(":=", i) and (i == 0 or chunk[i - 1] in " \t\r\n)]}⟩"):
                    end = i
                    break
                if (
                    chunk.startswith("where", i)
                    and (i == 0 or not (chunk[i - 1].isalnum() or chunk[i - 1] == "_"))
                    and (i + 5 >= n or not (chunk[i + 5].isalnum() or chunk[i + 5] == "_"))
                ):
                    end = i
                    break
                if ch == "\n" and i + 1 < n:
                    if header_kw in _EQ_ARM_HEADER_KWS and not saw_top_match:
                        p = i + 1
                        while p < n and chunk[p] in " \t":
                            p += 1
                        if p < n and chunk[p] == "|" and _looks_like_eq_arm(chunk, p):
                            end = i
                            break
                    if chunk[i + 1] not in (" ", "\t", "\r", "\n", "|"):
                        # Blank line or unindented next declaration stops a signature without `:=`.
                        if _SIG_NEXT_DECL_RE.match(chunk, i + 1):
                            end = i
                            break
        i += 1

    sig = chunk[:end].rstrip()
    # Strip inline `-- ...` comments and clean trailing whitespace per line.
    cleaned_lines = []
    for ln in sig.splitlines():
        cpos = ln.find(" --")
        if cpos != -1 and '"' not in ln[cpos:]:
            ln = ln[:cpos]
        r = ln.rstrip()
        if r:
            cleaned_lines.append(r)
    sig = "\n".join(cleaned_lines).strip()
    if len(sig) > max_chars:
        sig = sig[:max(1, max_chars - 2)].rstrip() + " …"
    return sig


class TheoremExtractor:
    """Cached per-file extractor for exact theorem line numbers, signatures, and docstrings."""

    def __init__(self, repo: Path, lib_index: LibraryIndex):
        self.repo = repo
        self.lib = lib_index
        self._file_lines: dict[str, list[str]] = {}

    def _lines(self, full_mod: str) -> list[str]:
        if full_mod not in self._file_lines:
            p = self.repo / (full_mod.replace(".", "/") + ".lean")
            if p.is_file():
                try:
                    self._file_lines[full_mod] = p.read_text(
                        encoding="utf-8", errors="replace"
                    ).splitlines()
                except OSError:
                    self._file_lines[full_mod] = []
            else:
                self._file_lines[full_mod] = []
        return self._file_lines[full_mod]

    def extract(self, full_name: str, full_mod: str) -> dict:
        """Return `{name, module, line, signature, doc}` for a theorem/declaration."""
        info = self.lib.decl_map.get(full_name)
        mod = full_mod or (info[0] if info else "")
        line = info[2] if (info and (not mod or info[0] == mod)) else 0
        lines = self._lines(mod) if mod else []

        # Fallback search by tail identifier inside `mod` when `line` wasn't indexed
        # (e.g., macro-generated or multi-part scoped declaration).
        if lines and (line <= 0 or line > len(lines)):
            tail = full_name.rsplit(".", 1)[-1]
            pat = re.compile(
                rf"\b(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\s+"
                rf"(?:[\w.']+\.)?{re.escape(tail)}(?![\w.'₀-₉])"
            )
            for idx, ln in enumerate(lines):
                if ln and ln[0] not in (" ", "\t", "-", "/") and pat.search(ln):
                    line = idx + 1
                    break

        # If `api-docs.db` pointed at a preceding docstring or standalone `@[...]` line,
        # advance to the declaration header without skipping inline `@[...] theorem ...` headers.
        sig_idx = line - 1 if 1 <= line <= len(lines) else -1
        if sig_idx >= 0:
            sig_idx = _advance_to_decl_line(lines, sig_idx)
            if sig_idx < len(lines):
                line = sig_idx + 1
            else:
                sig_idx = line - 1

        sig = _extract_signature_at(lines, sig_idx) if 0 <= sig_idx < len(lines) else ""
        doc = self.lib.db_docs.get(full_name)
        doc_str = (
            clean_decl_doc(doc)
            if doc
            else (_extract_preceding_docstring(lines, sig_idx) if 0 <= sig_idx < len(lines) else "")
        )
        out: dict = {"name": full_name, "module": mod}
        if line > 0:
            out["line"] = line
        if sig:
            out["sig"] = sig
        if doc_str:
            out["doc"] = doc_str
        return out


# --------------------------------------------------------------------------------------------
# Execution model & honest source-review classification

MODELS: list[tuple[str, str]] = [
    ("Word RAM", "Unit-cost Word RAM machine program with explicit word width and step bound."),
    ("ProbComp / Crypto", "Probabilistic computation (ProbComp / OracleComp) or computational cryptography model."),
    ("Multi-tape TM", "Explicit multi-tape Turing machine, polynomial-time, or space-bounded complexity model."),
    ("Circuit", "Boolean, threshold, algebraic, or formula circuit complexity model."),
    ("FreeM Query", "Query / decision-tree / oracle-query (FreeM) or communication protocol model."),
    ("Executable Lean", "Total executable Lean algorithm or data structure with proved correctness."),
    ("Mathematical", "Pure mathematical, combinatorial, probabilistic, logical, or game-theoretic formalization."),
]

REVIEW_LEVELS: list[tuple[str, str, str]] = [
    ("human", "Human source-checked",
     "Statement checked against the cited primary source by a human reviewer."),
    ("external_agent", "Outside-fleet agent check",
     "Statement checked against the primary source by an agent outside the authoring fleet "
     "(0 human reviews; agent review is not human review)."),
    ("agent", "Agent source-checked",
     "Statement checked against the primary source by a non-authoring agent "
     "(0 human reviews; agent review is not human review)."),
    ("recorded_located", "Recorded (locator verified)",
     "Citation in CslibFrontierResults records an explicit source theorem and page/section "
     "locator (not independently human source-reviewed)."),
    ("recorded_unverified", "Recorded (locator unverified)",
     "Citation in CslibFrontierResults has one or more source theorem numbers or locators marked "
     "unverified; awaiting primary-source verification."),
    ("original", "Library original",
     "Original result formulated in cslib-frontier rather than claiming an external theorem."),
]
REVIEW_META = {k: (lbl, tip) for k, lbl, tip in REVIEW_LEVELS}


def classify_model(short_mod: str, topic: str, scope: str, signatures: list[str],
                   mod_hints: int = 0) -> str:
    """Infer the primary execution or formalization model of a module or registered result."""
    sig = "\n".join(signatures)
    text = f"{sig}\n{scope}"
    tl = topic.lower()

    if (
        "WordRAM" in short_mod
        or re.search(r"\b(?:WordRAM|WramProgram|computesListInTime|computesInTime)\b", text)
    ):
        return "Word RAM"
    if (
        short_mod.startswith("Crypto.")
        or short_mod == "Crypto"
        or "crypto" in tl
        or re.search(r"\b(?:ProbComp|OracleComp|IsPPT|IsOraclePPT|PseudorandomFunction|INDCPA|INDCCA)\b", text)
    ):
        return "ProbComp / Crypto"
    if (
        "QueryComplex" in short_mod
        or "DecisionTree" in short_mod
        or "query complexity" in tl
        or re.search(r"\b(?:FreeM|QueryTree|DecisionTree|decision-tree complexity|query complexity)\b", text)
    ):
        return "FreeM Query"
    if (
        short_mod.startswith("Computability.Circuit")
        or "circuit complexity" in tl
        or re.search(r"\b(?:BooleanCircuit|CircuitFamily|DeMorgan|AC0|ACC0|TC0|Lupanov|"
                     r"rectifier|PTF|polynomial threshold function|connectiveCount)\b", text)
    ):
        return "Circuit"
    if (
        short_mod.startswith(("Computability.Machines", "Computability.PolyTime",
                              "Computability.Complexity.Classes", "Computability.Complexity.CookLevin",
                              "Computability.Complexity.Problems", "Computability.Complexity.Reduction"))
        or tl in ("np-completeness", "space complexity", "time complexity", "structural complexity",
                  "counting complexity", "randomized complexity")
        or re.search(r"\b(?:NPComplete|coNPComplete|PSPACEComplete|LogSpace|PolyTime|"
                     r"Turing\.TM|multi-tape|InDTIME|InNTIME|InDSPACE|InNSPACE|NEXP)\b", text)
    ):
        return "Multi-tape TM"
    if (
        short_mod.startswith(("Algorithms.Lean", "Languages.SQL", "DataStructure."))
        or ((short_mod.startswith("Algorithms.") or short_mod.startswith("Languages."))
            and (mod_hints & HINT_COMPUTABLE_DEF))
    ):
        if not (mod_hints & HINT_WORDRAM):
            return "Executable Lean"
    return "Mathematical"


def classify_review(entry: dict, sources: list[list]) -> str:
    """Return the honest source-review key for a registry entry (strictly per AGENTS.md)."""
    if entry.get("original"):
        return "original"
    status = entry.get("source_review") or entry.get("review_status") or "recorded"
    status = registry.LEAN_REVIEW_MAP.get(status, status)
    if status == "human_reviewed":
        return "human"
    if status == "external_agent_reviewed":
        return "external_agent"
    if status == "agent_reviewed":
        return "agent"
    return "recorded_located" if sources and locators_complete(sources) else "recorded_unverified"


def locators_complete(sources: list[list]) -> bool:
    """Check the metadata independently of who reviewed the entry."""
    return registry.locators_verified({"sources": [
        {"source_theorem": theorem, "locator": locator} for _, theorem, locator in sources
    ]})
