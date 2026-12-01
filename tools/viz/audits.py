# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""The source-pinned textbook audits under `results/`: one row per audited item."""

from __future__ import annotations

import dataclasses
import re
import subprocess
from collections import Counter
from pathlib import Path
from typing import Iterable


@dataclasses.dataclass(frozen=True)
class Book:
    key: str
    path: str
    title: str
    short_title: str
    authors: str
    edition: str
    exercises_path: str | None = None


# Curated registry of source-pinned textbook audits under `results/`.
# `available_books(repo)` selects entries whose primary audit file exists in `repo`,
# so newly audited books appear automatically without editing this file.
BOOKS: tuple[Book, ...] = (
    Book(
        key="arora-barak",
        path="results/arora-barak-2007.md",
        title="Arora–Barak (2007 draft), Computational Complexity",
        short_title="Arora–Barak (2007)",
        authors="Arora–Barak",
        edition="2007 web draft",
        exercises_path="results/arora-barak-2007-exercises.md",
    ),
    Book(
        key="goldreich",
        path="results/goldreich-2007.md",
        title="Goldreich (2007 draft), Computational Complexity",
        short_title="Goldreich (2007)",
        authors="Goldreich",
        edition="2007 web drafts (r1–r6)",
        exercises_path="results/goldreich-2007-exercises.md",
    ),
    Book(
        key="nrtv",
        path="results/nrtv-2007.md",
        title="Nisan–Roughgarden–Tardos–Vazirani (2007), Algorithmic Game Theory",
        short_title="NRTV (2007)",
        authors="Nisan–Roughgarden–Tardos–Vazirani",
        edition="2007 (CUP)",
    ),
    Book(
        key="odonnell",
        path="results/odonnell-2014.md",
        title="O'Donnell (2014), Analysis of Boolean Functions",
        short_title="O'Donnell (2014)",
        authors="O'Donnell",
        edition="2014 / arXiv:2105.10386",
    ),
    Book(
        key="boneh-shoup",
        path="results/boneh-shoup-2023.md",
        title="Boneh–Shoup (v0.6, 2023), A Graduate Course in Applied Cryptography",
        short_title="Boneh–Shoup (2023)",
        authors="Boneh–Shoup",
        edition="v0.6 (2023)",
    ),
    Book(
        key="libkin",
        path="results/libkin-2004.md",
        title="Libkin (2004), Elements of Finite Model Theory",
        short_title="Libkin (2004)",
        authors="Libkin",
        edition="2004 (Springer)",
    ),
    Book(
        key="shalev-shwartz-ben-david",
        path="results/shalev-shwartz-ben-david-2014.md",
        title="Shalev-Shwartz & Ben-David (2014), Understanding Machine Learning",
        short_title="SSBD (2014)",
        authors="Shalev-Shwartz–Ben-David",
        edition="2014 (CUP)",
    ),
    Book(
        key="mohri",
        path="results/mohri-2018.md",
        title="Mohri–Rostamizadeh–Talwalkar (2018), Foundations of Machine Learning",
        short_title="Mohri et al. (2018)",
        authors="Mohri–Rostamizadeh–Talwalkar",
        edition="2nd ed. (2018, MIT Press)",
    ),
    Book(
        key="williamson-shmoys",
        path="results/williamson-shmoys-2011.md",
        title="Williamson & Shmoys (2011), The Design of Approximation Algorithms",
        short_title="Williamson–Shmoys (2011)",
        authors="Williamson–Shmoys",
        edition="2011 (CUP)",
    ),
    Book(
        key="levin-peres",
        path="results/levin-peres-2017.md",
        title="Levin & Peres (2017), Markov Chains and Mixing Times",
        short_title="Levin–Peres (2017)",
        authors="Levin–Peres",
        edition="2nd ed. (2017, AMS)",
    ),
    Book(
        key="chiesa-yogev",
        path="results/chiesa-yogev-2024.md",
        title="Chiesa & Yogev (2024), Building Cryptographic Proofs from Hash Functions",
        short_title="Chiesa–Yogev (2024)",
        authors="Chiesa–Yogev",
        edition="2024",
    ),
    Book(
        key="dwork-roth",
        path="results/dwork-roth-2014.md",
        title="Dwork & Roth (2014), The Algorithmic Foundations of Differential Privacy",
        short_title="Dwork–Roth (2014)",
        authors="Dwork–Roth",
        edition="2014 (FnT TCS)",
    ),
    Book(
        key="vadhan",
        path="results/vadhan-2012.md",
        title="Vadhan (2012), Pseudorandomness",
        short_title="Vadhan (2012)",
        authors="Vadhan",
        edition="2012 (FnT TCS)",
    ),
    Book(
        key="jukna",
        path="results/jukna-2012.md",
        title="Jukna (2012 draft), Boolean Function Complexity",
        short_title="Jukna (2012 draft)",
        authors="Jukna",
        edition="2012 early draft",
    ),
    Book(
        key="immerman",
        path="results/immerman-1999.md",
        title="Immerman (1999), Descriptive Complexity",
        short_title="Immerman (1999)",
        authors="Immerman",
        edition="1999 (verified chapters)",
    ),
    Book(
        key="guruswami-rudra-sudan",
        path="results/guruswami-rudra-sudan-2025.md",
        title="Guruswami–Rudra–Sudan (2025), Essential Coding Theory",
        short_title="GRS (2025)",
        authors="Guruswami–Rudra–Sudan",
        edition="2025 draft",
    ),
)

BOOKS_BY_KEY: dict[str, Book] = {b.key: b for b in BOOKS}

# Canonical item kinds.
KINDS: list[str] = ["Definition", "Theorem", "Lemma", "Exercise"]

# Disposition classes, best / most positive first, with explicit "Not reusable" category.
CLASSES: list[str] = [
    "Covered",
    "Covered, source corrected",
    "Partial",
    "Source issue",
    "Not located",
    "Not reusable",
    "Other",
]

CLASS_DESCRIPTIONS: dict[str, str] = {
    "Covered": "Formalized in cslib-frontier matching the source statement and conventions.",
    "Covered, source corrected": "Formalized after correcting a documented defect or typo in the primary source.",
    "Partial": "Partially formalized; remaining hypotheses, bounds, or subparts are noted in the audit.",
    "Source issue": "Source statement is false as printed, under-specified, or an open problem.",
    "Not located": "In-scope formalizable item not yet located in cslib-frontier.",
    "Not reusable": (
        "Recognized as not reusable or not helpful to formalize (e.g., routine drill exercise, "
        "prose remark, or concrete numerical example); excluded from the formalizable denominator. "
        "Every row carries an explicit rationale."
    ),
    "Other": "Unverified or other audit disposition.",
}

CLASS_TOKENS: dict[str, str] = {
    "Covered": "--s1",
    "Covered, source corrected": "--s3",
    "Partial": "--s4",
    "Source issue": "--s8",
    "Not located": "--neutral",
    "Not reusable": "--not-reusable",
    "Other": "--other",
}

_KIND_ALIASES: dict[str, str] = {
    "definition": "Definition",
    "def": "Definition",
    "defn": "Definition",
    "notation": "Definition",
    "model": "Definition",
    "construction": "Definition",
    "algorithm": "Definition",
    "protocol": "Definition",
    "mechanism": "Definition",
    "convention": "Definition",
    "framework": "Definition",
    "scheme": "Definition",
    "example": "Definition",
    "remark": "Definition",
    "theorem": "Theorem",
    "thm": "Theorem",
    "proposition": "Theorem",
    "prop": "Theorem",
    "corollary": "Theorem",
    "cor": "Theorem",
    "main result": "Theorem",
    "result": "Theorem",
    "conjecture": "Theorem",
    "open problem": "Theorem",
    "principle": "Theorem",
    "bound": "Theorem",
    "lemma": "Lemma",
    "lem": "Lemma",
    "claim": "Lemma",
    "fact": "Lemma",
    "observation": "Lemma",
    "obs": "Lemma",
    "subclaim": "Lemma",
    "sublemma": "Lemma",
    "property": "Lemma",
    "exercise": "Exercise",
    "ex": "Exercise",
    "problem": "Exercise",
    "prob": "Exercise",
    "routine": "Exercise",
    "drill": "Exercise",
}

_KIND_PREFIX = re.compile(
    r"^(Theorem|Proposition|Corollary|Lemma|Claim|Fact|Observation|Definition|Defn?\.|"
    r"Notation|Model|Construction|Algorithm|Protocol|Mechanism|Exercise|Ex\.|Problem|Prob\.|"
    r"Remark|Example|Open\s+Problem|Conjecture|Main\s+Result)\s+",
    re.IGNORECASE,
)
_KIND_IN_TEXT = re.compile(
    r"\b(Theorem|Proposition|Corollary|Lemma|Claim|Fact|Observation|Definition|"
    r"Notation|Model|Construction|Algorithm|Exercise|Problem)\b",
    re.IGNORECASE,
)

_CODE = re.compile(r"`([A-Za-z_][\w.'₀-₉]*)`")
_BOLD = re.compile(r"\*\*([^*]+)\*\*")
_MD_LINK = re.compile(r"\[([^\]]+)\]\([^)]+\)")
_SEP_ROW = re.compile(r"^\|[\s:|-]+\|?$")
_CH_HEADING = re.compile(
    r"^##\s+(?:Chapter\s+(\d+)(?:\s+exercises)?(?:\s*[:–—-]\s*(.*))?|"
    r"Theory\s+exercises:\s*Chapter\s+(\d+)(?:\s*[:–—-]\s*(.*))?|"
    r"Appendix\s+([A-Z])(?:\s*[:–—-]\s*(.*))?)",
    re.IGNORECASE,
)
_ITEM_ID_CH = re.compile(r"^(?:(?:Ex\.|Exercise|Problem)\s+)?(\d+)(?:\.|\s*§)")
_ITEM_ID_APP = re.compile(r"^([A-Z])\.\d+")
_ROUTINE_BULLET = re.compile(
    r"^[-*]\s+(?:§\s*(\d+(?:\([^)]+\))?(?:[a-z])?)|(\d+\.\d+(?:\([^)]+\))?))\s*(?:[:—–-]\s*|\s+)(.+)$"
)


@dataclasses.dataclass(frozen=True)
class Row:
    book: str
    id: str  # "4.11", "3.2(1)", "B.3", "Ex. 1 §5"
    chapter: int | str
    title: str
    cls: str
    status: str  # the bold disposition, verbatim (or normalized exercise class)
    line: int  # 1-based line in source_path
    theorems: tuple[str, ...]  # identifiers quoted in the row that look like declarations
    kind: str = "Theorem"  # canonical kind in KINDS
    raw_kind: str = ""  # original sub-kind (Proposition, Corollary, Claim, Routine, ...)
    rationale: str = ""  # concise rationale / note (always populated for Not reusable)
    source_path: str = ""  # repo-relative path to the file containing this row
    page: str = ""  # page locator string from table


def chapter_sort_key(ch: int | str) -> tuple[int, int, str]:
    if isinstance(ch, int):
        return (0, ch, "")
    s = str(ch).strip()
    if s.isdigit():
        return (0, int(s), "")
    return (1, 0, s)


def chapter_label(ch: int | str) -> str:
    if isinstance(ch, int) or str(ch).isdigit():
        return str(ch)
    return f"App. {ch}"


def available_books(repo: Path) -> list[Book]:
    """Registered books whose primary audit markdown exists in `repo`."""
    return [b for b in BOOKS if (repo / b.path).exists()]


def normalize_kind(raw: str, *, fallback: str = "Theorem") -> tuple[str, str]:
    """Map an arbitrary item kind string to `(canonical_kind, raw_kind_clean)`."""
    cleaned = raw.strip().rstrip(".").strip()
    if not cleaned:
        return fallback, ""
    low = re.sub(r"\s+", " ", cleaned).lower()
    if low in _KIND_ALIASES:
        return _KIND_ALIASES[low], cleaned
    m = _KIND_IN_TEXT.search(cleaned)
    if m:
        tok = m.group(1)
        return _KIND_ALIASES[tok.lower()], tok
    return fallback, cleaned


def classify(status: str) -> str:
    st = status.strip().rstrip(".").lower()
    if not st:
        return "Other"
    if any(tok in st for tok in (
        "not reusable",
        "not helpful",
        "routine representation",
        "routine practice",
        "routine (r)",
        "out of scope",
        "outside scope",
        "outside implementation scope",
        "non-reusable",
    )) or st == "routine" or st == "r":
        return "Not reusable"
    if "covered" in st and ("source issue" in st or "corrected" in st or "correction" in st):
        return "Covered, source corrected"
    if st.startswith("covered") or st.startswith("new formalization"):
        return "Covered"
    if st.startswith("partial"):
        return "Partial"
    if "not located" in st:
        return "Not located"
    if st.startswith("source issue") or st.startswith("source specification"):
        return "Source issue"
    return "Other"


def _split_md_row(line: str, max_cols: int | None = None) -> list[str]:
    """Split a Markdown table row into cells, ignoring `|` inside escapes, code, and math."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    cells: list[str] = []
    buf: list[str] = []
    in_code = False
    in_math = False
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n:
            if s[i + 1] == "|":
                buf.append("|")
            else:
                buf.append(ch)
                buf.append(s[i + 1])
            i += 2
            continue
        if ch == "`":
            in_code = not in_code
            buf.append(ch)
            i += 1
            continue
        if ch == "$" and not in_code:
            in_math = not in_math
            buf.append(ch)
            i += 1
            continue
        if ch == "|" and not in_code and not in_math:
            if max_cols is None or len(cells) < max_cols - 1:
                cells.append("".join(buf).strip())
                buf = []
                i += 1
                continue
        buf.append(ch)
        i += 1
    cells.append("".join(buf).strip())
    return cells


def _strip_outer_parens(s: str) -> str:
    """Strip one pair of balanced outer parentheses `( ... )` if they wrap the entire string."""
    t = s.strip()
    while len(t) >= 2 and t[0] == "(" and t[-1] == ")":
        depth = 0
        wraps = True
        for idx, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(t) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            t = t[1:-1].strip()
        else:
            break
    return t


def _clean_note(text: str, limit: int = 240) -> str:
    """Clean markdown links/formatting from an audit note into a concise rationale string."""
    s = _MD_LINK.sub(r"\1", text)
    s = re.sub(r"\*\*([^*]+)\*\*", r"\1", s)
    s = re.sub(r"\s+", " ", s).strip()
    s = s.lstrip(".:;—–- ").strip()
    s = _strip_outer_parens(s)
    if len(s) <= limit:
        return s
    # Prefer ending at a sentence boundary within the limit.
    cut = s[:limit]
    for sep in (". ", "; "):
        idx = cut.rfind(sep)
        if idx >= limit // 3:
            return cut[: idx + 1].strip()
    sp = cut.rfind(" ")
    return (cut[:sp] if sp > 0 else cut).rstrip(" ,;:-") + "…"


def _extract_theorems(text: str) -> tuple[str, ...]:
    return tuple(dict.fromkeys(x for x in _CODE.findall(text) if "." in x or "_" in x))


def _parse_item_cell(
    cell: str,
    *,
    is_exercise: bool,
    current_chapter: int | str | None,
) -> tuple[str, int | str | None, str, str, str]:
    """Parse column 0 into `(rid, chapter, title, inferred_kind, raw_kind)`."""
    raw = cell.strip()
    raw_kind = ""
    inferred_kind = "Exercise" if is_exercise else "Theorem"

    m_pref = _KIND_PREFIX.match(raw)
    if m_pref:
        pref = m_pref.group(1)
        inferred_kind, raw_kind = normalize_kind(pref, fallback=inferred_kind)
        rest = raw[m_pref.end():].strip()
    else:
        rest = raw

    # Split "id, title" (only on the first comma outside parens).
    rid = rest
    title = ""
    depth = 0
    for idx, ch in enumerate(rest):
        if ch == "(":
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
        elif ch == "," and depth == 0:
            rid = rest[:idx].strip()
            title = rest[idx + 1:].strip()
            break

    # If no prefix kind was present, check title for an explicit kind keyword (e.g., "4.11, Theorem 4.11").
    if not raw_kind and not is_exercise and title:
        m_title = _KIND_IN_TEXT.search(title)
        if m_title:
            inferred_kind, raw_kind = normalize_kind(m_title.group(1), fallback=inferred_kind)

    # Determine chapter from item ID first, falling back to enclosing chapter heading.
    chapter: int | str | None = None
    m_ch = _ITEM_ID_CH.match(rid)
    if m_ch:
        chapter = int(m_ch.group(1))
    else:
        m_app = _ITEM_ID_APP.match(rid)
        if m_app:
            chapter = m_app.group(1)
        elif current_chapter is not None:
            chapter = current_chapter

    # Prefix exercise IDs consistently so they never collide with main numbered theorems (e.g. Ch 3).
    if is_exercise or inferred_kind == "Exercise":
        inferred_kind = "Exercise"
        if not raw_kind:
            raw_kind = "Exercise"
        if not re.match(r"^(?:Ex\.|Exercise|Problem)\b", rid, re.IGNORECASE):
            rid = f"Ex. {rid}"
        elif re.match(r"^Exercise\s+", rid, re.IGNORECASE):
            rid = "Ex. " + re.sub(r"^Exercise\s+", "", rid, flags=re.IGNORECASE)

    return rid, chapter, title, inferred_kind, raw_kind


def _extract_status_and_rest(cell: str) -> tuple[str, str, str]:
    """Return `(status_clean, rest_after_bold, leading_title)` from a disposition cell."""
    m = _BOLD.search(cell)
    if not m:
        return "", cell, ""
    before = cell[: m.start()].strip()
    status = m.group(1).strip().rstrip(".:").strip()
    after = cell[m.end():].strip()
    return status, after, before


def _parse_exercise_class_row(
    book: str,
    item_cell: str,
    page_cell: str,
    class_cell: str,
    body_cell: str,
    line_no: int,
    current_chapter: int | str | None,
    source_path: str,
) -> Row | None:
    """Parse one row of a companion `*-exercises.md` 4-column table (`C`/`T`/`S`/`R`)."""
    m_cls = _BOLD.search(class_cell)
    code = (m_cls.group(1) if m_cls else class_cell).strip().rstrip(".").upper()
    if code not in ("C", "T", "S", "R"):
        return None
    rid, chapter, title, _, _ = _parse_item_cell(
        item_cell, is_exercise=True, current_chapter=current_chapter
    )
    if chapter is None:
        return None
    # Derive a concise title from the first sentence/clause of body_cell when item_cell has none.
    if not title:
        first = _clean_note(body_cell, limit=95)
        colon = first.find(":")
        dot = first.find(". ")
        if 0 < colon <= 70:
            title = first[:colon].strip()
        elif 0 < dot <= 85:
            title = first[:dot].strip()
        else:
            title = first
    names = _extract_theorems(body_cell)
    raw_kind = "Exercise"
    if code == "C":
        cls, status = "Covered", "Covered (C)"
    elif code == "S":
        cls, status = "Source issue", "Source issue (S)"
    elif code == "R":
        cls, status, raw_kind = "Not reusable", "Routine (R)", "Routine"
    else:  # T: theory exercise -> Partial if body marks Partial, else Not located
        if re.search(r"(?:\*\*Partial\b|\bPartial:)", body_cell):
            cls, status = "Partial", "Partial (T)"
        else:
            cls, status = "Not located", "Not located (T)"
    rationale = _clean_note(body_cell)
    return Row(
        book=book,
        id=rid,
        chapter=chapter,
        title=title,
        cls=cls,
        status=status,
        line=line_no,
        theorems=names,
        kind="Exercise",
        raw_kind=raw_kind,
        rationale=rationale,
        source_path=source_path,
        page=page_cell.strip(),
    )


def _find_top_level_matches(text: str, pattern: re.Pattern[str]) -> list[re.Match[str]]:
    """Find regex matches occurring at parenthesis depth 0 (outside `(...)`)."""
    depth_at = []
    depth = 0
    for ch in text:
        depth_at.append(depth)
        if ch == "(":
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
    out = []
    for m in pattern.finditer(text):
        pos = m.start()
        if pos < len(depth_at) and depth_at[pos] == 0:
            out.append(m)
    return out


def _parse_routine_inline(
    book: str,
    body: str,
    chapter: int | str,
    line_no: int,
    source_path: str,
) -> list[Row]:
    """Parse an inline `Routine (R): ...` summary line into `Not reusable` Exercise rows."""
    cleaned = body.strip()
    if not cleaned or cleaned.lower().rstrip(".") in ("none", "n/a", "—", "-"):
        return []

    rows: list[Row] = []
    # Arora–Barak style starts with `§<n>`; Goldreich style starts with `<ch>.<n>`.
    if re.match(r"^§\s*\d", cleaned):
        tok_re = re.compile(r"(?<!\w)§\s*(\d+(?:\([^)]+\))?(?:[a-z])?)")
        is_section_style = True
    else:
        ch_esc = re.escape(str(chapter))
        tok_re = re.compile(
            rf"(?<![\w.])({ch_esc}\.\d+(?:\([^)]+\))?)(?=\s|$|[.,;:—–\-(])"
        )
        is_section_style = False

    raw_matches = _find_top_level_matches(cleaned, tok_re)
    # Filter out prose back-references like "Theorem 2.13", "Def. 8.4", "from 5.6(5)".
    skip_prefix = re.compile(
        r"(?:Theorem|Lemma|Proposition|Claim|Corollary|Def\.?|Definition|Section|Example|"
        r"beyond|from|see|of|in|as|audit|row|to|§)\s*$",
        re.IGNORECASE,
    )
    matches = [m for m in raw_matches if not skip_prefix.search(cleaned[: m.start()])]
    if not matches:
        return []

    # Group adjacent bare identifiers sharing a rationale, e.g. `§1, §2 (asymptotic comparisons...)`.
    groups: list[tuple[list[str], str]] = []
    pending_ids: list[str] = []
    for idx, m in enumerate(matches):
        tok = m.group(1)
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        seg = cleaned[m.end(): end].strip()
        # Strip trailing list separators.
        seg_stripped = re.sub(r"^(?:,\s*|\band\s+)$", "", seg, flags=re.IGNORECASE).strip()
        if not seg_stripped or seg_stripped in (",", ";", "and"):
            pending_ids.append(tok)
            continue
        # Remove leading/trailing list punctuation and outer parens around a rationale.
        seg_note = re.sub(r"(?:[;,]\s*|\s*\band\s*)$", "", seg).strip()
        seg_note = re.sub(r"^\s*[:—–,-]\s*", "", seg_note).strip()
        # Strip trailing transitional boilerplate like "Also routine:" or "Open research prompts..."
        seg_note = re.sub(
            r"(?:\.\s*)?(?:Also\s+routine|Open\s+research\s+prompts[^:]*|Routine)\s*:?\s*$",
            "",
            seg_note,
            flags=re.IGNORECASE,
        ).strip()
        ids = pending_ids + [tok]
        pending_ids = []
        groups.append((ids, seg_note))
    if pending_ids:
        groups.append((pending_ids, "Routine practice exercise."))

    seen_rids: dict[str, int] = {}
    for ids, note in groups:
        is_source_issue_inline = bool(re.search(r"\bis\s+\*\*S\*\*", note))
        cls = "Source issue" if is_source_issue_inline else "Not reusable"
        status = "Source issue (S)" if is_source_issue_inline else "Routine (R)"
        raw_kind = "Exercise" if is_source_issue_inline else "Routine"
        note_clean = _clean_note(note) or "Routine practice exercise."
        if note_clean.startswith("(") and ")." in note_clean:
            note_clean = note_clean[1:].replace(").", ".", 1).strip()
        # Short title from first clause of rationale.
        title = _clean_note(note_clean, limit=75)
        for sep in ("; ", ". ", " — "):
            if sep in title and title.index(sep) >= 12:
                title = title[: title.index(sep)].strip()
                break
        names = _extract_theorems(note)
        for tok in ids:
            base_rid = f"Ex. {chapter} §{tok}" if is_section_style else f"Ex. {tok}"
            m_part = re.match(r"^(first part|second part|third part)\b", note_clean, re.IGNORECASE)
            if m_part:
                rid = f"{base_rid} ({m_part.group(1).lower()})"
            elif base_rid in seen_rids:
                seen_rids[base_rid] += 1
                rid = f"{base_rid} ({seen_rids[base_rid]})"
            else:
                rid = base_rid
                seen_rids[base_rid] = 1
            rows.append(
                Row(
                    book=book,
                    id=rid,
                    chapter=chapter,
                    title=title,
                    cls=cls,
                    status=status,
                    line=line_no,
                    theorems=names,
                    kind="Exercise",
                    raw_kind=raw_kind,
                    rationale=note_clean,
                    source_path=source_path,
                    page="",
                )
            )
    return rows


def parse_with_chapters(
    text: str,
    book: str = "",
    *,
    source_path: str = "",
) -> tuple[list[Row], dict[int | str, str]]:
    """Parse an audit or companion exercise markdown file.

    Supports:
    - New uniform 4-column tables: `| Item | Kind | Page | **Status** ... |`
    - Legacy 3-column tables: `| ID, Title | Page | **Status** ... |`
    - Legacy 2-column tables: `| ID | **Status** ... |`
    - Companion `*-exercises.md` 4-column tables (`| Exercise | Page | **C/T/S/R** | ... |`)
      and `Routine (R):` summary lines / bullet blocks (`cls = "Not reusable"`).

    If an item ID appears twice in the same file, its last row wins.
    """
    lines = text.splitlines()
    rows: dict[str, Row] = {}
    chapter_titles: dict[int | str, str] = {}
    current_chapter: int | str | None = None
    in_exercise_heading = False

    table_mode: str | None = None  # "4col", "exercise_4col", "3col", "2col", "skip"
    table_cols: int = 0
    table_is_exercise: bool = False
    table_id: int = 0
    row_table: dict[str, int] = {}
    in_routine_bullets: bool = False

    def _record_row(row: Row, tbl_id: int) -> None:
        rid = row.id
        if rid in rows and row_table.get(rid) == tbl_id and rows[rid].title != row.title:
            # Distinct subparts sharing a base number in the same table (e.g., "14.7, determinant part"
            # and "14.7, permanent part", or "2.28, first claim" and "2.28, second claim").
            prev = rows.pop(rid)
            prev_tid = row_table.pop(rid)
            prev_rid = f"{rid} ({prev.title})" if prev.title else rid
            rows[prev_rid] = dataclasses.replace(prev, id=prev_rid)
            row_table[prev_rid] = prev_tid
            new_rid = f"{rid} ({row.title})" if row.title else f"{rid} (2)"
            rows[new_rid] = dataclasses.replace(row, id=new_rid)
            row_table[new_rid] = tbl_id
        else:
            rows[rid] = row
            row_table[rid] = tbl_id

    n_lines = len(lines)
    i = 0
    while i < n_lines:
        line_no = i + 1
        line = lines[i]
        stripped = line.strip()

        # Headings update chapter context and terminate any open table / routine bullet list.
        if stripped.startswith("#"):
            table_mode = None
            in_routine_bullets = False
            m_ch = _CH_HEADING.match(stripped)
            if m_ch:
                if m_ch.group(1) is not None:
                    ch_val: int | str = int(m_ch.group(1))
                    ch_title = (m_ch.group(2) or "").strip()
                elif m_ch.group(3) is not None:
                    ch_val = int(m_ch.group(3))
                    ch_title = (m_ch.group(4) or "").strip()
                else:
                    ch_val = m_ch.group(5).upper()
                    ch_title = (m_ch.group(6) or "").strip()
                current_chapter = ch_val
                if ch_title and ch_val not in chapter_titles:
                    chapter_titles[ch_val] = ch_title
                in_exercise_heading = "exercise" in stripped.lower()
            elif stripped.startswith("## "):
                in_exercise_heading = "exercise" in stripped.lower()
            i += 1
            continue

        # Routine (R) blocks in companion exercise inventories.
        if stripped.startswith("Routine (R):"):
            table_mode = None
            body = stripped[len("Routine (R):"):].strip()
            if not body:
                in_routine_bullets = True
            elif current_chapter is not None:
                in_routine_bullets = False
                for r in _parse_routine_inline(book, body, current_chapter, line_no, source_path):
                    rows[r.id] = r
            i += 1
            continue

        if in_routine_bullets:
            if not stripped:
                in_routine_bullets = False
                i += 1
                continue
            m_bul = _ROUTINE_BULLET.match(stripped)
            if m_bul and current_chapter is not None:
                tok_sec, tok_num, note = m_bul.groups()
                rid = f"Ex. {current_chapter} §{tok_sec}" if tok_sec else f"Ex. {tok_num}"
                rationale = _clean_note(note) or "Routine practice exercise."
                title = _clean_note(note, limit=75)
                rows[rid] = Row(
                    book=book,
                    id=rid,
                    chapter=current_chapter,
                    title=title,
                    cls="Not reusable",
                    status="Routine (R)",
                    line=line_no,
                    theorems=_extract_theorems(note),
                    kind="Exercise",
                    raw_kind="Routine",
                    rationale=rationale,
                    source_path=source_path,
                    page="",
                )
                i += 1
                continue
            in_routine_bullets = False

        # Non-table line ends any active table.
        if not stripped.startswith("|"):
            table_mode = None
            i += 1
            continue

        # Detect a new table header followed by a `|---|---|` separator row.
        if i + 1 < n_lines and _SEP_ROW.match(lines[i + 1].strip()):
            table_id += 1
            hdr = [c.lower() for c in _split_md_row(stripped)]
            table_cols = len(hdr)
            c0 = hdr[0] if hdr else ""
            c1 = hdr[1] if len(hdr) > 1 else ""
            c2 = hdr[2] if len(hdr) > 2 else ""
            table_is_exercise = c0.startswith(("exercise", "problem"))
            if c0 in ("chapter", "book", "part", "section") or table_cols >= 5:
                table_mode = "skip"
            elif table_cols == 4 and any(k in c1 for k in ("kind", "type", "category")):
                table_mode = "4col"
            elif table_cols == 4 and "class" in c2:
                table_mode = "exercise_4col"
            elif table_cols == 3:
                table_mode = "3col"
            elif table_cols == 2 and any(k in c1 for k in ("disposition", "endpoint", "status")):
                table_mode = "2col"
            else:
                table_mode = "skip"
            i += 2  # skip header + separator
            continue

        # Skip separator rows encountered standalone.
        if _SEP_ROW.match(stripped):
            i += 1
            continue

        if table_mode == "skip":
            i += 1
            continue

        # Headerless fallback (e.g. unit test snippet without header row): infer from cells.
        mode = table_mode
        cols_expected = table_cols or None
        if mode is None:
            probe = _split_md_row(stripped)
            if len(probe) >= 4 and normalize_kind(probe[1], fallback="")[0]:
                mode, cols_expected = "4col", 4
            elif len(probe) >= 3:
                mode, cols_expected = "3col", 3
            else:
                i += 1
                continue

        cells = _split_md_row(stripped, max_cols=cols_expected)
        if mode == "exercise_4col":
            if len(cells) >= 4:
                r = _parse_exercise_class_row(
                    book, cells[0], cells[1], cells[2], cells[3], line_no, current_chapter,
                    source_path,
                )
                if r is not None:
                    _record_row(r, table_id)
            i += 1
            continue

        if mode == "4col":
            if len(cells) < 4:
                i += 1
                continue
            item_cell, kind_cell, page_cell, disp_cell = cells[0], cells[1], cells[2], cells[3]
            explicit_kind, explicit_raw = normalize_kind(kind_cell, fallback="Theorem")
            is_ex = table_is_exercise or explicit_kind == "Exercise"
        elif mode == "3col":
            if len(cells) < 3:
                i += 1
                continue
            item_cell, page_cell, disp_cell = cells[0], cells[1], cells[2]
            explicit_kind, explicit_raw = "", ""
            is_ex = table_is_exercise or in_exercise_heading
        else:  # 2col
            if len(cells) < 2:
                i += 1
                continue
            item_cell, page_cell, disp_cell = cells[0], "", cells[1]
            explicit_kind, explicit_raw = "", ""
            is_ex = table_is_exercise or in_exercise_heading

        if not item_cell or item_cell.lower().startswith("no numbered result"):
            i += 1
            continue

        status, after_bold, before_bold = _extract_status_and_rest(disp_cell)
        if not status:
            # Handle rare legacy rows that cite Lean declarations directly without bold status.
            if _extract_theorems(disp_cell):
                status, after_bold, before_bold = "Covered", disp_cell, ""
            else:
                i += 1
                continue

        rid, chapter, title, inferred_kind, inferred_raw = _parse_item_cell(
            item_cell, is_exercise=is_ex, current_chapter=current_chapter
        )
        if chapter is None:
            i += 1
            continue

        if not title and before_bold:
            title = _clean_note(before_bold, limit=95)
        kind = explicit_kind or inferred_kind
        raw_kind = explicit_raw or inferred_raw
        cls = classify(status)
        if cls == "Not reusable" and not raw_kind and kind == "Exercise":
            raw_kind = "Routine"
        rationale_src = after_bold or before_bold or status
        rationale = _clean_note(rationale_src)
        if cls == "Not reusable" and not rationale:
            rationale = status

        _record_row(
            Row(
                book=book,
                id=rid,
                chapter=chapter,
                title=title,
                cls=cls,
                status=status,
                line=line_no,
                theorems=_extract_theorems(disp_cell),
                kind=kind,
                raw_kind=raw_kind,
                rationale=rationale,
                source_path=source_path,
                page=page_cell.strip(),
            ),
            table_id,
        )
        i += 1

    return list(rows.values()), chapter_titles


def parse(text: str, book: str = "", *, source_path: str = "") -> list[Row]:
    """Every audited item; an item recorded twice keeps its last row."""
    rows, _ = parse_with_chapters(text, book=book, source_path=source_path)
    return rows


def load_book(repo: Path, book: Book) -> tuple[list[Row], dict[int | str, str]]:
    """Load a book's primary audit and optional companion `*-exercises.md`, merging by ID."""
    merged: dict[str, Row] = {}
    chapter_titles: dict[int | str, str] = {}

    main_file = repo / book.path
    if main_file.exists():
        main_rows, main_titles = parse_with_chapters(
            main_file.read_text(encoding="utf-8"), book=book.key, source_path=book.path
        )
        for r in main_rows:
            merged[r.id] = r
        chapter_titles.update(main_titles)

    if book.exercises_path:
        ex_file = repo / book.exercises_path
        if ex_file.exists():
            ex_rows, ex_titles = parse_with_chapters(
                ex_file.read_text(encoding="utf-8"),
                book=book.key,
                source_path=book.exercises_path,
            )
            for r in ex_rows:
                # Keep main-file rows if the same exercise was already updated/recorded there
                # unless the companion entry is newer; companion entries only fill absent IDs
                # when main already has a richer entry, or overwrite if identical.
                merged.setdefault(r.id, r)
            for ch, title in ex_titles.items():
                chapter_titles.setdefault(ch, title)

    ordered = sorted(
        merged.values(),
        key=lambda r: (chapter_sort_key(r.chapter), 1 if r.kind == "Exercise" else 0, r.line, r.id),
    )
    return ordered, chapter_titles


def load_with_chapters(repo: Path) -> tuple[dict[str, list[Row]], dict[str, dict[int | str, str]]]:
    """Load all available registered books with their chapter titles."""
    rows_by_book: dict[str, list[Row]] = {}
    titles_by_book: dict[str, dict[int | str, str]] = {}
    for book in available_books(repo):
        rows, titles = load_book(repo, book)
        rows_by_book[book.key] = rows
        titles_by_book[book.key] = titles
    return rows_by_book, titles_by_book


def load(repo: Path) -> dict[str, list[Row]]:
    """Load all available registered books from `repo`."""
    rows_by_book, _ = load_with_chapters(repo)
    return rows_by_book


def _pct(num: int, denom: int) -> float | None:
    if denom <= 0:
        return None
    return round(100.0 * num / denom, 1)


def summarize_stats(rows: Iterable[Row]) -> dict:
    """Compute counts and formalizable/total/not-reusable percentages for one bucket of rows."""
    row_list = list(rows)
    cnt = Counter(r.cls for r in row_list)
    counts = {c: cnt.get(c, 0) for c in CLASSES}
    total = len(row_list)
    covered_direct = counts["Covered"]
    source_corrected = counts["Covered, source corrected"]
    covered = covered_direct + source_corrected
    partial = counts["Partial"]
    source_issue = counts["Source issue"]
    not_located = counts["Not located"]
    not_reusable = counts["Not reusable"]
    other = counts["Other"]
    formalizable = total - not_reusable
    remaining = formalizable - covered
    return {
        "total": total,
        "formalizable": formalizable,
        "covered": covered,
        "covered_direct": covered_direct,
        "source_corrected": source_corrected,
        "partial": partial,
        "source_issue": source_issue,
        "not_located": not_located,
        "not_reusable": not_reusable,
        "other": other,
        "remaining": remaining,
        "counts": counts,
        "covered_of_formalizable_pct": _pct(covered, formalizable),
        "covered_of_total_pct": _pct(covered, total),
        "partial_of_formalizable_pct": _pct(partial, formalizable),
        "not_reusable_pct": _pct(not_reusable, total),
    }


_HISTORY_CACHE: dict[tuple[str, str, str], list[tuple[int, int]]] = {}
_BLOB_PARSE_CACHE: dict[tuple[str, str, str], dict[str, Row]] = {}


def covered_history(repo: Path, book: Book, *, ref: str = "HEAD") -> list[tuple[int, int]]:
    """Return `[(unix_time, covered_count), ...]` across first-parent commits touching `book`.

    Caches parsed audit blobs by git blob SHA so repeated calls across light/dark plot renders
    and `site_data.audit_daily` parse each unique file revision at most once.
    """
    head_proc = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", ref],
        capture_output=True, text=True,
    )
    head_sha = head_proc.stdout.strip() if head_proc.returncode == 0 else ""
    cache_key = (str(repo.resolve()), head_sha, book.key)
    if head_sha and cache_key in _HISTORY_CACHE:
        return list(_HISTORY_CACHE[cache_key])

    paths = [book.path]
    if book.exercises_path:
        paths.append(book.exercises_path)
    log_proc = subprocess.run(
        ["git", "-C", str(repo), "log", "--first-parent", "--diff-merges=first-parent",
         "--no-renames", "--reverse", "--format=COMMIT %H %ct", "--raw", "--no-abbrev",
         ref, "--", *paths],
        capture_output=True, text=True,
    )
    if log_proc.returncode != 0:
        return []

    zero_sha = "0" * 40
    cur_blobs: dict[str, str | None] = {p: None for p in paths}
    events: list[tuple[int, dict[str, str | None]]] = []
    cur_ct: int | None = None
    for line in log_proc.stdout.splitlines():
        if line.startswith("COMMIT "):
            if cur_ct is not None:
                events.append((cur_ct, dict(cur_blobs)))
            parts = line.split()
            cur_ct = int(parts[2])
        elif line.startswith(":"):
            meta_part, path_part = line.split("\t", 1)
            new_sha = meta_part.split()[3]
            file_path = path_part.split("\t")[-1]
            if file_path in cur_blobs:
                cur_blobs[file_path] = None if new_sha == zero_sha else new_sha
    if cur_ct is not None:
        events.append((cur_ct, dict(cur_blobs)))

    def _rows_for_blob(blob_sha: str, source_path: str) -> dict[str, Row]:
        bkey = (str(repo.resolve()), blob_sha, source_path)
        cached = _BLOB_PARSE_CACHE.get(bkey)
        if cached is not None:
            return cached
        p = subprocess.run(
            ["git", "-C", str(repo), "cat-file", "blob", blob_sha],
            capture_output=True, text=True,
        )
        parsed = {
            r.id: r for r in parse(p.stdout, book=book.key, source_path=source_path)
        } if p.returncode == 0 else {}
        _BLOB_PARSE_CACHE[bkey] = parsed
        return parsed

    series: list[tuple[int, int]] = []
    for ct, snap in events:
        merged: dict[str, Row] = {}
        main_blob = snap.get(book.path)
        if main_blob:
            merged.update(_rows_for_blob(main_blob, book.path))
        if book.exercises_path:
            ex_blob = snap.get(book.exercises_path)
            if ex_blob:
                for rid, r in _rows_for_blob(ex_blob, book.exercises_path).items():
                    merged.setdefault(rid, r)
        n = sum(1 for r in merged.values() if r.cls.startswith("Covered"))
        series.append((ct, n))

    if head_sha:
        _HISTORY_CACHE[cache_key] = series
    return list(series)


def summarize(rows: Iterable[Row]) -> dict:
    """Compute overall and per-kind (`Definition`, `Theorem`, `Lemma`, `Exercise`) stats."""
    row_list = list(rows)
    return {
        "summary": summarize_stats(row_list),
        "by_kind": {k: summarize_stats(r for r in row_list if r.kind == k) for k in KINDS},
    }
