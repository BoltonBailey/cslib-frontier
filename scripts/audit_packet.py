#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Generate self-contained 10-minute human source-audit packets for registered headlines.

Usage:
    python3 scripts/audit_packet.py --id <slug> [--depth 2] [--compiled] [--json]
    python3 scripts/audit_packet.py --theorem <Name> [--depth 2] [--compiled] [--json]
    python3 scripts/audit_packet.py --module <Mod> [--depth 2] [--compiled] [--json]
    python3 scripts/audit_packet.py --queue [--top 15] [--area <area>] [--json]

Each packet assembles everything a human mathematician or outside-fleet reviewer needs to audit
a headline against its primary source without hunting across files:
  1. Header: title, slug, area/topic, explicit human vs agent review status, module `#L` links,
     registry `#L` link, and downstream library reach.
  2. Source claim: verbatim BibTeX from `references.bib` (DOI/arXiv/ePrint/URL + edition-pinning
     assessment), recorded theorem identifier and locator, matching provenance notes from
     `manual/sources.md`, and matching textbook-audit rows from `results/*.md`.
  3. Lean statement: theorem docstring, full declaration signature (plus elaborated type under
     `--compiled`), active section variables, and an explicit hypothesis table ready for
     `AGENTS.md` (i)/(ii)/(iii)/(iv) classification.
  4. Opened definitions: recursive extraction (up to `--depth`, default 2) of referenced
     definitions, abbreviations, structures, classes, inductives and `enc_structure` layouts
     from `CslibFrontier/`.
  5. Assurance & risk flags: matched rows in `manual/programs-crypto-and-probability/assumptions.md`,
     hits in the security-premise, reduction-witness, hardness-assumption and projection-chain
     baselines, nearby `CslibFrontierTests/` witness files, and the authored `scope` note.
  6. Ready-to-paste verification checklist covering `AGENTS.md` and `policy/statements.md`'s
     six-point correspondence check.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass, field
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import check_hardness_assumptions as cha  # noqa: E402
import results_registry as rr  # noqa: E402

REPOSITORY = rr.REPOSITORY
TEXTBOOK_AUDIT_FILES = (
    ("Arora–Barak (2007 draft)", "results/arora-barak-2007.md"),
    ("Arora–Barak exercises (2007 draft)", "results/arora-barak-2007-exercises.md"),
    ("Goldreich (2007 draft)", "results/goldreich-2007.md"),
    ("Goldreich exercises (2007 draft)", "results/goldreich-2007-exercises.md"),
)

# Lean keywords and ubiquitous standard-library/Mathlib names skipped when opening definitions.
_STOP_TOKENS = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom", "instance", "structure", "class",
    "inductive", "enc_structure", "where", "extends", "deriving", "public", "private",
    "protected", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local", "meta",
    "fun", "let", "have", "in", "do", "if", "then", "else", "match", "with", "for", "return",
    "by", "forall", "exists", "true", "false", "some", "none", "pure", "bind", "not", "and",
    "or", "iff", "Type", "Sort", "Prop", "True", "False", "And", "Or", "Not", "Iff", "Eq",
    "Ne", "HEq", "LE", "LT", "GE", "GT", "Nat", "Int", "Rat", "Real", "NNReal", "ENNReal",
    "Complex", "Bool", "Unit", "PUnit", "Empty", "PEmpty", "String", "Char", "Option", "Sum",
    "PSum", "Prod", "PProd", "Sigma", "PSigma", "Subtype", "List", "Array", "Vector", "Fin",
    "Set", "Finset", "Multiset", "Fintype", "Finite", "Infinite", "Nonempty", "Inhabited",
    "Unique", "Subsingleton", "Decidable", "DecidableEq", "DecidablePred", "DecidableRel",
    "BEq", "Hashable", "Ord", "LinearOrder", "PartialOrder", "Preorder", "Semiring", "Ring",
    "CommSemiring", "CommRing", "Field", "AddCommMonoid", "AddCommGroup", "Monoid", "Group",
    "Module", "ZMod", "Polynomial", "MvPolynomial", "Matrix", "SimpleGraph", "PMF",
    "MeasureTheory", "ProbabilityTheory", "Filter", "Asymptotics", "BigO", "SmallO",
    "Function", "Embedding", "Equiv", "OrderIso", "Mathlib", "Std", "Init", "Lean",
    "Classical", "id", "comp", "fst", "snd", "mk", "length", "size", "card", "eval", "map",
    "filter", "foldl", "foldr", "append", "cons", "nil", "succ", "zero", "one", "ofNat",
    "toNat", "toReal", "log", "sqrt", "exp", "pow", "choose", "min", "max", "abs", "sum",
    "prod", "sup", "inf", "iSup", "iInf", "sSup", "sInf", "atTop", "nhds", "support",
})

_OPEN_KINDS = frozenset({
    "def", "abbrev", "opaque", "structure", "class", "inductive", "enc_structure",
})

_DECL_HEADER_RE = re.compile(
    r"^(?P<attrs>(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*)"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped|local|meta)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|enc_structure)"
    r"\s+(?P<name>[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ.]*)\b"
)
_TOP_CMD_RE = re.compile(
    r"^(?:@\[|/--|/-!|#"
    r"|(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|inductive|enc_structure"
    r"|example|namespace|section|end|open|universe|variable|include|omit|attribute|set_option"
    r"|syntax|macro|macro_rules|elab|elab_rules|notation|notation3|infixl|infixr|infix|prefix"
    r"|postfix|initialize|mutual|export|alias|register_simp_attr|declare_aesop_rule_sets"
    r"|add_decl_doc|deriving)\b)"
)
_IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
_IDENT_RE = re.compile(r"[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*(?:\.[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)*")
_DOI_RE = re.compile(r"10\.\d{4,9}/[^\s,;)}\]>\"']+", re.I)
_ARXIV_RE = re.compile(r"(?:arxiv[:/\s]+(?:abs/|pdf/)?)(\d{4}\.\d{4,5}(?:v\d+)?|[a-z-]+/\d{7}(?:v\d+)?)", re.I)
_EPRINT_RE = re.compile(r"(?:eprint\.iacr\.org/|eprint\s+(?:report\s+)?)(\d{4}/\d{3,5})", re.I)
_URL_RE = re.compile(r"https?://[^\s<>()\[\]{}\"']+", re.I)
_YEAR_RE = re.compile(r"\b(19\d\d|20\d\d)\b")
_PREPRINT_2026_KEY_RE = re.compile(r"(?:202[6-9]|(?<![0-9])2[6-9])(?=[A-Za-z]*$)")
_CODE_SPAN_RE = re.compile(r"`([^`\n]+)`")
_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)\s]+)\)")
_BIB_START_RE = re.compile(r"^@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,", re.M)


def _normalize_url(url: str) -> str:
    cleaned = url.strip().rstrip(".,;:)")
    cleaned = re.sub(r"^https?://(?:www\.)?", "", cleaned, flags=re.I)
    return cleaned.rstrip("/").lower()


# ---------------------------------------------------------------------------
# Bibliography & primary-source provenance (`references.bib`, `manual/sources.md`, `results/*.md`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BibEntry:
    key: str
    entry_type: str
    start_line: int
    end_line: int
    raw: str
    fields: dict[str, str]

    @property
    def year(self) -> int | None:
        raw_year = self.fields.get("year", "")
        match = _YEAR_RE.search(raw_year)
        if match:
            return int(match.group(1))
        # Fall back to new-style arXiv YYMM.NNNNN identifier only (never `note`/`howpublished`,
        # which can contain retrieval/access dates on older or undated works).
        eprint = self.fields.get("eprint", "").strip()
        em = re.match(r"^(\d\d)(?:0[1-9]|1[0-2])\.\d{4,5}(?:v\d+)?$", eprint)
        if em:
            yy = int(em.group(1))
            return 2000 + yy if yy <= 79 else 1900 + yy
        return None

    def links(self) -> dict[str, str]:
        out: dict[str, str] = {}
        doi = self.fields.get("doi", "").strip()
        if doi:
            clean = re.sub(r"^https?://(?:dx\.)?doi\.org/", "", doi, flags=re.I).rstrip(".")
            out["doi"] = f"https://doi.org/{clean}"
        else:
            dm = _DOI_RE.search(self.raw)
            if dm:
                out["doi"] = f"https://doi.org/{dm.group(0).rstrip('.')}"
        eprint = self.fields.get("eprint", "").strip()
        prefix = self.fields.get("archiveprefix", "").strip().lower()
        if eprint and (prefix == "arxiv" or re.fullmatch(r"\d{4}\.\d{4,5}(?:v\d+)?", eprint)):
            out["arxiv"] = f"https://arxiv.org/abs/{eprint}"
        else:
            am = _ARXIV_RE.search(self.raw)
            if am:
                out["arxiv"] = f"https://arxiv.org/abs/{am.group(1)}"
        em = _EPRINT_RE.search(self.raw)
        if em:
            out["eprint"] = f"https://eprint.iacr.org/{em.group(1)}"
        url = self.fields.get("url", "").strip()
        if not url:
            um = re.search(r"https?://[^\s}\]>\"']+", self.raw)
            if um:
                url = um.group(0).rstrip(".,;")
        if url and url not in out.values():
            out["url"] = url
        return out

    def is_frontier_preprint(self) -> bool:
        """Whether this bibliography entry is a 2026+ frontier work/preprint."""
        yr = self.year
        if yr is not None:
            return yr >= 2026
        if _PREPRINT_2026_KEY_RE.search(self.key):
            return self.entry_type in {"misc", "unpublished", "techreport"} or "arxiv" in self.links()
        return False


def _parse_bib_fields(body: str) -> dict[str, str]:
    fields: dict[str, str] = {}
    i = 0
    n = len(body)
    while i < n:
        while i < n and body[i] in " \t\r\n,":
            i += 1
        if i >= n or body[i] == "}":
            break
        m = re.match(r"([A-Za-z][A-Za-z0-9_-]*)\s*=\s*", body[i:])
        if not m:
            nl = body.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        name = m.group(1).lower()
        i += m.end()
        if i >= n:
            break
        if body[i] == "{":
            depth = 1
            i += 1
            start = i
            while i < n and depth > 0:
                if body[i] == "{":
                    depth += 1
                elif body[i] == "}":
                    depth -= 1
                i += 1
            val = body[start : i - 1]
        elif body[i] == '"':
            i += 1
            start = i
            while i < n and not (body[i] == '"' and body[i - 1] != "\\"):
                i += 1
            val = body[start:i]
            i += 1
        else:
            start = i
            while i < n and body[i] not in ",}\r\n":
                i += 1
            val = body[start:i]
        fields[name] = " ".join(val.split())
    return fields


def parse_bibtex(root: Path) -> dict[str, BibEntry]:
    bib_path = root / "references.bib"
    if not bib_path.is_file():
        return {}
    text = bib_path.read_text(encoding="utf-8")
    entries: dict[str, BibEntry] = {}
    for match in _BIB_START_RE.finditer(text):
        etype = match.group(1).lower()
        key = match.group(2)
        if etype in {"comment", "preamble", "string"}:
            continue
        brace_open = text.find("{", match.start())
        depth = 1
        i = brace_open + 1
        n = len(text)
        while i < n and depth > 0:
            ch = text[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
            i += 1
        raw = text[match.start() : i].strip()
        start_line = text.count("\n", 0, match.start()) + 1
        end_line = text.count("\n", 0, i) + 1
        fields = _parse_bib_fields(text[match.end() : max(match.end(), i - 1)])
        entries[key] = BibEntry(key, etype, start_line, end_line, raw, fields)
    return entries


@dataclass(frozen=True)
class SourceNote:
    heading: str
    start_line: int
    end_line: int
    text: str


class SourcesIndex:
    """Fast lookup into `manual/sources.md` by key, alias, DOI, arXiv/ePrint, or URL."""

    def __init__(self, root: Path):
        self.by_key: dict[str, SourceNote] = {}
        self.by_doi: dict[str, SourceNote] = {}
        self.by_arxiv: dict[str, SourceNote] = {}
        self.by_eprint: dict[str, SourceNote] = {}
        self.by_url: dict[str, SourceNote] = {}
        path = root / "manual/sources.md"
        if not path.is_file():
            return
        text = path.read_text(encoding="utf-8")
        headings = list(re.finditer(r"^##\s+(\S+)\s*$", text, re.M))
        for idx, hm in enumerate(headings):
            slug = hm.group(1)
            sec_start = hm.start()
            sec_end = headings[idx + 1].start() if idx + 1 < len(headings) else len(text)
            body = text[hm.end() : sec_end].strip()
            body = re.sub(r"\n*<a id=\"[^\"]+\"></a>\s*$", "", body).strip()
            start_line = text.count("\n", 0, sec_start) + 1
            end_line = start_line + max(0, text[sec_start:sec_end].rstrip().count("\n"))
            note = SourceNote(slug, start_line, end_line, body)
            self.by_key.setdefault(slug.lower(), note)
            for token in _CODE_SPAN_RE.findall(body):
                if re.fullmatch(r"[A-Za-z]+[0-9]{2,4}[A-Za-z0-9]*", token):
                    self.by_key.setdefault(token.lower(), note)
            for km in re.finditer(
                r"\b(?:bibliography\s+key|Key)\s+`?([A-Za-z]+[0-9]{2,4}[A-Za-z0-9]*)`?", body
            ):
                self.by_key.setdefault(km.group(1).lower(), note)
            for dm in _DOI_RE.finditer(body):
                self.by_doi.setdefault(dm.group(0).rstrip(".").lower(), note)
            for am in _ARXIV_RE.finditer(body):
                base = re.sub(r"v\d+$", "", am.group(1).lower())
                self.by_arxiv.setdefault(base, note)
            for em in _EPRINT_RE.finditer(body):
                self.by_eprint.setdefault(em.group(1).lower(), note)
            for um in _URL_RE.finditer(body):
                norm_u = _normalize_url(um.group(0))
                if norm_u and not norm_u.startswith("github.com/cslib-community/cslib-frontier/"):
                    self.by_url.setdefault(norm_u, note)

    def lookup(self, bib_key: str, bib: BibEntry | None) -> SourceNote | None:
        lower = bib_key.lower()
        hit = self.by_key.get(lower)
        if hit:
            return hit
        # `manual/sources.md` often uses two-digit year slugs (`achlioptas03`) for four-digit
        # BibTeX keys (`Achlioptas2003`).
        short_yr = re.sub(r"(?:19|20)(\d\d)(?=[a-z]*$)", r"\1", lower)
        hit = self.by_key.get(short_yr)
        if hit:
            return hit
        if bib:
            links = bib.links()
            if "doi" in links:
                doi = links["doi"].removeprefix("https://doi.org/").lower()
                if doi in self.by_doi:
                    return self.by_doi[doi]
            if "arxiv" in links:
                aid = re.sub(
                    r"v\d+$", "", links["arxiv"].removeprefix("https://arxiv.org/abs/").lower()
                )
                if aid in self.by_arxiv:
                    return self.by_arxiv[aid]
            if "eprint" in links:
                eid = links["eprint"].removeprefix("https://eprint.iacr.org/").lower()
                if eid in self.by_eprint:
                    return self.by_eprint[eid]
            for raw_url in links.values():
                norm_u = _normalize_url(raw_url)
                if norm_u in self.by_url:
                    return self.by_url[norm_u]
        return None


def assess_edition_pinning(bib: BibEntry | None, note: SourceNote | None) -> str:
    """Summarize how tightly a cited source's version/edition is pinned for locator checking."""
    parts: list[str] = []
    if bib:
        if "edition" in bib.fields:
            parts.append(f"edition `{bib.fields['edition']}` in BibTeX")
        links = bib.links()
        if "arxiv" in links:
            aid = links["arxiv"].removeprefix("https://arxiv.org/abs/")
            if re.search(r"v\d+$", aid):
                parts.append(f"pinned arXiv revision `{aid}`")
            else:
                parts.append(f"unversioned arXiv ID `{aid}` (pin exact `vN` when checking)")
        if "eprint" in links:
            parts.append(f"IACR ePrint `{links['eprint'].removeprefix('https://eprint.iacr.org/')}`")
        if bib.entry_type == "book" and "edition" not in bib.fields:
            note_txt = bib.fields.get("note", "")
            if re.search(r"version|draft|edition|rev", note_txt, re.I):
                parts.append(f"book note: {note_txt}")
            else:
                parts.append("book entry has no explicit `edition` field — confirm pagination/edition")
        elif "note" in bib.fields and re.search(
            r"version|draft|edition|commit|rev|v\d", bib.fields["note"], re.I
        ):
            parts.append(f"BibTeX note: {bib.fields['note']}")
    if note:
        lower = note.text.lower()
        sha = re.search(r"sha-256\s+`?([0-9a-f]{16,64})`?", note.text, re.I)
        if sha:
            parts.append(f"PDF/source SHA-256 recorded in `manual/sources.md` (`{sha.group(1)[:16]}…`)")
        elif "checked firsthand" in lower or "checked against" in lower or "read in " in lower:
            parts.append("prior text inspection recorded in `manual/sources.md`")
        elif "not inspected" in lower or "bibliographic metadata only" in lower:
            parts.append("WARNING: `manual/sources.md` notes full text was not previously inspected")
    else:
        parts.append("no `manual/sources.md` provenance entry matched")
    return "; ".join(parts) if parts else "standard bibliographic citation"


def index_textbook_audits(root: Path) -> list[dict]:
    """Parse table rows from `results/*.md` textbook and exercise audits."""
    rows: list[dict] = []
    for book_title, rel_path in TEXTBOOK_AUDIT_FILES:
        path = root / rel_path
        if not path.is_file():
            continue
        for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            stripped = raw.strip()
            if not stripped.startswith("|") or set(stripped.replace("|", "").strip()) <= set("-: "):
                continue
            cells = [c.strip() for c in stripped.strip("|").split("|")]
            if len(cells) < 2 or cells[0].lower() in {"item", "exercise", "result", "theorem"}:
                continue
            idents = tuple(
                dict.fromkeys(
                    tok
                    for tok in _CODE_SPAN_RE.findall(stripped)
                    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.'₀-₉-]*", tok)
                    and ("." in tok or "_" in tok or "-" in tok)
                )
            )
            if not idents:
                continue
            status_m = re.search(r"\*\*([^*]+)\*\*", stripped)
            rows.append({
                "book": book_title,
                "file": rel_path,
                "line": line_no,
                "item": cells[0],
                "status": status_m.group(1).strip().rstrip(".") if status_m else cells[-1][:80],
                "excerpt": " ".join(cells[-1].split())[:420],
                "idents": idents,
            })
    return rows


def match_textbook_rows(entry: dict, audit_rows: list[dict]) -> list[dict]:
    slug = entry["id"]
    full_names = set(entry["theorems"]) | set(entry.get("corollaries") or [])
    short_names = {n.rsplit(".", 1)[-1] for n in full_names if len(n.rsplit(".", 1)[-1]) >= 5}
    matched: list[dict] = []
    for row in audit_rows:
        hit = False
        for ident in row["idents"]:
            if ident == slug or ident in full_names:
                hit = True
                break
            if "." in ident and any(fn.endswith("." + ident) for fn in full_names):
                hit = True
                break
            if "." not in ident and ident in short_names:
                hit = True
                break
        if hit:
            matched.append({k: v for k, v in row.items() if k != "idents"})
    return matched


# ---------------------------------------------------------------------------
# Lean source parser: declarations, hypotheses, section variables, and opened definitions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LeanDecl:
    module: str
    file: str
    kind: str
    name: str  # as written
    full_name: str
    namespace: str
    start_line: int
    sig_end_line: int
    end_line: int
    docstring: str
    signature: str
    body_preview: str
    is_private: bool
    is_noncomputable: bool
    section_vars: tuple[str, ...]
    omits: tuple[str, ...]
    open_namespaces: tuple[str, ...]


@dataclass
class ParsedModule:
    module: str
    file: str
    imports: tuple[str, ...]
    decls: list[LeanDecl] = field(default_factory=list)
    by_full: dict[str, LeanDecl] = field(default_factory=dict)
    by_short: dict[str, list[LeanDecl]] = field(default_factory=dict)


def _strip_comments_and_strings(text: str) -> str:
    """Mask comments and string literals using `results_registry.mask_comments_and_strings`."""
    return rr.mask_comments_and_strings(text)


def _split_signature(raw_decl: str, masked_decl: str, kind: str) -> tuple[str, int]:
    """Return `(signature_text, line_count_in_signature)` up to top-level `:=` or `where`."""
    if kind in {"structure", "class", "inductive", "enc_structure"}:
        trimmed = raw_decl.rstrip()
        return trimmed, trimmed.count("\n") + 1
    paren = bracket = brace = 0
    i = 0
    n = len(masked_decl)
    while i < n:
        ch = masked_decl[i]
        if ch in "(⦃":
            paren += 1
        elif ch in ")⦄":
            paren = max(0, paren - 1)
        elif ch == "[":
            bracket += 1
        elif ch == "]":
            bracket = max(0, bracket - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif paren == 0 and bracket == 0 and brace == 0:
            if ch == ":" and i + 1 < n and masked_decl[i + 1] == "=":
                sig = raw_decl[:i].rstrip()
                return sig, sig.count("\n") + 1
            if (
                masked_decl.startswith("where", i)
                and (i == 0 or not (masked_decl[i - 1].isalnum() or masked_decl[i - 1] == "_"))
                and (
                    i + 5 >= n
                    or not (masked_decl[i + 5].isalnum() or masked_decl[i + 5] == "_")
                )
            ):
                sig = raw_decl[:i].rstrip()
                return sig, sig.count("\n") + 1
            if ch == "|" and i > 0 and masked_decl[i - 1] in " \t\n":
                before = masked_decl[:i].rstrip()
                if before.endswith("\n") or "\n" in masked_decl[:i]:
                    line_start = masked_decl.rfind("\n", 0, i) + 1
                    if masked_decl[line_start:i].strip() == "":
                        sig = raw_decl[:line_start].rstrip()
                        return sig, sig.count("\n") + 1
        i += 1
    trimmed = raw_decl.rstrip()
    return trimmed, trimmed.count("\n") + 1


def _format_definition_preview(raw_decl: str, masked_decl: str, kind: str, max_lines: int = 50) -> str:
    """Keep full semantic definition body while trimming long embedded tactic proofs."""
    text = raw_decl.rstrip()
    if kind in {"def", "abbrev"}:
        by_match = re.search(r":=\s*by\b", masked_decl)
        if by_match:
            prefix = raw_decl[: by_match.end()].rstrip()
            rest_lines = raw_decl[by_match.end() :].rstrip().splitlines()
            if len(rest_lines) > 10:
                preview = "\n".join(rest_lines[:6])
                text = f"{prefix}\n{preview}\n  -- [remaining {len(rest_lines) - 6} tactic line(s) elided]"
    lines = text.splitlines()
    if len(lines) > max_lines:
        return "\n".join(lines[:max_lines]) + f"\n  -- [{len(lines) - max_lines} more line(s) elided]"
    return text


def parse_lean_module(module: str, root: Path) -> ParsedModule | None:
    rel = module.replace(".", "/") + ".lean"
    path = root / rel
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8")
    masked = _strip_comments_and_strings(text)
    raw_lines = text.splitlines()
    masked_lines = masked.splitlines()
    total = len(raw_lines)
    imports = tuple(dict.fromkeys(_IMPORT_RE.findall(masked)))
    parsed = ParsedModule(module=module, file=rel, imports=imports)

    # Scope stack: list of (kind, segment_names, saved_vars_len, saved_omits_len, saved_opens_len)
    scope_stack: list[tuple[str, list[str], int, int, int]] = []
    ns_parts: list[str] = []
    section_vars: list[str] = []
    section_omits: list[str] = []
    open_ns: list[str] = []
    pending_doc: str = ""
    pending_omits: list[str] = []

    i = 0
    while i < total:
        raw_line = raw_lines[i]
        m_line = masked_lines[i] if i < len(masked_lines) else ""

        # Capture declaration docstring `/-- ... -/` (not module `/-! ... -/`).
        stripped_raw = raw_line.lstrip()
        if stripped_raw.startswith("/--") and raw_line == stripped_raw:
            doc_lines = [raw_line]
            depth = raw_line.count("/-") - raw_line.count("-/")
            j = i + 1
            while j < total and depth > 0:
                doc_lines.append(raw_lines[j])
                depth += raw_lines[j].count("/-") - raw_lines[j].count("-/")
                j += 1
            body = "\n".join(doc_lines)
            body = re.sub(r"^/--\s?", "", body)
            body = re.sub(r"\s?-/\s*$", "", body)
            pending_doc = body.strip()
            i = j
            continue

        if not m_line.strip():
            i += 1
            continue

        # Namespace / section / end tracking at column 0.
        ns_m = re.match(r"^(?:noncomputable\s+)?namespace\s+([A-Za-z0-9_.'₀-ₜ]+)", m_line)
        if ns_m:
            pending_doc = ""
            pending_omits.clear()
            segs = [s for s in ns_m.group(1).split(".") if s and s != "_root_"]
            scope_stack.append(
                ("namespace", segs, len(section_vars), len(section_omits), len(open_ns))
            )
            ns_parts.extend(segs)
            i += 1
            continue

        sec_m = re.match(r"^(?:public\s+|noncomputable\s+)*section(?:\s+([A-Za-z0-9_.'₀-ₜ]+))?\s*$", m_line)
        if sec_m:
            pending_doc = ""
            pending_omits.clear()
            name = sec_m.group(1) or ""
            scope_stack.append((
                "section",
                [name] if name else [],
                len(section_vars),
                len(section_omits),
                len(open_ns),
            ))
            i += 1
            continue

        end_m = re.match(r"^end(?:\s+([A-Za-z0-9_.'₀-ₜ]+))?\s*$", m_line)
        if end_m:
            pending_doc = ""
            pending_omits.clear()
            target = [s for s in (end_m.group(1) or "").split(".") if s]
            if not target and scope_stack:
                kind, segs, vlen, omlen, olen = scope_stack.pop()
                if kind == "namespace" and segs:
                    del ns_parts[-len(segs) :]
                del section_vars[vlen:]
                del section_omits[omlen:]
                del open_ns[olen:]
            elif target:
                rem = list(target)
                while rem and scope_stack:
                    kind, segs, vlen, omlen, olen = scope_stack.pop()
                    del section_vars[vlen:]
                    del section_omits[omlen:]
                    del open_ns[olen:]
                    if kind == "namespace" and segs:
                        del ns_parts[-len(segs) :]
                        if len(segs) <= len(rem) and rem[-len(segs) :] == segs:
                            del rem[-len(segs) :]
                        else:
                            break
                    elif kind == "section" and segs == rem:
                        rem.clear()
            i += 1
            continue

        var_m = re.match(r"^variable\b", m_line)
        if var_m:
            pending_doc = ""
            pending_omits.clear()
            j = i + 1
            while j < total and masked_lines[j].startswith((" ", "\t")) and masked_lines[j].strip():
                j += 1
            var_text = " ".join(l.strip() for l in masked_lines[i:j])
            section_vars.append(re.sub(r"^variable\s+", "", var_text))
            i = j
            continue

        omit_m = re.match(r"^omit\b", m_line)
        if omit_m:
            j = i + 1
            while j < total and masked_lines[j].startswith((" ", "\t")) and masked_lines[j].strip():
                j += 1
            omit_text = " ".join(l.strip() for l in masked_lines[i:j])
            body = re.sub(r"^omit\s+", "", omit_text).strip()
            in_m = re.match(r"^(.*?)\s+in(?:\s+(.*))?$", body)
            if in_m:
                pending_omits.append(in_m.group(1).strip())
                trailing = (in_m.group(2) or "").strip()
                if trailing and _DECL_HEADER_RE.match(trailing):
                    # Single-line `omit ... in theorem foo ...`: peel prefix in place.
                    prefix_end = masked_lines[i].find(trailing)
                    masked_lines[i] = masked_lines[i][prefix_end:]
                    raw_lines[i] = raw_lines[i][prefix_end:]
                    continue
            else:
                pending_doc = ""
                pending_omits.clear()
                section_omits.append(body)
            i = j
            continue

        open_m = re.match(r"^open\s+(?:scoped\s+)?([^\n]+)$", m_line)
        if open_m:
            in_tail = re.match(r"^open\s+(?:scoped\s+)?.*?\bin\s*$", m_line.rstrip())
            if in_tail:
                i += 1
                continue
            if " in " not in m_line:
                pending_doc = ""
                pending_omits.clear()
                clause = re.sub(r"\([^)]*\)", " ", open_m.group(1))
                clause = re.split(r"\bhiding\b|\brenaming\b", clause)[0]
                for tok in clause.split():
                    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", tok):
                        open_ns.append(tok)
                i += 1
                continue

        # Multi-line attribute prefix before a declaration header.
        if m_line.startswith("@["):
            end_cmd = i
            probe = m_line
            while end_cmd + 1 < total and not _DECL_HEADER_RE.match(probe):
                nxt = masked_lines[end_cmd + 1]
                if not nxt.strip():
                    end_cmd += 1
                    probe += "\n"
                    continue
                probe += "\n" + nxt
                end_cmd += 1
                if end_cmd - i > 6:
                    break
            hm = _DECL_HEADER_RE.match(probe)
            if not hm:
                pending_doc = ""
                pending_omits.clear()
                i += 1
                continue
        else:
            hm = _DECL_HEADER_RE.match(m_line)
            end_cmd = i

        if hm:
            kind = hm.group("kind")
            mods = hm.group("mods") or ""
            decl_name = hm.group("name")
            j = end_cmd + 1
            while j < total:
                cand_m = masked_lines[j]
                cand_r = raw_lines[j]
                if cand_r.startswith("/--") or cand_r.startswith("/-!"):
                    break
                if cand_m and not cand_m[0].isspace() and _TOP_CMD_RE.match(cand_m):
                    break
                j += 1
            # Trim trailing blank lines from declaration range.
            decl_end = j
            while decl_end > i + 1 and not raw_lines[decl_end - 1].strip():
                decl_end -= 1
            raw_chunk = "\n".join(raw_lines[i:decl_end])
            masked_chunk = "\n".join(masked_lines[i:decl_end])
            sig, sig_lines = _split_signature(raw_chunk, masked_chunk, kind)
            preview = _format_definition_preview(raw_chunk, masked_chunk, kind)
            ns = ".".join(ns_parts)
            if decl_name.startswith("_root_."):
                full_name = decl_name.removeprefix("_root_.")
            elif ns:
                full_name = f"{ns}.{decl_name}"
            else:
                full_name = decl_name
            decl = LeanDecl(
                module=module,
                file=rel,
                kind=kind,
                name=decl_name,
                full_name=full_name,
                namespace=ns,
                start_line=i + 1,
                sig_end_line=i + sig_lines,
                end_line=decl_end,
                docstring=pending_doc,
                signature=sig,
                body_preview=preview,
                is_private=bool(re.search(r"\bprivate\b", mods)),
                is_noncomputable=bool(re.search(r"\bnoncomputable\b", mods)),
                section_vars=tuple(section_vars),
                omits=tuple([*section_omits, *pending_omits]),
                open_namespaces=tuple(dict.fromkeys(open_ns)),
            )
            parsed.decls.append(decl)
            parsed.by_full.setdefault(full_name, decl)
            short = full_name.rsplit(".", 1)[-1]
            parsed.by_short.setdefault(short, []).append(decl)
            pending_doc = ""
            pending_omits.clear()
            i = j
            continue

        # Any other column-0 command clears stale declaration modifiers.
        if not m_line[0].isspace():
            pending_doc = ""
            pending_omits.clear()
        i += 1

    return parsed


def _parse_top_level_binders(text: str) -> tuple[list[dict], str]:
    """Extract top-level `(…)`, `{…}`, `⦃…⦄`, `[…]` binder groups and return `(binders, rest)`."""
    binders: list[dict] = []
    i = 0
    n = len(text)
    pairs = {"(": (")", "explicit"), "{": ("}", "implicit"), "⦃": ("⦄", "strict_implicit"), "[": ("]", "instance")}
    while i < n:
        while i < n and text[i].isspace():
            i += 1
        if i >= n or text[i] not in pairs:
            break
        open_ch = text[i]
        close_ch, bkind = pairs[open_ch]
        depth = 1
        j = i + 1
        while j < n and depth > 0:
            if text[j] == open_ch:
                depth += 1
            elif text[j] == close_ch:
                depth -= 1
            j += 1
        raw = " ".join(text[i:j].split())
        inner = " ".join(text[i + 1 : max(i + 1, j - 1)].split())
        names_part, sep, type_part = inner.partition(":")
        has_named_type = bool(sep) and _looks_like_binder_names(names_part)
        names = names_part.split() if has_named_type else []
        binders.append({
            "binder": raw,
            "kind": bkind,
            "names": names,
            "has_type": has_named_type,
            "type": type_part.strip() if has_named_type else inner,
        })
        i = j
    return binders, text[i:].strip()


def _looks_like_binder_names(text: str) -> bool:
    tokens = text.strip().split()
    return bool(tokens) and all(
        re.fullmatch(r"[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'₀-ₜᵢ-ᵪ]*", tok) for tok in tokens
    )


_RIGHT_EXTENDING_RE = re.compile(
    r"^(?:∃(?:!|ᶠ)?|∀ᶠ?|λ|∑'?|∏'?|∫⁻?|∮|⨆|⨅|⋃₀?|⋂₀?|⨍|𝔼|⨂|⨁|∐|⋀|⋁"
    r"|(?:forall|exists|fun|let|letI|have|haveI|if|match|do|by|show|suffices|calc)\b)"
)
_MORPHISM_SUFFIX_RE = re.compile(r"^[A-Za-z0-9_₀-ₜᵢ-ᵪₛₗₐₙₘₚᵤᵇᶜᶠ+*≃•≤≥⋆'!?.\[-]")
_LEADING_FORALL_RE = re.compile(r"^(?:∀(?![ᶠ!])|forall\b)\s+")


def _is_word_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?₀-ₜᵢ-ᵪ"


def _split_top_level_arrows(expr: str) -> list[str]:
    """Split non-dependent `A → B → C` premises at bracket depth 0.

    Respects Lean 4 operator precedence and binder scope:
    * Aborts if a lower-precedence `↔` / `<->` occurs at depth 0 (`A → B ↔ C` is `(A → B) ↔ C`).
    * Stops splitting upon entering a right-extending construct (`∃`, `∃!`, `∃ᶠ`, `∀`, `∀ᶠ`,
      `fun`/`λ`, `let`/`letI`, `have`/`haveI`, `if`, `match`, `do`, `by`, `show`, `suffices`,
      `calc`), whose body absorbs all subsequent depth-0 arrows.
    * Skips bundled morphism arrows (`→ₗ`, `→ₛₗ`, `→ₗᵢ`, `→+*`, `→*`, `→+`, `→ₐ`, `→L`, `→₀`, …).
    """
    whole = " ".join(expr.split())
    if not whole:
        return []
    parts: list[str] = []
    depth = 0
    saw_colon_at_depth0 = False
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "↔" or expr.startswith("<->", i):
                return [whole]
            if ch == ":" and (i + 1 >= n or expr[i + 1] != "="):
                saw_colon_at_depth0 = True
            if (i == 0 or not _is_word_char(expr[i - 1])) and _RIGHT_EXTENDING_RE.match(expr[i:]):
                break
            if ch == "→" and not saw_colon_at_depth0:
                prev = expr[i - 1] if i > 0 else " "
                nxt = expr[i + 1] if i + 1 < n else ""
                if prev not in "←↔=" and not (nxt and _MORPHISM_SUFFIX_RE.match(nxt)):
                    head = " ".join(expr[start:i].split())
                    if head:
                        parts.append(head)
                    start = i + 1
            elif ch == "-" and i + 1 < n and expr[i + 1] == ">" and not saw_colon_at_depth0:
                prev = expr[i - 1] if i > 0 else " "
                nxt = expr[i + 2] if i + 2 < n else ""
                if prev not in "<-=" and not (nxt and _MORPHISM_SUFFIX_RE.match(nxt)):
                    head = " ".join(expr[start:i].split())
                    if head:
                        parts.append(head)
                    start = i + 2
                    i += 1
        i += 1
    tail = " ".join(expr[start:].split())
    if tail:
        parts.append(tail)
    return parts


def _strip_leading_foralls(expr: str) -> tuple[list[dict], str]:
    """Peel leading `∀ <binders>, <body>` quantifiers (excluding `∀ᶠ`) into binder records."""
    out: list[dict] = []
    cur = expr.strip()
    while True:
        m = _LEADING_FORALL_RE.match(cur)
        if not m:
            break
        rest = cur[m.end() :]
        depth = 0
        comma = -1
        for idx, ch in enumerate(rest):
            if ch in "([{⦃⟨":
                depth += 1
            elif ch in ")]}⦄⟩":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                comma = idx
                break
        if comma == -1:
            break
        head = rest[:comma].strip()
        cur = rest[comma + 1 :].strip()
        sub_binders, leftover = _parse_top_level_binders(head)
        for b in sub_binders:
            b["kind"] = f"forall_{b['kind']}"
            out.append(b)
        if leftover:
            names_part, sep, type_part = leftover.partition(":")
            has_named = bool(sep) and _looks_like_binder_names(names_part)
            names = (
                names_part.split()
                if has_named
                else [t for t in _IDENT_RE.findall(leftover)[:1] if _looks_like_binder_names(t)]
            )
            out.append({
                "binder": f"∀ {leftover}",
                "kind": "forall",
                "names": names,
                "type": type_part.strip() if has_named else leftover,
            })
    return out, cur


def _atom_names(text: str) -> set[str]:
    """Atomic identifier components in `text`, splitting dotted projections like `F.IsPareto`."""
    return {part for tok in _IDENT_RE.findall(text) for part in tok.split(".") if part}


def _parse_omits(omit_clauses: tuple[str, ...]) -> tuple[set[str], set[str]]:
    """Return `(omitted_var_names, omitted_instance_types)` from active `omit` commands."""
    names: set[str] = set()
    inst_types: set[str] = set()
    for clause in omit_clauses:
        i = 0
        n = len(clause)
        outside: list[str] = []
        while i < n:
            if clause[i] == "[":
                depth = 1
                j = i + 1
                while j < n and depth > 0:
                    if clause[j] == "[":
                        depth += 1
                    elif clause[j] == "]":
                        depth -= 1
                    j += 1
                inner = " ".join(clause[i + 1 : max(i + 1, j - 1)].split())
                lhs, sep, rhs = inner.partition(":")
                if sep and _looks_like_binder_names(lhs):
                    names.update(lhs.split())
                    inst_types.add(rhs.strip())
                elif inner:
                    inst_types.add(inner)
                i = j
            else:
                outside.append(clause[i])
                i += 1
        for tok in "".join(outside).split():
            if _looks_like_binder_names(tok):
                names.add(tok)
    return names, inst_types


def _format_filtered_binder(vb: dict, kept_names: list[str]) -> str:
    if len(kept_names) == len(vb["names"]):
        return vb["binder"]
    open_ch, close_ch = {
        "explicit": ("(", ")"),
        "implicit": ("{", "}"),
        "strict_implicit": ("⦃", "⦄"),
        "instance": ("[", "]"),
    }.get(vb["kind"], ("(", ")"))
    return f"{open_ch}{' '.join(kept_names)} : {vb['type']}{close_ch}"


def extract_hypotheses(decl: LeanDecl) -> tuple[list[dict], str, list[str]]:
    """Decompose a theorem declaration into `(hypotheses, conclusion, active_section_vars)`.

    Splits dotted names, computes a backward fixpoint over typed enclosing `variable` binders
    (ignoring bare `variable {x}` restatements and respecting `omit`), and peels leading `∀`
    quantifiers and top-level `→` premises.
    """
    masked_sig = _strip_comments_and_strings(decl.signature)
    hm = _DECL_HEADER_RE.match(masked_sig)
    after_name = masked_sig[hm.end() :].strip() if hm else masked_sig
    after_name = re.sub(r"^\.\{[^}]*\}\s*", "", after_name)
    binders, rest = _parse_top_level_binders(after_name)
    ret_type = rest[1:].strip() if rest.startswith(":") else rest

    explicitly_bound = {n for b in binders for n in b["names"]}
    omitted_names, omitted_insts = _parse_omits(decl.omits)

    # Collect typed section binders (skipping bare `variable {F}` binder-kind updates and `omit`s).
    sec_binders: list[dict] = []
    for var_clause in decl.section_vars:
        vbinders, _ = _parse_top_level_binders(var_clause)
        for vb in vbinders:
            if vb["kind"] == "instance":
                norm_type = " ".join(vb["type"].split())
                if norm_type in omitted_insts:
                    continue
                if vb["names"] and all(
                    n in omitted_names or n in explicitly_bound for n in vb["names"]
                ):
                    continue
                sec_binders.append(vb)
            elif vb["has_type"]:
                kept = [
                    n for n in vb["names"] if n not in omitted_names and n not in explicitly_bound
                ]
                if kept:
                    sec_binders.append({
                        **vb,
                        "names": kept,
                        "binder": _format_filtered_binder(vb, kept),
                    })

    # If a variable name is re-declared later in the same scope, keep only its latest declaration.
    seen_later: set[str] = set()
    dedup_rev: list[dict] = []
    for vb in reversed(sec_binders):
        if vb["kind"] == "instance":
            dedup_rev.append(vb)
            continue
        kept = [n for n in vb["names"] if n not in seen_later]
        if kept:
            seen_later.update(kept)
            dedup_rev.append({**vb, "names": kept, "binder": _format_filtered_binder(vb, kept)})
    sec_binders = list(reversed(dedup_rev))
    declared_sec_names = {n for vb in sec_binders if vb["kind"] != "instance" for n in vb["names"]}

    # Backward fixpoint over section variables so transitive type parameters (e.g. `{α : Type}`
    # used in `{enc : α ↪ List Bool}`) and dot-applied variables (`F.IsPareto`) are all retained.
    used_atoms = _atom_names(after_name) - explicitly_bound
    active_indices: set[int] = set()
    changed = True
    while changed:
        changed = False
        for idx in range(len(sec_binders) - 1, -1, -1):
            if idx in active_indices:
                continue
            vb = sec_binders[idx]
            if vb["kind"] == "instance":
                if vb["names"] and any(n in used_atoms for n in vb["names"]):
                    hit = True
                else:
                    t_atoms = _atom_names(vb["type"])
                    sec_refs = t_atoms & declared_sec_names
                    if sec_refs:
                        hit = sec_refs.issubset(used_atoms)
                    else:
                        hit = any(
                            a in used_atoms and len(a) <= 3 and a not in _STOP_TOKENS
                            for a in t_atoms
                        )
            else:
                hit = any(n in used_atoms for n in vb["names"])
            if hit:
                active_indices.add(idx)
                used_atoms |= _atom_names(vb["type"]) - explicitly_bound
                changed = True

    active_vars: list[str] = []
    hyps: list[dict] = []
    for idx in sorted(active_indices):
        vb = sec_binders[idx]
        active_vars.append(vb["binder"])
        hyps.append({
            "source": "section_variable",
            "kind": vb["kind"],
            "binder": vb["binder"],
            "role_hint": _binder_role_hint(vb),
        })

    for b in binders:
        hyps.append({
            "source": "signature",
            "kind": b["kind"],
            "binder": b["binder"],
            "role_hint": _binder_role_hint(b),
        })

    # Peel alternating leading `∀` quantifiers and non-dependent `P → Q` premises.
    cur = ret_type
    while cur:
        q_binders, after_q = _strip_leading_foralls(cur)
        for qb in q_binders:
            hyps.append({
                "source": "quantifier",
                "kind": qb["kind"],
                "binder": qb["binder"],
                "role_hint": _binder_role_hint(qb),
            })
        arrows = _split_top_level_arrows(after_q)
        if len(arrows) <= 1:
            cur = after_q
            break
        for prem in arrows[:-1]:
            hyps.append({
                "source": "premise",
                "kind": "arrow_premise",
                "binder": prem,
                "role_hint": _premise_role_hint(prem),
            })
        cur = arrows[-1]
        if not _LEADING_FORALL_RE.match(cur):
            break

    conclusion = " ".join(cur.split())
    return hyps, conclusion, active_vars


def _binder_role_hint(binder: dict) -> str:
    btype = binder.get("type", "")
    names = binder.get("names", [])
    if binder["kind"] == "instance":
        return "typeclass constraint"
    if re.search(r"\b(?:IsPPT|IsOraclePPT|IsQPT|ComputableInPolyTime|ComputableInO|InClass)\b", btype):
        return "candidate (ii) adversary/efficiency membership"
    if re.search(r"\b(?:DDH|CDH|GapCDH|LWE|SIS|RSA|DCR|OneWay|Secure|Robust|Factoring|Indistinguishable|PRF|PRG|PRP)\b", btype):
        return "candidate (i) hardness/security assumption — verify in assumptions.md"
    if re.search(r"\b(?:reduction|simulator|extractor|hybrid|distinguisher)\b", " ".join(names) + " " + btype, re.I):
        return "CHECK CAREFULLY against (iv) constructed-object rule"
    if names and all(n.startswith("h") and len(n) >= 2 and (n[1].isupper() or n[1] == "_") for n in names):
        return "hypothesis — classify as (i)/(ii)/(iii)/(iv)"
    if re.fullmatch(r"Type(?:\s+\S+)?|Sort\s+\S+", btype):
        return "type parameter"
    return "parameter / hypothesis"


def _premise_role_hint(prem: str) -> str:
    if re.search(r"\b(?:IsPPT|IsOraclePPT|IsQPT|ComputableInPolyTime|ComputableInO)\b", prem):
        return "candidate (ii) adversary/efficiency membership"
    if re.search(r"\b(?:DDH|CDH|GapCDH|LWE|SIS|RSA|DCR|OneWay|Secure|Robust|Factoring|Indistinguishable|PRF|PRG|PRP)\b", prem):
        return "candidate (i) hardness/security assumption — verify in assumptions.md"
    if re.search(r"\b(?:reduction|simulator|extractor|hybrid)\b", prem, re.I):
        return "CHECK CAREFULLY against (iv) constructed-object rule"
    return "premise — classify as (i)/(ii)/(iii)/(iv)"


def find_theorem_decl(
    thm_name: str,
    primary_module: str,
    candidate_modules: list[str],
    module_cache: dict[str, ParsedModule | None],
    root: Path,
) -> LeanDecl | None:
    modules_to_check = [m for m in [primary_module, *candidate_modules] if m]
    short = thm_name.rsplit(".", 1)[-1]
    for mod in dict.fromkeys(modules_to_check):
        pm = _get_module(mod, module_cache, root)
        if not pm:
            continue
        if thm_name in pm.by_full:
            return pm.by_full[thm_name]
        for full, decl in pm.by_full.items():
            if full.endswith("." + thm_name) or thm_name.endswith("." + decl.name):
                if decl.kind in {"theorem", "lemma"}:
                    return decl
        for decl in pm.by_short.get(short, []):
            if decl.kind in {"theorem", "lemma"}:
                return decl
    return None


def _get_module(
    module: str, cache: dict[str, ParsedModule | None], root: Path
) -> ParsedModule | None:
    if module not in cache:
        cache[module] = parse_lean_module(module, root)
    return cache[module]


def _extract_candidate_idents(text: str) -> list[str]:
    masked = _strip_comments_and_strings(text)
    seen: list[str] = []
    seen_set: set[str] = set()
    for match in _IDENT_RE.finditer(masked):
        tok = match.group(0)
        if tok in _STOP_TOKENS or len(tok) <= 1:
            continue
        last = tok.rsplit(".", 1)[-1]
        if last in _STOP_TOKENS or len(last) <= 1:
            continue
        if re.fullmatch(r"h[A-Z0-9_].*", tok) and "." not in tok:
            continue
        if tok not in seen_set:
            seen_set.add(tok)
            seen.append(tok)
    return seen


def _candidate_import_modules(
    pm: ParsedModule, cache: dict[str, ParsedModule | None], root: Path
) -> list[str]:
    """`pm.module` followed by its direct and second-hop `CslibFrontier.*` imports (capped)."""
    ordered = [pm.module]
    seen = {pm.module}
    direct = [m for m in pm.imports if m.startswith("CslibFrontier.") and m != "CslibFrontier.Init"]
    for mod in direct:
        if mod not in seen:
            seen.add(mod)
            ordered.append(mod)
    # Follow one more hop for domain `Basic`/`Defs`/`Model`/`Encoding` siblings and small hubs.
    for mod in direct[:24]:
        sub = _get_module(mod, cache, root)
        if not sub:
            continue
        for imp in sub.imports:
            if not imp.startswith("CslibFrontier.") or imp == "CslibFrontier.Init" or imp in seen:
                continue
            seen.add(imp)
            ordered.append(imp)
            if len(ordered) >= 80:
                return ordered
    return ordered


def _resolve_open_decl(
    token: str,
    context_decl: LeanDecl,
    search_modules: list[str],
    cache: dict[str, ParsedModule | None],
    root: Path,
) -> list[LeanDecl]:
    """Resolve an identifier token from `context_decl` to openable `CslibFrontier` declarations."""
    short = token.rsplit(".", 1)[-1]
    prefixes: list[str] = [""]
    if context_decl.namespace:
        segs = context_decl.namespace.split(".")
        for k in range(len(segs), 0, -1):
            prefixes.append(".".join(segs[:k]))
    prefixes.extend(context_decl.open_namespaces)

    hits: list[LeanDecl] = []
    # Pass 1: exact or namespace-qualified full name match.
    for mod in search_modules:
        pm = _get_module(mod, cache, root)
        if not pm:
            continue
        for pfx in prefixes:
            cand = f"{pfx}.{token}" if pfx else token
            decl = pm.by_full.get(cand)
            if decl and decl.kind in _OPEN_KINDS and (not decl.is_private or mod == context_decl.module):
                return [decl]
        if "." in token:
            for full, decl in pm.by_full.items():
                if decl.kind in _OPEN_KINDS and full.endswith("." + token):
                    if not decl.is_private or mod == context_decl.module:
                        return [decl]
    # Pass 2: short-name match in current module or direct imports (avoiding ultra-generic names).
    if len(short) < 3 or short in {"run", "step", "init", "cost", "time", "space", "state", "input", "output"}:
        return []
    for mod in search_modules[:25]:
        pm = _get_module(mod, cache, root)
        if not pm:
            continue
        cands = [
            d for d in pm.by_short.get(short, [])
            if d.kind in _OPEN_KINDS and (not d.is_private or mod == context_decl.module)
        ]
        if len(cands) == 1:
            hits.append(cands[0])
            break
    return hits


def open_definitions(
    seed_decls: list[LeanDecl],
    depth: int,
    max_defs: int,
    cache: dict[str, ParsedModule | None],
    root: Path,
    compiled_graph: dict[str, tuple[str, list[str]]] | None = None,
) -> tuple[list[dict], list[dict]]:
    """Recursively open referenced definitions up to `depth`.

    Returns `(included_defs, omitted_defs)` when `max_defs` truncates the tail.
    """
    if depth <= 0 or not seed_decls:
        return [], []
    visited: set[tuple[str, str]] = {(d.module, d.full_name) for d in seed_decls}
    discovered: list[tuple[int, LeanDecl]] = []
    queue: deque[tuple[int, LeanDecl, str]] = deque()
    for sd in seed_decls:
        seed_text = sd.signature + "\n" + "\n".join(sd.section_vars)
        queue.append((0, sd, seed_text))

    while queue:
        cur_depth, ctx_decl, text = queue.popleft()
        if cur_depth >= depth:
            continue
        next_decls: list[LeanDecl] = []
        # If `--compiled` provided exact `Expr.getUsedConstants` edges, add them first.
        if compiled_graph and ctx_decl.full_name in compiled_graph:
            _, used = compiled_graph[ctx_decl.full_name]
            for cname in used:
                cinfo = compiled_graph.get(cname)
                if not cinfo:
                    continue
                cmod = cinfo[0]
                if not cmod.startswith("CslibFrontier.") or cmod == "CslibFrontier.Init":
                    continue
                pm = _get_module(cmod, cache, root)
                if not pm:
                    continue
                target = pm.by_full.get(cname)
                if target and target.kind in _OPEN_KINDS:
                    next_decls.append(target)

        ctx_pm = _get_module(ctx_decl.module, cache, root)
        search_mods = _candidate_import_modules(ctx_pm, cache, root) if ctx_pm else [ctx_decl.module]
        for tok in _extract_candidate_idents(text):
            next_decls.extend(_resolve_open_decl(tok, ctx_decl, search_mods, cache, root))

        for target in next_decls:
            key = (target.module, target.full_name)
            if key in visited:
                continue
            visited.add(key)
            discovered.append((cur_depth + 1, target))
            if cur_depth + 1 < depth:
                queue.append((cur_depth + 1, target, target.body_preview))

    seed_mods = {d.module for d in seed_decls}
    seed_prefixes = {
        ".".join(d.module.split(".")[:3]) for d in seed_decls if len(d.module.split(".")) >= 3
    }

    def priority(item: tuple[int, LeanDecl]) -> tuple[int, int, int, str, int]:
        d, decl = item
        same_mod = 0 if decl.module in seed_mods else 1
        same_sub = 0 if ".".join(decl.module.split(".")[:3]) in seed_prefixes else 1
        return (d, same_mod, same_sub, decl.file, decl.start_line)

    discovered.sort(key=priority)

    def serialize(d: int, decl: LeanDecl, full: bool) -> dict:
        tags: list[str] = [decl.kind]
        if decl.is_noncomputable:
            tags.append("noncomputable")
        if decl.is_private:
            tags.append("private")
        if re.search(r"\b(?:encPair|encList|encDelimited|encOption|encSum|encSigma)\b", decl.body_preview):
            tags.append("encoding")
        row = {
            "depth": d,
            "name": decl.full_name,
            "kind": decl.kind,
            "tags": tags,
            "module": decl.module,
            "file": decl.file,
            "start_line": decl.start_line,
            "end_line": decl.end_line,
        }
        if full:
            row["docstring"] = decl.docstring
            row["code"] = decl.body_preview
        return row

    included = [serialize(d, decl, True) for d, decl in discovered[:max_defs]]
    omitted = [serialize(d, decl, False) for d, decl in discovered[max_defs:]]
    return included, omitted


# ---------------------------------------------------------------------------
# Optional `--compiled` environment probe (pretty-printed elaborated types + exact constant graph)
# ---------------------------------------------------------------------------

_COMPILED_PROBE_LEAN = r"""
import Lean
open Lean Meta

private def kindStr : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

private def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.toString
  | none => ""

unsafe def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let req ← Json.parse raw |> IO.ofExcept
  let mods := (req.getObjValAs? (Array String) "modules" |>.toOption.getD #[]).map String.toName
  let targets := (req.getObjValAs? (Array String) "theorems" |>.toOption.getD #[]).map String.toName
  let maxDepth := req.getObjValAs? Nat "depth" |>.toOption.getD 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := false)
  let ctx : Core.Context := { fileName := "<audit_packet>", fileMap := default }
  let mut types : List (String × Json) := []
  let mut graph : List (String × Json) := []
  let mut seen : NameSet := {}
  let mut frontier : Array (Nat × Name) := targets.map (0, ·)
  for t in targets do
    if let some info := env.find? t then
      let (fmt, _) ← (ppExpr info.type).toIO ctx { env }
      types := (t.toString, Json.mkObj [
        ("kind", toJson (kindStr info)),
        ("module", toJson (modOf env t)),
        ("type", toJson fmt.pretty)
      ]) :: types
  let mut head : Nat := 0
  while head < frontier.size do
    let (d, cur) := frontier[head]!
    head := head + 1
    if seen.contains cur then continue
    seen := seen.insert cur
    let some info := env.find? cur | continue
    let m := modOf env cur
    let mut usedExprs := info.type.getUsedConstants
    if let some val := info.value? then
      if d > 0 then usedExprs := usedExprs ++ val.getUsedConstants
    let mut kept : Array String := #[]
    for u in usedExprs do
      if u.isInternalDetail then continue
      let um := modOf env u
      if um.startsWith "CslibFrontier." && um != "CslibFrontier.Init" then
        kept := kept.push u.toString
        if d < maxDepth && !seen.contains u then
          frontier := frontier.push (d + 1, u)
    graph := (cur.toString, Json.mkObj [
      ("module", toJson m),
      ("used", toJson kept)
    ]) :: graph
  IO.println (Json.mkObj [
    ("theorems", Json.mkObj types),
    ("graph", Json.mkObj graph)
  ]).compress
"""


def probe_compiled_statements(
    modules: list[str], theorems: list[str], depth: int, root: Path
) -> tuple[dict[str, dict], dict[str, tuple[str, list[str]]]]:
    """Verify build freshness and extract pretty-printed elaborated types + constant edges."""
    clean_mods = sorted({m for m in modules if m})
    subprocess.run(
        ["lake", "build", "--no-build", *clean_mods],
        cwd=root,
        text=True,
        check=True,
        capture_output=True,
    )
    payload = json.dumps({"modules": clean_mods, "theorems": theorems, "depth": depth})
    with tempfile.TemporaryDirectory(prefix="audit-packet-probe-") as tmp:
        probe = Path(tmp) / "Probe.lean"
        probe.write_text(_COMPILED_PROBE_LEAN, encoding="utf-8")
        out = subprocess.run(
            ["lake", "env", "lean", "--run", str(probe)],
            cwd=root,
            input=payload,
            text=True,
            check=True,
            capture_output=True,
        )
    data = json.loads(out.stdout.strip().splitlines()[-1])
    thm_info = data.get("theorems", {})
    graph: dict[str, tuple[str, list[str]]] = {}
    for name, row in data.get("graph", {}).items():
        graph[name] = (row.get("module", ""), list(dict.fromkeys(row.get("used", []))))
    return thm_info, graph


# ---------------------------------------------------------------------------
# Assurance metadata: assumptions inventory, baselines, test witnesses, and import reach
# ---------------------------------------------------------------------------


def load_assumptions_inventory(root: Path) -> list[dict]:
    """Load `assumptions.md` via `check_hardness_assumptions.parse_inventory`."""
    path = root / "manual/programs-crypto-and-probability/assumptions.md"
    if not path.is_file():
        return []
    parsed_rows, _ = cha.parse_inventory(path.read_text(encoding="utf-8"))
    base = path.parent
    rows: list[dict] = []
    for r in parsed_rows:
        nonvac_files: list[str] = []
        for _, target in _MD_LINK_RE.findall(r.nonvacuity):
            resolved = (base / target).resolve()
            try:
                nonvac_files.append(resolved.relative_to(root.resolve()).as_posix())
            except ValueError:
                nonvac_files.append(target)
        src_lower = r.source.lower()
        rows.append({
            "name": r.name,
            "short_name": cha.short(r.name),
            "stem": r.name.rsplit(".", 1)[-1],
            "status": r.status,
            "source_definition": r.source,
            "deviations": r.relation,
            "nonvacuity_raw": r.nonvacuity,
            "nonvacuity_files": nonvac_files,
            "nonvacuity_tests": cha.CODE.findall(r.nonvacuity),
            "locator_verified": cha.UNVERIFIED not in src_lower,
            "status_pending": "status pending" in (src_lower + " " + r.relation.lower()),
            "line": r.line,
        })
    return rows


def _load_json_if_exists(path: Path) -> dict:
    if not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    return data if isinstance(data, dict) else {}


class AssuranceContext:
    """Cached repository-wide baselines, assumptions, test index, and import reach."""

    def __init__(self, root: Path):
        self.root = root
        self.bib = parse_bibtex(root)
        self.sources = SourcesIndex(root)
        self.textbook_rows = index_textbook_audits(root)
        self.assumptions = load_assumptions_inventory(root)
        stem_counts = Counter(row["stem"] for row in self.assumptions)
        self.ambiguous_stems: frozenset[str] = frozenset(
            {s for s, cnt in stem_counts.items() if cnt > 1}
            | {"Secure", "Indistinguishable", "Hard", "CDH", "SIS"}
        )
        qual2_counts = Counter(
            ".".join(row["short_name"].split(".")[-2:])
            for row in self.assumptions
            if "." in row["short_name"]
        )
        self.ambiguous_qual2: frozenset[str] = frozenset(
            q for q, cnt in qual2_counts.items() if cnt > 1
        )
        owners: dict[str, set[str]] = {}
        for row in self.assumptions:
            if "." in row["short_name"]:
                owners.setdefault(row["stem"], set()).add(row["short_name"].split(".")[-2])
        self.stem_owners: dict[str, frozenset[str]] = {
            k: frozenset(v) for k, v in owners.items()
        }
        self.security_premises = _load_json_if_exists(root / "scripts/security_premises_baseline.json")
        self.reduction_witnesses = _load_json_if_exists(root / "scripts/reduction_witnesses_baseline.json")
        self.projection_chains = _load_json_if_exists(root / "scripts/projection_chains_baseline.json")
        self.hardness_baseline = _load_json_if_exists(root / "scripts/hardness_assumptions_baseline.json")
        self._reverse_imports: dict[str, list[str]] | None = None
        self._reach_cache: dict[str, int] = {}
        self._test_imports: dict[str, list[str]] | None = None
        self._indexed_decl_mods: set[str] = set()
        self._thm_full_to_mod: dict[str, str] = {}
        self._thm_short_to_mods: dict[str, list[str]] = {}
        self._mod_tokens_cache: dict[str, tuple[set[str], set[str], set[str]]] = {}

    def _scan_imports(self, top_dir: str) -> list[tuple[str, str]]:
        """Return `(rel_lean_path, imported_module)` pairs under `top_dir`."""
        target = self.root / top_dir
        if not target.is_dir():
            return []
        if (self.root / ".git").exists():
            proc = subprocess.run(
                [
                    "git",
                    "grep",
                    "-I",
                    "--no-color",
                    "-E",
                    r"^(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?CslibFrontier\.",
                    "--",
                    top_dir,
                ],
                cwd=self.root,
                text=True,
                capture_output=True,
            )
            if proc.returncode in (0, 1):
                pairs: list[tuple[str, str]] = []
                for line in proc.stdout.splitlines():
                    rel, sep, code = line.partition(":")
                    if not sep or not rel.endswith(".lean"):
                        continue
                    m = _IMPORT_RE.match(code)
                    if m and m.group(1).startswith("CslibFrontier."):
                        pairs.append((rel, m.group(1)))
                return pairs
        pairs = []
        for path in sorted(target.rglob("*.lean")):
            rel = path.relative_to(self.root).as_posix()
            with path.open("r", encoding="utf-8") as fh:
                head = fh.read(16384)
            for imp in _IMPORT_RE.findall(head):
                if imp.startswith("CslibFrontier."):
                    pairs.append((rel, imp))
        return pairs

    def _ensure_import_graph(self) -> dict[str, list[str]]:
        if self._reverse_imports is not None:
            return self._reverse_imports
        rev: dict[str, list[str]] = {}
        for rel, imp in self._scan_imports("CslibFrontier"):
            mod = rel.removesuffix(".lean").replace("/", ".")
            rev.setdefault(imp, []).append(mod)
        self._reverse_imports = rev
        return rev

    def module_reach(self, module: str) -> tuple[int, int]:
        """Return `(direct_importers, transitive_importers)` within `CslibFrontier/`."""
        if not module:
            return 0, 0
        rev = self._ensure_import_graph()
        direct = len(rev.get(module, ()))
        if module in self._reach_cache:
            return direct, self._reach_cache[module]
        seen: set[str] = set()
        stack = list(rev.get(module, ()))
        while stack:
            cur = stack.pop()
            if cur in seen or cur == module:
                continue
            seen.add(cur)
            stack.extend(rev.get(cur, ()))
        self._reach_cache[module] = len(seen)
        return direct, len(seen)

    def test_witnesses_for(self, module: str, theorem_names: list[str]) -> list[dict]:
        """Find `CslibFrontierTests/` files that import `module` or mention its theorems."""
        if self._test_imports is None:
            idx: dict[str, list[str]] = {}
            for rel, imp in self._scan_imports("CslibFrontierTests"):
                idx.setdefault(imp, []).append(rel)
            self._test_imports = idx
        rel_files = list(dict.fromkeys(self._test_imports.get(module, ())))
        shorts = [n.rsplit(".", 1)[-1] for n in theorem_names if n]
        out: list[dict] = []
        for rel in rel_files[:12]:
            text = (self.root / rel).read_text(encoding="utf-8")
            mentions: list[dict] = []
            for short in shorts:
                pat = re.compile(rf"\b{re.escape(short)}\b")
                for line_no, raw in enumerate(text.splitlines(), 1):
                    if pat.search(raw):
                        mentions.append({"theorem": short, "line": line_no})
                        break
            out.append({"file": rel, "mentions": mentions})
        return out

    def resolve_entry_module(self, entry: dict) -> str:
        """Resolve an entry's defining module without guessing `cands[0]` on multi-import files."""
        mod = entry.get("module") or ""
        if mod:
            return mod
        cands = entry.get("candidate_modules") or []
        if len(cands) == 1:
            return cands[0]
        thms = entry.get("theorems") or []
        if not cands or not thms:
            return ""
        cand_set = set(cands)
        for cm in cands:
            if cm in self._indexed_decl_mods:
                continue
            self._indexed_decl_mods.add(cm)
            pm = parse_lean_module(cm, self.root)
            if not pm:
                continue
            for decl in pm.decls:
                if decl.kind in {"theorem", "lemma"} and not decl.is_private:
                    self._thm_full_to_mod.setdefault(decl.full_name, cm)
                    short = decl.full_name.rsplit(".", 1)[-1]
                    bucket = self._thm_short_to_mods.setdefault(short, [])
                    if cm not in bucket:
                        bucket.append(cm)
        thm0 = thms[0]
        direct = self._thm_full_to_mod.get(thm0)
        if direct in cand_set:
            return direct
        short = thm0.rsplit(".", 1)[-1]
        short_mods = [m for m in self._thm_short_to_mods.get(short, ()) if m in cand_set]
        if len(short_mods) == 1:
            return short_mods[0]
        if "." in thm0:
            suffix = "." + thm0
            suf_mods = {
                m for fn, m in self._thm_full_to_mod.items() if m in cand_set and fn.endswith(suffix)
            }
            if len(suf_mods) == 1:
                return next(iter(suf_mods))
        return ""

    @staticmethod
    def _tokenize_masked_lean(text: str) -> tuple[set[str], set[str], set[str]]:
        """Return `(dotted_tokens, tail_tokens, atom_parts)` from comment/string-masked Lean text."""
        masked = _strip_comments_and_strings(text)
        tokens = set(_IDENT_RE.findall(masked))
        tails = {t.rsplit(".", 1)[-1] for t in tokens}
        atoms = {p for t in tokens for p in t.split(".") if p}
        return tokens, tails, atoms

    def _module_tokens(self, mod_file: str) -> tuple[set[str], set[str], set[str]]:
        cached = self._mod_tokens_cache.get(mod_file)
        if cached is not None:
            return cached
        path = self.root / mod_file
        raw = path.read_text(encoding="utf-8") if path.is_file() else ""
        result = self._tokenize_masked_lean(raw)
        self._mod_tokens_cache[mod_file] = result
        return result

    def _assumption_row_matches(
        self,
        row: dict,
        tokens: set[str],
        tail_tokens: set[str],
        atom_parts: set[str],
        referenced_constants: set[str],
        is_crypto: bool,
    ) -> bool:
        """Token-exact assumption matching with dynamic disambiguation of shared stems."""
        full = row["name"]
        short = row["short_name"]
        stem = row["stem"]
        if full in referenced_constants or full in tokens:
            return True
        if "." in short:
            if short in tokens or any(t.endswith("." + short) for t in tokens):
                return True
            qual2 = ".".join(short.split(".")[-2:])
            if qual2 not in self.ambiguous_qual2 and (
                qual2 in tokens or any(t.endswith("." + qual2) for t in tokens)
            ):
                return True
            if not is_crypto or stem not in tail_tokens:
                return False
            if stem not in self.ambiguous_stems:
                return True
            # Shared stem (e.g. `DDH`, `EUFCMA`, `Secure`): match variable dot-projection
            # `x.<stem>` only when the declaring owner type itself appears in scope and `x` is
            # not a competing assumption owner.
            owner = short.split(".")[-2]
            if owner not in atom_parts:
                return False
            known_owners = self.stem_owners.get(stem, frozenset())
            for tok in tokens:
                if tok.endswith("." + stem):
                    prev = tok.split(".")[-2]
                    if prev == owner or prev not in known_owners:
                        return True
            return False
        # Top-level `Cslib.Crypto.<Name>`: match bare `<Name>` in crypto context only (never
        # an unrelated `<Other>.<Name>` sharing the same stem).
        return is_crypto and short in tokens

    def match_assumptions(
        self,
        module: str,
        combined_text: str,
        referenced_constants: set[str],
        rows: list[dict] | None = None,
    ) -> list[dict]:
        """Match rows of `assumptions.md` referenced in masked Lean code or kernel constants."""
        tokens, tail_tokens, atom_parts = self._tokenize_masked_lean(combined_text)
        is_crypto = (
            ".Crypto." in module
            or "Crypto" in atom_parts
            or "PRG" in atom_parts
            or any(c.startswith("Cslib.Crypto.") for c in referenced_constants)
        )
        matched: list[dict] = []
        hb_loc = self.hardness_baseline.get("locators", {})
        hb_doc = self.hardness_baseline.get("docstrings", {})
        for row in self.assumptions if rows is None else rows:
            if self._assumption_row_matches(
                row, tokens, tail_tokens, atom_parts, referenced_constants, is_crypto
            ):
                enriched = dict(row)
                baseline_notes: list[str] = []
                if row["name"] in hb_loc:
                    baseline_notes.append(f"locator baseline: {hb_loc[row['name']]}")
                if row["name"] in hb_doc:
                    baseline_notes.append(f"docstring baseline: {hb_doc[row['name']]}")
                enriched["baseline_notes"] = baseline_notes
                matched.append(enriched)
        return matched


# ---------------------------------------------------------------------------
# Packet construction, queue ranking, and Markdown / JSON rendering
# ---------------------------------------------------------------------------


def load_registry_entries(
    root: Path, *, require_compiled: bool = False, prefer_source: bool = False
) -> tuple[list[dict], str]:
    """Load enriched registry entries via `results_registry.collect()` or source fallback."""
    if not prefer_source:
        try:
            return rr.collect(root), "compiled"
        except (subprocess.CalledProcessError, FileNotFoundError, ValueError):
            if require_compiled:
                raise
    return rr.parse_source_registry(root), "source_fallback"


def build_packet(
    entry: dict,
    ctx: AssuranceContext,
    module_cache: dict[str, ParsedModule | None],
    *,
    depth: int = 2,
    max_defs: int = 25,
    compiled: bool = False,
    registry_mode: str = "compiled",
) -> dict:
    """Assemble a complete structured audit packet for `entry`."""
    root = ctx.root
    cand_modules = list(entry.get("candidate_modules") or [])
    primary_mod = ctx.resolve_entry_module(entry)

    # Resolve primary theorem declarations from Lean source.
    seed_decls: list[LeanDecl] = []
    theorem_blocks: list[dict] = []
    for thm in entry["theorems"]:
        decl = find_theorem_decl(thm, primary_mod, cand_modules, module_cache, root)
        if decl and not primary_mod:
            primary_mod = decl.module
        if decl:
            seed_decls.append(decl)
            hyps, conclusion, active_vars = extract_hypotheses(decl)
            theorem_blocks.append({
                "name": decl.full_name,
                "declared_as": thm,
                "role": "primary",
                "module": decl.module,
                "file": decl.file,
                "start_line": decl.start_line,
                "sig_end_line": decl.sig_end_line,
                "end_line": decl.end_line,
                "is_noncomputable": decl.is_noncomputable,
                "namespace": decl.namespace,
                "active_section_variables": active_vars,
                "docstring": decl.docstring,
                "signature": decl.signature,
                "elaborated_type": None,
                "hypotheses": hyps,
                "conclusion": conclusion,
            })
        else:
            mod_file = primary_mod.replace(".", "/") + ".lean" if primary_mod else None
            theorem_blocks.append({
                "name": thm,
                "declared_as": thm,
                "role": "primary",
                "module": primary_mod or None,
                "file": mod_file,
                "start_line": None,
                "sig_end_line": None,
                "end_line": None,
                "is_noncomputable": False,
                "namespace": "",
                "active_section_variables": [],
                "docstring": "",
                "signature": f"-- (declaration `{thm}` not resolved by source scanner; pass --compiled)",
                "elaborated_type": None,
                "hypotheses": [],
                "conclusion": "",
            })

    # Resolve optional cross-module corollaries.
    cor_mods = entry.get("corollary_modules") or {}
    corollary_blocks: list[dict] = []
    for cor in entry.get("corollaries") or []:
        cmod = cor_mods.get(cor, primary_mod)
        cdecl = find_theorem_decl(cor, cmod, cand_modules, module_cache, root)
        if cdecl:
            hyps, conclusion, active_vars = extract_hypotheses(cdecl)
            corollary_blocks.append({
                "name": cdecl.full_name,
                "role": "corollary",
                "module": cdecl.module,
                "file": cdecl.file,
                "start_line": cdecl.start_line,
                "sig_end_line": cdecl.sig_end_line,
                "end_line": cdecl.end_line,
                "docstring": cdecl.docstring,
                "signature": cdecl.signature,
                "elaborated_type": None,
                "active_section_variables": active_vars,
                "hypotheses": hyps,
                "conclusion": conclusion,
            })
        else:
            corollary_blocks.append({
                "name": cor,
                "role": "corollary",
                "module": cmod or None,
                "file": cmod.replace(".", "/") + ".lean" if cmod else None,
                "start_line": None,
                "sig_end_line": None,
                "end_line": None,
                "docstring": "",
                "signature": f"-- (corollary `{cor}` not resolved by source scanner)",
                "elaborated_type": None,
                "active_section_variables": [],
                "hypotheses": [],
                "conclusion": "",
            })

    compiled_graph: dict[str, tuple[str, list[str]]] | None = None
    if compiled and primary_mod:
        probe_mods = [primary_mod, *cor_mods.values()]
        probe_thms = [b["name"] for b in [*theorem_blocks, *corollary_blocks]]
        thm_types, compiled_graph = probe_compiled_statements(probe_mods, probe_thms, depth, root)
        for blk in [*theorem_blocks, *corollary_blocks]:
            info = thm_types.get(blk["name"])
            if info:
                blk["elaborated_type"] = info.get("type")

    opened, omitted = open_definitions(
        seed_decls, depth, max_defs, module_cache, root, compiled_graph
    )

    # Source claims block.
    source_claims: list[dict] = []
    for ref in entry.get("sources", []):
        bkey = ref["bib_key"]
        bib = ctx.bib.get(bkey)
        snote = ctx.sources.lookup(bkey, bib)
        source_claims.append({
            "bib_key": bkey,
            "source_theorem": ref.get("source_theorem"),
            "locator": ref.get("locator"),
            "bib_file": "references.bib" if bib else None,
            "bib_start_line": bib.start_line if bib else None,
            "bib_end_line": bib.end_line if bib else None,
            "bibtex": bib.raw if bib else None,
            "year": bib.year if bib else None,
            "links": bib.links() if bib else {},
            "frontier_preprint": bib.is_frontier_preprint() if bib else False,
            "edition_note": assess_edition_pinning(bib, snote),
            "sources_md": (
                {
                    "heading": snote.heading,
                    "file": "manual/sources.md",
                    "start_line": snote.start_line,
                    "end_line": snote.end_line,
                    "text": snote.text,
                }
                if snote
                else None
            ),
        })

    textbook_matches = match_textbook_rows(entry, ctx.textbook_rows)

    # Assurance & baselines.
    mod_file = primary_mod.replace(".", "/") + ".lean" if primary_mod else ""
    combined_code = "\n".join(
        [b["signature"] for b in theorem_blocks]
        + [b.get("elaborated_type") or "" for b in theorem_blocks]
        + [d["code"] for d in opened]
    )
    ref_consts = set(compiled_graph.keys()) if compiled_graph else set()
    matched_assumptions = ctx.match_assumptions(primary_mod, combined_code, ref_consts)

    thm_names = {b["name"] for b in theorem_blocks} | set(entry["theorems"])
    sec_premise_hits: list[dict] = []
    for name, info in sorted(ctx.security_premises.items()):
        if not isinstance(info, dict):
            continue
        if name in thm_names:
            sec_premise_hits.append({"declaration": name, "match": "theorem", **info})
        elif mod_file and info.get("module") == mod_file:
            sec_premise_hits.append({"declaration": name, "match": "module", **info})

    red_witness_hits: list[dict] = []
    for name, info in sorted(ctx.reduction_witnesses.items()):
        if not isinstance(info, dict):
            continue
        short = name.rsplit(".", 1)[-1]
        if (mod_file and info.get("module") == mod_file) or (
            name in ref_consts or (len(short) >= 6 and re.search(rf"\b{re.escape(short)}\b", combined_code))
        ):
            red_witness_hits.append({"declaration": name, **info})

    hardness_headline_hits = [
        {"declaration": n, "reason": why}
        for n, why in sorted(ctx.hardness_baseline.get("headlines", {}).items())
        if n in thm_names
    ]

    involved_files = list(dict.fromkeys([f for f in [mod_file, *(d["file"] for d in opened)] if f]))
    proj_chain_hits = [
        {"file": f, "count": ctx.projection_chains[f]}
        for f in involved_files
        if f in ctx.projection_chains
    ]

    tests = ctx.test_witnesses_for(primary_mod, [b["name"] for b in theorem_blocks])
    direct_importers, transitive_reach = ctx.module_reach(primary_mod)

    # Compute explicit risk flags.
    review_status = entry.get("review_status") or entry.get("source_review") or "recorded"
    risk_flags: list[dict] = []
    if review_status != "human_reviewed":
        risk_flags.append({
            "severity": "info",
            "code": "no_human_review",
            "message": f"0 human reviews recorded (current tier: `{review_status}`; agent review is not human review).",
        })
    for a in matched_assumptions:
        if a["status"] == "novel":
            risk_flags.append({
                "severity": "high",
                "code": "novel_assumption",
                "message": f"References `novel` assumption `{a['name']}` — must not back a cited headline (`policy/statements.md`).",
            })
        if a["status_pending"]:
            risk_flags.append({
                "severity": "high",
                "code": "pending_assumption_status",
                "message": f"Assumption `{a['name']}` is marked `status pending` in `assumptions.md`.",
            })
        if not a["locator_verified"]:
            risk_flags.append({
                "severity": "high",
                "code": "unverified_assumption_locator",
                "message": f"Assumption `{a['name']}` has `locator not verified` in `assumptions.md`.",
            })
    for hit in hardness_headline_hits:
        risk_flags.append({
            "severity": "high",
            "code": "hardness_headline_baseline",
            "message": f"`{hit['declaration']}` is in `hardness_assumptions_baseline.json`: {hit['reason']}",
        })
    for hit in sec_premise_hits:
        sev = "high" if hit["match"] == "theorem" else "medium"
        prems = ", ".join(f"`{p}`" for p in hit.get("premises", []))
        risk_flags.append({
            "severity": sev,
            "code": "security_premise_baseline",
            "message": f"Security-premise advisory hit ({hit['match']}): `{hit['declaration']}` premises {prems or '(listed)'}.",
        })
    for hit in red_witness_hits:
        if hit.get("kind") == "gap":
            risk_flags.append({
                "severity": "high",
                "code": "reduction_witness_gap",
                "message": f"Uncertified reduction witness (`kind=gap`) in module: `{hit['declaration']}`.",
            })
    for sc in source_claims:
        if sc["source_theorem"] is None:
            risk_flags.append({
                "severity": "medium",
                "code": "unverified_source_theorem",
                "message": f"`[{sc['bib_key']}]` source theorem name/number is `unverified`.",
            })
        if sc["locator"] is None:
            risk_flags.append({
                "severity": "medium",
                "code": "unverified_locator",
                "message": f"`[{sc['bib_key']}]` section/page locator is `unverified`.",
            })
        if sc["frontier_preprint"]:
            risk_flags.append({
                "severity": "medium",
                "code": "frontier_preprint",
                "message": f"Cites recent/frontier work `[{sc['bib_key']}]` ({sc['year'] or 'recent'}) — check definitions and edge conditions carefully.",
            })
        if "WARNING:" in sc["edition_note"]:
            risk_flags.append({
                "severity": "medium",
                "code": "uninspected_source",
                "message": f"`[{sc['bib_key']}]`: {sc['edition_note']}",
            })
    if proj_chain_hits and proj_chain_hits[0]["file"] == mod_file:
        risk_flags.append({
            "severity": "info",
            "code": "projection_chains",
            "message": f"Defining module has {proj_chain_hits[0]['count']} legacy positional projection chain(s) in `projection_chains_baseline.json`.",
        })
    if not tests:
        risk_flags.append({
            "severity": "info",
            "code": "no_direct_test_import",
            "message": f"No file under `CslibFrontierTests/` directly imports `{primary_mod}` — consider checking non-vacuity on boundary instances.",
        })

    human_count = 1 if review_status == "human_reviewed" else 0
    return {
        "schema_version": 1,
        "registry_mode": registry_mode,
        "compiled_checked": compiled,
        "id": entry["id"],
        "title": entry["title"],
        "area": entry["area"],
        "canonical_topic": entry["canonical_topic"],
        "topic": entry["topic"],
        "original": bool(entry.get("original", False)),
        "review": {
            "status": review_status,
            "source_review": entry.get("source_review", "recorded"),
            "human_reviews": human_count,
            "human_verified": review_status == "human_reviewed",
            "label": _human_review_banner(review_status, len(entry["theorems"])),
            "note": entry.get("review_note", ""),
        },
        "location": {
            "module": primary_mod or None,
            "module_file": mod_file or None,
            "module_line": theorem_blocks[0]["start_line"] if theorem_blocks else None,
            "registry_file": entry.get("registry_file"),
            "registry_line": entry.get("registry_line"),
            "direct_importers": direct_importers,
            "downstream_reach": transitive_reach,
        },
        "sources": source_claims,
        "textbook_audits": textbook_matches,
        "theorems": theorem_blocks,
        "corollaries": corollary_blocks,
        "opened_definitions": opened,
        "omitted_definitions": omitted,
        "definition_depth": depth,
        "assurance": {
            "risk_flags": risk_flags,
            "assumptions": matched_assumptions,
            "security_premises_baseline": sec_premise_hits,
            "reduction_witnesses_baseline": red_witness_hits,
            "hardness_headlines_baseline": hardness_headline_hits,
            "projection_chains_baseline": proj_chain_hits,
            "test_witnesses": tests,
            "scope": entry["scope"],
            "locators_verified": bool(entry.get("locators_verified", False)),
        },
    }


def _human_review_banner(review_status: str, theorem_count: int) -> str:
    if review_status == "human_reviewed":
        return f"human_reviewed ({theorem_count}/{theorem_count} theorem(s) human source-verified)"
    detail = {
        "recorded": "citation recorded from repo docs; not independently checked against primary source",
        "agent_reviewed": "non-author agent source check recorded; agent review is NOT human review",
        "external_agent_reviewed": "outside-fleet agent source check recorded; agent review is NOT human review",
    }.get(review_status, review_status)
    return f"{review_status} — 0/{theorem_count} human-reviewed ({detail})"


def rank_audit_queue(
    entries: list[dict],
    ctx: AssuranceContext,
    *,
    top: int = 15,
    area: str | None = None,
    topic: str | None = None,
    only_unverified_locators: bool = False,
    only_preprints: bool = False,
) -> list[dict]:
    """Rank highest-impact headlines not yet verified by a human mathematician."""
    # Pre-index assumptions by stem/short_name and baselines by module for O(N) ranking.
    sec_by_thm = set(ctx.security_premises.keys())
    sec_by_mod = {
        v["module"] for v in ctx.security_premises.values() if isinstance(v, dict) and "module" in v
    }
    gap_by_mod = {
        v["module"]
        for v in ctx.reduction_witnesses.values()
        if isinstance(v, dict) and v.get("kind") == "gap" and "module" in v
    }
    novel_assumptions = [a for a in ctx.assumptions if a["status"] == "novel" or a["status_pending"]]
    unver_assumptions = [a for a in ctx.assumptions if not a["locator_verified"]]

    ranked: list[dict] = []
    for entry in entries:
        status = entry.get("review_status") or entry.get("source_review") or "recorded"
        if status == "human_reviewed":
            continue
        if area and entry["area"].lower() != area.lower():
            continue
        if topic and topic.lower() not in (entry["canonical_topic"].lower(), entry["topic"].lower()):
            continue
        if only_unverified_locators and entry.get("locators_verified", False):
            continue

        bibs = [ctx.bib.get(s["bib_key"]) for s in entry.get("sources", [])]
        preprint_keys = [
            s["bib_key"]
            for s, b in zip(entry.get("sources", []), bibs)
            if b is not None and b.is_frontier_preprint()
        ]
        recent_2025 = [
            s["bib_key"]
            for s, b in zip(entry.get("sources", []), bibs)
            if b is not None and b.year == 2025 and s["bib_key"] not in preprint_keys
        ]
        if only_preprints and not preprint_keys:
            continue

        score = 0
        reasons: list[str] = []
        mod = ctx.resolve_entry_module(entry)
        mod_file = mod.replace(".", "/") + ".lean" if mod else ""

        direct, reach = ctx.module_reach(mod)
        if reach > 0:
            pts = min(35, round(7.5 * math.log2(1 + reach))) + (8 if reach >= 25 else 0)
            score += pts
            reasons.append(f"downstream reach={reach} module(s) ({direct} direct)")

        # Crypto assumption & advisory-baseline risk signals (token-matched on masked Lean code).
        is_crypto = entry["area"] == "cryptography" or ".Crypto." in mod
        if is_crypto and mod_file:
            tokens, tails, atoms = ctx._module_tokens(mod_file)
            hit_novel = [
                a["short_name"]
                for a in novel_assumptions
                if ctx._assumption_row_matches(a, tokens, tails, atoms, set(), True)
            ]
            if hit_novel:
                score += 38
                reasons.append(f"novel/pending assumption in module ({', '.join(hit_novel[:2])})")
            hit_unver = [
                a["short_name"]
                for a in unver_assumptions
                if ctx._assumption_row_matches(a, tokens, tails, atoms, set(), True)
            ]
            if hit_unver:
                score += 24
                reasons.append(f"unverified assumption locator ({', '.join(hit_unver[:2])})")
        if any(t in sec_by_thm for t in entry["theorems"]):
            score += 30
            reasons.append("theorem in security_premises_baseline")
        elif mod_file in sec_by_mod:
            score += 10
            reasons.append("module in security_premises_baseline")
        if mod_file in gap_by_mod:
            score += 25
            reasons.append("uncertified reduction gap in module")

        # Frontier 2026 preprints & unverified locators.
        if preprint_keys:
            score += 24
            reasons.append(f"2026 frontier preprint ({', '.join(preprint_keys[:2])})")
        elif recent_2025:
            score += 10
            reasons.append(f"2025 source ({', '.join(recent_2025[:2])})")

        missing_thm = any(s.get("source_theorem") is None for s in entry.get("sources", []))
        missing_loc = any(s.get("locator") is None for s in entry.get("sources", []))
        if missing_thm:
            score += 14
            reasons.append("source theorem `unverified`")
        if missing_loc:
            score += 10
            reasons.append("page/section locator `unverified`")

        # Uninspected source in manual/sources.md.
        uninspected = []
        for s, b in zip(entry.get("sources", []), bibs):
            sn = ctx.sources.lookup(s["bib_key"], b)
            if sn and ("not inspected" in sn.text.lower() or "bibliographic metadata only" in sn.text.lower()):
                uninspected.append(s["bib_key"])
        if uninspected:
            score += 12
            reasons.append(f"primary PDF not yet inspected ({', '.join(uninspected[:2])})")

        # Review tier urgency (0 human reviews on all; `recorded` has not had outside-fleet check).
        if status == "recorded":
            score += 12
            reasons.append("tier=recorded (no independent source check)")
        elif status == "agent_reviewed":
            score += 5
            reasons.append("tier=agent_reviewed (0 human reviews)")
        else:
            reasons.append("tier=external_agent_reviewed (0 human reviews)")

        if len(entry["theorems"]) >= 3:
            score += 4

        ranked.append({
            "id": entry["id"],
            "title": entry["title"],
            "area": entry["area"],
            "canonical_topic": entry["canonical_topic"],
            "module": mod or None,
            "registry_file": entry.get("registry_file"),
            "registry_line": entry.get("registry_line"),
            "review_status": status,
            "original": bool(entry.get("original", False)),
            "locators_verified": bool(entry.get("locators_verified", False)),
            "downstream_reach": reach,
            "direct_importers": direct,
            "priority_score": score,
            "reasons": reasons,
            "command": f"python3 scripts/audit_packet.py --id {entry['id']}",
        })

    ranked.sort(key=lambda r: (-r["priority_score"], -r["downstream_reach"], r["id"]))
    for idx, row in enumerate(ranked[:top], 1):
        row["rank"] = idx
    return ranked[:top]


# ---------------------------------------------------------------------------
# Markdown formatters
# ---------------------------------------------------------------------------


def _repo_link(file: str, start: int | None = None, end: int | None = None) -> str:
    anchor = ""
    if start is not None:
        anchor = f"#L{start}-L{end}" if (end is not None and end > start) else f"#L{start}"
    label = f"{file}{anchor}"
    return f"[`{label}`]({REPOSITORY}{file}{anchor})"


def render_packet_markdown(packet: dict) -> str:
    loc = packet["location"]
    rev = packet["review"]
    assure = packet["assurance"]
    lines: list[str] = [
        f"# Source-Audit Packet: {packet['title']}",
        "",
        f"- **Result ID:** `{packet['id']}`"
        + (" · **Original library result** (`original := true`)" if packet["original"] else ""),
        f"- **Area / Topic:** {packet['area']} → {packet['canonical_topic']}"
        + (f" *(authored: `{packet['topic']}`)*" if packet["topic"] != packet["canonical_topic"] else ""),
        f"- **Review status:** **{rev['label']}**",
    ]
    if rev["note"]:
        lines.append(f"- **Recorded review note:** {rev['note']}")
    if loc["module_file"]:
        lines.append(
            f"- **Defining module:** `{loc['module']}` ({_repo_link(loc['module_file'], loc['module_line'])})"
        )
    if loc["registry_file"]:
        lines.append(
            f"- **Registry entry:** {_repo_link(loc['registry_file'], loc['registry_line'])}"
        )
    lines.append(
        f"- **Downstream library impact:** {loc['direct_importers']} direct importer(s), "
        f"{loc['downstream_reach']} transitive library module(s)"
    )
    if packet["registry_mode"] != "compiled":
        lines.append(
            "- **Packet mode:** pure-source fallback (`CslibFrontierResults` build not queried; "
            "pass `--compiled` after building to attach elaborated types)"
        )
    elif packet["compiled_checked"]:
        lines.append("- **Packet mode:** compiled `.olean` types and constant graph verified")

    # Section 2: Source claim block
    lines.extend(["", "## 1. Source Claim & Provenance", ""])
    if not packet["sources"]:
        lines.append(
            "> **Original library result** (`original := true`, no cited external theorem endpoint). "
            "Audit against `policy/statements.md`: confirm the name, docstring, and scope match "
            "the actual hypotheses and conclusion, that the theorem is genuinely reusable, and that "
            "it does not imply an unproved literature endpoint."
        )
    for idx, sc in enumerate(packet["sources"], 1):
        thm_label = f"`{sc['source_theorem']}`" if sc["source_theorem"] else "**`UNVERIFIED`**"
        loc_label = f"`{sc['locator']}`" if sc["locator"] else "**`UNVERIFIED`**"
        bib_ref = (
            _repo_link(sc["bib_file"], sc["bib_start_line"], sc["bib_end_line"])
            if sc["bib_file"]
            else "`references.bib` (NOT FOUND)"
        )
        lines.extend([
            f"### Source {idx}: `[{sc['bib_key']}]` ({bib_ref})",
            "",
            f"- **Claimed source theorem:** {thm_label}",
            f"- **Claimed section / page locator:** {loc_label}",
            f"- **Edition & version pinning:** {sc['edition_note']}",
        ])
        if sc["links"]:
            formatted_links = ", ".join(f"{k.upper()}: {url}" for k, url in sc["links"].items())
            lines.append(f"- **Direct links:** {formatted_links}")
        if sc["bibtex"]:
            lines.extend(["", "```bibtex", sc["bibtex"], "```"])
        sn = sc["sources_md"]
        if sn:
            lines.extend([
                "",
                f"**Provenance note in `manual/sources.md`** "
                f"({_repo_link(sn['file'], sn['start_line'], sn['end_line'])}):",
                "",
                *(f"> {ln}" if ln else ">" for ln in sn["text"].splitlines()),
            ])
        lines.append("")

    if packet["textbook_audits"]:
        lines.extend(["### Matching Textbook-Audit Rows (`results/*.md`)", ""])
        for row in packet["textbook_audits"]:
            lines.append(
                f"- **{row['book']} — {row['item']}** ({_repo_link(row['file'], row['line'])}): "
                f"**{row['status']}** — {row['excerpt']}"
            )
        lines.append("")

    # Section 3: Lean statement block
    lines.extend(["## 2. Lean Statement & Hypothesis Classification", ""])
    for blk in [*packet["theorems"], *packet["corollaries"]]:
        prefix = "Corollary: " if blk["role"] == "corollary" else "Theorem: "
        loc_str = (
            f" ({_repo_link(blk['file'], blk['start_line'], blk['end_line'])})"
            if blk["file"]
            else ""
        )
        lines.extend([f"### {prefix}`{blk['name']}`{loc_str}", ""])
        if blk.get("active_section_variables"):
            lines.append(
                "**Active enclosing `variable` binders:** "
                + " ".join(f"`{v}`" for v in blk["active_section_variables"])
            )
            lines.append("")
        if blk["docstring"]:
            lines.extend([
                "**Docstring:**",
                "",
                *(f"> {ln}" if ln else ">" for ln in blk["docstring"].splitlines()),
                "",
            ])
        else:
            lines.extend(["**Docstring:** *(none directly attached)*", ""])
        lines.extend(["**Source signature:**", "", "```lean", blk["signature"], "```", ""])
        if blk.get("elaborated_type"):
            lines.extend([
                "**Elaborated type (`.olean`):**",
                "",
                "```lean",
                blk["elaborated_type"],
                "```",
                "",
            ])
        if blk["hypotheses"]:
            lines.extend([
                "**Hypotheses for `AGENTS.md` (i)/(ii)/(iii)/(iv) audit:**",
                "*(i) source-named assumption · (ii) admitted adversary/input class · "
                "(iii) generic component property from source · (iv) anything else = **blocks approval***",
                "",
                "| # | Binder / Premise | Origin | Audit hint | Class |",
                "|---:|---|---|---|---|",
            ])
            for h_idx, hyp in enumerate(blk["hypotheses"], 1):
                cell = hyp["binder"].replace("|", "\\|")
                if len(cell) > 120:
                    cell = cell[:117] + "…"
                lines.append(
                    f"| {h_idx} | `{cell}` | {hyp['source']} | {hyp['role_hint']} | `[ ]` (i)/(ii)/(iii)/(iv) |"
                )
            lines.append("")
        if blk["conclusion"]:
            conc = blk["conclusion"]
            lines.extend([f"**Conclusion:** `{conc}`", ""])

    # Section 4: Opened definitions block
    lines.extend([
        f"## 3. Opened Library Definitions (`--depth {packet['definition_depth']}`)",
        "",
    ])
    if not packet["opened_definitions"]:
        lines.append(
            "*No custom `CslibFrontier/` definitions were resolved from the statement at this depth "
            "(statement uses core/Mathlib/upstream CSLib vocabulary, or run with `--compiled` to "
            "follow notation elaborations).*"
        )
        lines.append("")
    else:
        for d in packet["opened_definitions"]:
            tag_str = ", ".join(d["tags"])
            lines.extend([
                f"### [depth {d['depth']}] `{d['name']}` ({tag_str}) — "
                f"{_repo_link(d['file'], d['start_line'], d['end_line'])}",
                "",
            ])
            if d.get("docstring"):
                short_doc = " ".join(d["docstring"].split())
                if len(short_doc) > 360:
                    short_doc = short_doc[:357] + "…"
                lines.extend([f"> {short_doc}", ""])
            lines.extend(["```lean", d["code"], "```", ""])
        if packet["omitted_definitions"]:
            lines.append(
                f"*Additional resolved definitions omitted by `--max-defs` "
                f"({len(packet['omitted_definitions'])}):* "
                + ", ".join(
                    f"`{o['name']}` ({_repo_link(o['file'], o['start_line'])})"
                    for o in packet["omitted_definitions"][:15]
                )
            )
            lines.append("")

    # Section 5: Assurance & risk flags
    lines.extend(["## 4. Assurance, Assumptions & Risk Flags", ""])
    lines.extend(["### Authored `scope` Note", "", f"> {assure['scope']}", ""])

    lines.extend(["### Risk Flags", ""])
    sev_badge = {"high": "[HIGH]", "medium": "[MEDIUM]", "info": "[INFO]"}
    for flag in assure["risk_flags"]:
        lines.append(f"- **{sev_badge.get(flag['severity'], '[FLAG]')}** {flag['message']}")
    lines.append("")

    if assure["assumptions"]:
        lines.extend(["### Matched Hardness / Security Assumptions (`assumptions.md`)", ""])
        for a in assure["assumptions"]:
            loc_flag = "" if a["locator_verified"] else " — **LOCATOR NOT VERIFIED**"
            nonvac = ", ".join(_repo_link(f) for f in a["nonvacuity_files"]) or "none linked"
            if a["nonvacuity_tests"]:
                nonvac += " (" + ", ".join(f"`{t}`" for t in a["nonvacuity_tests"]) + ")"
            lines.extend([
                f"- **`{a['name']}`** — status: **`{a['status']}`**{loc_flag} "
                f"({_repo_link('manual/programs-crypto-and-probability/assumptions.md', a['line'])})",
                f"  - Source definition: {a['source_definition']}",
                f"  - Deviations / relation: {a['deviations']}",
                f"  - Non-vacuity witness: {nonvac}",
            ])
            for bn in a.get("baseline_notes", []):
                lines.append(f"  - Baseline note: {bn}")
        lines.append("")

    has_baseline_hits = any([
        assure["security_premises_baseline"],
        assure["reduction_witnesses_baseline"],
        assure["hardness_headlines_baseline"],
        assure["projection_chains_baseline"],
    ])
    lines.extend(["### Advisory Baseline Hits", ""])
    if not has_baseline_hits:
        lines.append(
            "- None in `security_premises_baseline.json`, `reduction_witnesses_baseline.json`, "
            "`hardness_assumptions_baseline.json`, or `projection_chains_baseline.json`."
        )
    else:
        for h in assure["security_premises_baseline"]:
            lines.append(
                f"- `security_premises_baseline.json` ({h['match']}): `{h['declaration']}` — "
                f"premises `{h.get('premises', [])}`"
            )
        for h in assure["reduction_witnesses_baseline"]:
            lines.append(
                f"- `reduction_witnesses_baseline.json`: `{h['declaration']}` "
                f"(`kind={h.get('kind')}`, `{h.get('module', '')}`)"
            )
        for h in assure["hardness_headlines_baseline"]:
            lines.append(f"- `hardness_assumptions_baseline.json`: `{h['declaration']}` — {h['reason']}")
        for h in assure["projection_chains_baseline"]:
            lines.append(f"- `projection_chains_baseline.json`: `{h['file']}` ({h['count']} chain(s))")
    lines.append("")

    lines.extend(["### Nearby `CslibFrontierTests/` Witnesses", ""])
    if not assure["test_witnesses"]:
        lines.append("- No test file directly importing the defining module was found.")
    else:
        for tw in assure["test_witnesses"]:
            if tw["mentions"]:
                refs = ", ".join(
                    f"`{m['theorem']}` at L{m['line']}" for m in tw["mentions"]
                )
                lines.append(f"- {_repo_link(tw['file'])} (mentions {refs})")
            else:
                lines.append(f"- {_repo_link(tw['file'])} (imports module)")
    lines.append("")

    # Section 6: Ready-to-paste verification checklist
    reg_target = loc["registry_file"] or "CslibFrontierResults/Entries/<Topic>.lean"
    reg_anchor = f" (line {loc['registry_line']})" if loc["registry_line"] else ""
    lines.extend([
        "## 5. Verification Checklist (Paste into PR / Audit Record)",
        "",
        "```markdown",
        f"### Source audit for `{packet['id']}` ({packet['title']})",
        "- Reviewer: <human name | agent session ID> (human review: yes / NO — never mark yes for an agent)",
        "- Commit audited: <git SHA>",
        "- Pinned source inspected: <edition / DOI / arXiv vN / PDF SHA-256>",
        "- [ ] Exact theorem identifier and section/page locator verified firsthand in the source",
        "- [ ] Every hypothesis classified under AGENTS.md (i)/(ii)/(iii)/(iv); zero (iv) stand-in premises",
        "- [ ] Non-vacuity checked: hypotheses hold together on a genuine instance; conclusion non-trivial",
        "- [ ] Six-point mathematical check (policy/statements.md):",
        "  1. Adversary / machine / input class and resource bound: <notes or N/A>",
        "  2. Randomness / instance sampling (real scheme samplers vs ideal law): <notes or N/A>",
        "  3. Object proved secure/optimal equals object proved correct: <notes or N/A>",
        "  4. Quantifier order and parameters match source (no post-adversary ∃): <notes>",
        "  5. Assumptions match or are implied by source's (instances verified): <notes or N/A>",
        "  6. Accepted formal-setting deviations stated in docstring and scope: <notes or none>",
        "```",
        "",
        f"To record a completed review in `{reg_target}`{reg_anchor}, add to `register_result \"{packet['id']}\"` "
        "(use `.humanReviewed` **only** for a human reviewer; use `.externalAgentReviewed` or "
        "`.agentReviewed` for agent checks):",
        "",
        "```lean",
        "  review := .humanReviewed -- or .externalAgentReviewed / .agentReviewed",
        '  reviewNote := "<Name>, <YYYY-MM-DD>, verified against <edition/arXiv vN/SHA-256>: <link>"',
        "```",
    ])
    return "\n".join(lines)


def render_queue_markdown(queue: list[dict], total_entries: int, human_reviewed: int) -> str:
    lines = [
        "# Human Source-Audit Priority Queue",
        "",
        f"Registered headlines: **{total_entries}** total · **{human_reviewed}** human-reviewed · "
        f"**{total_entries - human_reviewed}** awaiting human source verification "
        "*(agent review is never counted as human review)*.",
        "",
        "Ranked by downstream module reach, assumption/security risk flags, 2026 frontier preprints, "
        "unverified locators, and current review tier.",
        "",
        "| Rank | Score | Result ID | Area / Topic | Review | Reach | Priority signals |",
        "|---:|---:|---|---|---|---:|---|",
    ]
    for row in queue:
        signals = "; ".join(row["reasons"])
        lines.append(
            f"| {row['rank']} | {row['priority_score']} | `{row['id']}` — {row['title']} | "
            f"{row['area']} / {row['canonical_topic']} | `{row['review_status']}` | "
            f"{row['downstream_reach']} | {signals} |"
        )
    if queue:
        lines.extend([
            "",
            "Generate a full 10-minute packet for the top entry:",
            "",
            "```bash",
            queue[0]["command"],
            "```",
        ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Entry lookup & CLI
# ---------------------------------------------------------------------------


def select_entries(
    entries: list[dict],
    *,
    result_id: str | None = None,
    theorem: str | None = None,
    module: str | None = None,
    module_cache: dict[str, ParsedModule | None] | None = None,
    root: Path = ROOT,
) -> list[dict]:
    if result_id is not None:
        hits = [e for e in entries if e["id"] == result_id]
        if not hits:
            close = [e["id"] for e in entries if result_id.lower() in e["id"]][:5]
            hint = f" (similar: {', '.join(close)})" if close else ""
            raise ValueError(f"Unknown result id {result_id!r}{hint}")
        return hits

    if theorem is not None:
        exact: list[dict] = []
        suffix: list[dict] = []
        for entry in entries:
            names = [*entry["theorems"], *(entry.get("corollaries") or [])]
            if theorem in names:
                exact.append(entry)
            elif any(n.endswith("." + theorem) or theorem.endswith("." + n) for n in names):
                suffix.append(entry)
        hits = exact or suffix
        if not hits:
            raise ValueError(f"No registered result matches theorem {theorem!r}")
        return hits

    if module is not None:
        norm = module.removesuffix(".lean").replace("/", ".")
        if not norm.startswith("CslibFrontier."):
            norm = "CslibFrontier." + norm
        cache = module_cache if module_cache is not None else {}
        hits: list[dict] = []
        for entry in entries:
            if entry.get("module") == norm:
                # In compiled mode `module` is exact; in source_fallback mode confirm ownership.
                if "candidate_modules" not in entry or find_theorem_decl(
                    entry["theorems"][0], norm, [], cache, root
                ):
                    hits.append(entry)
            elif not entry.get("module") and norm in (entry.get("candidate_modules") or []):
                if find_theorem_decl(entry["theorems"][0], norm, [], cache, root):
                    entry = dict(entry, module=norm)
                    hits.append(entry)
        if not hits:
            raise ValueError(f"No registered results found for module {norm!r}")
        return hits

    raise ValueError("Specify one of --id, --theorem, --module, or --queue")


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--id", dest="result_id", help="registered result slug (e.g. fglss-...)")
    target.add_argument("--theorem", help="full or short Lean theorem identifier")
    target.add_argument("--module", help="defining Lean module name or relative file path")
    target.add_argument(
        "--queue",
        action="store_true",
        help="rank highest-impact headlines awaiting human source verification",
    )
    parser.add_argument(
        "--top", type=int, default=15, help="number of entries to list with --queue (default: 15)"
    )
    parser.add_argument(
        "--emit-packets",
        action="store_true",
        help="with --queue, render full audit packets for the top entries instead of the summary table",
    )
    parser.add_argument("--area", help="filter --queue to one top-level area")
    parser.add_argument("--topic", help="filter --queue to one canonical or authored topic")
    parser.add_argument(
        "--only-unverified-locators",
        action="store_true",
        help="filter --queue to entries with unverified theorem/locator fields",
    )
    parser.add_argument(
        "--only-preprints",
        action="store_true",
        help="filter --queue to entries citing 2026 frontier preprints",
    )
    parser.add_argument(
        "--depth",
        type=int,
        default=2,
        help="recursion depth for opening referenced CslibFrontier definitions (default: 2)",
    )
    parser.add_argument(
        "--max-defs",
        type=int,
        default=25,
        help="maximum number of opened definitions to inline per packet (default: 25)",
    )
    parser.add_argument(
        "--compiled",
        action="store_true",
        help="require current Lake outputs and attach elaborated .olean types and constant edges",
    )
    parser.add_argument(
        "--from-source",
        action="store_true",
        help="read registry entries from source files without invoking Lake",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    parser.add_argument("-o", "--output", type=Path, help="write output to FILE instead of stdout")
    args = parser.parse_args(argv)

    if args.compiled and args.from_source:
        parser.error("--compiled and --from-source are mutually exclusive")
    if args.top < 1:
        parser.error("--top must be at least 1")
    if args.depth < 0:
        parser.error("--depth must be non-negative")

    try:
        entries, mode = load_registry_entries(
            root, require_compiled=args.compiled, prefer_source=args.from_source
        )
        ctx = AssuranceContext(root)
        module_cache: dict[str, ParsedModule | None] = {}

        if args.queue and not args.emit_packets:
            human_count = sum(1 for e in entries if e.get("review_status") == "human_reviewed")
            queue = rank_audit_queue(
                entries,
                ctx,
                top=args.top,
                area=args.area,
                topic=args.topic,
                only_unverified_locators=args.only_unverified_locators,
                only_preprints=args.only_preprints,
            )
            if args.json:
                rendered = json.dumps(
                    {
                        "schema_version": 1,
                        "registry_mode": mode,
                        "total_results": len(entries),
                        "human_reviewed": human_count,
                        "queue": queue,
                    },
                    indent=2,
                    ensure_ascii=False,
                )
            else:
                rendered = render_queue_markdown(queue, len(entries), human_count)
        else:
            if args.queue:
                queue = rank_audit_queue(
                    entries,
                    ctx,
                    top=args.top,
                    area=args.area,
                    topic=args.topic,
                    only_unverified_locators=args.only_unverified_locators,
                    only_preprints=args.only_preprints,
                )
                by_id = {e["id"]: e for e in entries}
                chosen = [by_id[row["id"]] for row in queue]
            else:
                chosen = select_entries(
                    entries,
                    result_id=args.result_id,
                    theorem=args.theorem,
                    module=args.module,
                    module_cache=module_cache,
                    root=root,
                )
            packets = [
                build_packet(
                    entry,
                    ctx,
                    module_cache,
                    depth=args.depth,
                    max_defs=args.max_defs,
                    compiled=args.compiled,
                    registry_mode=mode,
                )
                for entry in chosen
            ]
            if args.json:
                payload = (
                    packets[0]
                    if (args.result_id is not None and len(packets) == 1)
                    else {"schema_version": 1, "packets": packets}
                )
                rendered = json.dumps(payload, indent=2, ensure_ascii=False)
            else:
                rendered = "\n\n---\n\n".join(render_packet_markdown(p) for p in packets)

        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered + "\n", encoding="utf-8")
        else:
            print(rendered)
    except subprocess.CalledProcessError as error:
        parser.exit(
            1,
            "Compiled inspection failed; build CslibFrontierResults and the target module first.\n"
            + (error.stderr or str(error)),
        )
    except (ValueError, OSError) as error:
        parser.exit(1, f"Audit packet error: {error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
