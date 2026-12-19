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
    python3 scripts/audit_packet.py --meaning-hash [--id <slug>] [--depth N] [--json]
    python3 scripts/audit_packet.py --check-stale [--since REF | --hashes-file PATH] [--id <slug>] [--fail-on-stale] [--json]
    python3 scripts/audit_packet.py --write-hashes PATH [--id <slug>] [--depth N]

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
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
import hashlib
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
import check_hygiene  # noqa: E402
import proof_lengths  # noqa: E402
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
    r"\s+(?P<name>[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*"
    r"(?:\.[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)*)"
    r"(?!\.[A-Za-z_À-ɏͰ-Ͽ]|[A-Za-z0-9_'!?₀-ₜᵢ-ᵪ])"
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
    raw_text: str = ""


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
    return parse_lean_source(module, rel, text)


def parse_lean_source(module: str, rel: str, text: str) -> ParsedModule:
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
                raw_text=raw_chunk,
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
    if re.search(r"\b(?:IsPPT|IsOraclePPT|IsQPT|ComputableInPolyTime|ComputableInO|ComputableInOWithOutput|ComputableInSpace|ComputableInSpaceWithOutput|InClass)\b", btype):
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
    if re.search(r"\b(?:IsPPT|IsOraclePPT|IsQPT|ComputableInPolyTime|ComputableInO|ComputableInOWithOutput|ComputableInSpace|ComputableInSpaceWithOutput)\b", prem):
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
        if re.search(r"\b(?:encProd|encList|encDelimited|encOption|encSum|encSigma)\b", decl.body_preview):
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
# Layout-preserving meaning-hash computation & commit-based staleness tracking
# ---------------------------------------------------------------------------

MEANING_HASH_SCHEMA_VERSION = 1

# Lean 4 syntax keywords and core `Init` types/connectives excluded from `untracked_deps`.
# Overloaded method/accessor names (`run`, `size`, `map`, `length`, `get`, `set`, `push`, `pop`,
# `append`, `mem`, `val`, `zero`, `one`, `bind`, `pure`, …) and Mathlib/upstream `Cslib.*`
# definitions are deliberately NOT listed here so they are either resolved in the transitive
# closure or honestly reported in `untracked_deps`.
_LEAN_MEANING_PRIMITIVES = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom", "instance", "structure", "class",
    "inductive", "enc_structure", "where", "extends", "deriving", "public", "private",
    "protected", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local", "meta",
    "fun", "let", "letI", "have", "haveI", "in", "do", "if", "then", "else", "match", "with",
    "for", "return", "by", "forall", "exists", "show", "suffices", "calc", "mut", "rec", "at",
    "from", "using", "nomatch", "nofun", "try", "catch", "finally", "unless", "while", "break",
    "continue", "sorry",
    "Type", "Sort", "Prop", "True", "False", "And", "Or", "Not", "Iff", "Eq", "Ne", "HEq",
    "Exists", "Nat", "Int", "Bool", "Unit", "PUnit", "Empty", "PEmpty", "String", "Char",
    "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float", "Option", "Sum", "PSum", "Prod",
    "PProd", "Sigma", "PSigma", "PLift", "ULift", "Subtype", "List", "Array", "ByteArray",
    "Fin", "BitVec", "Id", "StateM", "Except", "IO", "Classical", "Function",
    "Decidable", "DecidableEq", "DecidablePred", "DecidableRel",
    "Inhabited", "Nonempty", "Subsingleton", "BEq", "Hashable", "Ord", "Repr",
    "ToString", "LE", "LT", "GE", "GT", "Add", "Sub", "Mul", "Div", "Mod", "HPow", "HAdd",
    "HSub", "HMul", "HDiv", "HMod", "HAppend", "GetElem", "Membership", "Functor", "Applicative",
    "Monad", "Pure", "Bind", "OfNat",
})

# Core `Init` structure projections allowed without tracking ONLY when the receiver's declared
# binder type is literally that core type and no in-scope `CslibFrontier`/`Cslib` def matched.
_CORE_INIT_PROJECTIONS: dict[str, frozenset[str]] = {
    "Subtype": frozenset({"val", "property"}),
    "Fin": frozenset({"val", "isLt"}),
    "Prod": frozenset({"fst", "snd"}),
    "PProd": frozenset({"fst", "snd"}),
    "Sigma": frozenset({"fst", "snd"}),
    "PSigma": frozenset({"fst", "snd"}),
}

# Explicitly qualified core `Init` constructors/projections skipped ONLY after Pass 1 finds no
# matching declaration in `CslibFrontier`/`Cslib`.
_CORE_INIT_QUALIFIED: frozenset[tuple[str, str]] = frozenset({
    ("Bool", "true"), ("Bool", "false"),
    ("Option", "some"), ("Option", "none"),
    ("Unit", "unit"), ("PUnit", "unit"),
    ("Prod", "mk"), ("Prod", "fst"), ("Prod", "snd"),
    ("PProd", "mk"), ("PProd", "fst"), ("PProd", "snd"),
    ("Sum", "inl"), ("Sum", "inr"),
    ("PSum", "inl"), ("PSum", "inr"),
    ("Eq", "refl"),
    ("Subtype", "mk"), ("Subtype", "val"), ("Subtype", "property"),
    ("Fin", "mk"), ("Fin", "val"), ("Fin", "isLt"),
    ("Nat", "zero"), ("Nat", "succ"),
    ("List", "nil"), ("List", "cons"),
    ("Id", "run"),
})

_FAST_DECL_NAME_RE = re.compile(
    r"^(?:omit\s+[^\n]*?\bin\s+)?(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|enc_structure)"
    r"\s+([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*"
    r"(?:\.[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)*)"
    r"(?!\.[A-Za-z_À-ɏͰ-Ͽ]|[A-Za-z0-9_'!?₀-ₜᵢ-ᵪ])",
    re.M,
)
_COMMIT_SHA_RE = re.compile(r"\b[0-9a-f]{7,40}\b", re.I)
_EXPLICIT_COMMIT_PREFIX_RE = re.compile(r"\bcommit\s+`?$", re.I)
_SKIP_SHA_PREFIX_RE = re.compile(
    r"(?:pullrequestreview-|issuecomment-|discussion_r|\breview\s+|#|\bpull/|\bissues/|sha-256\s+`?)$",
    re.I,
)
_QUANT_BINDER_RE = re.compile(
    r"(?:∀(?![ᶠ!])|∃(?:!(?!\w))?|⨅|⨆|∑'?|∏'?|⋃₀?|⋂₀?|\b(?:forall|exists)\b)\s+([^,]{1,240}?)(?=,)"
)
_FUN_BINDER_RE = re.compile(
    r"(?:λ|\bfun\b)\s+([^\n=>↦]{1,200}?)(?==>|\u21a6)"
)
_SUBTYPE_BINDER_RE = re.compile(
    r"\{\s*([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)\s*:\s*([^/\}]{1,200}?)\s*//"
)
# Common overloaded short names refused in unowned Pass 2 (outside enclosing/opened namespaces).
# They still resolve via Pass 1 (inside their own/opened namespace) and via owner-scoped dot calls.
_AMBIGUOUS_SHORT_NAMES = frozenset({
    "run", "size", "map", "length", "get", "set", "push", "pop", "append", "mem", "val",
    "zero", "one", "succ", "pred", "head", "tail", "cons", "nil", "some", "none", "fst", "snd",
    "inl", "inr", "id", "comp", "const", "add", "mul", "sub", "div", "mod", "pow", "le", "lt",
    "eq", "ne", "and", "or", "not", "iff", "true", "false", "pure", "bind", "rfl", "mk",
    "property", "ofNat", "toNat", "left", "right", "intro", "elim", "isEmpty", "reverse",
    "range", "take", "drop", "zip", "any", "all", "filter", "foldl", "foldr",
    "step", "init", "cost", "time", "space", "state", "input", "output", "eval",
})
_LET_HAVE_RE = re.compile(
    r"\b(?:let|letI|have|haveI)\s+(?:(?:mut|rec)\s+)?"
    r"([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)(?![A-Za-z0-9_'!?₀-ₜᵢ-ᵪ])"
    r"(?:\s*:(?!=)\s*([^\n:=←]{1,160}?))?(?=\s*(?::=|←))"
)
_FOR_BINDER_RE = re.compile(
    r"\bfor\s+([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)\s+in\b"
)
_DESTRUCT_BINDER_RE = re.compile(
    r"(?:\b(?:let|letI|fun)\s+|λ\s*)⟨([^⟩]+)⟩"
)
_STRUCT_FIELD_RE = re.compile(
    r"^[ \t]+([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)\s*(?:\([^)]*\)\s*|\{[^}]*\}\s*)*:(?!=)([^\n]*)",
    re.M,
)
_STRUCT_CTOR_RE = re.compile(
    r"^[ \t]+([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)\s*::",
    re.M,
)
_IND_CTOR_RE = re.compile(
    r"^[ \t]*\|\s*([A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪ]*)(?![A-Za-z0-9_'!?₀-ₜᵢ-ᵪ])",
    re.M,
)


def _extract_module_imports(text: str) -> tuple[str, ...]:
    """Fast header-only import scanner matching `parse_lean_source` without full parsing."""
    out: list[str] = []
    size = len(text)
    i = 0

    def next_token() -> str | None:
        nonlocal i
        while i < size:
            ch = text[i]
            if ch in " \t\r\n":
                i += 1
            elif text.startswith("--", i):
                nl = text.find("\n", i + 2)
                i = size if nl < 0 else nl + 1
            elif text.startswith("/-", i):
                depth = 1
                i += 2
                while i < size and depth > 0:
                    if text.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif text.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            else:
                start = i
                while (
                    i < size
                    and text[i] not in " \t\r\n"
                    and not text.startswith("--", i)
                    and not text.startswith("/-", i)
                ):
                    i += 1
                return text[start:i]
        return None

    while True:
        tok = next_token()
        if tok is None:
            break
        if tok in {"module", "prelude"}:
            continue
        if tok == "public":
            tok = next_token()
        if tok == "meta":
            tok = next_token()
        if tok == "import":
            mod = next_token()
            if mod == "all":
                mod = next_token()
            if mod is not None and re.fullmatch(r"[A-Za-z0-9_.']+", mod):
                out.append(mod)
                continue
        break
    return tuple(dict.fromkeys(out))


def _fast_decl_short_names(text: str) -> frozenset[str]:
    return frozenset(m.rsplit(".", 1)[-1] for m in _FAST_DECL_NAME_RE.findall(text))


def _mask_comments_and_strings_tolerant(text: str) -> str:
    try:
        return _strip_comments_and_strings(text)
    except ValueError:
        return text


def normalize_lean_meaning(source: str) -> str:
    """Strip comments and docstrings while preserving line breaks and significant indentation.

    Strips `-- ...` line comments, nested `/- ... -/` block comments, and `/-- ... -/` /
    `/-! ... -/` docstrings without modifying string, raw-string, or character literals (including
    blank lines, trailing spaces, and indentation inside multi-line string literals).
    Preserves line breaks and significant leading indentation (so layout-sensitive Lean constructs
    such as nested `do` blocks produce distinct normalized output and hashes when indentation
    changes), trims trailing horizontal whitespace only outside literals, drops blank /
    comment-only code lines, and normalizes common leading indentation across code lines.
    """
    text = source.replace("\r\n", "\n").replace("\r", "\n")
    # Each line is `(starts_in_literal, [(is_literal, text_chunk), ...])`.
    lines: list[tuple[bool, list[tuple[bool, str]]]] = [(False, [])]
    size = len(text)
    i = 0

    def emit(chunk: str, is_literal: bool = False) -> None:
        if not chunk:
            return
        if "\n" not in chunk:
            lines[-1][1].append((is_literal, chunk))
            return
        parts = chunk.split("\n")
        if parts[0]:
            lines[-1][1].append((is_literal, parts[0]))
        for part in parts[1:]:
            lines.append((is_literal, [(is_literal, part)] if part else []))

    def cur_line_has_code() -> bool:
        return any(is_lit or seg.strip(" \t") for is_lit, seg in lines[-1][1])

    def cur_line_prev_char() -> str:
        for _, seg in reversed(lines[-1][1]):
            if seg:
                return seg[-1]
        return ""

    while i < size:
        match = check_hygiene.NORMAL_SPECIAL.search(text, i)
        if not match:
            emit(text[i:], False)
            break
        j = match.start()
        if j > i:
            emit(text[i:j], False)
        tok = match[0]
        if tok == "--":
            nl = text.find("\n", j)
            i = size if nl < 0 else nl
        elif tok == "/-":
            depth = 1
            k = j + 2
            while k < size and depth > 0:
                cm = check_hygiene.COMMENT_SPECIAL.search(text, k)
                if not cm:
                    k = size
                    break
                depth += 1 if cm[0] == "/-" else -1
                k = cm.end()
            comment = text[j:k]
            if "\n" in comment:
                emit("\n" * comment.count("\n"), False)
                tail_len = len(comment) - comment.rfind("\n") - 1
                if tail_len:
                    emit(" " * tail_len, False)
            elif cur_line_has_code():
                rest_nl = text.find("\n", k)
                rest_line = text[k : size if rest_nl < 0 else rest_nl]
                if rest_line.strip():
                    prev_char = cur_line_prev_char()
                    left_is_space = prev_char in " \t"
                    right_is_space = k < size and text[k] in " \t"
                    if left_is_space and right_is_space:
                        k += 1
                    elif not left_is_space and not right_is_space:
                        emit(" ", False)
            else:
                rest_nl = text.find("\n", k)
                rest_line = text[k : size if rest_nl < 0 else rest_nl]
                if rest_line.strip():
                    emit(" " * len(comment), False)
            i = k
        elif tok == "'":
            literal = check_hygiene.CHAR_LITERAL.match(text, j)
            if literal:
                emit(text[j : literal.end()], True)
                i = literal.end()
            else:
                emit("'", False)
                i = j + 1
        elif tok == '"':
            k = j + 1
            while k < size:
                sm = check_hygiene.STRING_SPECIAL.search(text, k)
                if not sm:
                    k = size
                    break
                s_idx = sm.start()
                if text[s_idx] == "\\" and s_idx + 1 < size:
                    k = s_idx + 2
                else:
                    k = s_idx + 1
                    break
            emit(text[j:k], True)
            i = k
        else:
            close = '"' + tok[1:-1]
            end = text.find(close, match.end())
            if end < 0:
                emit(text[j:], True)
                break
            emit(text[j : end + len(close)], True)
            i = end + len(close)

    kept: list[tuple[bool, str]] = []
    for starts_lit, spans in lines:
        # Trim trailing horizontal whitespace only from trailing non-literal spans.
        while spans and not spans[-1][0]:
            trimmed = spans[-1][1].rstrip(" \t")
            if trimmed:
                spans[-1] = (False, trimmed)
                break
            spans.pop()
        has_lit = starts_lit or any(is_lit for is_lit, _ in spans)
        line_text = "".join(seg for _, seg in spans)
        if has_lit or line_text:
            kept.append((starts_lit, line_text))

    # Dedent common leading horizontal whitespace across code lines only (never mutating lines
    # that begin inside a multi-line string literal).
    margin: str | None = None
    for starts_lit, line_text in kept:
        if starts_lit:
            continue
        indent = line_text[: len(line_text) - len(line_text.lstrip(" \t"))]
        if margin is None:
            margin = indent
        elif indent.startswith(margin):
            pass
        elif margin.startswith(indent):
            margin = indent
        else:
            for idx, (x, y) in enumerate(zip(margin, indent)):
                if x != y:
                    margin = margin[:idx]
                    break
    if margin:
        mlen = len(margin)
        return "\n".join(
            line_text if starts_lit else line_text[mlen:] for starts_lit, line_text in kept
        )
    return "\n".join(line_text for _, line_text in kept)


def _strip_theorem_proof_body(text: str) -> str:
    """Return a theorem statement strictly up to top-level `:=`, `where`, or equation clauses."""
    try:
        _, syntax = proof_lengths.masks(text)
    except ValueError:
        syntax = _mask_comments_and_strings_tolerant(text)
    try:
        sig_end, _ = proof_lengths.signature_end(syntax)
    except ValueError:
        return text.rstrip()
    return text[:sig_end].rstrip()


def _sha256_canonical(obj: object) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def compute_meaning_hash(
    theorem_sig: str | Sequence[str],
    section_vars: str | Sequence[str],
    opened_defs: Mapping[str, str] | Sequence[tuple[str, str]] | Sequence[dict],
    *,
    untracked_deps: Sequence[str] = (),
) -> dict:
    """Compute a deterministic SHA-256 meaning hash over theorem signatures and opened definitions.

    * `theorem_sig`: single theorem statement or sequence (proof bodies stripped before hashing).
    * `section_vars`: active enclosing `variable` binders (normalized and deduplicated).
    * `opened_defs`: `{qualified_name: def_text}`, `(name, def_text)` pairs, or opened-def dicts.
    * `untracked_deps`: unresolved/external identifier names recorded alongside the hash.
    """
    raw_sigs = [theorem_sig] if isinstance(theorem_sig, str) else list(theorem_sig)
    norm_sigs = [
        ns for s in raw_sigs if (ns := normalize_lean_meaning(_strip_theorem_proof_body(s)))
    ]

    raw_vars = [section_vars] if isinstance(section_vars, str) else list(section_vars)
    norm_vars = list(dict.fromkeys(nv for v in raw_vars if (nv := normalize_lean_meaning(v))))

    defs_map: dict[str, str] = {}
    if isinstance(opened_defs, Mapping):
        for name, body in opened_defs.items():
            defs_map[str(name)] = normalize_lean_meaning(str(body))
    else:
        for item in opened_defs:
            if isinstance(item, Mapping):
                name = str(item["name"])
                body = str(item.get("raw_code") or item.get("code") or "")
            else:
                name, body = item
                name = str(name)
                body = str(body)
            defs_map[name] = normalize_lean_meaning(body)

    sorted_defs = sorted(defs_map.items())
    sig_hash = _sha256_canonical({"section_vars": norm_vars, "theorems": norm_sigs})[:16]
    deps = {
        name: _sha256_canonical({"name": name, "text": body})[:16]
        for name, body in sorted_defs
    }
    meaning_hash = _sha256_canonical({
        "v": MEANING_HASH_SCHEMA_VERSION,
        "section_vars": norm_vars,
        "theorems": norm_sigs,
        "deps": sorted_defs,
    })
    return {
        "meaning_hash": meaning_hash,
        "short_hash": meaning_hash[:16],
        "sig_hash": sig_hash,
        "deps": deps,
        "untracked_deps": sorted(set(str(u) for u in untracked_deps if u)),
    }


def _parse_cslib_rev_from_manifest(text: str | None) -> str | None:
    if not text:
        return None
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        return None
    for pkg in data.get("packages") or ():
        if isinstance(pkg, dict) and pkg.get("name") == "cslib" and isinstance(pkg.get("rev"), str):
            return pkg["rev"]
    return None


class _GitObjectStore:
    """Cached reader for historical git commits using persistent `git cat-file` workers."""

    def __init__(self, root: Path):
        self.root = root
        self._has_git = (root / ".git").exists()
        self._check_proc: subprocess.Popen[bytes] | None = None
        self._cat_proc: subprocess.Popen[bytes] | None = None
        self._rev_path_oid: dict[tuple[str, str], str | None] = {}
        self._commit_resolve: dict[str, str | None] = {}
        self._blob_text: dict[str, str | None] = {}
        self._blob_imports: dict[str, tuple[str, ...]] = {}
        self._blob_decl_shorts: dict[str, frozenset[str]] = {}
        self._parsed_by_oid: dict[tuple[str, str], ParsedModule] = {}
        self._cslib_rev_by_commit: dict[str, str | None] = {}
        self._head_cslib_rev: str | None = None
        self._head_cslib_rev_loaded = False
        self._cslib_store: _GitObjectStore | None = None
        self._is_shallow: bool | None = None
        self._blame_cache: dict[str, dict[int, tuple[str, int, bool]]] = {}
        self._ancestor_cache: dict[tuple[str, str], bool] = {}
        self._commit_time_cache: dict[str, int] = {}

    def __enter__(self) -> _GitObjectStore:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def close(self) -> None:
        for proc in (self._check_proc, self._cat_proc):
            if proc is not None:
                try:
                    if proc.stdin is not None and not proc.stdin.closed:
                        proc.stdin.close()
                except OSError:
                    pass
                try:
                    if proc.stdout is not None and not proc.stdout.closed:
                        proc.stdout.close()
                except OSError:
                    pass
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
        self._check_proc = None
        self._cat_proc = None
        if self._cslib_store is not None:
            self._cslib_store.close()
            self._cslib_store = None

    def _ensure_check(self) -> subprocess.Popen[bytes] | None:
        if not self._has_git:
            return None
        if self._check_proc is None or self._check_proc.poll() is not None:
            self._check_proc = subprocess.Popen(
                ["git", "cat-file", "--batch-check=%(objectname) %(objecttype)"],
                cwd=self.root,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
        return self._check_proc

    def _ensure_cat(self) -> subprocess.Popen[bytes] | None:
        if not self._has_git:
            return None
        if self._cat_proc is None or self._cat_proc.poll() is not None:
            self._cat_proc = subprocess.Popen(
                ["git", "cat-file", "--batch"],
                cwd=self.root,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
        return self._cat_proc

    def _batch_check(self, spec: str) -> tuple[str, str] | None:
        if not spec or "\n" in spec or "\r" in spec or "\x00" in spec:
            return None
        proc = self._ensure_check()
        if proc is None or proc.stdin is None or proc.stdout is None:
            return None
        proc.stdin.write((spec + "\n").encode("utf-8"))
        proc.stdin.flush()
        line = proc.stdout.readline().decode("utf-8", errors="replace").strip()
        parts = line.split()
        if len(parts) == 2 and parts[1] in {"commit", "blob", "tree", "tag"}:
            return parts[0], parts[1]
        return None

    def resolve_commit(self, ref: str) -> str | None:
        key = ref.strip()
        if key in self._commit_resolve:
            return self._commit_resolve[key]
        hit = self._batch_check(f"{key}^{{commit}}")
        sha = hit[0] if hit and hit[1] == "commit" else None
        self._commit_resolve[key] = sha
        return sha

    def resolve_commit_abbreviation(self, prefix: str) -> str | None:
        """Resolve a hex prefix only if it names one Git object and that object is a commit."""
        if not self._has_git:
            return None
        proc = subprocess.run(
            ["git", "rev-parse", f"--disambiguate={prefix}"],
            cwd=self.root,
            text=True,
            capture_output=True,
        )
        matches = proc.stdout.splitlines()
        if proc.returncode != 0 or len(matches) != 1:
            return None
        hit = self._batch_check(matches[0])
        return hit[0] if hit and hit[1] == "commit" else None

    def path_oid(self, rev: str, rel: str) -> str | None:
        key = (rev, rel)
        if key in self._rev_path_oid:
            return self._rev_path_oid[key]
        hit = self._batch_check(f"{rev}:{rel}")
        oid = hit[0] if hit and hit[1] == "blob" else None
        self._rev_path_oid[key] = oid
        return oid

    def read_blob(self, oid: str) -> str | None:
        if oid in self._blob_text:
            return self._blob_text[oid]
        proc = self._ensure_cat()
        if proc is None or proc.stdin is None or proc.stdout is None:
            return None
        proc.stdin.write((oid + "\n").encode("utf-8"))
        proc.stdin.flush()
        header = proc.stdout.readline().decode("utf-8", errors="replace").strip()
        parts = header.split()
        if len(parts) != 3 or parts[1] != "blob":
            self._blob_text[oid] = None
            return None
        size = int(parts[2])
        raw = proc.stdout.read(size + 1)
        text = raw[:size].decode("utf-8", errors="replace")
        self._blob_text[oid] = text
        return text

    def read_text(self, rev: str, rel: str) -> str | None:
        oid = self.path_oid(rev, rel)
        return self.read_blob(oid) if oid else None

    def blob_imports(self, oid: str) -> tuple[str, ...]:
        cached = self._blob_imports.get(oid)
        if cached is not None:
            return cached
        text = self.read_blob(oid)
        imps = _extract_module_imports(text) if text is not None else ()
        self._blob_imports[oid] = imps
        return imps

    def blob_decl_shorts(self, oid: str) -> frozenset[str]:
        cached = self._blob_decl_shorts.get(oid)
        if cached is not None:
            return cached
        text = self.read_blob(oid)
        shorts = _fast_decl_short_names(text) if text is not None else frozenset()
        self._blob_decl_shorts[oid] = shorts
        return shorts

    def parsed_module(self, module: str, rel: str, oid: str) -> ParsedModule | None:
        key = (module, oid)
        cached = self._parsed_by_oid.get(key)
        if cached is not None:
            return cached
        text = self.read_blob(oid)
        if text is None:
            return None
        pm = parse_lean_source(module, rel, text)
        self._parsed_by_oid[key] = pm
        return pm

    def head_cslib_rev(self) -> str | None:
        if not self._head_cslib_rev_loaded:
            self._head_cslib_rev_loaded = True
            manifest = self.root / "lake-manifest.json"
            if manifest.is_file():
                self._head_cslib_rev = _parse_cslib_rev_from_manifest(
                    manifest.read_text(encoding="utf-8")
                )
        return self._head_cslib_rev

    def cslib_rev_at(self, rev: str) -> str | None:
        if rev not in self._cslib_rev_by_commit:
            self._cslib_rev_by_commit[rev] = _parse_cslib_rev_from_manifest(
                self.read_text(rev, "lake-manifest.json")
            )
        return self._cslib_rev_by_commit[rev]

    def cslib_store(self) -> _GitObjectStore | None:
        cslib_dir = self.root / ".lake/packages/cslib"
        if not (cslib_dir / ".git").exists():
            return None
        if self._cslib_store is None:
            self._cslib_store = _GitObjectStore(cslib_dir)
        return self._cslib_store

    def is_shallow(self) -> bool:
        if self._is_shallow is not None:
            return self._is_shallow
        if not self._has_git:
            self._is_shallow = False
            return False
        proc = subprocess.run(
            ["git", "rev-parse", "--is-shallow-repository"],
            cwd=self.root,
            text=True,
            capture_output=True,
        )
        self._is_shallow = proc.returncode == 0 and proc.stdout.strip() == "true"
        return self._is_shallow

    def blame_file(self, rel: str) -> dict[int, tuple[str, int, bool]]:
        """Map 1-based line numbers of `rel` to `(commit_sha, committer_time, is_boundary)`."""
        cached = self._blame_cache.get(rel)
        if cached is not None:
            return cached
        if not self._has_git:
            self._blame_cache[rel] = {}
            return {}
        proc = subprocess.run(
            ["git", "blame", "--porcelain", "--", rel],
            cwd=self.root,
            text=True,
            capture_output=True,
        )
        if proc.returncode != 0:
            self._blame_cache[rel] = {}
            return {}
        result: dict[int, tuple[str, int, bool]] = {}
        commit_meta: dict[str, tuple[int, bool]] = {}
        cur_sha = ""
        cur_line = 0
        for raw in proc.stdout.splitlines():
            if raw.startswith("\t"):
                if cur_sha and cur_line > 0:
                    ctime, boundary = commit_meta.get(cur_sha, (0, False))
                    result[cur_line] = (cur_sha, ctime, boundary)
                cur_sha = ""
                cur_line = 0
            elif not cur_sha:
                parts = raw.split()
                if len(parts) >= 3 and len(parts[0]) == 40:
                    cur_sha = parts[0]
                    cur_line = int(parts[2])
            elif raw.startswith("committer-time "):
                ctime = int(raw.split()[1])
                _, boundary = commit_meta.get(cur_sha, (0, False))
                commit_meta[cur_sha] = (ctime, boundary)
            elif raw == "boundary":
                ctime, _ = commit_meta.get(cur_sha, (0, False))
                commit_meta[cur_sha] = (ctime, True)
        self._blame_cache[rel] = result
        return result

    def is_ancestor(self, ancestor: str, descendant: str = "HEAD") -> bool:
        """Whether `ancestor` is an ancestor commit of `descendant` (cached)."""
        if not self._has_git:
            return False
        key = (ancestor, descendant)
        cached = self._ancestor_cache.get(key)
        if cached is not None:
            return cached
        proc = subprocess.run(
            ["git", "merge-base", "--is-ancestor", ancestor, descendant],
            cwd=self.root,
            capture_output=True,
        )
        ok = proc.returncode == 0
        self._ancestor_cache[key] = ok
        return ok

    def commit_time(self, sha: str) -> int:
        cached = self._commit_time_cache.get(sha)
        if cached is not None:
            return cached
        if not self._has_git:
            self._commit_time_cache[sha] = 0
            return 0
        proc = subprocess.run(
            ["git", "show", "-s", "--format=%ct", sha],
            cwd=self.root,
            text=True,
            capture_output=True,
        )
        ctime = int(proc.stdout.strip()) if proc.returncode == 0 and proc.stdout.strip().isdigit() else 0
        self._commit_time_cache[sha] = ctime
        return ctime

    def newest_commit(self, shas: Sequence[str]) -> str:
        """Pick the most recent commit among `shas` using git ancestry, then committer timestamp."""
        unique = list(dict.fromkeys(shas))
        if len(unique) <= 1 or not self._has_git:
            return unique[0]
        best = unique[0]
        for cand in unique[1:]:
            if self.is_ancestor(best, cand):
                best = cand
            elif self.is_ancestor(cand, best):
                continue
            elif self.commit_time(cand) > self.commit_time(best):
                best = cand
        return best


class SourceCache:
    """Cached Lean module reader over working tree (`rev=None`) or a git commit (`rev=<sha>`).

    Resolves both `CslibFrontier.*` and pinned `Cslib.*` (from `.lake/packages/cslib` when
    present and matching the commit's pin) across the full transitive import closure with no
    hop or module cap.
    """

    def __init__(
        self,
        root: Path,
        modules: dict[str, ParsedModule | None] | None = None,
        *,
        rev: str | None = None,
        git_store: _GitObjectStore | None = None,
    ):
        self.root = root
        self.rev = rev
        self.git_store = git_store
        self.modules: dict[str, ParsedModule | None] = modules if modules is not None else {}
        self._raw_cache: dict[str, str | None] = {}
        self._imports_cache: dict[str, tuple[str, ...]] = {}
        self._decl_shorts_cache: dict[str, frozenset[str]] = {}
        self._closure_cache: dict[str, tuple[str, ...]] = {}
        self._active_vars_cache: dict[tuple[str, str, int], list[str]] = {}
        self._cslib_dir = root / ".lake/packages/cslib"
        self._has_cslib = self._cslib_dir.is_dir()

    def _module_source_info(self, module: str) -> tuple[str, str | None, _GitObjectStore | None, str | None]:
        """Return `(rel_path, disk_or_none_flag, store_if_git, git_rev)` for `module`."""
        rel = module.replace(".", "/") + ".lean"
        if module.startswith("CslibFrontier."):
            if self.rev is not None and self.git_store is not None:
                return rel, None, self.git_store, self.rev
            return rel, "frontier_disk", None, None
        if module.startswith("Cslib.") and self._has_cslib:
            if self.rev is None:
                return rel, "cslib_disk", None, None
            if self.git_store is not None:
                rev_pin = self.git_store.cslib_rev_at(self.rev)
                head_pin = self.git_store.head_cslib_rev()
                if rev_pin is not None:
                    if rev_pin == head_pin:
                        return rel, "cslib_disk", None, None
                    cstore = self.git_store.cslib_store()
                    if cstore is not None and cstore.resolve_commit(rev_pin):
                        return rel, None, cstore, rev_pin
                # Historical commit has no cslib pin or pins a different unavailable revision:
                # leave unresolved so `Cslib.*` identifiers are honestly marked untracked.
                return rel, None, None, None
        return rel, None, None, None

    def _read_disk_text(self, rel: str, where: str) -> str | None:
        base = self.root if where == "frontier_disk" else self._cslib_dir
        path = base / rel
        return path.read_text(encoding="utf-8") if path.is_file() else None

    def get_raw(self, module: str) -> str | None:
        if module in self._raw_cache:
            return self._raw_cache[module]
        rel, disk_where, store, git_rev = self._module_source_info(module)
        if disk_where is not None:
            text = self._read_disk_text(rel, disk_where)
        elif store is not None and git_rev is not None:
            text = store.read_text(git_rev, rel)
        else:
            text = None
        self._raw_cache[module] = text
        return text

    def get_imports(self, module: str) -> tuple[str, ...]:
        if module in self._imports_cache:
            return self._imports_cache[module]
        if module in self.modules and self.modules[module] is not None:
            imps = self.modules[module].imports
            self._imports_cache[module] = imps
            return imps
        rel, disk_where, store, git_rev = self._module_source_info(module)
        if store is not None and git_rev is not None:
            oid = store.path_oid(git_rev, rel)
            imps = store.blob_imports(oid) if oid else ()
        else:
            raw = self.get_raw(module)
            imps = _extract_module_imports(raw) if raw is not None else ()
        self._imports_cache[module] = imps
        return imps

    def get_decl_shorts(self, module: str) -> frozenset[str]:
        if module in self._decl_shorts_cache:
            return self._decl_shorts_cache[module]
        if module in self.modules:
            pm = self.modules[module]
            shorts = frozenset(pm.by_short.keys()) if pm is not None else frozenset()
            self._decl_shorts_cache[module] = shorts
            return shorts
        rel, disk_where, store, git_rev = self._module_source_info(module)
        if store is not None and git_rev is not None:
            oid = store.path_oid(git_rev, rel)
            shorts = store.blob_decl_shorts(oid) if oid else frozenset()
        else:
            raw = self.get_raw(module)
            shorts = _fast_decl_short_names(raw) if raw is not None else frozenset()
        self._decl_shorts_cache[module] = shorts
        return shorts

    def get_module(self, module: str) -> ParsedModule | None:
        if module in self.modules:
            return self.modules[module]
        rel, disk_where, store, git_rev = self._module_source_info(module)
        if store is not None and git_rev is not None:
            oid = store.path_oid(git_rev, rel)
            pm = store.parsed_module(module, rel, oid) if oid else None
        else:
            raw = self.get_raw(module)
            pm = parse_lean_source(module, rel, raw) if raw is not None else None
        self.modules[module] = pm
        if pm is not None:
            self._imports_cache[module] = pm.imports
            self._decl_shorts_cache[module] = frozenset(pm.by_short.keys())
        return pm

    def transitive_import_modules(self, module: str) -> tuple[str, ...]:
        """Full BFS transitive closure of `CslibFrontier.*` and available `Cslib.*` imports."""
        cached = self._closure_cache.get(module)
        if cached is not None:
            return cached
        ordered: list[str] = [module]
        seen = {module}
        idx = 0
        while idx < len(ordered):
            cur = ordered[idx]
            idx += 1
            for imp in self.get_imports(cur):
                if imp in seen or imp in {"CslibFrontier.Init", "Cslib.Init"}:
                    continue
                if imp.startswith("CslibFrontier.") or (
                    imp.startswith("Cslib.") and self._has_cslib
                ):
                    seen.add(imp)
                    ordered.append(imp)
        result = tuple(ordered)
        self._closure_cache[module] = result
        return result

    def active_section_vars(self, decl: LeanDecl) -> list[str]:
        key = (decl.module, decl.full_name, decl.start_line)
        cached = self._active_vars_cache.get(key)
        if cached is not None:
            return cached
        if not decl.section_vars:
            active: list[str] = []
        elif decl.kind in {"theorem", "lemma"}:
            sig = _strip_theorem_proof_body(decl.raw_text) if decl.raw_text else decl.signature
            _, _, active = extract_hypotheses(replace(decl, signature=sig))
        else:
            full_decl = replace(decl, signature=decl.raw_text or decl.body_preview or decl.signature)
            _, _, active = extract_hypotheses(full_decl)
        self._active_vars_cache[key] = active
        return active


def _extract_type_head(type_str: str) -> tuple[str | None, str | None]:
    """Extract `(type_head, subtype_carrier)` from a masked Lean type annotation.

    Returns `(None, None)` for function types (`A → B`), propositions (`P ∧ Q`, `a = b`, `∀ …`),
    and other non-nominal expressions so dot projections are never attributed to the wrong owner.
    """
    s = type_str.strip()
    if not s:
        return None, None
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        closes_outer = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    closes_outer = False
                    break
        if not closes_outer:
            break
        s = s[1:-1].strip()
    if not s:
        return None, None

    # Subtype notation `{x : T // P x}` -> `("Subtype", head(T))`.
    if s[0] == "{" and s[-1] == "}":
        depth = 0
        slash_idx = -1
        for idx, ch in enumerate(s):
            if ch in "([{⦃⟨":
                depth += 1
            elif ch in ")]}⦄⟩":
                depth = max(0, depth - 1)
            elif depth == 1 and s.startswith("//", idx):
                slash_idx = idx
                break
        if slash_idx > 0:
            lhs = s[1:slash_idx].strip()
            _, sep, rhs = lhs.partition(":")
            carrier = _extract_type_head(rhs)[0] if sep else None
            return "Subtype", carrier

    # Reject depth-0 arrows/relations/connectives; recognize `×` (`Prod`) and `⊕` (`Sum`).
    depth = 0
    saw_prod = False
    saw_sum = False
    for idx, ch in enumerate(s):
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch in "→↔∧∨=≠≤≥<>∈∉⊆⊂" or s.startswith("->", idx) or s.startswith("<->", idx):
                return None, None
            if ch == "×":
                saw_prod = True
            elif ch == "⊕":
                saw_sum = True
    if saw_prod:
        return "Prod", None
    if saw_sum:
        return "Sum", None
    if s.startswith("Σ'"):
        return "PSigma", None
    if s.startswith("Σ"):
        return "Sigma", None

    if s.startswith("@"):
        s = s[1:].lstrip()
    m = _IDENT_RE.match(s)
    if not m:
        return None, None
    head = m.group(0).removeprefix("_root_.")
    if (
        not head
        or head.startswith("_")
        or head
        in {
            "forall", "exists", "fun", "let", "letI", "have", "haveI",
            "if", "match", "do", "by", "Type", "Sort", "Prop",
        }
    ):
        return None, None
    return head, None


def _extract_decl_member_types(decl: LeanDecl) -> dict[str, tuple[str | None, str | None]]:
    """Extract `{member_name: (type_head, subtype_carrier)}` for structure/class/inductive bodies."""
    if decl.kind not in {"structure", "class", "inductive", "enc_structure"}:
        return {}
    masked = _mask_comments_and_strings_tolerant(decl.raw_text or decl.body_preview)
    members: dict[str, tuple[str | None, str | None]] = {}
    if decl.kind == "inductive":
        for m in _IND_CTOR_RE.finditer(masked):
            members.setdefault(m.group(1), (None, None))
    else:
        where_m = re.search(r"\bwhere\b", masked)
        body = masked[where_m.end() :] if where_m else masked
        for m in _STRUCT_FIELD_RE.finditer(body):
            rhs = m.group(2).split(":=", 1)[0].strip()
            members[m.group(1)] = _extract_type_head(rhs)
        for m in _STRUCT_CTOR_RE.finditer(body):
            members.setdefault(m.group(1), (None, None))
    return members


def _decl_return_type_head(decl: LeanDecl) -> tuple[str | None, str | None]:
    """Extract `(type_head, subtype_carrier)` for the return type of a `def`/`abbrev`/`opaque`."""
    if decl.kind not in {"def", "abbrev", "opaque"}:
        return None, None
    sig = _strip_theorem_proof_body(decl.raw_text) if decl.raw_text else decl.signature
    masked = _mask_comments_and_strings_tolerant(sig)
    hm = _DECL_HEADER_RE.match(masked)
    after = masked[hm.end() :].strip() if hm else masked
    after = re.sub(r"^\.\{[^}]*\}\s*", "", after)
    _, rest = _parse_top_level_binders(after)
    if rest.startswith(":"):
        ret_type = rest[1:].strip()
        head, carrier = _extract_type_head(ret_type)
        if head is not None:
            return head, carrier
        # Dot-applied unary method `def Foo.toBar : Foo ... → Bar ...`: applying the receiver
        # consumes the single leading `Foo` domain arrow and yields `Bar`.
        if "." in decl.full_name:
            owner = decl.full_name.rsplit(".", 2)[-2]
            arrows = _split_top_level_arrows(ret_type)
            if len(arrows) == 2:
                dom_head, _ = _extract_type_head(arrows[0])
                if dom_head and dom_head.rsplit(".", 1)[-1] == owner:
                    return _extract_type_head(arrows[1])
    return None, None


def _decl_abbrev_or_extends_parents(decl: LeanDecl) -> list[str]:
    """Extract parent type heads from an `abbrev` RHS or a `structure`/`class` `extends` clause."""
    raw = decl.raw_text or decl.body_preview
    if not raw:
        return []
    masked = _mask_comments_and_strings_tolerant(raw)
    parents: list[str] = []
    if decl.kind == "abbrev":
        try:
            sig_end, assign_end = proof_lengths.signature_end(masked)
        except ValueError:
            return []
        if masked[sig_end:assign_end] == ":=":
            head, _ = _extract_type_head(masked[assign_end:])
            if head:
                parents.append(head)
        return parents
    if decl.kind in {"structure", "class", "enc_structure"}:
        where_m = re.search(r"\bwhere\b", masked)
        header = masked[: where_m.start()] if where_m else masked
        ext_m = re.search(r"\bextends\b(.*)", header, re.S)
        if not ext_m:
            return []
        ext_body = ext_m.group(1)
        # Split top-level commas outside brackets.
        parts: list[str] = []
        depth = 0
        start = 0
        for idx, ch in enumerate(ext_body):
            if ch in "([{⦃⟨":
                depth += 1
            elif ch in ")]}⦄⟩":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                parts.append(ext_body[start:idx])
                start = idx + 1
        parts.append(ext_body[start:])
        for item in parts:
            # Handle named parent projections `toBase : Base α`.
            depth = 0
            colon_idx = -1
            for idx, ch in enumerate(item):
                if ch in "([{⦃⟨":
                    depth += 1
                elif ch in ")]}⦄⟩":
                    depth = max(0, depth - 1)
                elif ch == ":" and depth == 0:
                    colon_idx = idx
                    break
            target = item[colon_idx + 1 :] if colon_idx >= 0 else item
            head, _ = _extract_type_head(target)
            if head and head not in parents:
                parents.append(head)
    return parents


def _extract_bound_vars(
    masked_after_name: str,
    active_vars: Sequence[str],
    ctx_decl: LeanDecl | None = None,
) -> tuple[set[str], dict[str, set[str]], dict[str, set[str]]]:
    """Collect bound variable names and their declared type heads / subtype carriers."""
    bound: set[str] = set()
    bound_types: dict[str, set[str]] = {}
    subtype_carriers: dict[str, set[str]] = {}

    def record(name: str, type_str: str | None = None) -> None:
        bound.add(name)
        if type_str:
            head, carrier = _extract_type_head(type_str)
            if head:
                bound_types.setdefault(name, set()).add(head)
            if carrier:
                subtype_carriers.setdefault(name, set()).add(carrier)

    univ_m = re.match(r"^\.\{([^}]*)\}\s*", masked_after_name)
    scan = masked_after_name
    if univ_m:
        bound.update(_IDENT_RE.findall(univ_m.group(1)))
        scan = masked_after_name[univ_m.end() :]
    binders, _ = _parse_top_level_binders(scan)
    for b in binders:
        btype = b["type"] if b["has_type"] else None
        for name in b["names"]:
            record(name, btype)
    for vc in active_vars:
        vbinders, _ = _parse_top_level_binders(vc)
        for vb in vbinders:
            vtype = vb["type"] if vb["has_type"] else None
            for name in vb["names"]:
                record(name, vtype)
    for is_fun, pat in ((False, _QUANT_BINDER_RE), (True, _FUN_BINDER_RE)):
        for qm in pat.finditer(scan):
            head = qm.group(1).strip()
            if is_fun and head.startswith("|"):
                # Pattern-matching lambda (`fun | MyCtor x => ...`): do not treat pattern tokens
                # as bound variables so constructors are never silently dropped.
                continue
            qbinders, leftover = _parse_top_level_binders(head)
            for qb in qbinders:
                if qb["has_type"]:
                    qtype = qb["type"]
                    # In `fun (MyCtor x : T) => ...`, a multi-token binder led by a capitalized
                    # identifier is a constructor pattern rather than typed variable binders.
                    if is_fun and len(qb["names"]) > 1 and qb["names"][0][:1].isupper():
                        continue
                    for name in qb["names"]:
                        record(name, qtype)
                elif qb["kind"] in {"explicit", "implicit"}:
                    inner = qb["binder"][1:-1].strip()
                    if _looks_like_binder_names(inner):
                        toks = inner.split()
                        # Never treat multi-token untyped `(MyCtor x)` in `fun` or capitalized
                        # identifiers in untyped binder positions as local bound variables.
                        if is_fun and len(toks) > 1:
                            continue
                        for tok in toks:
                            if not tok[:1].isupper():
                                bound.add(tok)
            if leftover:
                if is_fun and leftover.lstrip().startswith("|"):
                    continue
                # Stop scanning binder names at `with`, `∣`, `|`, or relational bounds before `:`.
                pre_rel = re.split(r"[≤<≥>∈∉⊆⊂≠=∣|]|\bwith\b", leftover, maxsplit=1)[0]
                lhs, sep, _ = pre_rel.partition(":")
                if sep:
                    cand_part = lhs
                    raw_rhs = leftover.split(":", 1)[1]
                    ltype = re.split(r"\bwith\b", raw_rhs, maxsplit=1)[0].strip()
                else:
                    cand_part = pre_rel
                    ltype = None
                cand_toks = cand_part.split()
                for tok in cand_toks:
                    if not _looks_like_binder_names(tok):
                        continue
                    if ltype is None and tok[:1].isupper():
                        continue
                    if is_fun and ltype is not None and len(cand_toks) > 1 and tok[:1].isupper():
                        continue
                    record(tok, ltype)
    for m in _SUBTYPE_BINDER_RE.finditer(scan):
        record(m.group(1), m.group(2))
    for m in _LET_HAVE_RE.finditer(scan):
        record(m.group(1), m.group(2))
    for m in _FOR_BINDER_RE.finditer(scan):
        bound.add(m.group(1))
    for m in _DESTRUCT_BINDER_RE.finditer(scan):
        for part in m.group(1).split(","):
            tok = part.strip()
            if _looks_like_binder_names(tok):
                bound.add(tok)
    if ctx_decl is not None and ctx_decl.kind in {"structure", "class", "enc_structure"}:
        for fname, (fhead, fcarrier) in _extract_decl_member_types(ctx_decl).items():
            if fhead:
                bound_types.setdefault(fname, set()).add(fhead)
            if fcarrier:
                subtype_carriers.setdefault(fname, set()).add(fcarrier)
    return bound, bound_types, subtype_carriers


def _resolve_meaning_decl_hits(
    token: str,
    ctx_decl: LeanDecl,
    search_mods: Sequence[str],
    sc: SourceCache,
    *,
    dot_owner_atoms: frozenset[str] | None = None,
) -> tuple[list[LeanDecl], bool]:
    """Resolve `token` across `search_mods`, returning `(unique_hits, is_ambiguous)`."""
    short = token.rsplit(".", 1)[-1]
    enclosing_prefixes: list[str] = []
    if ctx_decl.namespace:
        segs = ctx_decl.namespace.split(".")
        for k in range(len(segs), 0, -1):
            enclosing_prefixes.append(".".join(segs[:k]))

    def _dot_owner_ok(decl: LeanDecl) -> bool:
        if dot_owner_atoms is None:
            return True
        if "." not in decl.full_name:
            return False
        owner = decl.full_name.rsplit(".", 2)[-2]
        return owner in dot_owner_atoms

    def _visible_openable(mod: str, decl: LeanDecl | None) -> bool:
        return (
            decl is not None
            and decl.kind in _OPEN_KINDS
            and (not decl.is_private or mod == ctx_decl.module)
        )

    candidate_pms: list[tuple[str, ParsedModule]] = []
    for mod in search_mods:
        if short not in sc.get_decl_shorts(mod):
            continue
        pm = sc.get_module(mod)
        if pm is not None:
            candidate_pms.append((mod, pm))

    # Pass 1: tiered across ALL `candidate_pms` so a lower-tier suffix match in an earlier module
    # never shadows an exact or namespace-prefixed match in a later module, and cross-module
    # suffix ambiguity is reported instead of silently returning the first hit.
    if dot_owner_atoms is None:
        def _collect_exact(cand_names: Sequence[str]) -> list[LeanDecl]:
            hits: list[LeanDecl] = []
            seen: set[tuple[str, str]] = set()
            for mod, pm in candidate_pms:
                for cand in cand_names:
                    decl = pm.by_full.get(cand)
                    if _visible_openable(mod, decl):
                        assert decl is not None
                        key = (decl.module, decl.full_name)
                        if key not in seen:
                            seen.add(key)
                            hits.append(decl)
            return hits

        # Tier 1a: exact `full_name == token` across all modules.
        exact_hits = _collect_exact((token,))
        if exact_hits:
            same = [d for d in exact_hits if d.module == ctx_decl.module]
            if len(same) == 1:
                return same, False
            if len(exact_hits) == 1:
                return exact_hits, False
            return [], True

        # Tier 1b-i: enclosing namespace prefixes (innermost to outermost) across all modules.
        for pfx in enclosing_prefixes:
            ns_hits = _collect_exact((f"{pfx}.{token}",))
            if ns_hits:
                same = [d for d in ns_hits if d.module == ctx_decl.module]
                if len(same) == 1:
                    return same, False
                if len(ns_hits) == 1:
                    return ns_hits, False
                return [], True

        # Tier 1b-ii: `open` namespaces (direct or relative to enclosing namespace) across all modules.
        if ctx_decl.open_namespaces:
            open_cands: list[str] = []
            for op in dict.fromkeys(ctx_decl.open_namespaces):
                open_cands.append(f"{op}.{token}")
                for ep in enclosing_prefixes:
                    open_cands.append(f"{ep}.{op}.{token}")
            open_hits = _collect_exact(list(dict.fromkeys(open_cands)))
            if open_hits:
                if len(open_hits) == 1:
                    return open_hits, False
                return [], True

        # Tier 1c: dotted suffix match `full_name.endswith("." + token)` across ALL modules.
        if "." in token:
            suffix = "." + token
            suffix_hits: list[LeanDecl] = []
            seen_s: set[tuple[str, str]] = set()
            for mod, pm in candidate_pms:
                for full, decl in pm.by_full.items():
                    if full.endswith(suffix) and _visible_openable(mod, decl):
                        key = (decl.module, decl.full_name)
                        if key not in seen_s:
                            seen_s.add(key)
                            suffix_hits.append(decl)
            if len(suffix_hits) == 1:
                return suffix_hits, False
            if len(suffix_hits) > 1:
                return [], True
            # Never strip an explicit qualifier `A.b` to guess an unrelated `*.b` via unowned Pass 2.
            return [], False

    # Pass 2: short-name match across the full closure (same-module wins; else unambiguous only).
    if dot_owner_atoms is None:
        if len(short) < 2 or short in _LEAN_MEANING_PRIMITIVES or short in _AMBIGUOUS_SHORT_NAMES:
            return [], False
    same_mod_hits: list[LeanDecl] = []
    all_hits: list[LeanDecl] = []
    seen_keys: set[tuple[str, str]] = set()
    for mod, pm in candidate_pms:
        for decl in pm.by_short.get(short, ()):
            if not _visible_openable(mod, decl):
                continue
            if not _dot_owner_ok(decl):
                continue
            key = (decl.module, decl.full_name)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            all_hits.append(decl)
            if mod == ctx_decl.module:
                same_mod_hits.append(decl)
    if len(same_mod_hits) == 1:
        return same_mod_hits, False
    if len(same_mod_hits) > 1:
        return [], True
    if len(all_hits) == 1:
        return all_hits, False
    if len(all_hits) > 1:
        return [], True
    return [], False


def _resolve_meaning_decl(
    token: str,
    ctx_decl: LeanDecl,
    search_mods: Sequence[str],
    sc: SourceCache,
    *,
    dot_owner_atoms: frozenset[str] | None = None,
) -> list[LeanDecl]:
    """Resolve `token` across the full transitive import closure `search_mods`."""
    return _resolve_meaning_decl_hits(
        token, ctx_decl, search_mods, sc, dot_owner_atoms=dot_owner_atoms
    )[0]


def _resolve_meaning_theorem_decl(
    thm_name: str,
    primary_mod: str,
    candidate_modules: Sequence[str],
    sc: SourceCache,
) -> LeanDecl | None:
    """Resolve a headline theorem by match-quality tier across direct and transitive modules.

    Searches by tier across all candidate modules so a lower-tier match in an earlier module can
    never shadow a higher-tier match in a later module:
      1. Exact `decl.full_name == thm_name` (direct/primary modules first, then transitive).
      2. Unambiguous `decl.full_name.endswith("." + thm_name)` across all modules.
      3. Unambiguous `thm_name.endswith("." + decl.full_name)` across all modules (matched ONLY
         against `decl.full_name`, never bare unqualified `decl.name`).
      4. Unique bare short-name match across all modules only when no higher tier matched.
    """
    direct = [m for m in dict.fromkeys([primary_mod, *candidate_modules]) if m]
    short = thm_name.rsplit(".", 1)[-1]

    def _pick_tier(hits: Sequence[LeanDecl], *, allow_primary: bool = True) -> LeanDecl | None:
        unique: list[LeanDecl] = []
        seen_keys: set[tuple[str, str]] = set()
        for decl in hits:
            key = (decl.module, decl.full_name)
            if key not in seen_keys:
                seen_keys.add(key)
                unique.append(decl)
        if len(unique) == 1:
            return unique[0]
        if len(unique) > 1 and allow_primary and primary_mod:
            prim = [d for d in unique if d.module == primary_mod]
            if len(prim) == 1:
                return prim[0]
        return None

    # Tier 1 fast path: exact `full_name == thm_name` in direct modules (primary module first).
    direct_pms: list[ParsedModule] = []
    for mod in direct:
        if short not in sc.get_decl_shorts(mod):
            continue
        pm = sc.get_module(mod)
        if pm is None:
            continue
        if thm_name in pm.by_full:
            return pm.by_full[thm_name]
        direct_pms.append(pm)

    # Barrel/re-export modules (e.g. `Linearizability.lean`) re-export theorems from imported
    # submodules; check Tier 1 across the full transitive `CslibFrontier` closure before any
    # lower-tier match in direct modules can shadow an exact match in a transitive module.
    seen = set(direct)
    trans_pms: list[ParsedModule] = []
    for mod in direct:
        for imp in sc.transitive_import_modules(mod):
            if imp not in seen and imp.startswith("CslibFrontier."):
                seen.add(imp)
                if short not in sc.get_decl_shorts(imp):
                    continue
                pm = sc.get_module(imp)
                if pm is None:
                    continue
                if thm_name in pm.by_full:
                    return pm.by_full[thm_name]
                trans_pms.append(pm)

    all_pms = direct_pms + trans_pms

    # Tier 2: `decl.full_name.endswith("." + thm_name)` across all modules.
    t2 = [
        decl
        for pm in all_pms
        for full, decl in pm.by_full.items()
        if full.endswith("." + thm_name) and decl.kind in {"theorem", "lemma"}
    ]
    if t2:
        return _pick_tier(t2)

    # Tier 3: `thm_name.endswith("." + decl.full_name)` across all modules (ONLY `full_name`,
    # never bare unqualified `decl.name`).
    t3 = [
        decl
        for pm in all_pms
        for full, decl in pm.by_full.items()
        if thm_name.endswith("." + full) and decl.kind in {"theorem", "lemma"}
    ]
    if t3:
        return _pick_tier(t3)

    # Tier 4: unique bare short-name match across all modules when no higher tier matched.
    t4 = [
        decl
        for pm in all_pms
        for decl in pm.by_short.get(short, ())
        if decl.kind in {"theorem", "lemma"}
    ]
    if t4:
        return _pick_tier(t4, allow_primary=False)
    return None


def open_meaning_definitions(
    seed_decls: Sequence[LeanDecl],
    sc: SourceCache,
    *,
    depth: int | None = None,
) -> tuple[list[tuple[int, LeanDecl]], list[str]]:
    """Open referenced definitions over the full transitive import closure and track unresolved refs.

    When `depth` is `None` (default for meaning hashing), follows definitions transitively with no
    depth cap. When an integer `depth` is given, any definition reference beyond `depth` is
    recorded in `untracked_deps` so partial hashes never report unqualified `"fresh"`.
    """
    if not seed_decls:
        return [], []
    visited: set[tuple[str, str]] = {(d.module, d.full_name) for d in seed_decls}
    discovered: list[tuple[int, LeanDecl]] = []
    untracked: set[str] = set()
    known_members: set[str] = set()
    member_types_cache: dict[tuple[str, str], dict[str, tuple[str | None, str | None]]] = {}
    return_type_cache: dict[tuple[str, str], tuple[str | None, str | None]] = {}
    parents_cache: dict[tuple[str, str], list[str]] = {}
    owner_expand_cache: dict[
        tuple[str, str, tuple[str, ...]],
        tuple[list[LeanDecl], frozenset[str], list[LeanDecl]],
    ] = {}

    def get_member_types(decl: LeanDecl) -> dict[str, tuple[str | None, str | None]]:
        key = (decl.module, decl.full_name)
        cached = member_types_cache.get(key)
        if cached is None:
            cached = _extract_decl_member_types(decl)
            member_types_cache[key] = cached
        return cached

    def get_return_type(decl: LeanDecl) -> tuple[str | None, str | None]:
        key = (decl.module, decl.full_name)
        cached = return_type_cache.get(key)
        if cached is None:
            cached = _decl_return_type_head(decl)
            return_type_cache[key] = cached
        return cached

    def get_parents(decl: LeanDecl) -> list[str]:
        key = (decl.module, decl.full_name)
        cached = parents_cache.get(key)
        if cached is None:
            cached = _decl_abbrev_or_extends_parents(decl)
            parents_cache[key] = cached
        return cached

    def expand_owners(
        type_names: set[str],
        ctx_decl: LeanDecl,
        search_mods: Sequence[str],
    ) -> tuple[list[LeanDecl], frozenset[str], list[LeanDecl]]:
        """Resolve `type_names` to `(direct_decls, parent_owner_shorts, parent_decls)`."""
        key = (ctx_decl.module, ctx_decl.namespace, tuple(sorted(type_names)))
        cached = owner_expand_cache.get(key)
        if cached is not None:
            return cached
        direct_decls: list[LeanDecl] = []
        seen_direct: set[tuple[str, str]] = set()
        for tname in sorted(type_names):
            for td in _resolve_meaning_decl(tname, ctx_decl, search_mods, sc):
                tkey = (td.module, td.full_name)
                if tkey not in seen_direct:
                    seen_direct.add(tkey)
                    direct_decls.append(td)

        parent_owners: set[str] = set()
        parent_decls: list[LeanDecl] = []
        seen_parent_names = {t.rsplit(".", 1)[-1] for t in type_names}
        seen_parent_decls = set(seen_direct)
        frontier: list[tuple[int, LeanDecl]] = [(0, td) for td in direct_decls]
        while frontier:
            hops, cur = frontier.pop(0)
            if hops >= 4:
                continue
            cur_mods = sc.transitive_import_modules(cur.module)
            for pname in get_parents(cur):
                pshort = pname.rsplit(".", 1)[-1]
                if pshort not in seen_parent_names:
                    seen_parent_names.add(pshort)
                    parent_owners.add(pshort)
                for pdecl in _resolve_meaning_decl(pname, cur, cur_mods, sc):
                    pkey = (pdecl.module, pdecl.full_name)
                    if pkey not in seen_parent_decls:
                        seen_parent_decls.add(pkey)
                        parent_decls.append(pdecl)
                        frontier.append((hops + 1, pdecl))
        result = (direct_decls, frozenset(parent_owners), parent_decls)
        owner_expand_cache[key] = result
        return result

    # Queue entries: (cur_depth, ctx_decl, text_to_scan, active_vars)
    queue: deque[tuple[int, LeanDecl, str, list[str]]] = deque()
    for sd in seed_decls:
        av = sc.active_section_vars(sd)
        seed_text = (
            _strip_theorem_proof_body(sd.raw_text)
            if sd.raw_text and sd.kind in {"theorem", "lemma"}
            else (sd.raw_text or sd.signature)
        )
        queue.append((0, sd, seed_text, av))

    deferred_field_assigns: list[str] = []

    def enqueue(cur_d: int, targets: Sequence[LeanDecl]) -> None:
        for target in targets:
            key = (target.module, target.full_name)
            if key not in visited:
                visited.add(key)
                discovered.append((cur_d + 1, target))
                known_members.update(get_member_types(target).keys())
                t_av = sc.active_section_vars(target)
                queue.append((cur_d + 1, target, target.raw_text or target.body_preview, t_av))

    def resolve_owner_segment(
        seg: str,
        type_names: set[str],
        owner_shorts: frozenset[str],
        ctx_decl: LeanDecl,
        search_mods: Sequence[str],
    ) -> tuple[list[LeanDecl], bool]:
        # Try qualified `<T>.<seg>` first when binder gave a dotted type name (e.g. `A.Machine`).
        qualified_hits: list[LeanDecl] = []
        seen_q: set[tuple[str, str]] = set()
        for tname in sorted(type_names):
            if "." in tname:
                qtargets, qamb = _resolve_meaning_decl_hits(
                    f"{tname}.{seg}", ctx_decl, search_mods, sc
                )
                if qamb:
                    return [], True
                for qt in qtargets:
                    qkey = (qt.module, qt.full_name)
                    if qkey not in seen_q:
                        seen_q.add(qkey)
                        qualified_hits.append(qt)
        if len(qualified_hits) == 1:
            return qualified_hits, False
        if len(qualified_hits) > 1:
            return [], True
        return _resolve_meaning_decl_hits(
            seg, ctx_decl, search_mods, sc, dot_owner_atoms=owner_shorts
        )

    while queue:
        cur_depth, ctx_decl, raw_text, active_vars = queue.popleft()
        masked = _mask_comments_and_strings_tolerant(raw_text)
        hm = _DECL_HEADER_RE.match(masked)
        after_name = masked[hm.end() :] if hm else masked
        own_members = set(get_member_types(ctx_decl).keys())
        known_members.update(own_members)
        bound_vars, bound_types, subtype_carriers = _extract_bound_vars(
            after_name, active_vars, ctx_decl
        )
        self_names = {
            ctx_decl.name,
            ctx_decl.full_name,
            ctx_decl.full_name.rsplit(".", 1)[-1],
        }
        scan_text = after_name + ("\n" + "\n".join(active_vars) if active_vars else "")
        search_mods = sc.transitive_import_modules(ctx_decl.module)
        can_open = depth is None or cur_depth < depth

        for match in _IDENT_RE.finditer(scan_text):
            tok = match.group(0)
            if tok.startswith("_root_."):
                tok = tok.removeprefix("_root_.")
            if not tok or tok.startswith("_"):
                continue
            # Leading-dot expressions (`(expr).det`, `x |>.run`, `·.run`, `"s".length`, `(.run)`,
            # or anonymous dot constructors `.step`): receiver type is unknown in source-only mode,
            # so record directly in `untracked_deps` rather than dropping via global `known_members`.
            if match.start() > 0 and scan_text[match.start() - 1] == ".":
                untracked.add(f".{tok}")
                continue
            parts = tok.split(".")
            if len(parts) == 1:
                if (
                    tok in _LEAN_MEANING_PRIMITIVES
                    or tok in bound_vars
                    or tok in own_members
                    or tok in self_names
                ):
                    continue
                if len(tok) == 1 and not tok.isupper():
                    continue
                # Structure-literal field assignment (`{ field := ... }`): defer check to `known_members`.
                after_tok = scan_text[match.end() : match.end() + 16].lstrip(" \t")
                is_field_assign = after_tok.startswith(":=")
                if not can_open:
                    if is_field_assign:
                        deferred_field_assigns.append(tok)
                    else:
                        untracked.add(tok)
                    continue
                targets = _resolve_meaning_decl(tok, ctx_decl, search_mods, sc)
                if not targets:
                    if is_field_assign:
                        deferred_field_assigns.append(tok)
                    else:
                        untracked.add(tok)
                else:
                    enqueue(cur_depth, targets)
            else:
                if tok in self_names or tok == ctx_decl.full_name:
                    continue
                head = parts[0]
                is_bound_dot = (
                    head in bound_vars
                    or head in own_members
                    or (len(head) == 1 and head.islower())
                )
                if is_bound_dot:
                    cur_types: set[str] | None = set(bound_types.get(head, ())) or None
                    cur_carriers: set[str] | None = set(subtype_carriers.get(head, ())) or None
                    for seg in parts[1:]:
                        if not cur_types:
                            untracked.add(f".{seg}")
                            continue
                        t_label = sorted(cur_types)[0].rsplit(".", 1)[-1]
                        if not can_open:
                            untracked.add(f"{t_label}.{seg}")
                            cur_types = None
                            cur_carriers = None
                            continue
                        direct_owners = frozenset(t.rsplit(".", 1)[-1] for t in cur_types)
                        seg_targets, is_amb = resolve_owner_segment(
                            seg, cur_types, direct_owners, ctx_decl, search_mods
                        )
                        if seg_targets:
                            non_self = [
                                t
                                for t in seg_targets
                                if (t.module, t.full_name) != (ctx_decl.module, ctx_decl.full_name)
                            ]
                            if non_self:
                                enqueue(cur_depth, non_self)
                            ret_head, ret_carrier = get_return_type(seg_targets[0])
                            cur_types = {ret_head} if ret_head else None
                            cur_carriers = {ret_carrier} if ret_carrier else None
                            continue
                        if is_amb:
                            untracked.add(f"{t_label}.{seg}")
                            cur_types = None
                            cur_carriers = None
                            continue

                        direct_decls, parent_owners, parent_decls = expand_owners(
                            cur_types, ctx_decl, search_mods
                        )
                        # Declared field/constructor of an in-scope owner type: tracked via the type decl.
                        matched_field: tuple[str | None, str | None] | None = None
                        for dd in direct_decls:
                            mtypes = get_member_types(dd)
                            if seg in mtypes:
                                enqueue(cur_depth, [dd])
                                matched_field = mtypes[seg]
                                break
                        if matched_field is not None:
                            fhead, fcarrier = matched_field
                            cur_types = {fhead} if fhead else None
                            cur_carriers = {fcarrier} if fcarrier else None
                            continue

                        # Follow `abbrev` RHS / `structure extends` parent owners if direct had 0 hits.
                        if parent_owners:
                            p_targets, p_amb = _resolve_meaning_decl_hits(
                                seg, ctx_decl, search_mods, sc, dot_owner_atoms=parent_owners
                            )
                            if p_targets:
                                non_self = [
                                    t
                                    for t in p_targets
                                    if (t.module, t.full_name) != (ctx_decl.module, ctx_decl.full_name)
                                ]
                                if non_self:
                                    enqueue(cur_depth, non_self)
                                ret_head, ret_carrier = get_return_type(p_targets[0])
                                cur_types = {ret_head} if ret_head else None
                                cur_carriers = {ret_carrier} if ret_carrier else None
                                continue
                            if p_amb:
                                untracked.add(f"{t_label}.{seg}")
                                cur_types = None
                                cur_carriers = None
                                continue
                            for pd in parent_decls:
                                mtypes = get_member_types(pd)
                                if seg in mtypes:
                                    enqueue(cur_depth, [pd])
                                    matched_field = mtypes[seg]
                                    break
                            if matched_field is not None:
                                fhead, fcarrier = matched_field
                                cur_types = {fhead} if fhead else None
                                cur_carriers = {fcarrier} if fcarrier else None
                                continue

                        # Core `Init` structure projections on a literally declared core type.
                        matched_core_owner = next(
                            (
                                owner
                                for owner in sorted(direct_owners)
                                if seg in _CORE_INIT_PROJECTIONS.get(owner, ())
                            ),
                            None,
                        )
                        if matched_core_owner is not None:
                            if matched_core_owner == "Subtype" and seg == "val" and cur_carriers:
                                cur_types = cur_carriers
                                cur_carriers = None
                            else:
                                cur_types = None
                                cur_carriers = None
                            continue

                        untracked.add(f"{t_label}.{seg}")
                        cur_types = None
                        cur_carriers = None
                    continue

                targets, is_amb = (
                    _resolve_meaning_decl_hits(tok, ctx_decl, search_mods, sc)
                    if can_open
                    else ([], False)
                )
                if targets:
                    enqueue(cur_depth, targets)
                    continue
                if is_amb:
                    untracked.add(tok)
                    continue
                if can_open and len(parts) == 2:
                    _, parent_owners, _ = expand_owners({head}, ctx_decl, search_mods)
                    if parent_owners:
                        p_targets, _ = _resolve_meaning_decl_hits(
                            parts[1], ctx_decl, search_mods, sc, dot_owner_atoms=parent_owners
                        )
                        if p_targets:
                            enqueue(cur_depth, p_targets)
                            continue
                if len(parts) == 2 and (head, parts[1]) in _CORE_INIT_QUALIFIED:
                    continue
                untracked.add(tok)

    for seg in deferred_field_assigns:
        if seg not in known_members:
            untracked.add(seg)

    discovered.sort(key=lambda item: (item[0], item[1].full_name, item[1].file, item[1].start_line))
    return discovered, sorted(untracked)


def _decl_meaning_text(decl: LeanDecl, sc: SourceCache) -> str:
    body = decl.raw_text or decl.body_preview or decl.signature
    av = sc.active_section_vars(decl)
    if not av:
        return body
    return "\n".join(f"variable {v}" for v in av) + "\n" + body


def compute_entry_meaning_hash(
    entry: dict,
    ctx: AssuranceContext | None,
    module_cache: dict[str, ParsedModule | None] | None,
    root: Path,
    *,
    depth: int | None = None,
    source_cache: SourceCache | None = None,
    seed_decls: Sequence[LeanDecl] | None = None,
    primary_mod: str | None = None,
) -> dict:
    """Compute the meaning-hash record for `entry` over its full transitive import closure."""
    sc = source_cache if source_cache is not None else SourceCache(root, module_cache)
    cand_modules = list(entry.get("candidate_modules") or [])
    if primary_mod is None:
        if sc.rev is None and ctx is not None:
            primary_mod = ctx.resolve_entry_module(entry)
        else:
            primary_mod = entry.get("module") or ""

    resolved_decls: list[LeanDecl] = []
    unresolved_theorems: list[str] = []
    if seed_decls is not None:
        resolved_decls = list(seed_decls)
        if not primary_mod and resolved_decls:
            primary_mod = resolved_decls[0].module
    else:
        resolved_primary = primary_mod
        for thm in entry.get("theorems") or ():
            decl = _resolve_meaning_theorem_decl(thm, resolved_primary, cand_modules, sc)
            if decl is not None:
                resolved_decls.append(decl)
                if not primary_mod:
                    primary_mod = decl.module
                resolved_primary = decl.module
            else:
                unresolved_theorems.append(thm)

    resolved = bool(resolved_decls) and not unresolved_theorems
    if not resolved_decls:
        return {
            "id": entry["id"],
            "theorem": (entry.get("theorems") or [""])[0],
            "theorems": list(entry.get("theorems") or []),
            "module": primary_mod or "",
            "resolved": False,
            "unresolved_theorems": unresolved_theorems or list(entry.get("theorems") or []),
            "meaning_hash": "",
            "short_hash": "",
            "sig_hash": "",
            "deps": {},
            "untracked_deps": [],
            "depth": depth,
        }

    sigs = [d.raw_text or d.signature for d in resolved_decls]
    active_vars: list[str] = []
    for d in resolved_decls:
        active_vars.extend(sc.active_section_vars(d))

    discovered, untracked = open_meaning_definitions(resolved_decls, sc, depth=depth)
    opened_pairs = [(d.full_name, _decl_meaning_text(d, sc)) for _, d in discovered]
    mh = compute_meaning_hash(sigs, active_vars, opened_pairs, untracked_deps=untracked)
    return {
        "id": entry["id"],
        "theorem": resolved_decls[0].full_name,
        "theorems": [d.full_name for d in resolved_decls],
        "module": primary_mod or resolved_decls[0].module,
        "resolved": resolved,
        "unresolved_theorems": unresolved_theorems,
        "meaning_hash": mh["meaning_hash"],
        "short_hash": mh["short_hash"],
        "sig_hash": mh["sig_hash"],
        "deps": mh["deps"],
        "untracked_deps": mh["untracked_deps"],
        "depth": depth,
    }


def load_meaning_hashes(path: Path) -> dict:
    """Load an external meaning-hash JSON snapshot written by `--write-hashes`."""
    if not path.is_file():
        raise ValueError(f"Meaning-hashes file not found: {path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON in meaning-hashes file {path}: {exc}") from exc
    if not isinstance(data, dict) or data.get("schema_version") != MEANING_HASH_SCHEMA_VERSION:
        raise ValueError(
            f"Unsupported meaning-hashes schema in {path} (expected schema_version={MEANING_HASH_SCHEMA_VERSION})"
        )
    if not isinstance(data.get("entries"), dict):
        raise ValueError(f"Invalid meaning-hashes entries map in {path}")
    return data


def save_meaning_hashes(path: Path, entries_map: Mapping[str, Mapping], depth: int | None) -> None:
    """Write a deterministic external meaning-hash snapshot to `path`."""
    payload = {
        "schema_version": MEANING_HASH_SCHEMA_VERSION,
        "depth": depth,
        "entries": {
            slug: {
                "theorem": str(row.get("theorem", "")),
                "module": str(row.get("module", "")),
                "resolved": bool(row.get("resolved", True)),
                "meaning_hash": str(row.get("meaning_hash", "")),
                "sig_hash": str(row.get("sig_hash", "")),
                "deps": {k: str(v) for k, v in sorted((row.get("deps") or {}).items())},
                "untracked_deps": sorted(set(str(u) for u in (row.get("untracked_deps") or ()))),
            }
            for slug, row in sorted(entries_map.items())
        },
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _parse_registry_entry_from_text(text: str, rel: str, slug: str) -> dict | None:
    """Parse one `register_result` block by `slug` from historical registry source text."""
    masked_file = rr.mask_comments_and_strings(text)
    imports = [
        m.group(1)
        for m in re.finditer(
            r"^(?:public\s+)?import\s+(CslibFrontier\.[A-Za-z0-9_.]+)", masked_file, re.M
        )
    ]
    matches = list(re.finditer(r'^register_result\s+"[^"]*"\s+where\b', masked_file, re.M))
    for idx, match in enumerate(matches):
        start = match.start()
        id_m = rr.REGISTER_CMD_RE.match(text, start)
        if not id_m or id_m.group(1) != slug:
            continue
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        masked = masked_file[start:end]
        thms_m = re.search(r"\btheorems\s*:=\s*\[([^\]]*)\]", masked, re.S)
        if not thms_m:
            return None
        theorems = [tok.strip() for tok in thms_m.group(1).split(",") if tok.strip()]
        return {
            "id": slug,
            "module": imports[0] if len(imports) == 1 else "",
            "candidate_modules": imports,
            "theorems": theorems,
            "registry_file": rel,
        }
    return None


def _registry_review_lines(root: Path, entry: dict) -> list[int]:
    """Return 1-based line numbers of explicit review fields for the audit baseline."""
    if entry.get("source_review", "recorded") == "recorded":
        return []
    reg_file = entry.get("registry_file")
    start_line = entry.get("registry_line")
    if not reg_file or not isinstance(start_line, int) or start_line < 1:
        return []
    path = root / reg_file
    if not path.is_file():
        return []
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    if start_line > len(raw_lines):
        return []
    end_line = len(raw_lines)
    for ln in range(start_line + 1, len(raw_lines) + 1):
        if rr.REGISTER_CMD_RE.match(raw_lines[ln - 1]):
            end_line = ln - 1
            break
    block_lines = list(range(start_line, end_line + 1))

    target: list[int] = []
    in_review_note = False
    awaiting_review_note_str = False
    unescaped_quote_re = re.compile(r'(?<!\\)(?:\\\\)*"')
    field_assign_re = re.compile(r"^\s*[A-Za-z_][A-Za-z0-9_]*\s*:=")
    for ln in block_lines:
        line = raw_lines[ln - 1]
        if not in_review_note and awaiting_review_note_str:
            stripped = line.strip()
            if not stripped or stripped.startswith("--"):
                continue
            if field_assign_re.match(line):
                awaiting_review_note_str = False
            else:
                target.append(ln)
                unescaped = len(unescaped_quote_re.findall(line))
                if unescaped > 0:
                    awaiting_review_note_str = False
                    if (unescaped % 2) == 1:
                        in_review_note = True
                    else:
                        code_part = line.split("--", 1)[0].rstrip()
                        if code_part.endswith("++"):
                            awaiting_review_note_str = True
                continue
        if re.match(r"^\s*review\s*:=", line):
            target.append(ln)
            in_review_note = False
            awaiting_review_note_str = False
        elif re.match(r"^\s*reviewNote\s*:=", line):
            target.append(ln)
            # Multi-line string literal if an odd number of unescaped quotes appear,
            # or next-line string literal if `reviewNote :=` has no opening quote yet.
            unescaped = len(unescaped_quote_re.findall(line))
            if unescaped == 0:
                in_review_note = False
                awaiting_review_note_str = True
            elif (unescaped % 2) == 1:
                in_review_note = True
                awaiting_review_note_str = False
            else:
                in_review_note = False
                code_part = line.split("--", 1)[0].rstrip()
                awaiting_review_note_str = code_part.endswith("++")
        elif in_review_note:
            target.append(ln)
            if len(unescaped_quote_re.findall(line)) % 2 == 1:
                in_review_note = False
                code_part = line.split("--", 1)[0].rstrip()
                awaiting_review_note_str = code_part.endswith("++")
    return target


def _find_audit_commit(
    entry: dict, root: Path, git_store: _GitObjectStore
) -> tuple[str | None, str, str | None]:
    """Determine `(commit_sha, baseline_source, error_note)` for an audited entry.

    1. Check `review_note` for explicit 7–40 hex git commit SHAs that are ancestors of `HEAD`
       (rejecting unmerged PR-branch commits so local checkouts match CI clones) and pick the
       newest matching ancestor commit. Digit-only abbreviations require the `commit <SHA>`
       spelling and a unique matching commit object.
    2. Otherwise use `git blame` on the entry's `review`/`reviewNote` lines.
    """
    note = entry.get("review_note") or ""
    ancestor_shas: list[str] = []
    for match in _COMMIT_SHA_RE.finditer(note):
        prefix = note[max(0, match.start() - 24) : match.start()]
        if _SKIP_SHA_PREFIX_RE.search(prefix):
            continue
        tok = match.group(0)
        if tok.isdigit() and len(tok) < 40:
            if not _EXPLICIT_COMMIT_PREFIX_RE.search(note, 0, match.start()):
                continue
            sha = git_store.resolve_commit_abbreviation(tok)
        else:
            sha = git_store.resolve_commit(tok)
        if sha is not None and git_store.is_ancestor(sha, "HEAD"):
            ancestor_shas.append(sha)
    if ancestor_shas:
        return git_store.newest_commit(ancestor_shas), "review_note", None

    reg_file = entry.get("registry_file")
    if not reg_file:
        return None, "missing_registry_file", "entry has no registry_file for git history lookup"
    target_lines = _registry_review_lines(root, entry)
    if not target_lines:
        return None, "missing_review_lines", f"could not locate review lines in {reg_file}"
    blame = git_store.blame_file(reg_file)
    if not blame:
        return None, "no_git_history", f"no git blame history available for {reg_file}"

    hits = [blame[ln] for ln in target_lines if ln in blame]
    if not hits:
        return None, "no_git_history", f"review lines not covered by git blame in {reg_file}"
    if any(sha == "0" * 40 for sha, _, _ in hits):
        return None, "uncommitted", f"uncommitted review record in {reg_file}"

    chosen = git_store.newest_commit([sha for sha, _, _ in hits])
    chosen_boundary = any(boundary for sha, _, boundary in hits if sha == chosen)
    if chosen_boundary and git_store.is_shallow():
        return (
            None,
            "shallow_boundary",
            "shallow git clone reached boundary commit; fetch full history (`fetch-depth: 0`)",
        )
    return chosen, "registry_blame", None


def _compare_meaning_records(
    entry: dict,
    live: Mapping,
    base: Mapping | None,
    *,
    baseline_commit: str | None = None,
    baseline_source: str = "",
    note: str = "",
    depth_mismatch: bool = False,
    baseline_depth: int | None = None,
) -> dict:
    """Compare `live` vs `base` meaning-hash records and produce an honest status row."""
    review_status = entry.get("review_status") or entry.get("source_review") or "recorded"
    live_untracked = list(live.get("untracked_deps") or [])
    base_untracked = list(base.get("untracked_deps") or []) if base is not None else []
    combined_untracked = sorted(set(live_untracked) | set(base_untracked))

    sig_changed = False
    changed_deps: list[str] = []
    added_deps: list[str] = []
    removed_deps: list[str] = []
    changed_components: list[str] = []

    if not live.get("resolved", False):
        status = "unresolvable"
        if not note:
            missing = ", ".join(live.get("unresolved_theorems") or ())
            note = f"could not resolve theorem(s) at HEAD: {missing}" if missing else "unresolvable at HEAD"
    elif base is None or not base.get("resolved", False):
        status = "missing_at_baseline"
        if not note:
            note = "theorem or module not found at baseline commit"
    elif depth_mismatch:
        status = "stale"
        changed_components = [f"depth {live.get('depth')} ≠ baseline depth {baseline_depth}"]
    elif live.get("meaning_hash") != base.get("meaning_hash"):
        status = "stale"
        sig_changed = live.get("sig_hash") != base.get("sig_hash")
        if sig_changed:
            changed_components.append("signature")
        live_deps = dict(live.get("deps") or {})
        base_deps = dict(base.get("deps") or {})
        for dep_name in sorted(set(live_deps) | set(base_deps)):
            in_live = dep_name in live_deps
            in_base = dep_name in base_deps
            if in_live and in_base:
                if live_deps[dep_name] != base_deps[dep_name]:
                    changed_deps.append(dep_name)
                    changed_components.append(dep_name)
            elif in_live:
                added_deps.append(dep_name)
                changed_components.append(f"+{dep_name}")
            else:
                removed_deps.append(dep_name)
                changed_components.append(f"-{dep_name}")
        if not changed_components:
            changed_components.append("meaning_hash")
    elif combined_untracked:
        status = "unchanged_partial"
    else:
        status = "fresh"

    base_hash = str(base.get("meaning_hash", "")) if base is not None else ""
    return {
        "id": entry["id"],
        "status": status,
        "review_status": review_status,
        "theorem": live.get("theorem") or (entry.get("theorems") or [""])[0],
        "module": live.get("module") or entry.get("module") or "",
        "baseline_commit": baseline_commit,
        "baseline_source": baseline_source,
        "live_hash": str(live.get("meaning_hash", "")),
        "live_short": str(live.get("short_hash", "")),
        "baseline_hash": base_hash,
        "baseline_short": base_hash[:16],
        "tracked_dep_count": len(live.get("deps") or {}),
        "untracked_deps": combined_untracked,
        "changed_components": changed_components,
        "signature_changed": sig_changed,
        "changed_deps": changed_deps,
        "added_deps": added_deps,
        "removed_deps": removed_deps,
        "note": note,
    }


def _compute_baseline_hash_at_commit(
    entry: dict,
    rev: str,
    root: Path,
    git_store: _GitObjectStore,
    base_caches: dict[str, SourceCache],
    *,
    depth: int | None,
) -> dict:
    base_sc = base_caches.get(rev)
    if base_sc is None:
        base_sc = SourceCache(root, rev=rev, git_store=git_store)
        base_caches[rev] = base_sc

    base = compute_entry_meaning_hash(entry, None, None, root, depth=depth, source_cache=base_sc)
    if base["resolved"]:
        return base

    # If module or theorem name changed since `rev`, inspect the registry file at `rev`.
    reg_file = entry.get("registry_file")
    if reg_file:
        hist_text = git_store.read_text(rev, reg_file)
        if hist_text is not None:
            hist_entry = _parse_registry_entry_from_text(hist_text, reg_file, entry["id"])
            if hist_entry is not None:
                hist_base = compute_entry_meaning_hash(
                    hist_entry, None, None, root, depth=depth, source_cache=base_sc
                )
                if hist_base["resolved"]:
                    return hist_base
    return base


def check_meaning_staleness(
    entries: Sequence[dict],
    root: Path,
    *,
    ctx: AssuranceContext | None = None,
    since: str | None = None,
    hashes_file: Path | None = None,
    depth: int | None = None,
    selected_entries: Sequence[dict] | None = None,
    module_cache: dict[str, ParsedModule | None] | None = None,
) -> dict:
    """Compare live meaning hashes against recorded audit commits, `--since REF`, or `--hashes-file`."""
    if since is not None and hashes_file is not None:
        raise ValueError("--since and --hashes-file are mutually exclusive")

    target_entries = (
        list(selected_entries)
        if selected_entries is not None
        else sorted(entries, key=lambda e: e["id"])
    )
    scoped = selected_entries is not None

    baseline_snapshot: dict | None = None
    baseline_depth: int | None = None
    eff_depth = depth
    if hashes_file is not None:
        baseline_mode = "hashes_file"
        baseline_snapshot = load_meaning_hashes(hashes_file)
        baseline_depth = baseline_snapshot.get("depth")
        if eff_depth is None:
            eff_depth = baseline_depth
        baseline_ref = str(hashes_file)
    elif since is not None:
        baseline_mode = "since"
        baseline_ref = since
    else:
        baseline_mode = "recorded_audit_commit"
        baseline_ref = ""

    buckets: dict[str, list[dict]] = {
        "stale": [],
        "fresh": [],
        "unchanged_partial": [],
        "unaudited": [],
        "missing_at_baseline": [],
        "unresolvable": [],
    }
    removed: list[dict] = []
    shallow_repo = False

    with _GitObjectStore(root) as git_store:
        shallow_repo = git_store.is_shallow()
        since_sha: str | None = None
        if baseline_mode == "since":
            since_sha = git_store.resolve_commit(since or "")
            if since_sha is None:
                raise ValueError(f"Unknown git commit ref for --since: {since!r}")
            baseline_ref = since_sha

        live_sc = SourceCache(root, module_cache)
        base_caches: dict[str, SourceCache] = {}

        def make_unaudited(
            entry: dict, live: Mapping | None, bsrc: str, note: str
        ) -> dict:
            review_status = entry.get("review_status") or entry.get("source_review") or "recorded"
            return {
                "id": entry["id"],
                "status": "unaudited",
                "review_status": review_status,
                "theorem": (live["theorem"] if live else (entry.get("theorems") or [""])[0]),
                "module": (live["module"] if live else (entry.get("module") or "")),
                "baseline_commit": None,
                "baseline_source": bsrc,
                "live_hash": (str(live["meaning_hash"]) if live else ""),
                "live_short": (str(live["short_hash"]) if live else ""),
                "baseline_hash": "",
                "baseline_short": "",
                "tracked_dep_count": (len(live["deps"]) if live else 0),
                "untracked_deps": (list(live["untracked_deps"]) if live else []),
                "changed_components": [],
                "signature_changed": False,
                "changed_deps": [],
                "added_deps": [],
                "removed_deps": [],
                "note": note,
            }

        for entry in target_entries:
            review_status = entry.get("review_status") or entry.get("source_review") or "recorded"

            if baseline_mode == "recorded_audit_commit":
                if review_status == "recorded":
                    live = (
                        compute_entry_meaning_hash(
                            entry, ctx, None, root, depth=eff_depth, source_cache=live_sc
                        )
                        if scoped
                        else None
                    )
                    buckets["unaudited"].append(
                        make_unaudited(
                            entry, live, "", "review_status is recorded (no audit commit recorded)"
                        )
                    )
                    continue

                live = compute_entry_meaning_hash(
                    entry, ctx, None, root, depth=eff_depth, source_cache=live_sc
                )
                commit_sha, bsrc, err_note = _find_audit_commit(entry, root, git_store)
                if commit_sha is None:
                    row = _compare_meaning_records(
                        entry, live, None, baseline_commit=None, baseline_source=bsrc, note=err_note or ""
                    )
                    buckets[row["status"]].append(row)
                    continue
                base = _compute_baseline_hash_at_commit(
                    entry, commit_sha, root, git_store, base_caches, depth=eff_depth
                )
                row = _compare_meaning_records(
                    entry, live, base, baseline_commit=commit_sha, baseline_source=bsrc
                )
                buckets[row["status"]].append(row)

            elif baseline_mode == "since":
                assert since_sha is not None
                live = compute_entry_meaning_hash(
                    entry, ctx, None, root, depth=eff_depth, source_cache=live_sc
                )
                base = _compute_baseline_hash_at_commit(
                    entry, since_sha, root, git_store, base_caches, depth=eff_depth
                )
                row = _compare_meaning_records(
                    entry, live, base, baseline_commit=since_sha, baseline_source="since"
                )
                buckets[row["status"]].append(row)

            else:
                assert baseline_snapshot is not None
                live = compute_entry_meaning_hash(
                    entry, ctx, None, root, depth=eff_depth, source_cache=live_sc
                )
                stored = baseline_snapshot["entries"].get(entry["id"])
                if stored is None:
                    buckets["unaudited"].append(
                        make_unaudited(entry, live, "hashes_file", "entry absent from hashes file")
                    )
                    continue
                row = _compare_meaning_records(
                    entry,
                    live,
                    stored,
                    baseline_commit=None,
                    baseline_source="hashes_file",
                    depth_mismatch=(eff_depth != baseline_depth),
                    baseline_depth=baseline_depth,
                )
                buckets[row["status"]].append(row)

    if baseline_mode == "hashes_file" and baseline_snapshot is not None and not scoped:
        live_ids = {e["id"] for e in entries}
        for slug, stored in sorted(baseline_snapshot["entries"].items()):
            if slug not in live_ids:
                removed.append({
                    "id": slug,
                    "theorem": stored.get("theorem", ""),
                    "module": stored.get("module", ""),
                    "baseline_hash": stored.get("meaning_hash", ""),
                    "baseline_short": str(stored.get("meaning_hash", ""))[:16],
                })

    return {
        "schema_version": MEANING_HASH_SCHEMA_VERSION,
        "baseline_mode": baseline_mode,
        "baseline_ref": baseline_ref,
        "shallow_repo": shallow_repo,
        "depth": eff_depth,
        "checked": len(target_entries),
        "counts": {k: len(v) for k, v in buckets.items()},
        **buckets,
        "removed": removed,
    }


def render_meaning_hash_text(rows: Sequence[Mapping]) -> str:
    lines: list[str] = []
    for row in rows:
        if not row.get("resolved", False):
            lines.append(
                f"{row['id']}  UNRESOLVABLE  module={row.get('module') or '(unknown)'}  "
                f"missing={', '.join(row.get('unresolved_theorems') or ())}"
            )
            continue
        deps = row.get("deps") or {}
        untracked = row.get("untracked_deps") or []
        depth_label = "full transitive" if row.get("depth") is None else f"depth {row['depth']}"
        lines.append(
            f"{row['id']}  hash={row['short_hash']}  sig={row['sig_hash']}  "
            f"tracked_deps={len(deps)}  untracked={len(untracked)}  ({depth_label})"
        )
        lines.append(f"  module: {row['module']}")
        lines.append(f"  theorems: {', '.join(row.get('theorems') or [row['theorem']])}")
        if deps:
            dep_preview = ", ".join(sorted(deps.keys())[:20])
            more = f" (+{len(deps) - 20} more)" if len(deps) > 20 else ""
            lines.append(f"  tracked deps ({len(deps)}): {dep_preview}{more}")
        if untracked:
            un_preview = ", ".join(untracked[:20])
            more = f" (+{len(untracked) - 20} more)" if len(untracked) > 20 else ""
            lines.append(f"  untracked deps ({len(untracked)}): {un_preview}{more}")
        else:
            lines.append(
                "  untracked deps (0): all referenced identifiers resolved "
                "(implicit typeclass instances and notation macros are not tracked in source-only mode)"
            )
    return "\n".join(lines)


def _format_staleness_badge(row: Mapping) -> str:
    status = row["status"]
    if status == "fresh":
        return "fresh"
    if status == "unchanged_partial":
        untracked = row.get("untracked_deps") or []
        sample = ", ".join(untracked[:5])
        more = f", +{len(untracked) - 5}" if len(untracked) > 5 else ""
        return f"unchanged ({len(untracked)} untracked: {sample}{more})"
    if status == "stale":
        comps = ", ".join((row.get("changed_components") or [])[:6])
        return f"stale ({comps})" if comps else "stale"
    return status


def _staleness_by_id(report: Mapping) -> dict[str, dict]:
    return {
        row["id"]: row
        for bucket in (
            "stale",
            "fresh",
            "unchanged_partial",
            "unaudited",
            "missing_at_baseline",
            "unresolvable",
        )
        for row in report.get(bucket) or ()
    }


def _attach_queue_staleness(queue: list[dict], staleness_by_id: Mapping[str, Mapping]) -> None:
    for row in queue:
        if row["id"] in staleness_by_id:
            st = staleness_by_id[row["id"]]
            row["staleness"] = {
                "status": st["status"],
                "label": _format_staleness_badge(st),
                "baseline_commit": st.get("baseline_commit"),
                "changed_components": list(st.get("changed_components") or []),
                "untracked_count": len(st.get("untracked_deps") or []),
            }


def render_staleness_report(report: Mapping, *, detailed: bool = False) -> str:
    mode_labels = {
        "recorded_audit_commit": "recorded audit commits",
        "since": f"git commit {report['baseline_ref'][:12]}",
        "hashes_file": f"external snapshot {report['baseline_ref']}",
    }
    depth_label = "full transitive" if report.get("depth") is None else f"depth {report['depth']}"
    counts = report["counts"]
    lines = [
        f"Meaning-hash staleness report (baseline: {mode_labels.get(report['baseline_mode'], report['baseline_mode'])}, closure: {depth_label})",
        (
            f"Checked: {report['checked']} | stale: {counts['stale']} | fresh: {counts['fresh']} | "
            f"unchanged_partial: {counts['unchanged_partial']} | unaudited: {counts['unaudited']} | "
            f"missing_at_baseline: {counts['missing_at_baseline']} | unresolvable: {counts['unresolvable']}"
        ),
    ]
    if report.get("shallow_repo") and report["baseline_mode"] == "recorded_audit_commit":
        lines.append(
            "WARNING: shallow git repository detected; recorded audit commits beyond the shallow "
            "boundary cannot be resolved (re-fetch with `fetch-depth: 0`)."
        )

    def fmt_row(row: Mapping) -> str:
        base_tag = ""
        if row.get("baseline_commit"):
            src = f" ({row['baseline_source']})" if row.get("baseline_source") else ""
            base_tag = f" @ {row['baseline_commit'][:12]}{src}"
        badge = _format_staleness_badge(row)
        hashes = ""
        if row.get("live_short"):
            hashes = f" live={row['live_short']}"
            if row.get("baseline_short"):
                hashes += f" base={row['baseline_short']}"
        extra = f" — {row['note']}" if row.get("note") else ""
        return f"- {row['id']} [{row['review_status']}]{base_tag}: {badge}{hashes}{extra}"

    if report["stale"]:
        lines.append("")
        lines.append(f"Stale ({len(report['stale'])}):")
        for row in report["stale"]:
            lines.append(fmt_row(row))

    if report["unresolvable"]:
        lines.append("")
        lines.append(f"Unresolvable ({len(report['unresolvable'])}):")
        for row in report["unresolvable"]:
            lines.append(fmt_row(row))

    if report["missing_at_baseline"]:
        lines.append("")
        lines.append(f"Missing at baseline ({len(report['missing_at_baseline'])}):")
        for row in report["missing_at_baseline"]:
            lines.append(fmt_row(row))

    if detailed or report["checked"] <= 25:
        for heading, key in (
            ("Unchanged (partial — untracked dependencies present)", "unchanged_partial"),
            ("Fresh (0 untracked dependencies)", "fresh"),
            ("Unaudited", "unaudited"),
        ):
            if report[key]:
                lines.append("")
                lines.append(f"{heading} ({len(report[key])}):")
                for row in report[key]:
                    lines.append(fmt_row(row))
    elif report["unchanged_partial"]:
        lines.append("")
        lines.append(
            f"Unchanged on tracked definitions with untracked external/Mathlib/Cslib identifiers: "
            f"{len(report['unchanged_partial'])} (not marked fresh; pass `--json` or `--id <slug>` "
            "to inspect `untracked_deps`)."
        )

    if report.get("removed"):
        lines.append("")
        lines.append(f"Removed since snapshot ({len(report['removed'])}):")
        for row in report["removed"]:
            lines.append(f"- {row['id']} (baseline={row['baseline_short']})")

    return "\n".join(lines)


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
    staleness: Mapping | None = None,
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
        {"file": f, "count": len(ctx.projection_chains[f]) if isinstance(ctx.projection_chains[f], list) else ctx.projection_chains[f]}
        for f in involved_files
        if f in ctx.projection_chains and ctx.projection_chains[f]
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
    meaning_rec = compute_entry_meaning_hash(
        entry,
        ctx,
        module_cache,
        root,
        depth=None,
        seed_decls=seed_decls if len(seed_decls) == len(entry["theorems"]) else None,
        primary_mod=primary_mod,
    )
    meaning_block: dict = {
        "meaning_hash": meaning_rec["meaning_hash"],
        "short_hash": meaning_rec["short_hash"],
        "sig_hash": meaning_rec["sig_hash"],
        "tracked_dep_count": len(meaning_rec["deps"]),
        "untracked_deps": meaning_rec["untracked_deps"],
    }
    if staleness is not None:
        meaning_block["staleness"] = dict(staleness)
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
        "meaning_hash": meaning_block,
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
    top_rows = ranked[:top]
    for idx, row in enumerate(top_rows, 1):
        row["rank"] = idx
    return top_rows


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
    mh = packet.get("meaning_hash")
    if isinstance(mh, dict) and mh.get("short_hash"):
        un_cnt = len(mh.get("untracked_deps") or [])
        mh_detail = (
            f"`{mh['short_hash']}` ({mh.get('tracked_dep_count', 0)} tracked def(s), "
            f"{un_cnt} untracked identifier(s))"
        )
        st = mh.get("staleness")
        if isinstance(st, dict) and st.get("status"):
            mh_detail += f" · status: `{_format_staleness_badge(st)}`"
        lines.append(f"- **Meaning hash:** {mh_detail}")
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
    has_staleness = any("staleness" in row for row in queue)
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
    ]
    if has_staleness:
        lines.extend([
            "| Rank | Score | Result ID | Area / Topic | Review | Staleness | Reach | Priority signals |",
            "|---:|---:|---|---|---|---|---:|---|",
        ])
    else:
        lines.extend([
            "| Rank | Score | Result ID | Area / Topic | Review | Reach | Priority signals |",
            "|---:|---:|---|---|---|---:|---|",
        ])
    for row in queue:
        signals = "; ".join(row["reasons"])
        if has_staleness:
            st_label = (row.get("staleness") or {}).get("label", "—")
            lines.append(
                f"| {row['rank']} | {row['priority_score']} | `{row['id']}` — {row['title']} | "
                f"{row['area']} / {row['canonical_topic']} | `{row['review_status']}` | "
                f"`{st_label}` | {row['downstream_reach']} | {signals} |"
            )
        else:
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
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--id", dest="result_id", help="registered result slug (e.g. fglss-...)")
    target.add_argument("--theorem", help="full or short Lean theorem identifier")
    target.add_argument("--module", help="defining Lean module name or relative file path")
    target.add_argument(
        "--queue",
        action="store_true",
        help="rank highest-impact headlines awaiting human source verification",
    )
    action = parser.add_mutually_exclusive_group()
    action.add_argument(
        "--meaning-hash",
        action="store_true",
        help="compute deterministic meaning hash(es) over the full transitive import closure",
    )
    action.add_argument(
        "--check-stale",
        action="store_true",
        help="check headline meaning hashes against recorded audit commits, --since REF, or --hashes-file",
    )
    action.add_argument(
        "--write-hashes",
        type=Path,
        metavar="PATH",
        help="write a meaning-hash JSON snapshot to PATH (external/CI file; never committed)",
    )
    baseline = parser.add_mutually_exclusive_group()
    baseline.add_argument(
        "--since",
        metavar="REF",
        help="git commit/ref baseline for --check-stale (or informational staleness on --queue)",
    )
    baseline.add_argument(
        "--hashes-file",
        type=Path,
        metavar="PATH",
        help="external JSON snapshot baseline for --check-stale (or informational staleness on --queue)",
    )
    parser.add_argument(
        "--fail-on-stale",
        action="store_true",
        help="with --check-stale, exit 1 if any headline is stale",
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
        default=None,
        help="definition recursion depth (default: 2 for packets; full transitive closure for meaning hashes)",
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

    has_selector = any(x is not None for x in (args.result_id, args.theorem, args.module))
    has_action = bool(args.meaning_hash or args.check_stale or args.write_hashes is not None)
    if not has_selector and not args.queue and not has_action:
        parser.error(
            "Specify one of --id, --theorem, --module, --queue, --meaning-hash, --check-stale, or --write-hashes"
        )
    if args.queue and has_action:
        parser.error("--queue cannot be combined with --meaning-hash, --check-stale, or --write-hashes")
    if args.compiled and args.from_source:
        parser.error("--compiled and --from-source are mutually exclusive")
    if args.top < 1:
        parser.error("--top must be at least 1")
    if args.depth is not None and args.depth < 0:
        parser.error("--depth must be non-negative")
    if args.fail_on_stale and not args.check_stale:
        parser.error("--fail-on-stale requires --check-stale")
    if (args.since is not None or args.hashes_file is not None) and (
        args.meaning_hash or args.write_hashes is not None
    ):
        parser.error("--since and --hashes-file cannot be combined with --meaning-hash or --write-hashes")

    exit_code = 0
    try:
        entries, mode = load_registry_entries(
            root, require_compiled=args.compiled, prefer_source=args.from_source
        )
        ctx = AssuranceContext(root)
        module_cache: dict[str, ParsedModule | None] = {}

        if args.meaning_hash:
            selected = (
                select_entries(
                    entries,
                    result_id=args.result_id,
                    theorem=args.theorem,
                    module=args.module,
                    module_cache=module_cache,
                    root=root,
                )
                if has_selector
                else sorted(entries, key=lambda e: e["id"])
            )
            sc = SourceCache(root, module_cache)
            rows = [
                compute_entry_meaning_hash(
                    entry, ctx, None, root, depth=args.depth, source_cache=sc
                )
                for entry in selected
            ]
            if args.json:
                payload = (
                    rows[0]
                    if (args.result_id is not None and len(rows) == 1)
                    else {
                        "schema_version": MEANING_HASH_SCHEMA_VERSION,
                        "registry_mode": mode,
                        "depth": args.depth,
                        "entries": rows,
                    }
                )
                rendered = json.dumps(payload, indent=2, ensure_ascii=False)
            else:
                rendered = render_meaning_hash_text(rows)

        elif args.write_hashes is not None:
            selected = (
                select_entries(
                    entries,
                    result_id=args.result_id,
                    theorem=args.theorem,
                    module=args.module,
                    module_cache=module_cache,
                    root=root,
                )
                if has_selector
                else sorted(entries, key=lambda e: e["id"])
            )
            sc = SourceCache(root, module_cache)
            entries_map = {
                entry["id"]: compute_entry_meaning_hash(
                    entry, ctx, None, root, depth=args.depth, source_cache=sc
                )
                for entry in selected
            }
            save_meaning_hashes(args.write_hashes, entries_map, args.depth)
            summary = {
                "schema_version": MEANING_HASH_SCHEMA_VERSION,
                "written": str(args.write_hashes),
                "depth": args.depth,
                "count": len(entries_map),
            }
            rendered = (
                json.dumps(summary, indent=2, ensure_ascii=False)
                if args.json
                else f"Wrote {len(entries_map)} meaning hash(es) to {args.write_hashes}"
            )

        elif args.check_stale:
            selected = (
                select_entries(
                    entries,
                    result_id=args.result_id,
                    theorem=args.theorem,
                    module=args.module,
                    module_cache=module_cache,
                    root=root,
                )
                if has_selector
                else None
            )
            report = check_meaning_staleness(
                entries,
                root,
                ctx=ctx,
                since=args.since,
                hashes_file=args.hashes_file,
                depth=args.depth,
                selected_entries=selected,
                module_cache=module_cache,
            )
            if args.fail_on_stale and report["stale"]:
                exit_code = 1
            if args.json:
                rendered = json.dumps(report, indent=2, ensure_ascii=False)
            else:
                rendered = render_staleness_report(report, detailed=has_selector)

        elif args.queue and not args.emit_packets:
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
            if args.since is not None or args.hashes_file is not None:
                by_id = {e["id"]: e for e in entries}
                top_entries = [by_id[row["id"]] for row in queue]
                st_report = check_meaning_staleness(
                    entries,
                    root,
                    ctx=ctx,
                    since=args.since,
                    hashes_file=args.hashes_file,
                    depth=args.depth,
                    selected_entries=top_entries,
                    module_cache=module_cache,
                )
                _attach_queue_staleness(queue, _staleness_by_id(st_report))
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
            packet_depth = 2 if args.depth is None else args.depth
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
            st_by_id: dict[str, dict] = {}
            if args.since is not None or args.hashes_file is not None:
                st_report = check_meaning_staleness(
                    entries,
                    root,
                    ctx=ctx,
                    since=args.since,
                    hashes_file=args.hashes_file,
                    depth=None,
                    selected_entries=chosen,
                    module_cache=module_cache,
                )
                st_by_id = _staleness_by_id(st_report)
            packets = [
                build_packet(
                    entry,
                    ctx,
                    module_cache,
                    depth=packet_depth,
                    max_defs=args.max_defs,
                    compiled=args.compiled,
                    registry_mode=mode,
                    staleness=st_by_id.get(entry["id"]),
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
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
