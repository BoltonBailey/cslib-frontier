#!/usr/bin/env python3
"""Audit cryptographic standards test vectors for single-definition correspondence.

Usage: python3 scripts/check_single_def_vectors.py [--base REF | --all | --report]
           [--standards-glob GLOB] [--baseline FILE] [--json [FILE]] [--root DIR]

Standards audits under `results/standards-*.md` pair canonical Lean specifications (and optional
security theorems) with concrete test vectors. A common failure mode ("two-definition drift")
occurs when a test vector exercises a separate toy or locally shadowed copy of a primitive instead
of the exact Lean constant proved secure in `CslibFrontier/`.

Two Markdown table schemas are supported in files matching `--standards-glob` (default
`results/standards-*.md`):

1. **Single-definition vector tables** (columns naming a canonical constant + test file/vector
   declaration, plus optional spec file, security theorem, and status):
   - Resolves the canonical constant to a non-private declaration in `CslibFrontier/` (strictly in
     `spec_file` when explicitly given, never silently binding another file).
   - Verifies optional security theorems exist and reference that same canonical constant in their
     type signature (never via declaration name or dead proof-body bindings) without local shadowing.
   - Verifies the test module exists, transitively imports the spec module (unless inline in the
     spec file), does not locally shadow the constant (bare or namespace-qualified), and contains
     a kernel `decide` / `decide +kernel` proof (rejecting `native_decide` and `sorry`/`admit`)
     referencing the exact same canonical constant in its statement signature (directly or via a
     non-shadowing local helper).

2. **Standards catalog tables** (such as `| Standard & Spec Revision | ... | Lean Modules & Key
   Declarations | Test Vectors / Witnesses | Security Game & Reduction Theorem | ... | Assurance
   Badges |`):
   - Parses every `[Module.lean](...) (decl1, ...)` pair and verifies every linked spec module
     exists and every named key declaration resolves strictly in its paired module.
   - Verifies every linked test file exists, transitively imports at least one of the row's spec
     modules (unless inline), and does not locally shadow listed spec constants in vector checks.
   - When a row claims the `Test Vectors` badge (or explicitly cites `decide` / `decide +kernel`),
     verifies at least one concrete vector check (`decide` / `decide +kernel`, or `#guard` when
     `decide` is not explicitly claimed) references a canonical constant from the row's spec
     modules without `sorry` or `native_decide`.

When no files match `--standards-glob`, the check exits 0 cleanly. When a matched file contains
Markdown tables that match neither schema (and carries no explicit
`<!-- single-def-vectors: catalog-only -->` or `<!-- single-def-vectors: exempt (<reason>) -->`
comment), the check reports `unrecognized_standards_schema` instead of silently exiting 0 with
zero entries.

In `--base REF` mode (default `origin/main`), the check acts as a ratchet over added/modified
standards rows and entries whose referenced Lean files changed since the merge base of `REF` and
`HEAD`. An optional `--baseline FILE` JSON object (`{entry_key: {"file": path, "why": reason}}`)
records known legacy exceptions. `--report` audits all matching standards files and exits 0.

Pure Python 3 standard library; sources only (no Lean build outputs required).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_changed_files import comparison_base, git as _git  # noqa: E402
import check_encoding_readability as cer  # noqa: E402
from check_game_spelling import (  # noqa: E402
    IMPORT_LINE_RE as _IMPORT_LINE_RE,
    ImportGraph,
    module_to_path as _module_to_path,
    path_to_module as _path_to_module,
    qualify_name as _qualify_name,
)
from check_security_premises import write_json  # noqa: E402
from proof_lengths import command_starts, masks, signature_end  # noqa: E402

DEFAULT_STANDARDS_GLOB = "results/standards-*.md"

# Schema A: dedicated single-definition vector tables.
_CONSTANT_HEADERS = frozenset({
    "canonical constant",
    "spec constant",
    "constant",
    "lean constant",
    "spec",
    "canonical definition",
    "definition",
    "primitive constant",
    "symbol",
})
_SPEC_FILE_HEADERS = frozenset({
    "spec file",
    "spec module",
    "definition file",
    "module",
    "file",
    "source",
})
_THEOREM_HEADERS = frozenset({
    "security theorem",
    "security theorems",
    "theorem",
    "theorems",
    "headline theorem",
    "headline",
    "security",
    "security game & reduction theorem",
    "security game and reduction theorem",
})
_TEST_FILE_HEADERS = frozenset({
    "test file",
    "test module",
    "vector file",
    "vector module",
})
_VECTOR_DECL_HEADERS = frozenset({
    "vector declaration",
    "test declaration",
    "vector declarations",
    "test declarations",
    "vector theorem",
    "test theorem",
    "vector name",
    "test name",
})
_COMBINED_TEST_HEADERS = frozenset({
    "test vector",
    "test vectors",
    "vector test",
    "vector tests",
    "vector",
    "vectors",
    "test",
    "tests",
    "decide test",
    "test reference",
    "vector reference",
    "test vectors / witnesses",
    "vectors / witnesses",
})
# Schema B: multi-module standards catalog tables (e.g., results/standards-{nist,ietf-cfrg,c2sp}.md).
_CATALOG_MODULES_HEADERS = frozenset({
    "lean modules & key declarations",
    "lean modules and key declarations",
    "lean modules",
    "modules & key declarations",
    "modules & declarations",
    "key declarations",
})
_BADGE_HEADERS = frozenset({"assurance badges", "badges"})
_ITEM_HEADERS = frozenset({
    "item",
    "standard",
    "standard & spec revision",
    "standard and spec revision",
    "algorithm",
    "primitive",
    "entry",
    "id",
    "name",
    "vector id",
    "standard / algorithm",
})
_STATUS_HEADERS = frozenset({"status", "disposition"})
_SKIP_STATUSES = frozenset({
    "open",
    "planned",
    "todo",
    "not formalized",
    "not located",
    "deferred",
    "out of scope",
    "not reusable",
    "unformalized",
})
_EMPTY_CELLS = frozenset({"", "-", "--", "—", "–", "n/a", "none", "tbd", "pending"})

_MD_LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
_BACKTICK_RE = re.compile(r"`([^`\n]+)`")
_IDENT_RE = re.compile(cer.IDENT)
_DECIDE_RE = re.compile(r"(?<![\w'.!?])decide(?![\w'!?])")
_NATIVE_DECIDE_RE = re.compile(r"(?<![\w'.!?])native_decide(?![\w'!?])")
_SORRY_RE = re.compile(r"(?<![\w'.!?])(?:sorry|admit)(?![\w'!?])")
_GUARD_PREFIX_RE = re.compile(
    r"(?:(?:open|set_option|include|omit|variable|attribute|unseal|seal)\b"
    r"|(?!#guard(?![\w'!?]))#\w+\b)"
    r"[^\n]*?(?<![\w'.!?])in(?![\w'!?])"
)
_GUARD_CMD_RE = re.compile(r"^#guard\b")
_FILE_OPTOUT_RE = re.compile(
    r"<!--\s*single-def-vectors:\s*(?:catalog-only|exempt\s*\([^\S\n]*[^)\n\s][^)\n]*\))\s*-->",
    re.I,
)
_KERNEL_DECIDE_CLAIM_RE = re.compile(r"`\s*decide(?:\s*\+kernel)?\s*`|\bdecide\s*\+kernel\b")

_DEFINING_KEYWORDS = frozenset({
    "def", "abbrev", "opaque", "structure", "class", "inductive", "class inductive", "instance",
})
_PROOF_KEYWORDS = frozenset({"theorem", "lemma", "example"})
_NON_SHADOW_DECL_KEYWORDS = _DEFINING_KEYWORDS | _PROOF_KEYWORDS


@dataclass(frozen=True)
class StandardsEntry:
    """One parsed row from a `results/standards-*.md` table (vector or catalog schema)."""

    standards_file: str
    line: int
    item: str
    schema: str  # "vector" | "catalog" | "schema_error"
    spec_constant: str = ""
    spec_file: str | None = None
    security_theorems: tuple[str, ...] = ()
    security_files: tuple[str, ...] = ()
    test_file: str | None = None
    vector_decls: tuple[str, ...] = ()
    # Catalog-schema fields:
    module_decls: tuple[tuple[str, tuple[str, ...]], ...] = ()
    test_files: tuple[str, ...] = ()
    badges: tuple[str, ...] = ()
    claims_kernel_decide: bool = False
    status: str = ""
    skipped: bool = False
    disambiguator: str = ""

    @property
    def key(self) -> str:
        if self.schema == "schema_error":
            return f"{self.standards_file}::__schema__"
        if self.schema == "catalog":
            label = re.sub(r"\s+", " ", self.item.strip("*_` "))[:80] or f"line:{self.line}"
            base = f"{self.standards_file}::{label}"
        else:
            parts = [self.spec_constant or self.item or f"line:{self.line}"]
            if self.test_file:
                parts.append(self.test_file)
            if self.vector_decls:
                parts.append(",".join(self.vector_decls))
            base = f"{self.standards_file}::" + "::".join(parts)
        return f"{base}{self.disambiguator}" if self.disambiguator else base


@dataclass(frozen=True)
class LeanDecl:
    """A parsed Lean declaration from masked source."""

    file: str
    line: int
    keyword: str
    name: str  # empty string for anonymous `example`
    full_name: str
    short_name: str
    public: bool
    signature: str  # masked source strictly after decl name and before `:=` / `where` / `|`
    after_name: str  # masked source strictly after decl name (signature + body)
    proof_body: str  # masked source strictly after `:=` / equation start


@dataclass(frozen=True)
class GuardCmd:
    """A `#guard` command extracted from masked Lean source."""

    file: str
    line: int
    expr: str


@dataclass(frozen=True)
class ParsedLeanFile:
    """Declarations, `#guard` commands, and imported module names for one Lean file."""

    decls: list[LeanDecl]
    guards: list[GuardCmd]
    imports: set[str]


@dataclass(frozen=True)
class Violation:
    """One single-definition vector verification failure."""

    entry_key: str
    standards_file: str
    line: int
    item: str
    spec_constant: str
    code: str
    message: str


@dataclass(frozen=True)
class EntryAudit:
    """Structured audit result for one standards entry."""

    entry: StandardsEntry
    status: str  # "ok", "skipped", "baselined", "failed"
    resolved_constant: str | None = None
    resolved_spec_file: str | None = None
    resolved_security_files: tuple[str, ...] = ()
    verified_vectors: tuple[str, ...] = ()
    verification_modes: tuple[str, ...] = ()  # e.g., "kernel_decide", "interpreter_guard"
    violations: tuple[Violation, ...] = ()


def changed_paths(root: Path, cmp_base: str) -> set[str]:
    """Return repository-relative paths added, modified, deleted, or untracked since `cmp_base`."""
    diff = _git(root, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", cmp_base, "--")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    touched: set[str] = set()
    for _, path in zip(fields[0::2], fields[1::2]):
        if path:
            touched.add(path)
    untracked = _git(root, "ls-files", "--others", "--exclude-standard", "-z")
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path:
            touched.add(path)
    return touched


def _strip_markdown_fences(text: str) -> str:
    """Replace fenced code blocks with spaces, preserving line count."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    chars = list(text)
    fence_char: str | None = None
    fence_len = 0
    offset = 0
    for line in text.splitlines(keepends=True):
        body = line.rstrip("\n")
        indent = 0
        while indent < len(body) and indent < 4 and body[indent] == " ":
            indent += 1
        if fence_char is None:
            if indent <= 3 and indent < len(body) and body[indent] in ("`", "~"):
                ch = body[indent]
                end = indent
                while end < len(body) and body[end] == ch:
                    end += 1
                if end - indent >= 3 and (ch == "~" or "`" not in body[end:]):
                    fence_char = ch
                    fence_len = end - indent
                    for idx in range(offset, offset + len(body)):
                        chars[idx] = " "
        else:
            for idx in range(offset, offset + len(body)):
                chars[idx] = " "
            if indent <= 3 and indent < len(body) and body[indent] == fence_char:
                end = indent
                while end < len(body) and body[end] == fence_char:
                    end += 1
                if end - indent >= fence_len and not body[end:].strip(" \t"):
                    fence_char = None
                    fence_len = 0
        offset += len(line)
    return "".join(chars)


def _strip_html_comments(text: str) -> str:
    """Replace closed HTML comments with spaces, preserving line count."""
    chars = list(text)
    n = len(chars)
    pos = 0
    while pos < n:
        start = text.find("<!--", pos)
        if start < 0:
            break
        end = text.find("-->", start + 4)
        if end < 0:
            break
        for idx in range(start, end + 3):
            if chars[idx] != "\n":
                chars[idx] = " "
        pos = end + 3
    return "".join(chars)


def split_table_cells(line: str) -> list[str]:
    """Split a Markdown table row on `|` outside backtick code spans."""
    out: list[str] = []
    cur: list[str] = []
    in_code = False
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


def is_separator_row(line: str) -> bool:
    stripped = line.replace("|", "").strip()
    return bool(stripped) and set(stripped) <= set("-: ")


def _norm_header(cell: str) -> str:
    return re.sub(r"\s+", " ", cell.strip().strip("*_`")).lower()


def _resolve_repo_path(root: Path, md_rel: str, raw_target: str) -> str | None:
    """Resolve a Markdown path or Lean module name safely inside `root`, or return `None`."""
    target = raw_target.strip().strip("`")
    if not target or target.startswith(("http://", "https://", "mailto:", "#")):
        return None
    target = target.split("#", 1)[0].strip()
    if not target:
        return None
    if not target.endswith(".lean"):
        if _IDENT_RE.fullmatch(target) and target.startswith(("CslibFrontier.", "CslibFrontierTests.")):
            target = target.replace(".", "/") + ".lean"
        else:
            return None
    resolved_root = root.resolve()
    md_dir = (resolved_root / md_rel).parent
    candidates = [resolved_root / target, md_dir / target]
    if target.startswith(("./", "../")):
        candidates = [md_dir / target, resolved_root / target]
    for cand in candidates:
        try:
            resolved = cand.resolve()
            rel = resolved.relative_to(resolved_root).as_posix()
        except ValueError:
            continue
        if resolved.is_file() and not resolved.is_symlink():
            return rel
    try:
        cand = (md_dir / target) if target.startswith(("./", "../")) else (resolved_root / target)
        return cand.resolve().relative_to(resolved_root).as_posix()
    except ValueError:
        return target


def _extract_paths_and_idents(
    root: Path, md_rel: str, cell: str, *, allow_module_names: bool = False
) -> tuple[list[str], list[str]]:
    """Extract repository-relative `.lean` paths and backticked Lean identifiers from a cell."""
    paths: list[str] = []
    idents: list[str] = []
    for match in _MD_LINK_RE.finditer(cell):
        resolved = _resolve_repo_path(root, md_rel, match.group(1))
        if resolved and resolved not in paths:
            paths.append(resolved)
    for token in _BACKTICK_RE.findall(cell):
        tok = token.strip()
        if not tok:
            continue
        if tok.endswith(".lean"):
            resolved = _resolve_repo_path(root, md_rel, tok)
            if resolved and resolved not in paths:
                paths.append(resolved)
        elif allow_module_names and tok.startswith(("CslibFrontier.", "CslibFrontierTests.")):
            resolved = _resolve_repo_path(root, md_rel, tok)
            if resolved and resolved not in paths:
                paths.append(resolved)
        elif _IDENT_RE.fullmatch(tok):
            if tok not in idents:
                idents.append(tok)
    return paths, idents


def _parse_module_decl_pairs(root: Path, md_rel: str, cell: str) -> tuple[tuple[str, tuple[str, ...]], ...]:
    """Parse `[Module.lean](path) (d1, d2), ...` backticked declaration segments in a catalog cell."""
    links = list(_MD_LINK_RE.finditer(cell))
    if not links:
        paths, idents = _extract_paths_and_idents(root, md_rel, cell, allow_module_names=True)
        if paths:
            return ((paths[0], tuple(idents)),) + tuple((p, ()) for p in paths[1:])
        return ()

    pairs: list[tuple[str, tuple[str, ...]]] = []
    for idx, match in enumerate(links):
        rel = _resolve_repo_path(root, md_rel, match.group(1))
        if not rel:
            continue
        seg_start = match.end()
        seg_end = links[idx + 1].start() if idx + 1 < len(links) else len(cell)
        seg = cell[seg_start:seg_end]
        decls: list[str] = []
        # Extract parenthesized backtick declarations right after the module link (or anywhere
        # before the next module link).
        for tok in _BACKTICK_RE.findall(seg):
            tok = tok.strip()
            if _IDENT_RE.fullmatch(tok) and tok not in decls:
                decls.append(tok)
        pairs.append((rel, tuple(decls)))
    return tuple(pairs)


def _disambiguate_entries(entries: list[StandardsEntry]) -> list[StandardsEntry]:
    """Append `#2`, `#3`, ... disambiguators if two entries share the exact same key."""
    seen: dict[str, int] = defaultdict(int)
    out: list[StandardsEntry] = []
    for entry in entries:
        base_key = entry.key
        seen[base_key] += 1
        if seen[base_key] > 1:
            out.append(
                StandardsEntry(
                    standards_file=entry.standards_file,
                    line=entry.line,
                    item=entry.item,
                    schema=entry.schema,
                    spec_constant=entry.spec_constant,
                    spec_file=entry.spec_file,
                    security_theorems=entry.security_theorems,
                    security_files=entry.security_files,
                    test_file=entry.test_file,
                    vector_decls=entry.vector_decls,
                    module_decls=entry.module_decls,
                    test_files=entry.test_files,
                    badges=entry.badges,
                    claims_kernel_decide=entry.claims_kernel_decide,
                    status=entry.status,
                    skipped=entry.skipped,
                    disambiguator=f"#{seen[base_key]}",
                )
            )
        else:
            out.append(entry)
    return out


def parse_standards_text(root: Path, md_rel: str, text: str) -> list[StandardsEntry]:
    """Parse all standards vector and catalog table rows in `text`.

    If `text` contains Markdown tables but matches neither recognized schema (and has no
    `<!-- single-def-vectors: catalog-only -->` / `exempt (...)` comment), returns a single
    `schema_error` entry so unrecognized schemas never pass silently.
    """
    no_fences = _strip_markdown_fences(text)
    has_optout = _FILE_OPTOUT_RE.search(no_fences) is not None
    cleaned = _strip_html_comments(no_fences)
    entries: list[StandardsEntry] = []
    lines = cleaned.splitlines()
    unmatched_table_lines: list[int] = []
    recognized_tables = 0
    i = 0

    while i < len(lines):
        line = lines[i]
        if not line.lstrip().startswith("|"):
            i += 1
            continue
        if i + 1 >= len(lines) or not is_separator_row(lines[i + 1]):
            i += 1
            continue

        header_line = i + 1
        headers = [_norm_header(c) for c in split_table_cells(line)]

        col_const = next((idx for idx, h in enumerate(headers) if h in _CONSTANT_HEADERS), None)
        col_catalog_mods = next(
            (idx for idx, h in enumerate(headers) if h in _CATALOG_MODULES_HEADERS), None
        )
        col_spec_file = next((idx for idx, h in enumerate(headers) if h in _SPEC_FILE_HEADERS), None)
        col_thm = next((idx for idx, h in enumerate(headers) if h in _THEOREM_HEADERS), None)
        col_test_file = next((idx for idx, h in enumerate(headers) if h in _TEST_FILE_HEADERS), None)
        col_vec_decl = next((idx for idx, h in enumerate(headers) if h in _VECTOR_DECL_HEADERS), None)
        col_combined = next((idx for idx, h in enumerate(headers) if h in _COMBINED_TEST_HEADERS), None)
        col_item = next((idx for idx, h in enumerate(headers) if h in _ITEM_HEADERS), None)
        col_status = next((idx for idx, h in enumerate(headers) if h in _STATUS_HEADERS), None)
        col_badges = next((idx for idx, h in enumerate(headers) if h in _BADGE_HEADERS), None)

        has_test_col = any(c is not None for c in (col_test_file, col_vec_decl, col_combined))
        is_vector_table = col_const is not None and has_test_col
        is_catalog_table = (not is_vector_table) and col_catalog_mods is not None and has_test_col

        if not (is_vector_table or is_catalog_table):
            unmatched_table_lines.append(header_line)
            i += 2
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                i += 1
            continue

        recognized_tables += 1
        i += 2  # skip header and separator
        while i < len(lines) and lines[i].lstrip().startswith("|"):
            row_line = i + 1
            cells = split_table_cells(lines[i])
            i += 1
            if not any(c.strip() for c in cells):
                continue

            def cell_at(idx: int | None) -> str:
                if idx is None or idx >= len(cells):
                    return ""
                return cells[idx].strip()

            item_text = cell_at(col_item) or f"row {row_line}"
            status_text = cell_at(col_status)
            status_norm = re.sub(r"[^a-z ]+", "", status_text.lower()).strip()

            if is_catalog_table:
                mod_cell = cell_at(col_catalog_mods)
                mod_decls = _parse_module_decl_pairs(root, md_rel, mod_cell)

                test_cell = " ".join(
                    cell_at(c) for c in (col_test_file, col_vec_decl, col_combined) if c is not None
                ).strip()
                test_paths, _ = _extract_paths_and_idents(
                    root, md_rel, test_cell, allow_module_names=True
                )
                claims_kernel_decide = bool(_KERNEL_DECIDE_CLAIM_RE.search(test_cell))

                sec_files: list[str] = []
                sec_thms: list[str] = []
                if col_thm is not None and cell_at(col_thm).lower() not in _EMPTY_CELLS:
                    sec_files, sec_thms = _extract_paths_and_idents(root, md_rel, cell_at(col_thm))

                badges_raw = cell_at(col_badges)
                badges = tuple(
                    norm
                    for b in badges_raw.split(",")
                    if (norm := re.sub(r"\s+", " ", b.strip().strip("*_` ")))
                    and norm.lower() not in _EMPTY_CELLS
                )
                first_const = next((decls[0] for _, decls in mod_decls if decls), "")
                first_spec = mod_decls[0][0] if mod_decls else None
                entries.append(
                    StandardsEntry(
                        standards_file=md_rel,
                        line=row_line,
                        item=item_text,
                        schema="catalog",
                        spec_constant=first_const,
                        spec_file=first_spec,
                        security_theorems=tuple(sec_thms),
                        security_files=tuple(sec_files),
                        test_file=test_paths[0] if test_paths else None,
                        module_decls=mod_decls,
                        test_files=tuple(test_paths),
                        badges=badges,
                        claims_kernel_decide=claims_kernel_decide,
                        status=status_text,
                        skipped=False,
                    )
                )
                continue

            const_cell = cell_at(col_const)
            const_paths, const_idents = _extract_paths_and_idents(root, md_rel, const_cell)
            spec_constant = const_idents[0] if const_idents else ""

            spec_file: str | None = const_paths[0] if const_paths else None
            if col_spec_file is not None:
                sf_paths, _ = _extract_paths_and_idents(
                    root, md_rel, cell_at(col_spec_file), allow_module_names=True
                )
                if sf_paths:
                    spec_file = sf_paths[0]

            sec_files = []
            sec_thms = []
            if col_thm is not None and cell_at(col_thm).lower() not in _EMPTY_CELLS:
                sec_files, sec_thms = _extract_paths_and_idents(root, md_rel, cell_at(col_thm))

            test_files_list: list[str] = []
            vec_decls: list[str] = []
            if col_test_file is not None and cell_at(col_test_file).lower() not in _EMPTY_CELLS:
                tf_paths, tf_idents = _extract_paths_and_idents(
                    root, md_rel, cell_at(col_test_file), allow_module_names=True
                )
                test_files_list.extend(p for p in tf_paths if p not in test_files_list)
                vec_decls.extend(d for d in tf_idents if d not in vec_decls)
            if col_vec_decl is not None and cell_at(col_vec_decl).lower() not in _EMPTY_CELLS:
                vd_paths, vd_idents = _extract_paths_and_idents(root, md_rel, cell_at(col_vec_decl))
                test_files_list.extend(p for p in vd_paths if p not in test_files_list)
                vec_decls.extend(d for d in vd_idents if d not in vec_decls)
            if col_combined is not None and cell_at(col_combined).lower() not in _EMPTY_CELLS:
                cb_paths, cb_idents = _extract_paths_and_idents(
                    root, md_rel, cell_at(col_combined), allow_module_names=True
                )
                test_files_list.extend(p for p in cb_paths if p not in test_files_list)
                vec_decls.extend(d for d in cb_idents if d not in vec_decls)

            skipped = (
                status_norm in _SKIP_STATUSES
                and not spec_constant
                and not test_files_list
                and not vec_decls
            )
            entries.append(
                StandardsEntry(
                    standards_file=md_rel,
                    line=row_line,
                    item=item_text,
                    schema="vector",
                    spec_constant=spec_constant,
                    spec_file=spec_file,
                    security_theorems=tuple(sec_thms),
                    security_files=tuple(sec_files),
                    test_file=test_files_list[0] if test_files_list else None,
                    vector_decls=tuple(vec_decls),
                    test_files=tuple(test_files_list),
                    status=status_text,
                    skipped=skipped,
                )
            )

    if recognized_tables == 0 and unmatched_table_lines and not has_optout:
        entries.append(
            StandardsEntry(
                standards_file=md_rel,
                line=unmatched_table_lines[0],
                item="unrecognized table schema",
                schema="schema_error",
            )
        )
    return _disambiguate_entries(entries)


def parse_lean_file(rel_path: str, text: str) -> ParsedLeanFile:
    """Parse top-level declarations, `#guard` commands, and imports from masked Lean source."""
    cmds = list(cer.commands(text))
    syntax = cmds[0].syntax if cmds else masks(text)[1]
    imports = set(_IMPORT_LINE_RE.findall(syntax))

    # Extract `#guard` commands (including `set_option ... in` / `open ... in` prefixed guards)
    # directly from `command_starts` in O(n) with monotonic line counts.
    guards: list[GuardCmd] = []
    starts = command_starts(syntax) + [len(syntax)]
    cur_line = 1
    counted_to = 0
    for start, end in zip(starts, starts[1:]):
        pos = start
        while pos < end:
            while pos < end and syntax[pos].isspace():
                pos += 1
            m_pref = _GUARD_PREFIX_RE.match(syntax, pos, end)
            if m_pref is None:
                break
            pos = m_pref.end()
        chunk = syntax[pos:end]
        if _GUARD_CMD_RE.match(chunk):
            if pos > counted_to:
                cur_line += syntax.count("\n", counted_to, pos)
                counted_to = pos
            guards.append(GuardCmd(file=rel_path, line=cur_line, expr=chunk[len("#guard"):]))

    decls: list[LeanDecl] = []
    for cmd in cmds:
        kw = cmd.keyword
        if kw not in _NON_SHADOW_DECL_KEYWORDS:
            continue
        if kw == "example":
            after_kw = cmd.text[cmd.pos:]
            try:
                sig_end_off, body_start = signature_end(after_kw)
                sig = after_kw[:sig_end_off]
                body = after_kw[body_start:]
            except ValueError:
                sig = after_kw
                body = after_kw
            decls.append(
                LeanDecl(
                    file=rel_path,
                    line=cmd.line,
                    keyword=kw,
                    name="",
                    full_name="",
                    short_name="",
                    public=cmd.public,
                    signature=sig,
                    after_name=after_kw,
                    proof_body=body,
                )
            )
            continue

        raw_name, pos, split = cmd.parts()
        if not raw_name:
            continue
        full_name = _qualify_name(cmd.scope.namespace, raw_name)
        short_name = full_name.rsplit(".", 1)[-1]
        after_name = cmd.text[pos:]
        sig = cmd.text[pos:split]
        try:
            _, body_start = signature_end(after_name)
            body = after_name[body_start:]
        except ValueError:
            body = cmd.text[split:]
        decls.append(
            LeanDecl(
                file=rel_path,
                line=cmd.line,
                keyword=kw,
                name=raw_name,
                full_name=full_name,
                short_name=short_name,
                public=cmd.public,
                signature=sig,
                after_name=after_name,
                proof_body=body,
            )
        )
    return ParsedLeanFile(decls=decls, guards=guards, imports=imports)


class RepoIndex:
    """Lazy cache of parsed Lean declarations and transitive imports."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self._file_cache: dict[str, ParsedLeanFile] = {}
        self._import_graph = ImportGraph(self.root)
        self._library_indexed = False
        self._by_short: dict[str, list[LeanDecl]] = defaultdict(list)
        self._by_full: dict[str, list[LeanDecl]] = defaultdict(list)

    def load_file(self, rel_path: str) -> ParsedLeanFile | None:
        if rel_path in self._file_cache:
            return self._file_cache[rel_path]
        path = (self.root / rel_path).resolve()
        try:
            path.relative_to(self.root)
        except ValueError:
            return None
        if not path.is_file() or path.is_symlink():
            return None
        parsed = parse_lean_file(rel_path, path.read_text(encoding="utf-8"))
        self._file_cache[rel_path] = parsed
        self._import_graph.record_imports(rel_path, parsed.imports)
        return parsed

    def direct_imports(self, rel_path: str) -> set[str]:
        """Return direct `import` targets for `rel_path` (cached, safe on parse errors)."""
        return self._import_graph.direct_imports(rel_path)

    def reachable_modules(self, start_file: str) -> set[str]:
        """Return all Lean modules directly or transitively imported by `start_file` (cached)."""
        return self._import_graph.reachable_modules(start_file)

    def imports_reach_module(self, start_file: str, target_file: str) -> bool:
        """Whether `start_file` directly or transitively imports `target_file`'s Lean module."""
        return self._import_graph.imports_reach_module(start_file, target_file)

    def _ensure_library_index(self) -> None:
        if self._library_indexed:
            return
        self._library_indexed = True
        lib_dir = self.root / "CslibFrontier"
        if not lib_dir.is_dir():
            return
        for path in sorted(lib_dir.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(self.root).as_posix()
            try:
                loaded = self.load_file(rel)
            except ValueError:
                continue
            if loaded is None:
                continue
            for decl in loaded.decls:
                if decl.full_name:
                    self._by_full[decl.full_name].append(decl)
                    self._by_short[decl.short_name].append(decl)

    def resolve_decl(
        self,
        name: str,
        *,
        preferred_files: tuple[str, ...] = (),
        strict_files: bool = False,
        require_non_private: bool = True,
    ) -> list[LeanDecl]:
        """Resolve a full or dot-suffix Lean declaration name.

        When `strict_files=True` and `preferred_files` is non-empty, resolution is confined strictly
        to those files and never falls back to searching unrelated modules.
        """
        def matches(decl: LeanDecl) -> bool:
            if require_non_private and not decl.public:
                return False
            return decl.full_name == name or decl.full_name.endswith("." + name)

        found: list[LeanDecl] = []
        for rel in preferred_files:
            loaded = self.load_file(rel)
            if loaded is None:
                continue
            found.extend(d for d in loaded.decls if matches(d))
        if found or strict_files:
            return found

        self._ensure_library_index()
        short = name.rsplit(".", 1)[-1]
        candidates = self._by_full.get(name, []) or self._by_short.get(short, [])
        return [d for d in candidates if matches(d)]


def _ident_pattern(token: str) -> re.Pattern[str]:
    return re.compile(rf"(?<![\w'.!?]){re.escape(token)}(?![\w'!?])")


def _dot_suffixes(full_name: str) -> list[str]:
    parts = full_name.split(".")
    return [".".join(parts[i:]) for i in range(len(parts))]


def _shadowed_suffixes(
    decls: list[LeanDecl],
    canonical_full: str,
    *,
    is_spec_file: bool,
) -> set[str]:
    """Return every dot-suffix shadowed by a local non-canonical defining declaration in `decls`."""
    if is_spec_file:
        return set()
    shadowed: set[str] = set()
    for d in decls:
        if d.keyword not in _DEFINING_KEYWORDS or not d.full_name:
            continue
        # Any defining declaration in another file with a matching suffix shadows that suffix
        # (including namespace-qualified shadows like `DemoHash.hash` and even a same-namespace
        # redefinition `Cslib.Crypto.DemoHash.hash` in a separate file).
        shadowed.update(_dot_suffixes(d.full_name))
    return shadowed


def _reference_patterns(
    canonical_full: str, *, shadowed_suffixes: set[str]
) -> tuple[list[re.Pattern[str]], list[re.Pattern[str]]]:
    """Return `(valid_patterns, shadowed_hit_patterns)` for `canonical_full`.

    Excludes ALL dot-suffixes matching any local non-canonical defining declaration (both bare
    short names and namespace-qualified names like `DemoHash.hash`). `_root_.<canonical_full>`
    remains valid unless shadowed identically by `_root_`.
    """
    all_suffixes = _dot_suffixes(canonical_full)
    valid_tokens = [s for s in all_suffixes if s not in shadowed_suffixes]
    shadowed_tokens = [s for s in all_suffixes if s in shadowed_suffixes]
    if f"_root_.{canonical_full}" not in shadowed_suffixes:
        valid_tokens.append(f"_root_.{canonical_full}")
    return [_ident_pattern(s) for s in valid_tokens], [_ident_pattern(s) for s in shadowed_tokens]


def _mentions_any(text: str, patterns: list[re.Pattern[str]]) -> bool:
    return any(p.search(text) is not None for p in patterns)


def _local_helper_closure(
    decls: list[LeanDecl],
    canonical_full: str,
    *,
    is_spec_file: bool,
) -> tuple[set[str], set[str]]:
    """Return `(shadowed_suffixes, helper_names_reaching_canonical)` for a module."""
    shadowed = _shadowed_suffixes(decls, canonical_full, is_spec_file=is_spec_file)
    direct_patterns, _ = _reference_patterns(canonical_full, shadowed_suffixes=shadowed)
    canonical_suffixes = set(_dot_suffixes(canonical_full))

    helpers = [
        d for d in decls
        if d.keyword in ("def", "abbrev")
        and d.short_name
        and d.full_name != canonical_full
        and not (not is_spec_file and bool(set(_dot_suffixes(d.full_name)) & canonical_suffixes))
        and not _SORRY_RE.search(d.after_name)
        and not _NATIVE_DECIDE_RE.search(d.after_name)
    ]
    reaching: set[str] = set()
    changed = True
    while changed:
        changed = False
        active_patterns = list(direct_patterns) + [_ident_pattern(h) for h in sorted(reaching)]
        for helper in helpers:
            if helper.short_name in reaching:
                continue
            # Use `helper.after_name` (exact offset from `cmd.parts()`), never `.split(...)`.
            if _mentions_any(helper.after_name, active_patterns):
                reaching.add(helper.short_name)
                if helper.full_name != helper.short_name:
                    reaching.add(helper.full_name)
                changed = True
    return shadowed, reaching


def _audit_vector_entry(index: RepoIndex, entry: StandardsEntry) -> EntryAudit:
    """Verify one Schema A single-definition vector entry."""
    violations: list[Violation] = []

    def fail(code: str, msg: str) -> None:
        violations.append(
            Violation(
                entry_key=entry.key,
                standards_file=entry.standards_file,
                line=entry.line,
                item=entry.item,
                spec_constant=entry.spec_constant,
                code=code,
                message=msg,
            )
        )

    if not entry.spec_constant:
        fail("missing_spec_constant", "standards entry does not name a backticked canonical Lean constant")
    if not entry.test_file:
        fail("missing_test_file", "standards entry does not name a `.lean` test file")
    if violations:
        return EntryAudit(entry=entry, status="failed", violations=tuple(violations))

    # 1. Resolve canonical constant (strictly inside `spec_file` when explicitly given).
    preferred_spec = (entry.spec_file,) if entry.spec_file else ()
    if entry.spec_file:
        try:
            spec_loaded = index.load_file(entry.spec_file)
        except ValueError as err:
            fail("spec_parse_error", f"cannot parse `{entry.spec_file}`: {err}")
            return EntryAudit(entry=entry, status="failed", violations=tuple(violations))
        if spec_loaded is None:
            fail("missing_spec_file", f"spec file `{entry.spec_file}` does not exist")
            return EntryAudit(entry=entry, status="failed", violations=tuple(violations))

    spec_matches = index.resolve_decl(
        entry.spec_constant,
        preferred_files=preferred_spec,
        strict_files=bool(entry.spec_file),
        require_non_private=True,
    )
    if not spec_matches:
        where = f" in `{entry.spec_file}`" if entry.spec_file else ""
        fail(
            "unresolved_spec_constant",
            f"canonical constant `{entry.spec_constant}` was not found as a non-private declaration{where}",
        )
        return EntryAudit(entry=entry, status="failed", violations=tuple(violations))
    distinct_full = sorted({d.full_name for d in spec_matches})
    if len(distinct_full) > 1:
        fail(
            "ambiguous_spec_constant",
            f"canonical constant `{entry.spec_constant}` is ambiguous: {', '.join(distinct_full)}",
        )
        return EntryAudit(entry=entry, status="failed", violations=tuple(violations))

    canonical = spec_matches[0]
    canonical_full = canonical.full_name

    # 2. Verify optional security theorem(s) reference the same canonical constant in signature.
    resolved_sec_files: list[str] = []
    valid_sec_files: list[str] = []
    sec_load_failed: set[str] = set()
    for sec_rel in entry.security_files:
        try:
            sec_loaded = index.load_file(sec_rel)
        except ValueError as err:
            fail("security_parse_error", f"cannot parse `{sec_rel}`: {err}")
            sec_load_failed.add(sec_rel)
            continue
        if sec_loaded is None:
            fail("missing_security_file", f"security file `{sec_rel}` does not exist")
            sec_load_failed.add(sec_rel)
            continue
        valid_sec_files.append(sec_rel)

    for thm_name in entry.security_theorems:
        if entry.security_files and not valid_sec_files and sec_load_failed:
            continue
        thm_matches = index.resolve_decl(
            thm_name,
            preferred_files=tuple(valid_sec_files),
            strict_files=bool(entry.security_files),
            require_non_private=True,
        )
        if not thm_matches:
            fail(
                "unresolved_security_theorem",
                f"security theorem `{thm_name}` was not found as a non-private declaration",
            )
            continue
        thm = thm_matches[0]
        if thm.file not in resolved_sec_files:
            resolved_sec_files.append(thm.file)
        try:
            thm_loaded = index.load_file(thm.file)
        except ValueError as err:
            fail("security_parse_error", f"cannot parse `{thm.file}`: {err}")
            continue
        if thm_loaded is None:
            fail(
                "unresolved_security_theorem",
                f"security theorem file `{thm.file}` could not be loaded",
            )
            continue
        if thm.file != canonical.file and not index.imports_reach_module(thm.file, canonical.file):
            fail(
                "security_theorem_drift",
                f"security theorem `{thm.full_name}` ({thm.file}:{thm.line}) is in `{thm.file}` "
                f"which does not import `{_path_to_module(canonical.file)}` for `{canonical_full}`",
            )
            continue
        thm_shadowed, thm_helpers = _local_helper_closure(
            thm_loaded.decls, canonical_full, is_spec_file=(thm.file == canonical.file)
        )
        direct_pats, shadow_pats = _reference_patterns(
            canonical_full, shadowed_suffixes=thm_shadowed
        )
        pats = direct_pats + [_ident_pattern(h) for h in sorted(thm_helpers)]
        if not _mentions_any(thm.signature, pats):
            if shadow_pats and _mentions_any(thm.signature, shadow_pats):
                fail(
                    "security_theorem_shadow_drift",
                    f"security theorem `{thm.full_name}` ({thm.file}:{thm.line}) references locally "
                    f"shadowed name instead of canonical `{canonical_full}`",
                )
            else:
                fail(
                    "security_theorem_drift",
                    f"security theorem `{thm.full_name}` ({thm.file}:{thm.line}) does not reference "
                    f"canonical constant `{canonical_full}` in its signature",
                )

    # 3. Verify test module and kernel `decide` vector(s).
    assert entry.test_file is not None
    try:
        test_loaded = index.load_file(entry.test_file)
    except ValueError as err:
        fail("test_parse_error", f"cannot parse `{entry.test_file}`: {err}")
        return EntryAudit(
            entry=entry,
            status="failed",
            resolved_constant=canonical_full,
            resolved_spec_file=canonical.file,
            resolved_security_files=tuple(resolved_sec_files),
            violations=tuple(violations),
        )
    if test_loaded is None:
        fail("missing_test_file", f"test file `{entry.test_file}` does not exist")
        return EntryAudit(
            entry=entry,
            status="failed",
            resolved_constant=canonical_full,
            resolved_spec_file=canonical.file,
            resolved_security_files=tuple(resolved_sec_files),
            violations=tuple(violations),
        )

    is_same_file = entry.test_file == canonical.file
    if not is_same_file and not index.imports_reach_module(entry.test_file, canonical.file):
        fail(
            "missing_library_import",
            f"test file `{entry.test_file}` does not import `{_path_to_module(canonical.file)}` "
            f"(directly or transitively) for `{canonical_full}`",
        )

    test_shadowed, test_helpers = _local_helper_closure(
        test_loaded.decls, canonical_full, is_spec_file=is_same_file
    )
    direct_pats, shadow_pats = _reference_patterns(
        canonical_full, shadowed_suffixes=test_shadowed
    )
    all_pats = direct_pats + [_ident_pattern(h) for h in sorted(test_helpers)]

    proof_decls = [d for d in test_loaded.decls if d.keyword in _PROOF_KEYWORDS]
    verified_vectors: list[str] = []

    def check_proof_decl(decl: LeanDecl, label: str) -> bool:
        full = decl.after_name
        body = decl.proof_body
        if _SORRY_RE.search(full):
            fail(
                "sorry_in_vector_test",
                f"vector test `{label}` ({decl.file}:{decl.line}) contains `sorry`/`admit`",
            )
            return False
        if _NATIVE_DECIDE_RE.search(full):
            fail(
                "uses_native_decide",
                f"vector test `{label}` ({decl.file}:{decl.line}) uses `native_decide` instead of kernel `decide`",
            )
            return False
        if not _DECIDE_RE.search(body):
            fail(
                "missing_decide_proof",
                f"vector test `{label}` ({decl.file}:{decl.line}) does not use kernel `decide`",
            )
            return False
        if not _mentions_any(decl.signature, all_pats):
            if shadow_pats and _mentions_any(decl.signature, shadow_pats):
                fail(
                    "two_definition_drift",
                    f"vector test `{label}` ({decl.file}:{decl.line}) calls locally shadowed "
                    f"definition instead of canonical `{canonical_full}`",
                )
            else:
                fail(
                    "two_definition_drift",
                    f"vector test `{label}` ({decl.file}:{decl.line}) does not reference canonical "
                    f"constant `{canonical_full}` in its statement signature",
                )
            return False
        return True

    if entry.vector_decls:
        for vec_name in entry.vector_decls:
            matched = [
                d for d in proof_decls
                if d.full_name == vec_name or d.full_name.endswith("." + vec_name)
            ]
            if not matched:
                fail(
                    "missing_vector_decl",
                    f"vector test declaration `{vec_name}` was not found in `{entry.test_file}`",
                )
                continue
            decl = matched[0]
            if check_proof_decl(decl, decl.full_name or vec_name):
                verified_vectors.append(decl.full_name or vec_name)
    else:
        decide_candidates = [
            d for d in proof_decls
            if _DECIDE_RE.search(d.proof_body)
            and not _NATIVE_DECIDE_RE.search(d.after_name)
            and not _SORRY_RE.search(d.after_name)
        ]
        matching_decide = [
            d for d in decide_candidates if _mentions_any(d.signature, all_pats)
        ]
        shadowed_decide = (
            [
                d for d in decide_candidates
                if not _mentions_any(d.signature, all_pats) and _mentions_any(d.signature, shadow_pats)
            ]
            if shadow_pats
            else []
        )
        sorry_decls = [
            d for d in proof_decls
            if _SORRY_RE.search(d.after_name)
            and (
                _mentions_any(d.signature, all_pats)
                or (bool(shadow_pats) and _mentions_any(d.signature, shadow_pats))
            )
        ]
        native_decls = [
            d for d in proof_decls if _NATIVE_DECIDE_RE.search(d.after_name)
        ]
        if sorry_decls:
            fail(
                "sorry_in_vector_test",
                f"`{entry.test_file}` contains `sorry`/`admit` in candidate vector test(s) for `{canonical_full}`",
            )
        if native_decls:
            fail(
                "uses_native_decide",
                f"`{entry.test_file}` uses `native_decide` rather than kernel `decide` for `{canonical_full}`",
            )
        if shadowed_decide:
            fail(
                "two_definition_drift",
                f"`{entry.test_file}` locally shadows `{canonical_full}`; `decide` test "
                f"`{shadowed_decide[0].full_name or f'{shadowed_decide[0].keyword}@{shadowed_decide[0].line}'}` "
                "does not verify the canonical definition",
            )
        if matching_decide:
            for d in matching_decide:
                verified_vectors.append(d.full_name or f"{d.keyword}@{d.line}")
        elif not (shadowed_decide or sorry_decls or native_decls):
            if decide_candidates:
                fail(
                    "two_definition_drift",
                    f"`{entry.test_file}` has `decide` test(s) but none reference canonical "
                    f"`{canonical_full}` in their statement signature",
                )
            else:
                fail(
                    "missing_decide_proof",
                    f"`{entry.test_file}` contains no kernel `decide` test referencing `{canonical_full}`",
                )

    return EntryAudit(
        entry=entry,
        status="failed" if violations else "ok",
        resolved_constant=canonical_full,
        resolved_spec_file=canonical.file,
        resolved_security_files=tuple(resolved_sec_files),
        verified_vectors=tuple(verified_vectors),
        verification_modes=("kernel_decide",) if verified_vectors else (),
        violations=tuple(violations),
    )


_GENERIC_CRYPTO_DEPS = frozenset({
    "CslibFrontier.Init",
    "CslibFrontier.Crypto.Encoding",
    "CslibFrontier.Crypto.Game",
    "CslibFrontier.Crypto.Negligible",
    "CslibFrontier.Crypto.Computational.Basic",
    "CslibFrontier.Crypto.Computational.TwoStage",
})
_GENERIC_CRYPTO_PREFIXES = (
    "CslibFrontier.Crypto.Game.",
    "CslibFrontier.Crypto.Negligible.",
)


def _is_specific_crypto_dep(mod: str) -> bool:
    if not mod.startswith("CslibFrontier.Crypto."):
        return False
    if mod in _GENERIC_CRYPTO_DEPS or mod.startswith(_GENERIC_CRYPTO_PREFIXES):
        return False
    return True


def _transitive_module_imports(index: RepoIndex, start_file: str) -> set[str]:
    """Return all local `CslibFrontier*` modules reachable by imports from `start_file`."""
    return index.reachable_modules(start_file)


def _audit_catalog_entry(index: RepoIndex, entry: StandardsEntry) -> EntryAudit:
    """Verify one Schema B standards catalog row (multi-module / badges / kernel or `#guard`)."""
    violations: list[Violation] = []

    def fail(code: str, msg: str) -> None:
        violations.append(
            Violation(
                entry_key=entry.key,
                standards_file=entry.standards_file,
                line=entry.line,
                item=entry.item,
                spec_constant=entry.spec_constant,
                code=code,
                message=msg,
            )
        )

    if not entry.module_decls:
        fail("missing_spec_file", "catalog row links no Lean spec modules")
        return EntryAudit(entry=entry, status="failed", violations=tuple(violations))

    spec_files: list[str] = []
    canonical_decls: list[LeanDecl] = []

    # 1. Verify every paired `[Module.lean](...) (decl1, ...)` exists and resolves strictly in place.
    for mod_rel, decl_names in entry.module_decls:
        try:
            loaded = index.load_file(mod_rel)
        except ValueError as err:
            fail("spec_parse_error", f"cannot parse `{mod_rel}`: {err}")
            continue
        if loaded is None:
            fail("missing_spec_file", f"spec module `{mod_rel}` does not exist")
            continue
        if mod_rel not in spec_files:
            spec_files.append(mod_rel)
        if decl_names:
            for dname in decl_names:
                matches = index.resolve_decl(
                    dname,
                    preferred_files=(mod_rel,),
                    strict_files=True,
                    require_non_private=True,
                )
                if not matches:
                    fail(
                        "unresolved_spec_constant",
                        f"declaration `{dname}` was not found as a non-private declaration in `{mod_rel}`",
                    )
                else:
                    canonical_decls.append(matches[0])
        else:
            # Module linked without explicit declaration list: accept its public defining decls.
            canonical_decls.extend(
                d for d in loaded.decls if d.public and d.full_name and d.keyword in _DEFINING_KEYWORDS
            )

    claims_test_vectors = any(b.lower() == "test vectors" for b in entry.badges) or entry.claims_kernel_decide

    if not entry.test_files:
        if claims_test_vectors:
            fail(
                "missing_test_file",
                "catalog row claims `Test Vectors` / `decide` but links no `.lean` test file",
            )
        return EntryAudit(
            entry=entry,
            status="failed" if violations else "ok",
            resolved_constant=canonical_decls[0].full_name if canonical_decls else None,
            resolved_spec_file=spec_files[0] if spec_files else None,
            violations=tuple(violations),
        )

    # 2. Verify every linked test file exists, imports at least one spec module (or is inline),
    #    and check for single-definition vector correspondence without local shadowing.
    verified_vectors: list[str] = []
    modes_seen: set[str] = set()
    shadow_detected: list[str] = []
    native_decide_seen = False
    sorry_seen = False

    # Use explicitly listed declarations for modules that named them, and defining declarations
    # only for modules linked without an explicit declaration list (never unlisted declarations).
    spec_targets: list[LeanDecl] = []
    seen_targets: set[tuple[str, str]] = set()
    for d in canonical_decls:
        target_key = (d.file, d.full_name)
        if d.full_name and target_key not in seen_targets:
            seen_targets.add(target_key)
            spec_targets.append(d)

    # Precompute non-generic spec dependency modules for component test reachability checks.
    spec_mods = {_path_to_module(sf) for sf in spec_files}
    spec_dep_mods: set[str] = set(spec_mods)
    for sf in spec_files:
        for dep in _transitive_module_imports(index, sf):
            if _is_specific_crypto_dep(dep):
                spec_dep_mods.add(dep)

    for test_rel in entry.test_files:
        try:
            test_loaded = index.load_file(test_rel)
        except ValueError as err:
            fail("test_parse_error", f"cannot parse `{test_rel}`: {err}")
            continue
        if test_loaded is None:
            fail("missing_test_file", f"test file `{test_rel}` does not exist")
            continue

        test_reachable = index.reachable_modules(test_rel)
        is_inline = test_rel in spec_files
        if not is_inline and spec_files:
            reaches_spec = any(index.imports_reach_module(test_rel, sf) for sf in spec_files)
            if not reaches_spec and not (test_reachable & spec_dep_mods):
                fail(
                    "missing_library_import",
                    f"test file `{test_rel}` does not import any of this row's spec modules "
                    f"or their Crypto dependencies ({', '.join(_path_to_module(sf) for sf in spec_files[:3])})",
                )
                continue

        proof_decls = [d for d in test_loaded.decls if d.keyword in _PROOF_KEYWORDS]
        if (
            any(_NATIVE_DECIDE_RE.search(d.after_name) for d in proof_decls)
            or any(_NATIVE_DECIDE_RE.search(g.expr) for g in test_loaded.guards)
        ):
            native_decide_seen = True

        # Check local shadowing and vector hits against reachable spec targets only.
        for target in spec_targets:
            t_same_file = test_rel == target.file
            if not t_same_file and not index.imports_reach_module(test_rel, target.file):
                continue
            t_shadowed, t_helpers = _local_helper_closure(
                test_loaded.decls, target.full_name, is_spec_file=t_same_file
            )
            direct_pats, shadow_pats = _reference_patterns(
                target.full_name, shadowed_suffixes=t_shadowed
            )
            all_pats = direct_pats + [_ident_pattern(h) for h in sorted(t_helpers)]

            for d in proof_decls:
                if _SORRY_RE.search(d.after_name):
                    if (
                        _mentions_any(d.signature, all_pats)
                        or (bool(shadow_pats) and _mentions_any(d.signature, shadow_pats))
                    ):
                        sorry_seen = True
                    continue
                if _NATIVE_DECIDE_RE.search(d.after_name):
                    continue
                if _DECIDE_RE.search(d.proof_body):
                    if _mentions_any(d.signature, all_pats):
                        label = f"{test_rel}:{d.full_name or f'{d.keyword}@{d.line}'}"
                        if label not in verified_vectors:
                            verified_vectors.append(label)
                        modes_seen.add("kernel_decide")
                    elif shadow_pats and _mentions_any(d.signature, shadow_pats):
                        shadow_detected.append(
                            f"{test_rel}:{d.line} shadows `{target.full_name}`"
                        )

            for g in test_loaded.guards:
                if _SORRY_RE.search(g.expr):
                    if (
                        _mentions_any(g.expr, all_pats)
                        or (bool(shadow_pats) and _mentions_any(g.expr, shadow_pats))
                    ):
                        sorry_seen = True
                    continue
                if _NATIVE_DECIDE_RE.search(g.expr):
                    continue
                if _mentions_any(g.expr, all_pats):
                    label = f"{test_rel}:#guard@{g.line}"
                    if label not in verified_vectors:
                        verified_vectors.append(label)
                    modes_seen.add("interpreter_guard")
                elif shadow_pats and _mentions_any(g.expr, shadow_pats):
                    shadow_detected.append(
                        f"{test_rel}:{g.line} `#guard` shadows `{target.full_name}`"
                    )

    if native_decide_seen:
        fail("uses_native_decide", "linked test module uses `native_decide`")
    if sorry_seen:
        fail("sorry_in_vector_test", "linked test module contains `sorry`/`admit` in vector check(s)")
    if shadow_detected:
        fail("two_definition_drift", "; ".join(sorted(set(shadow_detected))[:3]))
    if claims_test_vectors:
        if entry.claims_kernel_decide and "kernel_decide" not in modes_seen:
            if not sorry_seen:
                fail(
                    "missing_decide_proof",
                    "catalog row cites `decide` / `decide +kernel`, but no sorry-free kernel "
                    "`decide` proof referencing a row spec constant was found",
                )
        elif not verified_vectors and not shadow_detected and not sorry_seen:
            fail(
                "two_definition_drift",
                "catalog row claims `Test Vectors`, but no `decide` or `#guard` check in its "
                "test files references any non-shadowed constant from its spec modules",
            )

    return EntryAudit(
        entry=entry,
        status="failed" if violations else "ok",
        resolved_constant=canonical_decls[0].full_name if canonical_decls else None,
        resolved_spec_file=spec_files[0] if spec_files else None,
        verified_vectors=tuple(verified_vectors),
        verification_modes=tuple(sorted(modes_seen)),
        violations=tuple(violations),
    )


def audit_entry(index: RepoIndex, entry: StandardsEntry) -> EntryAudit:
    """Verify one standards entry (vector schema, catalog schema, or schema error)."""
    if entry.schema == "schema_error":
        return EntryAudit(
            entry=entry,
            status="failed",
            violations=(
                Violation(
                    entry_key=entry.key,
                    standards_file=entry.standards_file,
                    line=entry.line,
                    item=entry.item,
                    spec_constant="",
                    code="unrecognized_standards_schema",
                    message=(
                        f"`{entry.standards_file}` contains Markdown table(s) but none match a "
                        "recognized standards vector or catalog header schema (add expected "
                        "headers or `<!-- single-def-vectors: catalog-only -->`)"
                    ),
                ),
            ),
        )
    if entry.skipped:
        return EntryAudit(entry=entry, status="skipped")
    if entry.schema == "catalog":
        return _audit_catalog_entry(index, entry)
    return _audit_vector_entry(index, entry)


def load_baseline(path: Path) -> dict[str, dict[str, str]]:
    """Load an optional JSON baseline `{entry_key: {"file": ..., "why": ...}}`."""
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as err:
        sys.exit(f"{path}: cannot load baseline JSON: {err}")
    if not isinstance(raw, dict):
        sys.exit(f"{path}: expected a JSON object mapping entry keys to baseline records")
    out: dict[str, dict[str, str]] = {}
    for key, val in raw.items():
        if not isinstance(key, str) or not isinstance(val, dict):
            sys.exit(f"{path}: invalid baseline record for {key!r}")
        why = val.get("why", val.get("reason", ""))
        file_val = val.get("file", "")
        if not isinstance(why, str) or not why.strip():
            sys.exit(f"{path}: baseline entry {key!r} must include a non-empty `why` or `reason`")
        if not isinstance(file_val, str):
            sys.exit(f"{path}: baseline entry {key!r} has non-string `file`")
        out[key] = {"file": file_val, "why": why.strip()}
    return out


def discover_standards_files(root: Path, standards_glob: str) -> list[str]:
    """Return sorted repository-relative paths matching `standards_glob` under `root`."""
    resolved_root = root.resolve()
    files: list[str] = []
    for path in sorted(resolved_root.glob(standards_glob)):
        if not path.is_file() or path.is_symlink():
            continue
        try:
            rel = path.resolve().relative_to(resolved_root).as_posix()
        except ValueError:
            continue
        files.append(rel)
    return files


def audit_repository(
    root: Path,
    *,
    standards_glob: str = DEFAULT_STANDARDS_GLOB,
    base_ref: str | None = None,
    baseline: dict[str, dict[str, str]] | None = None,
) -> tuple[list[str], list[EntryAudit]]:
    """Audit matching standards files under `root` (filtered to touched scope when `base_ref` is set)."""
    resolved_root = root.resolve()
    standards_files = discover_standards_files(resolved_root, standards_glob)
    if not standards_files:
        return [], []

    touched: set[str] | None = None
    cmp_base: str | None = None
    touched_lib_lean: tuple[str, ...] = ()
    if base_ref is not None:
        cmp_base = comparison_base(resolved_root, base_ref)
        touched = changed_paths(resolved_root, cmp_base)
        touched_lib_lean = tuple(
            sorted(p for p in touched if p.endswith(".lean") and p.startswith("CslibFrontier/"))
        )

    index = RepoIndex(resolved_root)
    base_decls_cache: dict[str, list[LeanDecl]] = {}
    head_decls_cache: dict[str, list[LeanDecl]] = {}

    def _touched_file_declares(rel: str, names: tuple[str, ...]) -> bool:
        if not names:
            return False
        if rel not in base_decls_cache:
            decls: list[LeanDecl] = []
            if cmp_base is not None:
                shown = _git(resolved_root, "show", f"{cmp_base}:{rel}")
                if shown.returncode == 0:
                    try:
                        decls = parse_lean_file(rel, shown.stdout).decls
                    except ValueError:
                        decls = []
            base_decls_cache[rel] = decls
        if rel not in head_decls_cache:
            try:
                loaded_head = index.load_file(rel)
            except ValueError:
                loaded_head = None
            head_decls_cache[rel] = loaded_head.decls if loaded_head is not None else []
        for decl_list in (base_decls_cache[rel], head_decls_cache[rel]):
            for d in decl_list:
                if not d.public or not d.full_name:
                    continue
                if any(d.full_name == n or d.full_name.endswith("." + n) for n in names):
                    return True
        return False

    base_map = baseline or {}
    audits: list[EntryAudit] = []

    def _entry_sig(e: StandardsEntry) -> tuple:
        return (
            e.schema,
            e.spec_constant,
            e.spec_file,
            e.security_theorems,
            e.security_files,
            e.test_file,
            e.vector_decls,
            e.module_decls,
            e.test_files,
            e.badges,
            e.claims_kernel_decide,
            e.skipped,
        )

    for md_rel in standards_files:
        text = (resolved_root / md_rel).read_text(encoding="utf-8")
        entries = parse_standards_text(resolved_root, md_rel, text)
        base_sigs: set[tuple] = set()
        if cmp_base is not None and touched is not None and md_rel in touched:
            shown = _git(resolved_root, "show", f"{cmp_base}:{md_rel}")
            if shown.returncode == 0:
                base_sigs = {
                    _entry_sig(e)
                    for e in parse_standards_text(resolved_root, md_rel, shown.stdout)
                }
        for entry in entries:
            result = audit_entry(index, entry)
            if touched is not None:
                lean_related: set[str] = set()
                if entry.spec_file:
                    lean_related.add(entry.spec_file)
                if result.resolved_spec_file:
                    lean_related.add(result.resolved_spec_file)
                lean_related.update(m for m, _ in entry.module_decls)
                lean_related.update(entry.security_files)
                lean_related.update(result.resolved_security_files)
                all_test_files: set[str] = set(entry.test_files)
                if entry.test_file:
                    all_test_files.add(entry.test_file)
                lean_related.update(all_test_files)
                for tf in all_test_files:
                    for mod in index.direct_imports(tf):
                        if mod.startswith(("CslibFrontier.", "CslibFrontierTests.")):
                            lean_related.add(_module_to_path(mod))
                    for mod in index.reachable_modules(tf):
                        if (
                            mod.startswith(("CslibFrontier.", "CslibFrontierTests."))
                            and mod not in _GENERIC_CRYPTO_DEPS
                            and not mod.startswith(_GENERIC_CRYPTO_PREFIXES)
                        ):
                            lean_related.add(_module_to_path(mod))
                lean_touched = bool(lean_related.intersection(touched))
                if not lean_touched and touched_lib_lean:
                    implicit_names: list[str] = []
                    if entry.spec_constant and not entry.spec_file:
                        implicit_names.append(entry.spec_constant)
                    if entry.security_theorems and not entry.security_files:
                        implicit_names.extend(entry.security_theorems)
                    if implicit_names:
                        name_tuple = tuple(implicit_names)
                        lean_touched = any(
                            _touched_file_declares(rel, name_tuple) for rel in touched_lib_lean
                        )
                row_touched = entry.standards_file in touched and _entry_sig(entry) not in base_sigs
                if not (lean_touched or row_touched):
                    continue
            if result.status == "failed" and entry.key in base_map:
                result = EntryAudit(
                    entry=result.entry,
                    status="baselined",
                    resolved_constant=result.resolved_constant,
                    resolved_spec_file=result.resolved_spec_file,
                    resolved_security_files=result.resolved_security_files,
                    verified_vectors=result.verified_vectors,
                    verification_modes=result.verification_modes,
                    violations=result.violations,
                )
            audits.append(result)
    return standards_files, audits


def build_json_payload(
    mode: str,
    standards_glob: str,
    standards_files: list[str],
    audits: list[EntryAudit],
) -> dict:
    failed = [a for a in audits if a.status == "failed"]
    return {
        "schema_version": 1,
        "tool": "check_single_def_vectors",
        "mode": mode,
        "standards_glob": standards_glob,
        "summary": {
            "standards_files": len(standards_files),
            "entries_checked": len(audits),
            "ok_entries": sum(1 for a in audits if a.status == "ok"),
            "skipped_entries": sum(1 for a in audits if a.status == "skipped"),
            "baselined_entries": sum(1 for a in audits if a.status == "baselined"),
            "failed_entries": len(failed),
            "violations": sum(len(a.violations) for a in failed),
            "ok": not failed,
        },
        "files": standards_files,
        "entries": [
            {
                "key": a.entry.key,
                "schema": a.entry.schema,
                "standards_file": a.entry.standards_file,
                "line": a.entry.line,
                "item": a.entry.item,
                "spec_constant": a.entry.spec_constant,
                "resolved_constant": a.resolved_constant,
                "resolved_spec_file": a.resolved_spec_file,
                "security_theorems": list(a.entry.security_theorems),
                "test_file": a.entry.test_file,
                "test_files": list(a.entry.test_files),
                "vector_decls": list(a.entry.vector_decls),
                "verified_vectors": list(a.verified_vectors),
                "verification_modes": list(a.verification_modes),
                "status": a.status,
                "violations": [
                    {"code": v.code, "message": v.message} for v in a.violations
                ],
            }
            for a in audits
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default=None,
        help="ratchet mode: audit entries touched since REF (default when no mode is given: origin/main)",
    )
    mode.add_argument(
        "--all",
        action="store_true",
        help="audit all matching standards files and fail on unbaselined violations",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="audit all matching standards files, report findings, and exit 0",
    )
    parser.add_argument(
        "--standards-glob",
        default=DEFAULT_STANDARDS_GLOB,
        help=f"glob relative to --root for standards files (default: {DEFAULT_STANDARDS_GLOB})",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        default=None,
        help="optional JSON baseline file of known legacy vector gaps",
    )
    parser.add_argument(
        "--json",
        nargs="?",
        const="-",
        metavar="FILE",
        help="write machine-readable JSON to FILE (or stdout when omitted or '-')",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (for tests)")
    args = parser.parse_args(argv)

    if args.report:
        mode_name = "report"
        base_ref = None
    elif args.all:
        mode_name = "all"
        base_ref = None
    else:
        mode_name = "base"
        base_ref = args.base if args.base is not None else "origin/main"

    baseline: dict[str, dict[str, str]] = {}
    if args.baseline is not None:
        b_path = args.baseline if args.baseline.is_absolute() else args.root / args.baseline
        baseline = load_baseline(b_path)

    standards_files, audits = audit_repository(
        args.root,
        standards_glob=args.standards_glob,
        base_ref=base_ref,
        baseline=baseline,
    )
    failed = [a for a in audits if a.status == "failed"]

    if args.json is not None:
        payload = build_json_payload(mode_name, args.standards_glob, standards_files, audits)
        write_json(args.json, payload)

    if args.json != "-":
        if not standards_files:
            print(
                f"Single-definition vector check ({mode_name}): no standards files matching "
                f"`{args.standards_glob}`."
            )
        elif not failed:
            ok_n = sum(1 for a in audits if a.status == "ok")
            base_n = sum(1 for a in audits if a.status == "baselined")
            skip_n = sum(1 for a in audits if a.status == "skipped")
            print(
                f"Single-definition vector check ({mode_name}): passed "
                f"({len(standards_files)} file(s), {ok_n} verified, "
                f"{base_n} baselined, {skip_n} skipped)."
            )
        else:
            stream = sys.stdout if args.report else sys.stderr
            print(
                f"Single-definition vector check ({mode_name}): "
                f"{len(failed)} failing entry(ies) across {len(standards_files)} standards file(s):",
                file=stream,
            )
            for audit in failed:
                for v in audit.violations:
                    print(
                        f"  {v.standards_file}:{v.line} [{v.code}] ({v.item}): {v.message}",
                        file=stream,
                    )

    if args.report:
        return 0
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
