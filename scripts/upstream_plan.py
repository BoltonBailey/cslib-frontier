#!/usr/bin/env python3
"""DAG-aware upstream readiness and PR-batch planner for cslib and Mathlib.

Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Scans `CslibFrontier/` without invoking Lean, recording each module's `-- upstream:`
marker classification, `public import` vs. private `import` edges, external `Cslib.*`
and `Mathlib.*` imports, line count, public declaration count, `references.bib`
citations, and readiness warnings (baseline entries, in-flight/vendored blockers,
docstring issue references, and `Cslib.*` dependencies in Mathlib candidates).

Subcommands:
    summary          Whole-repository marker census, blocker impact, and top batches (default)
    leaves           Modules with zero non-`Init`, non-`merged` `CslibFrontier.*` dependencies
    batches          Minimal downward-closed reviewable PR slices within file/line budgets
    slice            Ordered transitive `CslibFrontier.*` closure for target module(s)
    prepare-mathlib  Inspect or export Mathlib candidate module(s) with destination/import checks
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
import json
import os
import pathlib
import re
import sys
from typing import Any

_SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from check_hygiene import (  # noqa: E402
    BIB_KEY_RE,
    CITATION_KEY_RE,
    CITATION_SEGMENT_RE,
    DOC_BLOCKQUOTE_RE,
    DOC_BRACKET_RE,
)
from lean_source import CHAR_LITERAL, COMMENT_SPECIAL, STRING_SPECIAL, comment_spans  # noqa: E402
from upstream import (  # noqa: E402
    LIB,
    MODULE_REF_RE,
    SUBMITTED_RE,
    TITLE_RE,
    UPSTREAM_LIB,
    VENDORED_NOTE_RE,
    VENDORED_RE,
    consume_marker_span,
)

ROOT = _SCRIPT_DIR.parent
INIT_MODULE = f"{LIB}.Init"
UPSTREAM_INIT = f"{UPSTREAM_LIB}.Init"
MATHLIB_LIB = "Mathlib"

# Fast single-pass lexer skipping primed identifiers (`h'`) directly in the regex engine.
NORMAL_SPECIAL_RE = re.compile(r"--|/-|(?<![\w'!?])'|\"|(?<![\w'!?.])r#*\"")
AUTHORS_RE = re.compile(r"^[ \t]*Authors:\s*(?P<authors>.+?)(?:\n[ \t]*\n|\Z)", re.M | re.S)

MERGED_RE = re.compile(r"^merged(?:\s+@(?P<sha>[0-9a-f]{7,40}))?(?:\s+(?P<note>.*))?$")
LOCAL_ONLY_RE = re.compile(r"^local-only(?:\s*\((?P<paren>.*)\)|\s+(?P<rest>.*))?$")

CORE_CANDIDATE_RE = re.compile(r"^\(\s*(?P<repo>Lean(?:\s+core)?|Batteries)\b[,:\s]*(?P<rest>.*)$")
MATHLIB_MARKER_RE = re.compile(
    r"^(?:\(\s*Mathlib\b|\(\s*to\s+Mathlib\b|\([^)]*\bintended\s+for\s+Mathlib\b|"
    r"\([^)]*\bto\s+Mathlib,)"
)
SPLIT_BACKTICK_MATHLIB_RE = re.compile(
    r"`(Mathlib/[^`\s]+/)`\s+`([^`\s]+(?:\.lean)?)`"
)
# Capture complete `Mathlib/...` path tokens, including brace groups and invalid segments so
# malformed or traversal paths (`..`, `//`, `\`, `{a,b}`) are expanded or rejected, never truncated.
MATHLIB_PATH_TOKEN_RE = re.compile(r"Mathlib/[^\s`]+")
MATHLIB_DOT_PATH_RE = re.compile(r"\bMathlib(?:\.[A-Z][A-Za-z0-9_']*)+")
MATHLIB_SHORT_PREFIX_RE = re.compile(
    r"^\(\s*Mathlib(?:[,:\s]+(?:next\s+to|beside|with|in|into|for))?\s+"
    r"`?(?P<rel>[A-Z][A-Za-z0-9_']*(?:/[A-Z][A-Za-z0-9_']*)+(?:\.lean|/)?)`?"
)
MATHLIB_SEGMENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
BRACE_GROUP_RE = re.compile(r"\{([^{}]*)\}")
MAX_BRACE_EXPANSIONS = 16

CSLIB_SLASH_PATH_RE = re.compile(r"Cslib/[A-Za-z0-9_.'/{},]+")
CORE_SLASH_PATH_RE = re.compile(r"(?:Init|Std|Lean|Batteries)/[A-Za-z0-9_.'/]+")
CORE_DOT_PATH_RE = re.compile(r"\b(?:Init|Std|Lean|Batteries)(?:\.[A-Z][A-Za-z0-9_']*)+")
ADDITION_HINT_RE = re.compile(
    r"\b(?:additions?\s+to|next\s+to|beside|with|in|into|belong\s+in)\b", re.I
)
NEW_FILE_HINT_RE = re.compile(r"\bnew\s+file\b", re.I)
CSLIB_WORD_RE = re.compile(r"\bcslib\b", re.I)
CSLIB_CODE_REF_RE = re.compile(r"\bCslib\b")

DOC_FENCE_RE = re.compile(
    r"^[ \t]*(?P<fence>`{3,}|~{3,})[^\n]*\n.*?(?:\n[ \t]*(?P=fence)[ \t]*(?=\n|$)|\Z)",
    re.M | re.S,
)
DOC_INLINE_RE = re.compile(
    r"(?P<escape>\\.)"
    r"|(?P<math>\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)"
    r"|(?P<link>(?<!!)\[(?P<link_text>(?:`+[^`\n]*`+|\\.|[^\[\]`\\])*)\]\(\s*"
    r"(?P<link_target><[^>\s]+>|[^)\s\"']+)"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)\n]*\)))?\s*\))"
    r"|(?P<code_fence>`+)(?P<code>(?:(?!\n[ \t]*\n)[\s\S])+?)(?<!`)(?P=code_fence)(?!`)"
)
FAST_DOC_DIGIT_RE = re.compile(r"\d")

STANDALONE_CODE_ISSUE_RE = re.compile(r"^\s*#(?P<num>\d{3,5})\s*$")
BARE_ISSUE_RE = re.compile(r"(?<![&\w/`\\])#(?P<num>\d{3,5})\b")
EXTERNAL_ISSUE_PREFIX_RE = re.compile(
    r"(?:cslib|mathlib4?|lean4?|batteries)(?:\s+(?:PR|issue|pull\s+request))?\s*$", re.I
)
EXTERNAL_REPO_URL_RE = re.compile(
    r"github\.com/(?:leanprover(?:-community)?/[\w.-]+)/(?:pull|issues)/\d+", re.I
)
FRONTIER_ISSUE_URL_RE = re.compile(
    r"github\.com/cslib-community/cslib-frontier/(?:issues|pull)/(?P<num>\d+)", re.I
)
OPEN_GAP_CONTEXT_RE = re.compile(
    r"\b(?:remains?\s+open|stays?\s+open|open\s+(?:in|under)|tracked\s+(?:in|under|separately|by)|"
    r"not\s+(?:yet\s+)?(?:formalized|certified|proved|proven)|blocked\s+on|stand-in|"
    r"deferred\s+to|uncharged|left\s+to)\b",
    re.I,
)

TOP_STATEMENT_RE = re.compile(
    r"^(?:(?:open|set_option)\b[^\n]*?(?<![\w'.!?])in[ \t]+)*"
    r"(?:@\[(?:[^\]\n]|\[[^\]\n]*\])*\]\s*)*"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped|local|meta)\s+)*)"
    r"(?P<kw>theorem|lemma|def|abbrev|opaque|axiom|constant|instance|structure|class|"
    r"inductive|irreducible_def|alias|section|namespace|mutual|end)\b"
    r"(?:[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_'.!?]*))?",
    re.M,
)
DECL_KEYWORDS = frozenset({
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "constant",
    "instance",
    "structure",
    "class",
    "inductive",
    "irreducible_def",
    "alias",
})

MARKER_KIND_ORDER = (
    "cslib-candidate",
    "cslib-annotated",
    "mathlib-candidate",
    "core-candidate",
    "submitted",
    "vendored",
    "merged",
    "local-only",
    "missing",
    "unknown",
)


@dataclass(frozen=True)
class HeaderImport:
    module: str
    is_public: bool
    is_meta: bool
    is_all: bool
    mod_start: int
    mod_end: int
    stmt_start: int
    stmt_end: int


@dataclass(frozen=True)
class MarkerSpan:
    status: str
    line_start: int
    span_end: int


@dataclass(frozen=True)
class MarkerInfo:
    kind: str
    raw: str
    note: str | None = None
    pr: int | None = None
    owner: str | None = None
    branch: str | None = None
    sha: str | None = None
    target_dest: str | None = None
    all_dests: tuple[str, ...] = ()
    dest_kind: str | None = None
    target_area: str | None = None
    is_addition: bool = False
    split_target: bool = False

    @property
    def group_label(self) -> str | None:
        if self.kind == "submitted" and self.pr is not None:
            return f"#{self.pr}"
        if self.kind == "vendored" and self.owner and self.branch:
            return f"{self.owner}:{self.branch}"
        return None


@dataclass(frozen=True)
class ModuleRecord:
    module: str
    path: str
    area: str
    loc: int
    has_module_kw: bool
    marker: MarkerInfo
    secondary_markers: tuple[MarkerInfo, ...]
    has_vendored_note: bool
    title: str | None
    authors: str | None
    public_decls: int
    imports_init: bool
    local_public_imports: tuple[str, ...]
    local_private_imports: tuple[str, ...]
    cslib_imports: tuple[str, ...]
    mathlib_imports: tuple[str, ...]
    other_imports: tuple[str, ...]
    uses_cslib_namespace: bool
    citations: tuple[str, ...]
    issue_refs: tuple[int, ...]
    open_gap_refs: tuple[int, ...]
    warnings: tuple[str, ...]

    @property
    def local_imports(self) -> tuple[str, ...]:
        seen: dict[str, None] = {}
        for mod in self.local_public_imports:
            seen[mod] = None
        for mod in self.local_private_imports:
            seen[mod] = None
        return tuple(seen)

    @property
    def cslib_non_init_imports(self) -> tuple[str, ...]:
        return tuple(m for m in self.cslib_imports if m != UPSTREAM_INIT)


@dataclass(frozen=True)
class BatchPlan:
    batch_id: str
    target: str
    kind: str
    area: str
    destination_hint: str | None
    modules: tuple[str, ...]
    file_count: int
    total_loc: int
    public_decls: int
    direct_unblocks: int
    transitive_fanout: int
    unblocks_per_100_loc: float
    fanout_per_100_loc: float
    citations: tuple[str, ...]
    cslib_non_init_imports: tuple[str, ...]
    warnings: tuple[str, ...]

    @property
    def clean(self) -> bool:
        return not self.warnings


class CycleError(ValueError):
    """Raised when a requested dependency slice or export contains a local import cycle."""


def unwrap_outer_parens(text: str) -> str:
    text = text.strip()
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        for idx, ch in enumerate(text):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(text) - 1:
                    return text
        if depth == 0:
            return text[1:-1].strip()
    return text


def _strip_token_punct(tok: str) -> str:
    """Strip trailing sentence punctuation (`.,;:)'\"`) from a scanned path token."""
    out = tok.rstrip(".,;:)'\"")
    # Preserve a trailing `.` only when the entire tail is `..` so traversal is caught, not masked.
    if tok.endswith("/..") or tok.endswith("/."):
        return tok
    return out


def expand_brace_path(token: str, max_expansions: int = MAX_BRACE_EXPANSIONS) -> list[str] | None:
    """Expand shell-style `{a,b}` alternatives in a path token, or return `None` if malformed."""
    if "{" not in token and "}" not in token:
        return [token]
    items = [token]
    while any("{" in it or "}" in it for it in items):
        next_items: list[str] = []
        for it in items:
            m = BRACE_GROUP_RE.search(it)
            if m is None:
                if "{" in it or "}" in it:
                    return None
                next_items.append(it)
                continue
            alts = m.group(1).split(",")
            if len(alts) < 2:
                return None
            prefix, suffix = it[:m.start()], it[m.end():]
            for alt in alts:
                next_items.append(prefix + alt + suffix)
                if len(next_items) > max_expansions:
                    return None
        items = next_items
    return items


def normalize_mathlib_path(raw: str, *, require_file: bool = False) -> str | None:
    """Validate and normalize a `Mathlib/...` relative path; reject `.`, `..`, `//`, `\\`, dots."""
    if not raw or "\\" in raw or "//" in raw or "{" in raw or "}" in raw or raw.startswith("/"):
        return None
    if any(ch.isspace() for ch in raw):
        return None
    if raw.endswith(".lean"):
        body = raw.removesuffix(".lean")
        parts = body.split("/")
        if len(parts) < 2 or parts[0] != MATHLIB_LIB:
            return None
        if not all(MATHLIB_SEGMENT_RE.fullmatch(p) for p in parts):
            return None
        return "/".join(parts) + ".lean"
    if require_file:
        return None
    is_dir = raw.endswith("/")
    body = raw[:-1] if is_dir else raw
    parts = body.split("/")
    if len(parts) < 2 or parts[0] != MATHLIB_LIB:
        return None
    if not all(MATHLIB_SEGMENT_RE.fullmatch(p) for p in parts):
        return None
    return "/".join(parts) + ("/" if is_dir else "")


def validate_mathlib_dest_override(override_dest: str) -> str:
    """Validate an explicit `--dest` argument and return normalized `Mathlib/.../*.lean`."""
    cleaned = override_dest.strip()
    if (
        not cleaned
        or "\\" in cleaned
        or "//" in cleaned
        or "{" in cleaned
        or "}" in cleaned
        or cleaned.startswith("/")
    ):
        raise ValueError(
            f"invalid Mathlib destination {override_dest!r}; expected Mathlib/<Path>.lean"
        )
    if cleaned in (MATHLIB_LIB, f"{MATHLIB_LIB}.lean"):
        raise ValueError(
            f"invalid Mathlib destination {override_dest!r}; expected Mathlib/<Path>.lean"
        )
    if cleaned.startswith(f"{MATHLIB_LIB}.") and "/" not in cleaned and not cleaned.endswith(".lean"):
        candidate = cleaned.replace(".", "/") + ".lean"
    else:
        candidate = cleaned if cleaned.endswith(".lean") else f"{cleaned}.lean"
        if not candidate.startswith(f"{MATHLIB_LIB}/"):
            candidate = f"{MATHLIB_LIB}/{candidate}"
    normalized = normalize_mathlib_path(candidate, require_file=True)
    if normalized is None:
        raise ValueError(
            f"invalid Mathlib destination {override_dest!r}; expected Mathlib/<Path>.lean "
            "with non-empty, dot-free identifier components"
        )
    return normalized


def check_mathlib_containment(write_base: pathlib.Path, dest_rel: str) -> str | None:
    """Return an error message if `write_base / dest_rel` is not strictly inside `Mathlib/`."""
    if normalize_mathlib_path(dest_rel, require_file=True) is None:
        return f"invalid Mathlib destination path {dest_rel!r}"
    mathlib_dir = write_base / MATHLIB_LIB
    if mathlib_dir.is_symlink():
        return f"refusing to write through symlinked Mathlib root {mathlib_dir}"
    mathlib_resolved = mathlib_dir.resolve(strict=False)
    target_resolved = (write_base / dest_rel).resolve(strict=False)
    if target_resolved == mathlib_resolved or not target_resolved.is_relative_to(mathlib_resolved):
        return f"destination {dest_rel!r} escapes {mathlib_resolved}"
    return None


def _mathlib_area_of(dest: str | None, note: str | None) -> str:
    if dest:
        parts = [p for p in dest.removesuffix(".lean").split("/") if p]
        if len(parts) >= 3:
            return f"{parts[0]}/{parts[1]}/{parts[2]}"
        if len(parts) >= 2:
            return f"{parts[0]}/{parts[1]}"
        return parts[0]
    if note:
        stripped = re.sub(r"^Mathlib\b[,:\s]*", "", note).strip()
        if stripped:
            return "Mathlib (topic hint)"
    return "Mathlib (unspecified)"


def parse_marker(raw: str) -> MarkerInfo:
    """Classify a normalized `-- upstream:` marker status string."""
    status = " ".join(raw.split())
    if not status:
        return MarkerInfo(kind="missing", raw="")
    if status == "candidate":
        return MarkerInfo(kind="cslib-candidate", raw=status)
    if m := SUBMITTED_RE.fullmatch(status):
        return MarkerInfo(
            kind="submitted",
            raw=status,
            note=m.group("note") or None,
            pr=int(m.group("pr")),
            sha=m.group("sha"),
        )
    if m := VENDORED_RE.fullmatch(status):
        branch = m.group("branch")
        owner = m.group("owner") or branch.split("/")[0]
        return MarkerInfo(
            kind="vendored",
            raw=status,
            note=m.group("note") or None,
            owner=owner,
            branch=branch,
            sha=m.group("sha"),
        )
    if m := MERGED_RE.match(status):
        return MarkerInfo(
            kind="merged",
            raw=status,
            note=m.group("note") or None,
            sha=m.group("sha"),
        )
    if m := LOCAL_ONLY_RE.match(status):
        note = (m.group("paren") or m.group("rest") or "").strip() or None
        return MarkerInfo(kind="local-only", raw=status, note=note)
    if status.startswith("candidate ") or status.startswith("candidate("):
        rest = status[len("candidate"):].strip()
        inner = unwrap_outer_parens(rest)

        if cm := CORE_CANDIDATE_RE.match(rest):
            repo = "Batteries" if cm.group("repo").startswith("Batteries") else "Lean"
            dests = [_strip_token_punct(p) for p in CORE_SLASH_PATH_RE.findall(inner)]
            if not dests:
                dests = [p.replace(".", "/") + ".lean" for p in CORE_DOT_PATH_RE.findall(inner)]
            dest = dests[0] if dests else None
            return MarkerInfo(
                kind="core-candidate",
                raw=status,
                note=inner,
                target_dest=dest,
                all_dests=tuple(dict.fromkeys(dests)),
                dest_kind="file" if dest and dest.endswith(".lean") else "area",
                target_area=repo,
                is_addition=bool(ADDITION_HINT_RE.search(inner)),
            )

        if MATHLIB_MARKER_RE.match(rest):
            normalized = SPLIT_BACKTICK_MATHLIB_RE.sub(r"`\1\2`", inner)
            raw_tokens = [_strip_token_punct(t) for t in MATHLIB_PATH_TOKEN_RE.findall(normalized)]
            dests_list: list[str] = []
            saw_invalid_path = False

            for tok in raw_tokens:
                if tok == f"{MATHLIB_LIB}/":
                    continue
                expanded = expand_brace_path(tok)
                if expanded is None:
                    saw_invalid_path = True
                    continue
                for cand in expanded:
                    if cand == f"{MATHLIB_LIB}/":
                        continue
                    valid = normalize_mathlib_path(cand, require_file=False)
                    if valid is None:
                        saw_invalid_path = True
                    else:
                        dests_list.append(valid)

            if not raw_tokens and not saw_invalid_path:
                for dot in MATHLIB_DOT_PATH_RE.findall(normalized):
                    valid = normalize_mathlib_path(dot.replace(".", "/") + ".lean", require_file=True)
                    if valid:
                        dests_list.append(valid)
            if not dests_list and not saw_invalid_path:
                short_src = SPLIT_BACKTICK_MATHLIB_RE.sub(r"`\1\2`", rest)
                if sm := MATHLIB_SHORT_PREFIX_RE.match(short_src):
                    valid = normalize_mathlib_path(
                        f"{MATHLIB_LIB}/{_strip_token_punct(sm.group('rel'))}",
                        require_file=False,
                    )
                    if valid:
                        dests_list.append(valid)

            split_target = bool(CSLIB_WORD_RE.search(normalized))
            if saw_invalid_path:
                return MarkerInfo(
                    kind="mathlib-candidate",
                    raw=status,
                    note=inner,
                    target_dest=None,
                    all_dests=(),
                    dest_kind="invalid",
                    target_area="Mathlib (invalid path)",
                    split_target=split_target,
                )

            dests = list(dict.fromkeys(dests_list))
            dest = dests[0] if dests else None
            has_addition = bool(ADDITION_HINT_RE.search(normalized)) or len(dests) > 1
            has_new_file = bool(NEW_FILE_HINT_RE.search(normalized))
            if dest is None:
                hint = re.sub(r"^Mathlib\b[,:\s]*", "", normalized).strip()
                dest_kind = "topic" if hint and hint.lower() != "mathlib" else "unspecified"
            elif len(dests) > 1:
                dest_kind = "multi-file"
            elif dest.endswith(".lean"):
                if has_new_file:
                    dest_kind = "new-file"
                elif has_addition:
                    dest_kind = "existing-or-beside"
                else:
                    dest_kind = "file"
            elif dest.endswith("/"):
                dest_kind = "directory"
            else:
                dest_kind = "module-or-area"

            return MarkerInfo(
                kind="mathlib-candidate",
                raw=status,
                note=inner,
                target_dest=dest,
                all_dests=tuple(dests),
                dest_kind=dest_kind,
                target_area=_mathlib_area_of(dest, normalized),
                is_addition=has_addition and not has_new_file,
                split_target=split_target,
            )

        cslib_paths: list[str] = []
        for raw_cs in CSLIB_SLASH_PATH_RE.findall(inner):
            cleaned_cs = _strip_token_punct(raw_cs)
            for exp in expand_brace_path(cleaned_cs) or [cleaned_cs]:
                cslib_paths.append(exp)
        unique_cs = tuple(dict.fromkeys(cslib_paths))
        is_add = bool(ADDITION_HINT_RE.search(inner))
        return MarkerInfo(
            kind="cslib-annotated",
            raw=status,
            note=inner,
            target_dest=unique_cs[0] if unique_cs else None,
            all_dests=unique_cs,
            dest_kind="addition" if is_add else "annotated",
            target_area=UPSTREAM_LIB,
            is_addition=is_add,
        )

    return MarkerInfo(kind="unknown", raw=status)


def load_bibliography(root: pathlib.Path) -> tuple[frozenset[str], dict[str, str]]:
    """Return `(keys, key_to_entry_block)` from `references.bib` if present."""
    bib_path = root / "references.bib"
    if not bib_path.is_file():
        return frozenset(), {}
    text = bib_path.read_text(encoding="utf-8")
    matches = list(BIB_KEY_RE.finditer(text))
    if not matches:
        return frozenset(), {}
    entries: dict[str, str] = {}
    for idx, match in enumerate(matches):
        key = match.group(1)
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        entries[key] = text[match.start():end].rstrip()
    return frozenset(entries), entries


def format_bib_entries(keys: list[str] | tuple[str, ...], bib_entries: dict[str, str]) -> str:
    """Format requested `references.bib` entries in case-insensitive key order."""
    blocks = [
        bib_entries[key]
        for key in sorted(dict.fromkeys(keys), key=lambda k: (k.casefold(), k))
        if key in bib_entries
    ]
    return ("\n\n".join(blocks) + "\n") if blocks else ""


def extract_files_bibtex(
    root: pathlib.Path, paths: list[pathlib.Path]
) -> tuple[list[str], str]:
    """Return `(resolved_keys, formatted_bibtex)` for docstring citations in `paths`."""
    bib_keys, bib_entries = load_bibliography(root)
    if not bib_entries:
        return [], ""
    yearless = frozenset(k for k in bib_keys if not FAST_DOC_DIGIT_RE.search(k))
    needed: set[str] = set()
    for path in paths:
        _, _, _, docstrings, _ = lex_comments_and_code(path.read_text(encoding="utf-8"))
        for _, doc_body in docstrings:
            cites, _, _ = scan_docstring(doc_body, bib_keys, yearless)
            needed.update(cites)
    resolved = sorted(
        (k for k in needed if k in bib_entries), key=lambda k: (k.casefold(), k)
    )
    return resolved, format_bib_entries(resolved, bib_entries)


def load_baselines(root: pathlib.Path) -> dict[str, list[str]]:
    """Map relative Lean path -> deterministic baseline warning tags."""
    scripts_dir = root / "scripts"
    by_path: dict[str, list[str]] = defaultdict(list)

    def read_json(name: str) -> Any:
        path = scripts_dir / name
        if not path.is_file():
            return None
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return None

    for filename, tag in (
        ("projection_chains_baseline.json", "projection_chains"),
        ("tidy_surface_baseline.json", "tidy_surface"),
    ):
        data = read_json(filename)
        if isinstance(data, dict):
            for rel, val in sorted(data.items()):
                count = len(val) if isinstance(val, list) else val
                if isinstance(rel, str) and (not isinstance(count, int) or count > 0):
                    suffix = f"({count})" if isinstance(count, int) else ""
                    by_path[rel].append(f"baseline:{tag}{suffix}")

    enc = read_json("encoding_readability_baseline.json")
    if isinstance(enc, dict):
        for rel, val in sorted(enc.items()):
            if isinstance(rel, str) and val:
                by_path[rel].append("baseline:encoding_readability")

    sec = read_json("security_premises_baseline.json")
    if isinstance(sec, dict):
        sec_counts: Counter[str] = Counter(
            entry["module"]
            for entry in sec.values()
            if isinstance(entry, dict) and isinstance(entry.get("module"), str)
        )
        for rel, count in sorted(sec_counts.items()):
            by_path[rel].append(f"baseline:security_premises({count})")

    red = read_json("reduction_witnesses_baseline.json")
    if isinstance(red, dict):
        gap_counts: Counter[str] = Counter()
        other_counts: Counter[str] = Counter()
        for entry in red.values():
            if isinstance(entry, dict) and isinstance(entry.get("module"), str):
                (gap_counts if entry.get("kind") == "gap" else other_counts)[entry["module"]] += 1
        for rel in sorted(set(gap_counts) | set(other_counts)):
            if gap_counts[rel]:
                by_path[rel].append(f"baseline:reduction_witnesses_gap({gap_counts[rel]})")
            elif other_counts[rel]:
                by_path[rel].append(f"baseline:reduction_witnesses({other_counts[rel]})")

    return dict(by_path)


def _blank_preserving_newlines(match: re.Match[str]) -> str:
    """Replace every non-newline character with a space, preserving exact character offsets."""
    return "\n".join(" " * len(part) for part in match.group(0).split("\n"))


def scan_docstring(
    doc: str, bib_keys: frozenset[str], yearless_bib_keys: frozenset[str] = frozenset()
) -> tuple[set[str], set[int], set[int]]:
    """Extract `(citation_keys, issue_refs, open_gap_refs)` from one docstring body."""
    has_bracket = "[" in doc
    has_hash = "#" in doc
    if not has_bracket and not has_hash:
        return set(), set(), set()
    has_digit = bool(FAST_DOC_DIGIT_RE.search(doc))
    has_yearless = bool(
        has_bracket and yearless_bib_keys and any(k in doc for k in yearless_bib_keys)
    )
    if not has_digit and not has_yearless:
        return set(), set(), set()
    need_cites = has_bracket and (has_digit or has_yearless)
    need_issues = (has_hash and has_digit) or ("github.com/cslib-community" in doc)
    if not need_cites and not need_issues:
        return set(), set(), set()

    masked = doc
    if "```" in masked or "~~~" in masked:
        masked = DOC_FENCE_RE.sub(_blank_preserving_newlines, masked)
    if ">" in masked:
        masked = DOC_BLOCKQUOTE_RE.sub(_blank_preserving_newlines, masked)

    issue_positions: list[tuple[int, int]] = []
    if "`" in masked or "$" in masked or "\\" in masked or "](" in masked:
        pre_inline = masked

        def replace_inline(m: re.Match[str]) -> str:
            if need_issues:
                code_body = m.group("code")
                if code_body is not None:
                    if cm := STANDALONE_CODE_ISSUE_RE.match(code_body):
                        prefix = pre_inline[max(0, m.start() - 40):m.start()]
                        if not EXTERNAL_ISSUE_PREFIX_RE.search(prefix):
                            issue_positions.append((m.start(), int(cm.group("num"))))
                else:
                    target = m.group("link_target")
                    if target is not None:
                        raw_target = target.strip("<>")
                        if fm := FRONTIER_ISSUE_URL_RE.search(raw_target):
                            issue_positions.append((m.start(), int(fm.group("num"))))
                        elif not EXTERNAL_REPO_URL_RE.search(raw_target):
                            link_text = m.group("link_text") or ""
                            for bm in BARE_ISSUE_RE.finditer(link_text):
                                issue_positions.append((m.start(), int(bm.group("num"))))
            return _blank_preserving_newlines(m)

        masked = DOC_INLINE_RE.sub(replace_inline, masked)

    citations: set[str] = set()
    if need_cites:
        for bracket in DOC_BRACKET_RE.finditer(masked):
            for segment in CITATION_SEGMENT_RE.finditer(bracket.group(1)):
                key = segment.group(0).strip()
                if not key:
                    continue
                if bib_keys:
                    if key in bib_keys:
                        citations.add(key)
                elif CITATION_KEY_RE.fullmatch(key):
                    citations.add(key)

    if need_issues:
        for bm in BARE_ISSUE_RE.finditer(masked):
            prefix = masked[max(0, bm.start() - 40):bm.start()]
            if not EXTERNAL_ISSUE_PREFIX_RE.search(prefix):
                issue_positions.append((bm.start(), int(bm.group("num"))))

    issues: set[int] = set()
    open_gaps: set[int] = set()
    for pos, num in issue_positions:
        issues.add(num)
        win_start = max(0, pos - 90)
        win_end = min(len(doc), pos + 60)
        for sep in ("\n\n", ". ", ".\n"):
            s_idx = doc.rfind(sep, win_start, pos)
            if s_idx >= 0:
                win_start = max(win_start, s_idx + len(sep))
            e_idx = doc.find(sep, pos, win_end)
            if e_idx >= 0:
                win_end = min(win_end, e_idx)
        if OPEN_GAP_CONTEXT_RE.search(doc[win_start:win_end]):
            open_gaps.add(num)

    return citations, issues, open_gaps


def parse_header_imports(text: str) -> tuple[bool, list[HeaderImport]]:
    """Lex a Lean file header iteratively, returning `(has_module_kw, imports)` with byte offsets."""
    n = len(text)

    def skip_trivia(idx: int) -> tuple[int, bool]:
        while idx < n:
            ch = text[idx]
            if ch in (" ", "\t", "\r", "\n"):
                idx += 1
                continue
            if ch == "-" and idx + 1 < n and text[idx + 1] == "-":
                nl = text.find("\n", idx + 2)
                if nl < 0:
                    return n, False
                idx = nl + 1
                continue
            if ch == "/" and idx + 1 < n and text[idx + 1] == "-":
                if text.startswith(("/-!", "/--"), idx) and not text.startswith("/---", idx):
                    return idx, True
                depth = 1
                idx += 2
                while idx < n and depth > 0:
                    m = COMMENT_SPECIAL.search(text, idx)
                    if not m:
                        return n, False
                    depth += 1 if m[0] == "/-" else -1
                    idx = m.end()
                continue
            break
        return idx, False

    def read_token(idx: int) -> tuple[str | None, int, int]:
        idx, hit_doc = skip_trivia(idx)
        if hit_doc or idx >= n:
            return None, idx, idx
        start = idx
        while idx < n and not text[idx].isspace() and not text.startswith(("--", "/-"), idx):
            idx += 1
        return text[start:idx], start, idx

    has_module = False
    tok, start, end = read_token(0)
    if tok == "module":
        has_module = True
        tok, start, end = read_token(end)
    if tok == "prelude":
        tok, start, end = read_token(end)

    imports: list[HeaderImport] = []
    while tok is not None:
        stmt_start = start
        is_public = is_meta = is_all = False
        cur_tok, cur_end = tok, end
        if cur_tok == "public":
            is_public = True
            cur_tok, _, cur_end = read_token(cur_end)
        if cur_tok == "meta":
            is_meta = True
            cur_tok, _, cur_end = read_token(cur_end)
        if cur_tok != "import":
            break
        nxt_tok, nxt_start, nxt_end = read_token(cur_end)
        if nxt_tok == "all":
            is_all = True
            nxt_tok, nxt_start, nxt_end = read_token(nxt_end)
        if nxt_tok is None:
            break
        imports.append(
            HeaderImport(
                module=nxt_tok,
                is_public=is_public,
                is_meta=is_meta,
                is_all=is_all,
                mod_start=nxt_start,
                mod_end=nxt_end,
                stmt_start=stmt_start,
                stmt_end=nxt_end,
            )
        )
        tok, start, end = read_token(nxt_end)
    return has_module, imports


def lex_comments_and_code(
    text: str,
) -> tuple[list[MarkerSpan], bool, str | None, list[tuple[bool, str]], str]:
    """Single-pass lexer returning `(markers, has_vendored_note, authors, docstrings, code)`."""
    n = len(text)
    line_comments: list[tuple[int, int]] = []
    docstrings: list[tuple[bool, str]] = []
    authors: str | None = None
    saw_first_block = False
    code_parts: list[str] = []
    pos = 0

    def append_masked(start: int, end: int) -> None:
        nl_count = text.count("\n", start, end)
        code_parts.append("\n" * nl_count if nl_count else " " * (end - start))

    while pos < n:
        match = NORMAL_SPECIAL_RE.search(text, pos)
        if not match:
            code_parts.append(text[pos:])
            break
        j = match.start()
        if j > pos:
            code_parts.append(text[pos:j])
        tok = match[0]
        if tok == "--":
            nl = text.find("\n", j + 2)
            end = n if nl < 0 else nl
            line_comments.append((j, end))
            code_parts.append(" ")
            pos = end
        elif tok == "/-":
            is_mod_doc = text.startswith("/-!", j)
            is_decl_doc = text.startswith("/--", j) and not text.startswith("/---", j)
            depth = 1
            k = j + 2
            close_start = n
            while k < n and depth > 0:
                cm = COMMENT_SPECIAL.search(text, k)
                if not cm:
                    k = n
                    break
                if cm[0] == "/-":
                    depth += 1
                else:
                    depth -= 1
                    if depth == 0:
                        close_start = cm.start()
                k = cm.end()
            if not saw_first_block and not is_mod_doc and not is_decl_doc and j < 64:
                saw_first_block = True
                if am := AUTHORS_RE.search(text[j + 2:close_start]):
                    authors = " ".join(am.group("authors").split())
            if is_mod_doc or is_decl_doc:
                docstrings.append((is_mod_doc, text[j + 3:close_start]))
            append_masked(j, k)
            pos = k
        elif tok == "'":
            if lit := CHAR_LITERAL.match(text, j):
                append_masked(j, lit.end())
                pos = lit.end()
            else:
                code_parts.append("'")
                pos = j + 1
        elif tok == '"':
            k = j + 1
            while k < n:
                sm = STRING_SPECIAL.search(text, k)
                if not sm:
                    k = n
                    break
                if text[sm.start()] == "\\":
                    k = min(n, sm.start() + 2)
                else:
                    k = sm.end()
                    break
            append_masked(j, k)
            pos = k
        else:
            close = '"' + tok[1:-1]
            end_idx = text.find(close, match.end())
            k = n if end_idx < 0 else end_idx + len(close)
            append_masked(j, k)
            pos = k

    markers: list[MarkerSpan] = []
    has_vendored_note = False
    idx = 0
    while idx < len(line_comments):
        if consumed := consume_marker_span(text, line_comments, idx):
            status, line_start, span_end, idx = consumed
            markers.append(MarkerSpan(status=status, line_start=line_start, span_end=span_end))
            continue
        c_start, c_end = line_comments[idx]
        line_start = text.rfind("\n", 0, c_start) + 1
        if not text[line_start:c_start].strip() and VENDORED_NOTE_RE.match(text[c_start:c_end]):
            has_vendored_note = True
        idx += 1

    return markers, has_vendored_note, authors, docstrings, "".join(code_parts)


def count_public_decls(code: str, has_module_kw: bool) -> int:
    """Count top-level public declarations respecting Lean 4 `module` section scoping."""
    default_pub = not has_module_kw
    stack: list[tuple[str, str, bool]] = []
    count = 0

    for m in TOP_STATEMENT_RE.finditer(code):
        mods = m.group("mods").split()
        kw = m.group("kw")
        name = m.group("name")
        cur_pub = stack[-1][2] if stack else default_pub
        explicit_pub = "public" in mods
        explicit_priv = "private" in mods

        if kw in ("section", "namespace"):
            sec_pub = False if explicit_priv else (True if explicit_pub else cur_pub)
            for seg in (name.split(".") if name else ("",)):
                stack.append((kw, seg, sec_pub))
        elif kw == "mutual":
            sec_pub = False if explicit_priv else (True if explicit_pub else cur_pub)
            stack.append(("mutual", "", sec_pub))
        elif kw == "end":
            if name:
                for seg in reversed(name.split(".")):
                    if stack and stack[-1][1] == seg:
                        stack.pop()
                    else:
                        for pos in range(len(stack) - 1, -1, -1):
                            if stack[pos][1] == seg:
                                del stack[pos:]
                                break
            elif stack:
                stack.pop()
        elif kw in DECL_KEYWORDS and not explicit_priv and (explicit_pub or cur_pub):
            count += 1
    return count


def module_area(rel_path: pathlib.Path) -> str:
    parts = rel_path.with_suffix("").parts[1:]
    if len(parts) >= 3:
        return f"{parts[0]}/{parts[1]}"
    return parts[0] if len(parts) == 2 else "(root)"


def normalize_area_prefix(area: str) -> str:
    cleaned = area.strip().strip("/").removesuffix(".lean").replace("/", ".")
    if not cleaned:
        return LIB
    return cleaned if (cleaned == LIB or cleaned.startswith(LIB + ".")) else f"{LIB}.{cleaned}"


def matches_area(module: str, area_prefix: str | None) -> bool:
    if not area_prefix or area_prefix == LIB:
        return True
    return module == area_prefix or module.startswith(area_prefix + ".")


def _path_exists_or_symlink(root: pathlib.Path | None, rel: str) -> bool:
    if root is None:
        return False
    target = root / rel
    return target.exists() or target.is_symlink()


def resolve_mathlib_destination(
    rec: ModuleRecord,
    override_dest: str | None = None,
    mathlib_root: pathlib.Path | None = None,
) -> tuple[str | None, str, bool]:
    """Return `(rel_dest_path, status, collides)` for a Mathlib candidate.

    `status` is one of `new-file`, `target-file`, `existing-file`, `addition`, `multi-file`,
    `directory-proposal`, `needs-destination`, or `invalid-destination`.
    """
    if override_dest is not None:
        normalized = validate_mathlib_dest_override(override_dest)
        collides = _path_exists_or_symlink(mathlib_root, normalized)
        return normalized, ("existing-file" if collides else "new-file"), collides

    info = rec.marker
    if info.dest_kind == "invalid":
        return None, "invalid-destination", False
    if len(info.all_dests) > 1:
        dest = info.target_dest
        collides = bool(dest and dest.endswith(".lean") and _path_exists_or_symlink(mathlib_root, dest))
        return dest, "multi-file", collides

    dest = info.target_dest
    if not dest:
        return None, "needs-destination", False

    stem = pathlib.Path(rec.path).name
    if dest.endswith("/"):
        proposed = normalize_mathlib_path(f"{dest}{stem}", require_file=True)
        if proposed is None:
            return None, "invalid-destination", False
        collides = _path_exists_or_symlink(mathlib_root, proposed)
        return proposed, ("existing-file" if collides else "directory-proposal"), collides

    if dest.endswith(".lean"):
        if normalize_mathlib_path(dest, require_file=True) is None:
            return None, "invalid-destination", False
        collides = _path_exists_or_symlink(mathlib_root, dest)
        if collides:
            return dest, "existing-file", True
        if info.dest_kind == "existing-or-beside":
            return dest, "addition", False
        if info.dest_kind == "new-file" or mathlib_root is not None:
            return dest, "new-file", False
        return dest, "target-file", False

    # `module-or-area`, e.g. `Mathlib/GroupTheory/Perm/Cycle` or `Mathlib/Data/List`.
    candidate_file = normalize_mathlib_path(f"{dest}.lean", require_file=True)
    proposed_in_dir = normalize_mathlib_path(f"{dest}/{stem}", require_file=True)
    if candidate_file is None or proposed_in_dir is None:
        return None, "invalid-destination", False
    if mathlib_root is not None:
        if _path_exists_or_symlink(mathlib_root, candidate_file):
            return candidate_file, "existing-file", True
        if (mathlib_root / dest).is_dir():
            collides = _path_exists_or_symlink(mathlib_root, proposed_in_dir)
            return proposed_in_dir, ("existing-file" if collides else "directory-proposal"), collides
    if info.is_addition:
        return candidate_file, "addition", False
    return proposed_in_dir, "directory-proposal", False


def scan_file(
    path: pathlib.Path,
    root: pathlib.Path,
    bib_keys: frozenset[str],
    baseline_warnings: dict[str, list[str]],
    yearless_bib_keys: frozenset[str] = frozenset(),
) -> ModuleRecord:
    rel = path.relative_to(root)
    rel_str = rel.as_posix()
    mod = ".".join(rel.with_suffix("").parts)
    text = path.read_text(encoding="utf-8")
    loc = text.count("\n") + (1 if text and not text.endswith("\n") else 0)

    has_module, header_imports = parse_header_imports(text)
    marker_spans, has_vendored_note, authors, docstrings, code = lex_comments_and_code(text)

    primary = parse_marker(marker_spans[0].status) if marker_spans else MarkerInfo("missing", "")
    secondary = tuple(parse_marker(sp.status) for sp in marker_spans[1:])

    title: str | None = None
    citations: set[str] = set()
    issues: set[int] = set()
    open_gaps: set[int] = set()
    for is_mod_doc, body in docstrings:
        if is_mod_doc and title is None:
            if tm := TITLE_RE.search(body):
                title = tm.group("title")
        c_keys, d_issues, d_gaps = scan_docstring(body, bib_keys, yearless_bib_keys)
        citations.update(c_keys)
        issues.update(d_issues)
        open_gaps.update(d_gaps)

    imports_init = False
    local_pub: list[str] = []
    local_priv: list[str] = []
    cslib_imp: list[str] = []
    mathlib_imp: list[str] = []
    other_imp: list[str] = []
    for imp in header_imports:
        target = imp.module
        if target == INIT_MODULE:
            imports_init = True
        elif target == LIB or target.startswith(LIB + "."):
            (local_pub if (imp.is_public or not has_module) else local_priv).append(target)
        elif target == UPSTREAM_LIB or target.startswith(UPSTREAM_LIB + "."):
            cslib_imp.append(target)
        elif target == MATHLIB_LIB or target.startswith(MATHLIB_LIB + "."):
            mathlib_imp.append(target)
        else:
            other_imp.append(target)

    uses_cslib_ns = False
    if primary.kind == "mathlib-candidate":
        header_end = header_imports[-1].stmt_end if header_imports else 0
        body_start_line = text.count("\n", 0, header_end) + (1 if header_imports else 0)
        uses_cslib_ns = bool(CSLIB_CODE_REF_RE.search("\n".join(code.splitlines()[body_start_line:])))

    return ModuleRecord(
        module=mod,
        path=rel_str,
        area=module_area(rel),
        loc=loc,
        has_module_kw=has_module,
        marker=primary,
        secondary_markers=secondary,
        has_vendored_note=has_vendored_note,
        title=title,
        authors=authors,
        public_decls=count_public_decls(code, has_module),
        imports_init=imports_init,
        local_public_imports=tuple(dict.fromkeys(local_pub)),
        local_private_imports=tuple(dict.fromkeys(local_priv)),
        cslib_imports=tuple(dict.fromkeys(cslib_imp)),
        mathlib_imports=tuple(dict.fromkeys(mathlib_imp)),
        other_imports=tuple(dict.fromkeys(other_imp)),
        uses_cslib_namespace=uses_cslib_ns,
        citations=tuple(sorted(citations, key=lambda k: (k.casefold(), k))),
        issue_refs=tuple(sorted(issues)),
        open_gap_refs=tuple(sorted(open_gaps)),
        warnings=tuple(baseline_warnings.get(rel_str, ())),
    )


def _merged_shim_to_cslib(mod: str) -> str:
    return UPSTREAM_LIB + mod.removeprefix(LIB)


class UpstreamGraph:
    """Indexed repository-wide upstream dependency graph with bitset closure queries."""

    def __init__(
        self,
        root: pathlib.Path,
        modules: dict[str, ModuleRecord],
        bib_entries: dict[str, str],
        cslib_root: pathlib.Path | None = None,
        mathlib_root: pathlib.Path | None = None,
    ) -> None:
        self.root = root
        self.bib_entries = bib_entries
        self.cslib_root = cslib_root
        self.mathlib_root = mathlib_root

        self.active_deps: dict[str, tuple[str, ...]] = {}
        self.merged_deps: dict[str, tuple[str, ...]] = {}
        self.missing_local_deps: dict[str, tuple[str, ...]] = {}
        self.direct_importers: dict[str, list[str]] = defaultdict(list)
        self.public_importers: dict[str, list[str]] = defaultdict(list)
        self.private_importers: dict[str, list[str]] = defaultdict(list)

        sorted_names = sorted(modules)
        self_loop_mods: set[str] = set()
        for name in sorted_names:
            rec = modules[name]
            act: list[str] = []
            mrg: list[str] = []
            miss: list[str] = []
            pub_set = set(rec.local_public_imports)
            for dep in rec.local_imports:
                if dep == INIT_MODULE:
                    continue
                if dep == name:
                    self_loop_mods.add(name)
                    continue
                dep_rec = modules.get(dep)
                if dep_rec is None:
                    miss.append(dep)
                elif dep_rec.marker.kind == "merged":
                    mrg.append(dep)
                else:
                    act.append(dep)
                    self.direct_importers[dep].append(name)
                    (self.public_importers if dep in pub_set else self.private_importers)[dep].append(
                        name
                    )
            self.active_deps[name] = tuple(act)
            self.merged_deps[name] = tuple(mrg)
            self.missing_local_deps[name] = tuple(miss)

        sccs = self._compute_sccs(sorted_names)
        self.cycles: list[tuple[str, ...]] = []
        self.cyclic_modules: set[str] = set()
        for comp in sccs:
            if len(comp) > 1:
                self.cycles.append(tuple(sorted(comp)))
                self.cyclic_modules.update(comp)
            elif comp[0] in self_loop_mods:
                self.cycles.append((comp[0],))
                self.cyclic_modules.add(comp[0])
        self.cycles.sort()

        enriched: dict[str, ModuleRecord] = {}
        for name in sorted_names:
            rec = modules[name]
            warns = list(rec.warnings)
            if name in self.cyclic_modules:
                warns.append("import-cycle")
            for miss in self.missing_local_deps[name]:
                warns.append(f"missing-local-import:{miss}")

            sub_prs = sorted({
                modules[d].marker.group_label
                for d in self.active_deps[name]
                if modules[d].marker.kind == "submitted" and modules[d].marker.group_label
            })
            vend_groups = sorted({
                modules[d].marker.group_label
                for d in self.active_deps[name]
                if modules[d].marker.kind == "vendored" and modules[d].marker.group_label
            })
            local_only_deps = sorted({
                d for d in self.active_deps[name] if modules[d].marker.kind == "local-only"
            })
            if sub_prs:
                warns.append("imports-submitted:" + ",".join(sub_prs))
            if vend_groups:
                warns.append("imports-vendored:" + ",".join(vend_groups))
            if local_only_deps:
                warns.append("imports-local-only:" + ",".join(local_only_deps))

            if rec.secondary_markers and rec.marker.kind in (
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
                "core-candidate",
            ):
                sec_labels = sorted({
                    f"{sm.kind}:{sm.group_label or sm.kind}"
                    for sm in rec.secondary_markers
                    if sm.kind in ("submitted", "vendored")
                })
                if sec_labels:
                    warns.append("embedded-upstream-block:" + ",".join(sec_labels))
            if rec.has_vendored_note and rec.marker.kind in (
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
            ):
                warns.append("vendored-note")

            if rec.open_gap_refs:
                warns.append("docstring-open-gap:" + ",".join(f"#{n}" for n in rec.open_gap_refs))
            gap_set = set(rec.open_gap_refs)
            other_issues = [n for n in rec.issue_refs if n not in gap_set]
            if other_issues:
                warns.append("docstring-issue-ref:" + ",".join(f"#{n}" for n in other_issues))

            if rec.marker.kind == "mathlib-candidate":
                eff_cslib = list(dict.fromkeys([
                    *rec.cslib_non_init_imports,
                    *(_merged_shim_to_cslib(d) for d in self.merged_deps[name]),
                ]))
                if eff_cslib:
                    warns.append("imports-cslib:" + ",".join(eff_cslib))
                if self.merged_deps[name]:
                    warns.append("imports-merged-shim:" + ",".join(self.merged_deps[name]))
                if rec.uses_cslib_namespace:
                    warns.append("cslib-namespace")
                if rec.marker.split_target:
                    warns.append("split-target")
                if rec.marker.dest_kind == "invalid":
                    warns.append("invalid-mathlib-dest")
                elif len(rec.marker.all_dests) > 1:
                    warns.append("multi-dest")
                if mathlib_root is not None:
                    _, _, collides = resolve_mathlib_destination(rec, mathlib_root=mathlib_root)
                    if collides:
                        warns.append("mathlib-dest-exists")
            elif rec.marker.kind == "cslib-annotated" and rec.marker.is_addition:
                warns.append("existing-file-addition")

            if cslib_root is not None and rec.marker.kind in ("cslib-candidate", "cslib-annotated"):
                rel_tail = pathlib.Path(rec.path).relative_to(LIB)
                if _path_exists_or_symlink(cslib_root / UPSTREAM_LIB, rel_tail.as_posix()):
                    warns.append("cslib-dest-exists")

            enriched[name] = replace(rec, warnings=tuple(warns))
        self.modules = enriched

        # Tarjan produces SCCs dependency-first.
        self.topo_order: list[str] = []
        comp_of: dict[str, int] = {}
        for cid, comp in enumerate(sccs):
            for mod in sorted(comp):
                comp_of[mod] = cid
                self.topo_order.append(mod)

        self.index_of: dict[str, int] = {m: i for i, m in enumerate(self.topo_order)}
        n_mods = len(self.topo_order)
        self.kind_masks: dict[str, int] = defaultdict(int)
        self.invalid_mask = 0
        for i, m in enumerate(self.topo_order):
            self.kind_masks[self.modules[m].marker.kind] |= 1 << i
            if m in self.cyclic_modules or self.missing_local_deps[m]:
                self.invalid_mask |= 1 << i

        sub_mask = self.kind_masks.get("submitted", 0)
        self.dep_mask: list[int] = [0] * n_mods
        self.anc_mask: list[int] = [0] * n_mods
        # Closure treating `submitted` modules as opaque upstream boundaries (not traversed through).
        self.anc_stop_submitted_mask: list[int] = [0] * n_mods
        self.desc_mask: list[int] = [0] * n_mods
        self.depth: dict[str, int] = {}

        for comp in sccs:
            comp_sorted = sorted(comp)
            comp_bits = 0
            for m in comp_sorted:
                comp_bits |= 1 << self.index_of[m]
            anc = comp_bits
            max_dep_depth = -1
            for m in comp_sorted:
                mi = self.index_of[m]
                dm = 0
                for d in self.active_deps[m]:
                    di = self.index_of[d]
                    dm |= 1 << di
                    anc |= self.anc_mask[di]
                    if comp_of[d] != comp_of[m] and self.depth[d] > max_dep_depth:
                        max_dep_depth = self.depth[d]
                self.dep_mask[mi] = dm
            cur_depth = max_dep_depth + 1
            for m in comp_sorted:
                self.anc_mask[self.index_of[m]] = anc
                self.depth[m] = cur_depth

            # Opaque-`submitted` closure over this SCC (fixed-point for multi-node cyclic SCCs).
            non_sub = [m for m in comp_sorted if not (sub_mask & (1 << self.index_of[m]))]
            for m in comp_sorted:
                mi = self.index_of[m]
                if sub_mask & (1 << mi):
                    self.anc_stop_submitted_mask[mi] = 1 << mi
            if len(non_sub) == 1:
                m = non_sub[0]
                mi = self.index_of[m]
                stop_anc = 1 << mi
                for d in self.active_deps[m]:
                    di = self.index_of[d]
                    stop_anc |= (1 << di) if (sub_mask & (1 << di)) else self.anc_stop_submitted_mask[di]
                self.anc_stop_submitted_mask[mi] = stop_anc
            elif non_sub:
                for m in non_sub:
                    self.anc_stop_submitted_mask[self.index_of[m]] = 1 << self.index_of[m]
                changed = True
                while changed:
                    changed = False
                    for m in non_sub:
                        mi = self.index_of[m]
                        cur = self.anc_stop_submitted_mask[mi]
                        nxt = cur
                        for d in self.active_deps[m]:
                            di = self.index_of[d]
                            nxt |= (
                                (1 << di)
                                if (sub_mask & (1 << di))
                                else self.anc_stop_submitted_mask[di]
                            )
                        if nxt != cur:
                            self.anc_stop_submitted_mask[mi] = nxt
                            changed = True

        for comp in reversed(sccs):
            comp_sorted = sorted(comp)
            desc = 0
            for m in comp_sorted:
                desc |= 1 << self.index_of[m]
                for w in self.direct_importers.get(m, ()):
                    desc |= self.desc_mask[self.index_of[w]]
            for m in comp_sorted:
                self.desc_mask[self.index_of[m]] = desc

        # Bitmask for `CslibFrontier.Init`, omitted from closures unless queried as sole target.
        self.init_mask = (1 << self.index_of[INIT_MODULE]) if INIT_MODULE in self.index_of else 0

    def _compute_sccs(self, nodes: list[str]) -> list[list[str]]:
        """Iterative Tarjan SCC over `self.active_deps`; returns SCCs dependency-first."""
        index_counter = 0
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        on_stack: set[str] = set()
        tarjan_stack: list[str] = []
        sccs: list[list[str]] = []

        for root_node in nodes:
            if root_node in indices:
                continue
            call_stack: list[tuple[str, int]] = [(root_node, 0)]
            indices[root_node] = lowlink[root_node] = index_counter
            index_counter += 1
            tarjan_stack.append(root_node)
            on_stack.add(root_node)

            while call_stack:
                v, edge_idx = call_stack[-1]
                deps = self.active_deps[v]
                if edge_idx < len(deps):
                    call_stack[-1] = (v, edge_idx + 1)
                    w = deps[edge_idx]
                    if w not in indices:
                        indices[w] = lowlink[w] = index_counter
                        index_counter += 1
                        tarjan_stack.append(w)
                        on_stack.add(w)
                        call_stack.append((w, 0))
                    elif w in on_stack and indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
                else:
                    call_stack.pop()
                    if call_stack and lowlink[v] < lowlink[call_stack[-1][0]]:
                        lowlink[call_stack[-1][0]] = lowlink[v]
                    if lowlink[v] == indices[v]:
                        comp: list[str] = []
                        while True:
                            w = tarjan_stack.pop()
                            on_stack.remove(w)
                            comp.append(w)
                            if w == v:
                                break
                        sccs.append(comp)
        return sccs

    def effective_cslib_non_init_imports(self, mod: str) -> tuple[str, ...]:
        """Return direct non-`Init` `Cslib.*` imports plus upstream targets of `merged` shims."""
        rec = self.modules[mod]
        merged_cs = (_merged_shim_to_cslib(d) for d in self.merged_deps[mod])
        return tuple(dict.fromkeys([*rec.cslib_non_init_imports, *merged_cs]))

    def mask_to_modules(self, mask: int) -> list[str]:
        out: list[str] = []
        bits = mask
        while bits:
            lsb = bits & -bits
            out.append(self.topo_order[lsb.bit_length() - 1])
            bits ^= lsb
        return out

    def modules_to_mask(self, mods: list[str] | tuple[str, ...] | set[str]) -> int:
        mask = 0
        for m in mods:
            if m in self.index_of:
                mask |= 1 << self.index_of[m]
        return mask

    def sort_topologically(self, mods: list[str] | tuple[str, ...] | set[str]) -> list[str]:
        return sorted((m for m in mods if m in self.index_of), key=lambda m: (self.depth[m], m))

    def transitive_fanout_of(self, mod: str) -> int:
        idx = self.index_of[mod]
        return (self.desc_mask[idx] & ~(1 << idx)).bit_count()

    def group_impact_with_base(self, g_mask: int, allowed_ext: int = 0) -> tuple[int, int, int]:
        """Return `(direct_importers, direct_unblocks, transitive_fanout)` for bitmask `g_mask`."""
        if g_mask == 0:
            return 0, 0, 0
        permitted = g_mask | allowed_ext
        boundary: set[int] = set()
        desc = 0
        bits = g_mask
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            desc |= self.desc_mask[idx]
            for w in self.direct_importers.get(self.topo_order[idx], ()):
                wi = self.index_of[w]
                if not (permitted & (1 << wi)):
                    boundary.add(wi)
            bits ^= lsb
        unblocks = sum(
            1
            for wi in boundary
            if not (self.invalid_mask & (1 << wi)) and (self.dep_mask[wi] & ~permitted) == 0
        )
        return len(boundary), unblocks, (desc & ~g_mask).bit_count()

    def group_impact(self, group_mods: list[str] | tuple[str, ...] | set[str]) -> tuple[int, int, int]:
        """Return `(direct_importers, direct_unblocks, transitive_fanout)` outside `group_mods`."""
        return self.group_impact_with_base(self.modules_to_mask(group_mods), 0)

    def is_downward_closed(
        self, mods: list[str] | tuple[str, ...] | set[str], allowed_external_mask: int = 0
    ) -> bool:
        permitted = self.modules_to_mask(mods) | allowed_external_mask
        return all((self.dep_mask[self.index_of[m]] & ~permitted) == 0 for m in mods)

    def find_cycle_in(self, mask: int) -> list[str] | None:
        """Return a concrete cycle path `A -> B -> ... -> A` within `mask`, if any."""
        for cyc in self.cycles:
            in_mask = [m for m in cyc if mask & (1 << self.index_of[m])]
            if not in_mask:
                continue
            start = in_mask[0]
            if len(cyc) == 1:
                return [start, start]
            allowed = set(in_mask)
            queue: list[list[str]] = [[start]]
            visited = {start}
            while queue:
                path = queue.pop(0)
                for dep in self.active_deps[path[-1]]:
                    if dep == start:
                        return [*path, start]
                    if dep in allowed and dep not in visited:
                        visited.add(dep)
                        queue.append([*path, dep])
        return None

    def expand_cslib_export_closure(self, target_modules: list[str]) -> list[str]:
        """Return topological `cslib-candidate` closure for `upstream.py --closure`.

        Treats `submitted` modules as opaque upstream boundaries (never traversing into their
        own dependencies and never re-exporting them), matching `upstream.py`'s direct check.
        """
        normalized: list[str] = []
        for raw in target_modules:
            mod = raw.strip().removesuffix(".lean").replace("/", ".")
            if mod not in self.modules:
                raise ValueError(f"unknown module {raw!r}")
            if mod not in normalized:
                normalized.append(mod)

        sub_mask = self.kind_masks.get("submitted", 0)
        union_mask = 0
        for mod in normalized:
            rec = self.modules[mod]
            if rec.marker.kind == "submitted":
                raise ValueError(
                    f"{mod} is already marked {rec.marker.raw!r}; pass candidate module(s) instead"
                )
            union_mask |= self.anc_stop_submitted_mask[self.index_of[mod]]
        union_mask &= ~self.init_mask

        export_mask = union_mask & ~sub_mask
        if cyc := self.find_cycle_in(export_mask):
            raise CycleError(f"import cycle in closure: {' -> '.join(cyc)}")

        ordered = self.sort_topologically(self.mask_to_modules(export_mask))
        for mod in ordered:
            rec = self.modules[mod]
            if rec.marker.kind != "cslib-candidate":
                raise ValueError(
                    f"closure of {', '.join(normalized)} requires {mod} whose upstream class is "
                    f"{rec.marker.kind!r} ({rec.marker.raw!r}); upstream or resolve that blocker first."
                )
            if self.missing_local_deps[mod]:
                missing_s = ", ".join(self.missing_local_deps[mod])
                raise ValueError(f"{mod} imports missing local module(s): {missing_s}")
        return ordered

    def eligible_kinds_for_target(
        self, target: str, include_annotated: bool = False
    ) -> frozenset[str]:
        if target == "cslib":
            return (
                frozenset({"cslib-candidate", "cslib-annotated"})
                if include_annotated
                else frozenset({"cslib-candidate"})
            )
        if target == "mathlib":
            return frozenset({"mathlib-candidate"})
        if target == "all":
            return frozenset({
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
                "core-candidate",
            })
        raise ValueError(f"unsupported target {target!r}")

    def compute_leaves(
        self,
        target: str = "all",
        area: str | None = None,
        clean_only: bool = False,
        include_annotated: bool = False,
        allow_submitted: bool = False,
        max_lines: int | None = None,
        sort_by: str = "leverage",
        top: int = 30,
    ) -> dict[str, Any]:
        """Find candidate modules with zero non-`Init`, non-`merged` local dependencies."""
        area_prefix = normalize_area_prefix(area) if area else None
        kinds = self.eligible_kinds_for_target(
            target, include_annotated=(include_annotated or target == "all")
        )
        allowed_ext = self.kind_masks.get("submitted", 0) if allow_submitted else 0

        filtered_leaves: list[str] = []
        for mod in self.topo_order:
            idx = self.index_of[mod]
            if self.invalid_mask & (1 << idx):
                continue
            rec = self.modules[mod]
            if rec.marker.kind not in kinds:
                continue
            if (self.dep_mask[idx] & ~allowed_ext) != 0:
                continue
            if not matches_area(mod, area_prefix):
                continue
            if max_lines is not None and rec.loc > max_lines:
                continue
            if clean_only and rec.warnings:
                continue
            filtered_leaves.append(mod)

        # Compute set-level direct unblocks over the filtered leaf set, requiring >= 1 dep in it.
        leaf_mask = self.modules_to_mask(filtered_leaves)
        frontier_mask = leaf_mask | allowed_ext
        co_unblocked_mods: set[str] = set()
        co_unblock_credit: Counter[str] = Counter()
        if leaf_mask:
            for mod in self.topo_order:
                idx = self.index_of[mod]
                if (frontier_mask | self.invalid_mask) & (1 << idx):
                    continue
                dm = self.dep_mask[idx]
                if (dm & leaf_mask) != 0 and (dm & ~frontier_mask) == 0:
                    co_unblocked_mods.add(mod)
                    for dep in self.active_deps[mod]:
                        if leaf_mask & (1 << self.index_of[dep]):
                            co_unblock_credit[dep] += 1

        entries: list[dict[str, Any]] = []
        for mod in filtered_leaves:
            rec = self.modules[mod]
            dir_imp, sole_unblocks, fanout = self.group_impact_with_base(
                1 << self.index_of[mod], allowed_ext
            )
            entry: dict[str, Any] = {
                "module": rec.module,
                "path": rec.path,
                "area": rec.area,
                "kind": rec.marker.kind,
                "loc": rec.loc,
                "public_decls": rec.public_decls,
                "direct_unblocks": sole_unblocks,
                "frontier_co_unblocks": co_unblock_credit[mod],
                "direct_importers": dir_imp,
                "public_importers": len(self.public_importers.get(mod, ())),
                "private_importers": len(self.private_importers.get(mod, ())),
                "transitive_fanout": fanout,
                "unblocks_per_100_loc": round(100.0 * sole_unblocks / max(rec.loc, 1), 2),
                "fanout_per_100_loc": round(100.0 * fanout / max(rec.loc, 1), 2),
                "citations": list(rec.citations),
                "cslib_non_init_imports": list(self.effective_cslib_non_init_imports(mod)),
                "warnings": list(rec.warnings),
                "clean": not rec.warnings,
            }
            if rec.title:
                entry["title"] = rec.title
            if rec.marker.kind == "mathlib-candidate":
                dest, dest_status, _ = resolve_mathlib_destination(
                    rec, mathlib_root=self.mathlib_root
                )
                entry["mathlib_dest"] = dest
                entry["mathlib_dest_status"] = dest_status
                entry["mathlib_area"] = rec.marker.target_area
                if rec.marker.note:
                    entry["marker_note"] = rec.marker.note
            elif rec.marker.target_dest:
                entry["target_dest"] = rec.marker.target_dest
            entries.append(entry)

        if sort_by == "unblocks":
            entries.sort(
                key=lambda e: (
                    -e["direct_unblocks"],
                    -e["frontier_co_unblocks"],
                    -e["transitive_fanout"],
                    e["loc"],
                    e["module"],
                )
            )
        elif sort_by == "fanout":
            entries.sort(
                key=lambda e: (-e["transitive_fanout"], -e["direct_unblocks"], e["loc"], e["module"])
            )
        elif sort_by == "loc":
            entries.sort(key=lambda e: (e["loc"], -e["direct_unblocks"], e["module"]))
        elif sort_by == "module":
            entries.sort(key=lambda e: e["module"])
        else:
            entries.sort(
                key=lambda e: (
                    not e["clean"],
                    -e["unblocks_per_100_loc"],
                    -e["direct_unblocks"],
                    -e["fanout_per_100_loc"],
                    -e["transitive_fanout"],
                    e["loc"],
                    e["module"],
                )
            )

        total_matching = len(entries)
        clean_matching = sum(1 for e in entries if e["clean"])
        shown = entries[:top] if top > 0 else entries
        return {
            "target": target,
            "area": area_prefix,
            "allow_submitted": allow_submitted,
            "clean_only": clean_only,
            "total_leaves": total_matching,
            "clean_leaves": clean_matching,
            "warned_leaves": total_matching - clean_matching,
            "total_loc": sum(e["loc"] for e in entries),
            "frontier_direct_unblocks": len(co_unblocked_mods),
            "shown": len(shown),
            "leaves": shown,
        }

    def _build_batch(
        self, target: str, kind: str, mask: int, allowed_ext: int
    ) -> BatchPlan:
        ordered = tuple(self.sort_topologically(self.mask_to_modules(mask)))
        assert self.is_downward_closed(ordered, allowed_external_mask=allowed_ext)
        total_loc = sum(self.modules[m].loc for m in ordered)
        pub_decls = sum(self.modules[m].public_decls for m in ordered)
        _, unblocks, fanout = self.group_impact_with_base(mask, allowed_ext)

        cites: set[str] = set()
        cslib_ext: set[str] = set()
        warns: set[str] = set()
        areas: Counter[str] = Counter()
        dest_hints: list[str] = []
        for m in ordered:
            rec = self.modules[m]
            cites.update(rec.citations)
            cslib_ext.update(self.effective_cslib_non_init_imports(m))
            areas[rec.area] += 1
            warns.update(rec.warnings)
            if target == "mathlib":
                dest, _, _ = resolve_mathlib_destination(rec, mathlib_root=self.mathlib_root)
                if dest:
                    dest_hints.append(dest)
            elif rec.marker.target_dest:
                dest_hints.append(rec.marker.target_dest)

        if len(ordered) == 1:
            batch_id = ordered[0]
        else:
            common: list[str] = []
            for segs in zip(*(m.split(".") for m in ordered)):
                if len(set(segs)) == 1:
                    common.append(segs[0])
                else:
                    break
            prefix = (
                ".".join(common)
                if len(common) >= 2
                else f"{LIB}.{areas.most_common(1)[0][0].replace('/', '.')}"
            )
            batch_id = f"{prefix} ({len(ordered)} modules)"

        unique_dests = list(dict.fromkeys(dest_hints))
        if not unique_dests:
            dest_hint = None
        elif len(unique_dests) == 1:
            dest_hint = unique_dests[0]
        else:
            common_dir: list[str] = []
            for segs in zip(*(d.split("/")[:-1] for d in unique_dests)):
                if len(set(segs)) == 1:
                    common_dir.append(segs[0])
                else:
                    break
            dest_hint = (
                "/".join(common_dir) + f"/ ({len(unique_dests)} targets)"
                if len(common_dir) >= 2
                else unique_dests[0] + f" (+{len(unique_dests) - 1})"
            )

        return BatchPlan(
            batch_id=batch_id,
            target=target,
            kind=kind,
            area=areas.most_common(1)[0][0],
            destination_hint=dest_hint,
            modules=ordered,
            file_count=len(ordered),
            total_loc=total_loc,
            public_decls=pub_decls,
            direct_unblocks=unblocks,
            transitive_fanout=fanout,
            unblocks_per_100_loc=round(100.0 * unblocks / max(total_loc, 1), 2),
            fanout_per_100_loc=round(100.0 * fanout / max(total_loc, 1), 2),
            citations=tuple(sorted(cites, key=lambda k: (k.casefold(), k))),
            cslib_non_init_imports=tuple(sorted(cslib_ext)),
            warnings=tuple(sorted(warns)),
        )

    def _cohesion_bucket(self, mod: str, target: str) -> str:
        rec = self.modules[mod]
        if (
            target == "mathlib"
            and rec.marker.target_area
            and not rec.marker.target_area.startswith("Mathlib (")
        ):
            return rec.marker.target_area
        parts = rec.path.removesuffix(".lean").split("/")[1:]
        if parts and parts[0] in ("Foundations", "Computability", "Algorithms") and len(parts) >= 4:
            return "/".join(parts[:3])
        return "/".join(parts[:2]) if len(parts) >= 3 else (parts[0] if parts else "")

    def _mask_loc(self, mask: int) -> int:
        total = 0
        bits = mask
        while bits:
            lsb = bits & -bits
            total += self.modules[self.topo_order[lsb.bit_length() - 1]].loc
            bits ^= lsb
        return total

    def compute_batches(
        self,
        target: str = "cslib",
        max_files: int = 6,
        max_lines: int = 1200,
        min_files: int = 1,
        area: str | None = None,
        top: int = 20,
        clean_only: bool = False,
        include_annotated: bool = False,
        allow_submitted: bool = False,
        allow_overlap: bool = False,
    ) -> dict[str, Any]:
        """Generate and rank downward-closed reviewable PR slices within `(max_files, max_lines)`."""
        if max_files < 1 or max_lines < 1:
            raise ValueError("max_files and max_lines must be positive integers")

        area_prefix = normalize_area_prefix(area) if area else None
        kinds = self.eligible_kinds_for_target(target, include_annotated=include_annotated)
        allowed_ext = self.kind_masks.get("submitted", 0) if allow_submitted else 0
        anc_table = self.anc_stop_submitted_mask if allow_submitted else self.anc_mask

        eligible_mask = 0
        for mod in self.topo_order:
            idx = self.index_of[mod]
            if self.invalid_mask & (1 << idx):
                continue
            rec = self.modules[mod]
            if rec.marker.kind not in kinds:
                continue
            if clean_only and rec.warnings:
                continue
            eligible_mask |= 1 << idx

        permitted_closure = eligible_mask | allowed_ext

        feasible_closures: dict[str, tuple[int, int, int]] = {}
        for mod in self.topo_order:
            idx = self.index_of[mod]
            if not (eligible_mask & (1 << idx)):
                continue
            anc = anc_table[idx]
            if (anc & ~permitted_closure) != 0:
                continue
            c_mask = anc & ~allowed_ext
            if self.find_cycle_in(c_mask) is not None:
                continue
            f_cnt = c_mask.bit_count()
            if f_cnt > max_files:
                continue
            loc = self._mask_loc(c_mask)
            if loc <= max_lines:
                feasible_closures[mod] = (c_mask, f_cnt, loc)

        candidates: dict[int, str] = {}

        def register(mask: int, kind_label: str) -> None:
            if mask == 0 or mask in candidates:
                return
            f_cnt = mask.bit_count()
            if f_cnt < min_files or f_cnt > max_files or self._mask_loc(mask) > max_lines:
                return
            if area_prefix and area_prefix != LIB:
                if not any(matches_area(m, area_prefix) for m in self.mask_to_modules(mask)):
                    return
            candidates[mask] = kind_label

        # 1. Single-target minimal closures.
        for mod, (c_mask, f_cnt, _) in feasible_closures.items():
            if not area_prefix or matches_area(mod, area_prefix):
                register(c_mask, "leaf" if f_cnt == 1 else "closure")

        # 2. Cohesive directory / Mathlib-destination subtree closures.
        dir_groups: dict[str, list[str]] = defaultdict(list)
        for mod in feasible_closures:
            if area_prefix and not matches_area(mod, area_prefix):
                continue
            dir_groups[str(pathlib.Path(self.modules[mod].path).parent)].append(mod)
            if target == "mathlib":
                mi = self.modules[mod].marker
                if mi.target_dest and len(mi.all_dests) == 1:
                    key = (
                        mi.target_dest
                        if mi.target_dest.endswith((".lean", "/"))
                        else str(pathlib.Path(mi.target_dest).parent)
                    )
                    dir_groups[f"dest:{key}"].append(mod)

        for group_key, group_mods in sorted(dir_groups.items()):
            if len(group_mods) < 2:
                continue
            clean_group = [m for m in group_mods if not self.modules[m].warnings]
            subgroups = [group_mods]
            if 2 <= len(clean_group) < len(group_mods):
                subgroups.insert(0, clean_group)
            label = "mathlib-dest-group" if group_key.startswith("dest:") else "subtree"
            for sub in subgroups:
                full_mask = 0
                for m in sub:
                    full_mask |= feasible_closures[m][0]
                if full_mask.bit_count() <= max_files and self._mask_loc(full_mask) <= max_lines:
                    register(full_mask, label)
                else:
                    ordered_sub = sorted(
                        sub,
                        key=lambda m: (
                            self.depth[m],
                            -self.transitive_fanout_of(m),
                            self.modules[m].loc,
                            m,
                        ),
                    )
                    cur_mask = cur_loc = 0
                    for m in ordered_sub:
                        union = cur_mask | feasible_closures[m][0]
                        if union == cur_mask or union.bit_count() > max_files:
                            continue
                        added_loc = self._mask_loc(union & ~cur_mask)
                        if cur_loc + added_loc <= max_lines:
                            cur_mask = union
                            cur_loc += added_loc
                    if cur_mask.bit_count() >= 2:
                        register(cur_mask, label)

        # 3. Cohesive co-blocker closures unblocking downstream modules waiting on 2..max_files deps.
        if max_files >= 2:
            for w in self.topo_order:
                deps = [
                    d for d in self.active_deps[w] if not (allowed_ext & (1 << self.index_of[d]))
                ]
                if not (2 <= len(deps) <= max_files) or not all(d in feasible_closures for d in deps):
                    continue
                if area_prefix and not (
                    matches_area(w, area_prefix)
                    or any(matches_area(d, area_prefix) for d in deps)
                ):
                    continue
                if len({self._cohesion_bucket(d, target) for d in deps}) != 1:
                    continue
                union = 0
                for d in deps:
                    union |= feasible_closures[d][0]
                    if union.bit_count() > max_files:
                        break
                else:
                    if self._mask_loc(union) <= max_lines:
                        register(union, "unblock-set")

        scored: list[tuple[BatchPlan, int]] = [
            (self._build_batch(target, kind_lbl, mask, allowed_ext), mask)
            for mask, kind_lbl in candidates.items()
        ]
        scored.sort(
            key=lambda item: (
                not item[0].clean,
                -item[0].unblocks_per_100_loc,
                -item[0].direct_unblocks,
                -item[0].fanout_per_100_loc,
                -item[0].transitive_fanout,
                item[0].total_loc,
                item[0].modules[0],
                item[0].batch_id,
            )
        )

        if allow_overlap:
            selected = [b for b, _ in (scored[:top] if top > 0 else scored)]
        else:
            selected = []
            used_mask = 0
            for batch, b_mask in scored:
                if used_mask & b_mask:
                    continue
                selected.append(batch)
                used_mask |= b_mask
                if top > 0 and len(selected) >= top:
                    break

        return {
            "target": target,
            "area": area_prefix,
            "max_files": max_files,
            "max_lines": max_lines,
            "min_files": min_files,
            "clean_only": clean_only,
            "include_annotated": include_annotated,
            "allow_submitted": allow_submitted,
            "disjoint": not allow_overlap,
            "eligible_modules": eligible_mask.bit_count(),
            "budget_feasible_targets": len(feasible_closures),
            "candidate_batches": len(scored),
            "shown": len(selected),
            "batches": [batch_to_dict(b) for b in selected],
        }

    def compute_slice(
        self, target_modules: list[str], include_bib: bool = False
    ) -> dict[str, Any]:
        """Compute exact minimal ordered transitive `CslibFrontier.*` closure for targets."""
        normalized: list[str] = []
        missing: list[str] = []
        for raw in target_modules:
            mod = raw.strip().removesuffix(".lean").replace("/", ".")
            if mod not in self.modules:
                missing.append(raw)
            elif mod not in normalized:
                normalized.append(mod)
        if missing:
            raise ValueError(f"unknown module(s): {', '.join(missing)}")

        closure_mask = 0
        for mod in normalized:
            closure_mask |= self.anc_mask[self.index_of[mod]]
        if normalized != [INIT_MODULE]:
            closure_mask &= ~self.init_mask

        cycle = self.find_cycle_in(closure_mask)
        ordered = self.sort_topologically(self.mask_to_modules(closure_mask))

        slice_set = set(ordered)
        slice_layer: dict[str, int] = {}
        for mod in ordered:
            deps_in = [d for d in self.active_deps[mod] if d in slice_set and d in slice_layer]
            slice_layer[mod] = max((slice_layer[d] for d in deps_in), default=-1) + 1

        by_kind: dict[str, list[str]] = defaultdict(list)
        merged_shims: set[str] = set()
        missing_imports: set[str] = set()
        cites: set[str] = set()
        cslib_ext: set[str] = set()
        mathlib_ext: set[str] = set()
        mod_entries: list[dict[str, Any]] = []

        for mod in ordered:
            rec = self.modules[mod]
            by_kind[rec.marker.kind].append(mod)
            merged_shims.update(self.merged_deps[mod])
            missing_imports.update(self.missing_local_deps[mod])
            cites.update(rec.citations)
            cslib_ext.update(self.effective_cslib_non_init_imports(mod))
            mathlib_ext.update(rec.mathlib_imports)
            item: dict[str, Any] = {
                "module": mod,
                "path": rec.path,
                "layer": slice_layer[mod],
                "kind": rec.marker.kind,
                "marker": rec.marker.raw,
                "loc": rec.loc,
                "public_decls": rec.public_decls,
                "local_public_deps": [d for d in rec.local_public_imports if d in slice_set],
                "local_private_deps": [d for d in rec.local_private_imports if d in slice_set],
                "citations": list(rec.citations),
                "warnings": list(rec.warnings),
            }
            if rec.marker.kind == "mathlib-candidate":
                dest, dest_status, _ = resolve_mathlib_destination(
                    rec, mathlib_root=self.mathlib_root
                )
                item["mathlib_dest"] = dest
                item["mathlib_dest_status"] = dest_status
            elif rec.marker.target_dest:
                item["target_dest"] = rec.marker.target_dest
            mod_entries.append(item)

        submitted_groups: dict[str, list[str]] = defaultdict(list)
        vendored_groups: dict[str, list[str]] = defaultdict(list)
        for mod in by_kind.get("submitted", ()):
            submitted_groups[self.modules[mod].marker.group_label or "submitted"].append(mod)
        for mod in by_kind.get("vendored", ()):
            vendored_groups[self.modules[mod].marker.group_label or "vendored"].append(mod)

        # Check cslib exportability stopping at opaque `submitted` boundaries (like `upstream.py`).
        export_mods: list[str] = []
        try:
            if normalized != [INIT_MODULE]:
                export_mods = self.expand_cslib_export_closure(normalized)
        except (ValueError, CycleError):
            export_mods = []
        directly_exportable_cslib = bool(export_mods)

        pure_mathlib_slice = (
            cycle is None
            and set(by_kind.keys()) == {"mathlib-candidate"}
            and not missing_imports
            and not merged_shims
        )

        sorted_cites = sorted(cites, key=lambda k: (k.casefold(), k))
        _, unblocks, fanout = self.group_impact(ordered)
        result: dict[str, Any] = {
            "targets": normalized,
            "total_modules": len(ordered),
            "total_loc": sum(self.modules[m].loc for m in ordered),
            "total_public_decls": sum(self.modules[m].public_decls for m in ordered),
            "max_layer": max(slice_layer.values(), default=0),
            "direct_unblocks": unblocks,
            "transitive_fanout": fanout,
            "cycle": cycle,
            "directly_exportable_cslib": directly_exportable_cslib,
            "pure_mathlib_slice": pure_mathlib_slice,
            "mathlib_cslib_import_free": pure_mathlib_slice and not cslib_ext,
            "breakdown": {
                "cslib_candidate": by_kind.get("cslib-candidate", []),
                "cslib_annotated": by_kind.get("cslib-annotated", []),
                "mathlib_candidate": by_kind.get("mathlib-candidate", []),
                "core_candidate": by_kind.get("core-candidate", []),
                "submitted": dict(sorted(submitted_groups.items())),
                "vendored": dict(sorted(vendored_groups.items())),
                "local_only": by_kind.get("local-only", []),
                "merged_shims": sorted(merged_shims),
                "missing_local_imports": sorted(missing_imports),
            },
            "cslib_non_init_imports": sorted(cslib_ext),
            "mathlib_imports_count": len(mathlib_ext),
            "citations": sorted_cites,
            "modules": mod_entries,
        }
        if directly_exportable_cslib:
            result["suggested_command"] = (
                "python3 scripts/upstream.py --dry-run " + " ".join(export_mods)
            )
        elif pure_mathlib_slice:
            result["suggested_command"] = (
                "python3 scripts/upstream.py prepare-mathlib --dry-run " + " ".join(ordered)
            )
        if include_bib:
            result["bibtex"] = format_bib_entries(sorted_cites, self.bib_entries)
        return result

    def _combined_fanout_with_blocks(
        self, primary_mods: list[str], block_mods: list[str]
    ) -> int:
        p_mask = self.modules_to_mask(primary_mods)
        desc = 0
        for m in (*primary_mods, *block_mods):
            desc |= self.desc_mask[self.index_of[m]]
        return (desc & ~p_mask).bit_count()

    def in_flight_impact(self) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        """Compute downstream impact for every `submitted` PR and `vendored` branch group."""
        sub_primary: dict[int, list[str]] = defaultdict(list)
        sub_blocks: dict[int, list[str]] = defaultdict(list)
        sub_shas: dict[int, set[str]] = defaultdict(set)

        vend_primary: dict[tuple[str, str], list[str]] = defaultdict(list)
        vend_blocks: dict[tuple[str, str], list[str]] = defaultdict(list)
        vend_shas: dict[tuple[str, str], set[str]] = defaultdict(set)

        for mod in self.topo_order:
            rec = self.modules[mod]
            pm = rec.marker
            if pm.kind == "submitted" and pm.pr is not None:
                sub_primary[pm.pr].append(mod)
                if pm.sha:
                    sub_shas[pm.pr].add(pm.sha)
            elif pm.kind == "vendored" and pm.owner and pm.branch:
                key = (pm.owner, pm.branch)
                vend_primary[key].append(mod)
                if pm.sha:
                    vend_shas[key].add(pm.sha)
            for sm in rec.secondary_markers:
                if sm.kind == "submitted" and sm.pr is not None:
                    if mod not in sub_primary[sm.pr] and mod not in sub_blocks[sm.pr]:
                        sub_blocks[sm.pr].append(mod)
                    if sm.sha:
                        sub_shas[sm.pr].add(sm.sha)
                elif sm.kind == "vendored" and sm.owner and sm.branch:
                    key = (sm.owner, sm.branch)
                    if mod not in vend_primary[key] and mod not in vend_blocks[key]:
                        vend_blocks[key].append(mod)
                    if sm.sha:
                        vend_shas[key].add(sm.sha)

        submitted_rows: list[dict[str, Any]] = []
        for pr in sorted(set(sub_primary) | set(sub_blocks)):
            prim = sorted(sub_primary.get(pr, ()))
            blks = sorted(sub_blocks.get(pr, ()))
            dir_imp, unblocks, fanout = self.group_impact(prim)
            combined_fanout = self._combined_fanout_with_blocks(prim, blks)
            submitted_rows.append({
                "pr": pr,
                "label": f"#{pr}",
                "shas": sorted(sub_shas.get(pr, ())),
                "module_count": len(prim),
                "block_module_count": len(blks),
                "loc": sum(self.modules[m].loc for m in prim),
                "direct_importers": dir_imp,
                "direct_unblocks": unblocks,
                "transitive_downstream": fanout,
                "transitive_downstream_with_blocks": combined_fanout,
                "modules": prim,
                "block_modules": blks,
            })
        submitted_rows.sort(
            key=lambda r: (
                -r["transitive_downstream"],
                -r["transitive_downstream_with_blocks"],
                r["pr"],
            )
        )

        vendored_rows: list[dict[str, Any]] = []
        for owner, branch in sorted(set(vend_primary) | set(vend_blocks)):
            key = (owner, branch)
            prim = sorted(vend_primary.get(key, ()))
            blks = sorted(vend_blocks.get(key, ()))
            dir_imp, unblocks, fanout = self.group_impact(prim)
            combined_fanout = self._combined_fanout_with_blocks(prim, blks)
            vendored_rows.append({
                "owner": owner,
                "branch": branch,
                "label": f"{owner}:{branch}",
                "shas": sorted(vend_shas.get(key, ())),
                "module_count": len(prim),
                "block_module_count": len(blks),
                "loc": sum(self.modules[m].loc for m in prim),
                "direct_importers": dir_imp,
                "direct_unblocks": unblocks,
                "transitive_downstream": fanout,
                "transitive_downstream_with_blocks": combined_fanout,
                "modules": prim,
                "block_modules": blks,
            })
        vendored_rows.sort(
            key=lambda r: (-r["transitive_downstream"], -r["module_count"], r["label"])
        )
        return submitted_rows, vendored_rows

    def compute_summary(
        self, top: int = 10, max_files: int = 6, max_lines: int = 1200
    ) -> dict[str, Any]:
        """Compute full repository marker census, blocker taxonomy, and top PR batches."""
        census: dict[str, dict[str, int]] = {}
        for kind in MARKER_KIND_ORDER:
            mask = self.kind_masks.get(kind, 0)
            if mask == 0 and kind in ("missing", "unknown"):
                continue
            mods = self.mask_to_modules(mask)
            census[kind] = {
                "modules": len(mods),
                "loc": sum(self.modules[m].loc for m in mods),
                "public_decls": sum(self.modules[m].public_decls for m in mods),
            }

        vend_mask = self.kind_masks.get("vendored", 0)
        sub_mask = self.kind_masks.get("submitted", 0)
        ml_mask = self.kind_masks.get("mathlib-candidate", 0)
        ann_mask = self.kind_masks.get("cslib-annotated", 0)
        core_mask = self.kind_masks.get("core-candidate", 0)
        cslib_mask = self.kind_masks.get("cslib-candidate", 0)

        cslib_ready_leaves = cslib_clean_leaves = cslib_pure_closure = 0
        cslib_stackable_on_submitted = cslib_blocked_vendored = cslib_blocked_submitted = 0
        cslib_blocked_mathlib = cslib_blocked_annotated = 0

        ml_ready_leaves = ml_clean_leaves = ml_cslib_free_leaves = 0
        ml_pure_closure = ml_pure_cslib_free_closure = ml_imports_cslib_direct = 0
        ml_blocked_vendored = ml_blocked_cslib_local = 0
        ml_dest_status_counts: Counter[str] = Counter()

        area_stats: dict[str, dict[str, int]] = defaultdict(
            lambda: {
                "modules": 0,
                "loc": 0,
                "cslib_leaves": 0,
                "mathlib_candidates": 0,
                "mathlib_leaves": 0,
                "pure_cslib_closure": 0,
                "blocked_by_vendored": 0,
            }
        )

        ml_has_cslib_mask = 0
        has_merged_dep_mask = 0
        for mod in self.topo_order:
            mi = self.index_of[mod]
            if self.merged_deps[mod]:
                has_merged_dep_mask |= 1 << mi
            if (
                self.modules[mod].marker.kind == "mathlib-candidate"
                and self.effective_cslib_non_init_imports(mod)
            ):
                ml_has_cslib_mask |= 1 << mi

        for mod in self.topo_order:
            rec = self.modules[mod]
            idx = self.index_of[mod]
            self_bit = 1 << idx
            anc = self.anc_mask[idx]
            anc_other = anc & ~self_bit
            dm = self.dep_mask[idx]
            self_valid = (self.invalid_mask & self_bit) == 0
            closure_valid = (anc & self.invalid_mask) == 0

            top_area = rec.path.split("/")[1] if rec.path.count("/") >= 2 else "(root)"
            ast = area_stats[top_area]
            ast["modules"] += 1
            ast["loc"] += rec.loc

            if rec.marker.kind == "cslib-candidate":
                if dm == 0 and self_valid:
                    cslib_ready_leaves += 1
                    ast["cslib_leaves"] += 1
                    if not rec.warnings:
                        cslib_clean_leaves += 1
                if closure_valid and (anc_other & ~cslib_mask) == 0:
                    cslib_pure_closure += 1
                    ast["pure_cslib_closure"] += 1
                else:
                    # Opaque-`submitted` closure: matches `upstream.py --closure` & `batches --allow-submitted`.
                    anc_sub = self.anc_stop_submitted_mask[idx]
                    non_sub_part = anc_sub & ~sub_mask
                    if (
                        (non_sub_part & self.invalid_mask) == 0
                        and ((anc_sub & ~self_bit) & ~(cslib_mask | sub_mask)) == 0
                        and self.find_cycle_in(non_sub_part) is None
                    ):
                        cslib_stackable_on_submitted += 1
                if anc_other & vend_mask:
                    cslib_blocked_vendored += 1
                    ast["blocked_by_vendored"] += 1
                if anc_other & sub_mask:
                    cslib_blocked_submitted += 1
                if anc_other & ml_mask:
                    cslib_blocked_mathlib += 1
                if anc_other & ann_mask:
                    cslib_blocked_annotated += 1
            elif rec.marker.kind == "mathlib-candidate":
                ast["mathlib_candidates"] += 1
                _, d_status, _ = resolve_mathlib_destination(rec, mathlib_root=self.mathlib_root)
                ml_dest_status_counts[d_status] += 1
                eff_cslib = self.effective_cslib_non_init_imports(mod)
                if eff_cslib:
                    ml_imports_cslib_direct += 1
                if dm == 0 and self_valid:
                    ml_ready_leaves += 1
                    ast["mathlib_leaves"] += 1
                    if not eff_cslib:
                        ml_cslib_free_leaves += 1
                    if not rec.warnings:
                        ml_clean_leaves += 1
                if closure_valid and (anc_other & ~ml_mask) == 0 and (anc & has_merged_dep_mask) == 0:
                    ml_pure_closure += 1
                    if (anc & ml_has_cslib_mask) == 0:
                        ml_pure_cslib_free_closure += 1
                if anc_other & vend_mask:
                    ml_blocked_vendored += 1
                    ast["blocked_by_vendored"] += 1
                if (anc_other & (cslib_mask | ann_mask | core_mask)) or (anc & has_merged_dep_mask):
                    ml_blocked_cslib_local += 1
            elif anc_other & vend_mask:
                ast["blocked_by_vendored"] += 1

        all_blocked_by_vendored = sum(
            1
            for i in range(len(self.topo_order))
            if not (vend_mask & (1 << i)) and (self.anc_mask[i] & vend_mask)
        )
        all_blocked_by_submitted = sum(
            1
            for i in range(len(self.topo_order))
            if not (sub_mask & (1 << i)) and (self.anc_mask[i] & sub_mask)
        )

        submitted_impact, vendored_impact = self.in_flight_impact()
        cslib_batches = self.compute_batches(
            target="cslib", max_files=max_files, max_lines=max_lines, top=top
        )
        mathlib_batches = self.compute_batches(
            target="mathlib", max_files=max_files, max_lines=max_lines, top=top
        )

        ordered_areas = [
            {"area": area_name, **stats}
            for area_name, stats in sorted(
                area_stats.items(), key=lambda kv: (-kv[1]["modules"], kv[0])
            )
            if area_name != "(root)"
        ]

        return {
            "total_modules": len(self.topo_order),
            "total_loc": sum(r.loc for r in self.modules.values()),
            "total_public_decls": sum(r.public_decls for r in self.modules.values()),
            "bibliography_keys": len(self.bib_entries),
            "cycles": [list(c) for c in self.cycles],
            "marker_census": census,
            "readiness": {
                "cslib": {
                    "candidates": census["cslib-candidate"]["modules"],
                    "annotated_candidates": census["cslib-annotated"]["modules"],
                    "ready_leaves": cslib_ready_leaves,
                    "clean_leaves": cslib_clean_leaves,
                    "pure_candidate_closure": cslib_pure_closure,
                    "stackable_on_submitted_only": cslib_stackable_on_submitted,
                    "blocked_by_vendored": cslib_blocked_vendored,
                    "blocked_by_submitted": cslib_blocked_submitted,
                    "blocked_by_mathlib_candidate": cslib_blocked_mathlib,
                    "blocked_by_cslib_annotated": cslib_blocked_annotated,
                },
                "mathlib": {
                    "candidates": census["mathlib-candidate"]["modules"],
                    "ready_leaves": ml_ready_leaves,
                    "cslib_import_free_leaves": ml_cslib_free_leaves,
                    "clean_leaves": ml_clean_leaves,
                    "pure_mathlib_closure": ml_pure_closure,
                    "pure_mathlib_and_cslib_free_closure": ml_pure_cslib_free_closure,
                    "directly_imports_non_init_cslib": ml_imports_cslib_direct,
                    "blocked_by_local_cslib_module": ml_blocked_cslib_local,
                    "blocked_by_vendored": ml_blocked_vendored,
                    "destination_breakdown": dict(sorted(ml_dest_status_counts.items())),
                },
                "all_non_vendored_blocked_by_vendored": all_blocked_by_vendored,
                "all_non_submitted_blocked_by_submitted": all_blocked_by_submitted,
            },
            "submitted_prs": submitted_impact,
            "vendored_branches": vendored_impact,
            "areas": ordered_areas,
            "top_cslib_batches": cslib_batches["batches"],
            "top_mathlib_batches": mathlib_batches["batches"],
        }


def batch_to_dict(batch: BatchPlan) -> dict[str, Any]:
    data: dict[str, Any] = {
        "batch_id": batch.batch_id,
        "target": batch.target,
        "kind": batch.kind,
        "area": batch.area,
        "file_count": batch.file_count,
        "total_loc": batch.total_loc,
        "public_decls": batch.public_decls,
        "direct_unblocks": batch.direct_unblocks,
        "transitive_fanout": batch.transitive_fanout,
        "unblocks_per_100_loc": batch.unblocks_per_100_loc,
        "fanout_per_100_loc": batch.fanout_per_100_loc,
        "clean": batch.clean,
        "citations": list(batch.citations),
        "warnings": list(batch.warnings),
        "modules": list(batch.modules),
    }
    if batch.destination_hint:
        data["destination_hint"] = batch.destination_hint
    if batch.target == "mathlib":
        data["cslib_non_init_imports"] = list(batch.cslib_non_init_imports)
    return data


_WORKER_STATE: tuple[
    pathlib.Path, frozenset[str], frozenset[str], dict[str, list[str]]
] | None = None


def _init_scan_worker(
    root: pathlib.Path,
    bib_keys: frozenset[str],
    yearless_bib_keys: frozenset[str],
    baseline_warnings: dict[str, list[str]],
) -> None:
    global _WORKER_STATE
    _WORKER_STATE = (root, bib_keys, yearless_bib_keys, baseline_warnings)


def _scan_batch_worker(batch: list[pathlib.Path]) -> list[ModuleRecord]:
    assert _WORKER_STATE is not None
    root, bib_keys, yearless_bib_keys, baseline_warnings = _WORKER_STATE
    return [scan_file(p, root, bib_keys, baseline_warnings, yearless_bib_keys) for p in batch]


PARALLEL_FILE_THRESHOLD = 256
MAX_SCAN_WORKERS = 16


def scan_repository(
    root: pathlib.Path = ROOT,
    cslib_root: pathlib.Path | None = None,
    mathlib_root: pathlib.Path | None = None,
    workers: int | None = None,
) -> UpstreamGraph:
    """Scan all `.lean` modules under `<root>/CslibFrontier` and build an `UpstreamGraph`."""
    lib_dir = root / LIB
    if not lib_dir.is_dir():
        raise FileNotFoundError(f"{lib_dir} does not exist")
    bib_keys, bib_entries = load_bibliography(root)
    yearless_bib_keys = frozenset(k for k in bib_keys if not FAST_DOC_DIGIT_RE.search(k))
    baseline_warnings = load_baselines(root)

    paths = [p for p in sorted(lib_dir.rglob("*.lean")) if not p.is_symlink()]
    n_workers = (
        (min(os.cpu_count() or 1, MAX_SCAN_WORKERS) if len(paths) >= PARALLEL_FILE_THRESHOLD else 1)
        if workers is None
        else max(1, workers)
    )

    modules: dict[str, ModuleRecord] = {}
    if n_workers > 1:
        chunk_size = max(64, (len(paths) + n_workers * 4 - 1) // (n_workers * 4))
        chunks = [paths[i:i + chunk_size] for i in range(0, len(paths), chunk_size)]
        try:
            with ProcessPoolExecutor(
                max_workers=n_workers,
                initializer=_init_scan_worker,
                initargs=(root, bib_keys, yearless_bib_keys, baseline_warnings),
            ) as pool:
                for recs in pool.map(_scan_batch_worker, chunks):
                    for rec in recs:
                        modules[rec.module] = rec
        except (OSError, PermissionError):
            modules.clear()

    if not modules and paths:
        for path in paths:
            rec = scan_file(path, root, bib_keys, baseline_warnings, yearless_bib_keys)
            modules[rec.module] = rec

    return UpstreamGraph(
        root=root,
        modules=modules,
        bib_entries=bib_entries,
        cslib_root=cslib_root,
        mathlib_root=mathlib_root,
    )


def _line_delete_span(text: str, stmt_start: int, stmt_end: int) -> tuple[int, int]:
    """Return byte span to delete an import statement, trimming full line when standalone."""
    line_start = text.rfind("\n", 0, stmt_start) + 1
    nl = text.find("\n", stmt_end)
    line_end = len(text) if nl < 0 else nl
    before = text[line_start:stmt_start].strip()
    after = text[stmt_end:line_end].strip()
    if not before and (not after or after.startswith("--")):
        return line_start, (line_end + 1 if nl >= 0 else line_end)
    end = stmt_end
    while end < line_end and text[end] == " ":
        end += 1
    return stmt_start, end


def suggest_mathlib_title(dest_rel: str | None, module: str, title: str | None) -> str:
    if dest_rel and dest_rel.startswith(f"{MATHLIB_LIB}/"):
        scope_parts = dest_rel.removeprefix(f"{MATHLIB_LIB}/").removesuffix(".lean").split("/")
        scope = "/".join(scope_parts[:3])
    else:
        parts = module.split(".")[1:]
        scope = "/".join(parts[-2:]) if len(parts) >= 2 else parts[-1]
    desc = (title or module.split(".")[-1]).rstrip(".")
    if len(desc) > 1 and desc[1].islower():
        desc = desc[0].lower() + desc[1:]
    return f"feat({scope}): {desc}"


def _apply_non_overlapping_edits(text: str, edits: list[tuple[int, int, str]]) -> str:
    """Apply `(start, end, replacement)` edits after deduplicating identical spans and guarding overlap."""
    if not edits:
        return text
    deduped = sorted(dict.fromkeys(edits), key=lambda e: (e[0], e[1]))
    for idx in range(len(deduped) - 1):
        if deduped[idx][1] > deduped[idx + 1][0]:
            raise ValueError(
                f"overlapping rewrite spans {deduped[idx][:2]} and {deduped[idx + 1][:2]}"
            )
    out = text
    for start, end, repl in reversed(deduped):
        out = out[:start] + repl + out[end:]
    return out


def rewrite_for_mathlib(
    text: str, local_module_map: dict[str, str]
) -> tuple[str, list[str], list[str], list[str]]:
    """Rewrite a `CslibFrontier` module for Mathlib export.

    * Preserves the copyright/`Authors:` header, `module` keyword, and `public import` modifiers.
    * Drops `public import CslibFrontier.Init` and `public import Cslib.Init`.
    * Rewrites local `CslibFrontier.*` imports present in `local_module_map` to their mapped
      `Mathlib.*` module names, and rewrites matching backticked module references in comments
      outside any deleted header/marker range.
    * Drops standalone `-- upstream:` marker comments (including wrapped continuation lines).
    * Returns `(rewritten_text, unmapped_local_imports, cslib_non_init_imports, dropped_inits)`.
    """
    _, header_imports = parse_header_imports(text)
    marker_spans, _, _, _, _ = lex_comments_and_code(text)

    edits: list[tuple[int, int, str]] = []
    unmapped_local: list[str] = []
    cslib_blockers: list[str] = []
    dropped_inits: list[str] = []

    for imp in header_imports:
        target = imp.module
        if target in (INIT_MODULE, UPSTREAM_INIT):
            dropped_inits.append(target)
            d_start, d_end = _line_delete_span(text, imp.stmt_start, imp.stmt_end)
            edits.append((d_start, d_end, ""))
        elif target == LIB or target.startswith(LIB + "."):
            mapped = local_module_map.get(target)
            if mapped:
                edits.append((imp.mod_start, imp.mod_end, mapped))
            else:
                unmapped_local.append(target)
        elif target == UPSTREAM_LIB or target.startswith(UPSTREAM_LIB + "."):
            cslib_blockers.append(target)

    for sp in marker_spans:
        edits.append((sp.line_start, sp.span_end, ""))

    if local_module_map:
        protected = [(s, e) for s, e, _ in edits]

        def sub_ref(rm: re.Match[str]) -> str:
            mapped = local_module_map.get(LIB + rm.group("rest"))
            return f"`{mapped}`" if mapped else rm.group(0)

        for c_start, c_end in comment_spans(text):
            if any(c_start < b and a < c_end for a, b in protected):
                continue
            seg = text[c_start:c_end]
            new_seg = MODULE_REF_RE.sub(sub_ref, seg)
            if new_seg != seg:
                edits.append((c_start, c_end, new_seg))

    out = re.sub(r"\n{3,}", "\n\n", _apply_non_overlapping_edits(text, edits))
    if not out.endswith("\n"):
        out += "\n"
    return (
        out,
        list(dict.fromkeys(unmapped_local)),
        list(dict.fromkeys(cslib_blockers)),
        list(dict.fromkeys(dropped_inits)),
    )


def prepare_mathlib_slice(
    graph: UpstreamGraph,
    modules: list[str],
    mathlib_root: pathlib.Path | None = None,
    out_dir: pathlib.Path | None = None,
    dest_override: str | None = None,
    expand_closure: bool = False,
    dry_run: bool = False,
    allow_cslib_imports: bool = False,
) -> tuple[int, dict[str, Any]]:
    """Inspect and optionally write Mathlib candidate module(s).

    Returns `(exit_code, report_dict)`. Nothing is written on any blocking error or when
    `dry_run=True` (or when neither `mathlib_root` nor `out_dir` is given).
    """
    normalized: list[str] = []
    for raw in modules:
        mod = raw.strip().removesuffix(".lean").replace("/", ".")
        if mod not in graph.modules:
            raise ValueError(f"unknown module {raw!r}")
        if mod not in normalized:
            normalized.append(mod)

    if dest_override is not None:
        if len(normalized) != 1:
            raise ValueError("--dest may only be used when preparing a single target module")
        validate_mathlib_dest_override(dest_override)

    if mathlib_root is not None and not (
        (mathlib_root / MATHLIB_LIB).is_dir()
        or (mathlib_root / "lakefile.lean").is_file()
        or (mathlib_root / "lakefile.toml").is_file()
    ):
        raise ValueError(f"{mathlib_root} is not a Mathlib checkout")

    if expand_closure:
        mask = 0
        for mod in normalized:
            mask |= graph.anc_mask[graph.index_of[mod]]
        mask &= ~graph.init_mask
        if cyc := graph.find_cycle_in(mask):
            raise CycleError(f"import cycle in slice: {' -> '.join(cyc)}")
        ordered = graph.sort_topologically(graph.mask_to_modules(mask))
    else:
        req_mask = graph.modules_to_mask(normalized)
        if cyc := graph.find_cycle_in(req_mask):
            raise CycleError(f"import cycle in slice: {' -> '.join(cyc)}")
        ordered = graph.sort_topologically(normalized)

    write_base = out_dir if out_dir is not None else mathlib_root
    wants_write = (write_base is not None) and (not dry_run)

    resolved: dict[str, tuple[str | None, str, bool, str | None]] = {}
    local_mod_map: dict[str, str] = {}
    dest_owners: dict[str, list[str]] = defaultdict(list)
    for mod in ordered:
        rec = graph.modules[mod]
        ov = dest_override if (dest_override is not None and mod == normalized[0]) else None
        dest_rel, status, collides = resolve_mathlib_destination(
            rec, override_dest=ov, mathlib_root=mathlib_root
        )
        containment_err: str | None = None
        if dest_rel is not None and write_base is not None:
            containment_err = check_mathlib_containment(write_base, dest_rel)
            if containment_err is None and out_dir is not None:
                if _path_exists_or_symlink(out_dir, dest_rel):
                    collides = True
        resolved[mod] = (dest_rel, status, collides, containment_err)
        if (
            dest_rel is not None
            and containment_err is None
            and normalize_mathlib_path(dest_rel, require_file=True) is not None
            and status in ("new-file", "target-file", "directory-proposal")
        ):
            local_mod_map[mod] = dest_rel.removesuffix(".lean").replace("/", ".")
            dest_owners[dest_rel].append(mod)

    items: list[dict[str, Any]] = []
    rewritten_payloads: list[tuple[pathlib.Path, str]] = []
    errors: list[str] = []
    all_cites: set[str] = set()
    all_cslib_blockers: set[str] = set()
    ordered_set = set(ordered)

    for mod in ordered:
        rec = graph.modules[mod]
        dest_rel, dest_status, collides, containment_err = resolved[mod]
        src_text = (graph.root / rec.path).read_text(encoding="utf-8")
        new_text, unmapped_local, raw_cslib_blockers, dropped_inits = rewrite_for_mathlib(
            src_text, local_mod_map
        )
        merged_set = set(graph.merged_deps[mod])
        missing_set = set(graph.missing_local_deps[mod])
        cslib_blockers = list(dict.fromkeys([
            *raw_cslib_blockers,
            *(_merged_shim_to_cslib(d) for d in graph.merged_deps[mod]),
        ]))

        mod_blockers: list[str] = []
        if rec.marker.kind != "mathlib-candidate":
            mod_blockers.append(
                f"upstream marker is {rec.marker.kind!r} ({rec.marker.raw!r}), not mathlib-candidate"
            )
        if not rec.has_module_kw:
            mod_blockers.append("missing `module` header keyword")
        if not rec.authors:
            mod_blockers.append("missing `Authors:` header line")
        if cslib_blockers:
            all_cslib_blockers.update(cslib_blockers)
            if raw_cslib_blockers and not (
                allow_cslib_imports and (dry_run or out_dir is not None)
            ):
                mod_blockers.append(
                    f"imports non-Init Cslib module(s): {', '.join(raw_cslib_blockers)} "
                    "(eliminate before upstreaming to Mathlib)"
                )
        # Every unresolved `CslibFrontier.*` import blocks export unconditionally so no written
        # Mathlib file ever carries a raw `CslibFrontier.*` import (including merged shims/missing).
        for dep in unmapped_local:
            if dep in merged_set:
                mod_blockers.append(
                    f"imports merged cslib shim {dep} ({_merged_shim_to_cslib(dep)}); "
                    "eliminate Cslib dependency before upstreaming to Mathlib"
                )
            elif dep in missing_set or dep not in graph.modules:
                mod_blockers.append(f"imports missing local module {dep}")
            elif dep in ordered_set:
                mod_blockers.append(
                    f"imports {dep} whose Mathlib destination is not a single new file"
                )
            else:
                dep_kind = graph.modules[dep].marker.kind
                mod_blockers.append(
                    f"imports local module {dep} ({dep_kind}); include it or use --closure"
                )

        if containment_err is not None:
            mod_blockers.append(containment_err)
        elif dest_status == "invalid-destination":
            mod_blockers.append(
                "marker contains an invalid or unsafe Mathlib path; "
                "specify --dest Mathlib/<Path>.lean"
            )
        elif dest_status == "needs-destination":
            mod_blockers.append(
                "marker does not name a Mathlib file path; specify --dest Mathlib/<Path>.lean"
            )
        elif dest_status == "multi-file":
            mod_blockers.append(
                f"marker splits declarations across multiple destinations: "
                f"{', '.join(rec.marker.all_dests)}"
            )
        elif dest_status == "addition":
            mod_blockers.append(
                f"marker indicates additions to/beside existing file `{dest_rel}`; integrate manually"
            )
        elif collides:
            target_file = (write_base / dest_rel) if (write_base and dest_rel) else dest_rel
            mod_blockers.append(
                f"refusing to overwrite existing destination {target_file}; integrate manually"
            )
        elif dest_rel and len(dest_owners.get(dest_rel, ())) > 1:
            mod_blockers.append(f"multiple modules map to the same destination `{dest_rel}`")

        errors.extend(f"{mod}: {b}" for b in mod_blockers)
        all_cites.update(rec.citations)
        dest_full = (
            str(write_base / dest_rel)
            if (write_base and dest_rel and containment_err is None)
            else dest_rel
        )
        if write_base is not None and dest_rel and not mod_blockers:
            rewritten_payloads.append((write_base / dest_rel, new_text))

        items.append({
            "module": mod,
            "path": rec.path,
            "marker": rec.marker.raw,
            "authors": rec.authors,
            "has_module_kw": rec.has_module_kw,
            "loc": rec.loc,
            "public_decls": rec.public_decls,
            "suggested_dest": dest_rel,
            "resolved_path": dest_full,
            "dest_status": dest_status,
            "all_marker_dests": list(rec.marker.all_dests),
            "suggested_pr_title": suggest_mathlib_title(dest_rel, mod, rec.title),
            "dropped_init_imports": dropped_inits,
            "cslib_non_init_imports": cslib_blockers,
            "uses_cslib_namespace": rec.uses_cslib_namespace,
            "mathlib_imports": list(rec.mathlib_imports),
            "local_public_imports": [d for d in rec.local_public_imports if d != INIT_MODULE],
            "local_private_imports": list(rec.local_private_imports),
            "citations": list(rec.citations),
            "warnings": list(rec.warnings),
            "blockers": mod_blockers,
            "export_ready": not mod_blockers,
        })

    written_files: list[str] = []
    exit_code = 0
    if wants_write:
        if errors:
            exit_code = 1
        else:
            for dest_path, content in rewritten_payloads:
                dest_path.parent.mkdir(parents=True, exist_ok=True)
                dest_path.write_text(content, encoding="utf-8")
                written_files.append(str(dest_path))
    elif write_base is not None and errors:
        exit_code = 1

    sorted_cites = sorted(all_cites, key=lambda k: (k.casefold(), k))
    report: dict[str, Any] = {
        "mode": "dry-run" if (dry_run or write_base is None) else "export",
        "total_modules": len(items),
        "export_ready_count": sum(1 for it in items if it["export_ready"]),
        "cslib_non_init_imports": sorted(all_cslib_blockers),
        "citations": sorted_cites,
        "bibtex": format_bib_entries(sorted_cites, graph.bib_entries),
        "written_files": written_files,
        "errors": errors,
        "modules": items,
    }
    return exit_code, report


# ---------------------------------------------------------------------------
# Human-readable & Markdown formatters
# ---------------------------------------------------------------------------


def _short_mod(mod: str) -> str:
    return mod.removeprefix(LIB + ".")


def _fmt_list(items: list[str], limit: int = 3) -> str:
    if not items:
        return "-"
    return ", ".join(items) if len(items) <= limit else f"{', '.join(items[:limit])} (+{len(items) - limit})"


def _batches_table_md(batches: list[dict[str, Any]], target: str) -> list[str]:
    if target == "mathlib":
        lines = [
            "| # | Batch | Files | LOC | Unblocks | Fan-out | Unb/100L | Suggested destination | Bib | Warnings |",
            "|---:|---|---:|---:|---:|---:|---:|---|---|---|",
        ]
        for idx, b in enumerate(batches, 1):
            dest = f"`{b['destination_hint']}`" if b.get("destination_hint") else "-"
            lines.append(
                f"| {idx} | `{_short_mod(b['batch_id'])}` | {b['file_count']} | {b['total_loc']:,} | "
                f"{b['direct_unblocks']} | {b['transitive_fanout']:,} | {b['unblocks_per_100_loc']:.2f} | "
                f"{dest} | {_fmt_list(b['citations'], 2)} | {_fmt_list(b['warnings'], 2)} |"
            )
        return lines

    lines = [
        "| # | Batch | Kind | Files | LOC | Unblocks | Fan-out | Unb/100L | Bib | Warnings |",
        "|---:|---|---|---:|---:|---:|---:|---:|---|---|",
    ]
    for idx, b in enumerate(batches, 1):
        lines.append(
            f"| {idx} | `{_short_mod(b['batch_id'])}` | {b['kind']} | {b['file_count']} | "
            f"{b['total_loc']:,} | {b['direct_unblocks']} | {b['transitive_fanout']:,} | "
            f"{b['unblocks_per_100_loc']:.2f} | {_fmt_list(b['citations'], 2)} | "
            f"{_fmt_list(b['warnings'], 2)} |"
        )
    return lines


def format_summary_markdown(data: dict[str, Any]) -> str:
    lines = [
        "# Upstream Readiness Summary",
        "",
        f"Scanned **{data['total_modules']:,}** modules (**{data['total_loc']:,}** LOC, "
        f"**{data['total_public_decls']:,}** public declarations, "
        f"**{data['bibliography_keys']:,}** `references.bib` entries).",
    ]
    if data["cycles"]:
        lines.append(f"\n**Warning:** {len(data['cycles'])} local import cycle(s) detected.")
    lines.extend(["", "## Marker Census", "", "| Marker class | Modules | Share | LOC | Public decls |", "|---|---:|---:|---:|---:|"])
    total = max(data["total_modules"], 1)
    for kind, row in data["marker_census"].items():
        lines.append(
            f"| `{kind}` | {row['modules']:,} | {100.0 * row['modules'] / total:.2f}% | "
            f"{row['loc']:,} | {row['public_decls']:,} |"
        )

    cs = data["readiness"]["cslib"]
    ml = data["readiness"]["mathlib"]
    dest_bd = ", ".join(f"`{k}`: {v}" for k, v in ml["destination_breakdown"].items())
    lines.extend([
        "",
        "## DAG Readiness",
        "",
        f"- **cslib candidates ({cs['candidates']:,}):** "
        f"**{cs['ready_leaves']:,}** zero-dep leaves (**{cs['clean_leaves']:,}** warning-free), "
        f"**{cs['pure_candidate_closure']:,}** closed purely over `cslib-candidate` deps, "
        f"**{cs['stackable_on_submitted_only']:,}** additional stackable on `submitted` PRs, "
        f"**{cs['blocked_by_vendored']:,}** blocked by `vendored`, "
        f"**{cs['blocked_by_mathlib_candidate']:,}** depending on a `mathlib-candidate`, "
        f"**{cs['blocked_by_cslib_annotated']:,}** depending on a `cslib-annotated` module.",
        f"- **Mathlib candidates ({ml['candidates']:,}):** "
        f"**{ml['ready_leaves']:,}** zero-local-dep leaves "
        f"(**{ml['cslib_import_free_leaves']:,}** free of non-`Init` `Cslib.*` imports, "
        f"**{ml['clean_leaves']:,}** completely warning-free), "
        f"**{ml['pure_mathlib_and_cslib_free_closure']:,}** in pure Mathlib & `Cslib`-free closures, "
        f"**{ml['directly_imports_non_init_cslib']:,}** directly importing non-`Init` `Cslib.*`, "
        f"**{ml['blocked_by_local_cslib_module']:,}** depending on local `cslib` modules "
        f"({dest_bd}).",
    ])

    if data["submitted_prs"]:
        lines.extend([
            "",
            "## In-Flight `submitted` PR Impact",
            "",
            "| Upstream PR | Modules | Block copies | LOC | Direct unblocks | Transitive downstream |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for r in data["submitted_prs"]:
            lines.append(
                f"| `{r['label']}` | {r['module_count']} | {r['block_module_count']} | "
                f"{r['loc']:,} | {r['direct_unblocks']:,} | {r['transitive_downstream']:,} "
                f"({r['transitive_downstream_with_blocks']:,} w/ blocks) |"
            )

    if data["vendored_branches"]:
        lines.extend([
            "",
            "## `vendored` Branch Blocker Impact",
            "",
            "| Branch | Modules | Block copies | LOC | Direct unblocks | Transitive downstream |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for r in data["vendored_branches"]:
            lines.append(
                f"| `{r['label']}` | {r['module_count']} | {r['block_module_count']} | "
                f"{r['loc']:,} | {r['direct_unblocks']:,} | {r['transitive_downstream']:,} |"
            )

    if data["areas"]:
        lines.extend([
            "",
            "## Breakdown by Top-Level Area",
            "",
            "| Area | Modules | cslib leaves | Pure cslib closure | Mathlib (leaves) | Vendored-blocked |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for a in data["areas"]:
            lines.append(
                f"| `{a['area']}` | {a['modules']:,} | {a['cslib_leaves']:,} | "
                f"{a['pure_cslib_closure']:,} | {a['mathlib_candidates']:,} ({a['mathlib_leaves']:,}) | "
                f"{a['blocked_by_vendored']:,} |"
            )

    if data["top_cslib_batches"]:
        lines.extend(["", "## Top Disjoint `cslib` PR Batches", "", *_batches_table_md(data["top_cslib_batches"], "cslib")])
    if data["top_mathlib_batches"]:
        lines.extend(["", "## Top Disjoint `Mathlib` PR Batches", "", *_batches_table_md(data["top_mathlib_batches"], "mathlib")])
    return "\n".join(lines) + "\n"


def format_leaves_markdown(data: dict[str, Any], as_markdown: bool) -> str:
    header = (
        f"Ready leaves (target={data['target']}): {data['total_leaves']:,} total "
        f"({data['clean_leaves']:,} clean, {data['warned_leaves']:,} with warnings), "
        f"{data['total_loc']:,} LOC; matching leaf set directly unblocks "
        f"{data['frontier_direct_unblocks']:,} downstream module(s). Showing {data['shown']}."
    )
    if as_markdown:
        lines = [
            f"# Upstream Leaf Modules (`{data['target']}`)\n",
            header + "\n",
            "| # | Module | Kind | LOC | Unblocks (co) | Fan-out | Target / Bib | Warnings |",
            "|---:|---|---|---:|---:|---:|---|---|",
        ]
        for idx, e in enumerate(data["leaves"], 1):
            meta_parts: list[str] = []
            if e.get("mathlib_dest"):
                meta_parts.append(f"`{e['mathlib_dest']}`")
            elif e.get("target_dest"):
                meta_parts.append(f"`{e['target_dest']}`")
            if e["citations"]:
                meta_parts.append("bib: " + _fmt_list(e["citations"], 2))
            lines.append(
                f"| {idx} | `{_short_mod(e['module'])}` | `{e['kind']}` | {e['loc']} | "
                f"{e['direct_unblocks']} ({e['frontier_co_unblocks']}) | "
                f"{e['transitive_fanout']:,} | {'; '.join(meta_parts) or '-'} | "
                f"{_fmt_list(e['warnings'], 2)} |"
            )
        return "\n".join(lines) + "\n"

    lines = [header]
    for idx, e in enumerate(data["leaves"], 1):
        extra = ""
        if e.get("mathlib_dest"):
            extra += f" -> {e['mathlib_dest']} [{e['mathlib_dest_status']}]"
        elif e.get("target_dest"):
            extra += f" -> {e['target_dest']}"
        if e["citations"]:
            extra += f" bib=[{','.join(e['citations'])}]"
        if e["warnings"]:
            extra += f" warn=[{'; '.join(e['warnings'])}]"
        lines.append(
            f"{idx:3d}. {e['module']} ({e['kind']}, {e['loc']}L, "
            f"unblocks={e['direct_unblocks']}, co={e['frontier_co_unblocks']}, "
            f"fanout={e['transitive_fanout']}){extra}"
        )
    return "\n".join(lines) + "\n"


def format_batches_output(data: dict[str, Any], as_markdown: bool) -> str:
    mode = "disjoint" if data["disjoint"] else "overlapping"
    header = (
        f"Upstream PR batches (target={data['target']}, <= {data['max_files']} files, "
        f"<= {data['max_lines']} LOC, {mode}): {data['candidate_batches']:,} candidate batches "
        f"from {data['budget_feasible_targets']:,}/{data['eligible_modules']:,} eligible modules. "
        f"Showing {data['shown']}."
    )
    if as_markdown:
        lines = [
            f"# Ranked `{data['target']}` Upstream PR Batches\n",
            header + "\n",
            *_batches_table_md(data["batches"], target=data["target"]),
        ]
        if data["batches"]:
            lines.append("\n## Batch Module Lists (Topological Order)\n")
            for idx, b in enumerate(data["batches"], 1):
                mods_str = ", ".join(f"`{m}`" for m in b["modules"])
                lines.append(f"{idx}. **{b['batch_id']}** ({b['total_loc']} LOC): {mods_str}")
        return "\n".join(lines) + "\n"

    lines = [header]
    for idx, b in enumerate(data["batches"], 1):
        dest = f" dest={b['destination_hint']}" if b.get("destination_hint") else ""
        bib = f" bib=[{','.join(b['citations'])}]" if b["citations"] else ""
        warn = f" warn=[{'; '.join(b['warnings'])}]" if b["warnings"] else ""
        lines.append(
            f"{idx:3d}. {b['batch_id']} [{b['kind']}] "
            f"{b['file_count']}f/{b['total_loc']}L decls={b['public_decls']} "
            f"unblocks={b['direct_unblocks']} ({b['unblocks_per_100_loc']:.2f}/100L) "
            f"fanout={b['transitive_fanout']}{dest}{bib}{warn}"
        )
        lines.extend(f"       - {m}" for m in b["modules"])
    return "\n".join(lines) + "\n"


def format_slice_output(data: dict[str, Any], as_markdown: bool) -> str:
    targets = ", ".join(data["targets"])
    bd = data["breakdown"]
    lines = (
        [
            f"# Dependency Slice: `{targets}`\n",
            f"- **Closure:** **{data['total_modules']}** module(s), **{data['total_loc']:,}** LOC, "
            f"**{data['total_public_decls']:,}** public declarations, depth **{data['max_layer']}** "
            f"(direct unblocks: {data['direct_unblocks']}, downstream fan-out: {data['transitive_fanout']:,}).",
        ]
        if as_markdown
        else [
            f"Slice for {targets}: {data['total_modules']} module(s), {data['total_loc']:,} LOC, "
            f"{data['total_public_decls']:,} public decls, max layer {data['max_layer']} "
            f"(unblocks={data['direct_unblocks']}, fanout={data['transitive_fanout']})"
        ]
    )
    if data["cycle"]:
        lines.append(f"CYCLE DETECTED: {' -> '.join(data['cycle'])}")
    lines.append(
        "Breakdown: "
        f"cslib-candidate={len(bd['cslib_candidate'])}, "
        f"cslib-annotated={len(bd['cslib_annotated'])}, "
        f"mathlib-candidate={len(bd['mathlib_candidate'])}, "
        f"core-candidate={len(bd['core_candidate'])}, "
        f"submitted={sum(len(v) for v in bd['submitted'].values())}, "
        f"vendored={sum(len(v) for v in bd['vendored'].values())}, "
        f"local-only={len(bd['local_only'])}"
    )
    if bd["submitted"]:
        lines.append("Submitted PR deps: " + ", ".join(f"{k} ({len(v)})" for k, v in bd["submitted"].items()))
    if bd["vendored"]:
        lines.append("Vendored branch blockers: " + ", ".join(f"{k} ({len(v)})" for k, v in bd["vendored"].items()))
    if bd["merged_shims"]:
        lines.append("Merged shims: " + ", ".join(bd["merged_shims"]))
    if data["cslib_non_init_imports"]:
        lines.append("External Cslib imports: " + ", ".join(data["cslib_non_init_imports"]))
    if data["citations"]:
        lines.append(f"Required references.bib keys ({len(data['citations'])}): {', '.join(data['citations'])}")
    if data.get("suggested_command"):
        lines.append(f"Suggested command: {data['suggested_command']}")
    lines.append("")

    if as_markdown:
        lines.extend([
            "| Layer | Module | Kind | LOC | Local deps (pub/priv) | Warnings |",
            "|---:|---|---|---:|---|---|",
        ])
        for m in data["modules"]:
            lines.append(
                f"| L{m['layer']} | `{_short_mod(m['module'])}` | `{m['kind']}` | {m['loc']} | "
                f"{len(m['local_public_deps'])}/{len(m['local_private_deps'])} | "
                f"{_fmt_list(m['warnings'], 2)} |"
            )
    else:
        for m in data["modules"]:
            target = m.get("mathlib_dest") or m.get("target_dest")
            dest = f" -> {target}" if target else ""
            warn = f" warn=[{'; '.join(m['warnings'])}]" if m["warnings"] else ""
            lines.append(
                f"  [L{m['layer']}] {m['module']} ({m['kind']}, {m['loc']}L, "
                f"pub_deps={len(m['local_public_deps'])}, priv_deps={len(m['local_private_deps'])})"
                f"{dest}{warn}"
            )
    if data.get("bibtex"):
        lines.append("\n--- references.bib ---\n" + data["bibtex"].rstrip())
    return "\n".join(lines) + "\n"


def format_prepare_mathlib_output(data: dict[str, Any], as_markdown: bool) -> str:
    if as_markdown:
        lines = [
            f"# Mathlib Export Inspection ({data['export_ready_count']}/{data['total_modules']} ready)\n",
            "| Module | Suggested destination | Status | Cslib blockers | Bib | Authors |",
            "|---|---|---|---|---|---|",
        ]
        for it in data["modules"]:
            dest = f"`{it['suggested_dest']}`" if it["suggested_dest"] else "(unspecified)"
            lines.append(
                f"| `{_short_mod(it['module'])}` | {dest} | `{it['dest_status']}` | "
                f"{_fmt_list(it['cslib_non_init_imports'], 2)} | {_fmt_list(it['citations'], 2)} | "
                f"{it['authors'] or '-'} |"
            )
        if data["errors"]:
            lines.append("\n## Blockers\n")
            lines.extend(f"- {err}" for err in data["errors"])
        return "\n".join(lines) + "\n"

    lines = []
    for it in data["modules"]:
        lines.extend([
            it["module"],
            f"  -> {it['resolved_path'] or '(no destination path in marker)'} [{it['dest_status']}]",
            f"  suggested PR title: {it['suggested_pr_title']}",
            f"  authors: {it['authors'] or '(missing)'}",
            f"  module hygiene: module={it['has_module_kw']}, "
            f"dropped={','.join(it['dropped_init_imports']) or 'none'}, "
            f"mathlib_imports={len(it['mathlib_imports'])}",
        ])
        if it["cslib_non_init_imports"]:
            lines.append(f"  cslib import blockers: {', '.join(it['cslib_non_init_imports'])}")
        if it["uses_cslib_namespace"]:
            lines.append("  note: references `Cslib` namespace/identifiers in module body")
        if it["citations"]:
            lines.append(f"  references.bib keys: {', '.join(it['citations'])}")
        lines.extend(f"  blocker: {b}" for b in it["blockers"])
    if data["written_files"]:
        lines.append(f"wrote {len(data['written_files'])} file(s) for Mathlib.")
        lines.append(
            "next: run `lake build` and Mathlib's style/declaration linters in the target checkout."
        )
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------


def _add_common_flags(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--cslib", help="optional path to a cslib checkout for collision checks")
    parser.add_argument("--mathlib", help="optional path to a mathlib4 checkout for collision checks")
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument("--json", action="store_true", help="emit deterministic JSON")
    fmt.add_argument("--markdown", action="store_true", help="emit GitHub-flavored Markdown")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = ap.add_subparsers(dest="command", required=True)

    p_sum = sub.add_parser("summary", help="repository census, blocker impact, and top PR batches")
    p_sum.add_argument("--top", type=int, default=10, help="batches per target (default: 10)")
    p_sum.add_argument("--max-files", type=int, default=6, help="max files per batch (default: 6)")
    p_sum.add_argument("--max-lines", type=int, default=1200, help="max LOC per batch (default: 1200)")
    _add_common_flags(p_sum)

    p_leaves = sub.add_parser("leaves", help="modules with zero non-Init, non-merged local deps")
    p_leaves.add_argument("--target", choices=("cslib", "mathlib", "all"), default="all")
    p_leaves.add_argument("--area", help="filter to module/path prefix (e.g. Foundations/Data)")
    p_leaves.add_argument("--top", type=int, default=30, help="max rows to display (0 = all)")
    p_leaves.add_argument("--max-lines", type=int, help="optional upper LOC bound per leaf")
    p_leaves.add_argument("--clean-only", action="store_true", help="exclude leaves with warnings")
    p_leaves.add_argument(
        "--include-annotated",
        action="store_true",
        help="include `cslib-annotated` modules when --target cslib",
    )
    p_leaves.add_argument(
        "--allow-submitted",
        action="store_true",
        help="treat `submitted` PR modules as already available upstream",
    )
    p_leaves.add_argument(
        "--sort", choices=("leverage", "unblocks", "fanout", "loc", "module"), default="leverage"
    )
    _add_common_flags(p_leaves)

    p_batch = sub.add_parser("batches", help="minimal downward-closed PR slices within budget")
    p_batch.add_argument("--target", choices=("cslib", "mathlib"), default="cslib")
    p_batch.add_argument("--max-files", type=int, default=6, help="max files per batch (default: 6)")
    p_batch.add_argument("--max-lines", type=int, default=1200, help="max LOC per batch (default: 1200)")
    p_batch.add_argument("--min-files", type=int, default=1, help="min files per batch (default: 1)")
    p_batch.add_argument("--area", help="filter to module/path prefix (e.g. Computability/Circuit)")
    p_batch.add_argument("--top", type=int, default=20, help="max batches to return (0 = all)")
    p_batch.add_argument("--clean-only", action="store_true", help="only warning-free batches")
    p_batch.add_argument(
        "--include-annotated", action="store_true", help="allow `cslib-annotated` modules in cslib batches"
    )
    p_batch.add_argument(
        "--allow-submitted", action="store_true", help="allow batches resting on `submitted` PR copies"
    )
    p_batch.add_argument(
        "--allow-overlap",
        action="store_true",
        help="include overlapping batches instead of selecting a disjoint PR packing",
    )
    _add_common_flags(p_batch)

    p_slice = sub.add_parser("slice", help="exact transitive local dependency closure for module(s)")
    p_slice.add_argument("modules", nargs="+", help="target CslibFrontier.<Path> module(s)")
    p_slice.add_argument(
        "--emit-bib",
        metavar="PATH",
        help="write required references.bib entries to PATH (use `-` to append to output)",
    )
    _add_common_flags(p_slice)

    p_ml = sub.add_parser("prepare-mathlib", help="inspect or export annotated Mathlib candidates")
    p_ml.add_argument("modules", nargs="+", help="CslibFrontier.<Path> Mathlib candidate module(s)")
    p_ml.add_argument("--out-dir", help="staging directory for exported Mathlib file(s)")
    p_ml.add_argument("--dest", help="explicit Mathlib/<Path>.lean destination (single target only)")
    p_ml.add_argument(
        "--closure", action="store_true", help="include transitive `CslibFrontier.*` dependencies"
    )
    p_ml.add_argument("--dry-run", action="store_true", help="inspect/preview without writing files")
    p_ml.add_argument(
        "--allow-cslib-imports",
        action="store_true",
        help="with --out-dir or --dry-run, allow staging files that still import Cslib.*",
    )
    p_ml.add_argument(
        "--emit-bib", metavar="PATH", help="write extracted references.bib entries to PATH (or `-`)"
    )
    _add_common_flags(p_ml)
    return ap


def _write_bib_file(path_arg: str, bibtex: str) -> None:
    out_path = pathlib.Path(path_arg)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(bibtex, encoding="utf-8")


def main(argv: list[str] | None = None, root: pathlib.Path = ROOT) -> int:
    raw_args = list(sys.argv[1:] if argv is None else argv)
    # Only default to `summary` when omitted or given leading option flags (not mistyped commands).
    if not raw_args or (raw_args[0].startswith("-") and raw_args[0] not in ("-h", "--help")):
        raw_args = ["summary", *raw_args]

    args = build_parser().parse_args(raw_args)
    cslib_root = pathlib.Path(args.cslib).resolve() if getattr(args, "cslib", None) else None
    mathlib_root = pathlib.Path(args.mathlib).resolve() if getattr(args, "mathlib", None) else None

    try:
        graph = scan_repository(root=root, cslib_root=cslib_root, mathlib_root=mathlib_root)

        if args.command == "summary":
            data = graph.compute_summary(
                top=args.top, max_files=args.max_files, max_lines=args.max_lines
            )
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                sys.stdout.write(format_summary_markdown(data))
            return 0

        if args.command == "leaves":
            data = graph.compute_leaves(
                target=args.target,
                area=args.area,
                clean_only=args.clean_only,
                include_annotated=args.include_annotated,
                allow_submitted=args.allow_submitted,
                max_lines=args.max_lines,
                sort_by=args.sort,
                top=args.top,
            )
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                sys.stdout.write(format_leaves_markdown(data, as_markdown=args.markdown))
            return 0

        if args.command == "batches":
            data = graph.compute_batches(
                target=args.target,
                max_files=args.max_files,
                max_lines=args.max_lines,
                min_files=args.min_files,
                area=args.area,
                top=args.top,
                clean_only=args.clean_only,
                include_annotated=args.include_annotated,
                allow_submitted=args.allow_submitted,
                allow_overlap=args.allow_overlap,
            )
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                sys.stdout.write(format_batches_output(data, as_markdown=args.markdown))
            return 0

        if args.command == "slice":
            inline_bib = args.emit_bib == "-"
            data = graph.compute_slice(args.modules, include_bib=bool(args.emit_bib))
            if args.emit_bib and not inline_bib:
                _write_bib_file(args.emit_bib, data.get("bibtex", ""))
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                shown_data = data if inline_bib else {k: v for k, v in data.items() if k != "bibtex"}
                sys.stdout.write(format_slice_output(shown_data, as_markdown=args.markdown))
            return 1 if data["cycle"] else 0

        if args.command == "prepare-mathlib":
            out_dir = pathlib.Path(args.out_dir).resolve() if args.out_dir else None
            code, data = prepare_mathlib_slice(
                graph,
                args.modules,
                mathlib_root=mathlib_root,
                out_dir=out_dir,
                dest_override=args.dest,
                expand_closure=args.closure,
                dry_run=args.dry_run,
                allow_cslib_imports=args.allow_cslib_imports,
            )
            if args.emit_bib and args.emit_bib != "-" and (code == 0 or args.dry_run):
                _write_bib_file(args.emit_bib, data["bibtex"])
            if args.json:
                print(json.dumps(data, indent=2))
            else:
                sys.stdout.write(format_prepare_mathlib_output(data, as_markdown=args.markdown))
                if args.emit_bib == "-" and data["bibtex"]:
                    sys.stdout.write("\n--- references.bib ---\n" + data["bibtex"])
                if code != 0 and data["errors"]:
                    print(
                        f"error: refusing Mathlib export ({len(data['errors'])} blocker(s))",
                        file=sys.stderr,
                    )
            return code
    except (ValueError, FileNotFoundError, CycleError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
