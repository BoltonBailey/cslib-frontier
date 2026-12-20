#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Auto-fixer and dry-run coach for recurring Lean PR review defects.

Usage:
  python3 scripts/pr_coach.py [--check | --fix] [--base REF] [--files FILE ...]
      [--whole-file] [--remove-unused-imports] [--title "feat(Area): ..."]
      [--body-file pr_body.md] [--run-preflight] [--diff] [--json | --markdown]
      [--root DIR]

Companion to `scripts/pr_preflight.py` targeting high-frequency first-round review bounces:

1. **Dead newly-added `@[local simp]` attributes (safe `--fix`):**
   Removes newly added `local simp` attributes when no downstream `simp`-consuming tactic
   (`simp`/`simp!`/`simpa`/`dsimp`/`simp_all`/`field_simp`/`simp_arith`/`simp_wf`/`aesop`,
   well-founded recursion `termination_by`/`decreasing_by`, or custom `*_simp`/`*_wf` macros)
   appears after the attribute in the file (preserving sibling attributes inside composite
   `@[local simp, local grind =]` lists).
2. **Deprecated conditional-rewrite lemmas (safe `--fix`):**
   Replaces standalone lemma references `dif_pos` -> `dite_eq_left`, `dif_neg` -> `dite_eq_right`,
   `if_pos` -> `ite_eq_left`, and `if_neg` -> `ite_eq_right` outside comments, strings,
   qualified paths (`Foo.if_pos`), guillemet identifiers (`«if_pos»`), field/record/named-arg
   labels, local binders, and declaration headers.
3. **Proof-only and unused `public import`s (flag & safe `--fix`):**
   Parses `module` headers via `scripts/ci/select_guide.py` (`parse_header_spans_text`) and
   uses `scripts/lean_source.py` (`command_starts`) + `scripts/proof_lengths.py`
   (`signature_end`) to separate public signatures/exposed definitions from proof bodies.
   Conservatively preserves transitive-re-exporting modules, side-effecting modules (`Init`,
   `Tactic`, `Norm`, instances, deriving, notations, macros, codecs, simp/grind/ext/coe attrs),
   and barrel re-export files. Scopes rewrites to newly added `public import` lines unless
   `--whole-file` is passed; `--fix` downgrades proof-only `public import M` to `import M`
   (and removes completely unused imports only when `--remove-unused-imports` is passed).
4. **PR title validation (`--title`):**
   Checks `.github/workflows/pr-title.yml` conventional-title regex and synthesizes a minimal
   repaired title guaranteed to satisfy the regex.
5. **`## Main results` preservation & PR body checks:**
   Verifies modified library modules do not accidentally drop or empty an existing
   `## Main results` docstring section, checks colon-headed backquoted declaration bullets
   against declared names (skipping barrel/macro-generated modules), and checks `--body-file`.

Exit codes:
  0  Clean (or all findings resolved cleanly by `--fix` with zero remaining issues)
  1  Findings present in `--check` mode, or manual/advisory findings remaining after `--fix`
  2  Operational, git, or CLI usage error
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import difflib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
_CI_DIR = _SCRIPTS_DIR / "ci"
for _p in (str(_SCRIPTS_DIR), str(_CI_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from check_hygiene import extract_docstrings  # noqa: E402
from lean_source import CODEC_COMMANDS, command_starts, masks  # noqa: E402
from proof_lengths import signature_end  # noqa: E402
from select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402

SCHEMA_VERSION = 1

PR_TITLE_RE = re.compile(
    r"^(feat|fix|doc|style|refactor|test|chore|perf|ci)(\([^)]+\))?: [^ ].*[^.]$"
)
VALID_PR_TYPES = ("feat", "fix", "doc", "style", "refactor", "test", "chore", "perf", "ci")

DEPRECATED_COND_MAP: dict[str, str] = {
    "dif_pos": "dite_eq_left",
    "dif_neg": "dite_eq_right",
    "if_pos": "ite_eq_left",
    "if_neg": "ite_eq_right",
}
_DEPRECATED_COND_RE = re.compile(
    r"(?<![\w'.!?«])(dif_pos|dif_neg|if_pos|if_neg)(?![\w'!?»])"
)
# Context immediately preceding an identifier where `if_pos`/`dif_pos` is a declared name or
# local binder rather than a lemma reference (matched across whitespace/newlines in masked text).
_BINDER_OR_DECL_BEFORE_RE = re.compile(
    r"(?:^|[^\w'.!?])"
    r"(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom|"
    r"by_cases|have|haveI|let|letI|fun|intro|intros|rintro|obtain|cases|rcases|"
    r"induction|generalize|rename_i)\s+$",
    re.S,
)
# Context immediately following an identifier indicating a field declaration, typed binder,
# record literal field, or named argument (`if_pos : ...` or `if_pos := ...`).
_FIELD_OR_BINDER_AFTER_RE = re.compile(r"^[ \t]*(?::=|:(?!=))")

_LOCAL_SIMP_ENTRY_RE = re.compile(r"^local\s+simp(?:\s+only)?$")
# Matches tactics/constructs that consume `@[local simp]` (including `simp!`, `field_simp`,
# `simp_arith`, `simp_wf`, `aesop`, well-founded recursion, and custom `*_simp`/`*_wf` macros).
_SIMP_CONSUMER_RE = re.compile(
    r"(?<![\w'.!?])(?:"
    r"(?:simp|simpa|dsimp)(?:!(?![\w'?])|(?![\w'!?])(?!\s+only\b))"
    r"|simp_all(?:!(?![\w'?])|(?![\w'!?]))"
    r"|(?:field_simp|simp_arith|simp_wf|aesop|decreasing_by|termination_by)(?![\w'!?])"
    r"|[A-Za-z_][\w']*_(?:simp|wf)(?![\w'!?])"
    r")"
)

_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")

_DECL_HEADER_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"((?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*)"
    r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom|irreducible_def|"
    r"syntax|macro|elab|notation|infix|prefix|postfix)\b"
    r"(?:\s+(?:«([^»]+)»|([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*)))?"
)
_NS_DECL_RE = re.compile(r"^[ \t]*namespace\s+([A-Za-z_][\w.'₀-₉]*)\b")
_SECTION_OPEN_RE = re.compile(
    r"^[ \t]*(?:(?:@\[[^\]]*\]\s*)*(?:(public|noncomputable)\s+)*)?section(?:\s+([A-Za-z_][\w.'₀-₉]*))?\b"
)
_END_RE = re.compile(r"^[ \t]*end(?:\s+([A-Za-z_][\w.'₀-₉]*))?\b")
_EXPOSED_ATTR_RE = re.compile(r"@\[[^\]]*\bexpose\b[^\]]*\]")

# Modules whose imports are side-effecting (tactics, attributes, instances, core prelude)
# and should never be downgraded or removed by a source-only import check.
_CONSERVATIVE_IMPORT_RE = re.compile(
    r"(?:^|\.)(?:Init|Tactic|Norm|Simp|Grind|Attr|Notation|Macro|Coercion|Instances?)(?:\.|$)"
)
_CODEC_PATTERN = "|".join(re.escape(c) for c in sorted(CODEC_COMMANDS))
_SIDE_EFFECT_EXPORT_RE = re.compile(
    r"(?:^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:public|scoped|local|noncomputable|meta)\s+)*"
    r"(?:instance|notation|infixl?|infixr?|prefix|postfix|macro|syntax|elab|"
    r"declare_aesop_rule_sets|register_simp_attr|register_grind_attr|"
    r"scoped\s+notation|scoped\s+attribute|attribute\s+\[|scoped\s+grind_pattern|"
    r"deriving\s+instance|alias|export|irreducible_def|"
    + _CODEC_PATTERN
    + r")\b"
    r"|\bderiving\s+[A-Za-z_]"
    r"|@\[[^\]]*\b(?:instance|coe|simp|ext|grind|fun_prop|to_additive)\b[^\]]*\])",
    re.M,
)
_MACRO_GENERATED_FILE_RE = re.compile(
    r"(?:@\[[^\]]*\bto_additive\b[^\]]*\]|^[ \t]*(?:public\s+)?(?:" + _CODEC_PATTERN + r")\b)",
    re.M,
)

_MAIN_RESULTS_HEADING_RE = re.compile(r"^\s*##\s+Main\s+results\s*$", re.M | re.I)
_NEXT_H2_RE = re.compile(r"^\s*##\s+", re.M)
_COLON_BULLET_RE = re.compile(r"^\s*[-*]\s+([^:\n]+):")
_BACKTICK_IDENT_RE = re.compile(r"`([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*)`")


class CoachError(RuntimeError):
    """Raised on operational, git, or usage errors (exit code 2)."""


@dataclass
class Finding:
    rule: str
    severity: str  # "fixable" | "warning" | "error"
    path: str
    line: int
    message: str
    suggestion: str = ""
    fixed: bool = False


@dataclass
class CoachReport:
    schema_version: int = SCHEMA_VERSION
    mode: str = "check"
    base: str = "origin/main"
    files_scanned: list[str] = field(default_factory=list)
    findings: list[Finding] = field(default_factory=list)
    diffs: dict[str, str] = field(default_factory=dict)
    preflight_exit: int | None = None
    preflight_summary: str = ""

    @property
    def fixed_count(self) -> int:
        return sum(1 for f in self.findings if f.fixed)

    @property
    def remaining_count(self) -> int:
        return sum(1 for f in self.findings if not f.fixed)


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CoachError(f"git command failed ({' '.join(args[:3])}): {exc}") from exc


def _resolve_merge_base(root: Path, base_ref: str) -> str:
    base = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if base.returncode != 0:
        raise CoachError(f"cannot resolve --base {base_ref!r}: {base.stderr.strip()}")
    base_sha = base.stdout.strip()
    mb = _git(root, "merge-base", base_sha, "HEAD")
    return mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha


def parse_unified_added_lines(diff_text: str) -> set[int]:
    """Extract 1-based line numbers of newly added lines from `git diff --unified=0`.

    Tracks hunk boundaries via `@@ -a,b +c,d @@` so newly added Lean `++` continuations
    (rendered as `+++ ...`) inside a hunk are counted accurately instead of skipped as file headers.
    """
    lines_set: set[int] = set()
    in_hunk = False
    cur_line = 0
    remaining_new = 0
    for raw_ln in diff_text.splitlines():
        hm = _HUNK_RE.match(raw_ln)
        if hm:
            cur_line = int(hm.group(1))
            remaining_new = int(hm.group(2)) if hm.group(2) is not None else 1
            in_hunk = True
            continue
        if not in_hunk:
            continue
        if raw_ln.startswith("diff --git "):
            in_hunk = False
            continue
        if raw_ln.startswith("+") and remaining_new > 0:
            lines_set.add(cur_line)
            cur_line += 1
            remaining_new -= 1
        elif raw_ln.startswith(" ") and remaining_new > 0:
            cur_line += 1
            remaining_new -= 1
    return lines_set


def _changed_lean_files(
    root: Path, base_sha: str
) -> tuple[list[str], set[str], dict[str, set[int]]]:
    """Return `(changed_lean_files, new_files, added_lines_by_file)` against `base_sha`."""
    ns = _git(
        root,
        "-c", "core.quotepath=false",
        "diff", "--no-color", "--no-ext-diff", "--no-textconv", "--no-renames",
        "--name-status", "-z", base_sha, "--",
    )
    if ns.returncode != 0:
        raise CoachError(f"git diff --name-status failed: {ns.stderr.strip()}")
    fields = ns.stdout.split("\0")
    changed: list[str] = []
    added_files: set[str] = set()
    for st, rel in zip(fields[0::2], fields[1::2]):
        if not rel or not rel.endswith(".lean") or st == "D":
            continue
        if (root / rel).is_file():
            changed.append(rel)
            if st == "A":
                added_files.add(rel)

    untracked = _git(
        root,
        "-c", "core.quotepath=false",
        "ls-files", "--others", "--exclude-standard", "-z", "--",
    )
    if untracked.returncode == 0:
        for rel in untracked.stdout.split("\0"):
            if rel and rel.endswith(".lean") and rel not in changed and (root / rel).is_file():
                changed.append(rel)
                added_files.add(rel)

    changed.sort()
    added_lines: dict[str, set[int]] = {}
    for rel in changed:
        if rel in added_files:
            continue
        udiff = _git(
            root,
            "-c", "core.quotepath=false",
            "diff", "--no-color", "--no-ext-diff", "--no-textconv", "--unified=0",
            base_sha, "--", rel,
        )
        if udiff.returncode != 0:
            continue
        added_lines[rel] = parse_unified_added_lines(udiff.stdout)

    return changed, added_files, added_lines


def _read_git_blob(root: Path, rev: str, rel: str) -> str | None:
    proc = _git(root, "show", f"{rev}:{rel}")
    if proc.returncode != 0:
        return None
    return proc.stdout.replace("\r\n", "\n").replace("\r", "\n")


def _offset_to_line(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


# --------------------------------------------------------------------------------------------
# Rule 1: Dead newly-added `@[local simp]` attributes


def _iter_attr_blocks(syntax_masked: str) -> list[tuple[int, int]]:
    """Find balanced `@[...]` attribute spans in comment/string-masked Lean text."""
    spans: list[tuple[int, int]] = []
    pos = 0
    n = len(syntax_masked)
    while pos < n:
        idx = syntax_masked.find("@[", pos)
        if idx < 0:
            break
        depth = 1
        j = idx + 2
        while j < n and depth > 0:
            ch = syntax_masked[j]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
            j += 1
        if depth == 0:
            spans.append((idx, j))
            pos = j
        else:
            pos = idx + 2
    return spans


def _strip_local_simp_from_attr_body(
    raw_body: str, masked_body: str
) -> tuple[bool, str | None]:
    """Strip `local simp` from inside `@[...]` using `masked_body` to ignore comments/strings.

    Returns `(changed, new_body)` where `new_body is None` means the entire `@[...]` block
    becomes empty and should be removed.
    """
    segments: list[tuple[int, int]] = []
    seg_start = 0
    depth = 0
    for idx, ch in enumerate(masked_body):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            segments.append((seg_start, idx))
            seg_start = idx + 1
    segments.append((seg_start, len(raw_body)))

    kept: list[str] = []
    changed = False
    for s, e in segments:
        masked_seg = masked_body[s:e].strip()
        raw_seg = raw_body[s:e].strip()
        if _LOCAL_SIMP_ENTRY_RE.match(masked_seg):
            changed = True
            continue
        if raw_seg:
            kept.append(raw_seg)
    if not changed:
        return False, raw_body
    if not kept:
        return True, None
    return True, ", ".join(kept)


def check_and_fix_dead_local_simp(
    rel: str,
    text: str,
    *,
    scope_lines: set[int] | None,
    apply_fix: bool,
) -> tuple[str, list[Finding]]:
    """Detect (and optionally remove) dead newly-added `@[local simp]` attributes."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    attr_spans = _iter_attr_blocks(syntax_masked)
    if not attr_spans:
        return text, []

    # Blank `@[...]` and `attribute [...]` blocks so sibling `@[local simp]` / `@[simp]` tags
    # never spoof a downstream `simp` tactic call.
    chars = list(syntax_masked)
    for s, e in attr_spans:
        for k in range(s, e):
            if chars[k] != "\n":
                chars[k] = " "
    tactic_masked = "".join(chars)
    tactic_masked = re.sub(
        r"\battribute\s+\[[^\[\]]*\]",
        lambda m: "".join("\n" if c == "\n" else " " for c in m.group(0)),
        tactic_masked,
    )

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for start, end in attr_spans:
        line_no = _offset_to_line(text, start)
        if scope_lines is not None and line_no not in scope_lines:
            continue
        raw_body = text[start + 2 : end - 1]
        masked_body = syntax_masked[start + 2 : end - 1]
        has_local_simp, new_body = _strip_local_simp_from_attr_body(raw_body, masked_body)
        if not has_local_simp:
            continue

        tail_masked = tactic_masked[end:]
        if _SIMP_CONSUMER_RE.search(tail_masked):
            continue

        if new_body is None:
            line_start = text.rfind("\n", 0, start) + 1
            line_end = text.find("\n", end)
            line_end_incl = len(text) if line_end < 0 else line_end + 1
            before_on_line = text[line_start:start]
            after_on_line = text[end : (len(text) if line_end < 0 else line_end)]
            if not before_on_line.strip() and not after_on_line.strip():
                edit_span = (line_start, line_end_incl, "")
            else:
                trim_end = end
                while trim_end < len(text) and text[trim_end] in " \t":
                    trim_end += 1
                edit_span = (start, trim_end, "")
            suggestion = "Remove unused `@[local simp]` attribute"
        else:
            replacement = f"@[{new_body}]"
            edit_span = (start, end, replacement)
            suggestion = f"Replace with `{replacement}`"

        edits.append(edit_span)
        findings.append(
            Finding(
                rule="dead-local-simp",
                severity="fixable",
                path=rel,
                line=line_no,
                message=(
                    "Newly added `@[local simp]` has no downstream `simp`-consuming tactic in "
                    "this file (`simp only` ignores `@[local simp]`)."
                ),
                suggestion=suggestion,
                fixed=apply_fix,
            )
        )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 2: Deprecated `dif_pos` / `dif_neg` / `if_pos` / `if_neg`


def _shadowed_cond_names(cmd_masked: str) -> set[str]:
    """Return any of `DEPRECATED_COND_MAP` names bound as a local/parameter/decl inside `cmd_masked`."""
    shadowed: set[str] = set()
    for tok in DEPRECATED_COND_MAP:
        if re.search(
            rf"(?:(?:^|[^\w'.!?])(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|"
            rf"instance|axiom|by_cases|have|haveI|let|letI|fun|intro|intros|rintro|obtain|"
            rf"cases|rcases|induction|generalize|rename_i)\s+{tok}(?![\w'!?])"
            rf"|(?<![\w'.!?«]){tok}[ \t]*:(?!=))",
            cmd_masked,
            re.S,
        ):
            shadowed.add(tok)
    return shadowed


def check_and_fix_deprecated_conds(
    rel: str,
    text: str,
    *,
    scope_lines: set[int] | None,
    apply_fix: bool,
) -> tuple[str, list[Finding]]:
    """Detect and replace deprecated `dif_pos`/`dif_neg`/`if_pos`/`if_neg` lemma references."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    cmd_offsets = command_starts(syntax_masked)
    cmd_ranges: list[tuple[int, int, set[str]]] = []
    for idx, start in enumerate(cmd_offsets):
        end = cmd_offsets[idx + 1] if idx + 1 < len(cmd_offsets) else len(syntax_masked)
        cmd_ranges.append((start, end, _shadowed_cond_names(syntax_masked[start:end])))

    def _is_shadowed_at(offset: int, tok: str) -> bool:
        for s, e, sh in cmd_ranges:
            if s <= offset < e:
                return tok in sh
        return False

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for match in _DEPRECATED_COND_RE.finditer(syntax_masked):
        start, end = match.span()
        tok = match.group(1)
        line_no = _offset_to_line(text, start)
        if scope_lines is not None and line_no not in scope_lines:
            continue
        # Skip field declarations (`if_pos : Nat`), record literals (`{ if_pos := 1 }`),
        # named arguments (`g (if_pos := 1)`), and typed local binders (`by_cases if_pos : P`).
        if _FIELD_OR_BINDER_AFTER_RE.match(syntax_masked[end : end + 16]):
            continue
        # Skip declaration headers (including multiline `theorem\n  if_pos`) and untyped binders.
        window_before = syntax_masked[max(0, start - 80) : start]
        if _BINDER_OR_DECL_BEFORE_RE.search(window_before):
            continue
        # Skip occurrences inside a command that shadows `tok` as a local binder/parameter.
        if _is_shadowed_at(start, tok):
            continue
        repl = DEPRECATED_COND_MAP[tok]
        edits.append((start, end, repl))
        findings.append(
            Finding(
                rule="deprecated-if-lemma",
                severity="fixable",
                path=rel,
                line=line_no,
                message=f"Deprecated conditional rewrite `{tok}` used; prefer `{repl}`.",
                suggestion=f"Replace `{tok}` with `{repl}`",
                fixed=apply_fix,
            )
        )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 3: Proof-only / unused `public import`s


def _scan_exported_symbols(mod_path: Path) -> tuple[set[str], set[str], bool]:
    """Return `(exported_tails, namespaces, is_conservative_or_side_effecting)` for a local module.

    Conservatively returns `is_conservative=True` when the module itself has any `public import`
    (preventing breakage of transitive re-exports like Mathlib notations or types) or exports
    instances, coercions, notations, macros, codecs, `deriving`, `alias`, `export`, or attributes.
    """
    try:
        text = mod_path.read_text(encoding="utf-8", errors="replace")
        _, syntax_masked = masks(text)
    except (OSError, ValueError):
        return set(), set(), True

    try:
        _, mod_imports = parse_header_spans_text(text)
    except AmbiguousHeader:
        return set(), set(), True
    if any(imp.is_public for _, imp in mod_imports):
        return set(), set(), True

    if _SIDE_EFFECT_EXPORT_RE.search(syntax_masked):
        return set(), set(), True

    tails: set[str] = set()
    namespaces: set[str] = set()
    in_struct_or_ind = False

    for line in syntax_masked.splitlines():
        nm = _NS_DECL_RE.match(line)
        if nm:
            for part in nm.group(1).split("."):
                if len(part) >= 2:
                    namespaces.add(part)
            in_struct_or_ind = False
            continue
        dm = _DECL_HEADER_RE.match(line)
        if dm:
            mods, kind, qname, name = dm.groups()
            in_struct_or_ind = kind in {"structure", "class", "inductive"} and "private" not in (mods or "")
            if "private" in (mods or ""):
                continue
            if kind in {
                "instance", "syntax", "macro", "elab", "notation",
                "infix", "prefix", "postfix", "irreducible_def",
            }:
                return set(), set(), True
            decl = qname or name
            if decl:
                tail = decl.rsplit(".", 1)[-1]
                if tail:
                    tails.add(tail)
            continue

        if in_struct_or_ind:
            if line and line[0] not in " \t":
                in_struct_or_ind = False
            else:
                # Capture inductive constructors (`| ctor ...`) and structure fields (`field : ...`).
                cm = re.match(r"^[ \t]*\|[ \t]+([A-Za-z_][\w'₀-₉⁰-⁹ₐ-ₜ!?]*)\b", line)
                if cm:
                    tails.add(cm.group(1))
                else:
                    fm = re.match(r"^[ \t]+([A-Za-z_][\w'₀-₉⁰-⁹ₐ-ₜ!?]*)[ \t]*(?:\(|:|:=)", line)
                    if fm and fm.group(1) not in {"where", "deriving", "extends"}:
                        tails.add(fm.group(1))

    return tails, namespaces, False


def _split_public_and_proof_surfaces(syntax_masked: str, header_end: int) -> tuple[str, str, bool]:
    """Split a masked Lean module body into `(public_signature_text, proof_and_private_text, has_decls)`.

    Uses `lean_source.command_starts` + `proof_lengths.signature_end` and a proper scope stack
    so multi-line `@[expose]`, nested `namespace ... end` inside `public section`, `public abbrev`,
    `public instance`, and default arguments (`(k : Nat := 0)`) are all handled faithfully.
    """
    body = syntax_masked[header_end:]
    starts = command_starts(body)
    if not starts:
        return body, "", False

    pub_parts: list[str] = []
    priv_parts: list[str] = []
    # Scope stack entries: (kind, is_public, is_exposed)
    scope_stack: list[tuple[str, bool, bool]] = []
    has_decls = False

    def _in_public_section() -> bool:
        return any(is_pub for _, is_pub, _ in scope_stack)

    def _in_exposed_section() -> bool:
        return any(is_exp for _, _, is_exp in scope_stack)

    for i, start in enumerate(starts):
        end = starts[i + 1] if i + 1 < len(starts) else len(body)
        cmd = body[start:end]
        stripped = cmd.lstrip()
        if not stripped:
            continue

        first_line = stripped.splitlines()[0]
        # Track nested `namespace` / `section` / `end` scopes accurately.
        if _NS_DECL_RE.match(first_line):
            scope_stack.append(("namespace", False, False))
            pub_parts.append(cmd)
            continue
        if _END_RE.match(first_line):
            if scope_stack:
                scope_stack.pop()
            pub_parts.append(cmd)
            continue

        # Multi-line `@[expose]\npublic section` or single-line `@[expose] public section`.
        sec_m = re.match(
            r"^(?:@\[[^\]]*\]\s*)*(?:(public|noncomputable)\s+)*section\b",
            stripped,
            re.S,
        )
        if sec_m:
            is_pub_sec = bool(re.search(r"\bpublic\s+section\b", stripped[: sec_m.end()]))
            is_exp_sec = bool(_EXPOSED_ATTR_RE.search(stripped[: sec_m.end()]))
            scope_stack.append(("section", is_pub_sec, is_pub_sec and is_exp_sec))
            pub_parts.append(cmd)
            continue

        # Match declaration header across optional multi-line `@[...]` attributes and modifiers.
        dm = re.match(
            r"^(?:@\[[^\]]*\]\s*)*"
            r"((?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*)"
            r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom|irreducible_def)\b",
            stripped,
            re.S,
        )
        if not dm:
            # `variable`, `open`, `universe`, `set_option`, notations, macros, codecs, etc.
            pub_parts.append(cmd)
            continue

        has_decls = True
        header_prefix = stripped[: dm.end()]
        mods = dm.group(1) or ""
        kind = dm.group(2)
        is_priv = "private" in mods
        is_pub = ("public" in mods or _in_public_section()) and not is_priv
        is_exposed = (
            _in_exposed_section()
            or bool(_EXPOSED_ATTR_RE.search(header_prefix))
            or kind in {"abbrev", "instance", "structure", "class", "inductive"}
        )

        if is_priv:
            priv_parts.append(cmd)
        elif is_pub and is_exposed:
            pub_parts.append(cmd)
        elif is_pub:
            sig_end_pos, _ = signature_end(cmd)
            if 0 < sig_end_pos < len(cmd):
                pub_parts.append(cmd[:sig_end_pos] + "\n")
                priv_parts.append(cmd[sig_end_pos:])
            else:
                pub_parts.append(cmd)
        else:
            priv_parts.append(cmd)

    return "".join(pub_parts), "".join(priv_parts), has_decls


def _ident_tokens(masked_text: str) -> set[str]:
    return set(re.findall(r"[A-Za-z_][\w'₀-₉⁰-⁹ₐ-ₜ!?]*", masked_text))


def check_and_fix_public_imports(
    root: Path,
    rel: str,
    text: str,
    *,
    scope_lines: set[int] | None,
    apply_fix: bool,
    remove_unused_imports: bool = False,
) -> tuple[str, list[Finding]]:
    """Detect proof-only or unused `public import`s in `module` files and safely downgrade/remove."""
    if rel in {"CslibFrontier.lean", "CslibFrontierTests.lean", "CslibFrontierResults.lean"}:
        return text, []
    try:
        has_module_kw, header_spans = parse_header_spans_text(text)
    except AmbiguousHeader:
        return text, []
    if not has_module_kw or not header_spans:
        return text, []

    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    # Compute exact end of the import header block (end of the last import line).
    last_start = header_spans[-1][0]
    last_nl = text.find("\n", last_start)
    header_end = len(text) if last_nl < 0 else last_nl + 1

    pub_surface, priv_surface, has_decls = _split_public_and_proof_surfaces(
        syntax_masked, header_end
    )
    if not has_decls:
        # Pure barrel / re-export module — every `public import` is intentional.
        return text, []

    pub_tokens = _ident_tokens(pub_surface)
    priv_tokens = _ident_tokens(priv_surface)

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for idx, (imp_start, imp) in enumerate(header_spans):
        if not imp.is_public or imp.is_meta or imp.is_all:
            continue
        line_no = _offset_to_line(text, imp_start)
        if scope_lines is not None and line_no not in scope_lines:
            continue
        mod = imp.module
        if not mod.startswith("CslibFrontier."):
            continue
        if _CONSERVATIVE_IMPORT_RE.search(mod):
            continue
        mod_file = root / (mod.replace(".", "/") + ".lean")
        if not mod_file.is_file():
            continue
        tails, namespaces, is_conservative = _scan_exported_symbols(mod_file)
        if is_conservative or not tails:
            continue

        mod_leaf = mod.rsplit(".", 1)[-1]
        symbols = tails | namespaces | {mod_leaf}
        if pub_tokens & symbols:
            continue

        used_in_proof = bool(priv_tokens & symbols)
        line_start = text.rfind("\n", 0, imp_start) + 1
        span_limit = header_spans[idx + 1][0] if idx + 1 < len(header_spans) else header_end
        line_end = text.find("\n", imp_start)
        line_end_incl = min(span_limit, len(text) if line_end < 0 else line_end + 1)
        orig_line = text[line_start:line_end_incl]
        # Guard against multi-line `public\nimport` edge case: only rewrite clean single-line form.
        if not re.match(r"^[ \t]*public[ \t]+import[ \t]+", orig_line):
            continue

        if used_in_proof:
            new_line = re.sub(r"^([ \t]*)public[ \t]+import\b", r"\1import", orig_line, count=1)
            edits.append((line_start, line_end_incl, new_line))
            findings.append(
                Finding(
                    rule="proof-only-public-import",
                    severity="fixable",
                    path=rel,
                    line=line_no,
                    message=(
                        f"`public import {mod}` is used only in proof/private bodies, "
                        "not in public signatures."
                    ),
                    suggestion=f"Downgrade to `import {mod}`",
                    fixed=apply_fix,
                )
            )
        else:
            if remove_unused_imports:
                edits.append((line_start, line_end_incl, ""))
                suggestion = f"Remove unused `public import {mod}`"
            else:
                new_line = re.sub(r"^([ \t]*)public[ \t]+import\b", r"\1import", orig_line, count=1)
                edits.append((line_start, line_end_incl, new_line))
                suggestion = (
                    f"Downgrade to `import {mod}` (or pass `--remove-unused-imports` to delete)"
                )
            findings.append(
                Finding(
                    rule="unused-public-import",
                    severity="fixable",
                    path=rel,
                    line=line_no,
                    message=(
                        f"`public import {mod}` has no referenced declarations in this file "
                        "(neither public signatures nor proof bodies)."
                    ),
                    suggestion=suggestion,
                    fixed=apply_fix,
                )
            )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 4: PR title regex check & repair suggestion


def suggest_pr_title_fix(title: str) -> str:
    """Synthesize a minimal valid conventional PR title guaranteed to match `PR_TITLE_RE`."""
    cleaned = " ".join(title.strip().split()).rstrip(". ")
    if not cleaned:
        return "chore(scope): describe change"

    m = re.match(r"^([A-Za-z]+)(\([^)]*\))?!?[\s]*:[\s]*(.*)$", cleaned)
    if m:
        kind = m.group(1).lower()
        scope = m.group(2) or ""
        desc = m.group(3).strip().rstrip(". ")
        alias = {
            "docs": "doc",
            "feature": "feat",
            "bugfix": "fix",
            "tests": "test",
            "cleanup": "refactor",
            "build": "chore",
        }
        kind = alias.get(kind, kind)
        if kind not in VALID_PR_TYPES:
            kind = "feat"
        if scope == "()":
            scope = ""
        if len(desc) < 2:
            desc = f"update {desc}" if desc else "update implementation"
        candidate = f"{kind}{scope}: {desc}"
    else:
        desc = cleaned if len(cleaned) >= 2 else f"update {cleaned}"
        candidate = f"feat: {desc}"

    if not PR_TITLE_RE.match(candidate):
        return "chore(scope): describe change"
    return candidate


def check_pr_title(title: str | None) -> list[Finding]:
    """Validate `--title` against `.github/workflows/pr-title.yml`."""
    if title is None:
        return []
    if PR_TITLE_RE.match(title):
        return []
    reasons: list[str] = []
    if title.endswith("."):
        reasons.append("trailing period is disallowed")
    if ":" not in title:
        reasons.append("missing `<type>(<scope>): <summary>` prefix")
    elif not re.match(r"^(?:feat|fix|doc|style|refactor|test|chore|perf|ci)(?:\([^)]+\))?:", title):
        reasons.append(f"prefix must start with one of {', '.join(VALID_PR_TYPES)}")
    elif re.search(r":(?:[^ ]|  )", title):
        reasons.append("use exactly one space after `:`")
    reason_str = "; ".join(reasons) if reasons else "does not match pr-title.yml regex"
    suggested = suggest_pr_title_fix(title)
    return [
        Finding(
            rule="pr-title-format",
            severity="error",
            path="<PR title>",
            line=1,
            message=f"PR title {title!r} fails `pr-title.yml` check ({reason_str}).",
            suggestion=f"Use `{suggested}`",
            fixed=False,
        )
    ]


# --------------------------------------------------------------------------------------------
# Rule 5: `## Main results` preservation & PR body checks


def _extract_main_results_bullets(text: str) -> tuple[bool, list[tuple[int, str]]]:
    """Extract `(has_section, [(line_1based, ident), ...])` from a module's `/-! ... -/` docstring.

    Only parses colon-headed bullet heads (`* `foo`: ...`), matching `check_changed_files.py`.
    """
    docs = extract_docstrings(text)
    for start, raw_doc in docs:
        if start < 3 or not text.startswith("/-!", start - 3):
            continue
        hm = _MAIN_RESULTS_HEADING_RE.search(raw_doc)
        if not hm:
            continue
        after = raw_doc[hm.end() :]
        nxt = _NEXT_H2_RE.search(after)
        section = after[: nxt.start()] if nxt else after
        base_line = _offset_to_line(text, start + hm.end())
        idents: list[tuple[int, str]] = []
        for idx, line in enumerate(section.splitlines()):
            bm = _COLON_BULLET_RE.match(line)
            if not bm:
                continue
            head = bm.group(1)
            for im in _BACKTICK_IDENT_RE.finditer(head):
                ident = im.group(1)
                if len(ident) >= 2:
                    idents.append((base_line + idx, ident))
        return True, idents
    return False, []


def _declared_names_in_file(text: str) -> tuple[set[str], bool]:
    """Collect declared full and tail names in a Lean source file, plus `has_macro_gen`."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return set(), True
    has_macro_gen = bool(_MACRO_GENERATED_FILE_RE.search(syntax_masked))
    names: set[str] = set()
    # Stack of `(kind, ns_name_or_none)` so `section ... end` never corrupts enclosing `namespace`.
    scope_stack: list[tuple[str, str | None]] = []
    for line in syntax_masked.splitlines():
        nm = _NS_DECL_RE.match(line)
        if nm:
            scope_stack.append(("namespace", nm.group(1)))
            continue
        sm = _SECTION_OPEN_RE.match(line)
        if sm:
            scope_stack.append(("section", sm.group(2)))
            continue
        em = _END_RE.match(line)
        if em and scope_stack:
            scope_stack.pop()
            continue
        dm = _DECL_HEADER_RE.match(line)
        if not dm:
            continue
        decl = dm.group(3) or dm.group(4)
        if not decl:
            continue
        names.add(decl)
        names.add(decl.rsplit(".", 1)[-1])
        ns_parts = [ns for kind, ns in scope_stack if kind == "namespace" and ns]
        if ns_parts:
            names.add(".".join([*ns_parts, decl]))
    return names, has_macro_gen


def check_main_results_preservation(
    root: Path,
    rel: str,
    text: str,
    *,
    base_sha: str | None,
) -> list[Finding]:
    """Ensure modified library files preserve `## Main results` and keep bullet heads valid."""
    if not rel.startswith("CslibFrontier/"):
        return []
    findings: list[Finding] = []
    cur_has, cur_idents = _extract_main_results_bullets(text)

    if base_sha is not None:
        old_text = _read_git_blob(root, base_sha, rel)
        if old_text is not None:
            old_has, old_idents = _extract_main_results_bullets(old_text)
            if old_has and not cur_has:
                findings.append(
                    Finding(
                        rule="main-results-dropped",
                        severity="error",
                        path=rel,
                        line=1,
                        message=(
                            "Existing `## Main results` module docstring section was removed "
                            "compared to base."
                        ),
                        suggestion="Restore the `## Main results` section listing key public theorems.",
                    )
                )
            elif old_has and old_idents and not cur_idents:
                findings.append(
                    Finding(
                        rule="main-results-emptied",
                        severity="warning",
                        path=rel,
                        line=1,
                        message="Existing `## Main results` section now lists zero backquoted declarations.",
                        suggestion="Keep the key public declarations documented under `## Main results`.",
                    )
                )

    if cur_has and cur_idents:
        declared, has_macro_gen = _declared_names_in_file(text)
        # Barrel/umbrella re-export modules (zero local declarations) and macro-generated files
        # (`@[to_additive]`, `enc_structure`, etc.) validly document re-exported/generated names.
        if declared and not has_macro_gen:
            # Also collect tails from direct `public import CslibFrontier.*` submodules so
            # umbrella/re-exporting modules documenting imported results aren't falsely flagged.
            reexported_tails: set[str] = set()
            try:
                _, hdr_spans = parse_header_spans_text(text)
                for _, imp in hdr_spans:
                    if imp.is_public and imp.module.startswith("CslibFrontier."):
                        sub = root / (imp.module.replace(".", "/") + ".lean")
                        if sub.is_file():
                            sub_names, _ = _declared_names_in_file(
                                sub.read_text(encoding="utf-8", errors="replace")
                            )
                            reexported_tails.update(sub_names)
            except (AmbiguousHeader, OSError):
                pass
            known = declared | reexported_tails
            for line_no, ident in cur_idents:
                tail = ident.rsplit(".", 1)[-1]
                # Skip Lean auto-generated anonymous instance names (`instFoo`).
                if tail.startswith("inst") and len(tail) > 4 and tail[4].isupper():
                    continue
                if ident not in known and tail not in known:
                    findings.append(
                        Finding(
                            rule="main-results-missing-decl",
                            severity="warning",
                            path=rel,
                            line=line_no,
                            message=(
                                f"`## Main results` bullet references `{ident}`, which is not declared "
                                "in this module."
                            ),
                            suggestion=(
                                f"Update or remove `{ident}` in `## Main results` so it matches a "
                                "declared theorem/definition."
                            ),
                        )
                    )
    return findings


def check_pr_body(body_text: str | None, *, touches_library: bool) -> list[Finding]:
    """Check PR description for required sections (`## AI assistance`, validation, main results)."""
    if body_text is None:
        return []
    findings: list[Finding] = []
    if not re.search(r"(?m)^##\s+AI assistance\b", body_text):
        findings.append(
            Finding(
                rule="pr-body-ai-assistance",
                severity="warning",
                path="<PR body>",
                line=1,
                message="PR body is missing a `## AI assistance` section.",
                suggestion="Add `## AI assistance` describing any tools/models used (or `None`).",
            )
        )
    if touches_library and not re.search(
        r"(?mi)^(?:##\s+(?:Main results|Summary|Validation)|Quality pass:)", body_text
    ):
        findings.append(
            Finding(
                rule="pr-body-summary",
                severity="warning",
                path="<PR body>",
                line=1,
                message="Library PR body is missing a `## Main results` / `## Summary` or `Quality pass:` block.",
                suggestion="Add `## Main results` and `## Validation` sections summarizing proved theorems and checks run.",
            )
        )
    return findings


# --------------------------------------------------------------------------------------------
# Orchestration & CLI


def coach_files(
    root: Path,
    files: Iterable[str],
    *,
    base_sha: str | None = None,
    new_files: set[str] | None = None,
    added_lines: dict[str, set[int]] | None = None,
    apply_fix: bool = False,
    whole_file: bool = False,
    remove_unused_imports: bool = False,
    title: str | None = None,
    body_text: str | None = None,
    base_label: str = "origin/main",
) -> CoachReport:
    """Run all coach checks (and safe fixes when `apply_fix=True`) on `files`."""
    file_list = sorted(dict.fromkeys(files))
    new_files = new_files or set()
    added_lines = added_lines or {}
    report = CoachReport(
        mode="fix" if apply_fix else "check",
        base=base_label,
        files_scanned=file_list,
    )

    report.findings.extend(check_pr_title(title))
    touches_library = any(f.startswith("CslibFrontier/") for f in file_list)
    report.findings.extend(check_pr_body(body_text, touches_library=touches_library))

    for rel in file_list:
        path = root / rel
        if not path.is_file():
            continue
        orig = path.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n")
        cur = orig

        if whole_file or rel in new_files or rel not in added_lines:
            scope_lines: set[int] | None = None
        else:
            scope_lines = added_lines[rel]

        # Run line-count-preserving deprecated conditional rewrite first, then public import check
        # (both preserve line numbers of downstream declarations unless deleting unused imports),
        # then dead `@[local simp]` removal last so `scope_lines` stays exact across rules.
        cur, f_cond = check_and_fix_deprecated_conds(
            rel, cur, scope_lines=scope_lines, apply_fix=apply_fix
        )
        report.findings.extend(f_cond)

        cur, f_imp = check_and_fix_public_imports(
            root,
            rel,
            cur,
            scope_lines=scope_lines,
            apply_fix=apply_fix,
            remove_unused_imports=remove_unused_imports,
        )
        report.findings.extend(f_imp)

        # If `--remove-unused-imports` deleted lines above, recompute exact shift for `scope_lines`.
        simp_scope = scope_lines
        if apply_fix and remove_unused_imports and scope_lines is not None:
            deleted_lines = sorted(
                f.line for f in f_imp if f.fixed and f.rule == "unused-public-import"
            )
            if deleted_lines:
                simp_scope = {
                    ln - sum(1 for d in deleted_lines if d < ln) for ln in scope_lines
                }

        cur, f_simp = check_and_fix_dead_local_simp(
            rel, cur, scope_lines=simp_scope, apply_fix=apply_fix
        )
        report.findings.extend(f_simp)

        report.findings.extend(
            check_main_results_preservation(root, rel, cur, base_sha=base_sha)
        )

        # Generate unified diff preview (even in `--check` mode by computing dry-run preview!).
        preview_text = cur
        if not apply_fix and any(f.severity == "fixable" and f.path == rel for f in report.findings):
            sim = orig
            sim, _ = check_and_fix_deprecated_conds(
                rel, sim, scope_lines=scope_lines, apply_fix=True
            )
            sim, f_sim_imp = check_and_fix_public_imports(
                root,
                rel,
                sim,
                scope_lines=scope_lines,
                apply_fix=True,
                remove_unused_imports=remove_unused_imports,
            )
            sim_scope = scope_lines
            if remove_unused_imports and scope_lines is not None:
                del_lns = sorted(
                    f.line for f in f_sim_imp if f.fixed and f.rule == "unused-public-import"
                )
                if del_lns:
                    sim_scope = {ln - sum(1 for d in del_lns if d < ln) for ln in scope_lines}
            sim, _ = check_and_fix_dead_local_simp(
                rel, sim, scope_lines=sim_scope, apply_fix=True
            )
            preview_text = sim

        if preview_text != orig:
            diff_str = "".join(
                difflib.unified_diff(
                    orig.splitlines(keepends=True),
                    preview_text.splitlines(keepends=True),
                    fromfile=f"a/{rel}",
                    tofile=f"b/{rel}",
                )
            )
            if diff_str:
                report.diffs[rel] = diff_str

        if apply_fix and cur != orig:
            path.write_text(cur, encoding="utf-8")

    return report


def run_preflight_companion(
    root: Path,
    *,
    base: str,
    title: str | None,
    body_file: Path | None,
) -> tuple[int, str]:
    """Invoke sibling `scripts/pr_preflight.py` when requested via `--run-preflight`."""
    script = root / "scripts/pr_preflight.py"
    if not script.is_file():
        return 2, "scripts/pr_preflight.py not found"
    cmd = [sys.executable, "-B", str(script), "--root", str(root), "--base", base]
    if title is not None:
        cmd.extend(["--title", title])
    if body_file is not None:
        cmd.extend(["--body-file", str(body_file)])
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=180,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return 2, f"pr_preflight execution failed: {exc}"
    out = (proc.stdout or proc.stderr or "").strip()
    return proc.returncode, out


def render_markdown(report: CoachReport, *, show_diff: bool = False) -> str:
    lines = [
        f"## PR Coach ({report.mode})",
        "",
        f"- **Base:** `{report.base}`",
        f"- **Lean files scanned:** {len(report.files_scanned)}",
        f"- **Findings:** {len(report.findings)} total "
        f"({report.fixed_count} fixed, {report.remaining_count} remaining)",
        "",
    ]
    if report.findings:
        lines.append("| Rule | Status | Location | Detail | Minimal fix |")
        lines.append("|---|---|---|---|---|")
        for f in report.findings:
            status = "FIXED" if f.fixed else f.severity.upper()
            loc = f"`{f.path}:{f.line}`" if f.path not in {"<PR title>", "<PR body>"} else f"`{f.path}`"
            lines.append(
                f"| `{f.rule}` | {status} | {loc} | {f.message} | {f.suggestion} |"
            )
        lines.append("")
    else:
        lines.append("No coach defects found.")
        lines.append("")

    if show_diff and report.diffs:
        lines.append("### Proposed / applied diff")
        lines.append("")
        for rel, diff_str in sorted(report.diffs.items()):
            lines.append(f"```diff\n{diff_str.rstrip()}\n```")
            lines.append("")

    if report.preflight_exit is not None:
        lines.append(f"### Companion `pr_preflight.py` (exit {report.preflight_exit})")
        lines.append("")
        if report.preflight_summary:
            lines.append(report.preflight_summary)
            lines.append("")

    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="dry-run check mode without modifying files (default)",
    )
    mode.add_argument(
        "--fix",
        action="store_true",
        help="apply safe deterministic rewrites in-place",
    )
    ap.add_argument(
        "--base",
        default="origin/main",
        help="git base ref for diff discovery (default: origin/main)",
    )
    ap.add_argument(
        "--files",
        nargs="+",
        default=None,
        help="explicit Lean file paths (relative to --root) instead of git diff discovery",
    )
    ap.add_argument(
        "--whole-file",
        action="store_true",
        help="check whole changed files rather than restricting line-level rules to added diff hunks",
    )
    ap.add_argument(
        "--remove-unused-imports",
        action="store_true",
        help="with --fix, delete completely unused local `public import` lines instead of downgrading",
    )
    ap.add_argument("--title", default=None, help="PR title to validate against pr-title.yml")
    ap.add_argument("--body-file", type=Path, default=None, help="PR description file to validate")
    ap.add_argument(
        "--run-preflight",
        action="store_true",
        help="also invoke scripts/pr_preflight.py after coach checks/fixes",
    )
    ap.add_argument("--diff", action="store_true", help="include unified diff preview in output")
    fmt = ap.add_mutually_exclusive_group()
    fmt.add_argument("--markdown", action="store_true", help="Markdown output (default)")
    fmt.add_argument("--json", action="store_true", help="JSON output")
    ap.add_argument("--root", type=Path, default=ROOT, help="repository root directory")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    root = args.root.resolve()
    apply_fix = bool(args.fix)

    try:
        body_text: str | None = None
        if args.body_file is not None:
            try:
                body_text = args.body_file.read_text(encoding="utf-8")
            except OSError as exc:
                raise CoachError(f"cannot read --body-file {args.body_file}: {exc}") from exc

        base_sha: str | None = None
        new_files: set[str] = set()
        added_lines: dict[str, set[int]] = {}
        if args.files is not None:
            files = []
            for raw in args.files:
                p = Path(raw)
                if p.is_absolute():
                    try:
                        rel = p.resolve().relative_to(root).as_posix()
                    except ValueError as exc:
                        raise CoachError(
                            f"--files path {raw!r} is outside --root {root}"
                        ) from exc
                else:
                    rel = p.as_posix()
                files.append(rel)
            whole_file = True
        else:
            base_sha = _resolve_merge_base(root, args.base)
            files, new_files, added_lines = _changed_lean_files(root, base_sha)
            whole_file = bool(args.whole_file)

        report = coach_files(
            root,
            files,
            base_sha=base_sha,
            new_files=new_files,
            added_lines=added_lines,
            apply_fix=apply_fix,
            whole_file=whole_file,
            remove_unused_imports=args.remove_unused_imports,
            title=args.title,
            body_text=body_text,
            base_label=args.base,
        )

        if args.run_preflight:
            pf_rc, pf_out = run_preflight_companion(
                root, base=args.base, title=args.title, body_file=args.body_file
            )
            report.preflight_exit = pf_rc
            report.preflight_summary = pf_out

        if args.json:
            payload = {
                "schema_version": report.schema_version,
                "mode": report.mode,
                "base": report.base,
                "files_scanned": report.files_scanned,
                "fixed_count": report.fixed_count,
                "remaining_count": report.remaining_count,
                "findings": [asdict(f) for f in report.findings],
                "diffs": report.diffs if args.diff else {},
                "preflight_exit": report.preflight_exit,
            }
            sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
        else:
            sys.stdout.write(render_markdown(report, show_diff=args.diff))

        if report.remaining_count > 0:
            return 1
        if report.preflight_exit is not None and report.preflight_exit != 0:
            return 1
        return 0
    except CoachError as exc:
        print(f"pr_coach: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
