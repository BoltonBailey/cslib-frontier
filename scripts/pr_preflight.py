#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fast pre-push preflight gate catching common mechanical `REQUEST_CHANGES` traps.

Usage:
  python3 scripts/pr_preflight.py [--base origin/main] [--title "feat(Area): ..."] \\
      [--body-file pr_body.md] [--jobs 4] [--require-noreply] [--strict] \\
      [--with-lean] [--json]

Run BEFORE `git push` / `gh pr create` to verify:
1. Branch sanity & title/body-vs-diff coherence: non-empty diff since `--base`, clean working
   tree advisory, CI conventional-title syntax (`pr-title.yml`), and verification that the
   scope/files/symbols advertised in `--title` and `--body-file` are touched by the diff
   (catching mis-pushed branches immediately).
2. `Quality pass:` (`Q1`–`Q5`) completeness on library PRs via `scripts/check_quality_pass.py`
   (covering uncommitted and untracked working-tree library files as well as committed diffs),
   plus advisory PR-body declaration name validation via `scripts/check_pr_names.py` when
   `--body-file` is passed and `.lake/packages` is present (promoted to `FAIL` under `--strict`).
3. Scope coherence & stacked-chain limits: flags unrelated top-level `CslibFrontier/` areas
   with no direct cross-area `CslibFrontier.<Area>` import from any changed file, prints a
   non-blocking note when a PR mixes `CslibFrontier/` library edits with
   `CslibFrontierResults/Entries/` registry files, validates `Depends-on:` syntax
   (`scripts/queue_depends.py`), and enforces the `--stack-depth` cap (`<= 3` open layers per
   `policy/review.md#stacked-chains`).
4. Parallel chained fast repository checks (`check_hygiene.py`, `check_root_namespaces.py`,
   `check_changed_files.py --source-only`, `check_encoding_readability.py`,
   `check_foundations_layering.py`, `check_hub_impact.py`, `proof_lengths.py` with explicit
   `>100L` standalone and single-use `private` split-chain highlights,
   `results_registry.py --from-source`, `check_bib_sources.py --check`, and
   `check_operator_manual.py` when `manual/` files change). With `--with-lean`, also runs
   `proof_copies.py` plus freshness-gated compiled checks (`parallel_defs.py` for definitions and
   `--theorems`, and all four `frontier_lint.py` modes: `tactics`, `dead-code`,
   `dead-code --pure-imports`, `projections`), skipping cleanly whenever `.lake` outputs or
   `.lake/build/bin/frontier_lint` are absent or stale.
5. Author/committer identity hygiene and zero leftover merge conflict markers or
   comment/string-masked forbidden Lean constructs (`sorry`, `native_decide`, custom `axiom`,
   `opaque` in `CslibFrontier/`, and forbidden `TimeM` tokens, reusing `scripts/check_hygiene.py`,
   `scripts/check_timem.py`, and `lean_source.masks`).
6. Fast source-only Lean surface & meta-directory guards (`lean-surface-hygiene`,
   `meta-dir-guard`, and `markdown-local-links`): catches pure proof-tactic `public import`s and
   undocumented `import all`, dropped public `@[simp]`/`@[scoped grind]`/`@[fun_prop]` attributes
   or public-to-`private` downgrades on modified declarations, stripped `/-! ... -/` /
   `## Main results` module docstrings, tactic-mode `def ... := by` bodies, unexercised newly
   added `@[scoped grind]` / `scoped grind_pattern` tags with zero `grind` callers in changed
   files, `#13224` net-positive meta-directory diffs requiring maintainer sign-off, and broken
   relative links in changed non-`manual/` Markdown files.

Scope & limitations:
- This preflight complements — and never replaces — `lake build`, `lake lint`, `scripts/check.sh`,
  or full CI (`scripts/full_check.py`).
- Default mode is fast and source-only; pass `--with-lean` after building changed modules to
  include freshness-gated compiled checks (`frontier_lint.py` and `parallel_defs.py`) plus
  `proof_copies.py` in one report, and `--strict` to fail on any advisory `WARN`.
  CI `source-checks` also runs `check_timem.py`, `check_hardness_assumptions.py`,
  `check_reduction_witnesses.py`, `check_docs.py`, and whole-repo `check_hygiene.py`.
- `--root` executes scripts under `<root>/scripts/`; point `--root` only at trusted checkouts.

Exit codes: 0 when no check fails (and no check warns under `--strict`), 1 when any check fails
(including non-zero exit or timeout of an advisory checker, or any `WARN` under `--strict`), 2 on
usage/git/operational error.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import tempfile
import time
from typing import Any
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import check_hub_impact as chi  # noqa: E402
import check_hygiene as ch  # noqa: E402
import check_pr_names as cpn  # noqa: E402
import check_quality_pass as cqp  # noqa: E402
import check_timem as ct  # noqa: E402
import full_check as fc  # noqa: E402
from lean_source import (  # noqa: E402
    NAME as LEAN_NAME_RE,
    PREFIX_CMD as LEAN_PREFIX_CMD_RE,
    command_starts,
    comment_spans,
    find_top_level_in,
    masks,
    split_scope_name,
)
import proof_lengths as pl  # noqa: E402
import queue_depends as qd  # noqa: E402
import sources_format as sf  # noqa: E402

try:
    from ci.select_checks import is_bib_path, is_subtree_agents_md  # noqa: E402
    from ci.select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402
except ModuleNotFoundError:
    from scripts.ci.select_checks import is_bib_path, is_subtree_agents_md  # noqa: E402
    from scripts.ci.select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402

SCHEMA_VERSION = 1
DEFAULT_MAX_STACK_DEPTH = 3
LARGE_FILE_COUNT_WARN = 30
LARGE_LEAN_ADD_LINES_WARN = 3000
MAX_UNSQUASHED_COMMITS_WARN = 20
PROOF_HIGHLIGHT_THRESHOLD = 100
GIT_TIMEOUT_S = 60
REPO_CHECK_TIMEOUT_S = 120

PREFLIGHT_DISCLAIMER = (
    "Source-only preflight complements (never replaces) `lake build`, `lake lint`, "
    "`scripts/check.sh`, and full CI."
)
PREFLIGHT_WITH_LEAN_DISCLAIMER = (
    "Local preflight (including freshness-gated compiled checks) complements "
    "(never replaces) `lake build`, `lake lint`, `scripts/check.sh`, and full CI."
)

# Generic conventional-commit scopes that do not name a specific directory or Lean module path.
GENERIC_SCOPES = frozenset({
    "all", "build", "chore", "ci", "deps", "bump", "doc", "docs", "infra",
    "lib", "library", "meta", "misc", "policy", "refactor", "repo", "style",
    "test", "tests", "workflow", "workflows",
})

# Short directory aliases commonly used as conventional scopes.
SCOPE_PATH_ALIASES: dict[str, tuple[str, ...]] = {
    "scripts": ("scripts/",),
    "manual": ("manual/",),
    "tools": ("tools/",),
    "guide": ("guide/",),
    "results": ("CslibFrontierResults/", "results/"),
    "registry": ("CslibFrontierResults/",),
    "docbuild": ("docbuild/",),
}

# Policy, documentation, and config filenames commonly cited as context in PR prose;
# never treated as expected diff targets unless changed, and never scored as missing symbols.
BOILERPLATE_DOC_AND_CONFIG_FILES = frozenset({
    "AGENTS.md", "CONTRIBUTING.md", "README.md", "ROADMAP.md",
    "review.md", "taste.md", "statements.md", "workflow.md", "build-and-files.md",
    "pull_request_template.md", "lakefile.toml", "lake-manifest.json", "nolints.json",
    "Axioms.lean",
})

# Validation scripts commonly cited in PR prose; excluded from expected diff targets on
# non-script PRs.
BOILERPLATE_SCRIPT_FILES = frozenset({
    "check_hygiene.py", "check_root_namespaces.py", "check_changed_files.py",
    "check_encoding_readability.py", "check_foundations_layering.py",
    "check_hub_impact.py", "check_bib_sources.py", "check_operator_manual.py",
    "check_quality_pass.py", "check_docs.py", "check_restack.py",
    "check_reduction_witnesses.py", "check_security_premises.py",
    "check_hardness_assumptions.py", "check_pr_names.py", "proof_lengths.py",
    "results_registry.py", "parallel_defs.py", "proof_copies.py", "frontier_lint.py",
    "queue_pr.py", "quick_check.py", "full_check.py", "check.sh",
})

# Universal core types, standard axioms, and package roots that routinely appear in PR prose
# without appearing verbatim inside a `-U0` diff hunk.
_AMBIENT_DIFF_IGNORE = frozenset({
    "propext", "Classical.choice", "Quot.sound", "sorryAx",
    "Nat", "Int", "Rat", "Real", "NNReal", "ENNReal", "Bool", "Char", "String",
    "Unit", "True", "False", "List", "Array", "Option", "Fin", "Set", "Finset",
    "Fintype", "PMF", "ProbComp", "OracleComp", "Subtype", "Sigma", "Prod", "Sum",
    "Equiv", "Function", "Decidable", "DecidableEq", "Inhabited", "Nonempty",
    "Path", "Json", "Expr", "Name", "Level", "ModuleData", "ConstantInfo",
    "CslibFrontier", "CslibFrontierTests", "CslibFrontierResults",
    "Cslib", "Mathlib", "Batteries", "Std", "Init", "Lean",
})

# Exact CI PR-title regex (`.github/workflows/pr-title.yml` & `lean_action_ci.yml`).
CI_TITLE_RE = re.compile(
    r"^(?P<type>feat|fix|doc|style|refactor|test|chore|perf|ci)"
    r"(?:\((?P<scope>[^)]+)\))?: (?P<subject>[^ ].*[^.])$"
)
# Loose conventional-commit parser used to still inspect scope when CI format fails.
CONVENTIONAL_TITLE_RE = re.compile(
    r"^(?P<type>[a-zA-Z]+)(?:\((?P<scope>[^)]+)\))?!?:\s*(?P<subject>.+)$"
)
_FILE_SUFFIX_ALT = "|".join(sorted(cpn.FILE_SUFFIXES))
REPO_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_./-])"
    r"((?:CslibFrontier(?:Tests|Results)?|scripts|manual|tools|guide|docbuild|"
    r"policy|roadmap|results|\.github)/"
    rf"[A-Za-z0-9_./-]+\.(?:{_FILE_SUFFIX_ALT}))"
    r"(?![A-Za-z0-9_/-])",
    re.I,
)
_ANY_BASENAME_FILE_RE = re.compile(
    rf"^[A-Za-z0-9_.-]+\.(?P<ext>{_FILE_SUFFIX_ALT})$", re.I
)
_TRACKED_BASENAME_SUFFIXES = frozenset({"lean", "py", "sh", "bib"})

_ATX_HEADING_RE = re.compile(r"^(#{1,6})\s+(.*)$")
BOILERPLATE_HEADING_RE = re.compile(
    r"^(?:Validation|AI assistance|Limitations|Testing|Checklist)\b",
    re.I,
)
QUALITY_PASS_HEADING_RE = re.compile(
    r"^(?:#{1,6}\s+)?(?:\*\*|`)?Quality\s+pass(?:\s*\([^)]*\))?(?:\*\*|`)?:?(?:\*\*|`)?\s*$",
    re.I,
)

EMAIL_RE = re.compile(r"^[^@\s<>]+@[^@\s<>]+\.[^@\s<>]+$")
_DISALLOWED_EXACT_OR_SUB_DOMAINS = (
    "localhost",
    "example.com",
    "example.org",
    "example.net",
)
_DISALLOWED_TLDS = frozenset({"local", "localdomain", "internal", "invalid", "localhost"})
_DISALLOWED_LABELS = frozenset({"corp", "localhost"})
_GITHUB_NOREPLY_DOMAIN = "users.noreply.github.com"
_GITHUB_WEBFLOW_EMAIL = "noreply@github.com"

CONFLICT_OPEN_RE = re.compile(r"^<{7}(?: |$)")
CONFLICT_CLOSE_RE = re.compile(r"^>{7}(?: |$)")
CONFLICT_BASE_RE = re.compile(r"^\|{7}(?: |$)")
CONFLICT_MID_RE = re.compile(r"^={7}$")

_HUNK_HEADER_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
_ZERO_LONG_PROOFS_RE = re.compile(r"(?m)^0 added or lengthened proofs over\b")
_LONG_PROOF_BULLET_RE = re.compile(r"^- (\d+) lines: `([^`]+)` \(([^)]+)\)")
_PRIVATE_SPLIT_BULLET_RE = re.compile(
    r"^- (\d+) lines \((\d+) combined with ([^)]+)\): `([^`]+)` \(([^)]+)\)"
)
_HUB_IMPACT_HIT_RE = re.compile(r"(?m)^(?:hub-impact|heavy-leaf-import):")
_HUB_IMPACT_CLEAN_RE = re.compile(r"(?m)^no modified library modules exceed\b")
_PROOF_LENGTHS_EXTRA_NOTICES = (
    "compression-pass target",
    "long unnamed example",
    "semicolon-packing notice",
    "single-use private proof-split",
    "per-file proof-body summary",
)
_ADVISORY_SKIP_LINE_RE = re.compile(
    r"(?mi)^(?:(?:repeated-proof-block|parallel-definition|duplicate-statement|"
    r"tactic adoption and hygiene)\s+notice|unused private and pure-lemma imports)\s+skipped:"
)
_PR_NAMES_ALL_OK_RE = re.compile(r"(?m)^all \d+ backticked names\b.*declared\b")

# Canonical pure proof/deriving tactic modules matching `scripts/FrontierLint.lean`
# (`mathlibPureTactics`, `cslibPureTactics`, `cslibTacticInitCompanion`). Importing these with
# `public import` outside `CslibFrontier/Tactic/` leaks proof-only tactics into the public API.
MATHLIB_PURE_TACTICS = frozenset(
    f"Mathlib.Tactic.{name}"
    for name in (
        "Abel", "ByContra", "Contrapose", "DeriveFintype", "FieldSimp", "FinCases", "Group",
        "IntervalCases", "Linarith", "LinearCombination", "Module", "NormNum", "Omega", "Peel",
        "Positivity", "Push", "Ring", "SplitIfs", "Tauto", "WLOG",
    )
)
CSLIB_PURE_TACTICS = frozenset(
    f"CslibFrontier.Tactic.{name}"
    for name in (
        "CircuitBound", "CommuteLeft", "DecideParse", "DecideStepBand", "Degree",
        "ENNRealToNNReal", "ENNRealToReal", "EncLen", "FOOperator", "FinIndex", "FinsetCard",
        "FirstOrder", "Fits", "GameHop", "LRATTauto", "LinarithCast", "LogSpace", "NatDegree",
        "NatFarkas", "NatLog", "Negligible", "OptionMatch", "PMFSwap", "PPT", "PRHL", "PolyTime", "RealLog",
        "Realize", "RealizeOraclePPT", "RealizePPT", "RealizeRand", "Space", "StrideOmega",
        "SumMatch", "SumRing", "SuppCases", "Synthesis", "TotalDegree", "UniformRelabel",
        "UpdateSimp", "ValidProg", "WramOmega",
        "FirstOrder.Simp", "GameHop.Common", "GameHop.HybridStep", "GameHop.ROReprogram",
        "GameHop.UntilBad", "Realize.Goals", "Realize.PPTCommon", "ValidProg.Cost",
    )
)
PURE_TACTIC_IMPORTS = MATHLIB_PURE_TACTICS | CSLIB_PURE_TACTICS
CSLIB_TACTIC_INIT_COMPANION: dict[str, str] = {
    "CslibFrontier.Tactic.CircuitBound": "CslibFrontier.Tactic.CircuitBound.Init",
    "CslibFrontier.Tactic.ENNRealToReal": "CslibFrontier.Tactic.ENNRealToReal.Init",
    "CslibFrontier.Tactic.FOOperator": "CslibFrontier.Tactic.FOOperator.Init",
    "CslibFrontier.Tactic.FinIndex": "CslibFrontier.Tactic.FinIndex.Init",
    "CslibFrontier.Tactic.FirstOrder": "CslibFrontier.Tactic.FirstOrder.Init",
    "CslibFrontier.Tactic.FirstOrder.Simp": "CslibFrontier.Tactic.FirstOrder.Init",
    "CslibFrontier.Tactic.Fits": "CslibFrontier.Tactic.WramOmega.Init",
    "CslibFrontier.Tactic.LogSpace": "CslibFrontier.Tactic.LogSpace.Init",
    "CslibFrontier.Tactic.PPT": "CslibFrontier.Tactic.PPT.Init",
    "CslibFrontier.Tactic.PolyTime": "CslibFrontier.Tactic.PolyTime.Init",
    "CslibFrontier.Tactic.StrideOmega": "CslibFrontier.Tactic.WramOmega.Init",
    "CslibFrontier.Tactic.SuppCases": "CslibFrontier.Tactic.SuppCases.Init",
    "CslibFrontier.Tactic.ValidProg": "CslibFrontier.Tactic.ValidProg.Init",
    "CslibFrontier.Tactic.WramOmega": "CslibFrontier.Tactic.WramOmega.Init",
}

_META_DIR_PREFIXES = ("scripts/", "tools/", "policy/", ".agents/")
_DECL_MODIFIER_RE = re.compile(
    r"^(public|private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|meta)\b"
)
_DECL_KW_RE = re.compile(
    r"^(theorem|lemma|def|abbrev|structure|inductive|class)\s+"
)
_SCOPE_KW_RE = re.compile(r"^(namespace|section|mutual|end)(?=[ \t\n]|$)")
_STANDALONE_ATTR_RE = re.compile(r"^(?:(local|scoped)\s+)?attribute\s*\[")
_SCOPED_GRIND_PATTERN_LINE_RE = re.compile(
    r"^(?P<indent>[ \t]*)scoped[ \t]+grind_pattern\b(?P<rest>[^\n]*)", re.M
)
_EXTENDED_PREFIX_CMD_RE = re.compile(
    r"^(?:"
    r"open(?:[ \t]+scoped)?|set_option|(?:(?:local|scoped)[ \t]+)?attribute|"
    r"universe|variable|include|omit|unseal|seal|#[A-Za-z_][A-Za-z0-9_]*"
    r")(?![\w'!?])"
)
_ATTR_NON_TARGET_KW = frozenset(
    {
        "scoped", "local", "private", "protected", "public", "noncomputable",
        "partial", "unsafe", "meta", "grind_pattern", "assert_not_exists",
        "register_simp_attr", "declare_aesop_rule_sets", "add_aesop_rules",
        "initialize_simps_projections", "theorem", "lemma", "def", "abbrev",
        "structure", "inductive", "class", "instance", "example", "section",
        "namespace", "mutual", "end", "open", "attribute", "set_option",
        "variable", "universe", "in", "where",
    }
)
_PURE_NAME_LINE_RE = re.compile(
    rf"^(?:{LEAN_NAME_RE.pattern})(?:[ \t]+(?:{LEAN_NAME_RE.pattern}))*$"
)
_DEF_BY_RE = re.compile(r"^\s*by(?:\s|;|$)")
_MAIN_RESULTS_HEADING_RE = re.compile(
    r"(?mi)^#{1,3}\s+Main\s+(?:results|definitions\s+and\s+results)\b"
)
_MAIN_DEFS_HEADING_RE = re.compile(
    r"(?mi)^#{1,3}\s+Main\s+(?:definitions|results\s+and\s+definitions)\b"
)
_GRIND_CALL_RE = re.compile(r"(?<![A-Za-z0-9_'.])grind(?![A-Za-z0-9_'.])")
_DEFINES_TACTIC_WORD_RE = re.compile(r"\b(?:syntax|macro|elab|elab_rules|simproc|dsimproc)\b")
# CommonMark 4.5: backtick fence info strings cannot contain backticks (avoids inline-code false opens).
_MD_FENCE_OPEN_RE = re.compile(r"^[ \t]*(?:(`{3,})[^`\n]*|(~{3,})[^\n]*)$")


class PreflightError(Exception):
    """Operational error (invalid arguments, unreadable files, or broken git state)."""


@dataclass(frozen=True)
class CheckResult:
    """Structured outcome of a single preflight check."""

    name: str
    status: str  # PASS, WARN, FAIL, SKIP
    duration_s: float
    summary: str
    details: tuple[str, ...] = ()
    advisory: bool = False

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class CommitInfo:
    """Git commit metadata for commits since the comparison base."""

    sha: str
    author_name: str
    author_email: str
    committer_name: str
    committer_email: str
    subject: str


@dataclass(frozen=True)
class DiffSnapshot:
    """Changed files, commit list, and diff text for the branch or commit under preflight."""

    base_ref: str
    merge_base: str
    head_ref: str | None
    branch: str
    is_dirty: bool
    commits: tuple[CommitInfo, ...]
    added: tuple[str, ...]
    modified: tuple[str, ...]
    deleted: tuple[str, ...]
    untracked: tuple[str, ...]
    diff_text: str
    head_sha: str | None = None

    @property
    def all_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified) | set(self.deleted)))

    @property
    def present_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified)))


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=GIT_TIMEOUT_S,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        cmd_hint = " ".join(args[:3])
        raise PreflightError(f"git command failed ({cmd_hint}): {exc}") from exc


def _resolve_commit(root: Path, ref: str, *, label: str) -> str:
    res = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if res.returncode != 0:
        raise PreflightError(f"cannot resolve {label} {ref!r}: {res.stderr.strip()}")
    return res.stdout.strip()


def _is_regular_file_in_root(root: Path, rel: str) -> bool:
    """Return True iff `root / rel` is a non-symlink regular file resolving inside `root`."""
    p = root / rel
    try:
        if p.is_symlink() or not p.is_file():
            return False
        return p.resolve().is_relative_to(root.resolve())
    except OSError:
        return False


def _read_snapshot_text(root: Path, snap: DiffSnapshot, rel: str) -> str | None:
    """Read file text from the target commit (`--head`) or working tree."""
    if snap.head_ref is not None:
        rev = snap.head_sha or snap.head_ref
        proc = _git(root, "show", f"{rev}:{rel}")
        if proc.returncode != 0:
            return None
        return proc.stdout.replace("\r\n", "\n").replace("\r", "\n")
    if not _is_regular_file_in_root(root, rel):
        return None
    p = root / rel
    try:
        text = p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    return text.replace("\r\n", "\n").replace("\r", "\n")


def collect_diff_snapshot(
    root: Path, base_ref: str, *, head_ref: str | None = None
) -> DiffSnapshot:
    """Gather commits, changed files, working-tree status, and unified diff against `base_ref`."""
    if not root.is_dir():
        raise PreflightError(f"--root is not a directory: {root}")
    top_proc = _git(root, "rev-parse", "--show-toplevel")
    if top_proc.returncode != 0 or not top_proc.stdout.strip():
        raise PreflightError(f"--root is not inside a git repository: {root}")
    toplevel = Path(top_proc.stdout.strip()).resolve()
    if toplevel != root.resolve():
        raise PreflightError(
            f"--root must be the git repository top-level ({toplevel}), got {root}"
        )
    if not base_ref.strip():
        raise PreflightError("--base must not be empty")
    if head_ref is not None and not head_ref.strip():
        raise PreflightError("--head must not be empty")

    target_head = head_ref if head_ref is not None else "HEAD"
    base_sha = _resolve_commit(root, base_ref, label="base ref")
    head_sha = _resolve_commit(root, target_head, label="head ref")
    mb_proc = _git(root, "merge-base", base_sha, head_sha)
    mb = mb_proc.stdout.strip() if mb_proc.returncode == 0 and mb_proc.stdout.strip() else base_sha

    if head_ref is None or head_ref == "HEAD":
        br = _git(root, "symbolic-ref", "--short", "-q", "HEAD")
        branch = br.stdout.strip() if br.returncode == 0 and br.stdout.strip() else "(detached)"
    else:
        branch = head_ref

    if head_ref is None:
        status_proc = _git(root, "-c", "core.quotepath=false", "status", "--porcelain")
        if status_proc.returncode != 0:
            raise PreflightError(f"git status failed: {status_proc.stderr.strip()}")
        is_dirty = bool(status_proc.stdout.strip())
    else:
        is_dirty = False

    log_proc = _git(
        root,
        "log",
        "--no-show-signature",
        "--format=%H%x1f%an%x1f%ae%x1f%cn%x1f%ce%x1f%s%x1e",
        f"{mb}..{head_sha}",
    )
    if log_proc.returncode != 0:
        raise PreflightError(f"git log failed: {log_proc.stderr.strip()}")
    commits: list[CommitInfo] = []
    for raw_rec in log_proc.stdout.split("\x1e"):
        rec = raw_rec.strip("\r\n")
        if not rec:
            continue
        parts = rec.split("\x1f", 5)
        if len(parts) == 6:
            commits.append(CommitInfo(*parts))

    ns_args = [
        "-c", "core.quotepath=false",
        "-c", "color.ui=false",
        "diff", "--no-color", "--no-ext-diff", "--no-textconv", "--no-renames",
        "--name-status", "-z", mb,
    ]
    if head_ref is not None:
        ns_args.append(head_sha)
    ns_args.append("--")
    ns_proc = _git(root, *ns_args)
    if ns_proc.returncode != 0:
        raise PreflightError(f"git diff --name-status failed: {ns_proc.stderr.strip()}")
    fields = ns_proc.stdout.split("\0")
    added: set[str] = set()
    modified: set[str] = set()
    deleted: set[str] = set()
    for st, rel in zip(fields[0::2], fields[1::2]):
        if not rel:
            continue
        if st == "A":
            added.add(rel)
        elif st == "D":
            deleted.add(rel)
        elif st in ("M", "T"):
            modified.add(rel)

    untracked: set[str] = set()
    if head_ref is None:
        u_proc = _git(
            root, "-c", "core.quotepath=false",
            "ls-files", "--others", "--exclude-standard", "-z",
        )
        if u_proc.returncode != 0:
            raise PreflightError(f"git ls-files failed: {u_proc.stderr.strip()}")
        for rel in u_proc.stdout.split("\0"):
            if rel:
                untracked.add(rel)
                added.add(rel)

    diff_args = [
        "-c", "core.quotepath=false",
        "-c", "color.ui=false",
        "-c", "diff.mnemonicPrefix=false",
        "-c", "diff.noprefix=false",
        "diff",
        "--no-color",
        "--no-ext-diff",
        "--no-textconv",
        "--no-renames",
        "--src-prefix=a/",
        "--dst-prefix=b/",
        "-U0",
        mb,
    ]
    if head_ref is not None:
        diff_args.append(head_sha)
    diff_args.append("--")
    diff_proc = _git(root, *diff_args)
    if diff_proc.returncode != 0:
        raise PreflightError(f"git diff failed: {diff_proc.stderr.strip()}")

    return DiffSnapshot(
        base_ref=base_ref,
        merge_base=mb,
        head_ref=head_ref,
        branch=branch,
        is_dirty=is_dirty,
        commits=tuple(commits),
        added=tuple(sorted(added)),
        modified=tuple(sorted(modified)),
        deleted=tuple(sorted(deleted)),
        untracked=tuple(sorted(untracked)),
        diff_text=diff_proc.stdout,
        head_sha=head_sha,
    )


def _searchable_diff_corpus(root: Path, snap: DiffSnapshot) -> str:
    """Build combined searchable text from changed file paths, unified diff, and untracked files."""
    parts = ["\n".join(snap.all_changed), snap.diff_text]
    for rel in snap.untracked:
        if _is_regular_file_in_root(root, rel):
            try:
                parts.append((root / rel).read_text(encoding="utf-8", errors="replace"))
            except OSError:
                pass
    return "\n".join(parts)


# --- Check 1: Branch sanity & title/body-vs-diff alignment --------------------------------------


def check_branch_sanity(snap: DiffSnapshot, *, require_clean: bool = False) -> CheckResult:
    t0 = time.monotonic()
    details: list[str] = []
    if not snap.all_changed:
        return CheckResult(
            name="branch-sanity",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"empty diff against `{snap.base_ref}` ({snap.merge_base[:10]})",
            details=("No files added, modified, or deleted relative to base.",),
        )

    status = "PASS"
    if snap.branch in ("main", "master") and snap.head_ref is None:
        status = "FAIL" if require_clean else "WARN"
        details.append(
            f"Working directly on `{snap.branch}`; create a feature branch before pushing."
        )
    if snap.is_dirty:
        status = "FAIL" if require_clean else "WARN"
        details.append(
            "Uncommitted working-tree changes present; commit or clean before `git push`."
        )
    if not snap.commits and snap.head_ref is None:
        details.append("0 commits ahead of base (changes exist only in working tree).")
    target_label = (
        f"at `{snap.branch}` (`{(snap.head_sha or snap.head_ref)[:10]}`)"
        if snap.head_ref is not None
        else f"on `{snap.branch}`"
    )
    summary = (
        f"{len(snap.commits)} commit(s), {len(snap.all_changed)} file(s) "
        f"(+{len(snap.added)} ~{len(snap.modified)} -{len(snap.deleted)}) {target_label}"
    )
    return CheckResult(
        name="branch-sanity",
        status=status,
        duration_s=time.monotonic() - t0,
        summary=summary,
        details=tuple(details),
    )


def _extract_scope_tokens(scope: str) -> list[str]:
    raw = re.split(r"[/,:\s]+", scope.strip())
    return [tok for tok in raw if tok and tok.lower() not in GENERIC_SCOPES and len(tok) >= 2]


def _token_matches_paths(token: str, paths: tuple[str, ...]) -> bool:
    low = token.lower()
    aliases = SCOPE_PATH_ALIASES.get(low)
    if aliases:
        return any(p.startswith(aliases) for p in paths)
    norm = low.replace("-", "").replace("_", "")
    return any(
        low in p.lower() or (len(norm) >= 3 and norm in p.lower().replace("-", "").replace("_", ""))
        for p in paths
    )


def _is_candidate_symbol(token: str) -> bool:
    """Reuse `check_pr_names.is_candidate` / `HYPOTHESIS`, filtering ambient core/package names."""
    if not cpn.is_candidate(token):
        return False
    bare = token.lstrip(".").removeprefix("_root_.")
    if bare in _AMBIENT_DIFF_IGNORE or token in _AMBIENT_DIFF_IGNORE:
        return False
    if cpn.HYPOTHESIS.match(bare):
        return False
    return True


def _symbol_in_corpus(symbol: str, corpus: str, paths_blob: str) -> bool:
    if symbol in corpus or symbol in paths_blob:
        return True
    if "." in symbol:
        tail = symbol.rsplit(".", 1)[-1]
        if len(tail) >= 3 and re.search(rf"(?<![\w'!?]){re.escape(tail)}(?![\w'!?])", corpus):
            return True
    return False


def check_title_alignment(
    title: str | None, snap: DiffSnapshot, corpus: str
) -> CheckResult:
    t0 = time.monotonic()
    if not title or not title.strip():
        return CheckResult(
            name="title-diff-alignment",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no --title provided",
        )
    stripped = title.strip()
    paths = snap.all_changed
    paths_blob = "\n".join(paths)
    corpus_low = corpus.lower()
    details: list[str] = []
    format_mismatch = CI_TITLE_RE.match(stripped) is None
    if format_mismatch:
        details.append(
            "Title fails CI format `^(feat|fix|doc|style|refactor|test|chore|perf|ci)"
            "(\\([^)]+\\))?: [^ ].*[^.]$` (no `docs:` or trailing period)."
        )

    scope_mismatch = False
    partial_scope_miss: list[str] = []
    m = CONVENTIONAL_TITLE_RE.match(stripped)
    if m and m.group("scope"):
        scope_tokens = _extract_scope_tokens(m.group("scope"))
        if scope_tokens:
            matched = [
                t for t in scope_tokens
                if _token_matches_paths(t, paths) or t.lower() in corpus_low
            ]
            if not matched:
                scope_mismatch = True
                details.append(
                    f"Title scope `({m.group('scope')})` matches 0 changed files or diff lines "
                    f"(changed: {', '.join(paths[:5])})."
                )
            elif "/" in m.group("scope") and len(matched) < len(scope_tokens):
                partial_scope_miss = [t for t in scope_tokens if t not in matched]
                details.append(
                    f"Title sub-scope token(s) not matched in diff: "
                    + ", ".join(f"`{t}`" for t in partial_scope_miss)
                )

    title_syms = [t for t in cpn.extract_tokens(stripped) if _is_candidate_symbol(t)]
    missing_syms = [s for s in title_syms if not _symbol_in_corpus(s, corpus, paths_blob)]
    if missing_syms:
        details.append(
            "Title symbol(s) not touched in diff: " + ", ".join(f"`{s}`" for s in missing_syms)
        )

    if (
        format_mismatch
        or scope_mismatch
        or (len(title_syms) >= 2 and len(missing_syms) == len(title_syms))
    ):
        summary = (
            "PR title does not match branch diff (possible wrong branch)"
            if scope_mismatch or (len(title_syms) >= 2 and len(missing_syms) == len(title_syms))
            else "PR title fails CI conventional-title check (`pr-title.yml`)"
        )
        return CheckResult(
            name="title-diff-alignment",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=summary,
            details=tuple(details),
        )
    if missing_syms or partial_scope_miss:
        return CheckResult(
            name="title-diff-alignment",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=details[0],
            details=tuple(details),
        )
    return CheckResult(
        name="title-diff-alignment",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary="PR title aligns with branch diff",
    )


def _strip_boilerplate_sections(body: str) -> str:
    """Remove fenced code, comments, `Quality pass:`, and boilerplate sections (keeping later
    substantive headings intact)."""
    cleaned = cpn.strip_markdown(body)
    kept: list[str] = []
    skip_level: int | None = None
    for line in cleaned.splitlines():
        atx = _ATX_HEADING_RE.match(line)
        if atx:
            level = len(atx.group(1))
            heading_text = atx.group(2).strip()
            if skip_level is not None and level <= skip_level:
                skip_level = None
            if skip_level is None and (
                BOILERPLATE_HEADING_RE.match(heading_text)
                or QUALITY_PASS_HEADING_RE.match(line)
            ):
                skip_level = level
                continue
        elif skip_level is None and QUALITY_PASS_HEADING_RE.match(line):
            # Standalone `Quality pass:` runs until the next ATX heading (or EOF).
            skip_level = 7
            continue
        if skip_level is None:
            kept.append(line)
    return "\n".join(kept)


def _file_matches_changed(ref: str, changed: tuple[str, ...]) -> bool:
    if ref in changed:
        return True
    if "/" not in ref:
        return any(Path(p).name == ref for p in changed)
    return any(p == ref or p.endswith("/" + ref) for p in changed)


def _is_excluded_boilerplate_file(path_or_name: str, *, touches_scripts: bool) -> bool:
    name = Path(path_or_name).name
    if name in BOILERPLATE_DOC_AND_CONFIG_FILES:
        return True
    if name in BOILERPLATE_SCRIPT_FILES and not touches_scripts:
        return True
    return False


def check_body_alignment(
    body_text: str | None, snap: DiffSnapshot, corpus: str
) -> CheckResult:
    t0 = time.monotonic()
    if body_text is None:
        return CheckResult(
            name="body-diff-alignment",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no --body-file provided",
        )
    prose = _strip_boilerplate_sections(body_text)
    changed = snap.all_changed
    paths_blob = "\n".join(changed)
    touches_scripts = any(p.startswith("scripts/") for p in changed)

    ref_files: list[str] = []
    for match in REPO_PATH_RE.finditer(prose):
        path = match.group(1)
        if not _file_matches_changed(path, changed) and _is_excluded_boilerplate_file(
            path, touches_scripts=touches_scripts
        ):
            continue
        if path not in ref_files:
            ref_files.append(path)

    for rel in changed:
        if "/" not in rel and rel not in ref_files:
            if re.search(rf"(?<![A-Za-z0-9_./-]){re.escape(rel)}(?![A-Za-z0-9_/-])", prose):
                ref_files.append(rel)

    ref_symbols: list[str] = []
    for tok in cpn.extract_tokens(prose):
        file_m = _ANY_BASENAME_FILE_RE.fullmatch(tok)
        if file_m is not None:
            ext = file_m.group("ext").lower()
            if any(Path(existing).name == tok for existing in ref_files):
                continue
            if _file_matches_changed(tok, changed) or (
                ext in _TRACKED_BASENAME_SUFFIXES
                and not _is_excluded_boilerplate_file(tok, touches_scripts=touches_scripts)
            ):
                ref_files.append(tok)
            continue
        if _is_candidate_symbol(tok):
            ref_symbols.append(tok)

    missing_files = [f for f in ref_files if not _file_matches_changed(f, changed)]
    unreferenced_missing_files = [
        f
        for f in missing_files
        if f not in corpus and Path(f).name not in corpus and Path(f).stem not in corpus
    ]
    matched_files = len(ref_files) - len(missing_files)

    missing_syms = [s for s in ref_symbols if not _symbol_in_corpus(s, corpus, paths_blob)]
    matched_syms = len(ref_symbols) - len(missing_syms)

    details: list[str] = []
    report_missing_files = missing_files if matched_files == 0 else unreferenced_missing_files
    if report_missing_files:
        sample = ", ".join(f"`{f}`" for f in report_missing_files[:8])
        extra = (
            f" (+{len(report_missing_files) - 8} more)"
            if len(report_missing_files) > 8
            else ""
        )
        details.append(f"Body-referenced file(s) absent from diff: {sample}{extra}")
    if missing_syms:
        sample = ", ".join(f"`{s}`" for s in missing_syms[:10])
        extra = f" (+{len(missing_syms) - 10} more)" if len(missing_syms) > 10 else ""
        details.append(f"Body-referenced symbol(s) absent from diff: {sample}{extra}")

    zero_file_overlap = len(ref_files) >= 2 and matched_files == 0
    zero_sym_overlap = len(ref_symbols) >= 3 and matched_syms == 0
    if zero_file_overlap or zero_sym_overlap:
        return CheckResult(
            name="body-diff-alignment",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=(
                f"PR body does not match branch diff ({matched_files}/{len(ref_files)} files, "
                f"{matched_syms}/{len(ref_symbols)} symbols touched)"
            ),
            details=tuple(details),
        )

    high_missing_syms = (
        len(ref_symbols) >= 3 and (len(missing_syms) / len(ref_symbols)) > 0.6
    )
    if (
        (len(ref_files) >= 1 and matched_files == 0)
        or unreferenced_missing_files
        or high_missing_syms
    ):
        return CheckResult(
            name="body-diff-alignment",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=(
                f"{matched_files}/{len(ref_files)} referenced files and "
                f"{matched_syms}/{len(ref_symbols)} symbols appear in diff"
            ),
            details=tuple(details),
        )

    return CheckResult(
        name="body-diff-alignment",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=(
            f"{matched_files}/{len(ref_files)} referenced files and "
            f"{matched_syms}/{len(ref_symbols)} symbols verified in diff"
        ),
    )


# --- Check 2: Quality pass (Q1–Q5) --------------------------------------------------------------


def check_quality_pass_gate(
    body_text: str | None, snap: DiffSnapshot, *, require_body: bool = False
) -> CheckResult:
    t0 = time.monotonic()
    is_lib = any(cqp.is_library_path(p) for p in snap.all_changed)
    if body_text is None:
        if is_lib:
            return CheckResult(
                name="quality-pass",
                status="FAIL" if require_body else "WARN",
                duration_s=time.monotonic() - t0,
                summary="library PR without --body-file (Q1–Q5 not checked)",
                details=(
                    "Pass `--body-file <path>` to verify `Quality pass:` (Q1–Q5) "
                    "before opening PR.",
                ),
            )
        return CheckResult(
            name="quality-pass",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="non-library PR and no --body-file provided",
        )

    report = cqp.check_body(body_text)
    if not is_lib:
        # Align with `policy/review.md` and `scripts/check_quality_pass.py`: non-library PRs are
        # exempt from `Quality pass:` (including verbatim PR templates or prose mentioning it).
        summary = (
            "non-library PR (optional Q1–Q5 complete with template status tags)"
            if not report.needs_notice
            else "non-library PR (`Quality pass:` optional per policy/review.md)"
        )
        return CheckResult(
            name="quality-pass",
            status="PASS",
            duration_s=time.monotonic() - t0,
            summary=summary,
        )

    details: list[str] = []
    if report.missing_block:
        details.append("Missing standalone `Quality pass:` block (`Q1`–`Q5`).")
    if report.format_advisory:
        details.append(
            "Non-template `Quality pass` layout detected (item-level Q1–Q5 checks skipped); "
            "use standalone `Quality pass:` with `- Q1`..`- Q5` list lines."
        )
    if report.missing_items:
        details.append("Missing items: " + ", ".join(report.missing_items))
    if report.placeholder_items:
        details.append("Empty/placeholder items: " + ", ".join(report.placeholder_items))
    if report.missing_status_items:
        details.append(
            "Missing leading status tag (`changed`/`checked`/`declined`/`n/a`) on: "
            + ", ".join(report.missing_status_items)
        )

    if report.has_findings:
        return CheckResult(
            name="quality-pass",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary="incomplete or placeholder `Quality pass:` (Q1–Q5)",
            details=tuple(details),
        )
    if report.format_advisory:
        return CheckResult(
            name="quality-pass",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary="non-template `Quality pass` layout; item-level Q1–Q5 checks skipped",
            details=tuple(details),
        )
    if report.missing_status_items:
        return CheckResult(
            name="quality-pass",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary="Q1–Q5 present; missing leading template status tag(s)",
            details=tuple(details),
        )
    return CheckResult(
        name="quality-pass",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary="Q1–Q5 complete with template status tags",
    )


# --- Check 3: Scope coherence & stacked-chain limits --------------------------------------------


def _top_library_area(path: str) -> str | None:
    if not path.startswith("CslibFrontier/") or not path.endswith(".lean"):
        return None
    parts = Path(path).parts
    if len(parts) < 3:
        return None
    return parts[1]


def _connected_area_components(
    root: Path, snap: DiffSnapshot, areas: set[str]
) -> list[list[str]]:
    """Group touched top-level `CslibFrontier/` areas connected by direct imports in changed
    files."""
    adj: dict[str, set[str]] = {area: set() for area in areas}
    for rel in snap.present_changed:
        src_area = _top_library_area(rel)
        if src_area is None:
            continue
        text = _read_snapshot_text(root, snap, rel)
        if text is None:
            continue
        _, imports = chi.scan_local_imports_text(text)
        for imp in imports:
            parts = imp.module.split(".")
            if len(parts) >= 2 and parts[0] == "CslibFrontier" and parts[1] in areas:
                dst_area = parts[1]
                if dst_area != src_area:
                    adj[src_area].add(dst_area)
                    adj[dst_area].add(src_area)

    visited: set[str] = set()
    components: list[list[str]] = []
    for area in sorted(areas):
        if area in visited:
            continue
        comp: list[str] = []
        queue: deque[str] = deque([area])
        visited.add(area)
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nxt in sorted(adj[cur]):
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)
        components.append(sorted(comp))
    return components


def _added_line_numbers_by_file(diff_text: str) -> dict[str, set[int]]:
    """Map each modified/added file path to the 1-based line numbers added in `diff_text`.

    Tracks hunk old/new line counts so added lines beginning with `++` (which appear as `+++...`
    in unified diff output) are recorded as content rather than mistaken for file headers.
    """
    added: dict[str, set[int]] = defaultdict(set)
    cur_file: str | None = None
    cur_line = 0
    rem_old = 0
    rem_new = 0
    for line in diff_text.splitlines():
        if rem_old > 0 or rem_new > 0:
            if line.startswith("+"):
                if cur_file is not None:
                    added[cur_file].add(cur_line)
                cur_line += 1
                if rem_new > 0:
                    rem_new -= 1
            elif line.startswith("-"):
                if rem_old > 0:
                    rem_old -= 1
            elif line.startswith(" "):
                cur_line += 1
                if rem_old > 0:
                    rem_old -= 1
                if rem_new > 0:
                    rem_new -= 1
            elif line.startswith("\\"):
                continue
            elif line.startswith("diff --git "):
                rem_old = 0
                rem_new = 0
                cur_file = None
            continue

        if line.startswith("diff --git "):
            cur_file = None
        elif line.startswith("+++ b/"):
            cur_file = line[6:].removesuffix("\t")
        elif line.startswith("+++ /dev/null"):
            cur_file = None
        elif cur_file is not None and line.startswith("@@ "):
            hm = _HUNK_HEADER_RE.match(line)
            if hm:
                rem_old = 1 if hm.group(2) is None else int(hm.group(2))
                cur_line = int(hm.group(3))
                rem_new = 1 if hm.group(4) is None else int(hm.group(4))
    return added


def _count_added_lean_lines(diff_text: str, root: Path, untracked: tuple[str, ...]) -> int:
    added_by_file = _added_line_numbers_by_file(diff_text)
    total = sum(len(lines) for rel, lines in added_by_file.items() if rel.endswith(".lean"))
    for rel in untracked:
        if rel.endswith(".lean") and _is_regular_file_in_root(root, rel):
            try:
                text = (root / rel).read_text(encoding="utf-8", errors="replace")
                total += len(text.splitlines())
            except OSError:
                pass
    return total


def check_scope_coherence(
    root: Path,
    snap: DiffSnapshot,
    body_text: str | None,
    *,
    strict_scope: bool = False,
    stack_depth: int | None = None,
    max_stack_depth: int = DEFAULT_MAX_STACK_DEPTH,
) -> CheckResult:
    t0 = time.monotonic()
    details: list[str] = []
    has_fail = False
    has_warn = False

    areas = {a for p in snap.all_changed if (a := _top_library_area(p)) is not None}
    if len(areas) >= 2:
        components = _connected_area_components(root, snap, areas)
        if len(components) >= 2:
            groups = ", ".join("[" + "/".join(c) + "]" for c in components)
            details.append(
                f"Touches {len(areas)} unrelated top-level `CslibFrontier/` areas with no "
                f"direct cross-area `CslibFrontier.<Area>` import from any changed file: "
                f"{groups} — consider splitting into focused PRs."
            )
            if strict_scope:
                has_fail = True
            else:
                has_warn = True

    info_notes: list[str] = []
    lib_files = [p for p in snap.all_changed if p.startswith("CslibFrontier/")]
    entry_files = [
        p for p in snap.all_changed if p.startswith("CslibFrontierResults/Entries/")
    ]
    if lib_files and entry_files:
        sample = ", ".join(f"`{p}`" for p in entry_files[:3])
        more = f" (+{len(entry_files) - 3} more)" if len(entry_files) > 3 else ""
        info_notes.append(
            f"Note (non-blocking): mixes `CslibFrontier/` ({len(lib_files)} file(s)) and "
            f"`CslibFrontierResults/Entries/` ({len(entry_files)} file(s): {sample}{more}) — "
            "optional: consider splitting `Entries/` into a separate registry PR if "
            "primary-source verification is still pending."
        )

    if body_text is not None:
        declared = qd.parse(body_text)
        if declared.malformed:
            has_fail = True
            for bad in declared.malformed:
                details.append(
                    f"Malformed `Depends-on:` line (rejected by queue_pr.py): {bad!r}"
                )

    if stack_depth is not None and stack_depth > max_stack_depth:
        has_fail = True
        details.append(
            f"Stacked chain depth {stack_depth} exceeds maximum {max_stack_depth} open layers "
            "(policy/review.md#stacked-chains)."
        )

    if len(snap.commits) > MAX_UNSQUASHED_COMMITS_WARN:
        has_warn = True
        details.append(
            f"{len(snap.commits)} commits since `{snap.base_ref}` — "
            "consider squashing noisy WIP commits."
        )

    non_agg = [p for p in snap.all_changed if p != "CslibFrontier.lean"]
    if len(non_agg) > LARGE_FILE_COUNT_WARN:
        has_warn = True
        details.append(
            f"Large change surface: {len(non_agg)} non-aggregate files touched "
            f"(threshold {LARGE_FILE_COUNT_WARN})."
        )
    added_lean = _count_added_lean_lines(snap.diff_text, root, snap.untracked)
    if added_lean > LARGE_LEAN_ADD_LINES_WARN:
        has_warn = True
        details.append(
            f"Large Lean addition: +{added_lean} lines (threshold {LARGE_LEAN_ADD_LINES_WARN})."
        )

    status = "FAIL" if has_fail else ("WARN" if has_warn else "PASS")
    area_note = f"{len(areas)} library area(s)" if areas else "non-library scope"
    all_details = [*details, *info_notes]
    if status == "PASS":
        summary = f"{area_note}, {len(non_agg)} file(s), +{added_lean} Lean line(s)"
        if info_notes:
            summary += " (note: also touches CslibFrontierResults/Entries/)"
    else:
        summary = details[0]
    return CheckResult(
        name="scope-coherence",
        status=status,
        duration_s=time.monotonic() - t0,
        summary=summary,
        details=tuple(all_details),
    )


# --- Check 5: Identity hygiene & forbidden/conflict markers -------------------------------------


def _is_disallowed_domain(domain: str) -> bool:
    labels = domain.split(".")
    if any(lbl in _DISALLOWED_LABELS for lbl in labels):
        return True
    if labels[-1] in _DISALLOWED_TLDS:
        return True
    return any(
        domain == d or domain.endswith("." + d)
        for d in _DISALLOWED_EXACT_OR_SUB_DOMAINS
    )


def _validate_identity(
    label: str,
    name: str,
    email: str,
    *,
    require_noreply: bool,
    allow_github_webflow: bool = False,
) -> list[str]:
    issues: list[str] = []
    if not name.strip():
        issues.append(f"{label}: empty name")
    em = email.strip()
    em_low = em.lower()
    if not EMAIL_RE.fullmatch(em):
        issues.append(f"{label}: invalid email `{em}`")
        return issues
    local, domain = em_low.split("@", 1)
    if "" in domain.split("."):
        issues.append(f"{label}: invalid email `{em}`")
        return issues
    if local == "root" or _is_disallowed_domain(domain):
        issues.append(f"{label}: local/placeholder/internal email `{em}`")
    if require_noreply:
        is_allowed_noreply = domain == _GITHUB_NOREPLY_DOMAIN or (
            allow_github_webflow and em_low == _GITHUB_WEBFLOW_EMAIL
        )
        if not is_allowed_noreply:
            issues.append(
                f"{label}: email `{em}` is not a `@{_GITHUB_NOREPLY_DOMAIN}` noreply address"
            )
    return issues


def check_identity_hygiene(
    root: Path, snap: DiffSnapshot, *, require_noreply: bool = False
) -> CheckResult:
    t0 = time.monotonic()
    issues: list[str] = []
    seen_identities: set[tuple[str, str, str]] = set()
    for commit in snap.commits:
        short = commit.sha[:10]
        for role, name, email in (
            ("author", commit.author_name, commit.author_email),
            ("committer", commit.committer_name, commit.committer_email),
        ):
            key = (role, name, email)
            if key in seen_identities:
                continue
            seen_identities.add(key)
            issues.extend(
                _validate_identity(
                    f"commit {short} {role}",
                    name,
                    email,
                    require_noreply=require_noreply,
                    allow_github_webflow=(role == "committer"),
                )
            )
    if (not snap.commits and snap.head_ref is None) or snap.is_dirty:
        cfg_name = _git(root, "config", "user.name").stdout.strip()
        cfg_email = _git(root, "config", "user.email").stdout.strip()
        issues.extend(
            _validate_identity(
                "git config user", cfg_name, cfg_email, require_noreply=require_noreply
            )
        )

    if issues:
        return CheckResult(
            name="identity-hygiene",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(issues)} git identity issue(s)",
            details=tuple(issues),
        )
    checked = len(snap.commits)
    if checked > 0:
        detail_label = f"verified {checked} commit(s)"
    elif snap.head_ref is not None:
        detail_label = "0 commits in range"
    else:
        detail_label = "verified git config user identity"
    return CheckResult(
        name="identity-hygiene",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=detail_label + (" (noreply enforced)" if require_noreply else ""),
    )


def _match_nonws_line_range(syntax: str, start: int, end: int) -> tuple[int, int]:
    """Return 1-based `(start_line, end_line)`, skipping leading whitespace in the match."""
    seg = syntax[start:end]
    lead = len(seg) - len(seg.lstrip())
    start_line = syntax.count("\n", 0, start + lead) + 1
    end_line = syntax.count("\n", 0, end) + 1
    return start_line, end_line


def check_conflict_and_forbidden_markers(root: Path, snap: DiffSnapshot) -> CheckResult:
    t0 = time.monotonic()
    findings: list[str] = []
    added_lines = _added_line_numbers_by_file(snap.diff_text)
    for rel in snap.untracked:
        if _is_regular_file_in_root(root, rel):
            try:
                text = (root / rel).read_text(encoding="utf-8", errors="replace")
                count = len(text.splitlines())
                added_lines[rel] = set(range(1, count + 1))
            except OSError:
                pass

    for rel in snap.present_changed:
        text = _read_snapshot_text(root, snap, rel)
        if text is None:
            continue
        lines = text.splitlines()
        line_set = added_lines.get(rel, set())
        has_conflict_fence = any(
            CONFLICT_OPEN_RE.match(ln) or CONFLICT_CLOSE_RE.match(ln) for ln in lines
        )

        for lineno, ln in enumerate(lines, 1):
            if lineno not in line_set:
                continue
            if (
                CONFLICT_OPEN_RE.match(ln)
                or CONFLICT_CLOSE_RE.match(ln)
                or CONFLICT_BASE_RE.match(ln)
                or (CONFLICT_MID_RE.match(ln) and has_conflict_fence)
            ):
                findings.append(f"{rel}:{lineno}: leftover merge conflict marker")

        # Comment/string-masked forbidden Lean constructs in added lines, reusing `check_hygiene`
        # and `check_timem` in a single `masks(text)` pass.
        is_lib_lean = rel.startswith("CslibFrontier/") and rel.endswith(".lean")
        is_test_lean = rel.startswith("CslibFrontierTests/") and rel.endswith(".lean")
        is_timem_lean = rel.endswith(".lean") and any(
            rel == f"{r}.lean" or rel.startswith(f"{r}/") for r in ct.SOURCE_ROOTS
        )
        if (is_lib_lean or is_test_lean or is_timem_lean) and line_set:
            try:
                _, syntax = masks(text)
            except ValueError as exc:
                findings.append(
                    f"{rel}: unterminated comment or string while scanning Lean syntax ({exc})"
                )
                continue

            if is_lib_lean or is_test_lean:
                if "sorry" in syntax or "native_decide" in syntax:
                    for m in ch.FORBIDDEN_TOKEN_RE.finditer(syntax):
                        lineno = syntax.count("\n", 0, m.start()) + 1
                        if lineno in line_set:
                            findings.append(f"{rel}:{lineno}: forbidden `{m.group(1)}`")

                if "axiom" in syntax:
                    for m in ch.CUSTOM_AXIOM_RE.finditer(syntax):
                        start_line, end_line = _match_nonws_line_range(syntax, m.start(), m.end())
                        if any(ln in line_set for ln in range(start_line, end_line + 1)):
                            findings.append(
                                f"{rel}:{end_line}: forbidden custom `axiom` declaration"
                            )

                if is_lib_lean and "opaque" in syntax:
                    for m in ch.OPAQUE_DECL.finditer(syntax):
                        start_line, end_line = _match_nonws_line_range(syntax, m.start(), m.end())
                        if any(ln in line_set for ln in range(start_line, end_line + 1)):
                            findings.append(
                                f"{rel}:{end_line}: forbidden `opaque` declaration in `CslibFrontier/`"
                            )

            if is_timem_lean and any(tok in syntax for tok in ct.CANDIDATES):
                for m in ct.USE.finditer(syntax):
                    lineno = syntax.count("\n", 0, m.start()) + 1
                    if lineno in line_set:
                        findings.append(
                            f"{rel}:{lineno}: forbidden TimeM token `{m.group(0)}` "
                            "(policy/statements.md#running-time-claims)"
                        )

    if findings:
        return CheckResult(
            name="conflict-and-forbidden-markers",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(findings)} conflict/forbidden marker violation(s)",
            details=tuple(findings[:25]),
        )
    return CheckResult(
        name="conflict-and-forbidden-markers",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=f"clean across {len(snap.present_changed)} added/modified file(s)",
    )


# --- Check 6: Fast source-only Lean surface, #13224 meta-dir & Markdown link guards -------------


@dataclass(frozen=True)
class _ParsedLeanDecl:
    qname: str
    short_name: str
    kind: str
    line: int
    is_private: bool
    attrs: frozenset[str]
    attr_lines: dict[str, int]
    def_by_line: int | None


@dataclass(frozen=True)
class _LeanScope:
    label: str
    is_ns: bool
    is_public: bool
    is_meta: bool


def _read_base_text(root: Path, snap: DiffSnapshot, rel: str) -> str | None:
    proc = _git(root, "show", f"{snap.merge_base}:{rel}")
    if proc.returncode != 0:
        return None
    return proc.stdout.replace("\r\n", "\n").replace("\r", "\n")


def _split_top_level_commas_with_offsets(text: str) -> list[tuple[int, str]]:
    """Split `text` on depth-0 commas, returning `(start_offset, item_text)` pairs."""
    parts: list[tuple[int, str]] = []
    depth = 0
    start = 0
    for idx, ch_c in enumerate(text):
        if ch_c in "([{":
            depth += 1
        elif ch_c in ")]}":
            depth = max(0, depth - 1)
        elif ch_c == "," and depth == 0:
            seg = text[start:idx]
            lead = len(seg) - len(seg.lstrip())
            item = seg.strip()
            if item:
                parts.append((start + lead, item))
            start = idx + 1
    seg = text[start:]
    lead = len(seg) - len(seg.lstrip())
    tail = seg.strip()
    if tail:
        parts.append((start + lead, tail))
    return parts


def _parse_attr_items(
    inner: str, inner_start_line: int, *, default_scope: str = ""
) -> tuple[set[str], dict[str, int]]:
    """Parse normalized automation attributes (`simp`, `scoped simp`, `grind`, `scoped grind`,
    `fun_prop`, `scoped fun_prop`) and their exact per-item 1-based line numbers."""
    attrs: set[str] = set()
    attr_lines: dict[str, int] = {}
    for rel_off, raw_item in _split_top_level_commas_with_offsets(inner):
        item = " ".join(raw_item.split())
        if not item:
            continue
        item_line = inner_start_line + inner.count("\n", 0, rel_off)
        scope = default_scope
        if item.startswith("local "):
            continue
        if item.startswith("scoped "):
            scope = "scoped "
            item = item[len("scoped ") :].strip()
        if item.startswith(("+", "-")):
            continue
        head_tok = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)", item)
        if not head_tok:
            continue
        word = head_tok.group(1)
        if word in ("simp", "grind", "fun_prop"):
            key = f"{scope}{word}"
            attrs.add(key)
            attr_lines.setdefault(key, item_line)
    return attrs, attr_lines


def _consume_attr_blocks(
    cmd: str, pos: int, base_line: int
) -> tuple[int, set[str], dict[str, int]]:
    """Parse leading `@[...]` blocks in masked command text, recording per-item line numbers."""
    attrs: set[str] = set()
    attr_lines: dict[str, int] = {}
    n = len(cmd)
    while pos < n:
        while pos < n and cmd[pos].isspace():
            pos += 1
        if not cmd.startswith("@[", pos):
            break
        depth = 0
        j = pos + 1
        while j < n:
            if cmd[j] == "[":
                depth += 1
            elif cmd[j] == "]":
                depth -= 1
                if depth == 0:
                    inner = cmd[pos + 2 : j]
                    inner_line = base_line + cmd.count("\n", 0, pos + 2)
                    b_attrs, b_lines = _parse_attr_items(inner, inner_line)
                    attrs.update(b_attrs)
                    for k, ln in b_lines.items():
                        attr_lines.setdefault(k, ln)
                    pos = j + 1
                    break
            j += 1
        else:
            break
    return pos, attrs, attr_lines


def _strip_attr_brackets(syntax: str) -> str:
    """Replace `@[...]` and standalone `attribute [...]` blocks with spaces/newlines so `grind`
    tactic scans ignore attribute tags."""
    out: list[str] = []
    i = 0
    n = len(syntax)
    while i < n:
        bracket_start = -1
        if syntax.startswith("@[", i):
            bracket_start = i + 1
        elif syntax.startswith("attribute", i) and (
            i == 0 or not (syntax[i - 1].isalnum() or syntax[i - 1] in "_'")
        ):
            k = i + len("attribute")
            if k < n and not (syntax[k].isalnum() or syntax[k] in "_'"):
                while k < n and syntax[k].isspace():
                    k += 1
                if k < n and syntax[k] == "[":
                    bracket_start = k
        if bracket_start >= 0:
            depth = 0
            j = bracket_start
            while j < n:
                if syntax[j] == "[":
                    depth += 1
                elif syntax[j] == "]":
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                j += 1
            seg = syntax[i:j]
            out.append("".join("\n" if c == "\n" else " " for c in seg))
            i = j
        else:
            out.append(syntax[i])
            i += 1
    return "".join(out)


def _qualify_lean_name(ns_prefix: str, name: str) -> str:
    """Resolve `name` against `ns_prefix`, honoring `_root_.` (matching `check_root_namespaces`)."""
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{ns_prefix}.{name}" if ns_prefix else name


def _strip_multiline_in_prefixes(
    stripped: str, cmd_offset: int, cmd_line: int
) -> tuple[str, int, int]:
    """Strip chained single- or multi-line `open`/`set_option`/`attribute`/`variable`/
    `unseal`/`seal`/`#guard_msgs ... in` command prefixes, returning
    `(remainder, adjusted_offset, adjusted_start_line)`."""
    while _EXTENDED_PREFIX_CMD_RE.match(stripped):
        span = find_top_level_in(stripped)
        if span is None:
            break
        after = stripped[span[1] :]
        lead = len(after) - len(after.lstrip())
        rem = after[lead:]
        # Guard against `in` inside a `#check`/`#eval` expression (`let x := 1 in x`).
        if stripped.startswith("#") and not (
            rem.startswith("@[")
            or _DECL_MODIFIER_RE.match(rem)
            or _DECL_KW_RE.match(rem)
            or _SCOPE_KW_RE.match(rem)
            or _EXTENDED_PREFIX_CMD_RE.match(rem)
            or re.match(r"^(?:example|instance|axiom|opaque|constant)\b", rem)
        ):
            break
        cmd_line += stripped.count("\n", 0, span[1]) + after.count("\n", 0, lead)
        cmd_offset += span[1] + lead
        stripped = rem
    return stripped, cmd_offset, cmd_line


def _scan_scoped_grind_patterns(syntax: str) -> list[tuple[int, str]]:
    """Scan masked Lean syntax independently for `scoped grind_pattern` commands.

    `lean_source.COMMAND` does not list `grind_pattern`, so `command_starts()` never emits
    a chunk boundary for it; scanning `syntax` directly captures every `scoped grind_pattern`
    command (including multi-line continuations) with its exact 1-based line number.
    """
    out: list[tuple[int, str]] = []
    n = len(syntax)
    for m in _SCOPED_GRIND_PATTERN_LINE_RE.finditer(syntax):
        gp_line = syntax.count("\n", 0, m.start()) + 1
        base_indent = len(m.group("indent"))
        parts = [f"scoped grind_pattern{m.group('rest')}"]
        pos = m.end()
        while pos < n and syntax[pos] == "\n":
            nxt_start = pos + 1
            nxt_end = syntax.find("\n", nxt_start)
            if nxt_end < 0:
                nxt_end = n
            nxt_line = syntax[nxt_start:nxt_end]
            if not nxt_line.strip():
                break
            nxt_indent = len(nxt_line) - len(nxt_line.lstrip(" \t"))
            if nxt_indent <= base_indent:
                break
            parts.append(nxt_line)
            pos = nxt_end
        out.append((gp_line, " ".join(" ".join(parts).split())))
    return out


def _extract_attr_targets(after_bracket: str, attr_indent: int) -> list[str]:
    """Extract declaration target names belonging to a standalone `attribute [...]` command,
    stopping before any blank line, unindented directive (such as `scoped grind_pattern` or
    `assert_not_exists`), or non-identifier syntax."""
    lines = after_bracket.splitlines()
    if not lines:
        return []
    targets: list[str] = []
    first = lines[0].strip()
    if first:
        for tok in first.split():
            if LEAN_NAME_RE.fullmatch(tok) and tok not in _ATTR_NON_TARGET_KW:
                targets.append(tok)
            else:
                return targets
    for ln in lines[1:]:
        stripped_ln = ln.strip()
        if not stripped_ln:
            break
        indent = len(ln) - len(ln.lstrip(" \t"))
        if indent <= attr_indent:
            break
        if not _PURE_NAME_LINE_RE.match(stripped_ln):
            break
        toks = stripped_ln.split()
        if any(tok in _ATTR_NON_TARGET_KW for tok in toks):
            break
        targets.extend(toks)
    return targets


def _scan_lean_decls(
    text: str,
) -> tuple[list[_ParsedLeanDecl], list[tuple[int, str]], list[tuple[int, str]], str, str]:
    """Scan masked Lean text once for top-level declarations, visibility, public automation
    attributes (including standalone `attribute [...]` commands), tactic-mode `def ... := by`,
    and `scoped grind_pattern` commands.

    Returns `(decls, grind_patterns, standalone_scoped_grinds, code, syntax)`.
    """
    code, syntax = masks(text)
    starts = command_starts(syntax)
    is_module = bool(re.match(r"^\s*module\b", syntax, re.M))
    scopes: list[_LeanScope] = [_LeanScope("", False, not is_module, False)]
    decls: list[_ParsedLeanDecl] = []
    grind_patterns = _scan_scoped_grind_patterns(syntax)
    standalone_scoped_grinds: list[tuple[int, str]] = []
    # Standalone `attribute [...] name1 name2` assignments keyed by `(ns_prefix, target_name)`.
    standalone_attrs: list[tuple[str, str, set[str], dict[str, int]]] = []

    for idx, pos in enumerate(starts):
        end_pos = starts[idx + 1] if idx + 1 < len(starts) else len(syntax)
        cmd = syntax[pos:end_pos]
        lead_ws = len(cmd) - len(cmd.lstrip())
        stripped = cmd[lead_ws:]
        if not stripped:
            continue
        cmd_offset = pos + lead_ws
        cmd_line = syntax.count("\n", 0, cmd_offset) + 1
        stripped, cmd_offset, cmd_line = _strip_multiline_in_prefixes(
            stripped, cmd_offset, cmd_line
        )
        if not stripped:
            continue

        # Standalone `attribute [...] target1 target2` (not `attribute [...] ... in ...`, already
        # stripped above).
        m_sa = _STANDALONE_ATTR_RE.match(stripped)
        if m_sa:
            cmd_scope = m_sa.group(1) or ""
            if cmd_scope != "local":
                default_scope = "scoped " if cmd_scope == "scoped" else ""
                b_open = stripped.find("[", m_sa.start())
                depth = 0
                j = b_open
                while j < len(stripped):
                    if stripped[j] == "[":
                        depth += 1
                    elif stripped[j] == "]":
                        depth -= 1
                        if depth == 0:
                            inner = stripped[b_open + 1 : j]
                            inner_line = cmd_line + stripped.count("\n", 0, b_open + 1)
                            s_attrs, s_lines = _parse_attr_items(
                                inner, inner_line, default_scope=default_scope
                            )
                            if s_attrs:
                                line_start = syntax.rfind("\n", 0, cmd_offset) + 1
                                attr_indent = cmd_offset - line_start
                                targets = _extract_attr_targets(stripped[j + 1 :], attr_indent)
                                ns_prefix = ".".join(s.label for s in scopes if s.is_ns)
                                for tgt in targets:
                                    standalone_attrs.append((ns_prefix, tgt, s_attrs, s_lines))
                                if "scoped grind" in s_attrs:
                                    sg_ln = s_lines.get("scoped grind", inner_line)
                                    norm_sa = " ".join(
                                        f"{stripped[: j + 1]} {' '.join(targets)}".split()
                                    )
                                    standalone_scoped_grinds.append((sg_ln, norm_sa))
                            break
                    j += 1
            continue

        cur, attrs, attr_lines = _consume_attr_blocks(stripped, 0, cmd_line)
        modifiers: set[str] = set()
        while cur < len(stripped):
            while cur < len(stripped) and stripped[cur].isspace():
                cur += 1
            mm = _DECL_MODIFIER_RE.match(stripped[cur:])
            if not mm:
                break
            modifiers.add(mm.group(1))
            cur += mm.end()

        while cur < len(stripped) and stripped[cur].isspace():
            cur += 1
        tail = stripped[cur:]

        m_sc = _SCOPE_KW_RE.match(tail)
        if m_sc:
            kw = m_sc.group(1)
            nl = tail.find("\n", m_sc.end())
            same_line = tail[m_sc.end() : nl] if nl >= 0 else tail[m_sc.end() :]
            arg = same_line.lstrip(" \t")
            m_lbl = LEAN_NAME_RE.match(arg) if (arg and kw != "mutual") else None
            label = m_lbl.group(0) if m_lbl else ""
            outer = scopes[-1]
            pub = False if "private" in modifiers else (outer.is_public or "public" in modifiers)
            is_meta = outer.is_meta or ("meta" in modifiers)
            if kw == "namespace" and label:
                for part in split_scope_name(label):
                    scopes.append(_LeanScope(part, True, pub, is_meta))
            elif kw == "section":
                parts = split_scope_name(label) if label else [""]
                for part in parts:
                    scopes.append(_LeanScope(part, False, pub, is_meta))
            elif kw == "mutual":
                scopes.append(_LeanScope("", False, pub, is_meta))
            elif kw == "end":
                if not label:
                    if len(scopes) > 1:
                        scopes.pop()
                else:
                    parts = split_scope_name(label)
                    count = len(parts)
                    if (
                        count
                        and len(scopes) - 1 >= count
                        and [s.label for s in scopes[-count:]] == parts
                    ):
                        del scopes[-count:]
                    elif len(scopes) > 1:
                        scopes.pop()
            continue

        mkw = _DECL_KW_RE.match(tail)
        if not mkw:
            continue
        kind = mkw.group(1)
        after_kw = tail[mkw.end() :]
        m_name = LEAN_NAME_RE.match(after_kw)
        if not m_name:
            continue
        short_name = m_name.group(0)
        if short_name in ("_", "where"):
            continue

        decl_line = cmd_line + stripped.count("\n", 0, cur)
        outer = scopes[-1]
        is_private = ("private" in modifiers) or (
            not outer.is_public and "public" not in modifiers
        )
        in_meta = outer.is_meta or ("meta" in modifiers)
        ns_prefix = ".".join(s.label for s in scopes if s.is_ns)
        qname = _qualify_lean_name(ns_prefix, short_name)

        def_by_line: int | None = None
        if kind == "def" and not in_meta:
            try:
                sig_start, sig_end = pl.signature_end(tail)
            except ValueError:
                sig_start = sig_end = -1
            if sig_end > sig_start and tail[sig_start:sig_end] == ":=":
                after_assign = tail[sig_end:]
                if _DEF_BY_RE.match(after_assign):
                    by_offset = cur + sig_end + after_assign.find("by")
                    def_by_line = cmd_line + stripped.count("\n", 0, by_offset)

        decls.append(
            _ParsedLeanDecl(
                qname=qname,
                short_name=short_name,
                kind=kind,
                line=decl_line,
                is_private=is_private,
                attrs=frozenset(attrs),
                attr_lines=attr_lines,
                def_by_line=def_by_line,
            )
        )

    # Merge standalone `attribute [...] target` directives onto matching declarations.
    if standalone_attrs and decls:
        by_qname: dict[str, list[int]] = defaultdict(list)
        by_short: dict[str, list[int]] = defaultdict(list)
        for i_d, d in enumerate(decls):
            by_qname[d.qname].append(i_d)
            by_short[d.short_name].append(i_d)
        extra_attrs: dict[int, set[str]] = defaultdict(set)
        extra_lines: dict[int, dict[str, int]] = defaultdict(dict)
        for ns_prefix, tgt, s_attrs, s_lines in standalone_attrs:
            cand_q = _qualify_lean_name(ns_prefix, tgt)
            indices = by_qname.get(cand_q) or by_qname.get(tgt) or by_short.get(tgt) or []
            for i_d in indices:
                extra_attrs[i_d].update(s_attrs)
                for k, ln in s_lines.items():
                    extra_lines[i_d].setdefault(k, ln)
        if extra_attrs:
            merged: list[_ParsedLeanDecl] = []
            for i_d, d in enumerate(decls):
                if i_d in extra_attrs:
                    merged_lines = dict(d.attr_lines)
                    for k, ln in extra_lines[i_d].items():
                        merged_lines.setdefault(k, ln)
                    merged.append(
                        _ParsedLeanDecl(
                            qname=d.qname,
                            short_name=d.short_name,
                            kind=d.kind,
                            line=d.line,
                            is_private=d.is_private,
                            attrs=d.attrs | extra_attrs[i_d],
                            attr_lines=merged_lines,
                            def_by_line=d.def_by_line,
                        )
                    )
                else:
                    merged.append(d)
            decls = merged

    return decls, grind_patterns, standalone_scoped_grinds, code, syntax


def _extract_module_docstrings(text: str, code: str | None = None) -> list[str]:
    docs: list[str] = []
    for start, end in comment_spans(text, code):
        if text[start : start + 3] == "/-!":
            docs.append(text[start:end])
    return docs


def _has_import_all_reason(raw_lines: list[str], lineno: int, mod_doc_blob: str) -> bool:
    """Check inline comment, leading comment above a contiguous `import all` block (matching
    `FrontierLint.lean:hasImportAllReason`), or module docstring mention."""
    idx = lineno - 1
    if 0 <= idx < len(raw_lines) and "--" in raw_lines[idx]:
        return True
    k = idx - 1
    while k >= 0:
        s = raw_lines[k].strip()
        if not s:
            break
        if s.startswith("--"):
            return True
        if re.match(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+all\b", s):
            k -= 1
            continue
        break
    return "import all" in mod_doc_blob


def _attr_preserved(base_attr: str, cur_attrs: frozenset[str]) -> bool:
    if base_attr in cur_attrs:
        return True
    if base_attr == "scoped simp" and "simp" in cur_attrs:
        return True
    if base_attr == "scoped grind" and "grind" in cur_attrs:
        return True
    if base_attr == "scoped fun_prop" and "fun_prop" in cur_attrs:
        return True
    return False


def check_lean_surface_hygiene(root: Path, snap: DiffSnapshot) -> CheckResult:
    """Fast source-only check catching high-frequency `REQUEST_CHANGES` traps on `CslibFrontier/`:
    pure proof-tactic `public import`s, undocumented `import all`, dropped public automation
    attributes or public-to-`private` downgrades on modified declarations, stripped `/-! ... -/`
    or `## Main results` / `## Main definitions` docstrings, tactic-mode `def ... := by` on added
    lines, and unexercised newly added `scoped grind` / `grind_pattern` tags."""
    t0 = time.monotonic()
    lib_files = [
        p
        for p in snap.present_changed
        if p.startswith("CslibFrontier/") and p.endswith(".lean")
    ]
    if not lib_files:
        return CheckResult(
            name="lean-surface-hygiene",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no library Lean files added or modified",
            advisory=True,
        )

    added_lines = _added_line_numbers_by_file(snap.diff_text)
    for rel in snap.untracked:
        if rel.endswith(".lean") and _is_regular_file_in_root(root, rel):
            try:
                added_lines[rel] = set(
                    range(1, len((root / rel).read_text(encoding="utf-8", errors="replace").splitlines()) + 1)
                )
            except OSError:
                pass

    modified_set = set(snap.modified)
    findings: list[str] = []
    added_scoped_grind_sites: list[str] = []
    syntax_cache: dict[str, str] = {}

    for rel in lib_files:
        text = _read_snapshot_text(root, snap, rel)
        if text is None:
            continue
        raw_lines = text.splitlines()
        line_set = added_lines.get(rel, set())
        try:
            cur_decls, cur_gps, cur_sa_grinds, cur_code, cur_syntax = _scan_lean_decls(text)
            cur_mod_docs = _extract_module_docstrings(text, cur_code)
        except ValueError:
            continue
        syntax_cache[rel] = cur_syntax
        mod_doc_blob = "\n".join(cur_mod_docs)

        # Load base declarations once for modified files (used by both diff-tag and regression checks).
        base_by_name: dict[str, list[_ParsedLeanDecl]] = defaultdict(list)
        base_gp_norms: set[str] = set()
        base_sa_grind_norms: set[str] = set()
        base_mod_docs: list[str] = []
        if rel in modified_set:
            base_text = _read_base_text(root, snap, rel)
            if base_text is not None:
                try:
                    base_decls, base_gps, base_sa_grinds, base_code, _ = _scan_lean_decls(base_text)
                    base_mod_docs = _extract_module_docstrings(base_text, base_code)
                except ValueError:
                    base_decls, base_gps, base_sa_grinds = [], [], []
                for bd in base_decls:
                    base_by_name[bd.qname].append(bd)
                base_gp_norms = {norm for _, norm in base_gps}
                base_sa_grind_norms = {norm for _, norm in base_sa_grinds}

        # (a) Pure proof-tactic `public import`s & undocumented `import all` on added lines.
        if line_set:
            defines_tactic = bool(
                _DEFINES_TACTIC_WORD_RE.search(cur_syntax)
                and (
                    ": tactic" in cur_syntax
                    or "simproc " in cur_syntax
                    or "dsimproc " in cur_syntax
                )
            )
            skip_tactic_import = (
                "/Tactic/" in rel
                or "shake: keep-all" in text
                or defines_tactic
            )
            try:
                _, spans = parse_header_spans_text(text, resolve_module_paths=False)
            except AmbiguousHeader:
                spans = []
            for start_off, imp in spans:
                lineno = text.count("\n", 0, start_off) + 1
                if lineno not in line_set:
                    continue
                raw_ln = raw_lines[lineno - 1] if 0 <= lineno - 1 < len(raw_lines) else ""
                if (
                    not skip_tactic_import
                    and imp.is_public
                    and imp.module in PURE_TACTIC_IMPORTS
                    and "shake: keep" not in raw_ln
                ):
                    companion = CSLIB_TACTIC_INIT_COMPANION.get(imp.module)
                    if companion:
                        findings.append(
                            f"[public-tactic-import] {rel}:{lineno}: `public import {imp.module}` "
                            f"leaks a pure proof tactic; demote to plain `import` "
                            f"(or `public import {companion}` for attributes)"
                        )
                    else:
                        findings.append(
                            f"[public-tactic-import] {rel}:{lineno}: `public import {imp.module}` "
                            "leaks a pure proof/deriving tactic; demote to plain `import`"
                        )
                if imp.is_all and not _has_import_all_reason(raw_lines, lineno, mod_doc_blob):
                    findings.append(
                        f"[import-all] {rel}:{lineno}: `import all {imp.module}` lacks a "
                        "justification comment; prefer a public lemma or `@[expose]`"
                    )

        # (b) Tactic-mode `def ... := by` & genuinely newly added `scoped grind` / `grind_pattern`.
        for d in cur_decls:
            if d.def_by_line is not None and (d.line in line_set or d.def_by_line in line_set):
                findings.append(
                    f"[def-by] {rel}:{d.line}: `def {d.short_name} ... := by` uses tactic mode — "
                    "prefer term-mode definitions and avoid shifting proofs into `def` bodies"
                )
            if "scoped grind" in d.attrs:
                tag_ln = d.attr_lines.get("scoped grind", d.line)
                if tag_ln in line_set or d.line in line_set:
                    # Skip pre-existing declarations that already carried `scoped grind` / `grind`.
                    b_matches = base_by_name.get(d.qname) or []
                    already_had = any(
                        "scoped grind" in bd.attrs or "grind" in bd.attrs for bd in b_matches
                    )
                    if not already_had:
                        added_scoped_grind_sites.append(f"{rel}:{tag_ln} (`{d.short_name}`)")
        for gp_ln, gp_norm in cur_gps:
            if gp_ln in line_set and gp_norm not in base_gp_norms:
                added_scoped_grind_sites.append(f"{rel}:{gp_ln} (`scoped grind_pattern`)")
        for sa_ln, sa_norm in cur_sa_grinds:
            if sa_ln in line_set and sa_norm not in base_sa_grind_norms:
                site = f"{rel}:{sa_ln} (`attribute [scoped grind]`)"
                if not any(s.startswith(f"{rel}:{sa_ln} ") for s in added_scoped_grind_sites):
                    added_scoped_grind_sites.append(site)

        # (c) Modified files: dropped public attributes, public->private downgrades, stripped docs.
        if rel in modified_set and (base_by_name or base_mod_docs):
            cur_by_name: dict[str, list[_ParsedLeanDecl]] = defaultdict(list)
            for cd in cur_decls:
                cur_by_name[cd.qname].append(cd)

            for qname, b_list in sorted(base_by_name.items()):
                c_list = cur_by_name.get(qname)
                if len(b_list) != 1 or not c_list or len(c_list) != 1:
                    continue
                bd, cd = b_list[0], c_list[0]
                if bd.is_private:
                    continue
                if cd.is_private:
                    findings.append(
                        f"[visibility-downgrade] {rel}:{cd.line}: pre-existing public "
                        f"`{qname}` narrowed to `private`"
                    )
                elif bd.attrs:
                    dropped = sorted(a for a in bd.attrs if not _attr_preserved(a, cd.attrs))
                    if dropped:
                        tags = ", ".join(f"`@[{a}]`" for a in dropped)
                        findings.append(
                            f"[dropped-attr] {rel}:{cd.line}: pre-existing public "
                            f"`{qname}` dropped attribute(s): {tags}"
                        )

            if "deprecated_module" not in cur_syntax and base_mod_docs:
                if not cur_mod_docs:
                    findings.append(
                        f"[stripped-moddoc] {rel}: module docstring `/-! ... -/` was removed"
                    )
                else:
                    base_doc_blob = "\n".join(base_mod_docs)
                    has_pub_thm = any(
                        not d.is_private and d.kind in ("theorem", "lemma") for d in cur_decls
                    )
                    has_pub_def = any(
                        not d.is_private
                        and d.kind in ("def", "abbrev", "structure", "inductive", "class")
                        for d in cur_decls
                    )
                    if (
                        has_pub_thm
                        and _MAIN_RESULTS_HEADING_RE.search(base_doc_blob)
                        and not _MAIN_RESULTS_HEADING_RE.search(mod_doc_blob)
                    ):
                        findings.append(
                            f"[stripped-moddoc] {rel}: `## Main results` section dropped "
                            "from module docstring"
                        )
                    if (
                        has_pub_def
                        and _MAIN_DEFS_HEADING_RE.search(base_doc_blob)
                        and not _MAIN_DEFS_HEADING_RE.search(mod_doc_blob)
                    ):
                        findings.append(
                            f"[stripped-moddoc] {rel}: `## Main definitions` section dropped "
                            "from module docstring"
                        )

    # (d) Unexercised newly added `scoped grind` / `grind_pattern` tags with 0 `grind` callers.
    if added_scoped_grind_sites:
        has_grind_caller = False
        changed_lean_all = [
            p
            for p in snap.present_changed
            if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
            and p.endswith(".lean")
        ]
        for rel in changed_lean_all:
            syn = syntax_cache.get(rel)
            if syn is None:
                t = _read_snapshot_text(root, snap, rel)
                if t is None:
                    continue
                try:
                    _, syn = masks(t)
                except ValueError:
                    continue
            body_no_attrs = _strip_attr_brackets(syn)
            if _GRIND_CALL_RE.search(body_no_attrs):
                has_grind_caller = True
                break
        if not has_grind_caller:
            sample = ", ".join(added_scoped_grind_sites[:5])
            extra = (
                f" (+{len(added_scoped_grind_sites) - 5} more)"
                if len(added_scoped_grind_sites) > 5
                else ""
            )
            findings.append(
                f"[unexercised-grind] added {len(added_scoped_grind_sites)} `scoped grind` / "
                f"`grind_pattern` tag(s) ({sample}{extra}) with 0 `grind` tactic invocations "
                "in changed Lean files — verify paying callers or drop dead tags"
            )

    if findings:
        return CheckResult(
            name="lean-surface-hygiene",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=f"{len(findings)} source-only Lean surface advisory finding(s)",
            details=tuple(findings[:25]),
            advisory=True,
        )
    return CheckResult(
        name="lean-surface-hygiene",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=f"clean across {len(lib_files)} library Lean file(s)",
        advisory=True,
    )


def _is_meta_dir_path(rel: str) -> bool:
    return rel == "AGENTS.md" or rel.startswith(_META_DIR_PREFIXES)


def _diff_line_deltas_by_file(
    diff_text: str, root: Path, untracked: tuple[str, ...]
) -> dict[str, tuple[int, int]]:
    """Return `{rel: (insertions, deletions)}` across `diff_text` plus untracked files."""
    counts: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    cur_file: str | None = None
    rem_old = 0
    rem_new = 0
    for line in diff_text.splitlines():
        if rem_old > 0 or rem_new > 0:
            if line.startswith("+"):
                if cur_file is not None:
                    counts[cur_file][0] += 1
                if rem_new > 0:
                    rem_new -= 1
            elif line.startswith("-"):
                if cur_file is not None:
                    counts[cur_file][1] += 1
                if rem_old > 0:
                    rem_old -= 1
            elif line.startswith(" "):
                if rem_old > 0:
                    rem_old -= 1
                if rem_new > 0:
                    rem_new -= 1
            elif line.startswith("\\"):
                continue
            elif line.startswith("diff --git "):
                rem_old = 0
                rem_new = 0
                cur_file = None
            continue

        if line.startswith("diff --git "):
            cur_file = None
        elif line.startswith("--- a/"):
            cur_file = line[6:].removesuffix("\t")
        elif line.startswith("+++ b/"):
            cur_file = line[6:].removesuffix("\t")
        elif line.startswith("@@ "):
            hm = _HUNK_HEADER_RE.match(line)
            if hm:
                rem_old = 1 if hm.group(2) is None else int(hm.group(2))
                rem_new = 1 if hm.group(4) is None else int(hm.group(4))

    for rel in untracked:
        if _is_regular_file_in_root(root, rel):
            try:
                n = len((root / rel).read_text(encoding="utf-8", errors="replace").splitlines())
            except OSError:
                n = 0
            counts[rel][0] += n
    return {k: (v[0], v[1]) for k, v in counts.items()}


def check_meta_dir_guard(root: Path, snap: DiffSnapshot) -> CheckResult:
    """Measure exact net diff across `#13224` meta-directory paths (`scripts/`, `tools/`,
    `policy/`, `AGENTS.md`, `.agents/`) and surface a non-blocking maintainer sign-off note when
    net-positive (`policy/workflow.md`)."""
    t0 = time.monotonic()
    meta_files = [p for p in snap.all_changed if _is_meta_dir_path(p)]
    if not meta_files:
        return CheckResult(
            name="meta-dir-guard",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no #13224 meta-directory files changed",
        )

    deltas = _diff_line_deltas_by_file(snap.diff_text, root, snap.untracked)
    total_ins = sum(deltas.get(p, (0, 0))[0] for p in meta_files)
    total_del = sum(deltas.get(p, (0, 0))[1] for p in meta_files)
    net = total_ins - total_del
    if net > 0:
        breakdown = [
            f"`{p}` (+{deltas.get(p, (0, 0))[0]}/-{deltas.get(p, (0, 0))[1]})"
            for p in meta_files[:8]
        ]
        if len(meta_files) > 8:
            breakdown.append(f"+{len(meta_files) - 8} more")
        return CheckResult(
            name="meta-dir-guard",
            status="PASS",
            duration_s=time.monotonic() - t0,
            summary=(
                f"net +{net} lines (+{total_ins}/-{total_del}) across {len(meta_files)} "
                "#13224 meta-dir file(s) — human maintainer sign-off required before queueing"
            ),
            details=(
                f"Net-positive diff (+{net} lines) under `#13224` meta-directories "
                "(`scripts/`, `tools/`, `policy/`, `AGENTS.md`, `.agents/`): do not enqueue "
                "without explicit human maintainer authorization unless covered by the "
                "necessary-fix exception (`policy/workflow.md`).",
                "Touched meta-dir files: " + ", ".join(breakdown),
            ),
        )
    return CheckResult(
        name="meta-dir-guard",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=(
            f"net {net} lines (+{total_ins}/-{total_del}) across {len(meta_files)} "
            "#13224 meta-dir file(s) (net-zero/net-negative)"
        ),
    )


def _normalize_md_link_path(md_rel: str, target: str) -> str | None:
    """Lexically resolve `target` relative to `md_rel` without touching the filesystem.

    Returns a clean repo-relative POSIX path (`""` for repo root), or `None` if it escapes root.
    """
    if target.startswith("/"):
        norm = posixpath.normpath(target.lstrip("/"))
    else:
        parent = posixpath.dirname(md_rel)
        norm = posixpath.normpath(posixpath.join(parent, target) if parent else target)
    if norm == ".":
        return ""
    if norm == ".." or norm.startswith("../"):
        return None
    return norm


def _target_exists_in_snapshot(
    root: Path, snap: DiffSnapshot, target_rel: str
) -> bool:
    norm = target_rel.rstrip("/")
    if not norm:
        return True
    if snap.head_ref is not None:
        rev = snap.head_sha or snap.head_ref
        proc = _git(root, "cat-file", "-e", f"{rev}:{norm}")
        return proc.returncode == 0
    candidate = root / norm
    try:
        resolved = candidate.resolve()
        if not resolved.is_relative_to(root.resolve()):
            return False
    except OSError:
        return False
    return candidate.exists()


def check_markdown_local_links(root: Path, snap: DiffSnapshot) -> CheckResult:
    """Verify relative local file links on added lines of changed non-`manual/` Markdown files,
    reusing `check_hygiene.DOC_INLINE_RE` for CommonMark escapes, math spans, code spans, and
    optional quoted titles, plus lexical path normalization isolated from working-tree symlinks."""
    t0 = time.monotonic()
    md_files = [
        p
        for p in snap.present_changed
        if p.endswith(".md") and not p.startswith(("manual/", ".lake/"))
    ]
    if not md_files:
        return CheckResult(
            name="markdown-local-links",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no non-manual Markdown files added or modified",
        )

    added_lines = _added_line_numbers_by_file(snap.diff_text)
    for rel in snap.untracked:
        if rel.endswith(".md") and _is_regular_file_in_root(root, rel):
            try:
                added_lines[rel] = set(
                    range(1, len((root / rel).read_text(encoding="utf-8", errors="replace").splitlines()) + 1)
                )
            except OSError:
                pass

    broken: list[str] = []
    for rel in md_files:
        text = _read_snapshot_text(root, snap, rel)
        if text is None:
            continue
        line_set = added_lines.get(rel, set())
        if not line_set:
            continue
        fence_char: str | None = None
        fence_len = 0
        for lineno, raw_line in enumerate(text.splitlines(), 1):
            if fence_char is not None:
                # CommonMark closing fence: only optional trailing spaces/tabs after fence chars.
                if re.match(
                    rf"^[ \t]*{re.escape(fence_char)}{{{fence_len},}}[ \t]*$", raw_line
                ):
                    fence_char = None
                continue
            fm = _MD_FENCE_OPEN_RE.match(raw_line)
            if fm:
                fence_tok = fm.group(1) or fm.group(2)
                fence_char = fence_tok[0]
                fence_len = len(fence_tok)
                continue
            if lineno not in line_set:
                continue
            for lm in ch.DOC_INLINE_RE.finditer(raw_line):
                if not lm.group("link"):
                    continue
                raw_target = (lm.group("angle_target") or lm.group("target") or "").strip()
                if not raw_target or raw_target.startswith(
                    ("#", "http://", "https://", "mailto:", "ftp://", "{")
                ):
                    continue
                target = raw_target.split("#", 1)[0].split("?", 1)[0]
                target = unquote(target).strip()
                if not target or any(ch_c in target for ch_c in ("{", "}", "*")):
                    continue
                rel_path = _normalize_md_link_path(rel, target)
                if rel_path is None:
                    broken.append(
                        f"{rel}:{lineno}: relative link escapes repo root (`{raw_target}`)"
                    )
                    continue
                if not _target_exists_in_snapshot(root, snap, rel_path):
                    broken.append(f"{rel}:{lineno}: broken local link `{raw_target}`")

    if broken:
        return CheckResult(
            name="markdown-local-links",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(broken)} broken local Markdown link(s)",
            details=tuple(broken[:25]),
        )
    return CheckResult(
        name="markdown-local-links",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=f"verified local links across {len(md_files)} Markdown file(s)",
    )


# --- Check 4: Parallel chained repository checks ------------------------------------------------


@dataclass(frozen=True)
class RepoCheckSpec:
    name: str
    cmd: tuple[str, ...]
    advisory: bool = False
    skip_reason: str | None = None
    extra_advisories: tuple[str, ...] = ()


def _lean_outputs_skip_reason(
    root: Path,
    base: str,
    untracked: tuple[str, ...],
    roots: tuple[str, ...],
    *,
    need_ilean: bool,
) -> str | None:
    """Reuse `full_check._changed_outputs_skip_reason` and also verify untracked Lean files."""
    reason = fc._changed_outputs_skip_reason(root, base, roots, need_ilean=need_ilean)
    if reason is not None:
        return reason
    prefixes = tuple(r.rstrip("/") + "/" for r in roots)
    lib_dir = root / ".lake/build/lib/lean"
    stale: list[str] = []
    for rel_str in untracked:
        if not rel_str.endswith(".lean") or not rel_str.startswith(prefixes):
            continue
        if not _is_regular_file_in_root(root, rel_str):
            continue
        src = root / rel_str
        try:
            src_mtime = src.stat().st_mtime_ns
        except OSError:
            continue
        rel = Path(rel_str)
        olean = lib_dir / rel.with_suffix(".olean")
        required = [olean]
        server = Path(f"{olean}.server")
        private = Path(f"{olean}.private")
        if os.path.lexists(server) or os.path.lexists(private):
            required.extend((server, private))
        if need_ilean:
            required.append(lib_dir / rel.with_suffix(".ilean"))
        if any(not p.is_file() or p.stat().st_mtime_ns < src_mtime for p in required):
            stale.append(rel_str)
    if stale:
        return (
            f"missing or stale build outputs for {len(stale)} untracked module(s), "
            f"e.g. {stale[0]}; rebuild changed modules first"
        )
    return None


def parse_proof_lengths_highlights(stdout: str) -> dict[str, list[Any]]:
    """Extract >100L standalone proofs, >100L single-use private split chains, and secondary
    notices (semicolon packing, long unnamed examples, per-file summaries) from
    `scripts/proof_lengths.py --base ...` output."""
    standalone_over_100: list[dict[str, Any]] = []
    standalone_61_to_100: list[dict[str, Any]] = []
    splits_over_100: list[dict[str, Any]] = []
    splits_61_to_100: list[dict[str, Any]] = []
    semicolon_packed: list[str] = []
    long_examples: list[str] = []
    per_file_summary: list[str] = []
    seen_standalone: set[tuple[str, str]] = set()
    section = ""
    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("### "):
            section = line.lower()
            continue
        if section.startswith("### per-file proof-body summary"):
            if line.startswith("|---") or line.startswith("| File |"):
                continue
            if line.startswith("| ") and line.endswith(" |"):
                cells = [c.strip() for c in line.strip("|").split("|")]
                if len(cells) >= 3:
                    per_file_summary.append(f"{cells[0]}: {cells[1]} ({cells[2]})")
            elif line.startswith("Net proof-body lines") or line.startswith("Note:"):
                per_file_summary.append(line)
            continue
        if not line.startswith("- "):
            continue
        if section.startswith("### long-proof notice") or section.startswith(
            "### compression-pass target"
        ):
            m = _LONG_PROOF_BULLET_RE.match(line)
            if m:
                n = int(m.group(1))
                key = (m.group(3), m.group(2))
                if key in seen_standalone:
                    continue
                seen_standalone.add(key)
                entry = {"lines": n, "name": m.group(2), "location": m.group(3)}
                target = (
                    standalone_over_100
                    if n > PROOF_HIGHLIGHT_THRESHOLD
                    else standalone_61_to_100
                )
                target.append(entry)
        elif section.startswith("### single-use private proof-split notice"):
            m = _PRIVATE_SPLIT_BULLET_RE.match(line)
            if m:
                combined_n = int(m.group(2))
                entry = {
                    "body_lines": int(m.group(1)),
                    "combined_lines": combined_n,
                    "helpers": m.group(3),
                    "name": m.group(4),
                    "location": m.group(5),
                }
                target = (
                    splits_over_100
                    if combined_n > PROOF_HIGHLIGHT_THRESHOLD
                    else splits_61_to_100
                )
                target.append(entry)
        elif section.startswith("### semicolon-packing notice"):
            semicolon_packed.append(line[2:].strip())
        elif section.startswith("### long unnamed example"):
            long_examples.append(line[2:].strip())
    return {
        "standalone_over_100": standalone_over_100,
        "standalone_61_to_100": standalone_61_to_100,
        "private_splits_over_100": splits_over_100,
        "private_splits_61_to_100": splits_61_to_100,
        "semicolon_packed": semicolon_packed,
        "long_examples": long_examples,
        "per_file_summary": per_file_summary,
    }


def plan_repo_checks(
    root: Path,
    snap: DiffSnapshot,
    *,
    all_checks: bool = False,
    with_lean: bool = False,
    body_file_path: Path | None = None,
) -> list[RepoCheckSpec]:
    """Select fast repository checks applicable to `snap` (or all with `all_checks=True`).

    When `with_lean=True`, also plans `proof-copies` and freshness-gated compiled checks
    (`parallel_defs.py` for definitions & `--theorems`, and all four `frontier_lint.py` modes),
    reusing `scripts/full_check.py`'s freshness checks so stale `.lake` outputs skip cleanly.
    """
    changed = snap.all_changed
    present = snap.present_changed
    py = sys.executable
    is_commit_mode = snap.head_ref is not None
    head_target = snap.head_sha or snap.head_ref

    changed_lean_lib = [
        p for p in changed if p.startswith("CslibFrontier/") and p.endswith(".lean")
    ]
    present_lean_hygiene = [
        p
        for p in present
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
        and (is_commit_mode or _is_regular_file_in_root(root, p))
    ]
    added_lean_hygiene = [
        p
        for p in snap.added
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
    ]
    changed_lean_any = [
        p
        for p in changed
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
    ]
    untracked_lean_any = [
        p
        for p in snap.untracked
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
        and _is_regular_file_in_root(root, p)
    ]
    changed_foundations = [
        p for p in changed if p.startswith("CslibFrontier/Foundations/") and p.endswith(".lean")
    ]
    changed_results = [p for p in changed if p.startswith("CslibFrontierResults/")]
    changed_bib = any(is_bib_path(p) or sf.is_sources_path(p) for p in changed)
    changed_manual = any(p.startswith("manual/") for p in changed)
    changed_enc_base = "scripts/encoding_readability_baseline.json" in changed
    changed_metadata = any(
        p in ("AGENTS.md", "ROADMAP.md")
        or is_bib_path(p)
        or p.startswith("roadmap/")
        or is_subtree_agents_md(p)
        for p in changed
    )

    specs: list[RepoCheckSpec] = []

    def add(
        name: str,
        script: str,
        args: list[str],
        *,
        advisory: bool = False,
        supports_ref: bool = False,
        skip_reason: str | None = None,
        extra_advisories: tuple[str, ...] = (),
    ) -> None:
        script_path = root / "scripts" / script
        if not script_path.is_file():
            specs.append(
                RepoCheckSpec(
                    name=name,
                    cmd=(),
                    advisory=advisory,
                    skip_reason=f"script not found: scripts/{script}",
                )
            )
            return
        if is_commit_mode and not supports_ref:
            specs.append(
                RepoCheckSpec(
                    name=name,
                    cmd=(),
                    advisory=advisory,
                    skip_reason=(
                        f"skipped under --head ({snap.head_ref}): "
                        f"`scripts/{script}` inspects working tree only"
                    ),
                )
            )
            return
        if skip_reason is not None:
            specs.append(
                RepoCheckSpec(
                    name=name,
                    cmd=(),
                    advisory=advisory,
                    skip_reason=skip_reason,
                )
            )
            return
        cmd_args = list(args)
        if is_commit_mode and supports_ref and head_target is not None:
            cmd_args.extend(["--ref", head_target])
        specs.append(
            RepoCheckSpec(
                name=name,
                cmd=(py, "-B", str(script_path), *cmd_args),
                advisory=advisory,
                extra_advisories=extra_advisories,
            )
        )

    base_arg = snap.merge_base

    if present_lean_hygiene:
        add("hygiene-changed", "check_hygiene.py", ["--check-simp", *present_lean_hygiene])
    if all_checks or changed_metadata:
        add("hygiene-metadata", "check_hygiene.py", ["--check-metadata"])
    if all_checks or added_lean_hygiene:
        add(
            "hygiene-added-lines",
            "check_hygiene.py",
            ["--added-only", "--base", base_arg, "--max-lines", "2000", "--lines-only"],
        )
    if all_checks or changed_lean_lib:
        add("root-namespaces", "check_root_namespaces.py", ["--base", base_arg])
    if all_checks or changed_lean_any:
        add(
            "changed-files",
            "check_changed_files.py",
            ["--base", base_arg, "--source-only"],
        )
    if all_checks or changed_lean_lib or changed_enc_base:
        add("encoding-readability", "check_encoding_readability.py", ["--base", base_arg])
    if all_checks or changed_foundations:
        add("foundations-layering", "check_foundations_layering.py", ["--base", base_arg])
    if all_checks or changed_lean_lib:
        add(
            "hub-impact",
            "check_hub_impact.py",
            ["--base", base_arg],
            advisory=True,
            supports_ref=True,
        )
    if all_checks or changed_lean_any:
        untracked_note: tuple[str, ...] = ()
        if not is_commit_mode and untracked_lean_any:
            untracked_note = (
                f"Untracked Lean file(s) ({len(untracked_lean_any)}, e.g. "
                f"`{untracked_lean_any[0]}`) are ignored by `proof_lengths.py --base`; "
                "run `git add -N` to include them.",
            )
        add(
            "proof-lengths",
            "proof_lengths.py",
            ["--base", base_arg],
            advisory=True,
            supports_ref=True,
            extra_advisories=untracked_note,
        )
    if all_checks or changed_results or changed_bib or changed_lean_lib:
        add("results-registry", "results_registry.py", ["--from-source"])
    if all_checks or changed_bib or changed_results or changed_lean_lib:
        add("bib-sources", "check_bib_sources.py", ["--check"])
    if all_checks or changed_manual:
        add("operator-manual", "check_operator_manual.py", [])
    if body_file_path is not None:
        pr_names_skip = (
            None
            if is_commit_mode or (root / ".lake/packages").is_dir()
            else (
                "no .lake/packages; external Mathlib/Cslib name resolution requires "
                ".lake/packages"
            )
        )
        add(
            "pr-names",
            "check_pr_names.py",
            ["--file", str(body_file_path), "--base", base_arg],
            advisory=True,
            skip_reason=pr_names_skip,
        )

    if with_lean:
        if all_checks or changed_lean_lib:
            add("proof-copies", "proof_copies.py", ["--base", base_arg], advisory=True)

            if is_commit_mode:
                pd_skip: str | None = None  # handled by supports_ref=False
            elif not (root / ".lake/packages").is_dir() or not (
                root / ".lake/build/lib/lean"
            ).is_dir():
                pd_skip = "no .lake/packages or .lake/build/lib/lean; build changed modules first"
            else:
                pd_skip = _lean_outputs_skip_reason(
                    root, base_arg, snap.untracked, ("CslibFrontier",), need_ilean=False
                )
            add(
                "parallel-defs",
                "parallel_defs.py",
                ["--base", base_arg, "--no-build-check"],
                advisory=True,
                skip_reason=pd_skip,
            )
            add(
                "parallel-theorems",
                "parallel_defs.py",
                ["--theorems", "--base", base_arg, "--no-build-check"],
                advisory=True,
                skip_reason=pd_skip,
            )

        if all_checks or changed_lean_any:
            if is_commit_mode:
                fl_skip: str | None = None  # handled by supports_ref=False
            elif not (root / ".lake/build/lib/lean").is_dir():
                fl_skip = "no .lake/build/lib/lean; build changed modules first"
            elif not fc._has_fresh_frontier_lint(root):
                fl_skip = (
                    "no current .lake/build/bin/frontier_lint; run `lake build @/frontier_lint`"
                )
            else:
                fl_skip = _lean_outputs_skip_reason(
                    root,
                    base_arg,
                    snap.untracked,
                    ("CslibFrontier", "CslibFrontierTests"),
                    need_ilean=True,
                )
            if all_checks or changed_lean_lib:
                add(
                    "frontier-lint-tactics",
                    "frontier_lint.py",
                    ["tactics", "--base", base_arg],
                    advisory=True,
                    skip_reason=fl_skip,
                )
            add(
                "frontier-lint-dead-code",
                "frontier_lint.py",
                ["dead-code", "--base", base_arg],
                advisory=False,
                skip_reason=fl_skip,
            )
            add(
                "frontier-lint-pure-imports",
                "frontier_lint.py",
                ["dead-code", "--pure-imports", "--base", base_arg],
                advisory=True,
                skip_reason=fl_skip,
            )
            if all_checks or changed_lean_lib:
                add(
                    "frontier-lint-projections",
                    "frontier_lint.py",
                    ["projections", "--base", base_arg],
                    advisory=False,
                    skip_reason=fl_skip,
                )

    return specs


def _advisory_is_skipped(name: str, output: str) -> bool:
    if name in (
        "proof-copies",
        "parallel-defs",
        "parallel-theorems",
        "frontier-lint-tactics",
        "frontier-lint-pure-imports",
    ):
        return bool(_ADVISORY_SKIP_LINE_RE.search(output))
    return False


def _advisory_has_findings(name: str, output: str) -> bool:
    low = output.lower()
    if name == "pr-names":
        if _PR_NAMES_ALL_OK_RE.search(low):
            return False
        bullets = [ln.strip() for ln in output.splitlines() if ln.strip().startswith("- `")]
        if bullets:
            return any(": declared at the base `" not in b for b in bullets)
        return True
    if name == "hub-impact":
        return bool(_HUB_IMPACT_HIT_RE.search(low)) or not _HUB_IMPACT_CLEAN_RE.search(low)
    if name == "proof-lengths":
        has_zero_long = _ZERO_LONG_PROOFS_RE.search(low) is not None
        has_extra_notice = any(k in low for k in _PROOF_LENGTHS_EXTRA_NOTICES)
        return (not has_zero_long) or has_extra_notice
    if name == "proof-copies":
        return not (
            "no repeated proof block in the" in low
            or "no `cslibfrontier/` file added or modified" in low
        )
    if name == "parallel-defs":
        if "incomplete comparison:" in low:
            return True
        return not (
            "no candidate parallel definitions" in low
            or "no `cslibfrontier/` definitions added or modified" in low
        )
    if name == "parallel-theorems":
        if "incomplete comparison:" in low:
            return True
        return not (
            "no theorem among the" in low
            or "no `cslibfrontier/` theorems added or modified" in low
        )
    if name == "frontier-lint-tactics":
        if (
            "incomplete coverage" in low
            or "no `cslibfrontier/` files were completely scanned" in low
        ):
            return True
        return not (
            "no tactic-adoption or hygiene findings" in low
            or "no `cslibfrontier/` file added or modified" in low
            or "no added or modified lines in `cslibfrontier/`" in low
        )
    if name == "frontier-lint-pure-imports":
        if "incomplete coverage" in low:
            return True
        return not (
            "no newly unused private or pure-lemma imports" in low
            or "no checked lean file added or modified" in low
        )
    return False


def _extract_json_errors(stdout: str) -> list[str]:
    stripped = stdout.strip()
    if not stripped.startswith("{"):
        return []
    try:
        obj = json.loads(stripped)
    except json.JSONDecodeError:
        return []
    if isinstance(obj, dict) and isinstance(obj.get("errors"), list):
        return [str(e) for e in obj["errors"] if str(e).strip()]
    return []


def _first_meaningful_line(stdout: str, stderr: str, *, fallback: str = "ok") -> str:
    stripped_out = stdout.strip()
    if not stderr.strip() and stripped_out.startswith("{"):
        try:
            obj = json.loads(stripped_out)
            if isinstance(obj, dict) and "status" in obj:
                extra = ""
                if "manual_documents" in obj:
                    extra = f" ({obj['manual_documents']} manual documents)"
                return f"{obj['status']}{extra}"
        except json.JSONDecodeError:
            pass
    for stream in (stderr, stdout):
        for raw in stream.splitlines():
            s = raw.strip()
            if not s or s in ("{", "}") or s.startswith("### "):
                continue
            return s[:140]
    return fallback


def _advisory_summary_line(name: str, stdout: str) -> str:
    if name == "proof-lengths":
        low = stdout.lower()
        if _ZERO_LONG_PROOFS_RE.search(low):
            lines = stdout.splitlines()
            for idx, raw in enumerate(lines):
                if any(k in raw.lower() for k in _PROOF_LENGTHS_EXTRA_NOTICES):
                    for nxt in lines[idx + 1:]:
                        s = nxt.strip()
                        if s and not s.startswith("### "):
                            return s[:140]
                    return raw.lstrip("# ").strip()[:140]
    return _first_meaningful_line(stdout, "")


def _format_proof_lengths_result(
    stdout: str,
    combined: str,
    detail_lines: tuple[str, ...],
    extra_advisories: tuple[str, ...],
    dt: float,
) -> CheckResult:
    """Format `proof-lengths` output with explicit >100L standalone & private-split highlights
    while preserving secondary notices (semicolon packing, long examples, per-file summary)."""
    hl = parse_proof_lengths_highlights(stdout)
    over_100 = hl["standalone_over_100"]
    splits_100 = hl["private_splits_over_100"]
    mid_long = hl["standalone_61_to_100"]
    mid_splits = hl["private_splits_61_to_100"]
    semi_packed = hl["semicolon_packed"]
    long_ex = hl["long_examples"]
    per_file = hl["per_file_summary"]

    has_pl_findings = _advisory_has_findings("proof-lengths", combined)
    if not has_pl_findings and not extra_advisories:
        return CheckResult(
            name="proof-lengths",
            status="PASS",
            duration_s=dt,
            summary=_first_meaningful_line(stdout, ""),
            advisory=True,
        )

    highlighted: list[str] = []
    for item in over_100:
        highlighted.append(
            f"[>100L standalone] {item['location']}: `{item['name']}` ({item['lines']}L)"
        )
    for item in splits_100:
        highlighted.append(
            f"[>100L private-split] {item['location']}: `{item['name']}` "
            f"({item['body_lines']}L caller, {item['combined_lines']}L combined with "
            f"{item['helpers']})"
        )
    for item in mid_long:
        highlighted.append(f"[61-100L] {item['location']}: `{item['name']}` ({item['lines']}L)")
    for item in mid_splits:
        highlighted.append(
            f"[61-100L private-split] {item['location']}: `{item['name']}` "
            f"({item['body_lines']}L caller, {item['combined_lines']}L combined)"
        )
    for item in semi_packed:
        highlighted.append(f"[semicolon-packing] {item}")
    for item in long_ex:
        highlighted.append(f"[long-example] {item}")
    for item in per_file:
        highlighted.append(f"[per-file summary] {item}")

    parts: list[str] = []
    if over_100:
        parts.append(f"{len(over_100)} standalone >100L")
    if splits_100:
        parts.append(f"{len(splits_100)} private-split >100L")
    if mid_long:
        parts.append(f"{len(mid_long)} proof(s) 61-100L")
    if mid_splits:
        parts.append(f"{len(mid_splits)} private-split 61-100L")
    if semi_packed:
        parts.append(f"{len(semi_packed)} semicolon-packed proof(s)")
    if long_ex:
        parts.append(f"{len(long_ex)} long unnamed example(s)")
    if per_file:
        parts.append("per-file proof-body summary")

    if has_pl_findings and not highlighted:
        highlighted.extend(detail_lines)
        parts.append(_advisory_summary_line("proof-lengths", stdout))
    highlighted.extend(extra_advisories)
    if extra_advisories:
        parts.append("untracked Lean file(s) ignored")
    summary_body = ", ".join(parts) if parts else _advisory_summary_line("proof-lengths", stdout)
    return CheckResult(
        name="proof-lengths",
        status="WARN",
        duration_s=dt,
        summary=f"advisory notice: {summary_body}",
        details=tuple(highlighted[:20]),
        advisory=True,
    )


def _run_repo_check(root: Path, spec: RepoCheckSpec) -> CheckResult:
    if spec.skip_reason is not None:
        return CheckResult(
            name=spec.name,
            status="SKIP",
            duration_s=0.0,
            summary=spec.skip_reason,
            advisory=spec.advisory,
        )
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            spec.cmd,
            cwd=root,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=REPO_CHECK_TIMEOUT_S,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        dt = time.monotonic() - t0
        return CheckResult(
            name=spec.name,
            status="FAIL",
            duration_s=dt,
            summary=f"execution error: {exc}",
            details=(str(exc),),
            advisory=spec.advisory,
        )
    dt = time.monotonic() - t0
    combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
    detail_lines = tuple(line for line in combined.splitlines() if line.strip())[:20]
    if proc.returncode != 0:
        json_errors = _extract_json_errors(proc.stdout)
        fail_details = tuple(json_errors[:20]) if json_errors else detail_lines
        fail_summary = (
            json_errors[0][:140]
            if json_errors
            else _first_meaningful_line(
                proc.stdout, proc.stderr, fallback=f"exited with status {proc.returncode}"
            )
        )
        return CheckResult(
            name=spec.name,
            status="FAIL",
            duration_s=dt,
            summary=fail_summary,
            details=fail_details,
            advisory=spec.advisory,
        )
    if spec.advisory and _advisory_is_skipped(spec.name, combined):
        return CheckResult(
            name=spec.name,
            status="SKIP",
            duration_s=dt,
            summary=_first_meaningful_line(proc.stdout, proc.stderr, fallback="skipped"),
            details=detail_lines,
            advisory=True,
        )
    if spec.name == "proof-lengths":
        return _format_proof_lengths_result(
            proc.stdout, combined, detail_lines, spec.extra_advisories, dt
        )
    if spec.advisory and (_advisory_has_findings(spec.name, combined) or spec.extra_advisories):
        return CheckResult(
            name=spec.name,
            status="WARN",
            duration_s=dt,
            summary=f"advisory notice: {_advisory_summary_line(spec.name, proc.stdout)}",
            details=tuple((*spec.extra_advisories, *detail_lines))[:20],
            advisory=True,
        )
    return CheckResult(
        name=spec.name,
        status="PASS",
        duration_s=dt,
        summary=_first_meaningful_line(proc.stdout, ""),
        advisory=spec.advisory,
    )


def run_repo_checks(
    root: Path, specs: list[RepoCheckSpec], *, jobs: int = 4
) -> list[CheckResult]:
    if not specs:
        return []
    workers = max(1, min(jobs, len(specs)))
    by_name: dict[str, CheckResult] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(_run_repo_check, root, spec): spec.name for spec in specs}
        for fut in as_completed(futures):
            res = fut.result()
            by_name[res.name] = res
    return [by_name[spec.name] for spec in specs]


# --- Formatting & CLI ---------------------------------------------------------------------------


def _evaluate_passed(results: list[CheckResult], *, strict: bool = False) -> bool:
    if any(r.status == "FAIL" for r in results):
        return False
    return not (strict and any(r.status == "WARN" for r in results))


def _collect_highlights(results: list[CheckResult]) -> dict[str, Any]:
    by_name = {r.name: r for r in results}
    pl_res = by_name.get("proof-lengths")
    pl_details = pl_res.details if pl_res is not None else ()
    scope = by_name.get("scope-coherence")
    surface = by_name.get("lean-surface-hygiene")
    surface_details = surface.details if surface is not None else ()
    meta = by_name.get("meta-dir-guard")
    meta_signoff = bool(
        meta is not None
        and any("Net-positive diff" in d for d in meta.details)
    )
    return {
        "standalone_proofs_over_100": [
            d for d in pl_details if d.startswith("[>100L standalone] ")
        ],
        "private_split_chains_over_100": [
            d for d in pl_details if d.startswith("[>100L private-split] ")
        ],
        "mixed_entries_advisory": bool(
            scope is not None
            and any("CslibFrontierResults/Entries/" in d for d in scope.details)
        ),
        "lean_surface_findings": list(surface_details),
        "meta_dir_signoff_required": meta_signoff,
    }


def _escape_cell(text: str, max_len: int = 110) -> str:
    compact = " ".join(text.split())
    if len(compact) > max_len:
        compact = compact[: max_len - 1] + "…"
    return compact.replace("|", "\\|")


def render_markdown(
    snap: DiffSnapshot,
    results: list[CheckResult],
    elapsed_s: float,
    *,
    strict: bool = False,
    with_lean: bool = False,
) -> str:
    passed = _evaluate_passed(results, strict=strict)
    verdict = "PASS" if passed else "FAIL"
    strict_tag = ", strict" if strict else ""
    disclaimer = PREFLIGHT_WITH_LEAN_DISCLAIMER if with_lean else PREFLIGHT_DISCLAIMER
    counts = {
        k: sum(1 for r in results if r.status == k)
        for k in ("PASS", "WARN", "FAIL", "SKIP")
    }
    if snap.head_ref is not None:
        head_short = (snap.head_sha or snap.head_ref)[:10]
        target_line = (
            f"- **Ref:** `{snap.branch}` (`{head_short}`) "
            f"against `{snap.base_ref}` (`{snap.merge_base[:10]}`)"
        )
    else:
        target_line = (
            f"- **Branch:** `{snap.branch}` against `{snap.base_ref}` (`{snap.merge_base[:10]}`)"
        )
    lines = [
        f"### PR Preflight Check: **{verdict}** ({elapsed_s:.2f}s{strict_tag})",
        "",
        target_line,
        f"- **Diff:** {len(snap.commits)} commit(s), {len(snap.all_changed)} file(s) "
        f"(+{len(snap.added)} ~{len(snap.modified)} -{len(snap.deleted)})",
        f"- **Summary:** {counts['PASS']} pass, {counts['WARN']} warn, "
        f"{counts['FAIL']} fail, {counts['SKIP']} skip",
        "",
        "| Check | Status | Time | Summary |",
        "|---|---|---|---|",
    ]
    for r in results:
        lines.append(
            f"| `{r.name}` | **{r.status}** | {r.duration_s:.2f}s | {_escape_cell(r.summary)} |"
        )

    flagged = [r for r in results if r.status in ("FAIL", "WARN") and r.details]
    if flagged:
        lines.extend(["", "#### Findings", ""])
        for r in flagged:
            lines.append(f"- **`{r.name}` ({r.status}):**")
            for item in r.details[:12]:
                lines.append(f"  - {' '.join(item.splitlines())}")
            if len(r.details) > 12:
                lines.append(f"  - … +{len(r.details) - 12} more line(s)")

    notes = [r for r in results if r.status == "PASS" and r.details]
    if notes:
        lines.extend(["", "#### Advisory notes (non-blocking)", ""])
        for r in notes:
            lines.append(f"- **`{r.name}` (NOTE):**")
            for item in r.details[:12]:
                lines.append(f"  - {' '.join(item.splitlines())}")

    lines.extend(["", f"_{disclaimer}_"])
    return "\n".join(lines) + "\n"


def render_json_payload(
    snap: DiffSnapshot,
    results: list[CheckResult],
    elapsed_s: float,
    *,
    strict: bool = False,
    with_lean: bool = False,
) -> dict[str, Any]:
    passed = _evaluate_passed(results, strict=strict)
    disclaimer = PREFLIGHT_WITH_LEAN_DISCLAIMER if with_lean else PREFLIGHT_DISCLAIMER
    return {
        "schema_version": SCHEMA_VERSION,
        "passed": passed,
        "strict": strict,
        "elapsed_s": round(elapsed_s, 3),
        "base": snap.base_ref,
        "merge_base": snap.merge_base,
        "head_ref": snap.head_ref,
        "head_sha": snap.head_sha,
        "branch": snap.branch,
        "is_dirty": snap.is_dirty,
        "commit_count": len(snap.commits),
        "changed_files": {
            "added": list(snap.added),
            "modified": list(snap.modified),
            "deleted": list(snap.deleted),
        },
        "counts": {
            "pass": sum(1 for r in results if r.status == "PASS"),
            "warn": sum(1 for r in results if r.status == "WARN"),
            "fail": sum(1 for r in results if r.status == "FAIL"),
            "skip": sum(1 for r in results if r.status == "SKIP"),
        },
        "highlights": _collect_highlights(results),
        "disclaimer": disclaimer,
        "checks": [r.to_dict() for r in results],
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Fast pre-push preflight gate catching common mechanical REQUEST_CHANGES traps."
        ),
        epilog=PREFLIGHT_DISCLAIMER,
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="trusted repository root checkout (default: checkout containing this script)",
    )
    parser.add_argument(
        "--base",
        default="origin/main",
        help="comparison base ref (default: origin/main)",
    )
    parser.add_argument(
        "--head",
        default=None,
        help=(
            "optional committed ref to inspect via git blobs instead of the working tree "
            "(working-tree-only repo scripts are reported as SKIP)"
        ),
    )
    parser.add_argument(
        "--title",
        default=None,
        help="planned PR title to check against CI format and diff",
    )
    parser.add_argument(
        "--body-file",
        default=None,
        help="path to planned PR description Markdown file ('-' for stdin)",
    )
    parser.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=4,
        help="parallel worker threads for chained repository checks (default: 4)",
    )
    parser.add_argument(
        "--require-clean",
        action="store_true",
        help="fail (instead of warn) on uncommitted changes or committing on main",
    )
    parser.add_argument(
        "--require-body",
        action="store_true",
        help="fail if --body-file is omitted on a library PR",
    )
    parser.add_argument(
        "--require-noreply",
        action="store_true",
        help=(
            "require author/committer emails to use @users.noreply.github.com "
            "(allowing GitHub web-flow committer noreply@github.com)"
        ),
    )
    parser.add_argument(
        "--strict-scope",
        action="store_true",
        help="fail (instead of warn) when touching unrelated top-level CslibFrontier/ areas",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="fail (exit 1) if any check reports WARN in addition to FAIL",
    )
    parser.add_argument(
        "--with-lean",
        action="store_true",
        help=(
            "also run `proof_copies.py` and freshness-gated compiled checks "
            "(`parallel_defs.py` defs/theorems and all four `frontier_lint.py` modes)"
        ),
    )
    parser.add_argument(
        "--stack-depth",
        type=int,
        default=None,
        help="declared open stacked-PR layer depth (>= 1; fails if > --max-stack-depth)",
    )
    parser.add_argument(
        "--max-stack-depth",
        type=int,
        default=DEFAULT_MAX_STACK_DEPTH,
        help=f"maximum allowed open stacked layers (>= 1; default: {DEFAULT_MAX_STACK_DEPTH})",
    )
    checks_group = parser.add_mutually_exclusive_group()
    checks_group.add_argument(
        "--skip-repo-checks",
        action="store_true",
        help="skip chained repository subprocess checks (run only local git/body/marker checks)",
    )
    checks_group.add_argument(
        "--all-repo-checks",
        action="store_true",
        help="run all chained repository checks regardless of which directories changed",
    )
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument(
        "--markdown", action="store_true", help="emit Markdown summary table (default)"
    )
    fmt.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="write rendered report to FILE in addition to stdout",
    )
    return parser


def _read_body_file(spec: str | None) -> str | None:
    if spec is None:
        return None
    if spec == "-":
        try:
            return sys.stdin.read()
        except (OSError, UnicodeDecodeError) as exc:
            raise PreflightError(f"cannot read --body-file from stdin: {exc}") from exc
    path = Path(spec)
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise PreflightError(f"cannot read --body-file {spec!r}: {exc}") from exc


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if args.stack_depth is not None and args.stack_depth < 1:
        parser.error("--stack-depth must be at least 1")
    if args.max_stack_depth < 1:
        parser.error("--max-stack-depth must be at least 1")
    if args.with_lean and args.skip_repo_checks:
        parser.error("--with-lean cannot be combined with --skip-repo-checks")
    root = args.root.resolve()
    t_start = time.monotonic()
    temp_body_path: Path | None = None

    try:
        body_text = _read_body_file(args.body_file)
        body_file_path: Path | None = None
        if args.body_file is not None:
            if args.body_file == "-":
                with tempfile.NamedTemporaryFile(
                    "w",
                    prefix="pr-preflight-body-",
                    suffix=".md",
                    encoding="utf-8",
                    delete=False,
                ) as fh:
                    fh.write(body_text or "")
                    temp_body_path = Path(fh.name)
                body_file_path = temp_body_path
            else:
                body_file_path = Path(args.body_file).resolve()

        snap = collect_diff_snapshot(root, args.base, head_ref=args.head)
        corpus = _searchable_diff_corpus(root, snap)

        results: list[CheckResult] = [
            check_branch_sanity(snap, require_clean=args.require_clean),
            check_title_alignment(args.title, snap, corpus),
            check_body_alignment(body_text, snap, corpus),
            check_quality_pass_gate(body_text, snap, require_body=args.require_body),
            check_scope_coherence(
                root,
                snap,
                body_text,
                strict_scope=args.strict_scope,
                stack_depth=args.stack_depth,
                max_stack_depth=args.max_stack_depth,
            ),
            check_identity_hygiene(root, snap, require_noreply=args.require_noreply),
            check_conflict_and_forbidden_markers(root, snap),
            check_lean_surface_hygiene(root, snap),
            check_meta_dir_guard(root, snap),
            check_markdown_local_links(root, snap),
        ]

        if not args.skip_repo_checks and snap.all_changed:
            specs = plan_repo_checks(
                root,
                snap,
                all_checks=args.all_repo_checks,
                with_lean=args.with_lean,
                body_file_path=body_file_path,
            )
            results.extend(run_repo_checks(root, specs, jobs=args.jobs))

        elapsed = time.monotonic() - t_start
        rendered = (
            json.dumps(
                render_json_payload(
                    snap, results, elapsed, strict=args.strict, with_lean=args.with_lean
                ),
                indent=2,
                sort_keys=True,
            )
            + "\n"
            if args.json
            else render_markdown(
                snap, results, elapsed, strict=args.strict, with_lean=args.with_lean
            )
        )
        if args.output is not None:
            try:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(rendered, encoding="utf-8")
            except OSError as exc:
                raise PreflightError(f"cannot write --output {args.output}: {exc}") from exc
        sys.stdout.write(rendered)
        return 0 if _evaluate_passed(results, strict=args.strict) else 1
    except PreflightError as exc:
        print(f"pr_preflight: error: {exc}", file=sys.stderr)
        return 2
    finally:
        if temp_body_path is not None:
            temp_body_path.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
