#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Run independent read-only post-build Lean checks in parallel with shared scans and budgets.

After `lake build` finishes, CI and `scripts/full_check.py` run a suite of read-only
post-build audits against the compiled `.olean`/`.ilean` outputs. This orchestrator:

1. Verifies build output freshness once upfront (unless `--no-build-check` is passed) instead of
   re-running `lake build --no-build` in each child audit.
2. Runs one shared `scripts/SecurityPremises.lean --bundle` scan whenever two or more of the
   security-premises / reduction-witnesses / hardness-assumptions audits are active, and one
   shared `scripts/ExportResults.lean` export whenever both hardness-assumptions and result
   registry checks are active, eliminating redundant full-library `.olean` scans.
3. Schedules shared producers and checks longest-first (LPT) under worker, Lean-subprocess
   concurrency, and estimated memory budgets. Buffers subprocess output to prevent
   interleaving, preserves GitHub Actions
   `::notice` annotations and exact exit-code gating, and tears down active process groups on
   cancellation.

Usage: python3 -B scripts/ci/run_post_build.py [--base REF] [--event EVENT]
           [--workers N] [--lean-workers N] [--memory-budget-gib N] [--no-build-check]
Exit status: 0 when every selected check succeeds, 1 otherwise.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from typing import Sequence, TextIO

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_hardness_assumptions as cha  # noqa: E402
import check_reduction_witnesses as crw  # noqa: E402
import check_security_premises as csp  # noqa: E402
import lean_outputs as lo  # noqa: E402
import lean_source  # noqa: E402

KNOWN_EVENTS = frozenset({"pull_request", "merge_group", "push", "workflow_dispatch", "local"})
ALL_EVENTS = KNOWN_EVENTS
NON_PUSH_EVENTS = frozenset({"pull_request", "merge_group", "workflow_dispatch", "local"})
PR_AND_LOCAL = frozenset({"pull_request", "local"})
PR_MG_AND_LOCAL = frozenset({"pull_request", "merge_group", "local"})
NON_PR_CI_EVENTS = frozenset({"merge_group", "push", "workflow_dispatch"})
BASE_PLACEHOLDER = "{BASE}"
# Native `security_premises` detaches needed metadata per module and frees `.olean` regions
# immediately (~2.3 GiB peak RSS; <4 GiB under interpreted fallback). Weight at 4 GiB so it
# overlaps safely with `check_axioms` (6 GiB) or lightweight checks under a 10 GiB budget.
SCAN_WEIGHT_GIB = 4
SECURITY_BUNDLE_KEY = "security_bundle"
RESULTS_EXPORT_KEY = "results_export"

# Files and prefixes that require a whole-library `check_axioms` scan even on `pull_request`.
FULL_AXIOM_SCAN_TRIGGERS = frozenset({
    ".github/workflows/lean_action_ci.yml",
    "scripts/CheckAxioms.lean",
    "scripts/ci/comparison_base.sh",
    "scripts/ci/run_post_build.py",
    "CslibFrontierTests/Axioms.lean",
    "lakefile.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
})
FULL_AXIOM_SCAN_PREFIXES = ("CslibFrontier/Tactic/",)

# Conservative pattern for Lean metaprograms, syntax/macro/notation commands, simprocs, and
# attribute-registered elaborators whose edits can affect axioms in unmodified downstream
# modules re-elaborated by `lake build` (aligned with `scripts/lean_outputs.py`).
_METAPROGRAM_RE = re.compile(
    r"(?:^|[\s;])(?:"
    r"macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|"
    r"simproc|dsimproc|builtin_simproc|builtin_dsimproc|simproc_decl|dsimproc_decl|"
    r"notation|notation3|infix|infixl|infixr|prefix|postfix|"
    r"initialize|builtin_initialize|"
    r"register_simp_attr|register_tactic_extension|declare_aesop_rule_sets"
    r")\b"
    r"|\bmeta\s+"
    r"|\b(?:addDecl|addAndCompile)\b"
    r"|(?:@|attribute[ \t]*)\[(?:[^\[\]]|\[[^\[\]]*\])*\b(?:"
    r"tactic|builtin_tactic|term_elab|builtin_term_elab|command_elab|builtin_command_elab|"
    r"macro|builtin_macro|simproc|dsimproc|builtin_simproc|builtin_dsimproc|"
    r"app_delab|builtin_app_delab|delab|builtin_delab|app_unexpander|builtin_app_unexpander|"
    r"unexpander"
    r")\b",
    re.M,
)


@dataclass(frozen=True)
class Check:
    """One read-only post-build check managed by the parallel runner."""

    name: str
    command: tuple[str, ...]
    events: frozenset[str]
    needs_base: bool = False
    memory_weight_gib: int = 1
    est_seconds: int = 10
    lean_heavy: bool = False
    uses_lake_exe: bool = False
    build_targets: tuple[str, ...] = ()
    security_scan_kind: str | None = None
    uses_results_export: bool = False


# Canonical order matches the former serial sequence in `.github/workflows/lean_action_ci.yml`
# and `scripts/full_check.py` so deterministic output replay stays familiar to contributors.
CHECKS: tuple[Check, ...] = (
    Check(
        name="Tidy statement ratchet",
        command=("python3", "-B", "scripts/check_tidy_surface.py", "--no-build-check"),
        events=ALL_EVENTS,
        memory_weight_gib=2,
        est_seconds=80,
        lean_heavy=True,
        build_targets=("CslibFrontier",),
    ),
    Check(
        name="Security premise report (changed modules)",
        command=(
            "python3", "-B", "scripts/check_security_premises.py",
            "--base", BASE_PLACEHOLDER, "--advisory", "--no-build-check",
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=SCAN_WEIGHT_GIB,
        est_seconds=83,
        lean_heavy=True,
        build_targets=("CslibFrontier",),
        security_scan_kind="premises",
    ),
    Check(
        name="Reduction witness ratchet (changed modules)",
        command=(
            "python3", "-B", "scripts/check_reduction_witnesses.py",
            "--base", BASE_PLACEHOLDER, "--no-build-check",
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=SCAN_WEIGHT_GIB,
        est_seconds=91,
        lean_heavy=True,
        build_targets=("CslibFrontier",),
        security_scan_kind="reductions",
    ),
    Check(
        name="Named assumptions (whole library)",
        command=("python3", "-B", "scripts/check_hardness_assumptions.py", "--no-build-check"),
        events=NON_PUSH_EVENTS,
        memory_weight_gib=SCAN_WEIGHT_GIB,
        est_seconds=30,
        lean_heavy=True,
        build_targets=("CslibFrontier", "CslibFrontierResults"),
        security_scan_kind="assumptions",
        uses_results_export=True,
    ),
    Check(
        name="Result registry references",
        command=(
            "python3", "-B", "scripts/results_registry.py",
            "--compiled", "--no-build-check",
        ),
        events=ALL_EVENTS,
        memory_weight_gib=2,
        est_seconds=20,
        lean_heavy=True,
        build_targets=("CslibFrontier", "CslibFrontierResults"),
        uses_results_export=True,
    ),
    Check(
        name="Changed-file lints",
        command=(
            "python3", "-B", "scripts/check_changed_files.py",
            "--base", BASE_PLACEHOLDER, "--no-build-check",
        ),
        events=PR_MG_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=40,
        build_targets=("CslibFrontier", "CslibFrontierTests"),
    ),
    # `frontier_lint.py` may fall back to `lake exe frontier_lint` when the cached binary is
    # absent, older than `scripts/FrontierLint.lean`, or exits 2; serialize it with
    # `checkInitImports` via `uses_lake_exe=True` so at most one `lake exe` can run at a time.
    Check(
        name="Dead code (changed files)",
        command=(
            "python3", "-B", "scripts/frontier_lint.py",
            "dead-code", "--base", BASE_PLACEHOLDER,
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=8,
        uses_lake_exe=True,
    ),
    Check(
        name="Projection chain ratchet (changed modules)",
        command=(
            "python3", "-B", "scripts/frontier_lint.py",
            "projections", "--base", BASE_PLACEHOLDER,
        ),
        events=PR_AND_LOCAL,
        needs_base=True,
        memory_weight_gib=1,
        est_seconds=1,
        uses_lake_exe=True,
    ),
    Check(
        name="Projection chain report",
        command=("python3", "-B", "scripts/frontier_lint.py", "projections", "--report"),
        events=NON_PR_CI_EVENTS,
        memory_weight_gib=1,
        est_seconds=16,
        uses_lake_exe=True,
    ),
    Check(
        name="checkInitImports",
        command=("lake", "exe", "checkInitImports"),
        events=ALL_EVENTS,
        memory_weight_gib=3,
        est_seconds=65,
        lean_heavy=True,
        uses_lake_exe=True,
    ),
    Check(
        name="check_axioms",
        command=("lake", "exe", "check_axioms"),
        events=ALL_EVENTS,
        memory_weight_gib=6,
        est_seconds=260,
        lean_heavy=True,
        uses_lake_exe=True,
    ),
)


@dataclass(frozen=True)
class CheckResult:
    name: str
    command: tuple[str, ...]
    returncode: int
    duration: float
    stdout: str
    stderr: str


@dataclass(frozen=True)
class _Task:
    """One scheduled unit of work (either a shared producer or an individual check)."""

    task_id: str
    name: str
    command: tuple[str, ...]
    memory_weight_gib: int
    est_seconds: int
    lean_heavy: bool
    uses_lake_exe: bool = False
    is_producer: bool = False
    check_index: int | None = None
    deps: frozenset[str] = frozenset()
    stdin_text: str | None = None
    write_stdout_to: Path | None = None


def normalize_event(event: str | None = None) -> str:
    """Resolve the active execution mode (`local` outside CI; fail-closed on unknown CI events)."""
    raw = (event if event is not None else os.environ.get("GITHUB_EVENT_NAME", "")).strip()
    if not raw:
        return "local"
    if raw in KNOWN_EVENTS:
        return raw
    # Unknown CI events match the former `!= 'pull_request'` / `!= 'push'` workflow predicates.
    return "workflow_dispatch"


def detect_total_memory_gib(meminfo_path: Path = Path("/proc/meminfo")) -> float | None:
    """Read host total RAM in GiB from `/proc/meminfo`, or return `None` when unavailable."""
    try:
        for line in meminfo_path.read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                fields = line.split()
                if len(fields) >= 2:
                    return int(fields[1]) / (1024 * 1024)
    except (OSError, ValueError):
        return None
    return None


def _env_positive_int(name: str) -> int | None:
    raw = os.environ.get(name, "").strip()
    if not raw:
        return None
    try:
        value = int(raw)
    except ValueError as exc:
        raise ValueError(f"{name} must be a positive integer, got {raw!r}") from exc
    if value < 1:
        raise ValueError(f"{name} must be at least 1, got {value}")
    return value


def default_workers() -> int:
    override = _env_positive_int("POST_BUILD_WORKERS")
    if override is not None:
        return override
    return min(os.cpu_count() or 4, 8)


def default_lean_workers() -> int:
    """Cap concurrent Lean `.olean`-scanning subprocesses to avoid 4-vCPU page-cache thrashing."""
    override = _env_positive_int("POST_BUILD_LEAN_WORKERS")
    if override is not None:
        return override
    return 2


def default_memory_budget_gib(meminfo_path: Path = Path("/proc/meminfo")) -> int:
    """Reserve ~35% of host RAM for the OS page cache and kernel overhead."""
    override = _env_positive_int("POST_BUILD_MEMORY_BUDGET_GIB")
    if override is not None:
        return override
    total = detect_total_memory_gib(meminfo_path)
    if total is None:
        return 10
    return max(3, int(total * 0.65))


def force_full_ci() -> bool:
    """Return True when `FORCE_FULL_CI` requests full whole-library post-build audits."""
    return os.environ.get("FORCE_FULL_CI", "").strip().lower() in {"1", "true"}


def detect_changed_files(root: Path, base: str) -> tuple[str, ...] | None:
    """Return sorted repo-relative changed paths against `base`, or `None` on git failure.

    Includes added, modified, deleted, type-changed, and untracked files so callers can fail
    closed whenever a change could affect a gated audit.
    """
    base_str = base.strip()
    if not base_str:
        return None
    try:
        resolved = subprocess.run(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{base_str}^{{commit}}"],
            cwd=root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        if resolved.returncode != 0 or not resolved.stdout.strip():
            return None
        base_commit = resolved.stdout.strip()
        mb = subprocess.run(
            ["git", "merge-base", base_commit, "HEAD"],
            cwd=root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        cmp_base = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_commit
        diff = subprocess.run(
            ["git", "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", cmp_base, "--"],
            cwd=root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        if diff.returncode != 0:
            return None
        untracked = subprocess.run(
            ["git", "ls-files", "--others", "--exclude-standard", "-z"],
            cwd=root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        if untracked.returncode != 0:
            return None
    except (OSError, subprocess.SubprocessError):
        return None
    paths = {
        p for p in diff.stdout.split("\0") if p
    } | {
        p for p in untracked.stdout.split("\0") if p
    }
    return tuple(sorted(paths))


def _file_defines_metaprogram(path: Path) -> bool:
    """Return True if `path` defines Lean macros/elaborators/syntax/metaprograms (fail-closed)."""
    if not path.exists():
        return False
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return True
    try:
        masked = lean_source.masks(text)[1]
    except ValueError:
        masked = text
    return _METAPROGRAM_RE.search(masked) is not None


def needs_full_axiom_scan(changed_files: Sequence[str] | None, root: Path = ROOT) -> bool:
    """Return True if `changed_files` requires a whole-library `check_axioms` scan (fail-closed)."""
    if force_full_ci() or changed_files is None or not changed_files:
        return True
    for path in changed_files:
        if path in FULL_AXIOM_SCAN_TRIGGERS or path.startswith(FULL_AXIOM_SCAN_PREFIXES):
            return True
        if path.startswith("CslibFrontier/") and path.endswith(".lean"):
            if _file_defines_metaprogram(root / path):
                return True
    return False


def changed_axiom_modules(changed_files: Sequence[str], root: Path = ROOT) -> tuple[str, ...]:
    """Return sorted existing `CslibFrontier.*` Lean module names touched by `changed_files`."""
    modules: set[str] = set()
    for path in changed_files:
        if not (path.startswith("CslibFrontier/") and path.endswith(".lean")):
            continue
        if (root / path).is_file():
            modules.add(".".join(Path(path).with_suffix("").parts))
    return tuple(sorted(modules))


def select_checks(
    event: str | None,
    base: str | None,
    checks: Sequence[Check] = CHECKS,
    *,
    changed_files: Sequence[str] | None = None,
    root: Path = ROOT,
    skip_check_axioms: bool = False,
) -> list[tuple[Check, tuple[str, ...]]]:
    """Select the checks for `event` and substitute `{BASE}` into each base-comparing command."""
    mode = normalize_event(event)
    base_str = (base or "").strip()
    skip_axioms = mode == "pull_request" and skip_check_axioms and not force_full_ci()
    if mode == "pull_request" and not skip_axioms and changed_files is not None:
        if not needs_full_axiom_scan(changed_files, root=root):
            skip_axioms = not changed_axiom_modules(changed_files, root=root)
    selected: list[tuple[Check, tuple[str, ...]]] = []
    for check in checks:
        if mode not in check.events:
            continue
        if skip_axioms and check.name == "check_axioms":
            continue
        if check.needs_base and not base_str:
            raise ValueError(f"{check.name!r} requires a non-empty --base for event {mode!r}")
        resolved = tuple(base_str if token == BASE_PLACEHOLDER else token for token in check.command)
        selected.append((check, resolved))
    return selected


def required_build_targets(
    selected: Sequence[tuple[Check, tuple[str, ...]]],
) -> tuple[str, ...]:
    """Deduplicated Lake build targets needed by `selected`, in declaration order."""
    return tuple(dict.fromkeys(target for check, _ in selected for target in check.build_targets))


def build_outputs_current(targets: tuple[str, ...], root: Path = ROOT) -> bool:
    """Verify once upfront that the compiled outputs for `targets` are present and current."""
    if root.resolve() == ROOT.resolve():
        return lo.lake_outputs_current(targets)
    try:
        return subprocess.run(
            ["lake", "build", "--no-build", *targets],
            cwd=root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
        ).returncode == 0
    except OSError:
        return False


def _plan_tasks(
    selected: Sequence[tuple[Check, tuple[str, ...]]],
    *,
    root: Path,
    tmp_dir: Path,
    use_shared_scans: bool = True,
    axiom_modules: Sequence[str] | None = None,
) -> list[_Task]:
    """Build the DAG of optional shared producers and individual checks."""
    producers: list[_Task] = []
    scan_paths: dict[int, Path] = {}
    results_export_path: Path | None = None
    results_consumers: set[int] = set()
    axiom_modules_file: Path | None = None
    if axiom_modules:
        axiom_modules_file = tmp_dir / "check_axioms_modules.txt"
        axiom_modules_file.write_text("\n".join(axiom_modules) + "\n", encoding="utf-8")

    if use_shared_scans:
        security_by_kind: dict[str, int] = {}
        for idx, (check, _) in enumerate(selected):
            if check.security_scan_kind is not None:
                security_by_kind[check.security_scan_kind] = idx

        # Only bundle when 2+ security checks share the library `.olean` scan.
        if len(security_by_kind) >= 2:
            bundled_kinds = dict(security_by_kind)
            via_lines: list[str] = []
            if "reductions" in bundled_kinds:
                baseline_path = root / crw.BASELINE_REL
                if baseline_path.exists():
                    try:
                        baseline = crw.load_baseline(baseline_path)
                        via_lines = crw.via_requests(baseline)
                    except (SystemExit, ValueError, OSError):
                        # Leave reductions unbundled so `check_reduction_witnesses.py` reports its
                        # exact native malformed-baseline error without blocking the other checks.
                        bundled_kinds.pop("reductions", None)
                        via_lines = []
            if len(bundled_kinds) >= 2:
                premises_file = tmp_dir / "security_premises.jsonl"
                assumptions_file = tmp_dir / "security_assumptions.jsonl"
                reductions_file = tmp_dir / "security_reductions.jsonl"
                premises_arg = str(premises_file) if "premises" in bundled_kinds else "-"
                assumptions_arg = str(assumptions_file) if "assumptions" in bundled_kinds else "-"
                reductions_arg = str(reductions_file) if "reductions" in bundled_kinds else "-"
                needs_context = "assumptions" in bundled_kinds or "reductions" in bundled_kinds
                upstream = root / ".lake/packages/cslib/.lake/build/lib/lean"
                lib_dir = root / ".lake/build/lib/lean"
                stdin_lines = (
                    (cha.context_modules(upstream) if needs_context else [])
                    + csp.library_modules(root)
                    + via_lines
                )
                producers.append(
                    _Task(
                        task_id=SECURITY_BUNDLE_KEY,
                        name="[shared] SecurityPremises --bundle",
                        command=tuple(
                            csp.security_premises_command(
                                root, str(lib_dir),
                                "--bundle", premises_arg, assumptions_arg, reductions_arg,
                            )
                        ),
                        memory_weight_gib=SCAN_WEIGHT_GIB,
                        est_seconds=85,
                        lean_heavy=True,
                        is_producer=True,
                        stdin_text="\n".join(stdin_lines) + "\n",
                    )
                )
                kind_to_file = {
                    "premises": premises_file,
                    "assumptions": assumptions_file,
                    "reductions": reductions_file,
                }
                for kind, idx in bundled_kinds.items():
                    scan_paths[idx] = kind_to_file[kind]

        results_indices = [
            idx for idx, (check, _) in enumerate(selected) if check.uses_results_export
        ]
        if len(results_indices) >= 2:
            results_export_path = tmp_dir / "results_export.json"
            results_consumers = set(results_indices)
            producers.append(
                _Task(
                    task_id=RESULTS_EXPORT_KEY,
                    name="[shared] ExportResults",
                    command=("lake", "env", "lean", "--run", "scripts/ExportResults.lean"),
                    memory_weight_gib=2,
                    est_seconds=50,
                    lean_heavy=True,
                    is_producer=True,
                    write_stdout_to=results_export_path,
                )
            )

    check_tasks: list[_Task] = []
    for idx, (check, command) in enumerate(selected):
        cmd = list(command)
        deps: set[str] = set()
        mem = check.memory_weight_gib
        est = check.est_seconds
        lean_heavy = check.lean_heavy
        if idx in scan_paths:
            cmd.extend(["--scan-output", str(scan_paths[idx])])
            deps.add(SECURITY_BUNDLE_KEY)
            mem = 1
            est = 1
            lean_heavy = False
        if idx in results_consumers and results_export_path is not None:
            cmd.extend(["--results-export", str(results_export_path)])
            deps.add(RESULTS_EXPORT_KEY)
            if check.security_scan_kind is None:
                # `results_registry.py --compiled` still runs `LeanOutputs.lean` on registered
                # modules, just without `ExportResults.lean` and `lake build --no-build`.
                est = min(est, 20)
        if check.name == "check_axioms" and axiom_modules_file is not None:
            cmd.extend(["--modules-file", str(axiom_modules_file)])
            mem = min(mem, 2)
            est = min(est, 15)
        check_tasks.append(
            _Task(
                task_id=f"check:{idx}",
                name=check.name,
                command=tuple(cmd),
                memory_weight_gib=mem,
                est_seconds=est,
                lean_heavy=lean_heavy,
                uses_lake_exe=check.uses_lake_exe,
                is_producer=False,
                check_index=idx,
                deps=frozenset(deps),
            )
        )
    return producers + check_tasks


def _exec_argv(command: tuple[str, ...]) -> list[str]:
    if command and command[0] == "python3":
        return [sys.executable, *command[1:]]
    return list(command)


def _terminate_process_group(proc: subprocess.Popen[str]) -> None:
    try:
        if os.name != "posix":
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
            return

        # A launcher may exit while a descendant still holds a pipe open in communicate().
        # Probe the owned session's group even after the launcher has been reaped.
        os.killpg(proc.pid, signal.SIGTERM)
        deadline = time.monotonic() + 2
        while time.monotonic() < deadline:
            proc.poll()
            try:
                os.killpg(proc.pid, 0)
            except PermissionError:
                # Darwin can deny a probe while the group exits. Retry within the same
                # grace period and let errors delivering TERM or KILL propagate.
                pass
            time.sleep(0.05)
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def _run_one(
    task: _Task,
    root: Path,
    active_lock: threading.Lock,
    active_procs: set[subprocess.Popen[str]],
    cancelled: threading.Event,
) -> CheckResult:
    if cancelled.is_set():
        return CheckResult(task.name, task.command, 130, 0.0, "", "cancelled before start\n")
    started = time.monotonic()
    popen_kwargs: dict[str, object] = {
        "cwd": root,
        "stdin": subprocess.PIPE if task.stdin_text is not None else subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
        "encoding": "utf-8",
        "errors": "replace",
    }
    if os.name == "posix":
        popen_kwargs["start_new_session"] = True
    try:
        proc = subprocess.Popen(_exec_argv(task.command), **popen_kwargs)
    except OSError as exc:
        program = task.command[0] if task.command else "<empty>"
        return CheckResult(
            name=task.name,
            command=task.command,
            returncode=127 if isinstance(exc, FileNotFoundError) else 1,
            duration=time.monotonic() - started,
            stdout="",
            stderr=f"failed to launch {program}: {exc}\n",
        )
    with active_lock:
        active_procs.add(proc)
        should_cancel = cancelled.is_set()
    if should_cancel:
        _terminate_process_group(proc)
    try:
        stdout, stderr = proc.communicate(input=task.stdin_text)
    finally:
        with active_lock:
            active_procs.discard(proc)
    duration = time.monotonic() - started
    returncode = proc.returncode
    if returncode == 0 and task.write_stdout_to is not None:
        try:
            task.write_stdout_to.write_text(stdout, encoding="utf-8")
            stdout = ""
        except OSError as exc:
            returncode = 1
            stderr = (stderr + "\n" if stderr and not stderr.endswith("\n") else stderr) + (
                f"failed to write {task.write_stdout_to}: {exc}\n"
            )
    return CheckResult(
        name=task.name,
        command=task.command,
        returncode=returncode,
        duration=duration,
        stdout=stdout,
        stderr=stderr,
    )


def _write_block(stream: TextIO, text: str) -> None:
    if not text:
        return
    stream.write(text)
    if not text.endswith("\n"):
        stream.write("\n")


def run_checks(
    selected: Sequence[tuple[Check, tuple[str, ...]]],
    *,
    workers: int | None = None,
    lean_workers: int | None = None,
    memory_budget_gib: int | None = None,
    root: Path = ROOT,
    github_actions: bool | None = None,
    check_build: bool = True,
    use_shared_scans: bool = True,
    axiom_modules: Sequence[str] | None = None,
    out: TextIO = sys.stdout,
    err: TextIO = sys.stderr,
) -> int:
    """Execute `selected` checks in parallel with shared scans and worker/Lean/memory budgets."""
    if not selected:
        err.write("run_post_build: no checks selected\n")
        return 1

    targets = required_build_targets(selected) if check_build else ()
    if targets:
        build_started = time.monotonic()
        ok = build_outputs_current(targets, root)
        build_duration = time.monotonic() - build_started
        target_list = " ".join(targets)
        if not ok:
            err.write(
                f"run_post_build: build outputs are missing or stale; "
                f"run `lake build {target_list}` (or pass --no-build-check)\n"
            )
            err.flush()
            return 1
        out.write(f"ok   {build_duration:6.2f}s  Build freshness check ({target_list})\n")
        out.flush()

    with tempfile.TemporaryDirectory(prefix="cslib-post-build-") as tmp_str:
        tmp_dir = Path(tmp_str)
        if axiom_modules is not None:
            tasks = _plan_tasks(
                selected,
                root=root,
                tmp_dir=tmp_dir,
                use_shared_scans=use_shared_scans,
                axiom_modules=axiom_modules,
            )
        else:
            tasks = _plan_tasks(
                selected, root=root, tmp_dir=tmp_dir, use_shared_scans=use_shared_scans
            )
        max_workers = max(1, min(workers if workers is not None else default_workers(), len(tasks)))
        max_lean = max(
            1,
            min(lean_workers if lean_workers is not None else default_lean_workers(), max_workers),
        )
        budget = max(
            1,
            memory_budget_gib if memory_budget_gib is not None else default_memory_budget_gib(),
        )
        in_gha = (
            github_actions
            if github_actions is not None
            else os.environ.get("GITHUB_ACTIONS") == "true"
        )
        task_by_id = {t.task_id: t for t in tasks}
        producer_ids = [t.task_id for t in tasks if t.is_producer]

        pending = sorted(
            range(len(tasks)),
            key=lambda idx: (
                0 if tasks[idx].is_producer else 1,
                -tasks[idx].est_seconds,
                -tasks[idx].memory_weight_gib,
                idx,
            ),
        )
        active_lock = threading.Lock()
        active_procs: set[subprocess.Popen[str]] = set()
        cancelled = threading.Event()

        def terminate_all() -> None:
            cancelled.set()
            with active_lock:
                snapshot = list(active_procs)
            for proc in snapshot:
                _terminate_process_group(proc)

        started = time.monotonic()
        task_results: dict[str, CheckResult] = {}
        running: dict[Future[CheckResult], _Task] = {}
        used_mem = 0
        used_lean = 0
        used_lake_exe = 0

        def drain_failed_dependents() -> None:
            remaining: list[int] = []
            for idx in pending:
                task = tasks[idx]
                failed_dep = next(
                    (
                        dep for dep in sorted(task.deps)
                        if dep in task_results and task_results[dep].returncode != 0
                    ),
                    None,
                )
                if failed_dep is None:
                    remaining.append(idx)
                    continue
                dep_res = task_results[failed_dep]
                dep_task = task_by_id[failed_dep]
                res = CheckResult(
                    name=task.name,
                    command=task.command,
                    returncode=dep_res.returncode,
                    duration=0.0,
                    stdout="",
                    stderr=(
                        f"skipped because shared producer {dep_task.name} failed "
                        f"(exit {dep_res.returncode})\n"
                    ),
                )
                task_results[task.task_id] = res
                out.write(f"FAIL   0.00s  {res.name} (exit {res.returncode})\n")
                out.flush()
            pending[:] = remaining

        installed_handlers: list[tuple[int, object]] = []

        def handle_signal(signum: int, _frame: object) -> None:
            raise KeyboardInterrupt(f"terminated by signal {signum}")

        pool = ThreadPoolExecutor(max_workers=max_workers)
        try:
            if threading.current_thread() is threading.main_thread():
                for sig in (signal.SIGTERM, signal.SIGINT):
                    installed_handlers.append((sig, signal.signal(sig, handle_signal)))
            while pending or running:
                drain_failed_dependents()
                while len(running) < max_workers and pending:
                    admit_pos = None
                    for pos, idx in enumerate(pending):
                        task = tasks[idx]
                        if not all(
                            dep in task_results and task_results[dep].returncode == 0
                            for dep in task.deps
                        ):
                            continue
                        mem_ok = (used_mem + task.memory_weight_gib <= budget) or not running
                        lean_ok = (not task.lean_heavy) or (used_lean < max_lean) or not running
                        lake_exe_ok = (not task.uses_lake_exe) or (used_lake_exe == 0)
                        if mem_ok and lean_ok and lake_exe_ok:
                            admit_pos = pos
                            break
                    if admit_pos is None:
                        break
                    idx = pending.pop(admit_pos)
                    task = tasks[idx]
                    used_mem += task.memory_weight_gib
                    if task.lean_heavy:
                        used_lean += 1
                    if task.uses_lake_exe:
                        used_lake_exe += 1
                    fut = pool.submit(
                        _run_one, task, root, active_lock, active_procs, cancelled
                    )
                    running[fut] = task
                if not running:
                    if pending:
                        raise RuntimeError(
                            "post-build scheduler stalled with unresolved dependencies: "
                            + ", ".join(tasks[idx].name for idx in pending)
                        )
                    break
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for fut in done:
                    task = running.pop(fut)
                    used_mem -= task.memory_weight_gib
                    if task.lean_heavy:
                        used_lean -= 1
                    if task.uses_lake_exe:
                        used_lake_exe -= 1
                    res = fut.result()
                    task_results[task.task_id] = res
                    if res.returncode == 0:
                        out.write(f"ok   {res.duration:6.2f}s  {res.name}\n")
                    else:
                        out.write(
                            f"FAIL {res.duration:6.2f}s  {res.name} (exit {res.returncode})\n"
                        )
                    out.flush()
        finally:
            # Never acquire the process lock from a signal handler or interrupt cleanup.
            for sig, _ in installed_handlers:
                signal.signal(sig, signal.SIG_IGN)
            try:
                terminate_all()
                pool.shutdown(wait=True)
            finally:
                for sig, previous in installed_handlers:
                    signal.signal(sig, previous)

    wall = time.monotonic() - started
    producer_results = [task_results[pid] for pid in producer_ids if pid in task_results]
    ordered = [task_results[f"check:{idx}"] for idx in range(len(selected))]
    producer_failures = [res for res in producer_results if res.returncode != 0]
    failures = [res for res in ordered if res.returncode != 0]

    for res in producer_results:
        if res.returncode == 0:
            if res.stdout.strip() or res.stderr.strip():
                if in_gha:
                    out.write(f"::group::{res.name} ({res.duration:.2f}s)\n")
                    _write_block(out, res.stdout)
                    _write_block(out, res.stderr)
                    out.write("::endgroup::\n")
                else:
                    out.write(f"--- {res.name} ({res.duration:.2f}s) ---\n")
                    _write_block(out, res.stdout)
                    _write_block(out, res.stderr)
        else:
            err.write(
                f"\n=== FAIL: {res.name} (exit {res.returncode}, {res.duration:.2f}s) ===\n"
            )
            _write_block(err, res.stdout)
            _write_block(err, res.stderr)
            if in_gha:
                out.write(
                    f"::error title={res.name} failed::"
                    f"Shared producer exited with status {res.returncode}; see the Post-build audits log.\n"
                )

    for res in ordered:
        if res.returncode == 0:
            if in_gha:
                out.write(f"::group::{res.name} ({res.duration:.2f}s)\n")
                _write_block(out, res.stdout)
                _write_block(out, res.stderr)
                out.write("::endgroup::\n")
            elif res.stdout.strip() or res.stderr.strip():
                out.write(f"--- {res.name} ({res.duration:.2f}s) ---\n")
                _write_block(out, res.stdout)
                _write_block(out, res.stderr)
        else:
            err.write(
                f"\n=== FAIL: {res.name} (exit {res.returncode}, {res.duration:.2f}s) ===\n"
            )
            _write_block(err, res.stdout)
            _write_block(err, res.stderr)
            if in_gha:
                out.write(
                    f"::error title={res.name} failed::"
                    f"Check exited with status {res.returncode}; see the Post-build audits log.\n"
                )
    out.flush()
    err.flush()

    cpu_sum = sum(res.duration for res in producer_results) + sum(res.duration for res in ordered)
    shared_note = f", {len(producer_results)} shared scan(s)" if producer_results else ""
    out.write(
        f"\nRan {len(ordered)} post-build check(s){shared_note} in {wall:.2f}s "
        f"(serial sum {cpu_sum:.2f}s, {max_workers} worker(s), {max_lean} Lean worker(s), "
        f"{budget} GiB budget): {len(ordered) - len(failures)} ok, {len(failures)} failed.\n"
    )
    out.flush()
    return 1 if (failures or producer_failures) else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--base",
        default="",
        help="comparison commit/ref passed to changed-module checks (empty allowed on push/dispatch)",
    )
    parser.add_argument(
        "--event",
        default=None,
        help="event name override (default: $GITHUB_EVENT_NAME, or `local` when unset)",
    )
    parser.add_argument(
        "-j",
        "--workers",
        type=int,
        default=None,
        help="maximum parallel check subprocesses (default: min(cpus, 8))",
    )
    parser.add_argument(
        "--lean-workers",
        type=int,
        default=None,
        help="maximum concurrent Lean-heavy subprocesses (default: 2)",
    )
    parser.add_argument(
        "--memory-budget-gib",
        type=int,
        default=None,
        help="private-RSS scheduling budget in GiB (default: ~65%% of MemTotal)",
    )
    parser.add_argument(
        "--no-build-check",
        action="store_true",
        help="skip the single upfront `lake build --no-build` freshness check",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root working directory",
    )
    args = parser.parse_args(argv)
    if args.workers is not None and args.workers < 1:
        parser.error("--workers must be at least 1")
    if args.lean_workers is not None and args.lean_workers < 1:
        parser.error("--lean-workers must be at least 1")
    if args.memory_budget_gib is not None and args.memory_budget_gib < 1:
        parser.error("--memory-budget-gib must be at least 1")
    resolved_root = args.root.resolve()
    mode = normalize_event(args.event)
    axiom_modules: tuple[str, ...] | None = None
    skip_check_axioms = False
    if mode == "pull_request" and not force_full_ci():
        changed = detect_changed_files(resolved_root, args.base)
        if not needs_full_axiom_scan(changed, root=resolved_root):
            assert changed is not None
            mods = changed_axiom_modules(changed, root=resolved_root)
            if mods:
                axiom_modules = mods
            else:
                skip_check_axioms = True
                print(
                    "skip   0.00s  check_axioms "
                    "(pull_request adds/modifies no CslibFrontier/*.lean modules)"
                )
    try:
        selected = select_checks(
            args.event, args.base, root=resolved_root, skip_check_axioms=skip_check_axioms
        )
        workers = args.workers if args.workers is not None else default_workers()
        lean_workers = (
            args.lean_workers if args.lean_workers is not None else default_lean_workers()
        )
        budget = (
            args.memory_budget_gib
            if args.memory_budget_gib is not None
            else default_memory_budget_gib()
        )
    except ValueError as exc:
        print(f"run_post_build: {exc}", file=sys.stderr)
        return 1
    return run_checks(
        selected,
        workers=workers,
        lean_workers=lean_workers,
        memory_budget_gib=budget,
        root=resolved_root,
        check_build=not args.no_build_check,
        axiom_modules=axiom_modules,
    )


if __name__ == "__main__":
    raise SystemExit(main())
