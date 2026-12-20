#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unified fast local check entrypoint for cslib-frontier.

Orchestrates existing canonical repository check scripts without reimplementing
their logic. Pure source-only checks run concurrently; compiled Lake/artifact
checks (`--with-lean` or explicit compiled `--only`) run sequentially so Lake
processes never race on `.lake/build`.

  hygiene       Source hygiene, simp discipline, metadata, and 2000-line cap
                (`scripts/check_hygiene.py`)
  axioms        Forbidden `sorry`/`axiom`/`native_decide`/`opaque` scan and TimeM
                ban (`scripts/check_timem.py`; adds `CslibFrontierTests.Axioms`
                build with `--with-lean`)
  docstrings    Doc pins, bibliography cross-index, advisory docstring PR-chatter,
                and Operator's Manual links (`check_docs.py`, `check_bib_sources.py`,
                `check_operator_manual.py`)
  changed-files Changed-file lints (`scripts/check_changed_files.py`)
  encoding      Encoding readability ratchet (`scripts/check_encoding_readability.py`)
  ratchets      Root namespace, Foundations layering, hardness-assumption locator,
                reduction-witness gap, and advisory proof-length checks
  preflight     Branch, title/body, Quality pass, scope, and identity preflight
                (delegating directly to `scripts/pr_preflight.py --skip-repo-checks`)
  frontier-lint Compiled dead-code and projection-chain lints (`--with-lean`)
  parallel-defs Compiled advisory parallel-def and duplicate-theorem scans (`--with-lean`)
  mk-all        Import aggregate verification (`lake exe mk_all --check`, `--with-lean`)

Usage:
  python3 -B scripts/cslib_check.py [--base origin/main] [--only CHECK,...]
      [--skip CHECK,...] [--all] [--with-lean] [--strict] [--json] [-j N]
      [--title "..."] [--body-file FILE]

Exit codes:
  0  All selected checks passed (or skipped cleanly, and no WARN under `--strict`)
  1  One or more checks failed (or warned under `--strict`)
  2  Invalid CLI usage or operational error
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_hygiene import (  # noqa: E402
    CUSTOM_AXIOM_RE,
    FORBIDDEN_TOKEN_RE,
    OPAQUE_DECL,
)
from lean_source import masks  # noqa: E402

SCHEMA_VERSION = 1
DEFAULT_TIMEOUT_S = 180
DEFAULT_JOBS = 4
HYGIENE_LEAN_ROOTS = ("CslibFrontier/", "CslibFrontierTests/")

# Canonical clean-output detectors for advisory scripts that always exit 0.
_PR_CHATTER_CLEAN_RE = re.compile(r"\b0\s+`-- upstream: candidate`\s+module docstring hit")
_PROOF_LENGTHS_CLEAN_RE = re.compile(r"\b0\s+added or lengthened proofs over \d+ lines\b")
_PARALLEL_DEFS_CLEAN_RE = re.compile(
    r"(?:"
    r"No candidate parallel definitions among the \d+ examined declarations\."
    r"|No theorem among the \d+ examined has the statement of another library or dependency theorem\."
    r"|(?:Parallel-definition|Duplicate-statement) notice: no `CslibFrontier/` (?:definitions|theorems) added or modified\."
    r")"
)
_PARALLEL_DEFS_SKIP_RE = re.compile(r"\bnotice skipped:", re.I)


@dataclass(frozen=True)
class CheckSpec:
    name: str
    description: str
    requires_lean: bool = False


CHECK_SPECS: tuple[CheckSpec, ...] = (
    CheckSpec("hygiene", "Source hygiene, simp discipline, metadata, and new-file line cap"),
    CheckSpec("axioms", "Forbidden sorry/axiom/native_decide/opaque & TimeM checks (+ Axioms build with --with-lean)"),
    CheckSpec("docstrings", "Doc pins, bibliography index, advisory PR-chatter, and manual/policy links"),
    CheckSpec("changed-files", "Changed test headers, restatement tests, and @[expose] checks"),
    CheckSpec("encoding", "Encoding readability ratchet on changed modules"),
    CheckSpec("ratchets", "Root-namespace, Foundations-layering, locator/gap ratchets, advisory proof lengths"),
    CheckSpec("preflight", "Branch, title/body, Quality pass, scope, and identity preflight"),
    CheckSpec("frontier-lint", "Compiled dead-code and projection-chain lints", requires_lean=True),
    CheckSpec("parallel-defs", "Compiled advisory parallel-def and duplicate-theorem scans", requires_lean=True),
    CheckSpec("mk-all", "Verify CslibFrontier.lean import aggregate via lake exe mk_all", requires_lean=True),
)
SPEC_BY_NAME: dict[str, CheckSpec] = {spec.name: spec for spec in CHECK_SPECS}

# Deterministic sequential order for checks that invoke Lake or inspect `.lake` outputs.
_LEAN_EXEC_ORDER: tuple[str, ...] = (
    "mk-all",
    "axioms",
    "changed-files",
    "frontier-lint",
    "parallel-defs",
)


@dataclass(frozen=True)
class CommandStep:
    cmd: list[str]
    advisory_clean: Callable[[str], bool] | None = None
    advisory_label: str = ""


@dataclass
class CheckResult:
    name: str
    status: str  # PASS | WARN | FAIL | SKIP
    duration_s: float
    summary: str
    commands: list[list[str]]
    output: str = ""


class CheckError(RuntimeError):
    """Operational or usage error."""


def _is_pr_chatter_clean(output: str) -> bool:
    if not output.strip():
        return True
    return bool(_PR_CHATTER_CLEAN_RE.search(output)) and "::notice" not in output


def _is_proof_lengths_clean(output: str) -> bool:
    if not output.strip():
        return True
    if "::notice" in output or not _PROOF_LENGTHS_CLEAN_RE.search(output):
        return False
    headings = [line.strip() for line in output.splitlines() if line.lstrip().startswith("### ")]
    return all(h == "### Long-proof notice (advisory)" for h in headings)


def _is_parallel_defs_clean(output: str) -> bool:
    if not output.strip():
        return True
    lower = output.lower()
    if _PARALLEL_DEFS_SKIP_RE.search(output) or "incomplete comparison" in lower or "::notice" in output:
        return False
    return bool(_PARALLEL_DEFS_CLEAN_RE.search(output))


def _uses_lake_outputs(spec: CheckSpec, *, with_lean: bool) -> bool:
    """Whether executing `spec` invokes Lake or reads compiled `.lake` outputs."""
    if spec.requires_lean:
        return True
    return with_lean and spec.name in {"axioms", "changed-files"}


def _parse_name_list(values: list[str] | None) -> list[str]:
    names: list[str] = []
    for raw in values or ():
        for part in raw.split(","):
            item = part.strip()
            if item:
                names.append(item)
    return names


def select_checks(
    *,
    only: list[str] | None,
    skip: list[str] | None,
    with_lean: bool,
) -> list[CheckSpec]:
    """Resolve the ordered list of checks to run."""
    only_names = _parse_name_list(only)
    skip_names = set(_parse_name_list(skip))
    unknown = [n for n in (*only_names, *sorted(skip_names)) if n not in SPEC_BY_NAME]
    if unknown:
        valid = ", ".join(SPEC_BY_NAME)
        raise CheckError(f"unknown check name(s): {', '.join(unknown)} (valid: {valid})")
    if only_names:
        wanted = set(only_names)
        selected = [spec for spec in CHECK_SPECS if spec.name in wanted]
    else:
        selected = [spec for spec in CHECK_SPECS if with_lean or not spec.requires_lean]
    return [spec for spec in selected if spec.name not in skip_names]


def collect_changed_files(root: Path, base: str) -> tuple[list[str], list[str]]:
    """Return `(all_changed_rels, existing_hygiene_lean_rels)` relative to `base`."""
    mb = subprocess.run(
        ["git", "merge-base", base, "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    diff_ref = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base
    diff = subprocess.run(
        ["git", "diff", "--name-only", "-z", diff_ref],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if diff.returncode != 0:
        raise CheckError(f"git diff against {base!r} failed: {diff.stderr.strip()}")
    untracked = subprocess.run(
        ["git", "ls-files", "--others", "--exclude-standard", "-z"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if untracked.returncode != 0:
        raise CheckError(f"git ls-files failed: {untracked.stderr.strip()}")
    all_changed = sorted({
        rel for rel in (*diff.stdout.split("\0"), *untracked.stdout.split("\0")) if rel
    })
    hygiene_lean = [
        rel for rel in all_changed
        if rel.endswith(".lean")
        and rel.startswith(HYGIENE_LEAN_ROOTS)
        and (root / rel).is_file()
        and not (root / rel).is_symlink()
    ]
    return all_changed, hygiene_lean


def _all_hygiene_lean_files(root: Path) -> list[str]:
    rels: list[str] = []
    for prefix in HYGIENE_LEAN_ROOTS:
        base_dir = root / prefix.rstrip("/")
        if not base_dir.is_dir():
            continue
        for path in sorted(base_dir.rglob("*.lean")):
            if path.is_file() and not path.is_symlink():
                rels.append(path.relative_to(root).as_posix())
    return rels


def scan_forbidden_axioms(root: Path, rels: list[str]) -> list[str]:
    """Scan `rels` strictly for `sorry`, `native_decide`, custom `axiom`, and library `opaque`."""
    errors: list[str] = []
    for rel in rels:
        path = root / rel
        if not path.is_file():
            continue
        raw = path.read_text(encoding="utf-8")
        _, syntax = masks(raw, interpolate=True)
        if "sorry" in syntax or "native_decide" in syntax:
            for match in FORBIDDEN_TOKEN_RE.finditer(syntax):
                line_no = syntax.count("\n", 0, match.start()) + 1
                errors.append(f"{rel}:{line_no}: forbidden `{match.group(1)}`")
        if "axiom" in syntax:
            for match in CUSTOM_AXIOM_RE.finditer(syntax):
                line_no = syntax.count("\n", 0, match.start()) + 1
                errors.append(f"{rel}:{line_no}: forbidden custom `axiom` declaration")
        if rel.startswith("CslibFrontier/") and "opaque" in syntax:
            for match in OPAQUE_DECL.finditer(syntax):
                line_no = syntax.count("\n", 0, match.end()) + 1
                errors.append(f"{rel}:{line_no}: forbidden `opaque` declaration")
    return errors


def _terminate_process_tree(proc: subprocess.Popen[str]) -> None:
    if os.name == "posix":
        try:
            os.killpg(proc.pid, signal.SIGTERM)
        except ProcessLookupError:
            return
        try:
            proc.wait(timeout=3)
            return
        except subprocess.TimeoutExpired:
            pass
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    else:
        proc.kill()
    try:
        proc.wait(timeout=3)
    except subprocess.TimeoutExpired:
        pass


def _run_cmd(cmd: list[str], *, cwd: Path, timeout_s: int) -> tuple[int, str, str]:
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=(os.name == "posix"),
        )
    except FileNotFoundError as exc:
        return 127, "", f"command not found: {exc}"
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
        return proc.returncode, stdout, stderr
    except subprocess.TimeoutExpired:
        _terminate_process_tree(proc)
        if proc.stdout is not None:
            proc.stdout.close()
        if proc.stderr is not None:
            proc.stderr.close()
        return 124, "", f"timed out after {timeout_s}s: {' '.join(cmd)}"


def _format_output(stdout: str, stderr: str) -> str:
    parts = [p.strip() for p in (stdout, stderr) if p and p.strip()]
    return "\n".join(parts)


def _run_sequence(
    name: str,
    steps: list[CommandStep],
    *,
    root: Path,
    timeout_s: int,
    ok_summary: str,
) -> CheckResult:
    t0 = time.monotonic()
    executed: list[list[str]] = []
    outputs: list[str] = []
    warn_labels: list[str] = []
    for step in steps:
        executed.append(step.cmd)
        rc, out, err = _run_cmd(step.cmd, cwd=root, timeout_s=timeout_s)
        combined = _format_output(out, err)
        if combined:
            outputs.append(combined)
        if rc != 0:
            label = (
                Path(step.cmd[2]).name
                if len(step.cmd) > 2 and step.cmd[0] == sys.executable
                else step.cmd[0]
            )
            return CheckResult(
                name=name,
                status="FAIL",
                duration_s=time.monotonic() - t0,
                summary=f"{label} exited {rc}",
                commands=executed,
                output="\n".join(outputs),
            )
        if step.advisory_clean is not None and not step.advisory_clean(combined):
            warn_labels.append(step.advisory_label or Path(step.cmd[2]).name)
    if warn_labels:
        return CheckResult(
            name=name,
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=f"advisory findings/skips in {', '.join(warn_labels)}",
            commands=executed,
            output="\n".join(outputs),
        )
    return CheckResult(
        name=name,
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=ok_summary,
        commands=executed,
        output="\n".join(outputs),
    )


def _py(root: Path, script_name: str, *args: str) -> list[str]:
    return [sys.executable, "-B", str(root / "scripts" / script_name), *args]


def _run_preflight(
    args: argparse.Namespace,
    *,
    root: Path,
    all_changed: list[str],
) -> CheckResult:
    t0 = time.monotonic()
    explicit_request = bool(
        args.only
        or args.title is not None
        or args.body_file is not None
        or args.require_clean
        or args.require_noreply
        or args.strict_scope
        or args.stack_depth is not None
        or args.max_stack_depth is not None
    )
    if not all_changed and not explicit_request:
        return CheckResult(
            name="preflight",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary=f"no diff relative to `{args.base}` (pass `--only preflight` to force)",
            commands=[],
        )

    cmd = _py(
        root,
        "pr_preflight.py",
        "--root",
        str(root),
        "--base",
        args.base,
        "--skip-repo-checks",
        "--json",
    )
    if args.title is not None:
        cmd.extend(["--title", args.title])
    if args.body_file is not None:
        cmd.extend(["--body-file", str(Path(args.body_file).resolve())])
    if args.strict:
        cmd.append("--strict")
    if args.require_clean:
        cmd.append("--require-clean")
    if args.require_noreply:
        cmd.append("--require-noreply")
    if args.strict_scope:
        cmd.append("--strict-scope")
    if args.stack_depth is not None:
        cmd.extend(["--stack-depth", str(args.stack_depth)])
    if args.max_stack_depth is not None:
        cmd.extend(["--max-stack-depth", str(args.max_stack_depth)])

    rc, out, err = _run_cmd(cmd, cwd=root, timeout_s=args.timeout)
    elapsed = time.monotonic() - t0
    if rc == 2 or not out.strip():
        return CheckResult(
            name="preflight",
            status="FAIL",
            duration_s=elapsed,
            summary=f"pr_preflight.py exited {rc}",
            commands=[cmd],
            output=_format_output(out, err),
        )
    try:
        payload = json.loads(out)
    except json.JSONDecodeError:
        return CheckResult(
            name="preflight",
            status="FAIL" if rc != 0 else "PASS",
            duration_s=elapsed,
            summary=f"pr_preflight.py exited {rc} (non-JSON output)",
            commands=[cmd],
            output=_format_output(out, err),
        )

    subchecks: list[dict[str, Any]] = payload.get("checks", [])
    fails = [c for c in subchecks if c.get("status") == "FAIL"]
    warns = [c for c in subchecks if c.get("status") == "WARN"]
    passes = [c for c in subchecks if c.get("status") == "PASS"]
    detail_lines: list[str] = []
    for item in (*fails, *warns):
        detail_lines.append(f"[{item.get('status')}] {item.get('name')}: {item.get('summary', '')}")
        for line in item.get("details") or ():
            detail_lines.append(f"  - {line}")
    if fails or (rc != 0 and not warns):
        names = ", ".join(c.get("name", "?") for c in fails) or f"exit {rc}"
        return CheckResult(
            name="preflight",
            status="FAIL",
            duration_s=elapsed,
            summary=f"{len(fails)} fail, {len(warns)} warn ({names})",
            commands=[cmd],
            output="\n".join(detail_lines) or _format_output(out, err),
        )
    if warns:
        names = ", ".join(c.get("name", "?") for c in warns)
        return CheckResult(
            name="preflight",
            status="WARN",
            duration_s=elapsed,
            summary=f"{len(passes)} pass, {len(warns)} warn ({names})",
            commands=[cmd],
            output="\n".join(detail_lines),
        )
    return CheckResult(
        name="preflight",
        status="PASS",
        duration_s=elapsed,
        summary=f"{len(passes)} sub-checks passed",
        commands=[cmd],
    )


def _run_axioms(
    args: argparse.Namespace,
    *,
    root: Path,
    hygiene_lean: list[str],
) -> CheckResult:
    t0 = time.monotonic()
    targets = _all_hygiene_lean_files(root) if args.all else hygiene_lean
    bypass_errors = scan_forbidden_axioms(root, targets)
    if bypass_errors:
        return CheckResult(
            name="axioms",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(bypass_errors)} forbidden construct(s) found in Lean sources",
            commands=[],
            output="\n".join(bypass_errors),
        )

    steps = [CommandStep(_py(root, "check_timem.py", "--report"))]
    if args.with_lean:
        steps.append(CommandStep(["lake", "build", "--wfail", "--iofail", "CslibFrontierTests.Axioms"]))
        summary = f"source bypass scan ({len(targets)} file(s)), TimeM ban, and Axioms build passed"
    else:
        scope = f"{len(targets)} Lean file(s)" if targets else "no Lean files changed"
        summary = f"source bypass scan ({scope}) and TimeM ban passed; pass --with-lean for Axioms build"
    res = _run_sequence("axioms", steps, root=root, timeout_s=args.timeout, ok_summary=summary)
    res.duration_s = time.monotonic() - t0
    return res


def execute_check(
    spec: CheckSpec,
    args: argparse.Namespace,
    *,
    root: Path,
    all_changed: list[str],
    hygiene_lean: list[str],
) -> CheckResult:
    """Execute one named check."""
    base = args.base
    name = spec.name
    if name == "hygiene":
        if args.all:
            steps = [
                CommandStep(_py(root, "check_hygiene.py", "--check-simp")),
                CommandStep(
                    _py(root, "check_hygiene.py", "--added-only", "--base", base, "--max-lines", "2000", "--lines-only")
                ),
            ]
            summary = "whole-repo hygiene and 2000-line cap passed"
        else:
            steps = [
                CommandStep(_py(root, "check_hygiene.py", "--check-simp", "--check-metadata", *hygiene_lean)),
                CommandStep(
                    _py(root, "check_hygiene.py", "--added-only", "--base", base, "--max-lines", "2000", "--lines-only")
                ),
            ]
            scope = f"{len(hygiene_lean)} changed Lean file(s) + metadata" if hygiene_lean else "metadata + added-file cap"
            summary = f"hygiene passed ({scope})"
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary=summary)

    if name == "axioms":
        return _run_axioms(args, root=root, hygiene_lean=hygiene_lean)

    if name == "docstrings":
        steps = [
            CommandStep(_py(root, "check_docs.py", "--config-only")),
            CommandStep(_py(root, "check_bib_sources.py", "--check")),
            CommandStep(
                _py(root, "check_docs.py", "--pr-chatter", "--base", base),
                advisory_clean=_is_pr_chatter_clean,
                advisory_label="pr-chatter",
            ),
            CommandStep(_py(root, "check_operator_manual.py")),
        ]
        return _run_sequence(
            name,
            steps,
            root=root,
            timeout_s=args.timeout,
            ok_summary="doc pins, bibliography index, PR-chatter scan, and manual/policy links passed",
        )

    if name == "changed-files":
        cf_args = ["--base", base] if args.with_lean else ["--base", base, "--source-only"]
        steps = [CommandStep(_py(root, "check_changed_files.py", *cf_args))]
        mode = "full" if args.with_lean else "source-only"
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary=f"changed-files ({mode}) passed")

    if name == "encoding":
        steps = [CommandStep(_py(root, "check_encoding_readability.py", "--base", base))]
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary="encoding readability ratchet passed")

    if name == "ratchets":
        steps = [
            CommandStep(_py(root, "check_root_namespaces.py", "--base", base)),
            CommandStep(_py(root, "check_foundations_layering.py", "--base", base)),
            CommandStep(_py(root, "check_hardness_assumptions.py", "--check-locator-ratchet", "--base", base)),
            CommandStep(_py(root, "check_reduction_witnesses.py", "--check-gap-ratchet", "--base", base)),
            CommandStep(
                _py(root, "proof_lengths.py", "--base", base),
                advisory_clean=_is_proof_lengths_clean,
                advisory_label="proof-lengths",
            ),
        ]
        return _run_sequence(
            name,
            steps,
            root=root,
            timeout_s=args.timeout,
            ok_summary="namespace, layering, locator, witness, and proof-length checks passed",
        )

    if name == "preflight":
        return _run_preflight(args, root=root, all_changed=all_changed)

    if name == "frontier-lint":
        steps = [
            CommandStep(_py(root, "frontier_lint.py", "dead-code", "--base", base)),
            CommandStep(_py(root, "frontier_lint.py", "projections", "--base", base)),
        ]
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary="dead-code and projection lints passed")

    if name == "parallel-defs":
        steps = [
            CommandStep(
                _py(root, "parallel_defs.py", "--base", base),
                advisory_clean=_is_parallel_defs_clean,
                advisory_label="parallel-defs",
            ),
            CommandStep(
                _py(root, "parallel_defs.py", "--theorems", "--base", base),
                advisory_clean=_is_parallel_defs_clean,
                advisory_label="duplicate-theorems",
            ),
        ]
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary="parallel-defs and duplicate-theorem scans passed")

    if name == "mk-all":
        steps = [CommandStep(["lake", "exe", "mk_all", "--check"])]
        return _run_sequence(name, steps, root=root, timeout_s=args.timeout, ok_summary="CslibFrontier.lean aggregate matches")

    raise CheckError(f"unhandled check: {name}")


def evaluate_passed(results: list[CheckResult], *, strict: bool) -> bool:
    for res in results:
        if res.status == "FAIL":
            return False
        if strict and res.status == "WARN":
            return False
    return True


def render_text(
    results: list[CheckResult],
    *,
    base: str,
    changed_count: int,
    elapsed: float,
    strict: bool,
    verbose: bool,
) -> str:
    lines = [
        f"cslib-check (base={base}, changed={changed_count}, {elapsed:.2f}s)",
        "",
    ]
    for res in results:
        lines.append(f"  {res.status:4s}  {res.name:14s}  {res.duration_s:5.2f}s  {res.summary}")
    for res in results:
        if res.output and (verbose or res.status in {"FAIL", "WARN"}):
            lines.append("")
            lines.append(f"--- {res.name} ({res.status}) ---")
            lines.append(res.output)
    passed = evaluate_passed(results, strict=strict)
    verdict = "PASS" if passed else "FAIL"
    lines.append("")
    lines.append(f"Overall: {verdict}")
    return "\n".join(lines) + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Unified fast local check entrypoint for cslib-frontier."
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root checkout")
    parser.add_argument("--base", default="origin/main", help="comparison base ref (default: origin/main)")
    parser.add_argument("--only", action="append", help="comma-separated check name(s) to run")
    parser.add_argument("--skip", action="append", help="comma-separated check name(s) to skip")
    parser.add_argument("--list", action="store_true", help="list available checks and exit")
    parser.add_argument("--all", action="store_true", help="run whole-repo hygiene and axiom scans instead of changed-file scope")
    parser.add_argument("--with-lean", action="store_true", help="include compiled Lean checks (run sequentially to avoid .lake races)")
    parser.add_argument("--strict", action="store_true", help="treat WARN results as failures (forwarded to pr_preflight)")
    parser.add_argument("-j", "--jobs", type=int, default=DEFAULT_JOBS, help=f"parallel workers for source-only checks (default: {DEFAULT_JOBS})")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_S, help=f"per-command timeout in seconds (default: {DEFAULT_TIMEOUT_S})")
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON output")
    parser.add_argument("-v", "--verbose", action="store_true", help="print output for passing checks too")
    # Forwarded cleanly to scripts/pr_preflight.py
    parser.add_argument("--title", default=None, help="PR title (forwarded to pr_preflight.py)")
    parser.add_argument("--body-file", default=None, help="PR body Markdown file (forwarded to pr_preflight.py)")
    parser.add_argument("--require-clean", action="store_true", help="forwarded to pr_preflight.py")
    parser.add_argument("--require-noreply", action="store_true", help="forwarded to pr_preflight.py")
    parser.add_argument("--strict-scope", action="store_true", help="forwarded to pr_preflight.py")
    parser.add_argument("--stack-depth", type=int, default=None, help="forwarded to pr_preflight.py")
    parser.add_argument("--max-stack-depth", type=int, default=None, help="forwarded to pr_preflight.py")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if args.timeout < 1:
        parser.error("--timeout must be at least 1")
    if args.stack_depth is not None and args.stack_depth < 1:
        parser.error("--stack-depth must be at least 1")
    if args.max_stack_depth is not None and args.max_stack_depth < 1:
        parser.error("--max-stack-depth must be at least 1")
    if args.body_file == "-":
        parser.error("--body-file '-' (stdin) is not supported; pass a file path")

    if args.list:
        for spec in CHECK_SPECS:
            tag = " [with-lean]" if spec.requires_lean else ""
            print(f"{spec.name:14s} {spec.description}{tag}")
        return 0

    root = args.root.resolve()
    t0 = time.monotonic()
    try:
        selected = select_checks(only=args.only, skip=args.skip, with_lean=args.with_lean)
        all_changed, hygiene_lean = collect_changed_files(root, args.base)
    except CheckError as exc:
        print(f"cslib_check: error: {exc}", file=sys.stderr)
        return 2

    if not selected:
        print("cslib_check: error: no checks selected", file=sys.stderr)
        return 2

    source_specs = [s for s in selected if not _uses_lake_outputs(s, with_lean=args.with_lean)]
    lean_specs = [s for s in selected if _uses_lake_outputs(s, with_lean=args.with_lean)]
    lean_rank = {name: i for i, name in enumerate(_LEAN_EXEC_ORDER)}
    lean_specs.sort(key=lambda s: lean_rank.get(s.name, len(_LEAN_EXEC_ORDER)))

    results_by_name: dict[str, CheckResult] = {}
    if source_specs:
        with ThreadPoolExecutor(max_workers=min(args.jobs, len(source_specs))) as pool:
            future_map = {
                pool.submit(
                    execute_check,
                    spec,
                    args,
                    root=root,
                    all_changed=all_changed,
                    hygiene_lean=hygiene_lean,
                ): spec.name
                for spec in source_specs
            }
            for future in as_completed(future_map):
                res = future.result()
                results_by_name[res.name] = res

    # Compiled/Lake checks always run sequentially to avoid concurrent `.lake/build` races.
    for spec in lean_specs:
        res = execute_check(
            spec,
            args,
            root=root,
            all_changed=all_changed,
            hygiene_lean=hygiene_lean,
        )
        results_by_name[res.name] = res

    ordered = [results_by_name[spec.name] for spec in selected]
    elapsed = time.monotonic() - t0
    passed = evaluate_passed(ordered, strict=args.strict)

    if args.json:
        payload = {
            "schema_version": SCHEMA_VERSION,
            "root": str(root),
            "base": args.base,
            "with_lean": args.with_lean,
            "strict": args.strict,
            "passed": passed,
            "duration_s": round(elapsed, 3),
            "changed_count": len(all_changed),
            "checks": [asdict(r) for r in ordered],
        }
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(
            render_text(
                ordered,
                base=args.base,
                changed_count=len(all_changed),
                elapsed=elapsed,
                strict=args.strict,
                verbose=args.verbose,
            )
        )
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
