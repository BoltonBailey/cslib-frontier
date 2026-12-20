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
  sig-unchanged Compiled signature preservation (`scripts/check_sig_unchanged.py`, opt-in
                via `--sig-before-lib-dir` / `--sig-before-snapshot`)

Usage:
  python3 -B scripts/cslib_check.py [--base origin/main] [--only CHECK,...]
      [--skip CHECK,...] [--all] [--with-lean] [--strict] [--json] [-j N]
      [--fix] [--pr-receipt] [--sig-before-lib-dir DIR | --sig-before-snapshot JSON]
      [--sig-after-lib-dir DIR | --sig-after-snapshot JSON] [--sig-allow-added-lemmas]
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

import check_quality_pass as cqp  # noqa: E402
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
_PROOF_TOTAL_RE = re.compile(
    r"^TOTAL\t(\d+) -> (\d+)\t(\d+) -> (\d+)\t([+-]?\d+)$", re.M
)
_SIG_ISSUE_COUNT_KEYS: tuple[str, ...] = (
    "removed",
    "modified",
    "disallowed_added",
    "non_standard_axioms",
    "axiom_expansions",
    "removed_exports",
    "disallowed_added_exports",
    "removed_module_attrs",
    "disallowed_added_module_attrs",
    "module_header_changes",
)


@dataclass(frozen=True)
class CheckSpec:
    name: str
    description: str
    requires_lean: bool = False
    opt_in: bool = False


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
    CheckSpec(
        "sig-unchanged",
        "Compiled signature preservation via scripts/check_sig_unchanged.py (requires --sig-before-*)",
        requires_lean=True,
        opt_in=True,
    ),
)
SPEC_BY_NAME: dict[str, CheckSpec] = {spec.name: spec for spec in CHECK_SPECS}

# Deterministic sequential order for checks that invoke Lake or inspect `.lake` outputs.
_LEAN_EXEC_ORDER: tuple[str, ...] = (
    "mk-all",
    "axioms",
    "changed-files",
    "frontier-lint",
    "parallel-defs",
    "sig-unchanged",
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
    include_sig_unchanged: bool = False,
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
        selected = [
            spec
            for spec in CHECK_SPECS
            if (
                (not spec.opt_in and (with_lean or not spec.requires_lean))
                or (include_sig_unchanged and spec.name == "sig-unchanged")
            )
        ]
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


def _safe_int(val: Any, default: int = 0) -> int:
    if isinstance(val, bool) or val is None:
        return default
    try:
        return int(val)
    except (TypeError, ValueError):
        return default


def _reconcile_preflight_receipt(
    subchecks: list[dict[str, Any]],
    *,
    root: Path,
    body_file: str | None,
    all_changed: list[str],
) -> None:
    """Verify `cslib-check receipt:` `head=` and surface `receipt_errors` for `--body-file`."""
    if body_file is None or not any(cqp.is_library_path(p) for p in all_changed):
        return
    try:
        body_text = Path(body_file).resolve().read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return
    head_proc = subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    head_sha = head_proc.stdout.strip() if head_proc.returncode == 0 and head_proc.stdout.strip() else None
    rep = cqp.check_body(body_text, expected_head=head_sha)
    if not rep.pr_receipt and not rep.receipt_errors:
        return
    qp_entry: dict[str, Any] | None = next(
        (c for c in subchecks if isinstance(c, dict) and c.get("name") == "quality-pass"),
        None,
    )
    if qp_entry is None:
        qp_entry = {"name": "quality-pass", "status": "PASS", "summary": "", "details": []}
        subchecks.append(qp_entry)
    if rep.pr_receipt:
        qp_entry["status"] = "PASS"
        qp_entry["summary"] = "valid strict `cslib-check receipt:` accepted"
        return
    existing_details = list(qp_entry.get("details") or ())
    for err in rep.receipt_errors:
        note = f"cslib-check receipt: {err}"
        if note not in existing_details:
            existing_details.append(note)
    qp_entry["status"] = "FAIL"
    qp_entry["summary"] = "invalid `cslib-check receipt:`"
    qp_entry["details"] = existing_details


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

    subchecks: list[dict[str, Any]] = [
        dict(c) for c in (payload.get("checks") or ()) if isinstance(c, dict)
    ]
    _reconcile_preflight_receipt(
        subchecks, root=root, body_file=args.body_file, all_changed=all_changed
    )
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


def _run_fix(root: Path, *, base: str, timeout_s: int) -> CheckResult:
    """Delegate safe mechanical auto-fixes to `scripts/pr_coach.py --fix` when present."""
    t0 = time.monotonic()
    coach_script = root / "scripts" / "pr_coach.py"
    if not coach_script.is_file():
        return CheckResult(
            name="fix",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="scripts/pr_coach.py not present; skipping auto-fix",
            commands=[],
        )

    cmd = _py(
        root,
        "pr_coach.py",
        "--fix",
        "--base",
        base,
        "--root",
        str(root),
        "--json",
    )
    rc, out, err = _run_cmd(cmd, cwd=root, timeout_s=timeout_s)
    elapsed = time.monotonic() - t0

    if rc in (0, 1) and out.strip():
        try:
            payload = json.loads(out)
        except json.JSONDecodeError:
            payload = None
        if isinstance(payload, dict):
            fixed = _safe_int(payload.get("fixed_count"), 0)
            remaining = _safe_int(payload.get("remaining_count"), 0)
            raw_scanned = payload.get("files_scanned")
            scanned = (
                len(raw_scanned)
                if isinstance(raw_scanned, list)
                else _safe_int(raw_scanned, 0)
            )
            detail_lines: list[str] = []
            for finding in payload.get("findings") or ():
                if not isinstance(finding, dict) or finding.get("fixed"):
                    continue
                loc = finding.get("path") or finding.get("file") or "<repo>"
                line_no = finding.get("line")
                if line_no:
                    loc = f"{loc}:{line_no}"
                rule = finding.get("rule") or "finding"
                msg = finding.get("message") or ""
                detail_lines.append(f"[{rule}] {loc}: {msg}")
            if rc == 0 and remaining == 0:
                return CheckResult(
                    name="fix",
                    status="PASS",
                    duration_s=elapsed,
                    summary=f"pr_coach --fix: {fixed} fixed, 0 remaining across {scanned} file(s)",
                    commands=[cmd],
                    output="\n".join(detail_lines),
                )
            return CheckResult(
                name="fix",
                status="WARN",
                duration_s=elapsed,
                summary=f"pr_coach --fix: {fixed} fixed, {remaining} manual item(s) remaining across {scanned} file(s)",
                commands=[cmd],
                output="\n".join(detail_lines) or _format_output(out, err),
            )

    if rc == 0:
        return CheckResult(
            name="fix",
            status="PASS",
            duration_s=elapsed,
            summary="pr_coach --fix completed",
            commands=[cmd],
            output=_format_output(out, err),
        )
    return CheckResult(
        name="fix",
        status="FAIL",
        duration_s=elapsed,
        summary=f"pr_coach.py --fix exited {rc}",
        commands=[cmd],
        output=_format_output(out, err),
    )


def _run_sig_unchanged(args: argparse.Namespace, *, root: Path) -> CheckResult:
    """Invoke `scripts/check_sig_unchanged.py --json` without bypassing build or body checks."""
    t0 = time.monotonic()
    before_lib: Path | None = args.sig_before_lib_dir
    after_lib: Path | None = args.sig_after_lib_dir
    before_snap: Path | None = args.sig_before_snapshot
    after_snap: Path | None = args.sig_after_snapshot

    if before_lib is None and before_snap is None:
        return CheckResult(
            name="sig-unchanged",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="not-run (pass --sig-before-lib-dir or --sig-before-snapshot)",
            commands=[],
        )

    both_snaps = before_snap is not None and after_snap is not None
    cmd = _py(root, "check_sig_unchanged.py", "--root", str(root), "--json")
    if not both_snaps:
        cmd.extend(["--base", args.base])
    if before_lib is not None:
        cmd.extend(["--before-lib-dir", str(before_lib)])
    elif before_snap is not None:
        cmd.extend(["--before-snapshot", str(before_snap)])
    if after_lib is not None:
        cmd.extend(["--after-lib-dir", str(after_lib)])
        default_lib = (root / ".lake" / "build" / "lib" / "lean").resolve()
        if after_lib != default_lib:
            cmd.extend(["--head", "HEAD"])
    elif after_snap is not None:
        cmd.extend(["--after-snapshot", str(after_snap)])
    if args.sig_allow_added_lemmas:
        cmd.append("--allow-added-lemmas")

    rc, out, err = _run_cmd(cmd, cwd=root, timeout_s=args.timeout)
    elapsed = time.monotonic() - t0
    if rc == 2 or not out.strip():
        return CheckResult(
            name="sig-unchanged",
            status="FAIL",
            duration_s=elapsed,
            summary=f"check_sig_unchanged.py exited {rc}",
            commands=[cmd],
            output=_format_output(out, err),
        )
    try:
        payload = json.loads(out)
    except json.JSONDecodeError:
        return CheckResult(
            name="sig-unchanged",
            status="FAIL",
            duration_s=elapsed,
            summary=f"check_sig_unchanged.py exited {rc} (non-JSON output)",
            commands=[cmd],
            output=_format_output(out, err),
        )

    if not isinstance(payload, dict):
        return CheckResult(
            name="sig-unchanged",
            status="FAIL",
            duration_s=elapsed,
            summary="check_sig_unchanged.py returned invalid JSON payload",
            commands=[cmd],
            output=_format_output(out, err),
        )

    certified = bool(payload.get("certified"))
    mode = str(
        payload.get("mode")
        or ("allow-added-lemmas" if args.sig_allow_added_lemmas else "strict")
    )
    ignore_exposed = bool(payload.get("ignore_exposed_bodies", False))
    mode_label = f"{mode}, ignore-exposed" if ignore_exposed else mode
    modules = payload.get("modules")
    mod_count = len(modules) if isinstance(modules, list) else 0
    counts = payload.get("counts") if isinstance(payload.get("counts"), dict) else {}
    unchanged = _safe_int(counts.get("unchanged"), 0)
    added_allowed = _safe_int(counts.get("added_allowed"), 0)

    if certified and rc == 0:
        extra = f", {added_allowed} added" if added_allowed else ""
        return CheckResult(
            name="sig-unchanged",
            status="PASS",
            duration_s=elapsed,
            summary=f"({mode_label}, {mod_count} module(s), {unchanged} decl(s) unchanged{extra})",
            commands=[cmd],
            output=_format_output(out, err),
        )

    issues = [
        f"{_safe_int(counts.get(k), 0)} {k}"
        for k in _SIG_ISSUE_COUNT_KEYS
        if _safe_int(counts.get(k), 0) > 0
    ]
    detail = ", ".join(issues) if issues else f"not certified (exit {rc})"
    return CheckResult(
        name="sig-unchanged",
        status="FAIL",
        duration_s=elapsed,
        summary=f"({mode_label}: {detail})",
        commands=[cmd],
        output=_format_output(out, err),
    )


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

    if name == "sig-unchanged":
        return _run_sig_unchanged(args, root=root)

    raise CheckError(f"unhandled check: {name}")


def _sanitize_receipt_detail(text: str, max_len: int = 120) -> str:
    clean = " ".join(text.replace("|", "/").split())
    if len(clean) > max_len:
        return clean[: max_len - 1] + "…"
    return clean


def _git_receipt_refs(root: Path, base: str) -> tuple[str, str, bool]:
    """Return `(head_sha_12, base_sha_12, is_dirty)` for a `--pr-receipt` header."""
    head = subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if head.returncode != 0 or not head.stdout.strip():
        raise CheckError(f"git rev-parse HEAD failed: {head.stderr.strip()}")
    head_sha = head.stdout.strip()[:12]

    rev = subprocess.run(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if rev.returncode != 0 or not rev.stdout.strip():
        raise CheckError(f"git rev-parse {base!r} failed: {rev.stderr.strip()}")
    base_commit = rev.stdout.strip()

    mb = subprocess.run(
        ["git", "merge-base", base_commit, "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    base_sha = (mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_commit)[:12]

    status = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if status.returncode != 0:
        raise CheckError(f"git status --porcelain failed: {status.stderr.strip()}")
    return head_sha, base_sha, bool(status.stdout.strip())


def _proof_lengths_delta(root: Path, base: str, timeout_s: int) -> str | None:
    """Query `proof_lengths.py --file-totals` for a concise before->after line delta."""
    script = root / "scripts" / "proof_lengths.py"
    if not script.is_file():
        return None
    rc, out, _ = _run_cmd(
        _py(root, "proof_lengths.py", "--file-totals", base),
        cwd=root,
        timeout_s=timeout_s,
    )
    if rc != 0:
        return None
    match = _PROOF_TOTAL_RE.search(out)
    if match:
        before_l, after_l, delta = match.group(3), match.group(4), match.group(5)
        return f"{before_l} -> {after_l} ({delta}L)"
    if "No changed Lean files under CslibFrontier/." in out:
        return "0 changed library files"
    return None


def _format_receipt_status(status: str, summary: str) -> str:
    clean = _sanitize_receipt_detail(summary)
    if clean.startswith("(") and clean.endswith(")"):
        return f"{status} {clean}"
    return f"{status} ({clean})"


def build_pr_receipt(
    results_by_name: dict[str, CheckResult],
    *,
    args: argparse.Namespace,
    root: Path,
    head_sha: str,
    base_sha: str,
    is_dirty: bool,
    changed_count: int,
    hygiene_lean_count: int,
) -> tuple[str, dict[str, str]]:
    """Build the 3-line machine-verified `cslib-check receipt:` block and structured fields."""
    head_token = f"{head_sha}-dirty" if is_dirty else head_sha

    # 1. sig_unchanged
    sig_res = results_by_name.get("sig-unchanged")
    if sig_res is None or sig_res.status == "SKIP":
        sig_field = "not-run (pass --sig-before-lib-dir or --sig-before-snapshot)"
    else:
        sig_field = _format_receipt_status(sig_res.status, sig_res.summary)

    # 2. axioms
    ax_res = results_by_name.get("axioms")
    if ax_res is None or ax_res.status == "SKIP":
        ax_field = "not-run (axioms check skipped)"
    elif ax_res.status == "PASS":
        if args.with_lean:
            ax_field = "PASS (source scan, TimeM, Axioms build)"
        elif args.all:
            ax_field = "PASS (whole-repo source scan, TimeM)"
        else:
            ax_field = f"PASS (source scan {hygiene_lean_count} Lean file(s), TimeM)"
    else:
        ax_field = _format_receipt_status(ax_res.status, ax_res.summary)

    # 3. proof_lengths (advisory step inside `ratchets`)
    rat_res = results_by_name.get("ratchets")
    pl_ran = rat_res is not None and any(
        len(c) > 2 and Path(c[2]).name == "proof_lengths.py" for c in rat_res.commands
    )
    if rat_res is None or rat_res.status == "SKIP":
        pl_field = "not-run (ratchets check skipped)"
    elif rat_res.status == "FAIL":
        if pl_ran and rat_res.summary.startswith("proof_lengths.py "):
            pl_field = _format_receipt_status("FAIL", rat_res.summary)
        else:
            pl_field = "not-run (earlier ratchet failed)"
    else:
        delta = _proof_lengths_delta(root, args.base, args.timeout)
        if rat_res.status == "WARN":
            detail = f"{delta}, advisory >60L/split/packing" if delta else "advisory findings in proof_lengths"
            pl_field = f"WARN ({detail})"
        else:
            detail = f"{delta}, 0 >60L" if delta else "0 >60L"
            pl_field = f"PASS ({detail})"

    # 4. lint (blocking hygiene, changed-files, encoding, ratchets + optional docstrings/Lean lints)
    required_lint = ("hygiene", "changed-files", "encoding", "ratchets")
    extra_lint = ("docstrings", "frontier-lint", "mk-all")
    advisory_warn_ok = {"ratchets", "docstrings"}

    failed_lint: list[str] = []
    missing_lint: list[str] = []
    passed_lint: list[str] = []
    for cname in (*required_lint, *extra_lint):
        cres = results_by_name.get(cname)
        if cres is None or cres.status == "SKIP":
            if cname in required_lint:
                missing_lint.append(cname)
            continue
        if cres.status == "FAIL" or (cres.status == "WARN" and cname not in advisory_warn_ok):
            failed_lint.append(cname)
        else:
            passed_lint.append(cname)

    if failed_lint:
        lint_field = f"FAIL ({', '.join(failed_lint)} failed)"
    elif missing_lint:
        lint_field = f"not-run (skipped {', '.join(missing_lint)})"
    else:
        lint_field = f"PASS ({', '.join(passed_lint)})"

    lines = [
        f"cslib-check receipt: head={head_token} base={base_sha} changed={changed_count}",
        f"- sig_unchanged: {sig_field} | axioms: {ax_field}",
        f"- proof_lengths: {pl_field} | lint: {lint_field}",
    ]
    fields = {
        "head": head_token,
        "base": base_sha,
        "changed": str(changed_count),
        "sig_unchanged": sig_field,
        "axioms": ax_field,
        "proof_lengths": pl_field,
        "lint": lint_field,
    }
    return "\n".join(lines) + "\n", fields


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
    parser.add_argument(
        "--pr-receipt",
        action="store_true",
        help="emit a 3-line machine-verified PR summary accepted by check_quality_pass.py on strict refactors",
    )
    parser.add_argument(
        "--fix",
        action="store_true",
        help="run scripts/pr_coach.py --fix before checks when present (skips cleanly if absent)",
    )
    parser.add_argument(
        "--sig-before-lib-dir",
        type=Path,
        default=None,
        help="base .lake/build/lib/lean directory for sig-unchanged",
    )
    parser.add_argument(
        "--sig-after-lib-dir",
        type=Path,
        default=None,
        help="head .lake/build/lib/lean directory for sig-unchanged (default: <root>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--sig-before-snapshot",
        type=Path,
        default=None,
        help="pre-captured base JSON snapshot for sig-unchanged",
    )
    parser.add_argument(
        "--sig-after-snapshot",
        type=Path,
        default=None,
        help="pre-captured head JSON snapshot for sig-unchanged",
    )
    parser.add_argument(
        "--sig-allow-added-lemmas",
        action="store_true",
        help="forward --allow-added-lemmas to check_sig_unchanged.py (non-strict; not accepted as Q1-Q5 substitute)",
    )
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
    if args.sig_before_lib_dir is not None and args.sig_before_snapshot is not None:
        parser.error("cannot combine --sig-before-lib-dir with --sig-before-snapshot")
    if args.sig_after_lib_dir is not None and args.sig_after_snapshot is not None:
        parser.error("cannot combine --sig-after-lib-dir with --sig-after-snapshot")
    sig_before_provided = (
        args.sig_before_lib_dir is not None or args.sig_before_snapshot is not None
    )
    if not sig_before_provided and (
        args.sig_after_lib_dir is not None
        or args.sig_after_snapshot is not None
        or args.sig_allow_added_lemmas
    ):
        parser.error(
            "--sig-after-lib-dir, --sig-after-snapshot, and --sig-allow-added-lemmas "
            "require --sig-before-lib-dir or --sig-before-snapshot"
        )

    if args.sig_before_lib_dir is not None:
        args.sig_before_lib_dir = args.sig_before_lib_dir.resolve()
    if args.sig_after_lib_dir is not None:
        args.sig_after_lib_dir = args.sig_after_lib_dir.resolve()
    if args.sig_before_snapshot is not None:
        args.sig_before_snapshot = args.sig_before_snapshot.resolve()
    if args.sig_after_snapshot is not None:
        args.sig_after_snapshot = args.sig_after_snapshot.resolve()

    if args.list:
        for spec in CHECK_SPECS:
            tags: list[str] = []
            if spec.requires_lean:
                tags.append("with-lean")
            if spec.opt_in:
                tags.append("opt-in")
            tag = f" [{', '.join(tags)}]" if tags else ""
            print(f"{spec.name:14s} {spec.description}{tag}")
        return 0

    root = args.root.resolve()
    t0 = time.monotonic()
    try:
        selected = select_checks(
            only=args.only,
            skip=args.skip,
            with_lean=args.with_lean,
            include_sig_unchanged=sig_before_provided,
        )
        all_changed, hygiene_lean = collect_changed_files(root, args.base)
    except CheckError as exc:
        print(f"cslib_check: error: {exc}", file=sys.stderr)
        return 2

    if not selected:
        print("cslib_check: error: no checks selected", file=sys.stderr)
        return 2

    fix_result: CheckResult | None = None
    if args.fix:
        fix_result = _run_fix(root, base=args.base, timeout_s=args.timeout)
        if fix_result.status != "SKIP":
            try:
                all_changed, hygiene_lean = collect_changed_files(root, args.base)
            except CheckError as exc:
                print(f"cslib_check: error: {exc}", file=sys.stderr)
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
    if fix_result is not None:
        ordered.insert(0, fix_result)
    elapsed = time.monotonic() - t0
    passed = evaluate_passed(ordered, strict=args.strict)

    receipt_text: str | None = None
    receipt_fields: dict[str, str] | None = None
    is_dirty = False
    if args.pr_receipt:
        try:
            head_sha, base_sha, is_dirty = _git_receipt_refs(root, args.base)
        except CheckError as exc:
            print(f"cslib_check: error: {exc}", file=sys.stderr)
            return 2
        receipt_text, receipt_fields = build_pr_receipt(
            results_by_name,
            args=args,
            root=root,
            head_sha=head_sha,
            base_sha=base_sha,
            is_dirty=is_dirty,
            changed_count=len(all_changed),
            hygiene_lean_count=len(hygiene_lean),
        )

    if args.json:
        payload: dict[str, Any] = {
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
        if receipt_text is not None and receipt_fields is not None:
            payload["receipt"] = receipt_text
            payload["receipt_fields"] = receipt_fields
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    elif receipt_text is not None:
        sys.stdout.write(receipt_text)
        if is_dirty:
            sys.stderr.write(
                "cslib_check: note: working tree has uncommitted changes "
                "(receipt marked -dirty); commit before pasting into a PR.\n"
            )
        if not passed or args.verbose:
            sys.stderr.write(
                render_text(
                    ordered,
                    base=args.base,
                    changed_count=len(all_changed),
                    elapsed=elapsed,
                    strict=args.strict,
                    verbose=args.verbose,
                )
            )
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
