#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fast (<60s target) contributor onboarding, toolchain diagnostics, and cache bootstrapper.

Usage:
  python3 scripts/bootstrap_dev.py [--target MODULE] [--budget 60]
      [--skip-cache | --refresh-cache] [--skip-build] [--check-only]
      [--json] [--root DIR]

Performs four deterministic onboarding steps with actionable remediation hints:
1. **Toolchain & host diagnostics:** Verifies `git`, `python3 >= 3.11`, `elan`, `lake`,
   `lean` matching `lean-toolchain`, open-file limits (`RLIMIT_NOFILE`), free disk space,
   and `LEAN_NUM_THREADS` guidance on multi-core hosts.
2. **Git & worktree hygiene:** Verifies repository root, warns when working directly on
   `main` (suggesting `scripts/worktree.sh create`), reports dirty working-tree state,
   checks `origin` remote, and advises GitHub noreply commit identity when unset.
3. **Optional `.ltar` cache hydration:** Delegates cleanly to `scripts/cache/ensure.sh`
   (unless `--skip-cache` or `--check-only` is passed) and inspects local `.olean` warmth.
4. **Warm single-file build verification:** Runs `lake build <target>` (default
   `CslibFrontier.Init`) and checks elapsed time against `--budget` (default 60 seconds).

Exit codes:
  0  All required checks passed (warnings allowed unless `--strict`)
  1  One or more required checks failed (or warnings under `--strict`)
  2  CLI usage or operational error
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SCHEMA_VERSION = 1
DEFAULT_TARGET = "CslibFrontier.Init"
DEFAULT_BUDGET_S = 60.0
MIN_PYTHON = (3, 11)
MIN_NOFILE_RECOMMENDED = 4096
MIN_DISK_GIB_RECOMMENDED = 5.0


@dataclass
class CheckItem:
    name: str
    status: str  # "pass" | "warn" | "fail" | "skip"
    detail: str
    duration_s: float = 0.0
    remediation: str = ""


@dataclass
class BootstrapReport:
    schema_version: int = SCHEMA_VERSION
    root: str = ""
    expected_toolchain: str = ""
    target: str = DEFAULT_TARGET
    budget_s: float = DEFAULT_BUDGET_S
    total_duration_s: float = 0.0
    checks: list[CheckItem] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return all(c.status != "fail" for c in self.checks)

    @property
    def strict_passed(self) -> bool:
        return all(c.status not in {"fail", "warn"} for c in self.checks)


def _run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    timeout: float = 120.0,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0
    except FileNotFoundError as exc:
        return 127, "", str(exc), time.monotonic() - t0
    except subprocess.TimeoutExpired as exc:
        out_raw = exc.stdout
        if isinstance(out_raw, bytes):
            out_str = out_raw.decode("utf-8", errors="replace")
        else:
            out_str = out_raw or ""
        return 124, out_str, f"timed out after {timeout:.0f}s", time.monotonic() - t0
    except OSError as exc:
        return 126, "", str(exc), time.monotonic() - t0


def read_expected_toolchain(root: Path) -> str:
    tc_path = root / "lean-toolchain"
    if not tc_path.is_file():
        return ""
    return tc_path.read_text(encoding="utf-8", errors="replace").strip()


def extract_lean_version_tag(version_output: str) -> str:
    """Extract normalized `vX.Y.Z...` tag from `lean --version` stdout."""
    m = re.search(r"version\s+(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)", version_output)
    return f"v{m.group(1)}" if m else ""


def check_python_version() -> CheckItem:
    ver = sys.version_info[:3]
    ver_str = f"{ver[0]}.{ver[1]}.{ver[2]}"
    if ver[:2] >= MIN_PYTHON:
        return CheckItem("python", "pass", f"Python {ver_str} (>= {MIN_PYTHON[0]}.{MIN_PYTHON[1]})")
    return CheckItem(
        "python",
        "fail",
        f"Python {ver_str} is older than required {MIN_PYTHON[0]}.{MIN_PYTHON[1]}",
        remediation="Install Python 3.11+ so repository scripts and visualization tools run cleanly.",
    )


def check_toolchain(root: Path) -> list[CheckItem]:
    items: list[CheckItem] = []
    expected = read_expected_toolchain(root)
    expected_tag = expected.rsplit(":", 1)[-1] if expected else ""

    for tool, hint in (
        ("git", "Install Git (https://git-scm.com/)."),
        ("elan", "Install elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh"),
        ("lake", "Install elan so `lake` resolves from `lean-toolchain`."),
    ):
        found = shutil.which(tool)
        if found:
            items.append(CheckItem(f"tool:{tool}", "pass", f"{tool} found at {found}"))
        else:
            items.append(CheckItem(f"tool:{tool}", "fail", f"`{tool}` not found on PATH", remediation=hint))

    lean_bin = shutil.which("lean")
    if not lean_bin:
        items.append(
            CheckItem(
                "lean-toolchain",
                "fail",
                f"`lean` not found on PATH (expected `{expected or 'lean-toolchain'}`)",
                remediation="Install elan and run `elan toolchain install $(cat lean-toolchain)`.",
            )
        )
        return items

    rc, out, err, dur = _run_cmd(["lean", "--version"], cwd=root, timeout=15.0)
    if rc != 0:
        items.append(
            CheckItem(
                "lean-toolchain",
                "fail",
                f"`lean --version` failed (exit {rc}): {(err or out).strip()[:160]}",
                duration_s=dur,
                remediation="Run `elan toolchain install $(cat lean-toolchain)` and verify PATH.",
            )
        )
        return items

    first_line = (out.strip().splitlines() or [""])[0]
    actual_tag = extract_lean_version_tag(first_line)
    if not expected:
        items.append(
            CheckItem(
                "lean-toolchain",
                "fail",
                f"Missing `lean-toolchain` file in checkout (active Lean: {first_line or 'unknown'})",
                duration_s=dur,
                remediation="Run from a complete `cslib-frontier` repository checkout containing `lean-toolchain`.",
            )
        )
    elif not actual_tag:
        items.append(
            CheckItem(
                "lean-toolchain",
                "warn",
                f"Could not parse Lean version tag from `{first_line}` (expected `{expected}`)",
                duration_s=dur,
                remediation=f"Verify `lean --version` matches `lean-toolchain` (`{expected}`).",
            )
        )
    elif expected_tag and expected_tag != actual_tag:
        items.append(
            CheckItem(
                "lean-toolchain",
                "warn",
                f"Active `{actual_tag}` differs from `lean-toolchain` `{expected}`",
                duration_s=dur,
                remediation=f"Run `elan toolchain install {expected}` inside the repo checkout.",
            )
        )
    else:
        items.append(
            CheckItem(
                "lean-toolchain",
                "pass",
                f"{first_line} (matches `{expected}`)",
                duration_s=dur,
            )
        )
    return items


def check_host_resources(root: Path) -> list[CheckItem]:
    items: list[CheckItem] = []
    # Open file descriptor limit.
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft >= MIN_NOFILE_RECOMMENDED:
            items.append(CheckItem("fd-limit", "pass", f"RLIMIT_NOFILE soft={soft}, hard={hard}"))
        else:
            items.append(
                CheckItem(
                    "fd-limit",
                    "warn",
                    f"RLIMIT_NOFILE soft={soft} (< {MIN_NOFILE_RECOMMENDED}); Lake may hit EMFILE",
                    remediation="Raise open file descriptors (`ulimit -n 8192`) before large builds.",
                )
            )
    except (OSError, ValueError) as exc:
        items.append(CheckItem("fd-limit", "skip", f"unable to read RLIMIT_NOFILE: {exc}"))

    # Free disk space on checkout mount.
    try:
        usage = shutil.disk_usage(root)
        free_gib = usage.free / (1024 ** 3)
        if free_gib >= MIN_DISK_GIB_RECOMMENDED:
            items.append(CheckItem("disk-space", "pass", f"{free_gib:.1f} GiB free on checkout filesystem"))
        else:
            items.append(
                CheckItem(
                    "disk-space",
                    "warn",
                    f"Only {free_gib:.1f} GiB free (< {MIN_DISK_GIB_RECOMMENDED:.0f} GiB recommended for .lake caches)",
                    remediation="Free disk space or set `LAKE_CACHE_DIR` to a larger volume.",
                )
            )
    except OSError as exc:
        items.append(CheckItem("disk-space", "skip", f"unable to inspect disk space: {exc}"))

    # Multi-core thread-cap advisory.
    cpus = os.cpu_count() or 1
    lean_threads = os.environ.get("LEAN_NUM_THREADS")
    if cpus >= 16 and not lean_threads:
        items.append(
            CheckItem(
                "lean-threads",
                "warn",
                f"{cpus} CPUs detected with `LEAN_NUM_THREADS` unset",
                remediation="Set `export LEAN_NUM_THREADS=4` (or 8) on shared hosts to cap memory and file handles.",
            )
        )
    else:
        detail = (
            f"LEAN_NUM_THREADS={lean_threads} ({cpus} CPUs)"
            if lean_threads
            else f"{cpus} CPUs (default Lean worker concurrency)"
        )
        items.append(CheckItem("lean-threads", "pass", detail))
    return items


def check_git_hygiene(root: Path) -> list[CheckItem]:
    items: list[CheckItem] = []
    rc, top, err, dur = _run_cmd(["git", "rev-parse", "--show-toplevel"], cwd=root, timeout=10.0)
    if rc != 0:
        return [
            CheckItem(
                "git-repo",
                "fail",
                f"Not a git checkout: {err.strip()}",
                duration_s=dur,
                remediation="Clone https://github.com/cslib-community/cslib-frontier first.",
            )
        ]

    top_path = Path(top.strip()).resolve() if top.strip() else None
    if top_path is not None and top_path != root.resolve():
        items.append(
            CheckItem(
                "git-root",
                "warn",
                f"`--root` ({root}) is inside git repository root `{top_path}`",
                remediation=f"Pass `--root {top_path}` or run from the repository top-level directory.",
            )
        )
    else:
        items.append(CheckItem("git-root", "pass", f"Git repository root verified ({top_path or root})"))

    rc_rem, rem_out, _, _ = _run_cmd(["git", "remote", "get-url", "origin"], cwd=root, timeout=5.0)
    origin_url = rem_out.strip()
    if rc_rem != 0 or not origin_url:
        items.append(
            CheckItem(
                "git-origin",
                "warn",
                "Git remote `origin` is not configured",
                remediation="Configure `origin` (`git remote add origin https://github.com/cslib-community/cslib-frontier.git`).",
            )
        )
    else:
        items.append(CheckItem("git-origin", "pass", f"origin remote configured ({origin_url})"))

    _, br_out, _, _ = _run_cmd(["git", "symbolic-ref", "--short", "-q", "HEAD"], cwd=root, timeout=10.0)
    branch = br_out.strip() or "(detached)"
    if branch == "main":
        items.append(
            CheckItem(
                "git-branch",
                "warn",
                "Checked out directly on `main`",
                remediation=(
                    "Create an isolated worktree before editing: "
                    "`scripts/worktree.sh create feat/<topic> <dir> HEAD`"
                ),
            )
        )
    else:
        items.append(CheckItem("git-branch", "pass", f"Active branch: `{branch}`"))

    _, st_out, _, _ = _run_cmd(["git", "status", "--porcelain"], cwd=root, timeout=15.0)
    dirty_count = len([ln for ln in st_out.splitlines() if ln.strip()])
    if dirty_count:
        items.append(
            CheckItem(
                "git-status",
                "warn",
                f"{dirty_count} uncommitted path(s) in working tree",
                remediation="Keep edits isolated per branch/worktree; commit or clean before opening a PR.",
            )
        )
    else:
        items.append(CheckItem("git-status", "pass", "Working tree is clean"))

    _, email_out, _, _ = _run_cmd(["git", "config", "--get", "user.email"], cwd=root, timeout=5.0)
    email = email_out.strip()
    if not email:
        items.append(
            CheckItem(
                "git-identity",
                "warn",
                "`git config user.email` is unset",
                remediation='Set `git config user.email "<user>@users.noreply.github.com"`.',
            )
        )
    else:
        items.append(CheckItem("git-identity", "pass", f"git user.email configured ({email})"))
    return items


def hydrate_cache(root: Path, *, refresh: bool = False, skip: bool = False) -> CheckItem:
    if skip:
        return CheckItem("cache-hydrate", "skip", "Skipped by flag (`--skip-cache` / `--check-only`)")
    ensure = root / "scripts/cache/ensure.sh"
    if not ensure.is_file():
        return CheckItem(
            "cache-hydrate",
            "fail",
            "Missing `scripts/cache/ensure.sh`",
            remediation="Verify you are running from a complete `cslib-frontier` checkout.",
        )
    cmd = ["bash", str(ensure), "--checkout", str(root)]
    if refresh:
        cmd.append("--refresh")
    # Exceed `scripts/cache/ensure.sh`'s supervisor budget (~820s) so ensure.sh shuts down cleanly.
    rc, out, err, dur = _run_cmd(cmd, cwd=root, timeout=900.0)
    olean_dir = root / ".lake/build/lib/lean"
    olean_count = sum(1 for _ in olean_dir.rglob("*.olean")) if olean_dir.is_dir() else 0
    fetch_rc: int | None = None
    stamp = root / ".lake/cache-bootstrap/attempt.json"
    if stamp.is_file():
        try:
            fetch_rc = json.loads(stamp.read_text(encoding="utf-8")).get("fetch_exit_code")
        except (OSError, ValueError, TypeError):
            fetch_rc = None

    if rc != 0:
        return CheckItem(
            "cache-hydrate",
            "warn",
            f"`scripts/cache/ensure.sh` exited {rc} after {dur:.1f}s: {(err or out).strip()[:160]}",
            duration_s=dur,
            remediation="Retry with `scripts/cache/ensure.sh --refresh` or check network access to cache mirrors.",
        )
    if (fetch_rc is not None and fetch_rc != 0) or olean_count == 0:
        reason = (
            f"fetch_exit_code={fetch_rc}"
            if (fetch_rc is not None and fetch_rc != 0)
            else "0 `.olean` artifacts present after cache attempt"
        )
        return CheckItem(
            "cache-hydrate",
            "warn",
            f"`scripts/cache/ensure.sh` finished in {dur:.1f}s without confirming warm cache ({reason})",
            duration_s=dur,
            remediation="Retry with `scripts/cache/ensure.sh --refresh` or expect a colder initial build.",
        )
    detail = f"`scripts/cache/ensure.sh` completed in {dur:.1f}s ({olean_count:,} `.olean` files present)"
    return CheckItem("cache-hydrate", "pass", detail, duration_s=dur)


def verify_warm_build(
    root: Path,
    *,
    target: str = DEFAULT_TARGET,
    budget_s: float = DEFAULT_BUDGET_S,
    skip: bool = False,
) -> CheckItem:
    if skip:
        return CheckItem("warm-build", "skip", "Skipped by flag (`--skip-build` / `--check-only`)")
    if not shutil.which("lake"):
        return CheckItem(
            "warm-build",
            "fail",
            "Cannot run warm build: `lake` not found on PATH",
            remediation="Install elan/lake and re-run `python3 scripts/bootstrap_dev.py`.",
        )
    rc, out, err, dur = _run_cmd(
        ["lake", "build", target],
        cwd=root,
        timeout=max(budget_s * 3.0, 180.0),
    )
    if rc != 0:
        snippet = (err or out).strip().splitlines()[-1:] or ["unknown error"]
        return CheckItem(
            "warm-build",
            "fail",
            f"`lake build {target}` failed (exit {rc}, {dur:.1f}s): {snippet[0][:160]}",
            duration_s=dur,
            remediation="Run `scripts/cache/ensure.sh --refresh` then `scripts/build.sh " + target + "`.",
        )
    if dur <= budget_s:
        return CheckItem(
            "warm-build",
            "pass",
            f"`lake build {target}` succeeded in {dur:.2f}s (within {budget_s:.0f}s onboarding budget)",
            duration_s=dur,
        )
    return CheckItem(
        "warm-build",
        "warn",
        f"`lake build {target}` succeeded in {dur:.1f}s (exceeded {budget_s:.0f}s warm budget)",
        duration_s=dur,
        remediation="Cache may have been cold; re-run `scripts/cache/ensure.sh --refresh` to restore `.ltar` artifacts.",
    )


def run_bootstrap(
    root: Path,
    *,
    target: str = DEFAULT_TARGET,
    budget_s: float = DEFAULT_BUDGET_S,
    skip_cache: bool = False,
    refresh_cache: bool = False,
    skip_build: bool = False,
    check_only: bool = False,
) -> BootstrapReport:
    t0 = time.monotonic()
    root = root.resolve()
    checks: list[CheckItem] = [check_python_version()]
    checks.extend(check_toolchain(root))
    checks.extend(check_host_resources(root))
    checks.extend(check_git_hygiene(root))
    checks.append(hydrate_cache(root, refresh=refresh_cache, skip=(skip_cache or check_only)))
    checks.append(
        verify_warm_build(root, target=target, budget_s=budget_s, skip=(skip_build or check_only))
    )
    return BootstrapReport(
        root=str(root),
        expected_toolchain=read_expected_toolchain(root),
        target=target,
        budget_s=budget_s,
        total_duration_s=round(time.monotonic() - t0, 3),
        checks=checks,
    )


def render_markdown(report: BootstrapReport, *, strict: bool = False) -> str:
    ok = report.strict_passed if strict else report.passed
    verdict = "PASS" if ok else "FAIL"
    n_pass = sum(1 for c in report.checks if c.status == "pass")
    n_warn = sum(1 for c in report.checks if c.status == "warn")
    n_fail = sum(1 for c in report.checks if c.status == "fail")
    n_skip = sum(1 for c in report.checks if c.status == "skip")
    lines = [
        f"## cslib-frontier Dev Bootstrap: **{verdict}** ({report.total_duration_s:.2f}s)",
        "",
        f"- **Checkout:** `{report.root}`",
        f"- **Toolchain:** `{report.expected_toolchain or 'missing'}`",
        f"- **Warm build target:** `{report.target}` (budget `<{report.budget_s:.0f}s`)",
        f"- **Summary:** {n_pass} pass, {n_warn} warn, {n_fail} fail, {n_skip} skip",
        "",
        "| Check | Status | Time | Detail |",
        "|---|---|---:|---|",
    ]
    for c in report.checks:
        t_str = f"{c.duration_s:.2f}s" if c.duration_s > 0 else "—"
        lines.append(f"| `{c.name}` | **{c.status.upper()}** | {t_str} | {c.detail} |")
    remediations = [c for c in report.checks if c.remediation]
    if remediations:
        lines.extend(["", "### Recommended actions", ""])
        for c in remediations:
            lines.append(f"- **`{c.name}` ({c.status}):** {c.remediation}")
    lines.append("")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument(
        "--target",
        default=DEFAULT_TARGET,
        help=f"Lean target module for warm single-file build check (default: {DEFAULT_TARGET})",
    )
    ap.add_argument(
        "--budget",
        type=float,
        default=DEFAULT_BUDGET_S,
        help=f"warm build time budget in seconds (default: {DEFAULT_BUDGET_S:.0f})",
    )
    cache_grp = ap.add_mutually_exclusive_group()
    cache_grp.add_argument(
        "--skip-cache",
        action="store_true",
        help="skip `scripts/cache/ensure.sh` cache hydration",
    )
    cache_grp.add_argument(
        "--refresh-cache",
        action="store_true",
        help="force cache refresh via `scripts/cache/ensure.sh --refresh`",
    )
    ap.add_argument(
        "--skip-build",
        action="store_true",
        help="skip the warm `lake build <target>` timing check",
    )
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="run fast environment/toolchain/git diagnostics only (implies --skip-cache --skip-build)",
    )
    ap.add_argument("--strict", action="store_true", help="exit 1 on warnings as well as failures")
    ap.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    ap.add_argument("--root", type=Path, default=ROOT, help="repository root directory")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    if not math.isfinite(args.budget) or args.budget <= 0:
        ap.error("--budget must be a finite positive number")
    if not args.root.is_dir():
        print(f"bootstrap_dev: --root is not a directory: {args.root}", file=sys.stderr)
        return 2

    report = run_bootstrap(
        args.root,
        target=args.target,
        budget_s=args.budget,
        skip_cache=args.skip_cache,
        refresh_cache=args.refresh_cache,
        skip_build=args.skip_build,
        check_only=args.check_only,
    )
    if args.json:
        payload = asdict(report)
        payload["passed"] = report.passed
        payload["strict_passed"] = report.strict_passed
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(render_markdown(report, strict=args.strict))

    ok = report.strict_passed if args.strict else report.passed
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
