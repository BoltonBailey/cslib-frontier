#!/usr/bin/env python3
"""Run Python `unittest` test modules in parallel subprocesses.

Discovers every test module under `--start-dir` matching `--pattern` using the same package
traversal rules as `python3 -m unittest discover -s DIR -p PATTERN`, and runs each module in its
own `python3 -B -m unittest <module>` subprocess from the repository root with `--start-dir` on
`PYTHONPATH`. Isolating each module in a subprocess prevents cross-module `sys.path`, environment,
or `os.chdir` interference while keeping all cores busy (scheduling the largest files first so
long-running suites start immediately).

Usage: python3 -B scripts/ci/run_python_tests.py [--start-dir DIR] [--pattern GLOB] [--workers N]
Exit status: 0 when at least one module is discovered and every module passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import fnmatch
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import TextIO

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_WORKERS = min(os.cpu_count() or 4, 8)
RAN_RE = re.compile(r"^Ran (\d+) tests? in ", re.M)
SKIPPED_RE = re.compile(r"\bskipped=(\d+)\b")


@dataclass(frozen=True)
class ModuleResult:
    module: str
    returncode: int
    duration: float
    tests: int | None
    skipped: int
    stdout: str
    stderr: str


def discover_modules(start_dir: Path, pattern: str = "test_*.py") -> list[tuple[str, Path]]:
    """Discover test modules under `start_dir`, matching `unittest.TestLoader.discover`.

    Recurses into subdirectories only when they contain `__init__.py`. Returns `(module_name, path)`
    pairs sorted by file size descending (then module name) so the heaviest suites start first.
    """
    if not start_dir.is_dir():
        return []
    found: list[tuple[str, Path]] = []

    def walk(directory: Path) -> None:
        for entry in sorted(directory.iterdir()):
            if entry.is_dir():
                if entry.name != "__pycache__" and (entry / "__init__.py").is_file():
                    walk(entry)
            elif (entry.is_file() and entry.suffix == ".py"
                  and entry.stem.isidentifier()
                  and fnmatch.fnmatch(entry.name, pattern)):
                module = ".".join(entry.relative_to(start_dir).with_suffix("").parts)
                found.append((module, entry))

    walk(start_dir)
    found.sort(key=lambda item: (-item[1].stat().st_size, item[0]))
    return found


def parse_unittest_counts(stderr: str) -> tuple[int | None, int]:
    """Extract `(tests_run, skipped)` from the final `unittest` summary in `stderr`."""
    ran = None
    for ran in RAN_RE.finditer(stderr):
        pass
    if ran is None:
        return None, 0
    tail = stderr[ran.end():]
    skipped = SKIPPED_RE.search(tail)
    return int(ran.group(1)), (int(skipped.group(1)) if skipped else 0)


def _write_git_no_maintenance_config(xdg_dir: Path, base_env: dict[str, str]) -> Path:
    """Create an `XDG_CONFIG_HOME/git/config` disabling detached `git gc`/`git maintenance` (#15740).

    Using `XDG_CONFIG_HOME` avoids injecting `GIT_CONFIG_*` environment variables that security
    tests (e.g., `test_bump_next.py`) verify are absent from clean push environments.
    """
    git_dir = xdg_dir / "git"
    git_dir.mkdir(parents=True, exist_ok=True)
    cfg = git_dir / "config"
    existing_xdg = base_env.get("XDG_CONFIG_HOME")
    prior = (
        Path(existing_xdg) / "git" / "config"
        if existing_xdg
        else Path.home() / ".config" / "git" / "config"
    )
    prefix = ""
    if prior.is_file():
        try:
            prefix = prior.read_text(encoding="utf-8", errors="replace").rstrip() + "\n"
        except OSError:
            prefix = ""
    cfg.write_text(prefix + "[gc]\n\tauto = 0\n[maintenance]\n\tauto = false\n", encoding="utf-8")
    return xdg_dir


def run_module(
    module: str,
    start_dir: Path,
    root: Path,
    *,
    xdg_config_home: Path | None = None,
) -> ModuleResult:
    """Run one discovered unittest module in an isolated Python subprocess."""
    env = os.environ.copy()
    existing = env.get("PYTHONPATH")
    env["PYTHONPATH"] = f"{start_dir}{os.pathsep}{existing}" if existing else str(start_dir)
    if xdg_config_home is not None:
        env["XDG_CONFIG_HOME"] = str(xdg_config_home)
    started = time.monotonic()
    completed = subprocess.run(
        [sys.executable, "-B", "-m", "unittest", module],
        cwd=root,
        env=env,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
    )
    duration = time.monotonic() - started
    tests, skipped = parse_unittest_counts(completed.stderr)
    return ModuleResult(
        module=module,
        returncode=completed.returncode,
        duration=duration,
        tests=tests,
        skipped=skipped,
        stdout=completed.stdout,
        stderr=completed.stderr,
    )


def run_suite(
    start_dir: Path,
    *,
    pattern: str = "test_*.py",
    workers: int = DEFAULT_WORKERS,
    root: Path = ROOT,
    slowest: int = 10,
    out: TextIO = sys.stdout,
    err: TextIO = sys.stderr,
) -> int:
    """Discover and run all matching modules in parallel, reporting timings and any failures."""
    if not start_dir.is_dir():
        err.write(f"run_python_tests: start directory does not exist: {start_dir}\n")
        return 1
    modules = discover_modules(start_dir, pattern)
    if not modules:
        err.write(f"run_python_tests: no test modules matching {pattern!r} in {start_dir}\n")
        return 1

    max_workers = max(1, min(workers, len(modules)))
    started = time.monotonic()
    results: list[ModuleResult] = []
    with tempfile.TemporaryDirectory(prefix="cslib-pytests-xdg-") as xdg_tmp:
        xdg_home = _write_git_no_maintenance_config(Path(xdg_tmp), os.environ)
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            futures = {
                pool.submit(run_module, module, start_dir, root, xdg_config_home=xdg_home): module
                for module, _ in modules
            }
            for future in as_completed(futures):
                result = future.result()
                results.append(result)
                if result.returncode == 0:
                    count_str = ""
                    if result.tests is not None:
                        noun = "test" if result.tests == 1 else "tests"
                        skip_str = f", {result.skipped} skipped" if result.skipped else ""
                        count_str = f" ({result.tests} {noun}{skip_str})"
                    out.write(f"ok   {result.duration:6.2f}s  {result.module}{count_str}\n")
                else:
                    out.write(
                        f"FAIL {result.duration:6.2f}s  {result.module} (exit {result.returncode})\n"
                    )
                out.flush()

    wall = time.monotonic() - started
    failures = sorted((r for r in results if r.returncode != 0), key=lambda r: r.module)
    for failed in failures:
        err.write(f"\n=== FAIL: {failed.module} (exit {failed.returncode}, {failed.duration:.2f}s) ===\n")
        if failed.stdout:
            err.write(failed.stdout)
            if not failed.stdout.endswith("\n"):
                err.write("\n")
        if failed.stderr:
            err.write(failed.stderr)
            if not failed.stderr.endswith("\n"):
                err.write("\n")
    err.flush()

    total_tests = sum(r.tests for r in results if r.tests is not None)
    total_skipped = sum(r.skipped for r in results)
    skip_summary = f", {total_skipped} skipped" if total_skipped else ""
    out.write(
        f"\nRan {len(results)} modules ({total_tests} tests{skip_summary}) in {wall:.2f}s "
        f"with {max_workers} worker(s): "
        f"{len(results) - len(failures)} ok, {len(failures)} failed.\n"
    )
    if slowest > 0:
        top = sorted(results, key=lambda r: (-r.duration, r.module))[:slowest]
        out.write("Slowest modules:\n")
        for item in top:
            out.write(f"  {item.duration:6.2f}s  {item.module}\n")
    out.flush()
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--start-dir",
        default="scripts",
        help="directory to search for test modules, relative to --root (default: scripts)",
    )
    parser.add_argument(
        "--pattern",
        default="test_*.py",
        help="filename glob for test modules (default: test_*.py)",
    )
    parser.add_argument(
        "-j",
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"maximum parallel test subprocesses (default: {DEFAULT_WORKERS})",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root working directory",
    )
    parser.add_argument(
        "--slowest",
        type=int,
        default=10,
        help="number of slowest modules to print in the summary (default: 10)",
    )
    args = parser.parse_args(argv)
    if args.workers < 1:
        parser.error("--workers must be at least 1")
    root = args.root.resolve()
    start_dir = Path(args.start_dir)
    if not start_dir.is_absolute():
        start_dir = (root / start_dir).resolve()
    return run_suite(
        start_dir,
        pattern=args.pattern,
        workers=args.workers,
        root=root,
        slowest=args.slowest,
    )


if __name__ == "__main__":
    raise SystemExit(main())
