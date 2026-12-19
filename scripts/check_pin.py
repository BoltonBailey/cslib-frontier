#!/usr/bin/env python3
"""Check that the dependency pins come from upstream cslib `main` and nowhere else.

Usage:
    scripts/check_pin.py [--if-changed BASE]
    scripts/check_pin.py --bump-next-pr BASE

The pins decide which code runs at build time, in CI as on every contributor's machine, so they
are the one part of a change that review of the Lean sources does not cover. The design
commitment is "the base pin is upstream cslib `main` at a SHA; never a fork" (AGENTS.md).

Without `--bump-next-pr` the script checks the checked-out pins:

- `lakefile.toml` has cslib as its only direct requirement, from `CSLIB_URL` at a full commit
  hash, there is no `lakefile.lean` beside it, and the cslib entry of `lake-manifest.json` has
  that URL and hash;
- that commit is on upstream `main` (GitHub's comparison of it with `main` is `ahead` or
  `identical`);
- every other package in `lake-manifest.json` is the one cslib's own `lake-manifest.json` locks at
  that commit, marked inherited, and there is no further package: Mathlib and the rest come
  through cslib and are never pinned separately;
- `lean-toolchain` equals cslib's at that commit.

`scripts/check_docs.py --config-only` checks that the documentation projects' lockfiles follow
these. With `--if-changed BASE` the script does nothing unless a pin file (`PIN_FILES`) differs
(or the Lake configuration `lakefile.lean`) differs between the commit BASE and `HEAD`, so that
ordinary pull requests make no network request.

With `--bump-next-pr BASE` it checks a pull request into `bump/next`
(policy/build-and-files.md, "The bump/next branch") instead, without the network: between BASE
and `HEAD` no pin file differs and every changed path is a `.lean` file under one of
`REPAIR_ROOTS` or one of `REPAIR_FILES`. Only the scheduled job (`scripts/bump_next.py`) moves the
pin or merges `main` there; anything else is a maintainer's push.

Needs `gh` for the upstream lookups (a token in `GH_TOKEN` in CI). Exit status: 0 when the check
passes or is skipped, 1 when it fails, 2 when upstream could not be read.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CSLIB_URL = "https://github.com/leanprover/cslib"
CSLIB_REPO = "leanprover/cslib"
# Every file a pin bump rewrites: the library's and the two documentation projects'.
PIN_FILES = tuple(f"{project}{name}" for project in ("", "docbuild/", "guide/")
                  for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"))
# What a repair pull request into `bump/next` may change: Lean sources of the library, its tests
# and results, its import aggregate and the Guide's chapters.
REPAIR_ROOTS = ("CslibFrontier/", "CslibFrontierTests/",
                "CslibFrontierResults/", "guide/CslibFrontierGuide/")
REPAIR_FILES = frozenset({"CslibFrontier.lean"})
SHA = re.compile(r"[0-9a-f]{40}")


class UpstreamError(Exception):
    """Upstream cslib could not be read; the check has no verdict."""


def upstream(endpoint: str, *, raw: bool = False) -> str:
    """The body of a GitHub REST answer about cslib; with `raw`, a file's contents."""
    command = ["gh", "api", f"repos/{CSLIB_REPO}/{endpoint}"]
    if raw:
        command += ["-H", "Accept: application/vnd.github.raw+json"]
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.SubprocessError) as error:
        raise UpstreamError(f"cannot run gh: {error}") from error
    if result.returncode != 0:
        raise UpstreamError(f"{endpoint}: {result.stderr.strip() or result.stdout.strip()}")
    return result.stdout


def on_upstream_main(rev: str) -> bool:
    """Whether the commit `rev` is upstream `main` or one of its ancestors."""
    try:
        status = json.loads(upstream(f"compare/{rev}...main")).get("status")
    except ValueError as error:
        raise UpstreamError("GitHub returned invalid JSON for the comparison") from error
    if status not in {"ahead", "identical", "behind", "diverged"}:
        raise UpstreamError(f"GitHub returned no comparison status for {rev}")
    return status in {"ahead", "identical"}


def cslib_requirement(lakefile: str) -> dict:
    """The root configuration's one direct requirement, which must be cslib.

    A second requirement, of Mathlib say, would make that package a direct dependency whose
    source the root configuration chooses, even while the lockfile still shows the entry that
    cslib's own lockfile has.
    """
    requirements = tomllib.loads(lakefile).get("require", [])
    names = [r.get("name") if isinstance(r, dict) else None for r in requirements]
    if names != ["cslib"]:
        extra = ", ".join(sorted(str(name) for name in names if name != "cslib"))
        raise ValueError("lakefile.toml must require cslib, once, and nothing else"
                         + (f" (it also requires {extra})" if extra else "")
                         + "; Mathlib and the other packages come through cslib")
    return requirements[0]


def expected_packages(manifest_entry: dict, cslib_manifest: dict) -> list[dict]:
    """The package list that follows from the cslib entry and cslib's own lockfile."""
    return [manifest_entry] + [{**package, "inherited": True}
                               for package in cslib_manifest["packages"]]


def check_pins(lakefile: str, manifest: dict, toolchain: str, *,
               on_main=on_upstream_main, fetch=upstream) -> list[str]:
    """The ways the given pins differ from "upstream cslib `main` at a SHA", none when they do
    not. Upstream is consulted only after the local files agree with each other."""
    try:
        requirement = cslib_requirement(lakefile)
    except (ValueError, tomllib.TOMLDecodeError) as error:
        return [str(error)]
    rev = requirement.get("rev")
    problems = []
    if requirement.get("git") != CSLIB_URL or set(requirement) - {"name", "git", "rev"}:
        problems.append(f"lakefile.toml must require cslib by `git = \"{CSLIB_URL}\"` and `rev` "
                        "alone, not from a fork, a path or a registry")
    if not isinstance(rev, str) or not SHA.fullmatch(rev):
        problems.append("the cslib `rev` in lakefile.toml must be a full 40-character commit "
                        "hash, not a branch or tag")
    packages = manifest.get("packages")
    entry = packages[0] if isinstance(packages, list) and packages else {}
    if entry.get("name") != "cslib" or entry.get("inherited") is not False:
        problems.append("the first package of lake-manifest.json must be cslib, required "
                        "directly")
    else:
        for key, want in (("url", CSLIB_URL), ("type", "git"), ("rev", rev), ("inputRev", rev),
                          ("subDir", None)):
            if entry.get(key) != want:
                problems.append(f"the cslib entry of lake-manifest.json has {key} "
                                f"{json.dumps(entry.get(key))}, expected {json.dumps(want)}")
    if problems:
        return problems
    if not on_main(rev):
        return [f"cslib {rev} is not on the `main` branch of {CSLIB_URL}; the pin is always an "
                "upstream `main` commit"]
    try:
        cslib_manifest = json.loads(fetch(f"contents/lake-manifest.json?ref={rev}", raw=True))
        want = expected_packages(entry, cslib_manifest)
    except (ValueError, KeyError, TypeError) as error:
        raise UpstreamError(f"cslib's lake-manifest.json at {rev} is unreadable") from error
    if packages != want:
        ours = {p.get("name"): p for p in packages}
        theirs = {p.get("name"): p for p in want}
        names = sorted(name for name in ours.keys() | theirs.keys()
                       if ours.get(name) != theirs.get(name))
        problems.append(
            "lake-manifest.json differs from cslib's own lockfile at the pin for "
            + (", ".join(str(name) for name in names) or "the order of the packages")
            + "; regenerate it with `lake update cslib` and do not pin these separately")
    upstream_toolchain = fetch(f"contents/lean-toolchain?ref={rev}", raw=True).strip()
    if toolchain.strip() != upstream_toolchain:
        problems.append(f"lean-toolchain is {toolchain.strip()!r} but cslib's at the pin is "
                        f"{upstream_toolchain!r}")
    return problems


def changed_paths(base: str, root: Path | None = None) -> list[str]:
    """The paths that differ between the commit `base` and `HEAD`."""
    result = subprocess.run(["git", "diff", "--no-renames", "--name-only", "-z", base, "HEAD",
                             "--"], cwd=root or ROOT, capture_output=True, text=True)
    if result.returncode != 0:
        raise ValueError(f"cannot compare {base} with HEAD: {result.stderr.strip()}")
    return [path for path in result.stdout.split("\0") if path]


def repair_path(path: str) -> bool:
    """Whether `path` is a Lean source that a repair pull request into `bump/next` may change."""
    return path in REPAIR_FILES or path.startswith(REPAIR_ROOTS) and path.endswith(".lean")


def check_bump_next_pr(paths: list[str]) -> list[str]:
    """What a pull request into `bump/next` changing `paths` may not change."""
    pins = sorted(path for path in paths if path in PIN_FILES)
    others = sorted(path for path in paths if path not in PIN_FILES and not repair_path(path))
    problems = []
    if pins:
        problems.append("a pull request into bump/next may not change the pins ("
                        + ", ".join(pins) + "); only the scheduled job moves them")
    if others:
        shown = ", ".join(others[:10]) + (f" and {len(others) - 10} more" if len(others) > 10
                                          else "")
        problems.append(
            "a pull request into bump/next may change only `.lean` files under "
            + ", ".join(REPAIR_ROOTS) + f" and the import aggregates, but changes {shown}; the "
            "scheduled job merges `main`, and other changes are a maintainer's push")
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--if-changed", metavar="BASE",
                      help="check only when a pin file differs between BASE and HEAD")
    mode.add_argument("--bump-next-pr", metavar="BASE",
                      help="check the changes from BASE to HEAD as a pull request into bump/next")
    args = parser.parse_args(argv)
    try:
        if args.bump_next_pr:
            problems = check_bump_next_pr(changed_paths(args.bump_next_pr))
        else:
            if args.if_changed and not (set(changed_paths(args.if_changed))
                                        & {*PIN_FILES, "lakefile.lean"}):
                print("Pins unchanged; nothing to check.")
                return 0
            if (ROOT / "lakefile.lean").exists():
                # Lake would read it in place of, or besides, the checked `lakefile.toml`.
                raise ValueError("a `lakefile.lean` beside lakefile.toml is not checked; the "
                                 "root package is configured by lakefile.toml alone")
            problems = check_pins((ROOT / "lakefile.toml").read_text(),
                                  json.loads((ROOT / "lake-manifest.json").read_text()),
                                  (ROOT / "lean-toolchain").read_text())
    except UpstreamError as error:
        print(f"check_pin: could not read upstream cslib: {error}", file=sys.stderr)
        return 2
    except (OSError, ValueError) as error:
        print(f"Pin check failed: {error}")
        return 1
    for problem in problems:
        print(f"Pin check failed: {problem}")
    if not problems:
        print("Pin check passed.")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
