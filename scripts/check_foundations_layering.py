#!/usr/bin/env python3
"""Ratchet preventing new reverse-layering imports from `CslibFrontier.Foundations.*` into
downstream `CslibFrontier.*` subtrees.

Usage: python3 scripts/check_foundations_layering.py [--base REF | --report] [--root DIR]

Modules under `CslibFrontier/Foundations/` may only add `CslibFrontier.*` imports from the
foundational allowlist (`Foundations`, `Init`, and `Tactic`); any other top-level
`CslibFrontier.<domain>` prefix is treated as downstream (including newly created domains).

In `--base REF` mode (default `origin/main`), each added, modified, copied, renamed, or untracked
`.lean` file under `CslibFrontier/Foundations/` is compared against the merge base of `REF` and
`HEAD` (or `REF` itself in shallow checkouts). Pre-existing reverse imports on the same file are
preserved, as are:
* renames of a module within `CslibFrontier/Foundations/`, and
* renames of a downstream module that the `Foundations/` file already imported at the base.

Replacing a pre-existing downstream import with a different downstream module is not allowed by
name prefix alone (since a submodule such as `Probability.PMF.*` may sit above `Probability.PMF`
rather than below it); when splitting or narrowing a downstream module used by `Foundations/`,
hoist the shared dependency into `CslibFrontier/Foundations/` (or import upstream `Cslib.*`
directly) or move the consumer into the downstream domain. Removing a reverse import automatically
tightens the ratchet once merged. `--report` prints the current whole-tree count by downstream
prefix and exits 0.

Sources only: no Lean, no build outputs.
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
_CI_DIR = str(_SCRIPTS_DIR / "ci")
for _d in (str(_SCRIPTS_DIR), _CI_DIR):
    if _d not in sys.path:
        sys.path.insert(0, _d)
from check_changed_files import changed_lean_files, comparison_base, git as _git  # noqa: E402
from select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402

FOUNDATIONS_DIR = "CslibFrontier/Foundations"
ALLOWED_PREFIXES = frozenset({"Foundations", "Init", "Tactic"})


def _path_to_module(rel: str) -> str:
    return rel.removesuffix(".lean").replace("/", ".")


def find_downstream_imports(text: str) -> list[tuple[int, str, str]]:
    """Return `(line_no, module, domain)` for each `CslibFrontier.*` import outside
    `ALLOWED_PREFIXES`."""
    if "CslibFrontier" not in text or "import" not in text:
        return []
    _, spans = parse_header_spans_text(text, resolve_module_paths=False)
    found: list[tuple[int, str, str]] = []
    for start, imp in spans:
        parts = imp.module.split(".")
        if len(parts) >= 2 and parts[0] == "CslibFrontier" and parts[1] not in ALLOWED_PREFIXES:
            found.append((text.count("\n", 0, start) + 1, imp.module, parts[1]))
    return found


def changed_foundations_files(root: Path, cmp_base: str) -> list[tuple[str, str | None]]:
    """Return sorted `(current_rel_path, base_rel_path_or_None)` pairs for changed or untracked
    `.lean` files under `CslibFrontier/Foundations/`."""
    return changed_lean_files(root, cmp_base, FOUNDATIONS_DIR)


def renamed_library_modules(root: Path, cmp_base: str) -> dict[str, str]:
    """Return `{old_module: new_module}` for `.lean` files renamed under `CslibFrontier/`."""
    diff = _git(
        root, "diff", "--no-ext-diff", "-M", "--diff-filter=R", "--name-status", "-z",
        cmp_base, "--", "CslibFrontier",
    )
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    tokens = diff.stdout.split("\0")
    renames: dict[str, str] = {}
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i]
        if status.startswith(("R", "C")):
            old_path, new_path = tokens[i + 1], tokens[i + 2]
            i += 3
            if status.startswith("R") and old_path.endswith(".lean") and new_path.endswith(".lean"):
                renames[_path_to_module(old_path)] = _path_to_module(new_path)
        else:
            i += 2
    return renames


def check_ratchet(root: Path, base_ref: str) -> list[str]:
    """Return error lines for any net-new `Foundations.*` -> downstream imports since `base_ref`."""
    resolved_root = root.resolve()
    cmp_base = comparison_base(resolved_root, base_ref)
    renames: dict[str, str] | None = None
    errors: list[str] = []
    for cur_rel, base_rel in changed_foundations_files(resolved_root, cmp_base):
        cur_path = resolved_root / cur_rel
        if not cur_path.is_file() or cur_path.is_symlink():
            continue
        cur_text = cur_path.read_text(encoding="utf-8")
        try:
            cur_imports = find_downstream_imports(cur_text)
        except AmbiguousHeader as err:
            errors.append(f"{cur_rel}: cannot parse module header for layering check ({err})")
            continue
        if not cur_imports:
            continue
        allowed_modules: set[str] = set()
        if base_rel is not None:
            shown = _git(resolved_root, "show", f"{cmp_base}:{base_rel}")
            if shown.returncode:
                sys.exit(f"git show {cmp_base}:{base_rel} failed: {shown.stderr.strip()}")
            try:
                allowed_modules = {mod for _, mod, _ in find_downstream_imports(shown.stdout)}
            except AmbiguousHeader:
                allowed_modules = set()
            if allowed_modules and any(mod not in allowed_modules for _, mod, _ in cur_imports):
                if renames is None:
                    renames = renamed_library_modules(resolved_root, cmp_base)
                allowed_modules |= {renames[m] for m in allowed_modules if m in renames}
        seen: set[str] = set()
        for line_no, mod, domain in cur_imports:
            if mod not in allowed_modules and mod not in seen:
                seen.add(mod)
                errors.append(
                    f"{cur_rel}:{line_no}: new reverse-layering import `{mod}` "
                    f"(`{FOUNDATIONS_DIR}/` may only add `CslibFrontier.*` imports from "
                    f"{', '.join(sorted(ALLOWED_PREFIXES))}; got `{domain}`)"
                )
    return errors


def scan_all(root: Path) -> tuple[list[tuple[str, int, str, str]], list[str]]:
    """Scan every `.lean` file under `CslibFrontier/Foundations/` for downstream imports."""
    resolved_root = root.resolve()
    base = resolved_root / FOUNDATIONS_DIR
    if not base.is_dir():
        return [], []
    edges: list[tuple[str, int, str, str]] = []
    errors: list[str] = []
    for path in sorted(base.rglob("*.lean")):
        if path.is_symlink():
            continue
        rel = path.relative_to(resolved_root).as_posix()
        try:
            imports = find_downstream_imports(path.read_text(encoding="utf-8"))
        except AmbiguousHeader as err:
            errors.append(f"{rel}: cannot parse module header for layering check ({err})")
            continue
        seen: set[str] = set()
        for line_no, mod, domain in imports:
            if mod not in seen:
                seen.add(mod)
                edges.append((rel, line_no, mod, domain))
    return edges, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default="origin/main",
        help="block new reverse-layering imports relative to this ref (default: origin/main)",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="report all current Foundations -> downstream import edges and succeed",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (for tests)")
    args = parser.parse_args(argv)

    if args.report:
        edges, errors = scan_all(args.root)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        by_domain = Counter(domain for _, _, _, domain in edges)
        files = {rel for rel, _, _, _ in edges}
        breakdown = ", ".join(f"{d}: {by_domain[d]}" for d in sorted(by_domain))
        summary = (
            f"Foundations layering report: {len(edges)} reverse import(s) across "
            f"{len(files)} file(s)"
        )
        print(f"{summary} ({breakdown})." if breakdown else f"{summary}.")
        return 0

    errors = check_ratchet(args.root, args.base)
    if errors:
        print(
            "Foundations layering ratchet failed: move the module to the downstream domain "
            "or hoist the shared dependency into `CslibFrontier/Foundations/`:",
            file=sys.stderr,
        )
        for err in errors:
            print(f"  {err}", file=sys.stderr)
        return 1
    print("Foundations layering ratchet passed (no new reverse-layering imports).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
