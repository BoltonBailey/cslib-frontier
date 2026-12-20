#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Deterministic, repo-clean umbrella barrel generator for glob-built Lean libraries.

Usage:
  python3 -B scripts/barrel_gen.py --module CslibFrontier --out docbuild/.lake/generated/CslibFrontierDoc.lean
  python3 -B scripts/barrel_gen.py --module CslibFrontier --non-module --out /tmp/CslibFrontier.lean

Libraries built via Lake `.submodules` globs (`roots = []`, `globs = ["Lib.+"]`) intentionally have
no checked-in `<Lib>.lean` root barrel so concurrent PRs adding modules never collide on a single
aggregator file (#13909). External consumers that require a single root module file (`doc-gen4`,
`mathlib/lint-style`, and `batteries/runLinter`) use this module to generate a deterministic
out-of-tree or `.lake/generated/` barrel on demand without mutating tracked source trees.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Sequence

ROOT = Path(__file__).resolve().parents[1]
IDENT_PART = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
MODULE_HEADER = "module  -- shake: keep-all --deprecated_module: ignore\n\n"
PROTECTED_SOURCE_TREES = ("CslibFrontier", "CslibFrontierResults", "CslibFrontierTests")


def validate_module_name(module: str) -> list[str]:
    """Validate and split a Lean module name into identifier components."""
    parts = module.split(".")
    if not parts or not all(IDENT_PART.fullmatch(part) for part in parts):
        raise ValueError(f"invalid module name: {module!r}")
    return parts


def discover_submodules(root: Path, module: str) -> list[str]:
    """Return every Lean module name under `<root>/<module>/` in deterministic sorted order.

    Rejects symlinks and non-identifier path segments so the discovered list matches Lake's
    `Glob.submodules` (`Lib.+`) cleanly and fails closed on unexpected filesystem layouts.
    """
    parts = validate_module_name(module)
    directory = root.joinpath(*parts)
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError(f"missing or symlinked library directory: {directory}")
    for entry in sorted(directory.rglob("*")):
        if entry.is_symlink():
            raise ValueError(f"symlinked entry under {module}: {entry.relative_to(root)}")
    modules: list[str] = []
    for path in sorted(directory.rglob("*.lean")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(root).with_suffix("").parts
        if not all(IDENT_PART.fullmatch(part) for part in rel_parts):
            raise ValueError(f"unsupported module path under {module}: {path.relative_to(root)}")
        modules.append(".".join(rel_parts))
    if not modules:
        raise ValueError(f"no Lean source files found under {directory}")
    return modules


def render_barrel(submodules: Sequence[str], *, module_system: bool = True) -> str:
    """Render deterministic barrel source importing every module in `submodules`."""
    if not submodules:
        raise ValueError("cannot render an empty barrel")
    if module_system:
        return MODULE_HEADER + "".join(f"public import {sub}\n" for sub in submodules)
    return "".join(f"import {sub}\n" for sub in submodules)


def write_barrel_atomic(dest: Path, content: str) -> bool:
    """Write `content` to `dest` atomically, preserving mtime when already up to date.

    Returns `True` when `dest` was created or updated, `False` when unchanged.
    """
    if dest.is_symlink():
        raise ValueError(f"refusing to write through symlink: {dest}")
    if dest.is_file():
        try:
            if dest.read_text(encoding="utf-8") == content:
                return False
        except OSError:
            pass
    dest.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{dest.name}.", dir=dest.parent)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
        os.replace(tmp_path, dest)
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    return True


def _check_output_safe(root: Path, dest: Path, module: str) -> None:
    """Reject writing into tracked library trees or the repo-root `<Module>.lean` by default."""
    resolved_root = root.resolve()
    resolved_dest = dest.parent.resolve() / dest.name
    root_barrel = (resolved_root / Path(*validate_module_name(module)).with_suffix(".lean")).resolve()
    if resolved_dest == root_barrel:
        raise ValueError(
            f"refusing to write repo-root barrel {dest} (use an out-of-tree or `.lake/generated/` path, "
            "or pass --allow-in-tree explicitly)"
        )
    for tree in PROTECTED_SOURCE_TREES:
        protected = (resolved_root / tree).resolve()
        if resolved_dest == protected or protected in resolved_dest.parents:
            raise ValueError(
                f"refusing to write inside compiled source tree {tree}/: {dest}"
            )


def generate_barrel(
    root: Path,
    module: str,
    dest: Path,
    *,
    module_system: bool = True,
    allow_in_tree: bool = False,
) -> tuple[int, bool]:
    """Discover submodules of `module` under `root` and write the barrel to `dest`.

    Returns `(submodule_count, changed)`.
    """
    if not allow_in_tree:
        _check_output_safe(root, dest, module)
    submodules = discover_submodules(root, module)
    content = render_barrel(submodules, module_system=module_system)
    changed = write_barrel_atomic(dest, content)
    return len(submodules), changed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--module", default="CslibFrontier",
                        help="library module name to scan under --root (default: CslibFrontier)")
    parser.add_argument("--out", type=Path, required=True,
                        help="output .lean file path (recommended: under .lake/generated/ or /tmp)")
    parser.add_argument("--non-module", action="store_true",
                        help="emit plain `import` lines instead of `module` + `public import`")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="repository root containing the library directory")
    parser.add_argument("--allow-in-tree", action="store_true",
                        help="permit writing at <root>/<Module>.lean or inside library trees")
    args = parser.parse_args(argv)
    try:
        dest = args.out if args.out.is_absolute() else (args.root / args.out)
        count, changed = generate_barrel(
            args.root.resolve(),
            args.module,
            dest,
            module_system=not args.non_module,
            allow_in_tree=args.allow_in_tree,
        )
    except ValueError as error:
        print(f"barrel_gen: {error}", file=sys.stderr)
        return 1
    state = "wrote" if changed else "up-to-date"
    print(f"barrel_gen: {state} {dest} ({count} imports)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
