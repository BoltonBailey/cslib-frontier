#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Run Batteries `runLinter` across glob-built and root-module libraries in a single process.

Usage: python3 -B scripts/run_linter.py [--no-build] [--root DIR] [MODULE ...]

Bare `lake lint` invokes Batteries' `runLinter`, whose `resolveDefaultRootModules` calls
`lib.getModuleArray` on every `defaultTargets` library. When `CslibFrontier` is built from a
Lake `.submodules` glob (`roots = []`, `globs = ["CslibFrontier.+"]`), `getModuleArray` expands
to every library module (~20,000+) and would spawn ~20,000 sequential `importModules` runs.

For any requested module lacking a checked-in `<Module>.lean` file (such as glob-built
`CslibFrontier`), this wrapper generates an ephemeral `<Module>.lean` in a temporary directory
outside the repository, symlinks `.lake/build/lib/lean/<Module>`, compiles `<tmp>/<Module>.olean`
via `lean -R`, prepends `<tmp>` to `LEAN_PATH`, and invokes `runLinter --no-build <Module>`
directly in a single process — zero files written inside the repository tree. Modules with a
checked-in `.lean` file (such as `CslibFrontierResults.Registry`) are linted directly.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import barrel_gen  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MODULES = ("CslibFrontier", "CslibFrontierResults.Registry")


def resolve_linter_env(
    root: Path,
    *,
    allow_build: bool = True,
) -> tuple[str, str, dict[str, str]]:
    """Return `(run_linter_bin, lean_bin, lake_env)` using `lake env`."""
    if allow_build:
        subprocess.run(["lake", "build", "@batteries/runLinter"], cwd=root, check=True)
    probe = (
        "import json, os, shutil; "
        "print(json.dumps({"
        "'runLinter': shutil.which('runLinter'), "
        "'lean': shutil.which('lean'), "
        "'env': dict(os.environ)"
        "}))"
    )
    completed = subprocess.run(
        ["lake", "env", sys.executable, "-B", "-P", "-c", probe],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    lines = [line for line in completed.stdout.splitlines() if line.strip()]
    if not lines:
        raise RuntimeError("`lake env` probe produced no output")
    data = json.loads(lines[-1])
    linter_bin, lean_bin, env = data["runLinter"], data["lean"], data["env"]
    if not linter_bin:
        raise RuntimeError(
            "could not locate `runLinter` in `lake env`; build `@batteries/runLinter` first"
        )
    if not lean_bin:
        raise RuntimeError("could not locate `lean` in `lake env`")
    return linter_bin, lean_bin, {str(k): str(v) for k, v in env.items()}


def _build_ephemeral_olean(
    root: Path,
    module: str,
    temp_dir: Path,
    lean_bin: str,
    base_env: dict[str, str],
) -> dict[str, str]:
    """Compile `<temp_dir>/<Module>.olean` importing all submodules and return augmented env."""
    parts = barrel_gen.validate_module_name(module)
    if len(parts) != 1:
        raise ValueError(f"ephemeral barrel linting supports top-level libraries only: {module!r}")
    built_dir = root / ".lake" / "build" / "lib" / "lean" / parts[0]
    if not built_dir.is_dir():
        raise ValueError(
            f"missing compiled build directory {built_dir}; run `lake build {module}` first"
        )
    submodules = barrel_gen.discover_submodules(root, module)
    link_dir = temp_dir / parts[0]
    if not link_dir.exists():
        link_dir.symlink_to(built_dir.resolve())
    barrel_src = temp_dir / f"{parts[0]}.lean"
    barrel_olean = temp_dir / f"{parts[0]}.olean"
    # Non-module umbrella file imports `module`-system `.olean` files directly without requiring
    # a per-file Lake `--setup` JSON, while giving `runLinter` mainModule == `<Module>`.
    barrel_gen.write_barrel_atomic(
        barrel_src,
        barrel_gen.render_barrel(submodules, module_system=False),
    )
    env = dict(base_env)
    existing = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{temp_dir}{os.pathsep}{existing}" if existing else str(temp_dir)
    compile_res = subprocess.run(
        [lean_bin, "-R", str(temp_dir), "-o", str(barrel_olean), str(barrel_src)],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
    )
    if compile_res.returncode != 0:
        detail = (compile_res.stderr or compile_res.stdout).strip()
        raise RuntimeError(f"failed to compile ephemeral barrel for {module}: {detail}")
    return env


def run_linter(
    root: Path,
    modules: list[str] | None = None,
    *,
    allow_build: bool = True,
    extra_args: list[str] | None = None,
) -> int:
    """Run Batteries `runLinter` over `modules` (default: `CslibFrontier`, `CslibFrontierResults.Registry`)."""
    targets = list(modules) if modules else list(DEFAULT_MODULES)
    linter_bin, lean_bin, base_env = resolve_linter_env(root, allow_build=allow_build)
    extra = list(extra_args or ())

    for module in targets:
        parts = barrel_gen.validate_module_name(module)
        source_file = root.joinpath(*parts).with_suffix(".lean")
        source_dir = root.joinpath(*parts)
        if source_file.is_symlink():
            raise ValueError(f"symlinked module source: {source_file}")
        if source_file.is_file():
            cmd = [linter_bin, "--no-build", *extra, module]
            res = subprocess.run(cmd, cwd=root, env=base_env)
            if res.returncode != 0:
                return res.returncode
            continue
        if source_dir.is_symlink() or not source_dir.is_dir():
            raise ValueError(f"missing Lean module or library directory: {module}")
        with tempfile.TemporaryDirectory(prefix=f"cslib-run-linter-{parts[0]}-") as tmp:
            aug_env = _build_ephemeral_olean(root, module, Path(tmp), lean_bin, base_env)
            cmd = [linter_bin, "--no-build", *extra, module]
            res = subprocess.run(cmd, cwd=root, env=aug_env)
            if res.returncode != 0:
                return res.returncode
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--no-build", action="store_true",
                        help="assume `@batteries/runLinter` and library modules are already built")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="repository root containing lakefile.toml")
    parser.add_argument("modules", nargs="*",
                        help="modules or glob-built libraries to lint (default: CslibFrontier CslibFrontierResults.Registry)")
    args = parser.parse_args(argv)
    try:
        return run_linter(
            args.root.resolve(),
            modules=args.modules or None,
            allow_build=not args.no_build,
        )
    except (ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"run_linter: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
