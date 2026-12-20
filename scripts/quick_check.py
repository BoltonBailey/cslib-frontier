#!/usr/bin/env python3
"""Conservative affected-client checks; never a replacement for the full check."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import threading
import tomllib

try:
    from check_progress import run_logged
    from ci.select_checks import is_bib_path, is_subtree_agents_md, prose_path
except ModuleNotFoundError:
    from scripts.check_progress import run_logged
    from scripts.ci.select_checks import is_bib_path, is_subtree_agents_md, prose_path


class FullCheck(Exception):
    """The change cannot safely use the bounded quick-check path."""


ENCODING_RATCHET = (
    "encoding readability ratchet",
    [sys.executable, "-B", "scripts/check_encoding_readability.py", "--base", "{base}"])
ROOT_NAMESPACE_RATCHET = (
    "root namespace ratchet",
    [sys.executable, "-B", "scripts/check_root_namespaces.py", "--base", "{base}"])
PROJECTION_RATCHET = (
    "projection chain ratchet",
    [sys.executable, "-B", "scripts/frontier_lint.py", "projections", "--base", "{base}"])
# The per-module ratchets of CI's `source-checks` job, which read only the library sources.
RATCHETS = (ENCODING_RATCHET, ROOT_NAMESPACE_RATCHET)

# Data files that no Lean gate reads, each with the source-only check that does read it. A change
# to one runs that check (with `{base}`, the merge base) instead of falling back to the full check.
# Mixed prose edits are handled separately. Changes to the checking tools themselves fall back.
DATA_CHECKS = {
    # Read only by its ratchet, which needs no build (`.github/workflows/lean_action_ci.yml`).
    "scripts/encoding_readability_baseline.json": ENCODING_RATCHET,
}
# Data files read by a post-build ratchet (`frontier_lint.py projections`); changes run that check
# after building instead of falling back to the full check.
POST_BUILD_DATA_CHECKS = {
    "scripts/projection_chains_baseline.json": PROJECTION_RATCHET,
}

# The source-only `source-checks` steps, scoped to the changed Lean files: source hygiene reads the
# files under these roots (its default selection), the ratchets the modules under `RATCHET_ROOT`.
# Each takes seconds; the post-build audits need whole-library outputs that quick mode does not
# build, so they stay in the full check.
HYGIENE_ROOTS = ("CslibFrontier/", "CslibFrontierTests/")
RATCHET_ROOT = "CslibFrontier/"


# `lake lint` runs this driver; quick mode passes it flags that only Batteries' runLinter accepts.
LINT_DRIVER = "batteries/runLinter"
# Non-default modules that define declarations and stay covered by `batteries/runLinter`
# alongside `defaultTargets` (`lake lint -- CslibFrontierResults.Registry` in CI/full checks).
EXTRA_LINT_MODULES = ("CslibFrontierResults.Registry",)

# Non-Lean paths under `scripts/` or `.github/` that `batteries/runLinter` reads directly;
# changes to them must still fall back to whole-library `lake lint`.
# Verified against `.lake/packages/batteries/scripts/runLinter.lean` (`scripts/nolints.json`) and
# all `@[env_linter]` declarations in Batteries, Mathlib and Cslib (`scripts/nolints-style.txt` is
# read only by `lake exe lint-style`, not by `lake lint`).
LINT_READ_PATHS = frozenset({
    "scripts/nolints.json",
})

# Lean scripts invoked by `quick_check.py` itself to compute the `--lint-only` plan; changes to
# them must still fall back to whole-library `lake lint`.
LINT_PLANNER_PATHS = frozenset({
    "scripts/quickimports.lean",
})

# Directory of standalone Lean scripts (`lake env lean --run`) outside `defaultTargets` library
# trees. A `.lean` file under `scripts/` is lint-ignored in `--lint-only` only after
# `_standalone_script_lean_prefixes` verifies against both `base` and `HEAD` `lakefile.toml` that
# every `defaultTargets` entry is a `[[lean_lib]]` and no `[[lean_lib]]` overlaps the directory.
STANDALONE_LEAN_SCRIPT_PREFIXES = ("scripts/",)

# Optional thresholds for `--lint-only`. Defaults are `None` (unbounded) because falling back
# from a valid scoped plan to monolithic `lake lint` OOM-kills 16 GB runners (#13312, #13336);
# callers may still pass explicit `--lint-max-targets` / `--lint-max-modules` caps.
DEFAULT_LINT_MAX_TARGETS: int | None = None
DEFAULT_LINT_MAX_MODULES: int | None = None

# Exit status for `--no-full-fallback` when the change needs the full check; argparse uses 2.
NO_FALLBACK_STATUS = 3


@dataclass
class Plan:
    base: str
    targets: list[str]
    checks: list[tuple[str, list[str]]] = field(default_factory=list)  # (label, command)
    lint: dict[str, list[str]] = field(default_factory=dict)  # lint target -> modules it checks
    restore_files: list[str] = field(default_factory=list)  # affected source paths, not target names
    restore_built: list[str] = field(default_factory=list)  # built aggregates and executable helpers
    deferred: list[str] = field(default_factory=list)  # global test targets left to full CI
    post_build_checks: list[tuple[str, list[str]]] = field(default_factory=list)  # (label, command)


@dataclass
class Executable:
    path: str
    source: Path
    target: str


def git(root: Path, *args: str) -> str:
    result = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)
    if result.returncode or "ambiguous" in result.stderr.lower():
        raise FullCheck(f"Git cannot resolve {args[0]} safely: {result.stderr.strip()}")
    return result.stdout


# An import line as `lake exe mk_all` writes it, with no comment or other text.
AGGREGATE_IMPORT = re.compile(r"(?:public )?import ([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)")


def only_updates_imports(old: str, new: str, added: set[str],
                         removed: set[str] | None = None) -> bool:
    """Whether `new` equals `old` up to inserting `added` and removing `removed` imports."""
    removed_set = removed or set()
    old_rest, removed_seen = [], set()
    for line in old.split("\n"):
        match = AGGREGATE_IMPORT.fullmatch(line)
        if match and match[1] in removed_set and match[1] not in removed_seen:
            removed_seen.add(match[1])
        else:
            old_rest.append(line)
    new_rest, added_seen = [], set()
    for line in new.split("\n"):
        match = AGGREGATE_IMPORT.fullmatch(line)
        if match and match[1] in added and match[1] not in added_seen:
            added_seen.add(match[1])
        else:
            new_rest.append(line)
    return bool(added_seen or removed_seen) and new_rest == old_rest


def imports_from_lean(root: Path, paths: list[str]) -> dict[str, list[str]]:
    helper = Path(__file__).with_name("QuickImports.lean")
    result = subprocess.run(
        ["lake", "env", "lean", "--run", str(helper)], cwd=root,
        input=json.dumps(paths), capture_output=True, text=True,
    )
    if result.returncode:
        raise FullCheck(f"native Lean header parser failed: {result.stderr.strip()}")
    try:
        rows = json.loads(result.stdout)
        parsed = {row["path"]: row["imports"] for row in rows}
        if len(rows) != len(paths) or set(parsed) != set(paths):
            raise ValueError("incomplete or duplicate header results")
        if any(not isinstance(xs, list) or any(not isinstance(x, str) for x in xs)
               for xs in parsed.values()):
            raise ValueError("invalid import names")
        return parsed
    except (ValueError, TypeError, KeyError) as error:
        raise FullCheck(f"invalid native header-parser response: {error}") from error


# A Lake target name; `needs` refers to a target of this package as `@/name`.
TARGET_NAME = r"[A-Za-z_][A-Za-z_0-9]*"


def library_inputs(root: Path) -> dict[str, list[str]]:
    """The files each library `needs` as `[[input_file]]` targets, as checkout-relative paths.

    A library's `needs` makes every one of its modules depend on the listed targets, so Lake
    rebuilds all of them when such a file changes (as for a file read with `include_str`, which
    Lake does not track by itself). Only `needs` entries naming a declared input file of this
    package are in quick-check scope; any other need, or an input file outside the checkout, falls
    back to the full check, and so does a `.lean` file declared as an input file.
    """
    try:
        config = tomllib.loads((root / "lakefile.toml").read_text())
    except (OSError, ValueError) as error:
        raise FullCheck(f"cannot read Lake configuration: {error}") from error
    declared = config.get("input_file", [])
    if not isinstance(declared, list):
        raise FullCheck("invalid input file configuration")
    files: dict[str, str] = {}
    for entry in declared:
        if not isinstance(entry, dict) or set(entry) - {"name", "path", "text"}:
            raise FullCheck("custom Lake input file options need full checks")
        name, path = entry.get("name"), entry.get("path")
        if not isinstance(name, str) or not re.fullmatch(TARGET_NAME, name) or name in files:
            raise FullCheck("unsupported or duplicate input file name")
        # A normalized checkout-relative path, so that it equals Git's name for the file.
        if (not isinstance(path, str) or Path(path).as_posix() != path or Path(path).is_absolute()
                or ".." in Path(path).parts):
            raise FullCheck(f"unsupported input file path {path!r}")
        # A Lean source is a module too: as an input file it would leave the module selection,
        # the hygiene checks and the reverse-import traversal below, so it needs full checks.
        if path.endswith(".lean"):
            raise FullCheck(f"Lean source declared as an input file: {path}")
        # Resolving changes the path if any component is a symlink.
        if not (root / path).is_file() or (root / path).resolve() != root.resolve() / path:
            raise FullCheck(f"missing or symlinked input file {path}")
        files[name] = path
    libraries = config.get("lean_lib", [])
    needs: dict[str, list[str]] = {}
    for library in libraries if isinstance(libraries, list) else []:
        if not isinstance(library, dict) or "needs" not in library:
            continue
        targets = library["needs"]
        if not isinstance(targets, list) or not targets:
            raise FullCheck("invalid Lake library needs")
        paths = []
        for target in targets:
            match = re.fullmatch(f"@/({TARGET_NAME})", target) if isinstance(target, str) else None
            if not match or match[1] not in files:
                raise FullCheck(f"Lake library needs {target!r}, which is not a declared input "
                                "file; other needs need full checks")
            paths.append(files[match[1]])
        needs[library.get("name", "")] = paths
    return needs


SLICE_GLOB = re.compile(r"([A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)+)\.([+*])\Z")


def _is_slice_library(root: Path, library: dict, name: str, aggregator: Path, directory: Path,
                      explicit_defaults: set[str] | None, covered_roots: set[str]) -> bool:
    """Whether `library` is a non-default sub-glob alias inside an earlier default library root.

    Such a slice (`roots = []`, `globs = ["Root.Area.+", ...]`, with no `srcDir`, `leanOptions` or
    `allowNonModules` overrides, placed after `Root`) introduces no new source files, changes no
    module's compilation options or Lake ownership, and is excluded from `defaultTargets`.
    """
    if explicit_defaults is None or name in explicit_defaults:
        return False
    if set(library) != {"name", "roots", "globs"} or library.get("roots") != []:
        return False
    if aggregator.exists() or directory.exists():
        return False
    globs = library.get("globs")
    if not isinstance(globs, list) or not globs or not all(isinstance(g, str) for g in globs):
        return False
    for glob in globs:
        match = SLICE_GLOB.fullmatch(glob)
        if match is None:
            return False
        stem, kind = match.groups()
        if not any(stem.startswith(covered + ".") for covered in covered_roots):
            return False
        sub_path = root / Path(*stem.split("."))
        if sub_path.is_symlink() or not sub_path.is_dir():
            return False
        umbrella = sub_path.with_suffix(".lean")
        if kind == "*" and (umbrella.is_symlink() or not umbrella.is_file()):
            return False
    return True


def source_modules(root: Path) -> tuple[dict[str, str], set[str], set[str]]:
    if (root / "lakefile.lean").exists():
        raise FullCheck("dynamic Lake configuration is outside quick-check scope")
    try:
        config = tomllib.loads((root / "lakefile.toml").read_text())
    except (OSError, ValueError) as error:
        raise FullCheck(f"cannot read Lake configuration: {error}") from error
    if config.get("srcDir", ".") != ".":
        raise FullCheck("package source directory is outside quick-check scope")
    defaults_raw = config.get("defaultTargets")
    if defaults_raw is not None and (
            not isinstance(defaults_raw, list)
            or any(not isinstance(item, str) for item in defaults_raw)):
        raise FullCheck("invalid default targets")
    explicit_defaults = set(defaults_raw) if defaults_raw is not None else None
    libraries = config.get("lean_lib", [])
    if not isinstance(libraries, list) or not libraries:
        raise FullCheck("no Lake libraries were discovered")
    modules: dict[str, str] = {}
    physical_sources: set[Path] = set()
    aggregates: set[str] = set()
    roots: set[str] = set()
    default_plain_roots: set[str] = set()
    # `needs` is supported only on declared input files; `library_inputs` checks it.
    allowed = {"name", "srcDir", "leanOptions", "allowNonModules", "roots", "globs", "needs"}
    library_inputs(root)
    for library in libraries:
        if not isinstance(library, dict) or set(library) - allowed:
            raise FullCheck("custom Lake library options need full checks")
        name = library.get("name", "")
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            raise FullCheck("unsupported library name")
        source = root / library.get("srcDir", ".")
        if source.is_symlink() or not source.resolve().is_relative_to(root.resolve()):
            raise FullCheck("library source directory escapes the checkout")
        relative = Path(*name.split("."))
        aggregator = source / relative.with_suffix(".lean")
        directory = source / relative
        if _is_slice_library(root, library, name, aggregator, directory,
                             explicit_defaults, default_plain_roots):
            continue
        # The one supported standalone glob layout: no roots and exactly the library's own
        # submodules (`roots = []`, `globs = ["Name.+"]`), which Lake builds without an aggregator.
        globbed = "roots" in library or "globs" in library
        if globbed and (library.get("roots") != [] or library.get("globs") != [f"{name}.+"]):
            raise FullCheck("custom Lake library roots/globs need full checks")
        if globbed and aggregator.exists():
            raise FullCheck(f"glob library {name} also has an aggregator file")
        if (not globbed and not aggregator.is_file()) or not directory.is_dir():
            raise FullCheck(f"missing library root {name}")
        # rglob does not descend through directory symlinks: reject them explicitly,
        # including the library root, before trusting the discovered import graph.
        if directory.is_symlink() or any(path.is_symlink() for path in directory.rglob("*")):
            raise FullCheck("symlinked source directories/files need full checks")
        roots.add(name)
        if not globbed:
            aggregates.add(name)
        if (
            (not globbed and set(library) == {"name"})
            or (globbed and set(library) <= {"name", "roots", "globs"})
        ) and (explicit_defaults is None or name in explicit_defaults):
            default_plain_roots.add(name)
        for path in [*([] if globbed else [aggregator]), *sorted(directory.rglob("*.lean"))]:
            if path.is_symlink() or not path.resolve().is_relative_to(source.resolve()):
                raise FullCheck("symlinked source file is outside quick-check scope")
            parts = path.relative_to(source).with_suffix("").parts
            if any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in parts):
                raise FullCheck("unsupported source module path")
            module = ".".join(parts)
            if module in modules:
                raise FullCheck(f"ambiguous local module {module}")
            if path.resolve() in physical_sources:
                raise FullCheck("overlapping library source paths need full checks")
            physical_sources.add(path.resolve())
            modules[module] = path.relative_to(root).as_posix()
    return modules, aggregates, roots


def executable_sources(root: Path) -> list[Executable]:
    """Executable roots and their source directories, for detecting omitted clients.

    Executables importing local modules must be built explicitly: the default build may omit
    them. The project's validation tools only import dependencies and need no additional build.
    """
    config = tomllib.loads((root / "lakefile.toml").read_text())
    executables = config.get("lean_exe", [])
    if not isinstance(executables, list):
        raise FullCheck("invalid executable configuration")
    sources: list[Executable] = []
    for executable in executables:
        if not isinstance(executable, dict):
            raise FullCheck("invalid executable configuration")
        target = executable.get("name", "")
        if not isinstance(target, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9-]*", target):
            raise FullCheck("unsupported executable name")
        name = executable.get("root", target)
        if not isinstance(name, str) or not re.fullmatch(
                r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            raise FullCheck("unsupported executable root")
        source = root / executable.get("srcDir", ".")
        path = source / Path(*name.split(".")).with_suffix(".lean")
        if (source.is_symlink() or path.is_symlink() or not path.is_file()
                or not path.resolve().is_relative_to(root.resolve())):
            raise FullCheck("missing or symlinked executable source")
        sources.append(Executable(path.resolve().relative_to(root.resolve()).as_posix(),
                                  source.resolve(), f"@/{target}"))
    return sources


def lint_scope(root: Path, aggregates: set[str], affected: set[str],
               reverse: dict[str, set[str]]) -> dict[str, list[str]]:
    """The fewest modules to lint the affected modules through, each with the modules it checks.

    `lake lint` runs the linters on the modules of the default-target libraries. A change can make
    an argument of an importing client unused, so every affected module of those libraries is
    listed, not only the changed ones. Linting a module covers the declarations of its package
    (first name component) throughout its import closure; a module with no affected importer in
    its own package is therefore linted directly, and covers every listed module it imports. Each
    listed module is assigned to one such target above it, so no declaration is linted twice.
    """
    config = tomllib.loads((root / "lakefile.toml").read_text())
    driver = config.get("lintDriver")
    if driver is None:
        return {}  # No lint gate is configured.
    if driver != LINT_DRIVER:
        raise FullCheck(f"lint driver {driver!r} is outside quick-check scope")
    defaults = config.get("defaultTargets", [])
    if not isinstance(defaults, list) or any(not isinstance(name, str) for name in defaults):
        raise FullCheck("invalid default targets")
    listed = {module for module in affected - aggregates
              if any(module.startswith(name + ".") for name in defaults)
              or module in EXTRA_LINT_MODULES}
    package = lambda module: module.split(".")[0]
    above = {module: {consumer for consumer in reverse[module]
                      if consumer in listed and package(consumer) == package(module)}
             for module in listed}
    lint: dict[str, list[str]] = {module: [] for module in listed if not above[module]}
    for module in sorted(listed):
        # Every listed importer chain in the package ends at a target, which imports `module`.
        reached, queue = {module}, deque([module])
        while queue:
            for consumer in above[queue.popleft()] - reached:
                reached.add(consumer)
                queue.append(consumer)
        lint[min(reached & lint.keys())].append(module)
    return dict(sorted(lint.items()))


def mixed_prose(path: str) -> bool:
    # The shell preflight checks manual pages. The assumptions inventory also has a whole-library
    # compiled checker, so leave changes to it on the full route.
    return (prose_path(path) or is_bib_path(path)
            or (re.fullmatch(r"manual/(?:[a-z][a-z0-9-]*/)?[A-Za-z0-9_-]+\.md", path) is not None
                and path != "manual/programs-crypto-and-probability/assumptions.md"))


def _non_default_library_meta(raw: str) -> tuple[dict[str, tuple[str, str]], tuple[str, ...]]:
    """Prefix map `prefix -> (name, srcDir)` and non-default prefixes from `raw`."""
    try:
        config = tomllib.loads(raw)
    except (ValueError, TypeError):
        return {}, ()
    if not isinstance(config, dict):
        return {}, ()
    defaults = config.get("defaultTargets")
    if not isinstance(defaults, list) or not defaults or not all(isinstance(n, str) for n in defaults):
        return {}, ()
    default_set = set(defaults)
    libs = config.get("lean_lib", [])
    if not isinstance(libs, list):
        return {}, ()
    valid_name = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*")
    default_prefixes: list[str] = []
    for lib in libs:
        if not isinstance(lib, dict):
            continue
        name = lib.get("name", "")
        if not isinstance(name, str) or name not in default_set or not valid_name.fullmatch(name):
            continue
        src = lib.get("srcDir", ".")
        if not isinstance(src, str) or PurePosixPath(src).is_absolute() or ".." in PurePosixPath(src).parts:
            continue
        rel = (PurePosixPath(src) / PurePosixPath(*name.split("."))).as_posix().rstrip("/")
        if rel and rel != ".":
            default_prefixes.append(rel + "/")
    root_dirs: dict[str, tuple[str, str]] = {}
    prefixes: list[str] = []
    for lib in libs:
        if not isinstance(lib, dict):
            continue
        name = lib.get("name", "")
        if not isinstance(name, str) or not valid_name.fullmatch(name):
            continue
        if any(name == d or name.startswith(d + ".") for d in default_set):
            continue
        globbed = "roots" in lib or "globs" in lib
        if globbed and (lib.get("roots") != [] or lib.get("globs") != [f"{name}.+"]):
            continue
        src = lib.get("srcDir", ".")
        if not isinstance(src, str) or PurePosixPath(src).is_absolute() or ".." in PurePosixPath(src).parts:
            continue
        src_norm = PurePosixPath(src).as_posix()
        rel = (PurePosixPath(src) / PurePosixPath(*name.split("."))).as_posix().rstrip("/")
        prefix = (rel + "/") if rel and rel != "." else ""
        if prefix and not any(prefix.startswith(dp) or dp.startswith(prefix) for dp in default_prefixes):
            root_dirs[prefix] = (name, src_norm)
            prefixes.append(prefix)
    return root_dirs, tuple(prefixes)


def _validated_lake_lib_layout(
    head_raw: str, base_raw: str,
) -> tuple[list[dict], set[str], set[str], list[str], set[str]] | None:
    """Validate `head_raw`/`base_raw` `lakefile.toml` and collect all `[[lean_lib]]` coverage.

    Returns `(configs, all_defaults, lib_src_dirs, lib_prefixes, lib_roots)` only when both configs
    parse cleanly, use root `srcDir = "."`, list only declared `[[lean_lib]]` targets in
    `defaultTargets`, and have valid library `srcDir`/`roots`/`globs` entries; otherwise `None`.
    """
    if not head_raw or not base_raw:
        return None
    configs: list[dict] = []
    for raw in (head_raw, base_raw):
        try:
            config = tomllib.loads(raw)
        except (ValueError, TypeError):
            return None
        if not isinstance(config, dict) or config.get("srcDir", ".") != ".":
            return None
        configs.append(config)
    valid_name = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*")
    all_defaults: set[str] = set()
    lib_src_dirs: set[str] = set()
    lib_prefixes: list[str] = []
    lib_roots: set[str] = set()
    for config in configs:
        defaults = config.get("defaultTargets")
        if (not isinstance(defaults, list) or not defaults
                or not all(isinstance(n, str) and n for n in defaults)):
            return None
        default_set = set(defaults)
        if len(default_set) != len(defaults):
            return None
        all_defaults.update(default_set)
        libs = config.get("lean_lib", [])
        if not isinstance(libs, list):
            return None
        lib_names: set[str] = set()
        for lib in libs:
            if not isinstance(lib, dict):
                return None
            lib_name = lib.get("name", "")
            if not isinstance(lib_name, str) or not valid_name.fullmatch(lib_name):
                return None
            lib_names.add(lib_name)
            src = lib.get("srcDir", ".")
            if not isinstance(src, str) or PurePosixPath(src).is_absolute() or ".." in PurePosixPath(src).parts:
                return None
            src_norm = PurePosixPath(src).as_posix()
            lib_src_dirs.add(src_norm)
            names = [lib_name]
            for field in ("roots", "globs"):
                if field not in lib:
                    continue
                vals = lib[field]
                if not isinstance(vals, list):
                    return None
                for item in vals:
                    if not isinstance(item, str):
                        return None
                    stripped = item.removesuffix(".+").removesuffix(".*")
                    if not valid_name.fullmatch(stripped):
                        return None
                    names.append(stripped)
            for name in names:
                rel = (PurePosixPath(src_norm) / PurePosixPath(*name.split("."))).as_posix().rstrip("/")
                if rel and rel != ".":
                    lib_prefixes.append(rel + "/")
                    lib_roots.add(rel + ".lean")
        # Require every default target to be a `[[lean_lib]]` so no `[[lean_exe]]` is linted by default.
        if not default_set.issubset(lib_names):
            return None
    return configs, all_defaults, lib_src_dirs, lib_prefixes, lib_roots


def _standalone_lean_exe_paths(head_raw: str, base_raw: str) -> frozenset[str]:
    """Return `.lean` root paths of standalone `[[lean_exe]]` targets outside all `[[lean_lib]]` trees.

    A `[[lean_exe]]` whose normalized `srcDir` is distinct from every `[[lean_lib]]`'s `srcDir` and
    whose root source path does not overlap any `[[lean_lib]]` prefix, root aggregate, or `srcDir`
    subtree cannot be linted by root `lake lint` (`defaultTargets` only, once every `defaultTargets`
    entry is verified to be a `[[lean_lib]]`) or imported by any library module. Fails closed to
    `frozenset()` on malformed configs or any `[[lean_exe]]` in `defaultTargets`.
    """
    layout = _validated_lake_lib_layout(head_raw, base_raw)
    if layout is None:
        return frozenset()
    configs, all_defaults, lib_src_dirs, lib_prefixes, lib_roots = layout
    valid_name = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*")
    exe_paths: set[str] = set()
    for config in configs:
        exes = config.get("lean_exe", [])
        if not isinstance(exes, list):
            return frozenset()
        for exe in exes:
            if not isinstance(exe, dict):
                return frozenset()
            exe_name = exe.get("name", "")
            if not isinstance(exe_name, str) or not exe_name or exe_name in all_defaults:
                continue
            root_mod = exe.get("root", "")
            if not isinstance(root_mod, str) or not valid_name.fullmatch(root_mod):
                continue
            src = exe.get("srcDir", ".")
            if not isinstance(src, str) or PurePosixPath(src).is_absolute() or ".." in PurePosixPath(src).parts:
                continue
            src_norm = PurePosixPath(src).as_posix()
            if src_norm in lib_src_dirs:
                continue
            rel = (PurePosixPath(src_norm) / PurePosixPath(*root_mod.split("."))).with_suffix(".lean").as_posix()
            if (rel in lib_roots or any(rel.startswith(lp) for lp in lib_prefixes)
                    or any(rel.startswith(ls + "/") for ls in lib_src_dirs if ls != ".")):
                continue
            exe_paths.add(rel)
    return frozenset(exe_paths)


def _standalone_script_lean_prefixes(head_raw: str, base_raw: str) -> tuple[str, ...]:
    """Return subset of `STANDALONE_LEAN_SCRIPT_PREFIXES` disjoint from every `[[lean_lib]]` tree.

    Standalone `.lean` files under `scripts/` (run via `lake env lean --run`) cannot be linted by
    `lake lint` or imported by any library module once both `base` and `HEAD` verify that every
    `defaultTargets` entry is a `[[lean_lib]]` and no `[[lean_lib]]` `srcDir`, prefix, or root
    overlaps the directory (checked case-insensitively). Fails closed to `()` on malformed configs.
    """
    layout = _validated_lake_lib_layout(head_raw, base_raw)
    if layout is None:
        return ()
    _configs, _all_defaults, lib_src_dirs, lib_prefixes, lib_roots = layout
    src_lower = {ls.lower() for ls in lib_src_dirs}
    pref_lower = [lp.lower() for lp in lib_prefixes]
    root_lower = {lr.lower() for lr in lib_roots}
    safe: list[str] = []
    for prefix in STANDALONE_LEAN_SCRIPT_PREFIXES:
        pl = prefix.lower()
        stem = pl.rstrip("/")
        if (
            stem in src_lower
            or any(ls.startswith(pl) or pl.startswith(ls + "/") for ls in src_lower if ls != ".")
            or any(lp == pl or lp.startswith(pl) or pl.startswith(lp) for lp in pref_lower)
            or any(lr.startswith(pl) for lr in root_lower)
        ):
            continue
        safe.append(prefix)
    return tuple(safe)


def _head_root_dirs(raw: str, roots: set[str]) -> dict[str, tuple[str, str]]:
    """Map directory prefixes to `(name, srcDir)` for `HEAD` library `roots`."""
    try:
        libs = tomllib.loads(raw).get("lean_lib", [])
    except (ValueError, TypeError):
        return {}
    out: dict[str, tuple[str, str]] = {}
    for lib in libs if isinstance(libs, list) else []:
        if not isinstance(lib, dict):
            continue
        name = lib.get("name", "")
        if not isinstance(name, str) or name not in roots:
            continue
        src = lib.get("srcDir", ".")
        if not isinstance(src, str) or PurePosixPath(src).is_absolute() or ".." in PurePosixPath(src).parts:
            continue
        src_norm = PurePosixPath(src).as_posix()
        rel = (PurePosixPath(src) / PurePosixPath(*name.split("."))).as_posix().rstrip("/")
        if rel and rel != ".":
            out[rel + "/"] = (name, src_norm)
    return out


def _referenced_input_defs(libs: list[dict], inputs: list) -> dict[str, dict]:
    needed_names = {
        target.removeprefix("@/")
        for lib in libs
        for target in (lib.get("needs") if isinstance(lib.get("needs"), list) else [])
        if isinstance(target, str) and target.startswith("@/")
    }
    return {
        entry["name"]: entry
        for entry in inputs
        if isinstance(entry, dict) and entry.get("name") in needed_names
    }


def _lakefile_lint_signature(
    raw: str,
) -> tuple[dict, list[dict], dict[str, dict], dict[str, tuple[dict, dict[str, dict]]]]:
    """Extract lint-relevant package, default-library, and non-default library signatures."""
    config = tomllib.loads(raw)
    if not isinstance(config, dict):
        raise ValueError("invalid lakefile table")
    defaults = config.get("defaultTargets")
    if not isinstance(defaults, list) or not defaults or not all(isinstance(n, str) for n in defaults):
        raise ValueError("invalid defaultTargets")
    default_set = set(defaults)
    ignored_top = {"lean_lib", "lean_exe", "input_file", "testDriver"}
    pkg = {key: val for key, val in config.items() if key not in ignored_top}
    libs = config.get("lean_lib", [])
    if not isinstance(libs, list) or not all(isinstance(lib, dict) for lib in libs):
        raise ValueError("invalid lean_lib list")
    inputs = config.get("input_file", [])
    if not isinstance(inputs, list):
        raise ValueError("invalid input_file list")
    default_libs = sorted(
        (lib for lib in libs if lib.get("name") in default_set),
        key=lambda lib: str(lib["name"]),
    )
    if [lib.get("name") for lib in default_libs] != sorted(default_set):
        raise ValueError("missing or duplicate defaultTargets lean_lib")
    needed_inputs = _referenced_input_defs(default_libs, inputs)
    non_default: dict[str, tuple[dict, dict[str, dict]]] = {}
    for lib in libs:
        name = lib.get("name")
        if isinstance(name, str) and name not in default_set:
            non_default[name] = (lib, _referenced_input_defs([lib], inputs))
    return pkg, default_libs, needed_inputs, non_default


def _lakefile_lint_delta(head_raw: str, base_raw: str) -> tuple[bool, set[str]]:
    """Return `(lint_config_unchanged, changed_non_default_libs)` across `base` and `HEAD`."""
    try:
        h_pkg, h_libs, h_inputs, h_other = _lakefile_lint_signature(head_raw)
        b_pkg, b_libs, b_inputs, b_other = _lakefile_lint_signature(base_raw)
    except (ValueError, TypeError):
        return False, set()
    if (h_pkg, h_libs, h_inputs) != (b_pkg, b_libs, b_inputs):
        return False, set()
    changed_other = {name for name, sig in h_other.items() if b_other.get(name) != sig}
    return True, changed_other


def lint_unaffected_path(path: str) -> bool:
    """Whether `path` is outside root `lake lint` inputs (guides, docs, workflows, scripts).

    Used only by `--lint-only` (`run_lint_only`). Local `quick_check.py` still falls back on
    these paths so the full check validates script, guide and workflow changes.
    """
    posix = PurePosixPath(path)
    if posix.as_posix() != path or posix.is_absolute() or ".." in posix.parts:
        return False
    if path.lower() in LINT_READ_PATHS:
        return False
    if path.startswith("guide/"):
        return True
    if path.lower().endswith(".lean"):
        return False
    if path in {"NOTICE", "LICENSE", "CLAUDE.md", ".gitignore", ".gitattributes"}:
        return True
    return path.startswith((
        ".github/", ".agents/", "scripts/", "manual/", "roadmap/", "policy/", "results/",
        "review/", "docbuild/", "tools/", "sources/",
    ))


def _recorded_head_parents(root: Path) -> set[str]:
    """Commit SHAs recorded in `HEAD`'s `parent` headers (ignoring `.git/shallow` grafts)."""
    parents: set[str] = set()
    for line in git(root, "cat-file", "-p", "HEAD").splitlines():
        if not line:
            break
        if line.startswith("parent "):
            parents.add(line.split(" ", 1)[1].strip())
    return parents


def _resolve_merge_base(root: Path, base_ref: str) -> str:
    if git(root, "ls-files", "--unmerged", "-z"):
        raise FullCheck("unresolved merge entries")
    reference = git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}").strip()
    merge_base = subprocess.run(
        ["git", "merge-base", "--all", reference, "HEAD"],
        cwd=root, capture_output=True, text=True,
    )
    if merge_base.returncode == 0 and "ambiguous" not in merge_base.stderr.lower():
        bases = merge_base.stdout.splitlines()
        if len(bases) != 1:
            raise FullCheck("comparison needs exactly one merge base")
        return bases[0]
    if (merge_base.returncode == 1
            and git(root, "rev-parse", "--is-shallow-repository").strip() == "true"
            and reference in _recorded_head_parents(root)):
        # In a shallow `depth=1` CI checkout (`actions/checkout`), `HEAD` and its fetched parent
        # are both grafted in `.git/shallow`, so `git merge-base` returns 1 even though `reference`
        # is literally a direct parent recorded in `HEAD`'s commit header.
        return reference
    raise FullCheck(f"Git cannot resolve merge-base safely: {merge_base.stderr.strip()}")


def _git_changed_entries(root: Path, base: str) -> tuple[list[tuple[str, str]], set[str]]:
    fields = git(root, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, "--").split("\0")
    fields = fields[:-1] if fields[-1] == "" else fields
    if len(fields) % 2:
        raise FullCheck("unexpected Git change-list format")
    changes = list(zip(fields[::2], fields[1::2]))
    untracked = {
        p for p in git(root, "ls-files", "--others", "--exclude-standard", "-z").split("\0") if p
    }
    changes += [("A", p) for p in sorted(untracked)]
    return changes, untracked


def _is_metadata_prose(path: str) -> bool:
    return (
        is_bib_path(path)
        or path in {"ROADMAP.md", "AGENTS.md"}
        or path.startswith("roadmap/")
        or is_subtree_agents_md(path)
    )


def make_plan(root: Path, base_ref: str = "origin/main", parser=None, *,
              focused: bool = False, lint_only: bool = False) -> Plan:
    base = _resolve_merge_base(root, base_ref)
    changes, _untracked = _git_changed_entries(root, base)
    # An input file a library needs rebuilds all of that library's modules (`library_inputs`).
    needed_inputs: dict[str, set[str]] = defaultdict(set)
    for library, paths in library_inputs(root).items():
        for path in paths:
            needed_inputs[path].add(library)
    mixed = lint_only or any(path.endswith(".lean") for _, path in changes)
    prose = {path for _, path in changes if mixed_prose(path)} if mixed else set()
    head_lake = ""
    base_non_default_dirs: dict[str, tuple[str, str]] = {}
    non_default_prefixes: tuple[str, ...] = ()
    lakefile_lint_safe = False
    changed_non_default_libs: set[str] = set()
    standalone_exe_paths: frozenset[str] = frozenset()
    standalone_script_prefixes: tuple[str, ...] = ()
    if lint_only:
        lake_path = root / "lakefile.toml"
        head_lake = (lake_path.read_text()
                     if lake_path.is_file() and not lake_path.is_symlink() else "")
        try:
            base_lake = git(root, "show", f"{base}:lakefile.toml")
        except FullCheck:
            base_lake = ""
        _h_dirs, h_prefixes = _non_default_library_meta(head_lake)
        base_non_default_dirs, b_prefixes = _non_default_library_meta(base_lake)
        non_default_prefixes = tuple(dict.fromkeys([*h_prefixes, *b_prefixes]))
        if head_lake and base_lake:
            lakefile_lint_safe, changed_non_default_libs = _lakefile_lint_delta(head_lake, base_lake)
            standalone_exe_paths = _standalone_lean_exe_paths(head_lake, base_lake)
            standalone_script_prefixes = _standalone_script_lean_prefixes(head_lake, base_lake)

    def is_lint_ignored(path: str) -> bool:
        posix = PurePosixPath(path)
        if posix.as_posix() != path or posix.is_absolute() or ".." in posix.parts:
            return False
        if (path.lower() in LINT_READ_PATHS or path.lower() in LINT_PLANNER_PATHS
                or path in needed_inputs):
            return False
        if path == "lakefile.toml":
            return lakefile_lint_safe
        if path in standalone_exe_paths:
            return True
        if path.endswith(".lean") and path.startswith(standalone_script_prefixes):
            return True
        if lint_unaffected_path(path):
            return True
        return not path.lower().endswith(".lean") and path.startswith(non_default_prefixes)

    lint_ignored = {path for _, path in changes if is_lint_ignored(path)} if lint_only else set()
    deleted_lean: list[str] = []
    for status, path in changes:
        if status == "D" and path in lint_ignored:
            continue
        if lint_only and status == "D" and path.endswith(".lean"):
            deleted_lean.append(path)
            continue
        if status not in {"A", "M"}:
            raise FullCheck(f"deleted, renamed or unusual change: {path}")
        source = root / path
        if path in prose and (source.resolve() != root.resolve() / path or not source.is_file()):
            raise FullCheck(f"symlinked or missing prose input: {path}")
        if path in lint_ignored and (source.resolve() != root.resolve() / path or not source.is_file()):
            raise FullCheck(f"symlinked or missing non-Lean input: {path}")
        if (not path.endswith(".lean") and path not in DATA_CHECKS
                and path not in POST_BUILD_DATA_CHECKS and path not in prose
                and path not in lint_ignored and path not in needed_inputs):
            raise FullCheck(f"non-Lean change: {path}")
    changed_paths = {p for _, p in changes}
    checks = [(label, [base if part == "{base}" else part for part in command])
              for path, (label, command) in DATA_CHECKS.items() if path in changed_paths]
    post_build_data_checks = [
        (label, [base if part == "{base}" else part for part in command])
        for path, (label, command) in POST_BUILD_DATA_CHECKS.items() if path in changed_paths
    ]
    status_by_path = {path: status for status, path in changes}
    bib_prose = sorted(p for p in prose if is_bib_path(p))
    if bib_prose and not lint_only:
        # Removed or edited entries can break existing compiled inventories. Limit the local
        # route to inserting lines (or adding a new `bib/*.bib` shard), the common case when a
        # paper is cited for the first time.
        for bib_path in bib_prose:
            if status_by_path.get(bib_path) == "A":
                continue
            new_lines = iter((root / bib_path).read_text().splitlines())
            if not all(line in new_lines
                       for line in git(root, "show", f"{base}:{bib_path}").splitlines()):
                raise FullCheck("existing bibliography entries changed")
        checks.append(("documentation configuration and bibliography",
                       [sys.executable, "-B", "scripts/check_docs.py", "--config-only"]))
    changed_inputs = {path for _, path in changes if path in needed_inputs}
    changes = [(status, path) for status, path in changes
               if path not in DATA_CHECKS and path not in POST_BUILD_DATA_CHECKS
               and path not in prose and path not in lint_ignored and path not in changed_inputs]
    hygiene = sorted(path for status, path in changes
                     if status != "D" and path.startswith(HYGIENE_ROOTS))
    metadata = any(_is_metadata_prose(p) for p in prose)
    if hygiene or metadata:
        label = "source hygiene and bibliography/roadmap checks" if metadata else "source hygiene (changed files)"
        checks.insert(0, (label,
                          [sys.executable, "-B", "scripts/check_hygiene.py", "--check-simp",
                           *(["--check-metadata"] if metadata else []), "--", *hygiene]))
    post_build_checks: list[tuple[str, list[str]]] = list(post_build_data_checks)
    if hygiene:
        # CI's changed-file lints that read only sources: a section-level `@[expose]` with no
        # definition and new tests that only restate signatures. The module-doc name lint reads
        # whole-library build outputs, so it stays in the full check; dead-code and projection
        # checks read compiled `.olean`/`.ilean` outputs of changed files, so they run post-build.
        checks.insert(1, ("changed-file source lints (doc-name lint skipped)",
                          [sys.executable, "-B", "scripts/check_changed_files.py", "--base", base,
                           "--source-only"]))
        post_build_checks.append(("dead code (changed files)",
                                  [sys.executable, "-B", "scripts/frontier_lint.py", "dead-code",
                                   "--base", base]))
    if any(path.startswith(RATCHET_ROOT) for _, path in changes):
        for label, command in RATCHETS:
            ratchet = (label, [base if part == "{base}" else part for part in command])
            if ratchet not in checks:
                checks.append(ratchet)
        proj_ratchet = (
            PROJECTION_RATCHET[0],
            [base if part == "{base}" else part for part in PROJECTION_RATCHET[1]],
        )
        if proj_ratchet not in post_build_checks:
            post_build_checks.append(proj_ratchet)
    modules, aggregates, roots = source_modules(root)
    deleted_modules: set[str] = set()
    deleted_root_dirs = {**base_non_default_dirs, **_head_root_dirs(head_lake, roots)} if lint_only else {}
    for path in deleted_lean:
        match_src = next((src for prefix, (_name, src) in deleted_root_dirs.items()
                          if path.startswith(prefix)), None)
        if match_src is None:
            raise FullCheck(f"deleted, renamed or unusual change: {path}")
        rel = PurePosixPath(path) if match_src == "." else PurePosixPath(path).relative_to(match_src)
        parts = rel.with_suffix("").parts
        if not parts or any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in parts):
            raise FullCheck(f"deleted, renamed or unusual change: {path}")
        mod = ".".join(parts)
        if mod in aggregates:
            raise FullCheck(f"deleted, renamed or unusual change: {path}")
        deleted_modules.add(mod)
    visible = set(git(root, "ls-files", "-z").split("\0")) | {p for _, p in changes}
    by_path = {path: module for module, path in modules.items()}
    if set(by_path) - visible:
        raise FullCheck("ignored local Lean source has no reliable Git change record")
    if set(needed_inputs) - visible:
        raise FullCheck("ignored input file has no reliable Git change record")
    changed: set[str] = set()
    for status, path in changes:
        if status == "D":
            continue
        if path not in by_path:
            raise FullCheck(f"changed Lean source outside known libraries: {path}")
        # runLinter's `--only-modules` is unsound when a linter itself changes.
        if "env_linter" in (root / path).read_text(errors="replace"):
            raise FullCheck(f"changed source mentions a linter: {path}")
        changed.add(by_path[path])
    added = {by_path[path] for status, path in changes if status == "A"}
    for aggregate in sorted(changed & aggregates):
        # `lake exe mk_all` adds an import line for each new module (and in `--lint-only`, drops
        # imports of deleted modules). The aggregate stays in `changed`, so its importing clients
        # are built; any other edit falls back.
        if not only_updates_imports(git(root, "show", f"{base}:{modules[aggregate]}"),
                                    (root / modules[aggregate]).read_text(),
                                    added - aggregates,
                                    deleted_modules if lint_only else set()):
            raise FullCheck(f"library import aggregate {aggregate} changed beyond imports of "
                            "modules this change adds"
                            + (" or deletes" if lint_only and deleted_modules else ""))
    # The modules to rebuild: the changed ones and every module of a library needing a changed
    # input file. Only `changed` holds edited sources, for the aggregate and linter checks above.
    rebuilt_libraries = changed_non_default_libs | {
        library for path in changed_inputs for library in needed_inputs[path]
    }
    rebuilt = changed | {module for library in rebuilt_libraries
                         for module in modules
                         if module == library or module.startswith(library + ".")}
    if lint_only and not rebuilt:
        lint = lint_scope(root, aggregates, set(), defaultdict(set))
        return Plan(base, [], checks, lint)
    executables = executable_sources(root)
    imports = (parser or imports_from_lean)(
        root, list(dict.fromkeys([*by_path, *(exe.path for exe in executables)])))
    reverse: dict[str, set[str]] = defaultdict(set)
    for path, dependencies in imports.items():
        if path not in by_path:
            continue
        consumer = by_path[path]
        for dependency in dependencies:
            if any(dependency == r or dependency.startswith(r + ".") for r in roots):
                if dependency not in modules:
                    raise FullCheck(f"missing local import {dependency} in {path}")
                reverse[dependency].add(consumer)
    affected = set(rebuilt)
    queue = deque(sorted(rebuilt))
    while queue:
        for consumer in sorted(reverse[queue.popleft()]):
            if consumer not in affected:
                affected.add(consumer)
                queue.append(consumer)
    executable_targets: set[str] = set()
    executable_local_imports: set[str] = set()
    unindexed_executable_helper = False
    for exe in executables:
        exe_affected = by_path.get(exe.path) in affected
        for dependency in imports[exe.path]:
            if any(dependency == r or dependency.startswith(r + ".") for r in roots):
                if dependency not in modules:
                    raise FullCheck(f"missing local import {dependency} in {exe.path}")
                executable_local_imports.add(dependency)
                if dependency in affected:
                    exe_affected = True
            elif rebuilt and any(
                    (directory / Path(*dependency.split(".")).with_suffix(".lean")).exists()
                    for directory in (exe.source, root)):
                # A helper outside the library graph may import a changed module indirectly.
                # Build its executable conservatively instead of silently omitting that client.
                unindexed_executable_helper = True
                exe_affected = True
        if rebuilt and exe_affected:
            executable_targets.add(exe.target)
    # Only named whole-library tests with no importing client may be deferred. Keep directly
    # edited tests and every ordinary client, including clients that import the aggregate.
    deferred = set()
    # Unindexed executable helpers can import further local modules outside this graph; indexed
    # library imports of executables are checked explicitly via `executable_local_imports`.
    if focused and not unindexed_executable_helper:
        global_tests = {"CslibFrontierTests.Axioms"}
        deferred = {test for test in (affected & global_tests) - rebuilt - executable_local_imports
                    if not reverse[test]}
        affected -= deferred
    # Traverse aggregates above: a real client importing one must never disappear from the plan.
    selected_executables = [exe for exe in executables if exe.target in executable_targets]
    # An aggregate may warn on an import even when its importing client elaborates silently.
    # Audit aggregates on built clients' import paths, not every root aggregate touched by the
    # change. Unindexed executable helpers are outside this graph; include their built aggregates
    # conservatively.
    needed = (affected - aggregates) | {
        dependency for exe in selected_executables
        for dependency in imports[exe.path] if dependency in modules
    }
    queue = deque(sorted(needed))
    while queue:
        for dependency in imports[modules[queue.popleft()]]:
            if dependency in modules and dependency not in needed:
                needed.add(dependency)
                queue.append(dependency)
    aggregate_checks = affected & aggregates & needed
    if unindexed_executable_helper:
        aggregate_checks |= affected & aggregates
    return Plan(base, sorted((affected - aggregates) | executable_targets), checks,
                lint_scope(root, aggregates, affected, reverse),
                sorted({modules[module] for module in affected - aggregates}
                       | {exe.path for exe in selected_executables}),
                sorted({modules[module] for module in aggregate_checks}
                       | {exe.source.relative_to(root.resolve()).as_posix()
                          for exe in selected_executables}), sorted(deferred),
                post_build_checks)


def run_check(root: Path, command: list[str], label: str, *, progress: bool = False,
              env: dict[str, str] | None = None,
              output_lock: threading.Lock | None = None) -> int:
    def _emit(message: str, *, stream=sys.stdout) -> None:
        if output_lock is None:
            print(message, file=stream, flush=True)
        else:
            with output_lock:
                print(message, file=stream, flush=True)

    with tempfile.NamedTemporaryFile(prefix="cslib-frontier-quick-", suffix=".log", delete=False) as log:
        path = Path(log.name)
        try:
            kwargs = {"env": env} if env is not None else {}
            result = run_logged(command, cwd=root, log=log,
                                progress=sys.stdout if progress else None, **kwargs)
        except OSError as error:
            _emit(f"FAIL  {label}: {error}", stream=sys.stderr)
            path.unlink(missing_ok=True)
            return 1
    if result.returncode:
        tail = "\n".join(path.read_text(errors="replace").splitlines()[-60:])
        _emit(f"FAIL  {label}\n{tail}\nFull log: {path}")
    else:
        _emit(f"ok    {label}")
        path.unlink()
    return result.returncode


def _run_full_lake_lint(root: Path) -> int:
    """Run whole-library Batteries linting via `scripts/run_linter.py` (or `lake lint` fallback)."""
    wrapper = root / "scripts" / "run_linter.py"
    if (
        wrapper.is_file()
        and (root / "CslibFrontier").is_dir()
        and not (root / "CslibFrontier.lean").is_file()
    ):
        return subprocess.run([sys.executable, "-B", str(wrapper)], cwd=root).returncode
    status = subprocess.run(["lake", "lint"], cwd=root).returncode
    if status:
        return status
    for module in EXTRA_LINT_MODULES:
        if (root / Path(*module.split(".")).with_suffix(".lean")).is_file():
            status = subprocess.run(["lake", "lint", "--", module], cwd=root).returncode
            if status:
                return status
    return 0


def run_lint_only(root: Path, base_ref: str, *,
                  max_targets: int | None = DEFAULT_LINT_MAX_TARGETS,
                  max_modules: int | None = DEFAULT_LINT_MAX_MODULES,
                  no_full_fallback: bool = False,
                  parser=None) -> int:
    """Run declaration linting scoped to affected library modules, falling back to `lake lint`."""
    try:
        plan = make_plan(root, base_ref, parser=parser, lint_only=True)
    except (FullCheck, OSError, ValueError, TypeError) as error:
        if no_full_fallback:
            print(f"Scoped lint cannot plan this change: {error}.", flush=True)
            return NO_FALLBACK_STATUS
        print(f"Scoped lint falls back to whole-library `lake lint`: {error}", flush=True)
        return _run_full_lake_lint(root)
    if not plan.lint:
        print(f"Scoped lint against merge base {plan.base}: no affected library modules to lint.",
              flush=True)
        return 0
    target_count = len(plan.lint)
    module_count = sum(map(len, plan.lint.values()))
    if ((max_targets is not None and target_count > max_targets)
            or (max_modules is not None and module_count > max_modules)):
        targets_cap = "unbounded" if max_targets is None else str(max_targets)
        modules_cap = "unbounded" if max_modules is None else str(max_modules)
        reason = (f"scope has {target_count} runLinter target(s) / {module_count} affected library "
                  f"module(s) (thresholds: {targets_cap} targets, {modules_cap} modules)")
        if no_full_fallback:
            print(f"Scoped lint exceeds threshold: {reason}.", flush=True)
            return NO_FALLBACK_STATUS
        print(f"Scoped lint falls back to whole-library `lake lint`: {reason}", flush=True)
        return _run_full_lake_lint(root)
    print(f"Scoped lint against merge base {plan.base}: {module_count} affected library module(s) "
          f"across {target_count} target(s).", flush=True)
    return run_lint(root, plan)


def _has_fresh_tool(root: Path, binary_rel: str, source_rel: str) -> Path | None:
    """Return resolved `root / binary_rel` when it exists, is executable, and is >= `source_rel` mtime."""
    binary = root / binary_rel
    if not (binary.is_file() and os.access(binary, os.X_OK)):
        return None
    src = root / source_rel
    if src.is_file() and binary.stat().st_mtime < src.stat().st_mtime:
        return None
    return binary.resolve()


def _outputs_fresh(root: Path, build_dir: Path, lean_paths: list[str], *, need_ilean: bool = False) -> bool:
    """Whether every path in `lean_paths` has current `.olean` (plus split parts and `.ilean`) under `build_dir`."""
    if not lean_paths or not build_dir.is_dir():
        return False
    suffixes = (".olean", ".ilean") if need_ilean else (".olean",)
    for rel in lean_paths:
        src = root / rel
        if not src.is_file():
            return False
        src_mtime = src.stat().st_mtime
        stem = build_dir / Path(rel)
        for ext in suffixes:
            out = stem.with_suffix(ext)
            if not out.is_file() or out.stat().st_mtime < src_mtime:
                return False
        olean = stem.with_suffix(".olean")
        split_outputs = (
            olean.with_name(olean.name + ".server"),
            olean.with_name(olean.name + ".private"),
        )
        if any(p.is_file() for p in split_outputs):
            if any(not p.is_file() or p.stat().st_mtime < src_mtime for p in split_outputs):
                return False
    return True


def _run_advisory(root: Path, command: list[str], label: str) -> None:
    """Run an advisory script, echoing any findings directly so notices are visible."""
    try:
        proc = subprocess.run(command, cwd=root, capture_output=True, text=True)
    except OSError as error:
        print(f"warn  {label}: {error}", flush=True)
        return
    if proc.returncode:
        tail = (proc.stderr or proc.stdout).strip().splitlines()[-10:]
        print(f"warn  {label} exited {proc.returncode}:\n" + "\n".join(tail), flush=True)
        return
    print(f"ok    {label}", flush=True)
    body = proc.stdout.strip()
    if body:
        print(body, flush=True)


def run_pre_pr(root: Path, base_ref: str = "origin/main") -> int:
    """Run fast changed-file hygiene, proof-length, duplication, dead-code, and mk_all checks."""
    try:
        base = _resolve_merge_base(root, base_ref)
        changes, untracked = _git_changed_entries(root, base)
    except (FullCheck, OSError, ValueError) as error:
        print(f"Pre-PR check cannot resolve changes: {error}", file=sys.stderr, flush=True)
        return 1

    any_lean_changed = any(p.endswith(".lean") for _, p in changes)
    lean_changed = [p for status, p in changes if status != "D" and p.endswith(".lean")]
    hygiene_paths = sorted(p for p in lean_changed if p.startswith(HYGIENE_ROOTS))
    frontier_paths = sorted(p for p in lean_changed if p.startswith(RATCHET_ROOT))
    untracked_frontier = sorted(p for p in untracked if p.startswith(RATCHET_ROOT) and p.endswith(".lean"))
    metadata = any(_is_metadata_prose(p) for _, p in changes)
    build_dir = root / ".lake/build/lib/lean"
    has_packages = (root / ".lake/packages").is_dir()
    frontier_bin = _has_fresh_tool(root, ".lake/build/bin/frontier_lint", "scripts/FrontierLint.lean")
    mk_all_bin = _has_fresh_tool(root, ".lake/build/bin/mk_all", "scripts/MkAll.lean")

    print(f"Pre-PR check against merge base {base}; {len(lean_changed)} changed Lean file(s).", flush=True)
    status = 0

    if hygiene_paths or metadata:
        hygiene_cmd = [
            sys.executable, "-B", "scripts/check_hygiene.py", "--check-simp",
            *(["--check-metadata"] if metadata else []),
            "--", *hygiene_paths,
        ]
        status |= run_check(root, hygiene_cmd, "source hygiene (changed files)")
    else:
        print("skip  source hygiene (no changed Lean or metadata files)", flush=True)

    has_aggregates = (
        any(
            isinstance(lib, dict) and "roots" not in lib and "globs" not in lib
            for lib in tomllib.loads((root / "lakefile.toml").read_text()).get("lean_lib", [])
        )
        if (root / "lakefile.toml").is_file()
        else True
    )
    if not any_lean_changed:
        print("skip  mk_all --check (no changed .lean files)", flush=True)
    elif not has_aggregates:
        print("skip  mk_all --check (all libraries built via Lake globs)", flush=True)
    elif has_packages and mk_all_bin is not None:
        status |= run_check(root, ["lake", "env", str(mk_all_bin), "--check"], "mk_all --check")
    else:
        print("skip  mk_all --check (.lake/packages or current .lake/build/bin/mk_all missing)", flush=True)

    if lean_changed:
        status |= run_check(
            root,
            [sys.executable, "-B", "scripts/check_changed_files.py", "--base", base, "--source-only"],
            "changed-file lints (--source-only)",
        )
        if hygiene_paths and frontier_bin is not None and _outputs_fresh(root, build_dir, hygiene_paths, need_ilean=True):
            status |= run_check(
                root,
                [sys.executable, "-B", "scripts/frontier_lint.py", "dead-code", "--base", base],
                "dead code (changed files)",
            )
            _run_advisory(
                root,
                [sys.executable, "-B", "scripts/frontier_lint.py", "dead-code", "--pure-imports", "--base", base],
                "pure-lemma and private imports (advisory)",
            )
        else:
            print("skip  dead code (no changed CslibFrontier/ or CslibFrontierTests/ files with fresh compiled outputs and frontier_lint binary)", flush=True)
        if untracked_frontier:
            print(
                f"note  proof_lengths.py --base omits {len(untracked_frontier)} untracked CslibFrontier/ file(s); "
                f"stage with `git add -N` to check them: {', '.join(untracked_frontier)}",
                flush=True,
            )
        _run_advisory(
            root,
            [sys.executable, "-B", "scripts/proof_lengths.py", "--base", base],
            "proof lengths and semicolon packing (advisory)",
        )
        if has_packages and frontier_paths and _outputs_fresh(root, build_dir, frontier_paths):
            _run_advisory(
                root,
                [sys.executable, "-B", "scripts/parallel_defs.py", "--base", base, "--no-build-check"],
                "parallel definitions (advisory)",
            )
        else:
            print("skip  parallel definitions (no .lake/packages or changed CslibFrontier/ files with fresh .olean outputs)", flush=True)
    else:
        print("skip  changed-file, dead-code, proof-length, and parallel-defs checks (no modified/added .lean files)", flush=True)

    return 1 if status else 0


def main(argv: list[str] | None = None, root: Path | None = None) -> int:
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--base", default="origin/main", help="comparison ref; use its merge base with HEAD")
    args.add_argument("--no-full-fallback", action="store_true",
                      help="when quick mode cannot plan the change, report why and exit with status "
                           f"{NO_FALLBACK_STATUS} instead of running the full check")
    args.add_argument("--focused", action="store_true",
                      help="defer unedited global test leaves to CI and exit 3 on unsupported changes")
    args.add_argument("--pre-pr", action="store_true",
                      help="run fast changed-file hygiene, proof-length, duplication, dead-code, and "
                           "mk_all self-checks before opening a PR (never falls back to full build)")
    args.add_argument("--lint-only", action="store_true",
                      help="run only Batteries declaration linting for the affected library modules, "
                           "falling back to whole-library `lake lint` when unsupported or capped")
    args.add_argument("--lint-max-targets", type=int, default=DEFAULT_LINT_MAX_TARGETS,
                      help="optional cap above which `--lint-only` falls back to `lake lint` "
                           "(default: unbounded)")
    args.add_argument("--lint-max-modules", type=int, default=DEFAULT_LINT_MAX_MODULES,
                      help="optional cap above which `--lint-only` falls back to `lake lint` "
                           "(default: unbounded)")
    options = args.parse_args(argv)
    if options.pre_pr and (options.lint_only or options.focused or options.no_full_fallback):
        args.error("--pre-pr cannot be combined with --lint-only, --focused, or --no-full-fallback")
    if options.lint_only and options.focused:
        args.error("--lint-only cannot be combined with --focused")
    if ((options.lint_max_targets is not None and options.lint_max_targets < 0)
            or (options.lint_max_modules is not None and options.lint_max_modules < 0)):
        args.error("--lint-max-targets and --lint-max-modules must be non-negative")
    root = root or Path(__file__).resolve().parent.parent
    if options.pre_pr:
        return run_pre_pr(root, options.base)
    if options.lint_only:
        return run_lint_only(
            root, options.base,
            max_targets=options.lint_max_targets,
            max_modules=options.lint_max_modules,
            no_full_fallback=options.no_full_fallback,
        )
    try:
        plan = make_plan(root, options.base, focused=options.focused)
    except (FullCheck, OSError, ValueError, TypeError) as error:
        if options.no_full_fallback or options.focused:
            print(f"Quick check cannot plan this change: {error}. Build the changed modules and "
                  "their clients directly, or let CI run the full check.", flush=True)
            return NO_FALLBACK_STATUS
        print(f"Quick check falls back to the full check: {error}", flush=True)
        return subprocess.run([str(root / "scripts/check.sh"), "--base", options.base],
                              cwd=root).returncode
    print(f"Quick check against merge base {plan.base}; {len(plan.targets)} affected build targets.",
          flush=True)
    print("This is not full validation: lint covers only the affected library modules, and the "
          "test, style, init-import gates and post-build audits are skipped.", flush=True)
    if plan.deferred:
        print("Whole-library tests deferred to CI: " + ", ".join(plan.deferred), flush=True)
    for label, command in plan.checks:
        status = run_check(root, command, label)
        if status:
            return status
    if not plan.targets:
        print("No Lean source changes; checking import aggregates only.", flush=True)
    for offset in range(0, len(plan.targets), 100):
        batch = plan.targets[offset:offset + 100]
        shown = ", ".join(batch[:10])
        if len(batch) > 10:
            shown += f", ... ({len(batch) - 10} more in this batch)"
        print("Targets: " + shown, flush=True)
        status = run_check(root, ["lake", "build", "--wfail", "--iofail", *batch], "affected modules and clients")
        if status:
            return status
    if plan.targets:
        # Restored outputs carry no warnings for `--wfail` to see (#4523).
        # JSON preserves whitespace in paths and avoids command-line limits for large closures.
        with tempfile.TemporaryDirectory(prefix="cslib-frontier-restores-") as directory:
            files = Path(directory) / "files.json"
            files.write_text(json.dumps(plan.restore_files))
            command = [sys.executable, "-B", "scripts/check_cache_restores.py", "--progress",
                       "--files-from", str(files)]
            for source in plan.restore_built:
                command.extend(["--built-under", source])
            status = run_check(root, command, "affected files restored from the artifact cache",
                               progress=True)
        if status:
            return status
    status = run_lint(root, plan)
    if status:
        return status
    for label, command in plan.post_build_checks:
        status = run_check(root, command, label)
        if status:
            return status
    has_aggregates = any(
        isinstance(lib, dict) and "roots" not in lib and "globs" not in lib
        for lib in (
            tomllib.loads((root / "lakefile.toml").read_text()).get("lean_lib", [])
            if (root / "lakefile.toml").is_file()
            else []
        )
    )
    if has_aggregates:
        return run_check(root, ["lake", "exe", "mk_all", "--check"], "mk_all --check")
    return 0


def _host_memory_gib(
    meminfo_path: Path = Path("/proc/meminfo"),
    cgroup_paths: tuple[Path, ...] = (
        Path("/sys/fs/cgroup/memory.max"),
        Path("/sys/fs/cgroup/memory/memory.limit_in_bytes"),
    ),
) -> int:
    """Return effective container/host RAM in whole GiB (minimum 1), falling back to 8 GiB."""
    host_bytes: int | None = None
    try:
        for line in meminfo_path.read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                kib = int(line.split()[1])
                if kib > 0:
                    host_bytes = kib * 1024
                break
    except (OSError, ValueError, IndexError):
        pass
    if host_bytes is None:
        try:
            page_size = os.sysconf("SC_PAGE_SIZE")
            phys_pages = os.sysconf("SC_PHYS_PAGES")
            if page_size > 0 and phys_pages > 0:
                host_bytes = page_size * phys_pages
        except (OSError, ValueError, AttributeError):
            pass
    effective_bytes = host_bytes if host_bytes is not None else 8 * (1024 ** 3)
    for cgroup_path in cgroup_paths:
        try:
            limit_bytes = int(cgroup_path.read_text(encoding="utf-8").strip())
        except (OSError, ValueError):
            continue
        if limit_bytes > 0:
            effective_bytes = min(effective_bytes, limit_bytes)
    return max(1, effective_bytes // (1024 ** 3))


def _lint_workers(target_count: int) -> int:
    """Bound concurrent `runLinter` processes (~3.5 GiB RSS each) to fit host RAM."""
    mem_workers = max(1, (_host_memory_gib() - 2) // 4)
    cpu_workers = max(1, os.cpu_count() or 1)
    return max(1, min(target_count, mem_workers, cpu_workers, 6))


def _resolve_run_linter(root: Path) -> tuple[str, dict[str, str]] | None:
    """Build `batteries/runLinter` once and capture `(binary_path, lake_env)`."""
    if not (root / ".lake/packages/batteries").is_dir():
        return None
    try:
        build = subprocess.run(["lake", "build", f"@{LINT_DRIVER}"], cwd=root,
                               capture_output=True, text=True)
        if build.returncode:
            return None
        probe = (
            "import json, os, shutil; "
            "print(json.dumps({'binary': shutil.which('runLinter'), 'env': dict(os.environ)}))"
        )
        env_probe = subprocess.run(["lake", "env", sys.executable, "-B", "-c", probe],
                                   cwd=root, capture_output=True, text=True)
    except OSError:
        return None
    if env_probe.returncode:
        return None
    try:
        payload = json.loads(env_probe.stdout.splitlines()[-1])
        binary = payload["binary"]
        env = payload["env"]
    except (IndexError, json.JSONDecodeError, KeyError, TypeError):
        return None
    if (not isinstance(binary, str) or not binary or not Path(binary).is_file()
            or not isinstance(env, dict)):
        return None
    return binary, {str(k): str(v) for k, v in env.items()}


def run_lint(root: Path, plan: Plan) -> int:
    """Lint the affected library modules, as `lake lint` would, after the build has made them.

    Each target gets its own runLinter process: one process importing several environments retains
    gigabytes per target. When `.lake/packages/batteries` is present, build `runLinter` once and
    invoke it directly with `lake env` across memory-bounded workers; otherwise invoke `lake lint`
    sequentially.
    """
    if not plan.lint:
        return 0
    runner = _resolve_run_linter(root)
    workers = _lint_workers(len(plan.lint)) if runner is not None else 1
    cmd_prefix = [runner[0], "--no-build"] if runner is not None else ["lake", "lint", "--", "--no-build"]
    lint_env: dict[str, str] | None = None
    if runner is not None:
        lint_env = dict(runner[1])
        if workers > 1 and not lint_env.get("LEAN_NUM_THREADS"):
            lint_env["LEAN_NUM_THREADS"] = str(max(1, (os.cpu_count() or 1) // workers))
    print(f"Linting {sum(map(len, plan.lint.values()))} affected library modules through "
          f"{len(plan.lint)} modules ({workers} worker(s)).", flush=True)
    failed = 0
    output_lock = threading.Lock() if workers > 1 else None
    with tempfile.TemporaryDirectory(prefix="cslib-frontier-lint-") as directory:
        tasks = []
        for index, (target, modules) in enumerate(plan.lint.items()):
            listing = Path(directory) / f"{index}.txt"
            listing.write_text("".join(module + "\n" for module in modules))
            tasks.append(([*cmd_prefix, f"--only-modules={listing}", target], f"lint {target}"))
        if workers == 1:
            for cmd, label in tasks:
                status = run_check(root, cmd, label, env=lint_env)
                failed = failed or status
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                for status in pool.map(
                    lambda item: run_check(root, item[0], item[1], env=lint_env, output_lock=output_lock),
                    tasks,
                ):
                    failed = failed or status
    return failed


if __name__ == "__main__":
    sys.exit(main())
