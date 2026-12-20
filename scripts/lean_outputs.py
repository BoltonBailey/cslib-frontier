#!/usr/bin/env python3
"""Read the build outputs of the library and its tests, and the sources they come from.

`lake build CslibFrontier CslibFrontierTests` (`lake build` and `lake test`) writes an `.ilean` file
beside each `.olean`. It records every identifier that occurs in the module's source, including
in proofs, with the declarations the module defines. `scripts/LeanOutputs.lean`
reads the `.olean` parts for each constant's kind, export status, statement and declaration range.
This module loads both and refuses stale outputs. `scripts/check_tidy_surface.py`,
`scripts/check_tidy_usage.py`, `scripts/check_changed_files.py` and
`scripts/audit_queries.py` build on it.
"""

from __future__ import annotations

import filecmp
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_source import masks  # noqa: E402

ROOTS = ("CslibFrontier", "CslibFrontierTests")
# The test targets also import `CslibFrontier` and `CslibFrontierResults.Registry` (the only
# `CslibFrontierResults` module imported by `CslibFrontierTests`). They are inventory
# prerequisites, not additional declaration-analysis roots; keep library-only probes independent.
ROOT_OUTPUT_DEPENDENCIES = {"CslibFrontierTests": ("CslibFrontier", "CslibFrontierResults.Registry")}
# Libraries that Lake builds from a glob (`lakefile.toml`) have no root aggregator file: their
# modules are exactly the source files under their directory.
GLOB_ROOTS = ("CslibFrontier", "CslibFrontierTests", "CslibFrontierResults")
# The test library.
TEST_ROOTS = ("CslibFrontierTests",)
DEFAULT_BUILD_DIR = ROOT / ".lake/build/lib/lean"
# The build outputs read here.
OUTPUT_SUFFIXES = (".ilean", ".olean", ".olean.server", ".olean.private")

# Lean source syntax shared by the tools that read declarations.
ATTR_BLOCK = re.compile(r"@\[((?:[^\[\]]|\[(?:[^\[\]]|\[[^\[\]]*\])*\])*)\]")
ATTRIBUTE_COMMAND = re.compile(
    r"^attribute\s*\[((?:[^\[\]]|\[(?:[^\[\]]|\[[^\[\]]*\])*\])*)\]", re.M)
COMMAND_START = re.compile(
    r"^(?:@\[|/--|/-!|#|(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped|local|meta)\s+)*(?:theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|"
    r"inductive|example|namespace|section|end|open|universe|variable|include|omit|attribute|"
    r"set_option|syntax|macro|macro_rules|elab|elab_rules|notation|notation3|infixl|infixr|infix|"
    r"prefix|postfix|initialize|mutual|export|alias|register_simp_attr|declare_aesop_rule_sets|"
    r"add_decl_doc|deriving)\b)", re.M)
IDENT = re.compile(r"[A-Za-z_À-ɏͰ-Ͽᴀ-ᶿ℀-⅏]"
                   r"[\w'!?₀-ₜᵢ-ᵪ.]*")


def glob_modules(root: str) -> list[str]:
    """The modules of a glob-built library, from its source files."""
    return sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                  for p in (ROOT / root).rglob("*.lean"))


def root_modules(glob=None, roots: tuple[str, ...] | None = None) -> list[str]:
    """Modules whose imports cover both libraries: the aggregator roots and every module of a
    glob-built library."""
    glob_fn = glob_modules if glob is None else glob
    return [m for root in (ROOTS if roots is None else roots)
            for m in (glob_fn(root) if root in GLOB_ROOTS else [root])]


def module_role(module: str) -> str:
    """`lib` or `test` for a module of the library or of a test library."""
    if module.startswith(tuple(root + "." for root in TEST_ROOTS)):
        return "test"
    return "lib"


def source_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def is_internal(component: str) -> bool:
    """Whether a name component is one Lean generates, such as `_proof_1` or `match_2`."""
    return (component.startswith("_") or component.isdigit()
            or re.fullmatch(r"(?:eq|match|proof|omega)_[\d_]+", component) is not None)


def run(cmd: list[str], **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, text=True, check=True, **kwargs)


# --- Freshness ----------------------------------------------------------------------------------

def module_outputs_present(build_dir: Path, module: str) -> bool:
    """Check physical artifacts using Lake's ModuleOutputDescrs trace format.

    An archive is not a substitute for an unpacked artifact. Lake's --no-build can unpack it,
    or restore local cache entries, before reaching the compilation guard. Publication `.ltar`
    archives (`l`) are deliberately omitted from merge-group build handoffs (`scripts/cache_handoff.py`),
    so their descriptor is format-checked without requiring `ir/<mod>.ltar` on disk.
    """
    base = build_dir / module.replace(".", "/")
    ir = build_dir.parent.parent / "ir" / module.replace(".", "/")
    try:
        outputs = json.loads(base.with_suffix(".trace").read_text())["outputs"]
        if not isinstance(outputs, dict) or set(outputs) - {"m", "o", "i", "rs", "r", "c", "b", "l"}:
            return False
        parts = outputs["o"]
        if not isinstance(parts, list):
            return False
        is_module = outputs.get("m", len(parts) > 1)
        if not isinstance(is_module, bool) or len(parts) != (3 if is_module else 1):
            return False
        required = [(base, ext, desc) for ext, desc in
                    zip(("olean", "olean.server", "olean.private"), parts)]
        required.append((base, "ilean", outputs["i"]))
        for key, ext in (("rs", "ir.sig"), ("r", "ir"), ("c", "c"), ("b", "bc")):
            if key in outputs:
                required.append((base if key in {"rs", "r"} else ir, ext, outputs[key]))
        if "l" in outputs:
            desc = outputs["l"]
            if not (isinstance(desc, str) and re.fullmatch(r"[0-9a-fA-F]{16}\.ltar", desc)):
                return False
        return all(isinstance(desc, str)
                   and re.fullmatch(r"[0-9a-fA-F]{16}\." + re.escape(ext), desc)
                   and Path(str(path) + "." + ext).is_file()
                   for path, ext, desc in required)
    except (OSError, ValueError, KeyError, TypeError):
        return False


def output_inventory_complete(build_dir: Path, roots: tuple[str, ...] | None = None) -> bool:
    """Refuse cold/partial project outputs before asking Lake about freshness.

    Include current sources, not just saved import headers: a changed aggregate can import a
    newly added module absent from its old .ilean. This is deliberately conservative for the
    two source-root layouts supported by this reader.
    """
    roots = ROOTS if roots is None else roots
    dependencies = tuple(dependency for root in roots
                         for dependency in ROOT_OUTPUT_DEPENDENCIES.get(root, ()))
    inventory_roots = tuple(dict.fromkeys((*roots, *dependencies)))
    modules = set(root_modules(glob_modules, inventory_roots))
    modules.update(m for root in inventory_roots if "." not in root for m in glob_modules(root))
    return all(module_outputs_present(build_dir, module) for module in sorted(modules))


def lake_outputs_current(roots: tuple[str, ...] | None = None) -> bool:
    """Check complete outputs with Lake; complete-tree cache mutation remains possible (#4700)."""
    roots = ROOTS if roots is None else roots
    if not output_inventory_complete(DEFAULT_BUILD_DIR, roots):
        return False
    return subprocess.run(["lake", "build", "--no-build", *roots], cwd=ROOT,
                          capture_output=True).returncode == 0


def output_differences(build_dir: Path, reference: Path,
                       roots: tuple[str, ...] = ROOTS) -> list[str]:
    """Report inputs that are missing, extra or different in `build_dir` compared to
    `reference`, as paths relative to them."""
    def inputs(directory: Path) -> set[Path]:
        # The roots' own outputs (`CslibFrontier.ilean`, …) sit beside their directories, and the
        # module inventory comes from their imports.
        files = [p for root in roots
                 for p in [*(directory / root).rglob("*"), *directory.glob(f"{root}.*")]]
        return {p.relative_to(directory) for p in files
                if p.name.endswith(OUTPUT_SUFFIXES) and p.is_file()}
    ours, theirs = inputs(build_dir), inputs(reference)
    changed = {p for p in ours & theirs
               if not filecmp.cmp(build_dir / p, reference / p, shallow=False)}
    return sorted(map(str, (ours ^ theirs) | changed))


def check_outputs(build_dir: Path, skip: bool, current=None,
                  reference: Path = DEFAULT_BUILD_DIR,
                  roots: tuple[str, ...] = ROOTS) -> str:
    """How the build outputs were checked, or exit when they are not current.

    Lake checks only the default build directory, so another directory must hold exactly the
    same outputs as the checked default ones."""
    if skip:
        return "not checked against the sources"
    targets = " ".join(roots)
    if not reference.is_dir():
        sys.exit(f"build outputs are missing in {reference}; run `lake build {targets}` first")
    is_current = (lambda: lake_outputs_current(roots)) if current is None else current
    if not is_current():
        sys.exit(f"build outputs are missing or stale; run `lake build {targets}` "
                 "(or pass --no-build-check)")
    if build_dir.resolve() == reference.resolve():
        return "checked current by `lake build --no-build`"
    differences = output_differences(build_dir, reference, roots)
    if differences:
        sys.exit(f"{build_dir} differs from the current build outputs in {len(differences)} "
                 f"file(s) (e.g. {', '.join(differences[:3])}); pass --no-build-check to "
                 "use it anyway")
    return "checked identical to the current outputs of `lake build --no-build`"


# --- Loading ------------------------------------------------------------------------------------

def constant_references(ilean: dict):
    """`(name, defining module, info)` for each constant in an `.ilean` file's references.

    Lean v4.37 writes `references` as a flat array alternating `[kind, module, name]` (kind `0`
    for a constant, `1` for a local) with its info; earlier versions wrote an object keyed by
    JSON-encoded `{"c": {"m": module, "n": name}}` identifiers. Both are read."""
    refs = ilean["references"]
    if isinstance(refs, dict):
        for key, info in refs.items():
            ident = json.loads(key).get("c")
            if ident:
                yield ident["n"], ident["m"], info
        return
    for ident, info in zip(refs[::2], refs[1::2]):
        if ident[0] == 0:
            yield ident[2], ident[1], info



def _slim_definition_references(ilean: dict) -> dict:
    """Drop non-definition references and usage spans, retaining only definition entries."""
    refs = ilean.get("references")
    if isinstance(refs, dict):
        ilean["references"] = {
            key: {"definition": info["definition"]}
            for key, info in refs.items()
            if isinstance(info, dict) and info.get("definition")
        }
    elif isinstance(refs, list):
        slim: list = []
        for ident, info in zip(refs[::2], refs[1::2]):
            if ident[0] == 0 and isinstance(info, dict) and info.get("definition"):
                slim.append(ident)
                slim.append({"definition": info["definition"]})
        ilean["references"] = slim
    return ilean


def iter_ileans(build_dir: Path, glob=None,
                roots: tuple[str, ...] = ROOTS,
                *, definitions_only: bool = False):
    """Stream `(module, ilean_dict)` pairs reachable from `roots` without retaining all dicts.

    A long-lived build directory keeps the outputs of modules that were since deleted or moved,
    and `lake build --no-build` does not notice them, so modules are found by following imports
    from the roots rather than by listing files. A glob-built library (`GLOB_ROOTS`) has no root
    file, so its source files are the starting points instead. Every starting point and every
    module they import must have one; a missing file means the build is incomplete. The aggregator
    roots themselves are left out. When `definitions_only` is true, each module's `references`
    payload is trimmed to definition entries before yielding to avoid retaining multi-gigabyte
    usage spans.
    """
    seen: set[str] = set()
    skip_roots = {root for root in roots if root not in GLOB_ROOTS}
    todo = [(module, None) for module in root_modules(glob, roots)]
    while todo:
        module, importer = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        path = build_dir / (module.replace(".", "/") + ".ilean")
        if not path.is_file():
            sys.exit(f"{path} is missing ({'imported by ' + importer if importer else 'a root'}); "
                     "run `lake build " + " ".join(roots) + "` first")
        data = json.loads(path.read_text())
        todo.extend((i[0], module) for i in data["directImports"]
                    if i[0].split(".")[0] in roots)
        if module not in skip_roots:
            yield module, (_slim_definition_references(data) if definitions_only else data)


def load_ileans(build_dir: Path, glob=None,
                roots: tuple[str, ...] = ROOTS,
                *, definitions_only: bool = False) -> dict[str, dict]:
    """The `.ilean` data of the modules the requested `roots` import, by module name."""
    return dict(iter_ileans(build_dir, glob=glob, roots=roots,
                            definitions_only=definitions_only))


def load_constants(build_dir: Path, modules: list[str],
                   exported_only: bool = False) -> tuple[dict[str, dict], list[dict]]:
    """Constants of `modules`, and (unless `exported_only`) groups of constants with
    alpha-equivalent statements. When `exported_only` is true, skip `.olean.private` and
    duplicate-group computation (`duplicates == []`): only exported constants are loaded,
    with `k` equal to `e`."""
    flags = ["--exported-only"] if exported_only else []
    out = run(["lake", "env", "lean", "--run", "scripts/LeanOutputs.lean", *flags, str(build_dir)],
              input="\n".join(modules) + "\n", capture_output=True).stdout
    constants, duplicates = {}, []
    for line in out.splitlines():
        row = json.loads(line)
        if "dup" in row:
            duplicates.append(row)
        else:
            constants[row["n"]] = row
    return constants, duplicates


class Source:
    """A source file with its masked code split into lines."""

    def __init__(self, path: Path):
        self.text = path.read_text(encoding="utf-8")
        self.code = masks(self.text)[0]
        self.raw_lines = self.text.split("\n")
        self.lines = self.code.split("\n")
        self.starts = [0]
        for raw in self.raw_lines:
            self.starts.append(self.starts[-1] + len(raw) + 1)

    def span(self, line: int, col: int, end_line: int, end_col: int) -> str:
        """Masked code between 1-based lines and code-point columns."""
        if line == end_line:
            return self.lines[line - 1][col:end_col]
        return "\n".join([self.lines[line - 1][col:]] + self.lines[line:end_line - 1]
                         + [self.lines[end_line - 1][:end_col]])

    def offset(self, line0: int, index: int) -> int:
        return self.starts[line0] + index


class Library:
    """Build outputs and sources of `roots`, loaded lazily where possible.

    Unless explicitly overridden, `definitions_only` follows `exported_only`.
    """

    def __init__(self, build_dir: Path, roots: tuple[str, ...] = ROOTS,
                 exported_only: bool = False,
                 definitions_only: bool | None = None):
        self.build_dir = build_dir
        self.definitions_only = exported_only if definitions_only is None else definitions_only
        self.ileans = load_ileans(build_dir, roots=roots, definitions_only=self.definitions_only)
        self.modules = sorted(m for m in self.ileans if m.startswith("CslibFrontier."))
        self.constants, self.duplicate_rows = load_constants(
            build_dir, self.modules, exported_only=exported_only)
        self.sources: dict[str, Source] = {}

    def source(self, module: str) -> Source:
        if module not in self.sources:
            self.sources[module] = Source(source_path(module))
        return self.sources[module]

    def references(self, module: str, definitions_only: bool = False):
        """`(name, defining module, info)` for each constant referenced in `module`.

        Raises `ValueError` if `definitions_only=False` is requested on a `Library` loaded with
        `definitions_only=True`, whose `.ilean` usage spans were stripped at load time."""
        if not definitions_only and getattr(self, "definitions_only", False):
            raise ValueError(
                "Library was loaded with definitions_only=True; usage references are unavailable"
            )
        for name, defined_in, info in constant_references(self.ileans[module]):
            if definitions_only and not info["definition"]:
                continue
            yield name, defined_in, info


def collect_declarations(lib: Library) -> tuple[dict[str, dict], dict[str, str]]:
    """Public declarations written in library sources (the binders recorded in `.ilean` files),
    and the owner of every such name: a structure for its fields and constructors, a definition
    for the lemmas `@[simps]` generates, and the declaration itself otherwise."""
    decls: dict[str, dict] = {}
    owners: dict[str, str] = {}
    for module in lib.modules:
        rel = module.removeprefix("CslibFrontier.").replace(".", "/") + ".lean"
        for name, defined_in, info in lib.references(module, definitions_only=True):
            if defined_in != module:
                continue
            if name.startswith("_private."):
                owners[name] = name
                continue
            const = lib.constants.get(name)
            if not const or not const["e"]:
                continue
            parent = info["definition"][4] if len(info["definition"]) == 5 else None
            role = "decl"
            if const["k"] == "ctor":
                role = "member"
            elif parent and parent != name:
                if not name.startswith(parent + "."):
                    role = "generated"
                elif lib.constants.get(parent, {}).get("k") == "induct":
                    role = "member"
            decls[name] = {
                "name": name, "module": module, "path": rel,
                "role": role, "kind": const["k"], "exported": const["e"],
                "tidy": const["tidy"], "range": const["r"], "parent": parent,
                "lib_refs": set(), "test_refs": set(), "local_uses": 0,
                "unfolded_by": set(),
            }
    for name, decl in decls.items():
        owned = decl["role"] != "decl" and decl["parent"] in decls
        owners[name] = decl["parent"] if owned else name
    return decls, owners
