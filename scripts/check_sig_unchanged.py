#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Compiled-signature refactor certifier for `CslibFrontier/` modules.

Usage:
  # Compare two built `.olean` directories (e.g. base worktree vs PR worktree):
  python3 scripts/check_sig_unchanged.py --before-lib-dir BASE_LIB --after-lib-dir HEAD_LIB \\
      (--modules Mod1 Mod2 ... | --head HEAD_REF [--base origin/main]) \\
      [--allow-added-lemmas] [--json]

  # Compare two saved JSON snapshots (pure Python, no Lean invocation):
  python3 scripts/check_sig_unchanged.py --before-snapshot before.json \\
      --after-snapshot after.json [--allow-added-lemmas] [--json]

  # Capture a snapshot of built modules to JSON:
  python3 scripts/check_sig_unchanged.py --snapshot-out snap.json [--lib-dir DIR] \\
      [--base origin/main | --modules Mod1 Mod2 ...]

Extracts per-module `module` vs classic header status, every public declaration (`name`, `kind`,
`exportedKind`, `safety`, `isNoncomputable`, `isMeta`, `irPhase`, `reducibility`, `isProtected`,
`isClass`, `implementedBy`, `extern`, `instanceAttrs`, `structureInfo`, `levelParams`,
`levelCount`, pretty `type`, canonical `kernelType` including transitive same-module hidden
auxiliaries, SHA-256 proof-erased `exposedBodyHash` including transitive same-module hidden
auxiliaries, and transitive `axioms`), module `export` aliases, module-level attributes (foreign
`instance`, `default_instance`, `class` outParams, `reducibilityExtraExt`, `csimp`, `coe`,
`@[export ...]`, `@[deprecated ...]`), and non-standard axiom audits across remaining exported
non-private constants, `@[implemented_by]` targets (including `private` targets), and
`initialize`/`@[init]` hooks via `scripts/SigSnapshot.lean`.

Certification passes (exit 0) iff:
1. Every module present in both snapshots preserves its `module` vs classic header.
2. Zero existing public declarations, `export` aliases, or module-level attributes were removed.
3. Every existing public declaration preserves its `kind`, `exportedKind`, `safety`,
   `isNoncomputable`, `isMeta`, `irPhase`, `isProtected`, `isClass`, `implementedBy`, `extern`,
   `instanceAttrs`, `structureInfo`, `levelCount`, canonical `kernelType` (with `Expr.mdata` and
   binder display names stripped, positional universe parameters instantiated before
   `Level.normalize`, `BinderInfo` and fully-qualified constants preserved, and transitive
   same-module hidden auxiliaries summarized), and for `def` declarations its `reducibility` and
   (when exported as `def` and not `--ignore-exposed-bodies`) SHA-256 proof-erased
   `exposedBodyHash`.
4. Every public declaration, remaining exported non-private constant, `@[implemented_by]` target,
   and `initialize`/`@[init]` hook in the after-snapshot depends exclusively on standard Lean
   axioms (`propext`, `Classical.choice`, `Quot.sound`), and with `--strict-axioms` no existing
   public declaration adds even a new standard axiom.
5. No new public declarations, `export` aliases, or module-level attributes were added (unless
   `--allow-added-lemmas`, which permits added non-instance standard-axiom public `thm`
   declarations and lists them separately, or `--allow-added-public`, which permits any added
   standard-axiom public declaration, `export` alias, or module-level attribute and lists them
   separately).

Added `private` helpers, `import` privatization, and proof-body rewrites that do not materialize
or drop lazily realized reserved-name lemmas (e.g. `f.eq_def`, `f.induct_unfolding`,
`*.congr_eq_*`) are permitted when all checked public surfaces and axioms remain certified.

Intentionally unchecked surfaces (not certified by this tool):
- Unexposed `public def` runtime bodies (outside `@[expose]`, stored in `.olean.private`; they
  affect runtime / `import all` / intra-module unfolding rather than ordinary `import`
  definitional equality; their type, safety, computability, phase, reducibility, metadata, and
  axioms are checked).
- Runtime bodies of `private` `@[implemented_by]` targets (the target name and transitive
  non-standard axioms/`sorryAx` ARE checked, not the target's runtime value).
- Runtime bodies of recursive `partial def`s (`._unsafe_rec`, including `@[expose] partial def`;
  their type, `partial` safety, and transitive non-standard axioms/`sorryAx` ARE checked).
- Runtime bodies and addition/removal of `initialize` / `@[init]` hooks (their transitive
  non-standard axioms/`sorryAx` ARE checked, not their runtime IO bodies).
- Binder display names (used by named-argument `(x := ...)` callers; erased for alpha-equivalence).
- Automation/tactic attributes beyond `instance`, `default_instance`, `class`, `reducibility`,
  `csimp`, `coe`, `export`, and `deprecated` (e.g. `@[simp]`, `@[grind]`, `@[fun_prop]`,
  `@[ext]`, `@[aesop]`, custom notations/macros).
- Unused `private` `sorry`s (unreachable from any exported constant, `@[implemented_by]` target,
  or `initialize` hook).
- Trust model: inspects compiled `.olean` artifacts and Lean's `exportedAxiomsExt` rather than
  running an independent external kernel checker; `SigSnapshot.lean` runs with
  `enableInitializersExecution` and `loadExts := true`, so inspect only trusted or sandboxed
  `.olean` outputs.

Exit codes: 0 when certified, 1 when certification fails, 2 on usage/git/build/environment errors.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))
import lean_outputs  # noqa: E402

ROOT = _SCRIPT_DIR.parent
TOOL = _SCRIPT_DIR / "SigSnapshot.lean"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SCHEMA_VERSION = 1
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean")
MODULE_SEG_RE = re.compile(r"^[A-Za-z_À-ɏ][A-Za-z0-9_'!?₀-ₜᵢ-ᵪÀ-ɏ]*$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
LOCAL_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?"
    r"([A-Za-z_À-ɏ][A-Za-z0-9_.'!?₀-ₜᵢ-ᵪÀ-ɏ]*)"
)

VALID_KINDS = frozenset({"def", "thm", "axiom", "opaque", "quot", "induct", "ctor", "rec"})
VALID_SAFETIES = frozenset({"safe", "unsafe", "partial"})
VALID_IR_PHASES = frozenset({"runtime", "comptime", "all"})
VALID_REDUCIBILITIES = frozenset(
    {"reducible", "semireducible", "irreducible", "implicitReducible", "instanceReducible"}
)
VALID_MODULE_ATTR_KINDS = frozenset(
    {"instance", "default_instance", "class", "reducibility", "csimp", "coe",
     "export_symbol", "deprecated"}
)

DECL_REQUIRED_KEYS = frozenset({
    "module", "name", "kind", "exportedKind", "safety", "isNoncomputable", "isMeta", "irPhase",
    "reducibility", "isProtected", "isClass", "implementedBy", "extern", "instanceAttrs",
    "structureInfo", "levelParams", "levelCount", "type", "kernelType", "exposedBodyHash",
    "axioms",
})
SNAPSHOT_REQUIRED_KEYS = frozenset({
    "schema_version", "modules", "module_is_module", "declarations", "exports", "module_attrs",
    "extra_exported_axioms",
})
EXPORT_KEYS = frozenset({"module", "alias", "target"})
MODULE_ATTR_KEYS = frozenset({"module", "kind", "target", "value"})
AXIOM_ISSUE_KEYS = frozenset({"module", "name", "non_standard", "all_axioms"})
SUMMARY_KEYS = frozenset({
    "summary", "modules", "declarations", "exports", "moduleAttrs",
    "exportedAxiomIssues", "missing",
})
MODULE_INFO_KEYS = frozenset({"moduleInfo", "module", "isModule"})
EXPORTED_AXIOM_ISSUE_JSONL_KEYS = frozenset({"exportedAxiomIssue", "module", "name", "axioms"})

UNCHECKED_SURFACES = (
    "unexposed `public def` runtime bodies (outside `@[expose]`), runtime bodies of `private` "
    "`@[implemented_by]` targets (axioms/`sorryAx` checked), runtime bodies of recursive "
    "`partial def`s (`._unsafe_rec`; type/safety/axioms checked), `initialize`/`@[init]` runtime "
    "bodies and hooks (axioms/`sorryAx` checked), binder display names `(x := ...)`, automation "
    "attributes beyond `instance`/`default_instance`/`class`/`reducibility`/`csimp`/`coe`/"
    "`export`/`deprecated` (`@[simp]`/`@[grind]`/`@[fun_prop]`/notations), unused `private` "
    "`sorry`s, and trust in compiled `.olean`/`exportedAxiomsExt` artifacts"
)


class CertifierError(Exception):
    """Operational error (bad arguments, git failure, stale/missing `.olean`, or Lean failure)."""


def _no_dup_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise CertifierError(f"duplicate JSON object key {key!r} in snapshot")
        obj[key] = val
    return obj


def _json_loads_strict(raw: str, context: str) -> Any:
    try:
        return json.loads(raw, object_pairs_hook=_no_dup_object_pairs)
    except json.JSONDecodeError as exc:
        raise CertifierError(f"invalid JSON in {context}: {exc}") from exc


def _check_exact_keys(row: dict[str, Any], expected: frozenset[str], label: str) -> None:
    keys = set(row.keys())
    missing = sorted(expected - keys)
    extra = sorted(keys - expected)
    if missing:
        raise CertifierError(f"{label} missing required field(s): {', '.join(missing)}")
    if extra:
        raise CertifierError(f"{label} has unexpected field(s): {', '.join(extra)}")


def _require_str(row: dict[str, Any], field: str, *, non_empty: bool = False) -> str:
    if field not in row:
        raise CertifierError(f"snapshot object missing required string field {field!r}")
    val = row[field]
    if not isinstance(val, str):
        raise CertifierError(f"snapshot field {field!r} must be a string, got {type(val).__name__}")
    if non_empty and not val:
        raise CertifierError(f"snapshot field {field!r} must be non-empty")
    return val


def _require_bool(row: dict[str, Any], field: str) -> bool:
    if field not in row:
        raise CertifierError(f"snapshot object missing required boolean field {field!r}")
    val = row[field]
    if type(val) is not bool:
        raise CertifierError(f"snapshot field {field!r} must be a bool, got {type(val).__name__}")
    return val


def _require_nonneg_int(row: dict[str, Any], field: str) -> int:
    if field not in row:
        raise CertifierError(f"snapshot object missing required integer field {field!r}")
    val = row[field]
    if type(val) is not int or val < 0:
        raise CertifierError(
            f"snapshot field {field!r} must be a non-negative integer, got {val!r}"
        )
    return val


def _require_str_list(
    row: dict[str, Any], field: str, *, non_empty_items: bool = False
) -> list[str]:
    if field not in row:
        raise CertifierError(f"snapshot object missing required list field {field!r}")
    val = row[field]
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise CertifierError(f"snapshot field {field!r} must be a list of strings")
    if non_empty_items and any(not x for x in val):
        raise CertifierError(f"snapshot field {field!r} must not contain empty strings")
    return list(val)


def validate_module_name(mod: str, *, strict: bool = False) -> str:
    """Validate a dotted Lean module name, rejecting path traversal and option-like prefixes."""
    if not isinstance(mod, str):
        raise CertifierError(f"invalid Lean module name: {mod!r}")
    s = mod if strict else mod.strip()
    if (
        not s
        or s != s.strip()
        or s.startswith("-")
        or s.startswith(".")
        or s.endswith(".")
        or "/" in s
        or "\\" in s
        or "\x00" in s
    ):
        raise CertifierError(f"invalid Lean module name: {mod!r}")
    segs = s.split(".")
    if not segs or any(not MODULE_SEG_RE.fullmatch(seg) for seg in segs):
        raise CertifierError(f"invalid Lean module name: {mod!r}")
    return s


@dataclass(frozen=True)
class ExportAlias:
    """An exported `export` alias recorded in a module's `aliasExtension`."""

    module: str
    alias: str
    target: str

    def to_dict(self) -> dict[str, str]:
        return {"module": self.module, "alias": self.alias, "target": self.target}

    @classmethod
    def from_dict(cls, row: Any, *, jsonl: bool = False) -> ExportAlias:
        if not isinstance(row, dict):
            raise CertifierError("snapshot export entry must be a JSON object")
        expected = EXPORT_KEYS | ({"export"} if jsonl else set())
        _check_exact_keys(row, expected, "snapshot export entry")
        if jsonl and row.get("export") is not True:
            raise CertifierError("snapshot JSONL export entry must have 'export': true")
        return cls(
            module=validate_module_name(_require_str(row, "module"), strict=True),
            alias=_require_str(row, "alias", non_empty=True),
            target=_require_str(row, "target", non_empty=True),
        )


@dataclass(frozen=True)
class ModuleAttr:
    """A module-level attribute entry (foreign instance, default_instance, class, etc.)."""

    module: str
    kind: str
    target: str
    value: str

    def to_dict(self) -> dict[str, str]:
        return {
            "module": self.module,
            "kind": self.kind,
            "target": self.target,
            "value": self.value,
        }

    @classmethod
    def from_dict(cls, row: Any, *, jsonl: bool = False) -> ModuleAttr:
        if not isinstance(row, dict):
            raise CertifierError("snapshot module_attr entry must be a JSON object")
        expected = MODULE_ATTR_KEYS | ({"moduleAttr"} if jsonl else set())
        _check_exact_keys(row, expected, "snapshot module_attr entry")
        if jsonl and row.get("moduleAttr") is not True:
            raise CertifierError("snapshot JSONL moduleAttr entry must have 'moduleAttr': true")
        kind = _require_str(row, "kind", non_empty=True)
        if kind not in VALID_MODULE_ATTR_KINDS:
            raise CertifierError(f"invalid module_attr kind {kind!r}")
        return cls(
            module=validate_module_name(_require_str(row, "module"), strict=True),
            kind=kind,
            target=_require_str(row, "target", non_empty=True),
            value=_require_str(row, "value"),
        )


@dataclass(frozen=True)
class DeclSig:
    """Compiled-artifact public signature and metadata record for a single declaration."""

    module: str
    name: str
    kind: str
    exported_kind: str
    reducibility: str
    level_params: tuple[str, ...]
    level_count: int
    type_pp: str
    kernel_type: str
    exposed_body_hash: str
    axioms: tuple[str, ...]
    safety: str = "safe"
    is_noncomputable: bool = False
    is_meta: bool = False
    ir_phase: str = "runtime"
    is_protected: bool = False
    is_class: bool = False
    implemented_by: str = ""
    extern: str = ""
    instance_attrs: tuple[str, ...] = ()
    structure_info: str = ""

    @property
    def key(self) -> tuple[str, str]:
        return (self.module, self.name)

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "name": self.name,
            "kind": self.kind,
            "exportedKind": self.exported_kind,
            "safety": self.safety,
            "isNoncomputable": self.is_noncomputable,
            "isMeta": self.is_meta,
            "irPhase": self.ir_phase,
            "reducibility": self.reducibility,
            "isProtected": self.is_protected,
            "isClass": self.is_class,
            "implementedBy": self.implemented_by,
            "extern": self.extern,
            "instanceAttrs": list(self.instance_attrs),
            "structureInfo": self.structure_info,
            "levelParams": list(self.level_params),
            "levelCount": self.level_count,
            "type": self.type_pp,
            "kernelType": self.kernel_type,
            "exposedBodyHash": self.exposed_body_hash,
            "axioms": list(self.axioms),
        }

    @classmethod
    def from_dict(cls, row: Any) -> DeclSig:
        if not isinstance(row, dict):
            raise CertifierError("snapshot declaration entry must be a JSON object")
        _check_exact_keys(row, DECL_REQUIRED_KEYS, "snapshot declaration entry")
        module = validate_module_name(_require_str(row, "module"), strict=True)
        name = _require_str(row, "name", non_empty=True)
        kind = _require_str(row, "kind", non_empty=True)
        if kind not in VALID_KINDS:
            raise CertifierError(f"invalid declaration kind {kind!r} on {name!r}")
        exported_kind = _require_str(row, "exportedKind", non_empty=True)
        if exported_kind not in VALID_KINDS:
            raise CertifierError(f"invalid exportedKind {exported_kind!r} on {name!r}")
        safety = _require_str(row, "safety", non_empty=True)
        if safety not in VALID_SAFETIES:
            raise CertifierError(f"invalid safety {safety!r} on {name!r}")
        ir_phase = _require_str(row, "irPhase", non_empty=True)
        if ir_phase not in VALID_IR_PHASES:
            raise CertifierError(f"invalid irPhase {ir_phase!r} on {name!r}")
        reducibility = _require_str(row, "reducibility")
        if kind == "def":
            if reducibility not in VALID_REDUCIBILITIES:
                raise CertifierError(
                    f"invalid reducibility {reducibility!r} on def {name!r}"
                )
        elif reducibility != "":
            raise CertifierError(
                f"non-empty reducibility {reducibility!r} on non-def {name!r} ({kind})"
            )
        level_params = tuple(_require_str_list(row, "levelParams", non_empty_items=True))
        level_count = _require_nonneg_int(row, "levelCount")
        if level_count != len(level_params):
            raise CertifierError(
                f"levelCount ({level_count}) != len(levelParams) ({len(level_params)}) on {name!r}"
            )
        exposed_body_hash = _require_str(row, "exposedBodyHash")
        if kind == "def" and exported_kind == "def":
            if not SHA256_RE.fullmatch(exposed_body_hash):
                raise CertifierError(
                    f"invalid or missing 64-hex exposedBodyHash on exported def {name!r} "
                    f"in {module!r}: {exposed_body_hash!r}"
                )
        elif exposed_body_hash != "":
            raise CertifierError(
                f"unexpected non-empty exposedBodyHash on non-exported-def {name!r}"
            )
        axioms = tuple(sorted(_require_str_list(row, "axioms", non_empty_items=True)))
        instance_attrs = tuple(
            sorted(_require_str_list(row, "instanceAttrs", non_empty_items=True))
        )
        return cls(
            module=module,
            name=name,
            kind=kind,
            exported_kind=exported_kind,
            safety=safety,
            is_noncomputable=_require_bool(row, "isNoncomputable"),
            is_meta=_require_bool(row, "isMeta"),
            ir_phase=ir_phase,
            reducibility=reducibility,
            is_protected=_require_bool(row, "isProtected"),
            is_class=_require_bool(row, "isClass"),
            implemented_by=_require_str(row, "implementedBy"),
            extern=_require_str(row, "extern"),
            instance_attrs=instance_attrs,
            structure_info=_require_str(row, "structureInfo"),
            level_params=level_params,
            level_count=level_count,
            type_pp=_require_str(row, "type", non_empty=True),
            kernel_type=_require_str(row, "kernelType", non_empty=True),
            exposed_body_hash=exposed_body_hash,
            axioms=axioms,
        )


@dataclass(frozen=True)
class AxiomIssue:
    """Non-standard axiom dependency found on an exported declaration or hook."""

    module: str
    name: str
    non_standard: tuple[str, ...]
    all_axioms: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, row: Any) -> AxiomIssue:
        if not isinstance(row, dict):
            raise CertifierError("snapshot axiom issue entry must be a JSON object")
        _check_exact_keys(row, AXIOM_ISSUE_KEYS, "snapshot axiom issue entry")
        module = validate_module_name(_require_str(row, "module"), strict=True)
        name = _require_str(row, "name", non_empty=True)
        all_ax = tuple(sorted(_require_str_list(row, "all_axioms", non_empty_items=True)))
        non_std = tuple(sorted(_require_str_list(row, "non_standard", non_empty_items=True)))
        expected_bad = tuple(sorted({ax for ax in all_ax if ax not in STANDARD_AXIOMS}))
        if not expected_bad or tuple(sorted(set(non_std))) != expected_bad:
            raise CertifierError(
                f"inconsistent AxiomIssue for {name!r}: non_standard={list(non_std)!r} "
                f"does not match non-standard subset of all_axioms={list(all_ax)!r}"
            )
        return cls(module=module, name=name, non_standard=expected_bad, all_axioms=all_ax)


@dataclass(frozen=True)
class ModuleHeaderChange:
    """Difference in `module` vs classic file header for a module present in both snapshots."""

    module: str
    before_is_module: bool
    after_is_module: bool

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class Snapshot:
    """Complete public declaration, export, attribute, and axiom snapshot for Lean modules."""

    modules: tuple[str, ...]
    declarations: tuple[DeclSig, ...]
    exports: tuple[ExportAlias, ...] = ()
    extra_exported_axioms: tuple[AxiomIssue, ...] = ()
    module_attrs: tuple[ModuleAttr, ...] = ()
    module_is_module: tuple[tuple[str, bool], ...] = ()

    def __post_init__(self) -> None:
        if not self.module_is_module and self.modules:
            object.__setattr__(
                self, "module_is_module", tuple((m, True) for m in sorted(set(self.modules)))
            )

    def module_mode_map(self) -> dict[str, bool]:
        return dict(self.module_is_module)

    def by_key(self) -> dict[tuple[str, str], DeclSig]:
        result: dict[tuple[str, str], DeclSig] = {}
        for decl in self.declarations:
            if decl.key in result:
                raise CertifierError(f"duplicate declaration key {decl.key!r} in snapshot")
            result[decl.key] = decl
        return result

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "modules": list(self.modules),
            "module_is_module": {m: flag for m, flag in sorted(self.module_is_module)},
            "declarations": [d.to_dict() for d in self.declarations],
            "exports": [e.to_dict() for e in self.exports],
            "module_attrs": [a.to_dict() for a in self.module_attrs],
            "extra_exported_axioms": [a.to_dict() for a in self.extra_exported_axioms],
        }

    @classmethod
    def from_dict(cls, payload: Any) -> Snapshot:
        if not isinstance(payload, dict):
            raise CertifierError("snapshot JSON must be an object")
        _check_exact_keys(payload, SNAPSHOT_REQUIRED_KEYS, "snapshot JSON")
        version = payload["schema_version"]
        if type(version) is not int or version != SCHEMA_VERSION:
            raise CertifierError(
                f"unsupported snapshot schema_version {version!r} (expected {SCHEMA_VERSION})"
            )
        raw_mods = _require_str_list(payload, "modules", non_empty_items=True)
        mods_list = [validate_module_name(m, strict=True) for m in raw_mods]
        if len(set(mods_list)) != len(mods_list):
            raise CertifierError("snapshot JSON 'modules' contains duplicate module names")
        mod_set = set(mods_list)
        mods = tuple(sorted(mod_set))

        raw_modes = payload["module_is_module"]
        if not isinstance(raw_modes, dict):
            raise CertifierError("snapshot JSON 'module_is_module' must be a JSON object")
        modes: dict[str, bool] = {}
        for k, v in raw_modes.items():
            mk = validate_module_name(k, strict=True)
            if mk in modes:
                raise CertifierError(
                    f"snapshot JSON 'module_is_module' contains duplicate module key {mk!r}"
                )
            if type(v) is not bool:
                raise CertifierError(
                    f"snapshot JSON 'module_is_module[{k!r}]' must be a bool, "
                    f"got {type(v).__name__}"
                )
            modes[mk] = v
        if set(modes.keys()) != mod_set:
            raise CertifierError(
                "snapshot JSON 'module_is_module' keys must exactly match 'modules'"
            )

        raw_decls = payload["declarations"]
        if not isinstance(raw_decls, list):
            raise CertifierError("snapshot JSON 'declarations' must be a list")
        decls = tuple(DeclSig.from_dict(item) for item in raw_decls)
        seen_keys: set[tuple[str, str]] = set()
        for d in decls:
            if d.module not in mod_set:
                raise CertifierError(
                    f"declaration {d.name!r} references unlisted module {d.module!r}"
                )
            if d.key in seen_keys:
                raise CertifierError(f"duplicate declaration key {d.key!r} in snapshot")
            seen_keys.add(d.key)

        raw_exports = payload["exports"]
        if not isinstance(raw_exports, list):
            raise CertifierError("snapshot JSON 'exports' must be a list")
        exports_list = [ExportAlias.from_dict(item) for item in raw_exports]
        for exp in exports_list:
            if exp.module not in mod_set:
                raise CertifierError(
                    f"export alias {exp.alias!r} references unlisted module {exp.module!r}"
                )
        if len(set(exports_list)) != len(exports_list):
            raise CertifierError("snapshot JSON 'exports' contains duplicate entries")
        exports = tuple(sorted(exports_list, key=lambda e: (e.module, e.alias, e.target)))

        raw_attrs = payload["module_attrs"]
        if not isinstance(raw_attrs, list):
            raise CertifierError("snapshot JSON 'module_attrs' must be a list")
        attrs_list = [ModuleAttr.from_dict(item) for item in raw_attrs]
        for attr in attrs_list:
            if attr.module not in mod_set:
                raise CertifierError(
                    f"module_attr {attr.target!r} references unlisted module {attr.module!r}"
                )
        if len(set(attrs_list)) != len(attrs_list):
            raise CertifierError("snapshot JSON 'module_attrs' contains duplicate entries")
        module_attrs = tuple(
            sorted(attrs_list, key=lambda a: (a.module, a.kind, a.target, a.value))
        )

        raw_extra = payload["extra_exported_axioms"]
        if not isinstance(raw_extra, list):
            raise CertifierError("snapshot JSON 'extra_exported_axioms' must be a list")
        extra_list = [AxiomIssue.from_dict(item) for item in raw_extra]
        seen_extra: set[tuple[str, str]] = set()
        for issue in extra_list:
            if issue.module not in mod_set:
                raise CertifierError(
                    f"extra axiom issue {issue.name!r} references unlisted module {issue.module!r}"
                )
            ekey = (issue.module, issue.name)
            if ekey in seen_extra:
                raise CertifierError(f"duplicate extra_exported_axioms key {ekey!r}")
            seen_extra.add(ekey)
        extra_ax = tuple(sorted(extra_list, key=lambda a: (a.module, a.name)))

        return cls(
            modules=mods,
            declarations=decls,
            exports=exports,
            extra_exported_axioms=extra_ax,
            module_attrs=module_attrs,
            module_is_module=tuple(sorted(modes.items())),
        )


@dataclass(frozen=True)
class ModifiedDecl:
    """Difference details for an existing public declaration whose signature changed."""

    module: str
    name: str
    reasons: tuple[str, ...]
    before: DeclSig
    after: DeclSig

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "name": self.name,
            "reasons": list(self.reasons),
            "before": self.before.to_dict(),
            "after": self.after.to_dict(),
        }


@dataclass(frozen=True)
class AxiomExpansion:
    """Standard axiom set growth on an existing public declaration."""

    module: str
    name: str
    before_axioms: tuple[str, ...]
    after_axioms: tuple[str, ...]
    added_axioms: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ComparisonReport:
    """Deterministic comparison verdict between two snapshots."""

    certified: bool
    mode: str
    modules: tuple[str, ...]
    unchanged_count: int
    before_count: int
    after_count: int
    removed: tuple[DeclSig, ...]
    modified: tuple[ModifiedDecl, ...]
    added_allowed: tuple[DeclSig, ...]
    disallowed_added: tuple[DeclSig, ...]
    non_standard_axioms: tuple[AxiomIssue, ...]
    axiom_expansions: tuple[AxiomExpansion, ...]
    strict_axioms: bool
    ignore_exposed_bodies: bool
    removed_exports: tuple[ExportAlias, ...] = ()
    added_exports_allowed: tuple[ExportAlias, ...] = ()
    disallowed_added_exports: tuple[ExportAlias, ...] = ()
    removed_module_attrs: tuple[ModuleAttr, ...] = ()
    added_module_attrs_allowed: tuple[ModuleAttr, ...] = ()
    disallowed_added_module_attrs: tuple[ModuleAttr, ...] = ()
    module_header_changes: tuple[ModuleHeaderChange, ...] = ()
    build_check: str = "not applicable"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "certified": self.certified,
            "mode": self.mode,
            "modules": list(self.modules),
            "build_check": self.build_check,
            "strict_axioms": self.strict_axioms,
            "ignore_exposed_bodies": self.ignore_exposed_bodies,
            "unchecked_surfaces": UNCHECKED_SURFACES,
            "counts": {
                "before": self.before_count,
                "after": self.after_count,
                "unchanged": self.unchanged_count,
                "removed": len(self.removed),
                "modified": len(self.modified),
                "added_allowed": len(self.added_allowed),
                "disallowed_added": len(self.disallowed_added),
                "removed_exports": len(self.removed_exports),
                "added_exports_allowed": len(self.added_exports_allowed),
                "disallowed_added_exports": len(self.disallowed_added_exports),
                "removed_module_attrs": len(self.removed_module_attrs),
                "added_module_attrs_allowed": len(self.added_module_attrs_allowed),
                "disallowed_added_module_attrs": len(self.disallowed_added_module_attrs),
                "module_header_changes": len(self.module_header_changes),
                "non_standard_axioms": len(self.non_standard_axioms),
                "axiom_expansions": len(self.axiom_expansions),
            },
            "removed": [d.to_dict() for d in self.removed],
            "modified": [m.to_dict() for m in self.modified],
            "added_allowed": [d.to_dict() for d in self.added_allowed],
            "disallowed_added": [d.to_dict() for d in self.disallowed_added],
            "removed_exports": [e.to_dict() for e in self.removed_exports],
            "added_exports_allowed": [e.to_dict() for e in self.added_exports_allowed],
            "disallowed_added_exports": [e.to_dict() for e in self.disallowed_added_exports],
            "removed_module_attrs": [a.to_dict() for a in self.removed_module_attrs],
            "added_module_attrs_allowed": [a.to_dict() for a in self.added_module_attrs_allowed],
            "disallowed_added_module_attrs": [
                a.to_dict() for a in self.disallowed_added_module_attrs
            ],
            "module_header_changes": [h.to_dict() for h in self.module_header_changes],
            "non_standard_axioms": [a.to_dict() for a in self.non_standard_axioms],
            "axiom_expansions": [e.to_dict() for e in self.axiom_expansions],
        }


def compare_snapshots(
    before: Snapshot,
    after: Snapshot,
    *,
    allow_added_lemmas: bool = False,
    allow_added_public: bool = False,
    strict_axioms: bool = False,
    ignore_exposed_bodies: bool = False,
    build_check: str = "not applicable",
) -> ComparisonReport:
    """Compare before/after public signature snapshots and certify preservation."""
    before_map = before.by_key()
    after_map = after.by_key()
    all_modules = tuple(sorted(set(before.modules) | set(after.modules)))

    before_modes = before.module_mode_map()
    after_modes = after.module_mode_map()
    module_header_changes: list[ModuleHeaderChange] = []
    for mod in sorted(set(before_modes) & set(after_modes)):
        if before_modes[mod] != after_modes[mod]:
            module_header_changes.append(
                ModuleHeaderChange(
                    module=mod,
                    before_is_module=before_modes[mod],
                    after_is_module=after_modes[mod],
                )
            )

    removed: list[DeclSig] = []
    modified: list[ModifiedDecl] = []
    added_allowed: list[DeclSig] = []
    disallowed_added: list[DeclSig] = []
    non_standard_axioms: list[AxiomIssue] = []
    axiom_expansions: list[AxiomExpansion] = []
    unchanged_count = 0

    for key in sorted(before_map):
        b = before_map[key]
        a = after_map.get(key)
        if a is None:
            removed.append(b)
            continue
        reasons: list[str] = []
        if b.kind != a.kind:
            reasons.append(f"kind changed: {b.kind} -> {a.kind}")
        if b.exported_kind != a.exported_kind:
            reasons.append(
                f"export visibility changed: {b.exported_kind} -> {a.exported_kind}"
            )
        if b.safety != a.safety:
            reasons.append(f"safety changed: {b.safety} -> {a.safety}")
        if b.is_noncomputable != a.is_noncomputable:
            reasons.append(
                f"computability changed: noncomputable={b.is_noncomputable} -> {a.is_noncomputable}"
            )
        if b.is_meta != a.is_meta:
            reasons.append(f"meta phase changed: isMeta={b.is_meta} -> {a.is_meta}")
        if b.ir_phase != a.ir_phase:
            reasons.append(f"IR phase changed: {b.ir_phase} -> {a.ir_phase}")
        if b.is_protected != a.is_protected:
            reasons.append(
                f"protected visibility changed: {b.is_protected} -> {a.is_protected}"
            )
        if b.is_class != a.is_class:
            reasons.append(f"class attribute changed: {b.is_class} -> {a.is_class}")
        if b.implemented_by != a.implemented_by:
            reasons.append(
                f"implemented_by changed: {b.implemented_by or 'none'} -> "
                f"{a.implemented_by or 'none'}"
            )
        if b.extern != a.extern:
            reasons.append(
                f"extern attribute changed: {b.extern or 'none'} -> {a.extern or 'none'}"
            )
        if b.instance_attrs != a.instance_attrs:
            b_inst = ", ".join(b.instance_attrs) or "none"
            a_inst = ", ".join(a.instance_attrs) or "none"
            reasons.append(f"instance registration changed: {b_inst} -> {a_inst}")
        if b.structure_info != a.structure_info:
            reasons.append("structure metadata changed")
        if b.kind == "def" or a.kind == "def":
            if b.reducibility != a.reducibility:
                reasons.append(
                    f"reducibility changed: {b.reducibility or 'none'} -> "
                    f"{a.reducibility or 'none'}"
                )
        if (
            not ignore_exposed_bodies
            and b.kind == "def"
            and a.kind == "def"
            and b.exported_kind == "def"
            and a.exported_kind == "def"
        ):
            if not SHA256_RE.fullmatch(b.exposed_body_hash) or not SHA256_RE.fullmatch(
                a.exposed_body_hash
            ):
                raise CertifierError(
                    f"missing or invalid exposedBodyHash on exported definition {b.name!r} "
                    f"in {b.module!r}"
                )
            if b.exposed_body_hash != a.exposed_body_hash:
                reasons.append("exposed definition body changed (outside proofs)")
        if b.level_count != a.level_count:
            reasons.append(
                f"universe parameter count changed: {b.level_count} -> {a.level_count}"
            )
        if b.kernel_type != a.kernel_type:
            reasons.append("kernel type changed")
        if reasons:
            modified.append(
                ModifiedDecl(
                    module=b.module,
                    name=b.name,
                    reasons=tuple(reasons),
                    before=b,
                    after=a,
                )
            )
        else:
            unchanged_count += 1

        added_std = sorted(
            ax for ax in set(a.axioms) - set(b.axioms) if ax in STANDARD_AXIOMS
        )
        if added_std:
            axiom_expansions.append(
                AxiomExpansion(
                    module=a.module,
                    name=a.name,
                    before_axioms=b.axioms,
                    after_axioms=a.axioms,
                    added_axioms=tuple(added_std),
                )
            )

    seen_ax_keys: set[tuple[str, str]] = set()
    for key in sorted(after_map):
        a = after_map[key]
        if (
            not ignore_exposed_bodies
            and a.kind == "def"
            and a.exported_kind == "def"
            and not SHA256_RE.fullmatch(a.exposed_body_hash)
        ):
            raise CertifierError(
                f"missing or invalid exposedBodyHash on exported definition {a.name!r} "
                f"in {a.module!r}"
            )
        bad = tuple(sorted(ax for ax in a.axioms if ax not in STANDARD_AXIOMS))
        if bad:
            seen_ax_keys.add(key)
            non_standard_axioms.append(
                AxiomIssue(
                    module=a.module,
                    name=a.name,
                    non_standard=bad,
                    all_axioms=a.axioms,
                )
            )
        if key not in before_map:
            is_plain_lemma = a.kind == "thm" and not a.instance_attrs
            if not bad and (allow_added_public or (allow_added_lemmas and is_plain_lemma)):
                added_allowed.append(a)
            else:
                disallowed_added.append(a)

    for extra in after.extra_exported_axioms:
        ekey = (extra.module, extra.name)
        if ekey in seen_ax_keys:
            continue
        expected_bad = tuple(sorted({ax for ax in extra.all_axioms if ax not in STANDARD_AXIOMS}))
        if not expected_bad or tuple(sorted(set(extra.non_standard))) != expected_bad:
            raise CertifierError(
                f"inconsistent AxiomIssue for {extra.name!r} in {extra.module!r}"
            )
        seen_ax_keys.add(ekey)
        non_standard_axioms.append(
            AxiomIssue(
                module=extra.module,
                name=extra.name,
                non_standard=expected_bad,
                all_axioms=extra.all_axioms,
            )
        )

    before_exports = set(before.exports)
    after_exports = set(after.exports)
    removed_exports = tuple(
        sorted(before_exports - after_exports, key=lambda e: (e.module, e.alias, e.target))
    )
    new_exports = sorted(
        after_exports - before_exports, key=lambda e: (e.module, e.alias, e.target)
    )
    if allow_added_public:
        added_exports_allowed = tuple(new_exports)
        disallowed_added_exports: tuple[ExportAlias, ...] = ()
    else:
        added_exports_allowed = ()
        disallowed_added_exports = tuple(new_exports)

    before_attrs = set(before.module_attrs)
    after_attrs = set(after.module_attrs)
    attr_sort = lambda a: (a.module, a.kind, a.target, a.value)
    removed_module_attrs = tuple(sorted(before_attrs - after_attrs, key=attr_sort))
    new_attrs = sorted(after_attrs - before_attrs, key=attr_sort)
    if allow_added_public:
        added_module_attrs_allowed = tuple(new_attrs)
        disallowed_added_module_attrs: tuple[ModuleAttr, ...] = ()
    else:
        added_module_attrs_allowed = ()
        disallowed_added_module_attrs = tuple(new_attrs)

    mode = (
        "allow-added-public"
        if allow_added_public
        else ("allow-added-lemmas" if allow_added_lemmas else "strict")
    )
    certified = not (
        module_header_changes
        or removed
        or modified
        or disallowed_added
        or removed_exports
        or disallowed_added_exports
        or removed_module_attrs
        or disallowed_added_module_attrs
        or non_standard_axioms
        or (strict_axioms and axiom_expansions)
    )
    return ComparisonReport(
        certified=certified,
        mode=mode,
        modules=all_modules,
        unchanged_count=unchanged_count,
        before_count=len(before_map),
        after_count=len(after_map),
        removed=tuple(removed),
        modified=tuple(modified),
        added_allowed=tuple(added_allowed),
        disallowed_added=tuple(disallowed_added),
        non_standard_axioms=tuple(non_standard_axioms),
        axiom_expansions=tuple(axiom_expansions),
        strict_axioms=strict_axioms,
        ignore_exposed_bodies=ignore_exposed_bodies,
        removed_exports=removed_exports,
        added_exports_allowed=added_exports_allowed,
        disallowed_added_exports=disallowed_added_exports,
        removed_module_attrs=removed_module_attrs,
        added_module_attrs_allowed=added_module_attrs_allowed,
        disallowed_added_module_attrs=disallowed_added_module_attrs,
        module_header_changes=tuple(module_header_changes),
        build_check=build_check,
    )


def _code_span(text: str, *, escape_pipe: bool = False) -> str:
    """Wrap `text` in a CommonMark code span using enough backticks to avoid escaping."""
    rendered = text.replace("|", "\\|") if escape_pipe else text
    runs = re.findall(r"`+", rendered)
    fence = "`" * (max((len(r) for r in runs), default=0) + 1)
    if rendered.startswith("`") or rendered.endswith("`") or (
        rendered.startswith(" ") and rendered.endswith(" ") and rendered.strip()
    ):
        return f"{fence} {rendered} {fence}"
    return f"{fence}{rendered}{fence}"


def _compact_text(text: str, max_len: int = 120) -> str:
    compact = " ".join(text.split())
    if len(compact) > max_len:
        return compact[: max_len - 1] + "…"
    return compact


def _preserve_spaces_single_line(text: str) -> str:
    """Flatten line breaks/tabs to escaped markers while preserving space runs faithfully."""
    return text.replace("\r", "\\r").replace("\n", "\\n").replace("\t", "\\t")


def _diff_pair(before: str, after: str, max_len: int = 220) -> tuple[str, str]:
    """Return single-line strings centered around the first difference without collapsing spaces."""
    b = _preserve_spaces_single_line(before)
    a = _preserve_spaces_single_line(after)
    if len(b) <= max_len and len(a) <= max_len:
        return b, a
    idx = 0
    limit = min(len(b), len(a))
    while idx < limit and b[idx] == a[idx]:
        idx += 1
    start = max(0, idx - 40)

    def _slice(s: str) -> str:
        prefix = "…" if start > 0 else ""
        avail = max_len - len(prefix)
        chunk = s[start:]
        if len(chunk) > avail:
            return prefix + chunk[: max(1, avail - 1)] + "…"
        return prefix + chunk

    return _slice(b), _slice(a)


def _format_decl_metadata(decl: DeclSig) -> str:
    tags: list[str] = []
    if decl.safety != "safe":
        tags.append(f"safety={decl.safety}")
    if decl.is_noncomputable:
        tags.append("noncomputable")
    if decl.is_meta:
        tags.append("meta")
    if decl.ir_phase != "runtime":
        tags.append(f"irPhase={decl.ir_phase}")
    if decl.is_protected:
        tags.append("protected")
    if decl.is_class:
        tags.append("class")
    if decl.reducibility:
        tags.append(decl.reducibility)
    if decl.implemented_by:
        tags.append(f"implemented_by={decl.implemented_by}")
    if decl.extern:
        tags.append(f"extern={decl.extern}")
    if decl.instance_attrs:
        tags.append("instance=" + ",".join(decl.instance_attrs))
    if decl.structure_info:
        tags.append("structure")
    return "; ".join(tags) if tags else "—"


def render_markdown(report: ComparisonReport) -> str:
    """Format a comparison verdict as crisp Markdown suitable for PR descriptions or reviews."""
    status = "PASS" if report.certified else "FAIL"
    lines: list[str] = [
        f"### Signature-Preserving Refactor Check: **{status}**",
        "",
        f"- **Mode:** {_code_span(report.mode)}"
        + (" (`--strict-axioms`)" if report.strict_axioms else "")
        + (" (`--ignore-exposed-bodies`)" if report.ignore_exposed_bodies else ""),
        f"- **Build freshness:** {report.build_check}",
        f"- **Modules checked:** {len(report.modules)}"
        + (
            " (" + ", ".join(_code_span(m) for m in report.modules[:8])
            + (f", … +{len(report.modules) - 8} more" if len(report.modules) > 8 else "")
            + ")"
            if report.modules
            else ""
        ),
        f"- **Public declarations:** {report.unchanged_count}/{report.before_count} existing "
        f"unchanged, {len(report.modified)} modified, {len(report.removed)} removed, "
        f"{len(report.added_allowed)} added (allowed), "
        f"{len(report.disallowed_added)} added (disallowed)",
        "- **Axioms:** "
        + (
            "standard-only (`propext`, `Classical.choice`, `Quot.sound`)"
            if not report.non_standard_axioms
            else f"{len(report.non_standard_axioms)} declaration(s) with non-standard axioms"
        ),
        f"- **Unchecked surfaces:** {UNCHECKED_SURFACES}.",
    ]

    if report.module_header_changes:
        lines.extend(["", "#### Module header changes", ""])
        for chg in report.module_header_changes:
            b_lbl = "module" if chg.before_is_module else "classic"
            a_lbl = "module" if chg.after_is_module else "classic"
            lines.append(
                f"- {_code_span(chg.module)}: {_code_span(b_lbl)} -> {_code_span(a_lbl)}"
            )

    if report.removed:
        lines.extend(["", "#### Removed public declarations", ""])
        for decl in report.removed:
            span = _code_span(_compact_text(decl.type_pp))
            lines.append(
                f"- {_code_span(decl.name)} ({_code_span(decl.kind)} in "
                f"{_code_span(decl.module)}): {span}"
            )

    if report.modified:
        lines.extend(["", "#### Modified public declarations", ""])
        for mod in report.modified:
            reasons = "; ".join(mod.reasons)
            lines.append(f"- {_code_span(mod.name)} ({_code_span(mod.module)}) — {reasons}")
            if mod.before.type_pp != mod.after.type_pp:
                b_pp, a_pp = _diff_pair(mod.before.type_pp, mod.after.type_pp)
                lines.append(f"  - before: {_code_span(b_pp)}")
                lines.append(f"  - after:  {_code_span(a_pp)}")
            if mod.before.kernel_type != mod.after.kernel_type:
                b_kt, a_kt = _diff_pair(mod.before.kernel_type, mod.after.kernel_type)
                lines.append(f"  - kernel before: {_code_span(b_kt)}")
                lines.append(f"  - kernel after:  {_code_span(a_kt)}")
            if mod.before.structure_info != mod.after.structure_info:
                b_st, a_st = _diff_pair(
                    mod.before.structure_info or "(not a structure)",
                    mod.after.structure_info or "(not a structure)",
                )
                lines.append(f"  - structure before: {_code_span(b_st)}")
                lines.append(f"  - structure after:  {_code_span(a_st)}")

    if report.disallowed_added:
        lines.extend(["", "#### Disallowed added public declarations", ""])
        for decl in report.disallowed_added:
            span = _code_span(_compact_text(decl.type_pp))
            meta = _format_decl_metadata(decl)
            meta_suffix = f" [{_code_span(meta)}]" if meta != "—" else ""
            lines.append(
                f"- {_code_span(decl.name)} ({_code_span(decl.kind)} in "
                f"{_code_span(decl.module)}){meta_suffix}: {span}"
            )

    if report.removed_exports:
        lines.extend(["", "#### Removed `export` aliases", ""])
        for exp in report.removed_exports:
            lines.append(
                f"- {_code_span(exp.alias)} -> {_code_span(exp.target)} "
                f"({_code_span(exp.module)})"
            )

    if report.disallowed_added_exports:
        lines.extend(["", "#### Disallowed added `export` aliases", ""])
        for exp in report.disallowed_added_exports:
            lines.append(
                f"- {_code_span(exp.alias)} -> {_code_span(exp.target)} "
                f"({_code_span(exp.module)})"
            )

    if report.removed_module_attrs:
        lines.extend(["", "#### Removed module attributes", ""])
        for attr in report.removed_module_attrs:
            lines.append(
                f"- {_code_span(attr.kind)} {_code_span(attr.target)} = "
                f"{_code_span(attr.value)} ({_code_span(attr.module)})"
            )

    if report.disallowed_added_module_attrs:
        lines.extend(["", "#### Disallowed added module attributes", ""])
        for attr in report.disallowed_added_module_attrs:
            lines.append(
                f"- {_code_span(attr.kind)} {_code_span(attr.target)} = "
                f"{_code_span(attr.value)} ({_code_span(attr.module)})"
            )

    if report.non_standard_axioms:
        lines.extend(["", "#### Non-standard axioms", ""])
        for issue in report.non_standard_axioms:
            bad = ", ".join(_code_span(ax) for ax in issue.non_standard)
            lines.append(f"- {_code_span(issue.name)} ({_code_span(issue.module)}): {bad}")

    if report.added_allowed:
        lines.extend(
            [
                "",
                "#### Added public API declarations (allowed)",
                "",
                "| Module | Declaration | Kind | Metadata | Type | Axioms |",
                "|---|---|---|---|---|---|",
            ]
        )
        for decl in report.added_allowed:
            axs = ", ".join(decl.axioms) if decl.axioms else "(none)"
            mcell = _code_span(decl.module, escape_pipe=True)
            ncell = _code_span(decl.name, escape_pipe=True)
            kcell = _code_span(decl.kind, escape_pipe=True)
            metacell = _code_span(_format_decl_metadata(decl), escape_pipe=True)
            tcell = _code_span(_compact_text(decl.type_pp, 90), escape_pipe=True)
            acell = _code_span(axs, escape_pipe=True)
            lines.append(
                f"| {mcell} | {ncell} | {kcell} | {metacell} | {tcell} | {acell} |"
            )

    if report.added_exports_allowed:
        lines.extend(["", "#### Added `export` aliases (allowed)", ""])
        for exp in report.added_exports_allowed:
            lines.append(
                f"- {_code_span(exp.alias)} -> {_code_span(exp.target)} "
                f"({_code_span(exp.module)})"
            )

    if report.added_module_attrs_allowed:
        lines.extend(["", "#### Added module attributes (allowed)", ""])
        for attr in report.added_module_attrs_allowed:
            lines.append(
                f"- {_code_span(attr.kind)} {_code_span(attr.target)} = "
                f"{_code_span(attr.value)} ({_code_span(attr.module)})"
            )

    if report.axiom_expansions:
        label = (
            "#### Standard axiom expansions (strict failure)"
            if report.strict_axioms
            else "#### Standard axiom expansions (informational)"
        )
        lines.extend(["", label, ""])
        for exp in report.axiom_expansions:
            added = ", ".join(_code_span(ax) for ax in exp.added_axioms)
            lines.append(f"- {_code_span(exp.name)} ({_code_span(exp.module)}): added {added}")

    return "\n".join(lines) + "\n"


def parse_snapshot_jsonl(output: str) -> tuple[Snapshot, list[str]]:
    """Parse JSONL emitted by `scripts/SigSnapshot.lean` into `(Snapshot, missing_modules)`."""
    decls: list[DeclSig] = []
    exports: list[ExportAlias] = []
    module_attrs: list[ModuleAttr] = []
    extra_ax: list[AxiomIssue] = []
    module_modes: dict[str, bool] = {}
    modules: list[str] = []
    missing: list[str] = []
    saw_summary = False
    seen_keys: set[tuple[str, str]] = set()
    seen_extra: set[tuple[str, str]] = set()

    for lineno, raw in enumerate(output.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if saw_summary:
            raise CertifierError(
                f"unexpected trailing record after summary at SigSnapshot.lean line {lineno}"
            )
        row = _json_loads_strict(line, f"SigSnapshot.lean line {lineno}")
        if not isinstance(row, dict):
            raise CertifierError(f"expected JSON object at line {lineno}")
        if row.get("summary") is True:
            _check_exact_keys(row, SUMMARY_KEYS, f"SigSnapshot.lean summary line {lineno}")
            saw_summary = True
            modules = [
                validate_module_name(m)
                for m in _require_str_list(row, "modules", non_empty_items=True)
            ]
            if len(set(modules)) != len(modules):
                raise CertifierError("SigSnapshot.lean summary contains duplicate modules")
            missing = [
                validate_module_name(m)
                for m in _require_str_list(row, "missing", non_empty_items=True)
            ]
            expected_decls = _require_nonneg_int(row, "declarations")
            if expected_decls != len(decls):
                raise CertifierError(
                    f"SigSnapshot.lean summary count mismatch: expected {expected_decls} "
                    f"declarations, got {len(decls)}"
                )
            expected_exp = _require_nonneg_int(row, "exports")
            if expected_exp != len(exports):
                raise CertifierError(
                    f"SigSnapshot.lean summary count mismatch: expected {expected_exp} "
                    f"exports, got {len(exports)}"
                )
            expected_attrs = _require_nonneg_int(row, "moduleAttrs")
            if expected_attrs != len(module_attrs):
                raise CertifierError(
                    f"SigSnapshot.lean summary count mismatch: expected {expected_attrs} "
                    f"moduleAttrs, got {len(module_attrs)}"
                )
            expected_ax = _require_nonneg_int(row, "exportedAxiomIssues")
            if expected_ax != len(extra_ax):
                raise CertifierError(
                    f"SigSnapshot.lean summary count mismatch: expected {expected_ax} "
                    f"exportedAxiomIssues, got {len(extra_ax)}"
                )
        elif row.get("moduleInfo") is True:
            _check_exact_keys(row, MODULE_INFO_KEYS, f"SigSnapshot.lean moduleInfo line {lineno}")
            mod = validate_module_name(_require_str(row, "module"))
            if mod in module_modes:
                raise CertifierError(f"duplicate moduleInfo record for {mod!r}")
            module_modes[mod] = _require_bool(row, "isModule")
        elif row.get("export") is True:
            exports.append(ExportAlias.from_dict(row, jsonl=True))
        elif row.get("moduleAttr") is True:
            module_attrs.append(ModuleAttr.from_dict(row, jsonl=True))
        elif row.get("exportedAxiomIssue") is True:
            _check_exact_keys(
                row,
                EXPORTED_AXIOM_ISSUE_JSONL_KEYS,
                f"SigSnapshot.lean exportedAxiomIssue line {lineno}",
            )
            mod = validate_module_name(_require_str(row, "module"))
            name = _require_str(row, "name", non_empty=True)
            all_ax = tuple(sorted(_require_str_list(row, "axioms", non_empty_items=True)))
            bad = tuple(sorted({ax for ax in all_ax if ax not in STANDARD_AXIOMS}))
            if not bad:
                raise CertifierError(
                    f"exportedAxiomIssue for {name!r} has no non-standard axioms"
                )
            ekey = (mod, name)
            if ekey in seen_extra:
                raise CertifierError(f"duplicate exportedAxiomIssue key {ekey!r}")
            seen_extra.add(ekey)
            extra_ax.append(
                AxiomIssue(module=mod, name=name, non_standard=bad, all_axioms=all_ax)
            )
        else:
            decl = DeclSig.from_dict(row)
            if decl.key in seen_keys:
                raise CertifierError(f"duplicate declaration key {decl.key!r} from SigSnapshot")
            seen_keys.add(decl.key)
            decls.append(decl)

    if not saw_summary:
        raise CertifierError("SigSnapshot.lean output ended without a summary record")

    mod_set = set(modules)
    if set(module_modes.keys()) != mod_set:
        raise CertifierError(
            "SigSnapshot.lean moduleInfo records do not match summary 'modules'"
        )
    for d in decls:
        if d.module not in mod_set:
            raise CertifierError(f"declaration {d.name!r} references unlisted module {d.module!r}")
    for exp in exports:
        if exp.module not in mod_set:
            raise CertifierError(f"export {exp.alias!r} references unlisted module {exp.module!r}")
    for attr in module_attrs:
        if attr.module not in mod_set:
            raise CertifierError(
                f"moduleAttr {attr.target!r} references unlisted module {attr.module!r}"
            )
    for issue in extra_ax:
        if issue.module not in mod_set:
            raise CertifierError(
                f"exportedAxiomIssue {issue.name!r} references unlisted module {issue.module!r}"
            )

    decls.sort(key=lambda d: (d.module, d.name))
    sorted_exports = tuple(
        sorted(set(exports), key=lambda e: (e.module, e.alias, e.target))
    )
    sorted_attrs = tuple(
        sorted(set(module_attrs), key=lambda a: (a.module, a.kind, a.target, a.value))
    )
    sorted_extra = tuple(sorted(extra_ax, key=lambda a: (a.module, a.name)))
    return (
        Snapshot(
            modules=tuple(sorted(mod_set)),
            declarations=tuple(decls),
            exports=sorted_exports,
            extra_exported_axioms=sorted_extra,
            module_attrs=sorted_attrs,
            module_is_module=tuple(sorted(module_modes.items())),
        ),
        missing,
    )


def _run_subprocess(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    input_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            input=input_text,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
    except (OSError, subprocess.SubprocessError, UnicodeError) as exc:
        raise CertifierError(f"failed to execute {cmd[0]!r}: {exc}") from exc


def _resolve_path_checked(path: Path, label: str) -> Path:
    try:
        return path.resolve()
    except OSError as exc:
        raise CertifierError(f"cannot resolve {label} {path}: {exc}") from exc


def _lake_project_root_for_lib(lib_dir: Path) -> Path | None:
    """Detect `<proj>` for `<proj>/.lake/build/lib/lean` preserving symlinked `.lake` parents."""
    candidates: list[Path] = [Path(os.path.abspath(lib_dir))]
    try:
        resolved = lib_dir.resolve()
        if resolved != candidates[0]:
            candidates.append(resolved)
    except OSError:
        pass
    for cand_lib in candidates:
        if len(cand_lib.parts) >= 4 and cand_lib.parts[-4:] == (".lake", "build", "lib", "lean"):
            proj = cand_lib.parents[3]
            if (proj / "lakefile.toml").is_file() or (proj / "lakefile.lean").is_file():
                try:
                    return proj.resolve()
                except OSError:
                    return proj
    return None


def _local_ilean_deps(lake_root: Path, build_dir: Path, modules: list[str]) -> list[str]:
    """Discover local project dependencies reachable from `modules` via `.ilean` directImports."""
    seen: set[str] = set()
    queue = list(modules)
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        seen.add(mod)
        ilean = build_dir.joinpath(*mod.split(".")).with_suffix(".ilean")
        if not ilean.is_file():
            continue
        try:
            data = json.loads(ilean.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, ValueError):
            continue
        direct = data.get("directImports")
        if not isinstance(direct, list):
            continue
        for entry in direct:
            if not (isinstance(entry, list) and entry and isinstance(entry[0], str)):
                continue
            dep = entry[0]
            if dep in seen:
                continue
            try:
                validate_module_name(dep)
            except CertifierError:
                continue
            if (lake_root.joinpath(*dep.split(".")).with_suffix(".lean")).is_file():
                queue.append(dep)
    return sorted(seen)


def _scan_colocated_imports(src_path: Path, lib_dir: Path) -> list[str]:
    """Parse `import` lines in a standalone `.lean` file that resolve to co-located sources."""
    try:
        text = src_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise CertifierError(f"cannot read source file {src_path}: {exc}") from exc
    found: list[str] = []
    for line in text.splitlines():
        m = LOCAL_IMPORT_RE.match(line)
        if not m:
            continue
        imp = m.group(1)
        try:
            imp_clean = validate_module_name(imp)
        except CertifierError:
            continue
        if (lib_dir.joinpath(*imp_clean.split(".")).with_suffix(".lean")).is_file():
            found.append(imp_clean)
    return found


def _required_olean_files(lib_dir: Path, mod: str) -> tuple[list[Path] | None, str | None]:
    """Return `(required_files, error_msg)` for `mod`'s `.olean` and split parts under `lib_dir`."""
    rel = Path(*mod.split("."))
    olean = lib_dir / rel.with_suffix(".olean")
    if not olean.is_file():
        return None, None
    server = Path(f"{olean}.server")
    private = Path(f"{olean}.private")
    has_srv = os.path.lexists(server)
    has_priv = os.path.lexists(private)
    if has_srv != has_priv:
        return None, f"incomplete split module outputs for {mod} under {lib_dir}"
    if has_srv:
        if not (server.is_file() and private.is_file()):
            return None, f"broken or non-file split module outputs for {mod} under {lib_dir}"
        return [olean, server, private], None
    return [olean], None


def check_build_freshness(
    lib_dir: Path,
    modules: list[str],
    *,
    use_lake: bool = True,
    skip_check: bool = False,
) -> str:
    """Verify compiled `.olean` artifacts in `lib_dir` are present and current against sources."""
    clean_modules = sorted({validate_module_name(m) for m in modules if m.strip()})
    if skip_check:
        return "skipped (--no-build-check)"
    if not clean_modules:
        return "no modules to check"
    abs_lib = Path(os.path.abspath(lib_dir))
    resolved_lib = _resolve_path_checked(lib_dir, "library directory")
    if not resolved_lib.is_dir():
        raise CertifierError(f"build library directory does not exist: {lib_dir}")

    detected_lake_root = _lake_project_root_for_lib(lib_dir)

    missing: list[str] = []
    for mod in clean_modules:
        req, err = _required_olean_files(abs_lib, mod)
        if err is not None:
            raise CertifierError(err)
        if req is None:
            missing.append(mod)
    if missing:
        sample = ", ".join(missing[:5])
        raise CertifierError(
            f"missing compiled `.olean` outputs under {lib_dir} for {len(missing)} "
            f"module(s): {sample}; build them first (or pass `--build-after` / `--no-build-check`)"
        )

    if detected_lake_root is not None:
        if not use_lake:
            raise CertifierError(
                f"cannot verify Lake build freshness for {lib_dir} with `--no-lake`; "
                "omit `--no-lake` or pass `--no-build-check`"
            )
        lake_build_lib = detected_lake_root / ".lake" / "build" / "lib" / "lean"
        check_mods = _local_ilean_deps(detected_lake_root, lake_build_lib, clean_modules)
        stale_traces = [
            mod
            for mod in check_mods
            if not lean_outputs.module_outputs_present(lake_build_lib, mod)
        ]
        if stale_traces:
            sample = ", ".join(stale_traces[:5])
            raise CertifierError(
                f"missing or incomplete Lake `.trace`/artifact outputs under {lib_dir} for "
                f"{len(stale_traces)} module(s): {sample}; rebuild first "
                "(or pass `--build-after` / `--no-build-check`)"
            )
        proc = _run_subprocess(
            ["lake", "build", "--no-build", *clean_modules], cwd=detected_lake_root
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout).strip()
            raise CertifierError(
                f"build outputs in {lib_dir} are missing or stale (`lake build --no-build` "
                f"failed); rebuild first (or pass `--build-after` / `--no-build-check`):\n{detail}"
            )
        return "checked current by `lake build --no-build`"

    if use_lake:
        raise CertifierError(
            f"cannot verify build freshness for non-Lake directory {lib_dir}; pass a "
            "`<project>/.lake/build/lib/lean` directory or `--no-build-check`"
        )

    # Standalone `--no-lake` directory: require co-located `.lean` sources and check transitive
    # co-located import timestamps.
    stale: list[str] = []
    missing_sources: list[str] = []
    checked_mtimes: dict[str, int] = {}

    def _check_flat(mod: str, stack: set[str]) -> int:
        if mod in checked_mtimes:
            return checked_mtimes[mod]
        if mod in stack:
            return 0
        stack.add(mod)
        rel = Path(*mod.split("."))
        src = resolved_lib / rel.with_suffix(".lean")
        if not src.is_file():
            missing_sources.append(mod)
            stack.remove(mod)
            return 0
        req, err = _required_olean_files(resolved_lib, mod)
        if err is not None:
            raise CertifierError(err)
        if req is None:
            stale.append(mod)
            stack.remove(mod)
            return 0
        try:
            src_mtime = src.stat().st_mtime_ns
            out_mtimes = [p.stat().st_mtime_ns for p in req]
        except OSError as exc:
            raise CertifierError(f"failed to stat build files for {mod}: {exc}") from exc
        min_out = min(out_mtimes)
        max_out = max(out_mtimes)
        dep_max = 0
        for dep in _scan_colocated_imports(src, resolved_lib):
            dep_out = _check_flat(dep, stack)
            if dep_out > dep_max:
                dep_max = dep_out
        if min_out < src_mtime or (dep_max and min_out < dep_max):
            stale.append(mod)
        stack.remove(mod)
        checked_mtimes[mod] = max_out
        return max_out

    for mod in clean_modules:
        _check_flat(mod, set())

    if missing_sources:
        sample = ", ".join(sorted(set(missing_sources))[:5])
        raise CertifierError(
            f"cannot verify build freshness under {lib_dir}: co-located `.lean` source not found "
            f"for {sample}; pass `--no-build-check` to skip freshness verification"
        )
    if stale:
        sample = ", ".join(sorted(set(stale))[:5])
        raise CertifierError(
            f"stale compiled `.olean` outputs under {lib_dir} for {len(set(stale))} module(s): "
            f"{sample}; rebuild first (or pass `--no-build-check`)"
        )
    return (
        "checked co-located `.lean` source and local-import timestamps against `.olean` outputs "
        "(--no-lake; external imports not tracked)"
    )


def extract_snapshot(
    root: Path,
    lib_dir: Path,
    modules: list[str],
    *,
    use_lake: bool = True,
    tool: Path = TOOL,
    exclude_lib_dirs: list[Path] | None = None,
) -> Snapshot:
    """Invoke `SigSnapshot.lean` on `modules` under `lib_dir` and return a `Snapshot`."""
    clean_modules = sorted({validate_module_name(m) for m in modules if m.strip()})
    if not clean_modules:
        return Snapshot(modules=(), declarations=())
    lake_root = _lake_project_root_for_lib(lib_dir) if use_lake else None
    resolved_lib = _resolve_path_checked(lib_dir, "library directory")
    if not resolved_lib.is_dir():
        raise CertifierError(f"build library directory does not exist: {lib_dir}")

    excludes: list[Path] = []
    default_lib = _resolve_path_checked(
        _resolve_path_checked(root, "root") / ".lake" / "build" / "lib" / "lean",
        "default library directory",
    )
    if default_lib != resolved_lib:
        excludes.append(default_lib)
    for ex in exclude_lib_dirs or ():
        ex_res = _resolve_path_checked(ex, "excluded library directory")
        if ex_res != resolved_lib and ex_res not in excludes:
            excludes.append(ex_res)

    exclude_args: list[str] = []
    for ex in excludes:
        exclude_args.extend(["--exclude-lib-dir", str(ex)])

    run_cwd = lake_root if lake_root is not None else _resolve_path_checked(root, "root")
    cmd = (
        ["lake", "env", "lean", "--run", str(tool), *exclude_args, str(resolved_lib)]
        if use_lake
        else ["lean", "--run", str(tool), *exclude_args, str(resolved_lib)]
    )
    env = os.environ.copy()
    exclude_set = {str(p) for p in excludes}
    if env.get("LEAN_PATH"):
        kept: list[str] = []
        for entry in env["LEAN_PATH"].split(os.pathsep):
            if not entry:
                continue
            ep = Path(entry)
            if not ep.is_absolute():
                ep = run_cwd / ep
            try:
                ep_res = str(ep.resolve())
            except OSError:
                ep_res = str(ep)
            if ep_res not in exclude_set:
                kept.append(entry)
        if kept:
            env["LEAN_PATH"] = os.pathsep.join(kept)
        else:
            env.pop("LEAN_PATH", None)

    proc = _run_subprocess(
        cmd,
        cwd=run_cwd,
        env=env,
        input_text="\n".join(clean_modules) + "\n",
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(f"SigSnapshot.lean failed (exit {proc.returncode}):\n{detail}")
    snapshot, missing = parse_snapshot_jsonl(proc.stdout)
    if missing:
        sample = ", ".join(missing[:5])
        suffix = f" (+{len(missing) - 5} more)" if len(missing) > 5 else ""
        raise CertifierError(
            f"missing compiled `.olean` outputs under {resolved_lib} for {len(missing)} "
            f"module(s): {sample}{suffix}; build them first "
            f"(e.g. `lake build {' '.join(missing[:5])}`)"
        )
    if set(snapshot.modules) != set(clean_modules):
        missing_out = sorted(set(clean_modules) - set(snapshot.modules))
        extra_out = sorted(set(snapshot.modules) - set(clean_modules))
        raise CertifierError(
            f"SigSnapshot.lean module set mismatch (missing={missing_out}, extra={extra_out})"
        )
    return snapshot


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return _run_subprocess(["git", "-C", str(root), *args])


def _verify_git_toplevel(root: Path) -> Path:
    """Require `root` to be the exact toplevel of its Git worktree."""
    resolved = _resolve_path_checked(root, "--root")
    if not resolved.is_dir():
        raise CertifierError(f"--root directory does not exist: {root}")
    top = _git(resolved, "rev-parse", "--show-toplevel")
    if top.returncode != 0 or not top.stdout.strip():
        raise CertifierError(
            f"--root {root} is not inside a git worktree: {top.stderr.strip()}"
        )
    top_resolved = _resolve_path_checked(Path(top.stdout.strip()), "git toplevel")
    if resolved != top_resolved:
        raise CertifierError(
            f"--root {root} is not the git worktree toplevel ({top_resolved}); "
            "pass the repository root directory"
        )
    return resolved


def _resolve_commit(root: Path, ref: str, label: str) -> str:
    if not ref or not ref.strip():
        raise CertifierError(f"{label} ref must be non-empty")
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode != 0:
        raise CertifierError(f"cannot resolve {label} ref {ref!r}: {resolved.stderr.strip()}")
    return resolved.stdout.strip()


def resolve_merge_base(root: Path, base_ref: str, head_ref: str = "HEAD") -> str:
    """Resolve `merge-base(base_ref, head_ref)`, falling back to `base_ref` only on exit 1."""
    top = _verify_git_toplevel(root)
    base_sha = _resolve_commit(top, base_ref, "base")
    head_sha = _resolve_commit(top, head_ref, "head")
    mb = _git(top, "merge-base", base_sha, head_sha)
    if mb.returncode == 0 and mb.stdout.strip():
        return mb.stdout.strip()
    if mb.returncode == 1:
        return base_sha
    raise CertifierError(f"git merge-base failed (exit {mb.returncode}): {mb.stderr.strip()}")


def path_to_module(rel_path: str) -> str:
    """Convert `CslibFrontier/Foo/Bar.lean` into `CslibFrontier.Foo.Bar`."""
    if not rel_path or "\\" in rel_path or "\x00" in rel_path:
        raise CertifierError(f"invalid relative `.lean` path: {rel_path!r}")
    p = Path(rel_path)
    if p.is_absolute() or p.suffix != ".lean":
        raise CertifierError(f"expected relative `.lean` path, got {rel_path!r}")
    parts = p.with_suffix("").parts
    if not parts or any(
        part in ("", ".", "..") or "." in part or not MODULE_SEG_RE.fullmatch(part)
        for part in parts
    ):
        raise CertifierError(f"invalid relative `.lean` path: {rel_path!r}")
    return validate_module_name(".".join(parts))


def _changed_pin_files(root: Path, base_sha: str, head_sha: str | None) -> list[str]:
    """Return any toolchain/manifest/lakefile paths changed between `base_sha` and target."""
    diff_args = ["diff", "--no-ext-diff", "--name-only", "-z", base_sha]
    if head_sha is not None:
        diff_args.append(head_sha)
    diff_args.extend(["--", *[f":(top){name}" for name in PIN_FILES]])
    diff = _git(root, *diff_args)
    if diff.returncode != 0:
        raise CertifierError(f"git diff on pin files failed: {diff.stderr.strip()}")
    changed = {p for p in diff.stdout.split("\0") if p}
    if head_sha is None:
        untracked = _git(
            root,
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            *[f":(top){name}" for name in PIN_FILES],
        )
        if untracked.returncode != 0:
            raise CertifierError(f"git ls-files on pin files failed: {untracked.stderr.strip()}")
        changed.update(p for p in untracked.stdout.split("\0") if p)
    return sorted(changed)


def changed_library_modules(
    root: Path,
    base_ref: str,
    *,
    head_ref: str | None = None,
) -> tuple[str, list[str], list[str]]:
    """Return `(base_sha, before_modules, after_modules)` for `CslibFrontier/**/*.lean` changes."""
    top = _verify_git_toplevel(root)
    if head_ref is not None and not head_ref.strip():
        raise CertifierError("--head ref must be non-empty")
    target_head = head_ref if head_ref is not None else "HEAD"
    head_sha = _resolve_commit(top, target_head, "head")
    base_sha = resolve_merge_base(top, base_ref, head_sha)
    pin_changes = _changed_pin_files(top, base_sha, head_sha if head_ref is not None else None)
    if pin_changes:
        raise CertifierError(
            f"pin/config file(s) changed ({', '.join(pin_changes)}); auto-discovery of modified "
            "`CslibFrontier/` files cannot certify toolchain/dependency changes—compare full "
            "builds or snapshots with explicit `--modules` instead"
        )
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base_sha]
    if head_ref is not None:
        diff_args.append(head_sha)
    diff_args.extend(["--", ":(top)CslibFrontier/"])
    diff = _git(top, *diff_args)
    if diff.returncode != 0:
        raise CertifierError(f"git diff failed: {diff.stderr.strip()}")
    fields = [f for f in diff.stdout.split("\0") if f != ""]
    if len(fields) % 2 != 0:
        raise CertifierError("unexpected malformed output from `git diff --name-status -z`")
    before_mods: set[str] = set()
    after_mods: set[str] = set()
    for status, rel in zip(fields[0::2], fields[1::2]):
        if not rel.startswith("CslibFrontier/") or not rel.endswith(".lean"):
            continue
        mod = path_to_module(rel)
        if status == "A":
            after_mods.add(mod)
        elif status == "D":
            before_mods.add(mod)
        elif status in ("M", "T"):
            before_mods.add(mod)
            after_mods.add(mod)
        else:
            raise CertifierError(
                f"unexpected git diff status {status!r} for {rel!r} "
                "(resolve unmerged/conflict entries first)"
            )
    if head_ref is None:
        untracked = _git(
            top, "ls-files", "--others", "--exclude-standard", "-z", "--", ":(top)CslibFrontier/"
        )
        if untracked.returncode != 0:
            raise CertifierError(f"git ls-files failed: {untracked.stderr.strip()}")
        for rel in untracked.stdout.split("\0"):
            if rel.startswith("CslibFrontier/") and rel.endswith(".lean"):
                after_mods.add(path_to_module(rel))
    return base_sha, sorted(before_mods), sorted(after_mods)


def _lake_build(workdir: Path, modules: list[str]) -> None:
    clean = sorted({validate_module_name(m) for m in modules if m.strip()})
    if not clean:
        return
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "4")
    proc = _run_subprocess(["lake", "build", *clean], cwd=workdir, env=env)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise CertifierError(f"`lake build {' '.join(clean)}` failed in {workdir}:\n{detail}")


def load_snapshot_file(path: Path) -> Snapshot:
    try:
        raw = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise CertifierError(f"failed to read snapshot {path}: {exc}") from exc
    payload = _json_loads_strict(raw, str(path))
    return Snapshot.from_dict(payload)


def save_snapshot_file(path: Path, snapshot: Snapshot) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(snapshot.to_dict(), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    except OSError as exc:
        raise CertifierError(f"failed to write snapshot {path}: {exc}") from exc


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Certify that existing public Lean declarations in modified CslibFrontier/ modules "
            "retain identical compiled signatures, exposed bodies, metadata, and standard axioms."
        )
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root checkout (default: checkout containing this script)",
    )
    parser.add_argument(
        "--base",
        default=None,
        help="git base ref used to discover modified CslibFrontier/ modules (default: origin/main)",
    )
    parser.add_argument(
        "--head",
        default=None,
        help="optional git head ref for module discovery (requires --after-lib-dir or "
        "--after-snapshot)",
    )
    parser.add_argument(
        "--modules",
        nargs="+",
        default=None,
        help="explicit Lean module names (or CslibFrontier/.../*.lean paths) to check",
    )
    parser.add_argument(
        "--snapshot-out",
        type=Path,
        default=None,
        help="capture a single JSON snapshot from --lib-dir and write it to this file",
    )
    parser.add_argument(
        "--lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for --snapshot-out (default: <root>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--before-snapshot",
        type=Path,
        default=None,
        help="pre-captured JSON snapshot for the before-state",
    )
    parser.add_argument(
        "--after-snapshot",
        type=Path,
        default=None,
        help="pre-captured JSON snapshot for the after-state",
    )
    parser.add_argument(
        "--before-lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for the before-state",
    )
    parser.add_argument(
        "--after-lib-dir",
        type=Path,
        default=None,
        help="compiled `.olean` root for the after-state (default: <root>/.lake/build/lib/lean)",
    )
    parser.add_argument(
        "--build-after",
        action="store_true",
        help="run `lake build` on target after-modules in --root before snapshotting",
    )
    parser.add_argument(
        "--no-build-check",
        action="store_true",
        help="skip checking `.olean` freshness against source files (recorded in report)",
    )
    parser.add_argument(
        "--no-lake",
        action="store_true",
        help="invoke `lean --run` directly instead of `lake env lean --run`",
    )
    parser.add_argument(
        "--allow-added-lemmas",
        action="store_true",
        help="allow added non-instance standard-axiom public theorems/lemmas (reported separately) "
        "while rejecting removed/modified signatures and added non-theorem declarations",
    )
    parser.add_argument(
        "--allow-added-public",
        action="store_true",
        help="allow any added standard-axiom public declaration, export alias, or module attribute "
        "(reported separately)",
    )
    parser.add_argument(
        "--strict-axioms",
        action="store_true",
        help="also fail if an existing declaration adds any new standard axiom",
    )
    parser.add_argument(
        "--ignore-exposed-bodies",
        action="store_true",
        help="do not fail when an exposed definition's body changes while its type stays identical",
    )
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument("--markdown", action="store_true", help="emit Markdown report (default)")
    fmt.add_argument("--json", action="store_true", help="emit machine-readable JSON report")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="write report to FILE in addition to stdout",
    )
    return parser


def _normalize_module_args(items: list[str]) -> list[str]:
    result: list[str] = []
    for item in items:
        s = item.strip()
        if not s:
            continue
        if s.endswith(".lean") or "/" in s or "\\" in s:
            result.append(path_to_module(s))
        else:
            result.append(validate_module_name(s))
    if not result:
        raise CertifierError("--modules requires at least one module name")
    return sorted(set(result))


def _is_default_lib_dir(lib_dir: Path, root: Path) -> bool:
    default_abs = Path(os.path.abspath(root / ".lake" / "build" / "lib" / "lean"))
    lib_abs = Path(os.path.abspath(lib_dir))
    if lib_abs == default_abs:
        return True
    try:
        return lib_dir.resolve() == default_abs.resolve()
    except OSError:
        return False


def _validate_cli_args(args: argparse.Namespace, root: Path) -> None:
    if args.base is not None and not args.base.strip():
        raise CertifierError("--base ref must be non-empty")
    if args.head is not None and not args.head.strip():
        raise CertifierError("--head ref must be non-empty")

    if args.snapshot_out is not None:
        bad_flags = [
            flag
            for flag, val in (
                ("--before-snapshot", args.before_snapshot is not None),
                ("--after-snapshot", args.after_snapshot is not None),
                ("--before-lib-dir", args.before_lib_dir is not None),
                ("--after-lib-dir", args.after_lib_dir is not None),
                ("--build-after", args.build_after),
                ("--head", args.head is not None),
                ("--allow-added-lemmas", args.allow_added_lemmas),
                ("--allow-added-public", args.allow_added_public),
                ("--strict-axioms", args.strict_axioms),
                ("--ignore-exposed-bodies", args.ignore_exposed_bodies),
                ("--markdown", args.markdown),
                ("--json", args.json),
                ("--output", args.output is not None),
            )
            if val
        ]
        if bad_flags:
            raise CertifierError(
                f"--snapshot-out cannot be combined with {', '.join(bad_flags)}"
            )
        if args.modules is not None and args.base is not None:
            raise CertifierError("--snapshot-out cannot combine --modules with --base")
        if args.lib_dir is not None:
            if not args.lib_dir.is_dir():
                raise CertifierError(f"--lib-dir directory does not exist: {args.lib_dir}")
            if args.modules is None and not _is_default_lib_dir(args.lib_dir, root):
                raise CertifierError(
                    "--snapshot-out with a non-default --lib-dir requires explicit --modules "
                    "(git --base discovery only lists modified working-tree modules)"
                )
        return

    if args.lib_dir is not None:
        raise CertifierError("--lib-dir is only valid with --snapshot-out")
    if args.before_snapshot is not None and args.before_lib_dir is not None:
        raise CertifierError("cannot combine --before-snapshot with --before-lib-dir")
    if args.after_snapshot is not None and args.after_lib_dir is not None:
        raise CertifierError("cannot combine --after-snapshot with --after-lib-dir")
    if args.build_after and args.after_snapshot is not None:
        raise CertifierError("cannot combine --build-after with --after-snapshot")
    if args.build_after and args.after_lib_dir is not None:
        raise CertifierError("cannot combine --build-after with --after-lib-dir")
    if args.build_after and args.no_lake:
        raise CertifierError("cannot combine --build-after with --no-lake")
    if args.build_after and args.no_build_check:
        raise CertifierError("cannot combine --build-after with --no-build-check")
    if args.head is not None and args.after_snapshot is None and args.after_lib_dir is None:
        raise CertifierError(
            "--head requires --after-lib-dir or --after-snapshot "
            "(without it, --root's working tree would be read instead of --head)"
        )
    if args.head is not None and args.build_after:
        raise CertifierError("cannot combine --head with --build-after")
    if args.before_snapshot is None and args.before_lib_dir is None:
        raise CertifierError(
            "comparison requires --before-lib-dir or --before-snapshot "
            "(capture the base revision separately with --snapshot-out or build it in a "
            "separate worktree)"
        )

    both_snaps = args.before_snapshot is not None and args.after_snapshot is not None
    if both_snaps:
        bad_flags = [
            flag
            for flag, val in (
                ("--modules", args.modules is not None),
                ("--base", args.base is not None),
                ("--head", args.head is not None),
                ("--no-lake", args.no_lake),
                ("--no-build-check", args.no_build_check),
            )
            if val
        ]
        if bad_flags:
            raise CertifierError(
                f"comparing pre-captured snapshots cannot be combined with {', '.join(bad_flags)}"
            )
        return

    if args.before_lib_dir is not None and not args.before_lib_dir.is_dir():
        raise CertifierError(
            f"--before-lib-dir directory does not exist: {args.before_lib_dir}"
        )
    if args.after_lib_dir is not None:
        if not args.after_lib_dir.is_dir():
            raise CertifierError(
                f"--after-lib-dir directory does not exist: {args.after_lib_dir}"
            )
        if (
            args.modules is None
            and args.head is None
            and not _is_default_lib_dir(args.after_lib_dir, root)
        ):
            raise CertifierError(
                "non-default --after-lib-dir requires explicit --modules or --head "
                "(without them, git discovery diffs --root's working tree instead)"
            )

    if args.modules is not None and args.base is not None:
        raise CertifierError("cannot combine --modules with --base")
    if args.modules is not None and args.head is not None:
        raise CertifierError("cannot combine --modules with --head")


def _check_snapshot_module_parity(snap: Snapshot, expected_mods: list[str], label: str) -> None:
    expected_set = set(expected_mods)
    actual_set = set(snap.modules)
    if actual_set != expected_set:
        missing = sorted(expected_set - actual_set)
        extra = sorted(actual_set - expected_set)
        raise CertifierError(
            f"{label} snapshot modules do not match target modules "
            f"(missing={missing}, unexpected={extra})"
        )


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    use_lake = not args.no_lake

    try:
        root = _resolve_path_checked(args.root, "--root")
        _validate_cli_args(args, root)
        base_ref = args.base if args.base is not None else "origin/main"

        # Mode 1: capture a single JSON snapshot.
        if args.snapshot_out is not None:
            lib_dir = (
                args.lib_dir
                if args.lib_dir is not None
                else root / ".lake" / "build" / "lib" / "lean"
            )
            if args.modules:
                mods = _normalize_module_args(args.modules)
            else:
                _, _, mods = changed_library_modules(root, base_ref)
            check_build_freshness(
                lib_dir, mods, use_lake=use_lake, skip_check=args.no_build_check
            )
            snap = extract_snapshot(root, lib_dir, mods, use_lake=use_lake)
            save_snapshot_file(args.snapshot_out, snap)
            summary = {
                "snapshot": str(args.snapshot_out),
                "modules": list(snap.modules),
                "declarations": len(snap.declarations),
                "exports": len(snap.exports),
                "module_attrs": len(snap.module_attrs),
            }
            print(json.dumps(summary))
            return 0

        # Mode 2: compare two snapshots or built `.olean` directories.
        if args.before_snapshot is not None and args.after_snapshot is not None:
            before_snap = load_snapshot_file(args.before_snapshot)
            after_snap = load_snapshot_file(args.after_snapshot)
            build_check = "pre-captured JSON snapshots (not checked against sources)"
        else:
            if args.modules:
                before_mods = _normalize_module_args(args.modules)
                after_mods = list(before_mods)
            else:
                _, before_mods, after_mods = changed_library_modules(
                    root, base_ref, head_ref=args.head
                )

            after_lib_dir = (
                args.after_lib_dir
                if args.after_lib_dir is not None
                else root / ".lake" / "build" / "lib" / "lean"
            )
            before_lib_dir = args.before_lib_dir

            # Load and validate any pre-captured snapshots upfront.
            preloaded_before: Snapshot | None = None
            preloaded_after: Snapshot | None = None
            if args.before_snapshot is not None:
                preloaded_before = load_snapshot_file(args.before_snapshot)
                _check_snapshot_module_parity(preloaded_before, before_mods, "--before-snapshot")
            if args.after_snapshot is not None:
                preloaded_after = load_snapshot_file(args.after_snapshot)
                _check_snapshot_module_parity(preloaded_after, after_mods, "--after-snapshot")

            freshness_notes: list[str] = []
            if preloaded_before is not None:
                before_snap = preloaded_before
                freshness_notes.append("before: pre-captured JSON snapshot")
            else:
                assert before_lib_dir is not None
                b_note = check_build_freshness(
                    before_lib_dir,
                    before_mods,
                    use_lake=use_lake,
                    skip_check=args.no_build_check,
                )
                freshness_notes.append(f"before: {b_note}")
                before_snap = extract_snapshot(
                    root,
                    before_lib_dir,
                    before_mods,
                    use_lake=use_lake,
                    exclude_lib_dirs=[after_lib_dir] if args.after_snapshot is None else None,
                )

            if preloaded_after is not None:
                after_snap = preloaded_after
                freshness_notes.append("after: pre-captured JSON snapshot")
            else:
                if args.build_after and after_mods:
                    _lake_build(root, after_mods)
                    freshness_notes.append("after: rebuilt via `--build-after`")
                else:
                    a_note = check_build_freshness(
                        after_lib_dir,
                        after_mods,
                        use_lake=use_lake,
                        skip_check=args.no_build_check,
                    )
                    freshness_notes.append(f"after: {a_note}")
                after_snap = extract_snapshot(
                    root,
                    after_lib_dir,
                    after_mods,
                    use_lake=use_lake,
                    exclude_lib_dirs=[before_lib_dir] if before_lib_dir is not None else None,
                )
            build_check = "; ".join(freshness_notes)

        report = compare_snapshots(
            before_snap,
            after_snap,
            allow_added_lemmas=args.allow_added_lemmas,
            allow_added_public=args.allow_added_public,
            strict_axioms=args.strict_axioms,
            ignore_exposed_bodies=args.ignore_exposed_bodies,
            build_check=build_check,
        )
        rendered = (
            json.dumps(report.to_dict(), indent=2, sort_keys=True) + "\n"
            if args.json
            else render_markdown(report)
        )
        if args.output is not None:
            try:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(rendered, encoding="utf-8")
            except OSError as exc:
                raise CertifierError(f"failed to write report {args.output}: {exc}") from exc
        sys.stdout.write(rendered)
        return 0 if report.certified else 1
    except CertifierError as exc:
        print(f"check_sig_unchanged: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
