#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fail-closed `SigSnapshot` (#17900) CI refactor fast-lane for `CslibFrontier/` PRs.

When a `main`-targeting pull request with an exact base build handoff modifies only existing
`CslibFrontier/**/*.lean` `module` files and restricts every source edit to proof bodies (or
attribute-free `private theorem`/`private lemma` helpers) without touching declarations, binder
names, imports, attributes, syntax/macros, `Elab.async`, or modules imported via `import all`,
this orchestrator:

1. `prepare`: verifies file-level eligibility, rejects any changed module targeted by `import all`
   anywhere in `CslibFrontier/`, `CslibFrontierResults/`, `CslibFrontierTests/`, `scripts/`, or
   `tools/` (both via comment/guillemet-aware regex scan and Lean 4's `Lean.Parser.parseHeader`),
   verifies split `.olean` + `.olean.private` base artifacts, records pre-build SHA-256 digests of
   `.olean`, `.ir`, and `.ir.sig` plus the `.olean.private` classic-client surface snapshot
   (`scripts/FastlaneAudit.lean snapshot-private`), runs Lean 4's `Lean.Parser.parseCommand` AST
   allowlist comparator (`scripts/FastlaneAudit.lean audit-source`), and captures the pre-build
   kernel signature snapshot (`sig-before.json`) before `lake build` overwrites changed outputs.
   Always fails closed to `eligible=false` (exit 0) on any disqualification or error.
2. `build`: compiles only the changed library modules with `--wfail --iofail` plus the lightweight
   CI helper executables present in `lakefile.toml` and `@mathlib/lint-style`, avoiding redundant
   recompilation of unchanged downstream clients.
3. `certify`:
   - verifies bit-for-bit exported artifact equality (`before` vs `after` SHA-256 of `.olean`,
     `.ir`, and `.ir.sig`, plus `.olean.private` presence);
   - compares pre-build vs post-build `.olean.private` classic-client surfaces via
     `scripts/FastlaneAudit.lean snapshot-private`, proving that classic non-`module` files
     (`allowNonModules = true` in `CslibFrontierTests/` and `CslibFrontierResults/`) observe zero
     deltas across non-`thm` constants (including unexposed `Prop`/`noncomputable` `public def`
     bodies), zero type deltas on `.thmInfo` constants transitively referenced by non-`thm`
     constants, zero deltas in non-metadata private `EnvExtension`s, full `privateThmFull`
     invariance whenever any `EnvExtension` outside the closed non-dispatching allowlist is present
     in `.olean`/`.olean.server`/`.olean.private` (covering `simpExtension`, `grindExt`,
     `instanceExtension`, `defeqAttr`, `symmExt`, `reflExt`, `extExtension`, `congrExtension`,
     uniform-export `SimpleScopedEnvExtension`s, fixed-size summary `PersistentEnvExtension`s, and
     unknown/custom extensions), exact resolved docstring invariance (`Lean.findDocString?` over
     `docStringExt`, `versoDocStringExt`, `builtinDocStringExt`, and transitive `inheritDocStringExt`
     chains) for all public/non-private declarations plus pre-existing private declarations
     (blocking `add_decl_doc` shadowing and `@[inherit_doc]` docstring deletions while permitting
     newly added documented private helpers), and pre-existing `privateThmSignatures` preservation
     even in extension-free modules (closing direct `_private.<Mod>.0.<thm>` signature lookups while
     flagging `has_private_changes=true` whenever any new private/nested `let rec` theorem is
     added; metaprograms that directly inspect raw private proof terms or exact total private
     declaration counts in extension-free modules remain outside PR fast-lane scope and are still
     validated by `merge_group`'s full build);
   - captures the post-build snapshot via `scripts/check_sig_unchanged.py` and verifies
     `compare_snapshots(..., strict_axioms=True)` plus exact axiom-set equality (`before.axioms ==
     after.axioms`, protecting exact `#guard_msgs in #print axioms` tests against axiom reduction as
     well as expansion);
   - runs `scripts/FastlaneAudit.lean audit-axioms` over all `fullData.constants` of every modified
     module (matching `CslibFrontierTests/Axioms.lean` on unreachable `private` helpers and
     `native_decide` private axioms).
   When all checks pass, sets `certified=true` and writes a machine-verified Signature-Lock
   Attestation into `lean-advisory-notices.md` and `$GITHUB_STEP_SUMMARY`. On any mismatch or error,
   fails closed to `certified=false` (exit 0) so CI automatically runs the normal full `lake build`
   step immediately afterward.
4. `lint`: runs `batteries/runLinter --no-build` directly over the certified changed modules via
   `scripts/quick_check.py`'s memory-bounded runner.

`merge_group`, `push`, and `workflow_dispatch` never invoke this fast-lane and always run the full
build.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_sig_unchanged as csu  # noqa: E402
import lean_source  # noqa: E402
import quick_check  # noqa: E402

MAX_FASTLANE_MODULES = 64
HELPER_EXES = ("checkInitImports", "check_axioms", "frontier_lint", "security_premises")
HELPER_MATHLIB_TARGET = "@mathlib/lint-style"
# Aligned with `scripts/frontier_lint.py`'s `IMPORT_ALL_SCAN_ROOTS` so CLI scripts/tools are
# covered alongside library, results, and test trees.
IMPORT_ALL_SCAN_DIRS = (
    "CslibFrontier",
    "CslibFrontierResults",
    "CslibFrontierTests",
    "scripts",
    "tools",
)
IMPORT_ALL_SCAN_FILES = ("CslibFrontier.lean", "CslibFrontierResults.lean", "CslibFrontierTests.lean")

# Matches `import all ...`, `import all«Mod»` (UTF-8 `\xc2\xab`), `import/-c-/all...`,
# `import -- c\n all...`, and `module/-c-/import/-c-/all«Mod»`.
_IMPORT_ALL_BYTE_PREFILTER_RE = re.compile(
    rb"(?<![A-Za-z0-9_'!?])import(?:[ \t\r\n]+all(?=[ \t\r\n/-]|\xc2\xab|$)|[ \t]*(?:/-|--|\r?\n))"
)
_IMPORT_ALL_SYNTAX_RE = re.compile(
    r"(?<![A-Za-z0-9_'!?.])import\s+all(?:\s+|(?=«))([^\s;]+)"
)


def _resolve_script(root: Path, rel: str) -> Path:
    candidate = root / rel
    return candidate if candidate.is_file() else ROOT / rel


def _lean_run_cmd(root: Path, tool: Path, args: Sequence[str], *, no_lake: bool) -> list[str]:
    if no_lake:
        return ["lean", "--run", str(tool), *args]
    return ["lake", "env", "lean", "--run", str(tool), *args]


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _sha256_str(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _default_artifacts_path(snapshot_path: Path) -> Path:
    return snapshot_path.with_suffix(".artifacts.json")


def _module_artifact_paths(lib_dir: Path, mod: str) -> dict[str, Path]:
    base = lib_dir / Path(*mod.split("."))
    return {
        "olean": Path(f"{base}.olean"),
        "olean_server": Path(f"{base}.olean.server"),
        "olean_private": Path(f"{base}.olean.private"),
        "ir": Path(f"{base}.ir"),
        "ir_sig": Path(f"{base}.ir.sig"),
    }


def snapshot_base_artifacts(
    lib_dir: Path,
    modules: Sequence[str],
) -> tuple[dict[str, dict[str, str | None]], str | None]:
    """Verify split `module` base artifacts exist and record SHA-256 digests of exported outputs."""
    records: dict[str, dict[str, str | None]] = {}
    for mod in modules:
        paths = _module_artifact_paths(lib_dir, mod)
        if not paths["olean"].is_file():
            return {}, f"missing base .olean for {mod} at {paths['olean']}"
        if not paths["olean_private"].is_file():
            return {}, f"missing base .olean.private (non-module build) for {mod} at {paths['olean_private']}"
        try:
            records[mod] = {
                "olean_sha256": _sha256_file(paths["olean"]),
                "ir_sha256": _sha256_file(paths["ir"]) if paths["ir"].is_file() else None,
                "ir_sig_sha256": (
                    _sha256_file(paths["ir_sig"]) if paths["ir_sig"].is_file() else None
                ),
            }
        except OSError as exc:
            return {}, f"cannot hash base artifacts for {mod}: {exc}"
    return records, None


def verify_exported_artifacts(
    lib_dir: Path,
    modules: Sequence[str],
    before_payload: Any,
) -> str | None:
    """Verify post-build exported `.olean`, `.ir`, and `.ir.sig` are bit-for-bit identical."""
    if not isinstance(before_payload, dict) or before_payload.get("schema") != 5:
        return "invalid or unsupported pre-build artifact digest schema"
    before_mods = before_payload.get("modules")
    if not isinstance(before_mods, dict):
        return "missing modules map in pre-build artifact digest file"
    if set(before_mods.keys()) != set(modules):
        return "pre-build artifact digest module list does not match certified module list"

    for mod in modules:
        prev = before_mods.get(mod)
        if not isinstance(prev, dict) or not isinstance(prev.get("olean_sha256"), str):
            return f"malformed pre-build artifact record for {mod}"
        paths = _module_artifact_paths(lib_dir, mod)
        if not paths["olean"].is_file():
            return f"missing post-build .olean for {mod}"
        if not paths["olean_private"].is_file():
            return f"missing post-build .olean.private (non-module build) for {mod}"
        try:
            after_olean = _sha256_file(paths["olean"])
            after_ir = _sha256_file(paths["ir"]) if paths["ir"].is_file() else None
            after_ir_sig = _sha256_file(paths["ir_sig"]) if paths["ir_sig"].is_file() else None
        except OSError as exc:
            return f"cannot hash post-build artifacts for {mod}: {exc}"
        if after_olean != prev["olean_sha256"]:
            return (
                f"exported .olean changed for {mod} "
                f"({prev['olean_sha256'][:12]} -> {after_olean[:12]})"
            )
        if after_ir != prev.get("ir_sha256"):
            return f"compiled .ir changed for {mod}"
        if after_ir_sig != prev.get("ir_sig_sha256"):
            return f"compiled .ir.sig changed for {mod}"
    return None


def _hash_private_surface_record(rec: Any) -> dict[str, Any] | None:
    """Compress serialized kernel expressions in one module's private snapshot with SHA-256."""
    if not isinstance(rec, dict):
        return None
    for key in (
        "imports",
        "extraConstNames",
        "nonThmConstants",
        "referencedThmTypes",
        "privateThmSignatures",
        "privateThmFull",
        "publicDocStrings",
        "privateDocStrings",
        "nonMetaPrivateExts",
        "dispatchingExts",
    ):
        if key not in rec:
            return None
    if (
        not isinstance(rec["imports"], list)
        or not isinstance(rec["extraConstNames"], list)
        or not isinstance(rec["dispatchingExts"], list)
    ):
        return None
    if not isinstance(rec["nonMetaPrivateExts"], dict):
        return None
    hashed: dict[str, Any] = {
        "imports": rec["imports"],
        "extraConstNames": rec["extraConstNames"],
        "nonMetaPrivateExts": rec["nonMetaPrivateExts"],
        "dispatchingExts": rec["dispatchingExts"],
    }
    for map_key in (
        "nonThmConstants",
        "referencedThmTypes",
        "privateThmSignatures",
        "privateThmFull",
        "publicDocStrings",
        "privateDocStrings",
    ):
        raw_map = rec[map_key]
        if not isinstance(raw_map, dict):
            return None
        out_map: dict[str, str] = {}
        for k, v in raw_map.items():
            if not isinstance(k, str) or not isinstance(v, str):
                return None
            out_map[k] = _sha256_str(v)
        hashed[map_key] = out_map
    return hashed


def _run_snapshot_private_batch(
    root: Path,
    audit_tool: Path,
    modules: Sequence[str],
    *,
    lib_dir: Path,
    no_lake: bool = False,
) -> tuple[dict[str, dict[str, Any]], str | None, bool]:
    """Run one `FastlaneAudit.lean snapshot-private` subprocess; returns `(result, err, name_clash)`."""
    cmd = _lean_run_cmd(
        root,
        audit_tool,
        ["snapshot-private", "--lib-dir", str(lib_dir)],
        no_lake=no_lake,
    )
    try:
        proc = subprocess.run(
            cmd,
            cwd=root,
            input="\n".join(modules) + "\n",
            capture_output=True,
            text=True,
        )
    except OSError as exc:
        return {}, f"FastlaneAudit snapshot-private invocation failed: {exc}", False
    if proc.returncode != 0:
        err_text = (proc.stderr or proc.stdout).strip()
        tail = err_text.splitlines()[-1:] or [f"exit {proc.returncode}"]
        return {}, f"FastlaneAudit snapshot-private failed: {tail[0]}", (
            "environment already contains" in err_text
        )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        return {}, "FastlaneAudit snapshot-private produced no output", False
    try:
        payload = json.loads(lines[-1])
    except ValueError as exc:
        return {}, f"FastlaneAudit snapshot-private returned invalid JSON: {exc}", False
    if not isinstance(payload, dict) or not isinstance(payload.get("ok"), bool):
        return {}, "FastlaneAudit snapshot-private returned malformed payload", False
    if not payload["ok"]:
        return {}, str(payload.get("reason") or "snapshot-private failed"), False
    raw_mods = payload.get("modules")
    if not isinstance(raw_mods, dict) or set(raw_mods.keys()) != set(modules):
        return {}, "snapshot-private module set mismatch", False

    result: dict[str, dict[str, Any]] = {}
    for mod in modules:
        rec = _hash_private_surface_record(raw_mods.get(mod))
        if rec is None:
            return {}, f"malformed snapshot-private record for {mod}", False
        result[mod] = rec
    return result, None, False


def snapshot_private_surface_with_lean(
    root: Path,
    modules: Sequence[str],
    *,
    lib_dir: Path,
    no_lake: bool = False,
) -> tuple[dict[str, dict[str, Any]], str | None]:
    """Run `FastlaneAudit.lean snapshot-private` and return hashed classic-client surface records.

    Tries one combined `importModules` call first (reusing shared transitive imports); if two
    independent modules declare colliding names (`environment already contains`), falls back cleanly
    to per-module subprocesses.
    """
    audit_tool = _resolve_script(root, "scripts/FastlaneAudit.lean")
    if not audit_tool.is_file():
        return {}, f"missing Lean private-surface auditor at {audit_tool}"

    result, err, name_clash = _run_snapshot_private_batch(
        root, audit_tool, modules, lib_dir=lib_dir, no_lake=no_lake
    )
    if err is None or not name_clash or len(modules) <= 1:
        return result, err

    combined: dict[str, dict[str, Any]] = {}
    for mod in modules:
        one_res, one_err, _ = _run_snapshot_private_batch(
            root, audit_tool, [mod], lib_dir=lib_dir, no_lake=no_lake
        )
        if one_err is not None:
            return {}, one_err
        combined.update(one_res)
    return combined, None


def compare_private_surfaces(
    modules: Sequence[str],
    before_private: Any,
    after_private: dict[str, dict[str, Any]],
) -> tuple[str | None, bool]:
    """Verify `.olean.private` surfaces observable by classic non-`module` clients are unchanged.

    Returns `(mismatch_reason, private_thm_sigs_changed)`.
    """
    if not isinstance(before_private, dict) or set(before_private.keys()) != set(modules):
        return "missing or mismatched pre-build private surface snapshot", False
    private_thm_sigs_changed = False
    for mod in modules:
        prev = before_private.get(mod)
        curr = after_private.get(mod)
        if not isinstance(prev, dict) or not isinstance(curr, dict):
            return f"malformed private surface record for {mod}", False
        if prev.get("imports") != curr.get("imports"):
            return f"private .olean imports changed for {mod}", False
        if prev.get("extraConstNames") != curr.get("extraConstNames"):
            return f"private .olean extraConstNames changed for {mod}", False
        if prev.get("nonThmConstants") != curr.get("nonThmConstants"):
            return f"non-theorem constant in .olean.private changed for {mod}", False
        if prev.get("referencedThmTypes") != curr.get("referencedThmTypes"):
            return (
                f"theorem type referenced by non-theorem definition in .olean.private changed "
                f"for {mod}"
            ), False
        if prev.get("nonMetaPrivateExts") != curr.get("nonMetaPrivateExts"):
            return f"non-metadata private EnvExtension in .olean.private changed for {mod}", False
        prev_disp_exts = prev.get("dispatchingExts")
        curr_disp_exts = curr.get("dispatchingExts")
        if not isinstance(prev_disp_exts, list) or not isinstance(curr_disp_exts, list):
            return f"malformed dispatchingExts list for {mod}", False
        if prev_disp_exts != curr_disp_exts:
            return f"dispatching EnvExtension set in .olean.private changed for {mod}", False
        if prev_disp_exts or curr_disp_exts:
            # Module has at least one EnvExtension outside the closed non-dispatching allowlist
            # (covering `simpExtension`, `grindExt`, `instanceExtension`, `defeqAttr`, `symmExt`,
            # `reflExt`, `extExtension`, `congrExtension`, uniform-export `SimpleScopedEnvExtension`s,
            # fixed-size summary `PersistentEnvExtension`s, and any custom/unknown extension).
            # Require every private `.thmInfo` (names, types, and proof terms) to be 100% invariant
            # so no extension target can be re-typed, `rfl`-swapped, deleted, or shadowed.
            if prev.get("privateThmFull") != curr.get("privateThmFull"):
                sample = ", ".join(prev_disp_exts[:3])
                return (
                    f"private theorem changed in module with dispatching EnvExtension(s) "
                    f"({sample}) for {mod}"
                ), False
        if prev.get("publicDocStrings") != curr.get("publicDocStrings"):
            return (
                f"resolved docstring on public/non-private declaration changed for {mod}"
            ), False
        prev_priv_docs = prev.get("privateDocStrings")
        curr_priv_docs = curr.get("privateDocStrings")
        if not isinstance(prev_priv_docs, dict) or not isinstance(curr_priv_docs, dict):
            return f"malformed privateDocStrings map for {mod}", False
        for name, prev_doc_hash in prev_priv_docs.items():
            if curr_priv_docs.get(name) != prev_doc_hash:
                return (
                    f"resolved docstring on pre-existing private declaration changed or removed "
                    f"({name}) for {mod}"
                ), False
        prev_priv_sigs = prev.get("privateThmSignatures")
        curr_priv_sigs = curr.get("privateThmSignatures")
        if not isinstance(prev_priv_sigs, dict) or not isinstance(curr_priv_sigs, dict):
            return f"malformed privateThmSignatures map for {mod}", False
        # Even in extension-free modules, preserve every pre-existing private theorem's name and
        # kernel signature `(levelParams, type)` so direct `_private.<Mod>.0.<thm>` lookups in
        # classic non-`module` clients cannot break on re-typing or deletion.
        for name, prev_sig_hash in prev_priv_sigs.items():
            if curr_priv_sigs.get(name) != prev_sig_hash:
                return (
                    f"pre-existing private theorem signature changed or removed ({name}) for {mod}"
                ), False
        if prev_priv_sigs != curr_priv_sigs:
            private_thm_sigs_changed = True
    return None, private_thm_sigs_changed


def _header_batch_key(source_bytes: bytes) -> str:
    """Cheap grouping key on leading `module`/`import` lines so each `FastlaneAudit` subprocess
    loads at most one distinct imported `Environment` (bounding mmap memory across multi-file PRs)."""
    lines: list[str] = []
    for raw_ln in source_bytes.decode("utf-8", errors="replace").splitlines():
        s = raw_ln.strip()
        if not s or s.startswith("--"):
            continue
        if s.startswith(("module", "prelude", "import ", "public import ", "meta import ", "public meta import ")):
            lines.append(" ".join(s.split()))
        elif lines:
            break
    return "\n".join(lines)


def audit_lean_sources_with_lean(
    root: Path,
    items: Sequence[tuple[str, bytes, bytes]],
    *,
    lib_dir: Path,
    no_lake: bool = False,
) -> tuple[bool, str, bool]:
    """Run `scripts/FastlaneAudit.lean audit-source` over `(module, base_bytes, head_bytes)` items.

    Returns `(ok, reason, has_private_changes)`. Groups items by import header so identical headers
    share one `Elab.processHeader` call while distinct headers run in separate Lean subprocesses
    (reclaiming mmap'd `.olean` regions between headers). Fails closed on any error.
    """
    audit_tool = _resolve_script(root, "scripts/FastlaneAudit.lean")
    if not audit_tool.is_file():
        return False, f"missing Lean AST auditor at {audit_tool}", False

    groups: dict[str, list[tuple[str, bytes, bytes]]] = {}
    for item in items:
        groups.setdefault(_header_batch_key(item[1]), []).append(item)

    any_priv = False
    for batch in groups.values():
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-src-") as tmpdir:
            tmp = Path(tmpdir)
            spec: list[dict[str, str]] = []
            for idx, (mod, before_bytes, after_bytes) in enumerate(batch):
                bf = tmp / f"{idx:03d}_base.lean"
                hf = tmp / f"{idx:03d}_head.lean"
                bf.write_bytes(before_bytes)
                hf.write_bytes(after_bytes)
                spec.append({"module": mod, "baseFile": str(bf), "headFile": str(hf)})
            spec_path = tmp / "spec.json"
            spec_path.write_text(json.dumps(spec), encoding="utf-8")

            cmd = _lean_run_cmd(
                root,
                audit_tool,
                ["audit-source", "--lib-dir", str(lib_dir), str(spec_path)],
                no_lake=no_lake,
            )
            try:
                proc = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
            except OSError as exc:
                return False, f"FastlaneAudit audit-source invocation failed: {exc}", False
            if proc.returncode != 0:
                tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
                return False, f"FastlaneAudit audit-source failed: {tail[0]}", False
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            if not lines:
                return False, "FastlaneAudit audit-source produced no output", False
            try:
                payload = json.loads(lines[-1])
            except ValueError as exc:
                return False, f"FastlaneAudit audit-source returned invalid JSON: {exc}", False
            if not isinstance(payload, dict) or not isinstance(payload.get("ok"), bool):
                return False, "FastlaneAudit audit-source returned malformed payload", False
            if not payload["ok"]:
                reason = str(payload.get("reason") or "AST allowlist rejected source diff")
                return False, reason, False
            if bool(payload.get("hasPrivateChanges", False)):
                any_priv = True
    return True, "", any_priv


def check_import_all_with_lean(
    root: Path,
    modules: Sequence[str],
    candidate_files: Sequence[Path],
    *,
    no_lake: bool = False,
) -> tuple[list[tuple[str, str]], str | None]:
    """Parse candidate Lean headers with `Lean.Parser.parseHeader` via `FastlaneAudit.lean`."""
    if not modules or not candidate_files:
        return [], None
    audit_tool = _resolve_script(root, "scripts/FastlaneAudit.lean")
    if not audit_tool.is_file():
        return [], f"missing Lean header auditor at {audit_tool}"

    with tempfile.TemporaryDirectory(prefix="sig-fastlane-hdr-") as tmpdir:
        spec_path = Path(tmpdir) / "hdr_spec.json"
        spec_path.write_text(
            json.dumps({
                "targets": list(modules),
                "files": [str(p) for p in candidate_files],
            }),
            encoding="utf-8",
        )
        cmd = _lean_run_cmd(root, audit_tool, ["check-import-all", str(spec_path)], no_lake=no_lake)
        try:
            proc = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
        except OSError as exc:
            return [], f"FastlaneAudit check-import-all invocation failed: {exc}"
        if proc.returncode != 0:
            tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
            return [], f"FastlaneAudit check-import-all failed: {tail[0]}"
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        if not lines:
            return [], "FastlaneAudit check-import-all produced no output"
        try:
            payload = json.loads(lines[-1])
        except ValueError as exc:
            return [], f"FastlaneAudit check-import-all returned invalid JSON: {exc}"
        if not isinstance(payload, dict) or not isinstance(payload.get("ok"), bool):
            return [], "FastlaneAudit check-import-all returned malformed payload"
        if not payload["ok"]:
            return [], str(payload.get("reason") or "header parse error while checking 'import all'")
        hits: list[tuple[str, str]] = []
        for entry in payload.get("hits") or []:
            if isinstance(entry, dict) and isinstance(entry.get("file"), str) and isinstance(entry.get("module"), str):
                fp = Path(entry["file"])
                try:
                    rel = fp.relative_to(root).as_posix()
                except ValueError:
                    rel = fp.as_posix()
                hits.append((rel, entry["module"]))
        hits.sort()
        return hits, None


def audit_module_axioms_with_lean(
    root: Path,
    modules: Sequence[str],
    *,
    lib_dir: Path,
    no_lake: bool = False,
) -> tuple[bool, str, dict[str, Any]]:
    """Run `scripts/FastlaneAudit.lean audit-axioms` across all `fullData.constants` of `modules`."""
    audit_tool = _resolve_script(root, "scripts/FastlaneAudit.lean")
    if not audit_tool.is_file():
        return False, f"missing Lean axiom auditor at {audit_tool}", {}

    cmd = _lean_run_cmd(
        root,
        audit_tool,
        ["audit-axioms", "--lib-dir", str(lib_dir)],
        no_lake=no_lake,
    )
    try:
        proc = subprocess.run(
            cmd,
            cwd=root,
            input="\n".join(modules) + "\n",
            capture_output=True,
            text=True,
        )
    except OSError as exc:
        return False, f"FastlaneAudit audit-axioms invocation failed: {exc}", {}
    if proc.returncode != 0:
        tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
        return False, f"FastlaneAudit audit-axioms failed: {tail[0]}", {}
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        return False, "FastlaneAudit audit-axioms produced no output", {}
    try:
        payload = json.loads(lines[-1])
    except ValueError as exc:
        return False, f"FastlaneAudit audit-axioms returned invalid JSON: {exc}", {}
    if not isinstance(payload, dict) or not isinstance(payload.get("ok"), bool):
        return False, "FastlaneAudit audit-axioms returned malformed payload", {}
    if not payload["ok"]:
        issues = payload.get("issues") or []
        sample = ""
        if isinstance(issues, list) and issues:
            first = issues[0]
            if isinstance(first, dict):
                sample = f" ({first.get('name')} uses {first.get('axioms')})"
        reason = str(payload.get("reason") or "whole-module axiom audit failed") + sample
        return False, reason, payload
    return True, "", payload


def _scan_import_all_candidates(
    root: Path, modules: Sequence[str]
) -> tuple[list[tuple[str, str]], list[Path], str | None]:
    """Scan repo Lean sources for `import all <mod>` and return `(regex_hits, prefiltered_paths, error)`."""
    target_set = set(modules)
    if not target_set:
        return [], [], None

    candidate_paths: list[Path] = []
    for rel_file in IMPORT_ALL_SCAN_FILES:
        p = root / rel_file
        if p.is_file():
            candidate_paths.append(p)
    for rel_dir in IMPORT_ALL_SCAN_DIRS:
        d = root / rel_dir
        if not d.is_dir():
            continue
        try:
            candidate_paths.extend(sorted(d.rglob("*.lean")))
        except OSError as exc:
            return [], [], f"failed to scan {rel_dir}/ for 'import all' clients: {exc}"

    hits: list[tuple[str, str]] = []
    prefiltered: list[Path] = []
    for p in candidate_paths:
        rel = p.relative_to(root).as_posix()
        try:
            raw = p.read_bytes()
        except OSError as exc:
            return [], [], f"cannot read {rel} while checking 'import all' clients: {exc}"
        if not _IMPORT_ALL_BYTE_PREFILTER_RE.search(raw):
            continue
        prefiltered.append(p)
        text = raw.decode("utf-8", errors="replace")
        try:
            _, syntax = lean_source.masks(text)
        except ValueError as exc:
            return [], [], f"cannot mask {rel} while checking 'import all' clients: {exc}"
        for m in _IMPORT_ALL_SYNTAX_RE.finditer(syntax):
            imported = m.group(1).replace("«", "").replace("»", "")
            if imported in target_set:
                hits.append((rel, imported))
    hits.sort()
    return hits, prefiltered, None


def find_import_all_clients(
    root: Path, modules: Sequence[str]
) -> tuple[list[tuple[str, str]], str | None]:
    """Scan repo Lean sources for `import all <mod>` targeting any module in `modules`.

    Returns `(hits, error)` where `hits` is a sorted list of `(rel_path, target_module)` pairs and
    `error` is non-None on any I/O or comment-masking failure (fail closed).
    """
    hits, _, err = _scan_import_all_candidates(root, modules)
    return hits, err


def _git_output(root: Path, *args: str) -> bytes:
    proc = subprocess.run(
        ["git", *args],
        cwd=root,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def discover_eligible_files(
    root: Path,
    base: str,
    *,
    max_modules: int = MAX_FASTLANE_MODULES,
) -> tuple[list[str], list[str], str | None]:
    """Return `(rel_paths, modules, reject_reason)` for `git diff BASE HEAD`."""
    try:
        raw = _git_output(root, "diff", "--name-status", "--no-renames", "-z", base, "HEAD", "--")
    except (OSError, subprocess.CalledProcessError) as exc:
        return [], [], f"git diff failed against {base!r}: {exc}"

    parts = [os.fsdecode(tok) for tok in raw.split(b"\0") if tok]
    if not parts:
        return [], [], "no changed files relative to base"
    if len(parts) % 2 != 0:
        return [], [], "unexpected git diff --name-status output"

    rel_paths: list[str] = []
    modules: list[str] = []
    for idx in range(0, len(parts), 2):
        status, rel = parts[idx], parts[idx + 1]
        if status != "M":
            return [], [], f"non-modification change {status} {rel!r} requires full build"
        if not rel.startswith("CslibFrontier/") or not rel.endswith(".lean"):
            return [], [], f"changed path outside CslibFrontier/**/*.lean ({rel!r}) requires full build"
        mod = rel.removesuffix(".lean").replace("/", ".")
        try:
            csu.validate_module_name(mod, strict=True)
        except csu.CertifierError as exc:
            return [], [], f"invalid module name for {rel!r}: {exc}"
        rel_paths.append(rel)
        modules.append(mod)

    if len(modules) > max_modules:
        return [], [], f"{len(modules)} changed modules exceed fast-lane cap ({max_modules})"
    return rel_paths, modules, None


def _write_github_output(path: Path | None, values: dict[str, str]) -> None:
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        for key, val in values.items():
            clean = str(val).replace("\r", " ").replace("\n", " ")
            fh.write(f"{key}={clean}\n")


def _has_mathlib_package(root: Path) -> bool:
    if (root / ".lake/packages/mathlib").is_dir():
        return True
    manifest = root / "lake-manifest.json"
    if manifest.is_file():
        try:
            data = json.loads(manifest.read_text(encoding="utf-8"))
            return any(
                isinstance(pkg, dict) and pkg.get("name") == "mathlib"
                for pkg in data.get("packages", ())
            )
        except (OSError, ValueError):
            return False
    return False


def helper_build_targets(root: Path) -> list[str]:
    """Return CI helper executable targets present in `lakefile.toml` plus `@mathlib/lint-style`."""
    targets: list[str] = []
    lakefile = root / "lakefile.toml"
    if lakefile.is_file():
        try:
            cfg = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            cfg = {}
        exes = {
            exe.get("name")
            for exe in cfg.get("lean_exe", [])
            if isinstance(exe, dict) and isinstance(exe.get("name"), str)
        }
        for name in HELPER_EXES:
            if name in exes:
                targets.append(f"@/{name}")
    if _has_mathlib_package(root):
        targets.append(HELPER_MATHLIB_TARGET)
    return targets


def _find_axiom_set_changes(before: csu.Snapshot, after: csu.Snapshot) -> list[str]:
    """Return human-readable diffs for any shared public decl whose axiom set expanded or shrank."""
    before_ax = {(d.module, d.name): d.axioms for d in before.declarations}
    after_ax = {(d.module, d.name): d.axioms for d in after.declarations}
    diffs: list[str] = []
    for key in sorted(before_ax.keys() & after_ax.keys()):
        if before_ax[key] != after_ax[key]:
            mod, name = key
            diffs.append(f"{mod}.{name}: {list(before_ax[key])} -> {list(after_ax[key])}")
    return diffs


def render_attestation_markdown(
    report: dict,
    modules: Sequence[str],
    *,
    constants_checked: int = 0,
) -> str:
    """Render a concise machine-verified Signature-Lock Attestation for reviewers."""
    counts = report.get("counts") or {}
    decl_count = int(counts.get("after", 0))
    unchanged_count = int(counts.get("unchanged", 0))
    ax_note = (
        f"; **{constants_checked}** full-module constant(s) cleared standard axiom ceiling"
        if constants_checked > 0
        else ""
    )
    lines = [
        "### Signature-Lock Attestation (`SigSnapshot` CI Refactor Fast-Lane)",
        "",
        f"**Status:** **CERTIFIED** (`0` exported `.olean`/`.ir`/`.ir.sig`, `.olean.private` "
        f"classic-client, public signature, exposed body, export alias, module-attribute, or axiom "
        f"deltas across **{len(modules)}** module(s), **{unchanged_count}/{decl_count}** unchanged "
        f"public declaration(s); exact axiom match{ax_note}).",
        "",
        "- **Lean-native AST & `import all` pre-build gate:** `scripts/FastlaneAudit.lean "
        "audit-source` and `check-import-all` parsed base/head `module` files and candidate headers "
        "using `Lean.Parser.parseHeader`, `Lean.Elab.processHeader`, and "
        "`Lean.Parser.parseCommand`, confirming zero `import all` clients, zero `Elab.async` "
        "directives, and confining all edits to existing `theorem`/`lemma` proof bodies (exact "
        "header/modifier/binder/type AST preservation, zero `@[...]`/`run_tac`/`by_elab`) and "
        "attribute-free `private theorem`/`private lemma` helpers.",
        "- **Kernel & classic-client post-build gate:** verified bit-for-bit SHA-256 identity of "
        "exported `.olean`/`.ir`/`.ir.sig`, `.olean.private` classic-client surface invariance "
        "(all non-`thm` constants, transitively referenced theorem types, non-metadata private "
        "`EnvExtension`s, full `privateThmFull` freeze whenever any extension outside the closed "
        "non-dispatching allowlist is present, resolved docstring invariance across all "
        "public/non-private and pre-existing private declarations, and pre-existing "
        "`privateThmSignatures` preservation in extension-free modules via "
        "`scripts/FastlaneAudit.lean snapshot-private`; metaprograms "
        "inspecting raw private proof terms or exact private-declaration counts remain covered by "
        "`merge_group`), `scripts/check_sig_unchanged.py --strict-axioms` plus exact axiom-set "
        "equality, and `scripts/FastlaneAudit.lean audit-axioms` across all `fullData.constants`.",
        "- **CI scope:** PR build skipped redundant downstream client recompilation (and runs "
        "`parallel_defs.py --theorems` whenever private helpers, `where` clauses, or `let rec` "
        "theorems changed); `merge_group` still runs the full `lake build --wfail --iofail "
        "--fail-fast` validation before landing.",
        "",
        "Certified modules:",
    ]
    for mod in modules[:20]:
        lines.append(f"- `{mod}`")
    if len(modules) > 20:
        lines.append(f"- … (+{len(modules) - 20} more)")
    lines.append("")
    return "\n".join(lines)


def cmd_prepare(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir if args.lib_dir is not None else root / ".lake/build/lib/lean").resolve()
    artifacts_out = (
        args.artifacts_out
        if args.artifacts_out is not None
        else _default_artifacts_path(args.snapshot_out)
    )

    def _reject(reason: str) -> int:
        print(f"SigSnapshot fast-lane skipped (full build will run): {reason}", flush=True)
        _write_github_output(
            args.github_output,
            {"eligible": "false", "has_private_changes": "false", "reason": reason},
        )
        return 0

    rel_paths, modules, reason = discover_eligible_files(
        root, args.base, max_modules=args.max_modules
    )
    if reason is not None:
        return _reject(reason)

    # Check for any `import all` client (Layer 1 regex scan + Layer 2 Lean `parseHeader`).
    import_all_hits, prefiltered, scan_err = _scan_import_all_candidates(root, modules)
    if scan_err is not None:
        return _reject(scan_err)
    if import_all_hits:
        sample = ", ".join(f"{src} -> {mod}" for src, mod in import_all_hits[:3])
        return _reject(
            f"changed module(s) imported via 'import all' ({len(import_all_hits)} edge(s): {sample})"
        )
    if prefiltered:
        lean_hits, lean_hdr_err = check_import_all_with_lean(
            root, modules, prefiltered, no_lake=args.no_lake
        )
        if lean_hdr_err is not None:
            return _reject(lean_hdr_err)
        if lean_hits:
            sample = ", ".join(f"{src} -> {mod}" for src, mod in lean_hits[:3])
            return _reject(
                f"changed module(s) imported via 'import all' ({len(lean_hits)} edge(s): {sample})"
            )

    source_items: list[tuple[str, bytes, bytes]] = []
    for rel, mod in zip(rel_paths, modules):
        try:
            before_bytes = _git_output(root, "show", f"{args.base}:{rel}")
            head_bytes = _git_output(root, "show", f"HEAD:{rel}")
            work_bytes = (root / rel).read_bytes()
        except (OSError, subprocess.CalledProcessError) as exc:
            return _reject(f"cannot read base/head source for {rel}: {exc}")
        if work_bytes != head_bytes:
            return _reject(f"uncommitted working-tree edits in {rel} diverge from HEAD")
        source_items.append((mod, before_bytes, head_bytes))

    base_artifacts, art_err = snapshot_base_artifacts(lib_dir, modules)
    if art_err is not None:
        return _reject(art_err)

    ast_ok, ast_reason, has_priv = audit_lean_sources_with_lean(
        root, source_items, lib_dir=lib_dir, no_lake=args.no_lake
    )
    if not ast_ok:
        return _reject(ast_reason)

    before_private, priv_err = snapshot_private_surface_with_lean(
        root, modules, lib_dir=lib_dir, no_lake=args.no_lake
    )
    if priv_err is not None:
        return _reject(f"base private surface snapshot failed: {priv_err}")

    csu_script = _resolve_script(root, "scripts/check_sig_unchanged.py")
    snap_cmd = [
        sys.executable, "-B", str(csu_script),
        "--root", str(root),
        "--snapshot-out", str(args.snapshot_out),
        "--lib-dir", str(lib_dir),
        "--no-build-check",
        "--modules", *modules,
    ]
    if args.no_lake:
        snap_cmd.append("--no-lake")
    try:
        proc = subprocess.run(snap_cmd, cwd=root, capture_output=True, text=True)
    except OSError as exc:
        return _reject(f"base SigSnapshot invocation failed: {exc}")
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
        return _reject(f"base SigSnapshot capture failed: {err[0]}")

    try:
        artifacts_out.parent.mkdir(parents=True, exist_ok=True)
        artifacts_out.write_text(
            json.dumps(
                {"schema": 5, "modules": base_artifacts, "private_surface": before_private},
                indent=2,
                sort_keys=True,
            ) + "\n",
            encoding="utf-8",
        )
        args.modules_file.parent.mkdir(parents=True, exist_ok=True)
        args.modules_file.write_text("\n".join(modules) + "\n", encoding="utf-8")
    except OSError as exc:
        return _reject(f"cannot write fast-lane state files: {exc}")

    print(
        f"SigSnapshot fast-lane eligible: {len(modules)} module(s) snapshotted to {args.snapshot_out}",
        flush=True,
    )
    _write_github_output(
        args.github_output,
        {
            "eligible": "true",
            "module_count": str(len(modules)),
            "has_private_changes": "true" if has_priv else "false",
        },
    )
    return 0


def _read_modules_file(path: Path) -> list[str]:
    mods = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    return [csu.validate_module_name(m, strict=True) for m in mods]


def cmd_build(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    modules = _read_modules_file(args.modules_file)
    if not modules:
        print("SigSnapshot fast-lane build: empty modules file", file=sys.stderr)
        return 2
    targets = [*modules, *helper_build_targets(root)]
    cmd = ["lake", "build", "--wfail", "--iofail", *targets]
    print(f"SigSnapshot fast-lane build: {' '.join(cmd)}", flush=True)
    return subprocess.run(cmd, cwd=root).returncode


def cmd_certify(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir if args.lib_dir is not None else root / ".lake/build/lib/lean").resolve()
    before_artifacts_path = (
        args.before_artifacts
        if args.before_artifacts is not None
        else _default_artifacts_path(args.before_snapshot)
    )

    def _fallback(reason: str) -> int:
        print(
            f"SigSnapshot fast-lane fell back to full lake build: {reason}",
            flush=True,
        )
        _write_github_output(
            args.github_output,
            {"certified": "false", "has_private_changes": "false", "reason": reason},
        )
        return 0

    try:
        modules = _read_modules_file(args.modules_file)
    except (OSError, csu.CertifierError) as exc:
        return _fallback(f"invalid modules file: {exc}")
    if not modules or not args.before_snapshot.is_file() or not before_artifacts_path.is_file():
        return _fallback("missing modules list, pre-build snapshot, or pre-build artifact digests")

    try:
        before_artifacts = json.loads(before_artifacts_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return _fallback(f"cannot load pre-build artifact digests: {exc}")

    # Gate 1a: bit-for-bit exported `.olean`, `.ir`, and `.ir.sig` identity.
    art_mismatch = verify_exported_artifacts(lib_dir, modules, before_artifacts)
    if art_mismatch is not None:
        return _fallback(art_mismatch)

    # Gate 1b: `.olean.private` classic-client surface invariance (`nonThmConstants`,
    # `referencedThmTypes`, `nonMetaPrivateExts`, plus `privateThmSignatures` diff for `let rec`).
    after_private, priv_err = snapshot_private_surface_with_lean(
        root, modules, lib_dir=lib_dir, no_lake=args.no_lake
    )
    if priv_err is not None:
        return _fallback(f"post-build private surface snapshot failed: {priv_err}")
    priv_mismatch, priv_thm_sigs_changed = compare_private_surfaces(
        modules, before_artifacts.get("private_surface"), after_private
    )
    if priv_mismatch is not None:
        return _fallback(priv_mismatch)

    # Gate 2: `SigSnapshot` canonical public surface + exact axiom-set equality.
    try:
        before_snap = csu.load_snapshot_file(args.before_snapshot)
    except (OSError, csu.CertifierError, ValueError) as exc:
        return _fallback(f"cannot load pre-build snapshot: {exc}")

    csu_script = _resolve_script(root, "scripts/check_sig_unchanged.py")
    with tempfile.TemporaryDirectory(prefix="sig-fastlane-after-") as tmpdir:
        after_snap_path = Path(tmpdir) / "sig-after.json"
        snap_cmd = [
            sys.executable, "-B", str(csu_script),
            "--root", str(root),
            "--snapshot-out", str(after_snap_path),
            "--lib-dir", str(lib_dir),
            "--no-build-check",
            "--modules", *modules,
        ]
        if args.no_lake:
            snap_cmd.append("--no-lake")
        try:
            proc = subprocess.run(snap_cmd, cwd=root, capture_output=True, text=True)
        except OSError as exc:
            return _fallback(f"post-build SigSnapshot invocation failed: {exc}")
        if proc.returncode != 0:
            tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
            return _fallback(f"post-build SigSnapshot capture failed: {tail[0]}")
        try:
            after_snap = csu.load_snapshot_file(after_snap_path)
            report = csu.compare_snapshots(
                before_snap,
                after_snap,
                strict_axioms=True,
                build_check="skipped (--no-build-check)",
            )
        except (OSError, csu.CertifierError, ValueError) as exc:
            return _fallback(f"SigSnapshot comparison failed: {exc}")

    report_dict = report.to_dict()
    if not report.certified:
        counts = report_dict.get("counts") or {}
        nonzero = [
            f"{k}={v}"
            for k, v in counts.items()
            if k not in ("before", "after", "unchanged", "added_allowed",
                         "added_exports_allowed", "added_module_attrs_allowed")
            and isinstance(v, int) and v > 0
        ]
        detail = ", ".join(nonzero) if nonzero else "public surface changed"
        return _fallback(f"SigSnapshot did not certify unchanged public surface: {detail}")

    # Exact axiom-set check: reject axiom reduction too so exact `#guard_msgs in #print axioms`
    # tests in `CslibFrontierTests/` are never bypassed on PR CI and surprised in `merge_group`.
    axiom_diffs = _find_axiom_set_changes(before_snap, after_snap)
    if axiom_diffs:
        return _fallback(
            f"exact axiom set changed ({len(axiom_diffs)} decl(s): {'; '.join(axiom_diffs[:3])})"
        )

    # Gate 3: whole-module `fullData.constants` non-standard axiom check (exact parity with
    # `CslibFrontierTests/Axioms.lean` on unreachable `private` helpers and `native_decide`).
    ax_ok, ax_reason, ax_payload = audit_module_axioms_with_lean(
        root, modules, lib_dir=lib_dir, no_lake=args.no_lake
    )
    if not ax_ok:
        return _fallback(f"whole-module private axiom audit failed: {ax_reason}")

    constants_checked = int(ax_payload.get("constantsChecked", 0))
    attestation = render_attestation_markdown(
        report_dict, modules, constants_checked=constants_checked
    )
    try:
        if args.summary_file is not None:
            args.summary_file.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_file.open("a", encoding="utf-8") as fh:
                fh.write(attestation + "\n")
        step_summary = args.step_summary
        if step_summary is None and os.environ.get("GITHUB_STEP_SUMMARY"):
            step_summary = Path(os.environ["GITHUB_STEP_SUMMARY"])
        if step_summary is not None:
            step_summary.parent.mkdir(parents=True, exist_ok=True)
            with step_summary.open("a", encoding="utf-8") as fh:
                fh.write(attestation + "\n")
    except OSError as exc:
        return _fallback(f"cannot write attestation summary: {exc}")

    print(attestation, flush=True)
    _write_github_output(
        args.github_output,
        {
            "certified": "true",
            "has_private_changes": "true" if priv_thm_sigs_changed else "false",
        },
    )
    return 0


def cmd_lint(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    modules = _read_modules_file(args.modules_file)
    if not modules:
        return 0
    plan = quick_check.Plan(
        base="HEAD",
        targets=modules,
        checks=[],
        lint={mod: [mod] for mod in modules},
    )
    return quick_check.run_lint(root, plan)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare", help="check eligibility and snapshot base .olean signatures")
    p_prep.add_argument("--root", type=Path, default=ROOT)
    p_prep.add_argument("--base", required=True)
    p_prep.add_argument("--lib-dir", type=Path, default=None)
    p_prep.add_argument("--snapshot-out", type=Path, required=True)
    p_prep.add_argument("--artifacts-out", type=Path, default=None)
    p_prep.add_argument("--modules-file", type=Path, required=True)
    p_prep.add_argument("--github-output", type=Path, default=None)
    p_prep.add_argument("--max-modules", type=int, default=MAX_FASTLANE_MODULES)
    p_prep.add_argument("--no-lake", action="store_true")
    p_prep.set_defaults(func=cmd_prepare)

    p_build = sub.add_parser("build", help="compile only the changed modules and lightweight CI tools")
    p_build.add_argument("--root", type=Path, default=ROOT)
    p_build.add_argument("--modules-file", type=Path, required=True)
    p_build.set_defaults(func=cmd_build)

    p_cert = sub.add_parser("certify", help="certify rebuilt .oleans against pre-build snapshot")
    p_cert.add_argument("--root", type=Path, default=ROOT)
    p_cert.add_argument("--before-snapshot", type=Path, required=True)
    p_cert.add_argument("--before-artifacts", type=Path, default=None)
    p_cert.add_argument("--modules-file", type=Path, required=True)
    p_cert.add_argument("--lib-dir", type=Path, default=None)
    p_cert.add_argument("--summary-file", type=Path, default=None)
    p_cert.add_argument("--step-summary", type=Path, default=None)
    p_cert.add_argument("--github-output", type=Path, default=None)
    p_cert.add_argument("--no-lake", action="store_true")
    p_cert.set_defaults(func=cmd_certify)

    p_lint = sub.add_parser("lint", help="run Batteries runLinter directly over certified modules")
    p_lint.add_argument("--root", type=Path, default=ROOT)
    p_lint.add_argument("--modules-file", type=Path, required=True)
    p_lint.set_defaults(func=cmd_lint)

    return ap


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
