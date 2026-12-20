#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and Lean tests for scripts/check_sig_unchanged.py and scripts/SigSnapshot.lean."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sig_unchanged as csu  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check_sig_unchanged.py"
SNAP_TOOL = ROOT / "scripts" / "SigSnapshot.lean"


def _decl(
    name: str,
    *,
    module: str = "CslibFrontier.Demo",
    kind: str = "thm",
    exported_kind: str | None = None,
    reducibility: str | None = None,
    level_params: tuple[str, ...] = (),
    type_pp: str = "True",
    kernel_type: str = "True",
    exposed_body_hash: str | None = None,
    axioms: tuple[str, ...] = (),
    safety: str = "safe",
    is_noncomputable: bool = False,
    is_meta: bool = False,
    ir_phase: str = "runtime",
    is_protected: bool = False,
    is_class: bool = False,
    implemented_by: str = "",
    extern: str = "",
    instance_attrs: tuple[str, ...] = (),
    structure_info: str = "",
) -> csu.DeclSig:
    exp = exported_kind if exported_kind is not None else ("axiom" if kind == "thm" else kind)
    red = reducibility if reducibility is not None else ("semireducible" if kind == "def" else "")
    if exposed_body_hash is None:
        body_hash = "0" * 64 if (kind == "def" and exp == "def") else ""
    else:
        body_hash = exposed_body_hash
    return csu.DeclSig(
        module=module,
        name=name,
        kind=kind,
        exported_kind=exp,
        safety=safety,
        is_noncomputable=is_noncomputable,
        is_meta=is_meta,
        ir_phase=ir_phase,
        reducibility=red,
        is_protected=is_protected,
        is_class=is_class,
        implemented_by=implemented_by,
        extern=extern,
        instance_attrs=instance_attrs,
        structure_info=structure_info,
        level_params=level_params,
        level_count=len(level_params),
        type_pp=type_pp,
        kernel_type=kernel_type,
        exposed_body_hash=body_hash,
        axioms=axioms,
    )


class CompareSnapshotTests(unittest.TestCase):
    def test_identical_snapshots_pass_and_document_scope(self) -> None:
        d = _decl("Cslib.Demo.foo", axioms=("propext",))
        snap = csu.Snapshot(modules=("CslibFrontier.Demo",), declarations=(d,))
        report = csu.compare_snapshots(snap, snap, build_check="checked current")
        self.assertTrue(report.certified)
        self.assertEqual(report.unchanged_count, 1)
        self.assertEqual(report.removed, ())
        self.assertEqual(report.modified, ())
        md = csu.render_markdown(report)
        self.assertIn("PASS", md)
        self.assertIn("1/1 existing unchanged", md)
        self.assertIn("Build freshness:", md)
        self.assertIn("Unchecked surfaces:", md)
        self.assertIn("unexposed `public def` runtime bodies", md)
        self.assertIn("`@[implemented_by]` targets", md)
        self.assertIn("recursive `partial def`s", md)
        self.assertIn("`initialize`/`@[init]`", md)

    def test_modified_kernel_type_markdown_code_spans_and_space_preservation(self) -> None:
        b = _decl(
            "Cslib.Demo.foo",
            type_pp='∀ {α : Type}, |x| = `a` ∧ s = "a  b"',
            kernel_type='(forall {} (sort (succ 0)) (str "a  b"))',
        )
        a = _decl(
            "Cslib.Demo.foo",
            type_pp='∀ (α : Type), |x| = `a` ∧ s = "a b"',
            kernel_type='(forall () (sort (succ 0)) (str "a b"))',
        )
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a,)),
        )
        self.assertFalse(report.certified)
        self.assertEqual(len(report.modified), 1)
        self.assertIn("kernel type changed", report.modified[0].reasons)
        md = csu.render_markdown(report)
        self.assertIn("FAIL", md)
        self.assertIn("before:", md)
        self.assertIn("after:", md)
        self.assertIn("kernel before:", md)
        self.assertIn("kernel after:", md)
        self.assertNotIn("\\|", md)
        self.assertNotIn("\\`", md)
        # Double space in string literal is preserved faithfully in `_diff_pair`.
        self.assertIn('"a  b"', md)
        self.assertIn('"a b"', md)

    def test_long_diff_windows_around_difference(self) -> None:
        prefix = "Nat → " * 50
        b = _decl("Cslib.Demo.long", type_pp=prefix + "Bool", kernel_type=prefix + "Bool")
        a = _decl("Cslib.Demo.long", type_pp=prefix + "Int", kernel_type=prefix + "Int")
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a,)),
        )
        md = csu.render_markdown(report)
        self.assertIn("Bool", md)
        self.assertIn("Int", md)

    def test_removed_declaration_fails(self) -> None:
        b = _decl("Cslib.Demo.gone")
        report = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), ()),
        )
        self.assertFalse(report.certified)
        self.assertEqual([d.name for d in report.removed], ["Cslib.Demo.gone"])

    def test_def_visibility_reducibility_and_exposed_body_checks(self) -> None:
        b = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="def",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="a" * 64,
        )
        a_unexp = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="axiom",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="",
        )
        r1 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_unexp,)),
        )
        self.assertFalse(r1.certified)
        self.assertTrue(any("export visibility" in s for s in r1.modified[0].reasons))

        a_body = _decl(
            "Cslib.Demo.MyAlias",
            kind="def",
            exported_kind="def",
            reducibility="reducible",
            type_pp="Type",
            kernel_type="(sort (succ 0))",
            exposed_body_hash="b" * 64,
        )
        r2 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_body,)),
        )
        self.assertFalse(r2.certified)
        self.assertTrue(any("exposed definition body" in s for s in r2.modified[0].reasons))

        r3 = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_body,)),
            ignore_exposed_bodies=True,
        )
        self.assertTrue(r3.certified)

    def test_metadata_structure_module_attrs_and_header_changes_fail(self) -> None:
        base = _decl(
            "Cslib.Demo.item",
            kind="def",
            exported_kind="axiom",
            reducibility="semireducible",
            safety="safe",
            is_noncomputable=False,
            is_meta=False,
            ir_phase="runtime",
            is_protected=True,
            is_class=False,
            implemented_by="",
            extern="",
            instance_attrs=("global:100",),
            structure_info="",
        )
        cases = [
            ("safety", {"safety": "unsafe"}, "safety changed"),
            ("noncomputable", {"is_noncomputable": True}, "computability changed"),
            ("meta", {"is_meta": True}, "meta phase changed"),
            ("ir_phase", {"ir_phase": "comptime"}, "IR phase changed"),
            ("protected", {"is_protected": False}, "protected visibility changed"),
            ("class", {"is_class": True}, "class attribute changed"),
            ("implemented_by", {"implemented_by": "Bad.fn"}, "implemented_by changed"),
            ("extern", {"extern": 'standard(all,"c_fn")'}, "extern attribute changed"),
            ("instance_drop", {"instance_attrs": ()}, "instance registration changed"),
            ("instance_prio", {"instance_attrs": ("global:2000",)}, "instance registration"),
            ("instance_scope", {"instance_attrs": ("scoped(A):100",)}, "instance registration"),
            ("unexposed_irred", {"reducibility": "irreducible"}, "reducibility changed"),
            (
                "structure_info",
                {"structure_info": "struct(fields=[x:S.x::():];parents=[])"},
                "structure metadata changed",
            ),
        ]
        for label, overrides, expect_sub in cases:
            with self.subTest(case=label):
                after = _decl(
                    "Cslib.Demo.item",
                    kind="def",
                    exported_kind="axiom",
                    reducibility=overrides.get("reducibility", "semireducible"),
                    safety=overrides.get("safety", "safe"),
                    is_noncomputable=overrides.get("is_noncomputable", False),
                    is_meta=overrides.get("is_meta", False),
                    ir_phase=overrides.get("ir_phase", "runtime"),
                    is_protected=overrides.get("is_protected", True),
                    is_class=overrides.get("is_class", False),
                    implemented_by=overrides.get("implemented_by", ""),
                    extern=overrides.get("extern", ""),
                    instance_attrs=overrides.get("instance_attrs", ("global:100",)),
                    structure_info=overrides.get("structure_info", ""),
                )
                rep = csu.compare_snapshots(
                    csu.Snapshot(("CslibFrontier.Demo",), (base,)),
                    csu.Snapshot(("CslibFrontier.Demo",), (after,)),
                )
                self.assertFalse(rep.certified)
                self.assertTrue(
                    any(expect_sub in r for r in rep.modified[0].reasons),
                    rep.modified[0].reasons,
                )

        # Dropping `module` on a declaration-free file is caught via module_header_changes.
        r_hdr = csu.compare_snapshots(
            csu.Snapshot(
                ("CslibFrontier.Empty",), (), module_is_module=(("CslibFrontier.Empty", True),)
            ),
            csu.Snapshot(
                ("CslibFrontier.Empty",), (), module_is_module=(("CslibFrontier.Empty", False),)
            ),
        )
        self.assertFalse(r_hdr.certified)
        self.assertEqual(len(r_hdr.module_header_changes), 1)
        self.assertIn("Module header changes", csu.render_markdown(r_hdr))

        # Dropping an `export` alias or a `ModuleAttr` fails certification.
        t_mod = _decl("Cslib.Demo.t", kind="thm", exported_kind="axiom")
        exp = csu.ExportAlias("CslibFrontier.Demo", "foo", "Cslib.Demo.foo")
        r_exp = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), exports=(exp,)),
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), exports=()),
        )
        self.assertFalse(r_exp.certified)
        self.assertEqual(r_exp.removed_exports, (exp,))
        self.assertIn("Removed `export` aliases", csu.render_markdown(r_exp))

        attr = csu.ModuleAttr("CslibFrontier.Demo", "instance", "Base.inst", "global:100")
        r_attr_rm = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=(attr,)),
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=()),
        )
        self.assertFalse(r_attr_rm.certified)
        self.assertEqual(r_attr_rm.removed_module_attrs, (attr,))
        self.assertIn("Removed module attributes", csu.render_markdown(r_attr_rm))

        r_attr_add_lem = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=()),
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=(attr,)),
            allow_added_lemmas=True,
        )
        self.assertFalse(r_attr_add_lem.certified)
        self.assertEqual(r_attr_add_lem.disallowed_added_module_attrs, (attr,))

        r_attr_add_pub = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=()),
            csu.Snapshot(("CslibFrontier.Demo",), (t_mod,), module_attrs=(attr,)),
            allow_added_public=True,
        )
        self.assertTrue(r_attr_add_pub.certified)
        self.assertEqual(r_attr_add_pub.added_module_attrs_allowed, (attr,))

    def test_added_lemmas_excludes_prop_instances_and_displays_metadata(self) -> None:
        base = _decl("Cslib.Demo.old")
        new_thm = _decl("Cslib.Demo.new_simp", kind="thm", axioms=("propext",))
        new_prop_inst = _decl(
            "Cslib.Demo.instP",
            kind="thm",
            instance_attrs=("global:1000",),
            axioms=(),
        )
        new_def = _decl(
            "Cslib.Demo.new_def",
            kind="def",
            exported_kind="def",
            safety="unsafe",
            is_meta=True,
            implemented_by="Impl.fn",
        )
        bad_thm = _decl("Cslib.Demo.bad_thm", kind="thm", axioms=("sorryAx",))
        s_before = csu.Snapshot(("CslibFrontier.Demo",), (base,))

        r_strict = csu.compare_snapshots(
            s_before, csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm))
        )
        self.assertFalse(r_strict.certified)

        r_lem = csu.compare_snapshots(
            s_before,
            csu.Snapshot(("CslibFrontier.Demo",), (base, new_thm)),
            allow_added_lemmas=True,
        )
        self.assertTrue(r_lem.certified)
        self.assertEqual([d.name for d in r_lem.added_allowed], ["Cslib.Demo.new_simp"])

        # Prop-valued `instance` (`kind == "thm"` with `instance_attrs`) is REJECTED by
        # `--allow-added-lemmas`.
        r_prop_inst = csu.compare_snapshots(
            s_before,
            csu.Snapshot(("CslibFrontier.Demo",), (base, new_prop_inst)),
            allow_added_lemmas=True,
        )
        self.assertFalse(r_prop_inst.certified)
        self.assertEqual(r_prop_inst.added_allowed, ())
        self.assertEqual([d.name for d in r_prop_inst.disallowed_added], ["Cslib.Demo.instP"])

        # Under `--allow-added-public`, metadata is displayed in the allowed-additions table.
        r_pub = csu.compare_snapshots(
            s_before,
            csu.Snapshot(("CslibFrontier.Demo",), (base, new_prop_inst, new_def)),
            allow_added_public=True,
        )
        self.assertTrue(r_pub.certified)
        md_pub = csu.render_markdown(r_pub)
        self.assertIn("| Metadata |", md_pub)
        self.assertIn("instance=global:1000", md_pub)
        self.assertIn("safety=unsafe", md_pub)
        self.assertIn("implemented_by=Impl.fn", md_pub)

        # Added theorem with sorryAx is NEVER placed in added_allowed.
        r_bad = csu.compare_snapshots(
            s_before,
            csu.Snapshot(("CslibFrontier.Demo",), (base, bad_thm)),
            allow_added_lemmas=True,
        )
        self.assertFalse(r_bad.certified)
        self.assertEqual(r_bad.added_allowed, ())
        self.assertEqual([d.name for d in r_bad.disallowed_added], ["Cslib.Demo.bad_thm"])
        self.assertEqual(len(r_bad.non_standard_axioms), 1)

    def test_axioms_standard_vs_nonstandard_extra_and_strict(self) -> None:
        b = _decl("Cslib.Demo.f", axioms=())
        a_std = _decl("Cslib.Demo.f", axioms=("Classical.choice", "propext"))
        a_sorry = _decl("Cslib.Demo.f", axioms=("sorryAx",))

        r_std = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_std,)),
        )
        self.assertTrue(r_std.certified)
        self.assertEqual(len(r_std.axiom_expansions), 1)

        r_strict = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_std,)),
            strict_axioms=True,
        )
        self.assertFalse(r_strict.certified)

        r_sorry = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (a_sorry,)),
        )
        self.assertFalse(r_sorry.certified)
        self.assertEqual(r_sorry.non_standard_axioms[0].non_standard, ("sorryAx",))

        extra = csu.AxiomIssue(
            module="CslibFrontier.Demo",
            name="Cslib.Demo.eq_aux",
            non_standard=("sorryAx",),
            all_axioms=("sorryAx",),
        )
        r_extra = csu.compare_snapshots(
            csu.Snapshot(("CslibFrontier.Demo",), (b,)),
            csu.Snapshot(("CslibFrontier.Demo",), (b,), extra_exported_axioms=(extra,)),
        )
        self.assertFalse(r_extra.certified)
        self.assertEqual(len(r_extra.non_standard_axioms), 1)

    def test_cli_snapshot_compare_and_json_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            d1 = _decl("Cslib.Demo.foo", axioms=("propext",))
            d2 = _decl("Cslib.Demo.bar", kind="thm", axioms=())
            csu.save_snapshot_file(p / "before.json", csu.Snapshot(("CslibFrontier.Demo",), (d1,)))
            csu.save_snapshot_file(
                p / "after.json", csu.Snapshot(("CslibFrontier.Demo",), (d1, d2))
            )

            proc_fail = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(p / "before.json"),
                    "--after-snapshot", str(p / "after.json"),
                    "--json",
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_fail.returncode, 1)
            payload_fail = json.loads(proc_fail.stdout)
            self.assertFalse(payload_fail["certified"])
            self.assertEqual(payload_fail["counts"]["disallowed_added"], 1)

            proc_ok = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(p / "before.json"),
                    "--after-snapshot", str(p / "after.json"),
                    "--allow-added-lemmas",
                    "--output", str(p / "report.json"),
                    "--json",
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            payload_ok = json.loads(proc_ok.stdout)
            self.assertTrue(payload_ok["certified"])
            self.assertEqual(payload_ok["counts"]["added_allowed"], 1)
            self.assertEqual(
                json.loads((p / "report.json").read_text(encoding="utf-8")), payload_ok
            )


class ValidationAndIsolationTests(unittest.TestCase):
    """Tests for strict schema validation, freshness, discovery, CLI guards, and worktrees."""

    def test_rejects_duplicate_keys_missing_hash_and_added_def_missing_hash(self) -> None:
        d_bad = _decl("Cslib.Demo.f", axioms=("sorryAx",))
        d_ok = _decl("Cslib.Demo.f", axioms=())
        dup_snap = csu.Snapshot(("CslibFrontier.Demo",), (d_bad, d_ok))
        with self.assertRaises(csu.CertifierError):
            dup_snap.by_key()
        with self.assertRaises(csu.CertifierError):
            csu.Snapshot.from_dict(dup_snap.to_dict())

        # Empty exposedBodyHash on both existing and added exported defs fails closed.
        def_full = _decl(
            "Cslib.Demo.f", kind="def", exported_kind="def", exposed_body_hash="a" * 64
        )
        def_empty = _decl(
            "Cslib.Demo.f", kind="def", exported_kind="def", exposed_body_hash=""
        )
        with self.assertRaises(csu.CertifierError):
            csu.compare_snapshots(
                csu.Snapshot(("CslibFrontier.Demo",), (def_full,)),
                csu.Snapshot(("CslibFrontier.Demo",), (def_empty,)),
            )
        added_empty = _decl(
            "Cslib.Demo.added", kind="def", exported_kind="def", exposed_body_hash=""
        )
        with self.assertRaises(csu.CertifierError):
            csu.compare_snapshots(
                csu.Snapshot(("CslibFrontier.Demo",), ()),
                csu.Snapshot(("CslibFrontier.Demo",), (added_empty,)),
                allow_added_public=True,
            )

    def test_strict_schema_duplicate_json_keys_and_exit_2_hygiene(self) -> None:
        base_snap = csu.Snapshot(("CslibFrontier.Demo",), (_decl("Cslib.Demo.f"),)).to_dict()
        valid_decl = _decl("Cslib.Demo.f").to_dict()
        missing_safety = {k: v for k, v in valid_decl.items() if k != "safety"}
        typo_safety = {**missing_safety, "saftey": "unsafe"}
        bad_hash_def = {
            **_decl("Cslib.Demo.d", kind="def", exported_kind="def").to_dict(),
            "exposedBodyHash": "not-a-sha256",
        }

        def _snap_with(**overrides: Any) -> dict[str, Any]:
            return {**base_snap, **overrides}

        malformed_payloads: list[tuple[str, Any]] = [
            ("wrong_version", _snap_with(schema_version=99)),
            ("bool_version", _snap_with(schema_version=True)),
            ("missing_version", {k: v for k, v in base_snap.items() if k != "schema_version"}),
            ("missing_exports", {k: v for k, v in base_snap.items() if k != "exports"}),
            ("missing_modes", {k: v for k, v in base_snap.items() if k != "module_is_module"}),
            ("unknown_top_key", _snap_with(extra_key=1)),
            ("decl_not_dict", _snap_with(declarations=[123])),
            ("axioms_null", _snap_with(declarations=[{**valid_decl, "axioms": None}])),
            ("axioms_str", _snap_with(declarations=[{**valid_decl, "axioms": "propext"}])),
            ("level_params_null", _snap_with(declarations=[{**valid_decl, "levelParams": None}])),
            ("level_count_str", _snap_with(declarations=[{**valid_decl, "levelCount": "abc"}])),
            ("level_count_bool", _snap_with(declarations=[{**valid_decl, "levelCount": True}])),
            (
                "level_count_mismatch",
                _snap_with(
                    declarations=[{**valid_decl, "levelParams": ["u", "v"], "levelCount": 0}]
                ),
            ),
            ("omitted_safety", _snap_with(declarations=[missing_safety])),
            ("typo_safety", _snap_with(declarations=[typo_safety])),
            ("bad_kind", _snap_with(declarations=[{**valid_decl, "kind": "bogus"}])),
            ("bad_ir_phase", _snap_with(declarations=[{**valid_decl, "irPhase": "bogus"}])),
            ("bad_def_hash", _snap_with(declarations=[bad_hash_def])),
            (
                "unlisted_decl_module",
                _snap_with(declarations=[{**valid_decl, "module": "CslibFrontier.Other"}]),
            ),
            (
                "inconsistent_axiom_issue",
                _snap_with(
                    extra_exported_axioms=[
                        {
                            "module": "CslibFrontier.Demo",
                            "name": "Cslib.Demo.x",
                            "non_standard": ["sorryAx"],
                            "all_axioms": [],
                        }
                    ]
                ),
            ),
            ("modules_not_list", _snap_with(modules="Demo")),
            ("modes_mismatch", _snap_with(module_is_module={})),
            ("whitespace_padded_module", _snap_with(modules=[" CslibFrontier.Demo "])),
            (
                "whitespace_padded_dup_mode",
                _snap_with(
                    module_is_module={
                        "CslibFrontier.Demo": True,
                        " CslibFrontier.Demo ": False,
                    }
                ),
            ),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            good = p / "good.json"
            csu.save_snapshot_file(good, csu.Snapshot(("CslibFrontier.Demo",), (_decl("A"),)))
            for label, payload in malformed_payloads:
                with self.subTest(case=label):
                    bad = p / f"{label}.json"
                    bad.write_text(json.dumps(payload), encoding="utf-8")
                    proc = subprocess.run(
                        [
                            sys.executable, "-B", str(SCRIPT),
                            "--before-snapshot", str(good),
                            "--after-snapshot", str(bad),
                        ],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(proc.returncode, 2, f"{label}: {proc.stderr}")

            # Duplicate JSON object key (e.g. `"axioms": ["sorryAx"], "axioms": []`) -> exit 2.
            dup_key_raw = (
                json.dumps(base_snap).replace(
                    '"axioms": []', '"axioms": ["sorryAx"], "axioms": []', 1
                )
            )
            dup_file = p / "dup_key.json"
            dup_file.write_text(dup_key_raw, encoding="utf-8")
            proc_dup = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(good),
                    "--after-snapshot", str(dup_file),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_dup.returncode, 2, proc_dup.stderr)
            self.assertIn("duplicate JSON object key", proc_dup.stderr)

            # Invalid UTF-8 file -> exit 2.
            utf_bad = p / "bad_utf8.json"
            utf_bad.write_bytes(b"\xff\xfe\xfd")
            proc_utf = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(good),
                    "--after-snapshot", str(utf_bad),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_utf.returncode, 2)

            # Unwritable --output -> exit 2.
            out_dir = p / "a_dir"
            out_dir.mkdir()
            proc_out = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--before-snapshot", str(good),
                    "--after-snapshot", str(good),
                    "--output", str(out_dir),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_out.returncode, 2)

        # Missing executable raises CertifierError, not FileNotFoundError.
        with patch("subprocess.run", side_effect=FileNotFoundError("lean not found")):
            with self.assertRaises(csu.CertifierError):
                csu._run_subprocess(["lean", "--version"])

        # Non-UTF-8 subprocess output raises CertifierError (exit 2), not UnicodeDecodeError.
        with self.assertRaises(csu.CertifierError):
            csu._run_subprocess(
                [sys.executable, "-c", "import sys; sys.stdout.buffer.write(b'\\xff\\xfe')"]
            )
        # UTF-8 output under LC_ALL=C decodes cleanly as UTF-8 instead of crashing.
        c_env = {**os.environ, "LC_ALL": "C", "PYTHONCOERCECLOCALE": "0", "PYTHONUTF8": "0"}
        proc_c = csu._run_subprocess(
            [
                sys.executable,
                "-c",
                r"import sys; sys.stdout.buffer.write(b'\xe2\x88\x80\xce\xb1')",
            ],
            env=c_env,
        )
        self.assertEqual(proc_c.stdout, "∀α")

    def test_jsonl_validation_and_module_path_guards(self) -> None:
        mod_info = json.dumps(
            {"moduleInfo": True, "module": "CslibFrontier.Demo", "isModule": True}
        )
        good_row = json.dumps(_decl("Demo.f").to_dict())
        good_summary = {
            "summary": True,
            "modules": ["CslibFrontier.Demo"],
            "declarations": 1,
            "exports": 0,
            "moduleAttrs": 0,
            "exportedAxiomIssues": 0,
            "missing": [],
        }
        snap, missing = csu.parse_snapshot_jsonl(
            "\n".join([mod_info, good_row, json.dumps(good_summary)])
        )
        self.assertEqual(snap.modules, ("CslibFrontier.Demo",))
        self.assertEqual(missing, [])

        bad_jsonls = [
            # Count mismatch
            "\n".join([mod_info, good_row, json.dumps({**good_summary, "declarations": 0})]),
            # Missing required summary count (`exports`)
            "\n".join([
                mod_info, good_row,
                json.dumps({k: v for k, v in good_summary.items() if k != "exports"}),
            ]),
            # Missing moduleInfo record
            "\n".join([good_row, json.dumps(good_summary)]),
            # Duplicate summary
            json.dumps({**good_summary, "modules": [], "declarations": 0})
            + "\n"
            + json.dumps({**good_summary, "modules": [], "declarations": 0}),
            # Duplicate JSON key in JSONL line
            mod_info
            + "\n"
            + good_row.replace('"axioms": []', '"axioms": ["sorryAx"], "axioms": []', 1)
            + "\n"
            + json.dumps(good_summary),
            # Unlisted module in declaration
            "\n".join([
                json.dumps({"moduleInfo": True, "module": "CslibFrontier.Other", "isModule": True}),
                good_row,
                json.dumps({**good_summary, "modules": ["CslibFrontier.Other"]}),
            ]),
            # Duplicate declaration key
            "\n".join([
                mod_info, good_row, good_row, json.dumps({**good_summary, "declarations": 2})
            ]),
        ]
        for idx, text in enumerate(bad_jsonls):
            with self.subTest(case=idx):
                with self.assertRaises(csu.CertifierError):
                    csu.parse_snapshot_jsonl(text)

        for bad_mod in (
            "/etc/Foo.lean",
            "../Foo.lean",
            "-x",
            "Foo..Bar",
            "A\\B.lean",
            "..Foo",
            "CslibFrontier/Foo.Bar.lean",
            "123",
            "CslibFrontier.123",
        ):
            with self.subTest(bad_mod=bad_mod):
                with self.assertRaises(csu.CertifierError):
                    csu._normalize_module_args([bad_mod])

    def test_rejects_conflicting_cli_combinations_and_missing_lib_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            snap = p / "s.json"
            csu.save_snapshot_file(snap, csu.Snapshot(("Demo",), ()))
            ext_lib = p / "ext_lib"
            ext_lib.mkdir()
            missing_lib = p / "does_not_exist"
            bad_invocations = [
                ["--head", "HEAD"],
                ["--head", ""],
                ["--base", ""],
                ["--build-after", "--after-lib-dir", str(ext_lib)],
                ["--build-after", "--no-lake"],
                ["--build-after", "--no-build-check"],
                ["--modules", "Demo"],
                ["--no-lake", "--modules", "Demo"],
                ["--before-snapshot", str(snap), "--before-lib-dir", str(ext_lib)],
                ["--after-snapshot", str(snap), "--after-lib-dir", str(ext_lib)],
                ["--before-snapshot", str(snap), "--after-snapshot", str(snap), "--modules", "M"],
                ["--before-snapshot", str(snap), "--after-snapshot", str(snap), "--base", "main"],
                ["--snapshot-out", str(p / "o.json"), "--before-snapshot", str(snap)],
                ["--snapshot-out", str(p / "o.json"), "--lib-dir", str(ext_lib)],
                [
                    "--snapshot-out", str(p / "o.json"),
                    "--lib-dir", str(missing_lib), "--modules", "M",
                ],
                ["--lib-dir", str(ext_lib), "--before-snapshot", str(snap), "--after-snapshot",
                 str(snap)],
                # Non-default --after-lib-dir without --modules or --head -> exit 2.
                ["--before-lib-dir", str(ext_lib), "--after-lib-dir", str(ext_lib)],
                # Non-existent --before-lib-dir / --after-lib-dir -> exit 2.
                ["--before-lib-dir", str(missing_lib), "--after-lib-dir", str(ext_lib),
                 "--modules", "Demo"],
                ["--before-lib-dir", str(ext_lib), "--after-lib-dir", str(missing_lib),
                 "--modules", "Demo"],
            ]
            for argv in bad_invocations:
                with self.subTest(argv=argv):
                    err = io.StringIO()
                    with contextlib.redirect_stderr(err):
                        rc = csu.main(["--root", str(p), *argv])
                    self.assertEqual(rc, 2)
                    self.assertIn("check_sig_unchanged: error:", err.getvalue())

    def test_freshness_fails_closed_on_copied_dirs_symlinks_no_lake_and_missing_trace(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. Copied standalone `.olean` directory (no `.lean` beside `.olean`).
            copied = root / "copied"
            copied.mkdir()
            (copied / "Mod.olean").write_bytes(b"fake")
            with self.assertRaises(csu.CertifierError):
                csu.check_build_freshness(copied, ["Mod"], use_lake=True)
            with self.assertRaises(csu.CertifierError):
                csu.check_build_freshness(copied, ["Mod"], use_lake=False)
            self.assertEqual(
                csu.check_build_freshness(copied, ["Mod"], use_lake=False, skip_check=True),
                "skipped (--no-build-check)",
            )

            # 2. Lake project with symlinked `.lake` preserves lake_root detection.
            proj = root / "proj"
            proj.mkdir()
            (proj / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            (proj / "Mod.lean").write_text("module\n", encoding="utf-8")
            real_lake = root / "external_lake"
            lib = real_lake / "build" / "lib" / "lean"
            lib.mkdir(parents=True)
            (proj / ".lake").symlink_to(real_lake, target_is_directory=True)
            sym_lib = proj / ".lake" / "build" / "lib" / "lean"
            self.assertEqual(csu._lake_project_root_for_lib(sym_lib), proj.resolve())

            # Create `.olean` parts without `.trace`: fails closed BEFORE `lake build --no-build`.
            for ext in (".olean", ".olean.server", ".olean.private", ".ilean"):
                (lib / f"Mod{ext}").write_bytes(b"x")
            with self.assertRaises(csu.CertifierError):
                csu.check_build_freshness(sym_lib, ["Mod"], use_lake=False)
            with patch.object(csu, "_run_subprocess") as mock_run:
                with self.assertRaises(csu.CertifierError):
                    csu.check_build_freshness(sym_lib, ["Mod"], use_lake=True)
                mock_run.assert_not_called()

            # Valid `.trace` + older cache-restored `.olean` mtime + passing `lake build --no-build`
            # succeeds (content-hash freshness governs Lake outputs, not raw mtime).
            trace_obj = {
                "outputs": {
                    "m": True,
                    "o": [
                        "0123456789abcdef.olean",
                        "0123456789abcdef.olean.server",
                        "0123456789abcdef.olean.private",
                    ],
                    "i": "0123456789abcdef.ilean",
                }
            }
            (lib / "Mod.trace").write_text(json.dumps(trace_obj), encoding="utf-8")
            future = (lib / "Mod.olean").stat().st_mtime + 60.0
            os.utime(proj / "Mod.lean", (future, future))
            ok_proc = subprocess.CompletedProcess(args=[], returncode=0, stdout="", stderr="")
            with patch.object(csu, "_run_subprocess", return_value=ok_proc) as mock_run:
                note = csu.check_build_freshness(sym_lib, ["Mod"], use_lake=True)
            self.assertEqual(note, "checked current by `lake build --no-build`")
            mock_run.assert_called_once_with(
                ["lake", "build", "--no-build", "Mod"], cwd=proj.resolve()
            )

    def test_discovery_toplevel_pin_changes_and_mixed_snapshot_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            env = {
                **os.environ,
                "GIT_CONFIG_COUNT": "2",
                "GIT_CONFIG_KEY_0": "gc.auto",
                "GIT_CONFIG_VALUE_0": "0",
                "GIT_CONFIG_KEY_1": "maintenance.auto",
                "GIT_CONFIG_VALUE_1": "false",
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.org",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.org",
            }

            def git(*args: str) -> None:
                subprocess.run(
                    ["git", "-c", "gc.auto=0", "-c", "maintenance.auto=false", *args],
                    cwd=repo, env=env, check=True, capture_output=True,
                )

            git("init", "-b", "main")
            (repo / "scripts").mkdir()
            (repo / "CslibFrontier" / "Area").mkdir(parents=True)
            (repo / "CslibFrontier" / "Area" / "Keep.lean").write_text("module\n")
            (repo / "CslibFrontier" / "Area" / "Drop.lean").write_text("module\n")
            (repo / "CslibFrontier.lean").write_text("module\n")
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n")
            (repo / "README.md").write_text("hello\n")
            git("add", ".")
            git("commit", "-m", "base")

            git("checkout", "-b", "feat")
            (repo / "CslibFrontier" / "Area" / "Keep.lean").write_text("module\n-- edited\n")
            (repo / "CslibFrontier" / "Area" / "Drop.lean").unlink()
            (repo / "CslibFrontier" / "Area" / "NewMod.lean").write_text("module\n")
            (repo / "CslibFrontier.lean").write_text("module\n-- root\n")
            (repo / "README.md").write_text("changed\n")

            # Non-toplevel --root (e.g. `<repo>/scripts`) fails closed!
            with self.assertRaises(csu.CertifierError):
                csu.changed_library_modules(repo / "scripts", "main")

            _, before_mods, after_mods = csu.changed_library_modules(repo, "main")
            self.assertEqual(
                before_mods,
                ["CslibFrontier.Area.Drop", "CslibFrontier.Area.Keep"],
            )
            self.assertEqual(
                after_mods,
                ["CslibFrontier.Area.Keep", "CslibFrontier.Area.NewMod"],
            )

            # Mixed single-snapshot + discovery mode enforces exact module-set parity.
            empty_snap = Path(tmp) / "empty.json"
            csu.save_snapshot_file(empty_snap, csu.Snapshot((), ()))
            err1 = io.StringIO()
            with contextlib.redirect_stderr(err1):
                rc1 = csu.main([
                    "--root", str(repo), "--base", "main",
                    "--before-snapshot", str(empty_snap), "--no-build-check",
                ])
            self.assertEqual(rc1, 2)
            self.assertIn("do not match target modules", err1.getvalue())

            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                rc2 = csu.main([
                    "--root", str(repo), "--base", "main",
                    "--before-lib-dir", str(repo),
                    "--after-snapshot", str(empty_snap), "--no-build-check",
                ])
            self.assertEqual(rc2, 2)
            self.assertIn("do not match target modules", err2.getvalue())

            # Pin-only edit fails closed instead of certifying 0 modules.
            git("checkout", "-f", "main")
            (repo / "CslibFrontier" / "Area" / "NewMod.lean").unlink()
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.38.0\n")
            with self.assertRaises(csu.CertifierError):
                csu.changed_library_modules(repo, "main")


@unittest.skipUnless(shutil.which("lean"), "needs Lean 4 toolchain")
class LeanEndToEndTests(unittest.TestCase):
    """End-to-end verification against real Lean 4 split and classic `.olean` modules."""

    def _compile(self, root: Path, module: str, src: str) -> None:
        rel = Path(*module.split(".")).with_suffix(".lean")
        src_path = root / rel
        src_path.parent.mkdir(parents=True, exist_ok=True)
        src_path.write_text(src, encoding="utf-8")
        olean = src_path.with_suffix(".olean")
        env = {**os.environ, "LEAN_PATH": str(root)}
        proc = subprocess.run(
            ["lean", "-R", str(root), "-o", str(olean), str(src_path)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(
            proc.returncode, 0, f"compile {module} failed:\n{proc.stdout}{proc.stderr}"
        )

    def _capture_snapshot(
        self, lib_dir: Path, modules: list[str], out_path: Path, *extra: str
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--snapshot-out", str(out_path),
                "--lib-dir", str(lib_dir),
                "--modules", *modules,
                "--no-lake",
                *extra,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def _compare_snapshots_cli(
        self, before_snap: Path, after_snap: Path, *extra: str
    ) -> tuple[int, dict[str, Any]]:
        proc = subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--before-snapshot", str(before_snap),
                "--after-snapshot", str(after_snap),
                "--json",
                *extra,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertIn(proc.returncode, (0, 1), f"unexpected exit {proc.returncode}:\n{proc.stderr}")
        return proc.returncode, json.loads(proc.stdout)

    def _run_certifier(
        self,
        before_dir: Path,
        after_dir: Path,
        modules: list[str],
        *extra: str,
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--before-lib-dir", str(before_dir),
                "--after-lib-dir", str(after_dir),
                "--modules", *modules,
                "--no-lake",
                "--json",
                *extra,
            ],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_refactor_proof_private_import_hygiene_and_universe_max_rename_pass(self) -> None:
        helper_src = (
            "module\npublic section\n"
            "theorem helper_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "end\n"
        )
        before_src = """\
module
public import Helper

public section

inductive Color where
  | red | blue

abbrev MyAlias := Nat

@[expose] def posVal (n : Nat) : { k : Nat // 0 < k } := ⟨n + 1, Nat.succ_pos n⟩

@[expose] def maxPair.{u, v} (α : Type u) (β : Type v) : Type (max u v) := PUnit

theorem add_zero_pub (n : Nat) : n + 0 = n := helper_zero n

theorem box_id {α : Type u} (x : α) : x = x := rfl

end
"""
        after_src = """\
module
import Helper

private theorem priv_above (n : Nat) : n = n := rfl

public section

inductive Color where
  | red | blue

abbrev MyAlias := Nat

@[expose] def posVal (n : Nat) : { k : Nat // 0 < k } := ⟨n + 1, by omega⟩

@[expose] def maxPair.{v, u} (α : Type v) (β : Type u) : Type (max v u) := PUnit

theorem add_zero_pub (n : Nat) : n + 0 = n := by
  have h := helper_zero n
  exact h

theorem box_id {α : Type v} (x : α) : x = x := by
  exact Eq.refl x

end

private theorem priv_below (n : Nat) : n + 0 = n := Nat.add_zero n
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_dir = root / "before"
            after_dir = root / "after"
            self._compile(before_dir, "Helper", helper_src)
            self._compile(after_dir, "Helper", helper_src)
            self._compile(before_dir, "Demo", before_src)
            self._compile(after_dir, "Demo", after_src)

            b_snap = root / "before.json"
            a_snap = root / "after.json"
            r_b = self._capture_snapshot(before_dir, ["Demo"], b_snap)
            self.assertEqual(r_b.returncode, 0, r_b.stderr)
            r_a = self._capture_snapshot(after_dir, ["Demo"], a_snap)
            self.assertEqual(r_a.returncode, 0, r_a.stderr)

            snap_data = json.loads(b_snap.read_text(encoding="utf-8"))
            pos_rec = next(d for d in snap_data["declarations"] if d["name"] == "posVal")
            self.assertRegex(pos_rec["exposedBodyHash"], r"^[0-9a-f]{64}$")

            rc, data = self._compare_snapshots_cli(b_snap, a_snap)
            self.assertEqual(rc, 0, json.dumps(data, indent=2))
            self.assertTrue(data["certified"])
            self.assertEqual(data["counts"]["modified"], 0)
            self.assertEqual(data["counts"]["removed"], 0)
            self.assertEqual(data["counts"]["non_standard_axioms"], 0)

            rc_strict, data_strict = self._compare_snapshots_cli(
                b_snap, a_snap, "--strict-axioms"
            )
            self.assertEqual(rc_strict, 1)
            self.assertGreaterEqual(data_strict["counts"]["axiom_expansions"], 1)

    def test_match_aux_defaults_classic_private_inductives_and_internal_names(self) -> None:
        mod_before = """\
module
public section
namespace M1
structure S where
  x : Nat := 0

@[expose] def matchBool (b : Bool) : Nat := match b with | true => 1 | false => 2
@[expose] def matchNat (n : Nat) : Nat := match n with | 0 => 1 | 1 => 2 | _ => 3
@[expose] def matchPred (b : Bool) : Prop := match b with | true => True | false => False

mutual
  @[expose] def ev : Nat → Bool
    | 0 => true
    | n + 1 => od n
  termination_by n => n
  @[expose] def od : Nat → Bool
    | 0 => false
    | n + 1 => ev n
  termination_by n => n
end

theorem thmMatch (n : Nat) :
    (match n with | 0 => True | 1 => False | _ => False) → n < 2 := by
  intro h; match n with | 0 => decide | 1 => cases h | _ + 2 => cases h

@[expose] def _h : Nat := 0
@[expose] def usesH : Nat := _h
theorem eq_1 : True := trivial
end M1
end
"""
        mod_after = """\
module
public section
namespace M1
structure S where
  x : Nat := 99

@[expose] def matchBool (b : Bool) : Nat := match b with | false => 1 | true => 2
@[expose] def matchNat (n : Nat) : Nat := match n with | 1 => 1 | 0 => 2 | _ => 3
@[expose] def matchPred (b : Bool) : Prop := match b with | false => True | true => False

mutual
  @[expose] def ev : Nat → Bool
    | 0 => false
    | n + 1 => od n
  termination_by n => n
  @[expose] def od : Nat → Bool
    | 0 => true
    | n + 1 => ev n
  termination_by n => n
end

theorem thmMatch (n : Nat) :
    (match n with | 1 => True | 0 => False | _ => False) → n < 2 := by
  intro h; match n with | 0 => cases h | 1 => decide | _ + 2 => cases h

@[expose] def _h : Nat := 1
@[expose] def usesH : Nat := _h
theorem eq_1 : False := by sorry
end M1
end
"""
        classic_before = """\
private def privH : Nat := 0
def pubF : Nat := privH
private inductive PrivProp : Prop where
def pubP : Prop := PrivProp
private inductive PrivType : Type where | a
def pubT : Type := PrivType
private abbrev PrivRed := Nat
def pubR : Type := PrivRed
"""
        classic_after = """\
private def privH : Nat := 1
def pubF : Nat := privH
private inductive PrivProp : Prop where | mk
def pubP : Prop := PrivProp
private inductive PrivType : Type where | a | b
def pubT : Type := PrivType
private def PrivRed := Nat
def pubR : Type := PrivRed
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Mod", mod_before)
            self._compile(adir, "Mod", mod_after)
            proc = self._run_certifier(bdir, adir, ["Mod"])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            data = json.loads(proc.stdout)
            modified_names = {m["name"] for m in data["modified"]}
            for expected in (
                "M1.S.x._default",
                "M1.matchBool",
                "M1.matchNat",
                "M1.matchPred",
                "M1.ev",
                "M1.od",
                "M1.thmMatch",
                "M1._h",
                "M1.eq_1",
            ):
                self.assertIn(expected, modified_names, f"missed {expected}: {modified_names}")
            bad_ax = {a["name"] for a in data["non_standard_axioms"]}
            self.assertIn("M1.eq_1", bad_ax)

            # Classic `.olean` private def, private inductive ctors, and private reducibility.
            cb = root / "c_before"
            ca = root / "c_after"
            self._compile(cb, "Classic", classic_before)
            self._compile(ca, "Classic", classic_after)
            proc_c = self._run_certifier(cb, ca, ["Classic"])
            self.assertEqual(proc_c.returncode, 1, proc_c.stderr)
            cmods = {m["name"] for m in json.loads(proc_c.stdout)["modified"]}
            for expected in ("pubF", "pubP", "pubT", "pubR"):
                self.assertIn(expected, cmods, f"missed classic {expected}: {cmods}")

    def test_safety_metadata_foreign_attrs_structure_and_private_hooks(self) -> None:
        base_src = """\
module
public section
class ForeignCls (α : Type) where val : α
@[expose, instance_reducible] def foreignInst : ForeignCls Nat := ⟨0⟩
structure ForeignStruct where x : Nat
def foreignFn : Nat := 1
end
"""
        before_src = """\
module
public import Base
public section
namespace M2
def helper : Nat := 1
@[expose] def safeDef : Nat := 1
opaque safeOp : Nat
inductive SafeInd : Type | mk
inductive SafePropInd : Prop | mk
@[expose] def compFn : Nat := 1
@[expose] def rtFn : Nat := 2
@[expose] def implFn : Nat := 3
private def implOk : Nat := 1
@[expose, implemented_by implOk] def implTargetFn : Nat := 1
class PClass : Prop where ok : True
instance instP : PClass := ⟨trivial⟩
class TClass (α : Type) where val : α
instance (priority := 100) instPrio : TClass Nat := ⟨0⟩
instance instScope : TClass Bool := ⟨true⟩
structure SProp : Prop where ok : True
structure RealStruct where
  mk ::
  x : Nat
protected def protFn : Nat := 4
def unexpDef : Nat := 5
@[export my_c_sym] def expSymFn : Nat := 6
@[deprecated "v1"] def depFn : Nat := 7
@[csimp] theorem csimpRule : @foreignFn = @foreignFn := rfl
attribute [instance 100] foreignInst
attribute [default_instance 100] foreignInst
attribute [class] ForeignStruct
set_option allowUnsafeReducibility true in
attribute [reducible] foreignFn
initialize okInit : IO.Ref Nat ← IO.mkRef 1
end M2
export M2 (protFn)
end
"""
        after_src = """\
module
public import Base
public section
namespace M2
def helper : Nat := 1
@[expose] unsafe def safeDef : Nat := 1
unsafe opaque safeOp : Nat
unsafe inductive SafeInd : Type | mk
unsafe inductive SafePropInd : Prop | mk
@[expose] noncomputable def compFn : Nat := 1
@[expose] meta def rtFn : Nat := 2
@[expose, implemented_by M2.helper] def implFn : Nat := 3
private def implOk : Nat := sorry
@[expose, implemented_by implOk] def implTargetFn : Nat := 1
class PClass : Prop where ok : True
theorem instP : PClass := ⟨trivial⟩
class TClass (α : Type) where val : α
instance (priority := 2000) instPrio : TClass Nat := ⟨0⟩
scoped instance instScope : TClass Bool := ⟨true⟩
class SProp : Prop where ok : True
inductive RealStruct where
  | mk (x : Nat)
@[expose, reducible] def RealStruct.x (self : RealStruct) : Nat := self.1
def protFn : Nat := 4
@[irreducible] def unexpDef : Nat := 5
def expSymFn : Nat := 6
def depFn : Nat := 7
theorem csimpRule : @foreignFn = @foreignFn := rfl
attribute [scoped instance 200] foreignInst
attribute [default_instance 200] foreignInst
set_option allowUnsafeReducibility true in
attribute [scoped irreducible] foreignFn
initialize okInit : IO.Ref Nat ← IO.mkRef (sorry : Nat)
end M2
end
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Base", base_src)
            self._compile(adir, "Base", base_src)
            self._compile(bdir, "Mod", before_src)
            self._compile(adir, "Mod", after_src)
            proc = self._run_certifier(bdir, adir, ["Mod"])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            data = json.loads(proc.stdout)
            modified_names = {m["name"] for m in data["modified"]}
            for expected in (
                "M2.safeDef",
                "M2.safeOp",
                "M2.SafeInd",
                "M2.SafePropInd",
                "M2.compFn",
                "M2.rtFn",
                "M2.implFn",
                "M2.instP",
                "M2.instPrio",
                "M2.instScope",
                "M2.SProp",
                "M2.RealStruct",
                "M2.protFn",
                "M2.unexpDef",
            ):
                self.assertIn(expected, modified_names, f"missed {expected}: {modified_names}")
            self.assertEqual(len(data["removed_exports"]), 1)
            self.assertEqual(data["removed_exports"][0]["alias"], "protFn")

            # Foreign instance, default_instance, class, reducibility, csimp, export, deprecated.
            rm_kinds = {a["kind"] for a in data["removed_module_attrs"]}
            for k in (
                "instance", "default_instance", "class", "reducibility",
                "csimp", "export_symbol", "deprecated",
            ):
                self.assertIn(k, rm_kinds, f"missed removed module_attr {k}: {rm_kinds}")

            # Private `@[implemented_by]` target `sorry` and `initialize` `sorry` both caught!
            bad_ax_names = [a["name"] for a in data["non_standard_axioms"]]
            self.assertTrue(
                any("M2.implTargetFn [implemented_by" in n for n in bad_ax_names),
                bad_ax_names,
            )
            self.assertTrue(any("[init]" in n for n in bad_ax_names), bad_ax_names)

            # Adding a `Prop`-valued `instance` fails `--allow-added-lemmas`.
            pb = root / "p_before"
            pa = root / "p_after"
            p_base = "module\npublic section\nclass P (n : Nat) : Prop where ok : True\nend\n"
            p_add = p_base.replace("end", "instance instP : P 0 := ⟨trivial⟩\nend")
            self._compile(pb, "PMod", p_base)
            self._compile(pa, "PMod", p_add)
            proc_p = self._run_certifier(pb, pa, ["PMod"], "--allow-added-lemmas")
            self.assertEqual(proc_p.returncode, 1, proc_p.stderr)
            pdata = json.loads(proc_p.stdout)
            self.assertEqual([d["name"] for d in pdata["disallowed_added"]], ["instP"])

    def test_exposed_body_no_aba_reuse_private_export_and_runtime_sorry_smuggling(self) -> None:
        """Regression tests for pointer-reuse ABA in `hashExposedExpr`, private `@[export]`, and
        `sorryAx` hidden behind `private opaque`, chained `private @[implemented_by]`, recursive
        `private partial def`, and `public def` callers (both split `module` and classic)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # 1. Sibling `fun x => let z := x; z + i` exposed body must never suffer ABA reuse.
            aba_before = (
                "module\npublic section\n"
                "@[expose] def fns : List (Nat → Nat) :=\n"
                "  [ fun x => let z := x; z + 0,\n"
                "    fun x => let z := x; z + 1,\n"
                "    fun x => let z := x; z + 2,\n"
                "    fun x => let z := x; z + 3,\n"
                "    fun x => let z := x; z + 4,\n"
                "    fun x => let z := x; z + 5,\n"
                "    fun x => let z := x; z + 6,\n"
                "    fun x => let z := x; z + 7 ]\n"
                "end\n"
            )
            aba_after = aba_before.replace("z + 7", "z + 999999")
            b_aba, a_aba = root / "aba_b", root / "aba_a"
            self._compile(b_aba, "AbaMod", aba_before)
            self._compile(a_aba, "AbaMod", aba_after)
            p_aba = self._run_certifier(b_aba, a_aba, ["AbaMod"])
            self.assertEqual(p_aba.returncode, 1, p_aba.stderr)
            d_aba = json.loads(p_aba.stdout)
            self.assertFalse(d_aba["certified"])
            self.assertEqual([m["name"] for m in d_aba["modified"]], ["fns"])

            # 2. Private `@[export ...]` C linker symbols are tracked and removal fails.
            pe_before = (
                "module\npublic section\n"
                "@[export my_priv_c_sym] private def p : Nat := 1\n"
                "def ok : Nat := 0\n"
                "end\n"
            )
            pe_after = (
                "module\npublic section\n"
                "private def p : Nat := 1\n"
                "def ok : Nat := 0\n"
                "end\n"
            )
            b_pe, a_pe = root / "pe_b", root / "pe_a"
            self._compile(b_pe, "PrivExp", pe_before)
            self._compile(a_pe, "PrivExp", pe_after)
            p_pe = self._run_certifier(b_pe, a_pe, ["PrivExp"])
            self.assertEqual(p_pe.returncode, 1, p_pe.stderr)
            d_pe = json.loads(p_pe.stdout)
            self.assertTrue(
                any(
                    a["kind"] == "export_symbol" and a["value"] == "my_priv_c_sym"
                    for a in d_pe["removed_module_attrs"]
                ),
                d_pe["removed_module_attrs"],
            )

            # 3. Positive control: sorry-free recursive `private partial def` passes cleanly.
            clean_src = (
                "module\npublic section\n"
                "private partial def cleanRec (n : Nat) : Nat :=\n"
                "  if n == 0 then 0 else cleanRec (n - 1)\n"
                "def pubClean (n : Nat) : Nat := cleanRec n\n"
                "end\n"
            )
            b_cl, a_cl = root / "cl_b", root / "cl_a"
            self._compile(b_cl, "CleanRec", clean_src)
            self._compile(a_cl, "CleanRec", clean_src)
            p_cl = self._run_certifier(b_cl, a_cl, ["CleanRec"])
            self.assertEqual(p_cl.returncode, 0, p_cl.stdout + p_cl.stderr)
            self.assertTrue(json.loads(p_cl.stdout)["certified"])

            # 4. All 4 private/runtime `sorryAx` smuggling paths fail closed (split + classic).
            smug_split_before = (
                "module\npublic section\n"
                "private opaque opImpl : Nat := 1\n"
                "private def impl2 : Nat := 1\n"
                "@[implemented_by impl2] private def impl1 : Nat := 1\n"
                "private partial def sneaky (n : Nat) : Nat :=\n"
                "  if n == 0 then 0 else sneaky (n - 1)\n"
                "@[expose, implemented_by opImpl] def fOp : Nat := 1\n"
                "@[expose, implemented_by impl1] def fChain : Nat := 1\n"
                "@[expose, implemented_by sneaky] def fRec (n : Nat) : Nat := n\n"
                "def pubFn (n : Nat) : Nat := sneaky n\n"
                "def pubCaller : Nat := impl1\n"
                "initialize rOp : IO.Ref Nat ← IO.mkRef opImpl\n"
                "initialize rRec : IO.Ref Nat ← IO.mkRef (sneaky 0)\n"
                "end\n"
            )
            smug_split_after = (
                smug_split_before
                .replace("private opaque opImpl : Nat := 1", "private opaque opImpl : Nat := sorry")
                .replace("private def impl2 : Nat := 1", "private def impl2 : Nat := sorry")
                .replace("if n == 0 then 0 else sneaky", "if n == 0 then sorry else sneaky")
            )
            smug_classic_before = (
                "private def impl2 : Nat := 1\n"
                "@[implemented_by impl2] private def impl1 : Nat := 1\n"
                "def pubCaller : Nat := impl1\n"
            )
            smug_classic_after = smug_classic_before.replace(
                "private def impl2 : Nat := 1", "private def impl2 : Nat := sorry"
            )
            bd, ad = root / "sm_b", root / "sm_a"
            self._compile(bd, "SmugSplit", smug_split_before)
            self._compile(ad, "SmugSplit", smug_split_after)
            self._compile(bd, "SmugClassic", smug_classic_before)
            self._compile(ad, "SmugClassic", smug_classic_after)
            proc = self._run_certifier(bd, ad, ["SmugSplit", "SmugClassic"])
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            data = json.loads(proc.stdout)
            self.assertFalse(data["certified"])
            sorry_issues = [
                (a["module"], a["name"])
                for a in data["non_standard_axioms"]
                if "sorryAx" in a["non_standard"]
            ]
            for mod_name, needle in (
                ("SmugSplit", "fOp [implemented_by"),
                ("SmugSplit", "fChain [implemented_by"),
                ("SmugSplit", "fRec [implemented_by"),
                ("SmugSplit", "pubFn [private/runtime]"),
                ("SmugSplit", "pubCaller [private/runtime]"),
                ("SmugSplit", "rOp [init]"),
                ("SmugSplit", "rRec [init]"),
                ("SmugClassic", "pubCaller [private/runtime]"),
            ):
                self.assertTrue(
                    any(m == mod_name and needle in n for m, n in sorry_issues),
                    f"missing ({mod_name}, {needle}) in {sorry_issues}",
                )

    def test_batch_isolation_ir_phase_and_module_header_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. Dropping `module` from abbrev-only M alongside classic C is still caught.
            b1 = root / "b1"
            a1 = root / "a1"
            self._compile(b1, "ClassicC", "def cVal : Nat := 1\n")
            self._compile(a1, "ClassicC", "def cVal : Nat := 1\n")
            self._compile(b1, "ModM", "module\npublic section\nabbrev myNat := Nat\nend\n")
            self._compile(a1, "ModM", "abbrev myNat := Nat\n")
            proc1 = self._run_certifier(b1, a1, ["ClassicC", "ModM"])
            self.assertEqual(proc1.returncode, 1, proc1.stderr)
            d1 = json.loads(proc1.stdout)
            self.assertEqual([h["module"] for h in d1["module_header_changes"]], ["ModM"])
            self.assertIn("myNat", {m["name"] for m in d1["modified"]})

            # 2. Dropping `module` from a declaration-free file is caught.
            b2 = root / "b2"
            a2 = root / "a2"
            self._compile(b2, "EmptyMod", "module\n")
            self._compile(a2, "EmptyMod", "-- classic empty\n")
            proc2 = self._run_certifier(b2, a2, ["EmptyMod"])
            self.assertEqual(proc2.returncode, 1, proc2.stderr)
            d2 = json.loads(proc2.stdout)
            self.assertEqual([h["module"] for h in d2["module_header_changes"]], ["EmptyMod"])

            # 3. Changing B from `public meta import A` to `import A` does NOT falsely flag A!
            b3 = root / "b3"
            a3 = root / "a3"
            mod_a = "module\npublic section\ndef aVal : Nat := 1\nend\n"
            self._compile(b3, "ModA", mod_a)
            self._compile(a3, "ModA", mod_a)
            self._compile(b3, "ModB", "module\npublic meta import ModA\npublic section\nend\n")
            self._compile(a3, "ModB", "module\nimport ModA\npublic section\nend\n")
            proc3 = self._run_certifier(b3, a3, ["ModA", "ModB"])
            self.assertEqual(proc3.returncode, 0, f"{proc3.stdout}{proc3.stderr}")
            d3 = json.loads(proc3.stdout)
            self.assertTrue(d3["certified"])
            self.assertEqual(d3["counts"]["modified"], 0)

    def test_isolation_freshness_sha256_symlink_escape_and_traversal(self) -> None:
        dep_src = "module\npublic section\ndef depVal : Nat := 1\nend\n"
        main_src = (
            "module\npublic import Dep\npublic section\n"
            "theorem ok : depVal = depVal := rfl\nend\n"
        )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "before"
            adir = root / "after"
            self._compile(bdir, "Dep", dep_src)
            self._compile(bdir, "Main", main_src)
            self._compile(adir, "Dep", dep_src)
            self._compile(adir, "Main", main_src)

            # Remove Dep.olean from `before` while polluting LEAN_PATH with `after`.
            for suffix in (".olean", ".olean.server", ".olean.private"):
                p = bdir / f"Dep{suffix}"
                if p.exists():
                    p.unlink()
            env_polluted = {**os.environ, "LEAN_PATH": str(adir)}
            proc_iso = self._run_certifier(bdir, adir, ["Main"], env=env_polluted)
            self.assertEqual(
                proc_iso.returncode,
                2,
                f"expected exit 2 on missing Dep.olean, got {proc_iso.returncode}:\n"
                f"{proc_iso.stdout}{proc_iso.stderr}",
            )

            # Stale imported dependency `Dep.lean` in flat `--no-lake` dir fails freshness!
            future_dep = (adir / "Dep.olean").stat().st_mtime + 10.0
            os.utime(adir / "Dep.lean", (future_dep, future_dep))
            snap_out = root / "stale.json"
            proc_stale_dep = self._capture_snapshot(adir, ["Main"], snap_out)
            self.assertEqual(proc_stale_dep.returncode, 2, proc_stale_dep.stderr)
            self.assertIn("stale", proc_stale_dep.stderr)
            proc_skip = self._capture_snapshot(adir, ["Main"], snap_out, "--no-build-check")
            self.assertEqual(proc_skip.returncode, 0, proc_skip.stderr)

            # SigSnapshot.lean rejects traversal, numeric segments, and escaping symlinks.
            for bad_input in ("/etc/Foo\n", "123\n", "Mod.456\n"):
                proc_trav = subprocess.run(
                    ["lean", "--run", str(SNAP_TOOL), str(adir)],
                    cwd=ROOT,
                    input=bad_input,
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                self.assertNotEqual(proc_trav.returncode, 0)
                self.assertIn("invalid module name", proc_trav.stderr)

            esc_dir = root / "esc"
            esc_dir.mkdir()
            (esc_dir / "Esc.olean").symlink_to(adir / "Dep.olean")
            proc_esc = subprocess.run(
                ["lean", "--run", str(SNAP_TOOL), str(esc_dir)],
                cwd=ROOT,
                input="Esc\n",
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(proc_esc.returncode, 0)
            self.assertIn("outside libDir", proc_esc.stderr)

            # Cross-check SigSnapshot.lean's pure-Lean SHA-256 against hashlib.sha256.
            vectors = ["", "a", "abc", "x" * 55, "x" * 56, "x" * 63, "x" * 64, "x" * 119, "λ∀→"]
            lean_check = (
                SNAP_TOOL.read_text(encoding="utf-8").split("unsafe def main")[0]
                + "\ndef main : IO Unit := do\n"
                + "".join(
                    f"  IO.println (CslibFrontierScripts.SigSnapshot.sha256 {json.dumps(v)})\n"
                    for v in vectors
                )
            )
            sha_file = root / "CheckSha.lean"
            sha_file.write_text(lean_check, encoding="utf-8")
            proc_sha = subprocess.run(
                ["lean", "--run", str(sha_file)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(proc_sha.returncode, 0, proc_sha.stderr)
            got = [line.strip() for line in proc_sha.stdout.splitlines() if line.strip()]
            expected = [hashlib.sha256(v.encode("utf-8")).hexdigest() for v in vectors]
            self.assertEqual(got, expected)

    def test_detects_binder_info_body_sorry_and_added_lemma(self) -> None:
        base_src = """\
module
public section
abbrev MyAlias := Nat
@[expose] def myFn (n : Nat) : Nat := n + 1
theorem id_thm {α : Type u} (x : α) : x = x := rfl
end
"""
        added_lem_src = base_src.replace(
            "end", "theorem zero_add_thm (n : Nat) : 0 + n = n := Nat.zero_add n\nend"
        )
        mutated_src = (
            "module\nprivate theorem sneaky (x : α) : x = x := by sorry\n"
            "public section\n"
            "abbrev MyAlias := Int\n"
            "def myFn (n : Nat) : Nat := n + 1\n"
            "theorem id_thm (α : Type u) (x : α) : x = x := sneaky x\n"
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "base"
            added_dir = root / "added"
            mut_dir = root / "mut"
            self._compile(bdir, "Mod", base_src)
            self._compile(added_dir, "Mod", added_lem_src)
            self._compile(mut_dir, "Mod", mutated_src)

            base_snap = root / "base.json"
            added_snap = root / "added.json"
            mut_snap = root / "mut.json"
            for d, out in ((bdir, base_snap), (added_dir, added_snap), (mut_dir, mut_snap)):
                r = self._capture_snapshot(d, ["Mod"], out)
                self.assertEqual(r.returncode, 0, r.stderr)

            rc_s, d_s = self._compare_snapshots_cli(base_snap, added_snap)
            self.assertEqual(rc_s, 1)
            self.assertEqual(d_s["counts"]["disallowed_added"], 1)

            rc_a, d_a = self._compare_snapshots_cli(
                base_snap, added_snap, "--allow-added-lemmas"
            )
            self.assertEqual(rc_a, 0, json.dumps(d_a, indent=2))
            self.assertEqual(d_a["counts"]["added_allowed"], 1)

            rc_m, d_m = self._compare_snapshots_cli(base_snap, mut_snap)
            self.assertEqual(rc_m, 1)
            mods = {m["name"]: m["reasons"] for m in d_m["modified"]}
            self.assertIn("MyAlias", mods)
            self.assertIn("myFn", mods)
            self.assertIn("id_thm", mods)
            self.assertTrue(any("exposed definition body" in r for r in mods["MyAlias"]))
            self.assertTrue(any("export visibility" in r for r in mods["myFn"]))
            self.assertTrue(any("kernel type changed" in r for r in mods["id_thm"]))
            self.assertEqual(d_m["counts"]["non_standard_axioms"], 1)


if __name__ == "__main__":
    unittest.main()
