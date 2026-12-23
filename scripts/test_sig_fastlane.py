#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit, workflow-wiring, and real Lean 4 tests for `scripts/ci/sig_fastlane.py` & `FastlaneAudit.lean`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github/workflows/lean_action_ci.yml"
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "ci"))

import sig_fastlane as sf  # noqa: E402


def _job_steps(text: str, job: str) -> list[dict]:
    """Parse top-level keys of each step in `job` without importing `test_full_check`."""
    lines = text.splitlines()
    start = lines.index(f"  {job}:") + 1
    end = next((i for i in range(start, len(lines)) if re.match(r"^  [A-Za-z0-9_-]+:\s*$", lines[i])), len(lines))
    job_lines = lines[start:end]
    step_key = re.compile(r"^      (- |  )([A-Za-z0-9_-]+):(?: (.*))?$")
    steps: list[dict] = []
    folded: set[tuple[int, str]] = set()
    current: dict | None = None
    key = None
    for line in job_lines[job_lines.index("    steps:") + 1:]:
        if not line.strip() or line.lstrip().startswith("#"):
            if key and current is not None and isinstance(current.get(key), list):
                current[key].append("")
            continue
        m = step_key.match(line)
        if m:
            if m[1] == "- ":
                current = {}
                steps.append(current)
            key, val = m[2], (m[3] or "")
            raw = val.strip()
            if raw in ("|", "|-", ">", ">-", ""):
                current[key] = []
                if raw.startswith(">"):
                    folded.add((len(steps) - 1, key))
            elif len(raw) >= 2 and raw[0] == raw[-1] and raw[0] in ("'", '"'):
                current[key] = raw[1:-1]
            else:
                current[key] = raw
            continue
        if (current is None or key is None or not isinstance(current.get(key), list)
                or len(line) - len(line.lstrip()) <= 8):
            raise ValueError(f"unparsed workflow line: {line!r}")
        current[key].append(line.strip())
    for idx, step in enumerate(steps):
        for k, v in step.items():
            if isinstance(v, list) and k != "env":
                step[k] = (" " if (idx, k) in folded else "\n").join(v).strip()
    return steps


def _git(cwd: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()


def _init_repo(repo: Path) -> None:
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")


def _clean_env(overrides: dict[str, str]) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GITHUB_")}
    env.update(overrides)
    return env


def _sample_snapshot(axioms: list[str] | None = None) -> dict:
    snap = sf.csu.Snapshot(
        modules=("CslibFrontier.Demo.A",),
        declarations=(
            sf.csu.DeclSig(
                module="CslibFrontier.Demo.A",
                name="Cslib.Demo.add_zero_right",
                kind="thm",
                exported_kind="axiom",
                reducibility="",
                level_params=(),
                level_count=0,
                type_pp="∀ n : Nat, n + 0 = n",
                kernel_type="forall n : Nat, Eq Nat (Nat.add n 0) n",
                exposed_body_hash="",
                axioms=tuple(sorted(axioms or ())),
            ),
        ),
    )
    return snap.to_dict()


def _sample_private_surface_raw(
    *,
    ref_thm_sig: str = "thm([0:],p(n,d,c(Nat),True))",
    priv_thm_sigs: dict[str, str] | None = None,
    priv_thm_full: dict[str, str] | None = None,
    pub_docs: dict[str, str] | None = None,
    priv_docs: dict[str, str] | None = None,
    non_meta_exts: dict[str, int] | None = None,
    dispatching_exts: list[str] | None = None,
) -> dict:
    sigs = (
        dict(priv_thm_sigs)
        if priv_thm_sigs is not None
        else {"_private.CslibFrontier.Demo.A.0.pick": ref_thm_sig}
    )
    fulls = (
        dict(priv_thm_full)
        if priv_thm_full is not None
        else {k: f"full({v})" for k, v in sigs.items()}
    )
    return {
        "imports": [{"module": "Init", "isExported": True, "isMeta": False, "importAll": False}],
        "extraConstNames": [],
        "nonThmConstants": {"Cslib.Demo.IsGood": "def([0:],R1,S,Prop,True)"},
        "referencedThmTypes": {"_private.CslibFrontier.Demo.A.0.pick": ref_thm_sig},
        "privateThmSignatures": sigs,
        "privateThmFull": fulls,
        "publicDocStrings": (
            dict(pub_docs) if pub_docs is not None else {"Cslib.Demo.IsGood": "plain:is good"}
        ),
        "privateDocStrings": (
            dict(priv_docs)
            if priv_docs is not None
            else {"_private.CslibFrontier.Demo.A.0.pick": "none"}
        ),
        "nonMetaPrivateExts": (
            dict(non_meta_exts)
            if non_meta_exts is not None
            else {"Lean.deprecatedModuleExt": 1}
        ),
        "dispatchingExts": list(dispatching_exts) if dispatching_exts is not None else [],
    }


def _write_fake_split_artifacts(
    lib_dir: Path,
    mod: str,
    *,
    olean: bytes = b"fake-olean-v1",
    priv: bytes = b"fake-priv-v1",
    ir: bytes | None = b"fake-ir-v1",
    ir_sig: bytes | None = b"fake-irsig-v1",
) -> None:
    base = lib_dir / Path(*mod.split("."))
    base.parent.mkdir(parents=True, exist_ok=True)
    Path(f"{base}.olean").write_bytes(olean)
    Path(f"{base}.olean.private").write_bytes(priv)
    if ir is not None:
        Path(f"{base}.ir").write_bytes(ir)
    if ir_sig is not None:
        Path(f"{base}.ir.sig").write_bytes(ir_sig)


class PurePythonFastLaneTests(unittest.TestCase):
    """Pure-Python tests that run in `source-checks` without requiring a Lean installation."""

    def test_discover_eligible_files_rejects_added_deleted_and_outside_paths(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\npublic theorem a : True := trivial\n")
            (repo / "CslibFrontier/Demo/Del.lean").write_text("module\npublic theorem d : True := trivial\n")
            (repo / "README.md").write_text("hi\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            (repo / "CslibFrontier/Demo/A.lean").write_text("module\npublic theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "proof edit")
            rels, mods, err = sf.discover_eligible_files(repo, base)
            self.assertIsNone(err)
            self.assertEqual(rels, ["CslibFrontier/Demo/A.lean"])
            self.assertEqual(mods, ["CslibFrontier.Demo.A"])

            (repo / "CslibFrontier/Demo/B.lean").write_text("module\npublic theorem b : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add B")
            _, _, err2 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err2)
            self.assertIn("non-modification", err2)

            _git(repo, "reset", "--hard", base)
            _git(repo, "rm", "CslibFrontier/Demo/Del.lean")
            _git(repo, "commit", "-m", "delete Del")
            _, _, err_del = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err_del)
            self.assertIn("non-modification", err_del)

            _git(repo, "reset", "--hard", base)
            (repo / "README.md").write_text("updated\n")
            _git(repo, "commit", "-am", "doc edit")
            _, _, err3 = sf.discover_eligible_files(repo, base)
            self.assertIsNotNone(err3)
            self.assertIn("outside CslibFrontier", err3)

    def test_find_import_all_clients_covers_all_scan_roots_and_guillemet_forms(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for d in ("CslibFrontier/Demo", "CslibFrontierTests/Demo", "scripts", "tools"):
                (repo / d).mkdir(parents=True)
            (repo / "CslibFrontier/Demo/A.lean").write_text("module\n")
            (repo / "CslibFrontier/Demo/CommentAndStr.lean").write_text(
                'module\n-- import all CslibFrontier.Demo.A\n'
                'def s := "import all CslibFrontier.Demo.A"\n'
            )
            (repo / "CslibFrontierTests/Demo/Plain.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/LineCommentSplit.lean").write_text(
                "module\nimport -- private helpers\n  all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/SameLineModule.lean").write_text(
                "module import all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/ChainedImport.lean").write_text(
                "module\nimport Init import all CslibFrontier.Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/GuillemetNoSpace.lean").write_text(
                "module\nimport all«CslibFrontier».Demo.A\n"
            )
            (repo / "CslibFrontierTests/Demo/BlockCommentNoSpace.lean").write_text(
                "module/-x-/import/-c-/all«CslibFrontier».Demo.A\n"
            )
            (repo / "scripts/CliClient.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            (repo / "tools/ToolClient.lean").write_text(
                "module\nimport all CslibFrontier.Demo.A\n"
            )
            hits, err = sf.find_import_all_clients(repo, ["CslibFrontier.Demo.A"])
            self.assertIsNone(err)
            self.assertEqual(
                hits,
                [
                    ("CslibFrontierTests/Demo/BlockCommentNoSpace.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/ChainedImport.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/GuillemetNoSpace.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/LineCommentSplit.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/Plain.lean", "CslibFrontier.Demo.A"),
                    ("CslibFrontierTests/Demo/SameLineModule.lean", "CslibFrontier.Demo.A"),
                    ("scripts/CliClient.lean", "CslibFrontier.Demo.A"),
                    ("tools/ToolClient.lean", "CslibFrontier.Demo.A"),
                ],
            )

    def test_artifact_and_private_surface_verification_detects_all_deltas(self):
        with tempfile.TemporaryDirectory() as td:
            lib = Path(td)
            mod = "CslibFrontier.Demo.A"
            (lib / "CslibFrontier/Demo").mkdir(parents=True)
            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"classic")
            _, err_classic = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNotNone(err_classic)
            self.assertIn(".olean.private", err_classic)

            _write_fake_split_artifacts(lib, mod)
            recs, err = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNone(err)
            payload = {"schema": 5, "modules": recs}
            (lib / "CslibFrontier/Demo/A.olean.private").write_bytes(b"different-private-proof")
            self.assertIsNone(sf.verify_exported_artifacts(lib, [mod], payload))

            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"mutated-olean")
            err_o = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_o)
            self.assertIn("exported .olean changed", err_o)

            (lib / "CslibFrontier/Demo/A.olean").write_bytes(b"fake-olean-v1")
            (lib / "CslibFrontier/Demo/A.ir").write_bytes(b"mutated-ir")
            err_ir = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_ir)
            self.assertIn("compiled .ir changed", err_ir)

            (lib / "CslibFrontier/Demo/A.ir").write_bytes(b"fake-ir-v1")
            (lib / "CslibFrontier/Demo/A.ir.sig").write_bytes(b"mutated-irsig")
            err_irs = sf.verify_exported_artifacts(lib, [mod], payload)
            self.assertIsNotNone(err_irs)
            self.assertIn("compiled .ir.sig changed", err_irs)

        # Classic-client `.olean.private` comparison checks.
        base_priv = {mod: sf._hash_private_surface_record(_sample_private_surface_raw())}
        same_priv = {mod: sf._hash_private_surface_record(_sample_private_surface_raw())}
        mismatch, priv_changed = sf.compare_private_surfaces([mod], base_priv, same_priv)
        self.assertIsNone(mismatch)
        self.assertFalse(priv_changed)

        # New unreferenced `let rec` private theorem -> passes surface lock, sets priv_changed=True.
        with_letrec = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(priv_thm_sigs={
                "_private.CslibFrontier.Demo.A.0.pick": "thm([0:],p(n,d,c(Nat),True))",
                "_private.CslibFrontier.Demo.A.0.hub.lr": "thm([0:],True)",
            }))
        }
        mismatch, priv_changed = sf.compare_private_surfaces([mod], base_priv, with_letrec)
        self.assertIsNone(mismatch)
        self.assertTrue(priv_changed)

        # Referenced `private theorem pick` type changed -> rejected!
        bad_ref = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                ref_thm_sig="thm([0:],p(n,d,c(Nat),False))"
            ))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], base_priv, bad_ref)
        self.assertIsNotNone(mismatch)
        self.assertIn("theorem type referenced by non-theorem definition", mismatch)

        # Private `simpExtension` entry added -> rejected!
        bad_ext = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                non_meta_exts={"Lean.deprecatedModuleExt": 1, "Lean.Meta.simpExtension": 1}
            ))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], base_priv, bad_ext)
        self.assertIsNotNone(mismatch)
        self.assertIn("non-metadata private EnvExtension", mismatch)

        # Count-preserving mutation or add-only shadowing when `dispatchingExts` is non-empty -> rejected!
        priv_ext_base = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                non_meta_exts={"Lean.deprecatedModuleExt": 1, "Lean.Meta.simpExtension": 1},
                dispatching_exts=["Lean.Meta.simpExtension"],
            ))
        }
        priv_ext_shadow = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                non_meta_exts={"Lean.deprecatedModuleExt": 1, "Lean.Meta.simpExtension": 1},
                dispatching_exts=["Lean.Meta.simpExtension"],
                priv_thm_sigs={
                    "_private.CslibFrontier.Demo.A.0.pick": "thm([0:],p(n,d,c(Nat),True))",
                    "_private.CslibFrontier.Demo.A.0.Inner.pick": "thm([0:],True)",
                },
            ))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], priv_ext_base, priv_ext_shadow)
        self.assertIsNotNone(mismatch)
        self.assertIn("dispatching EnvExtension", mismatch)

        # Even when `dispatchingExts` is empty, deleting or re-typing a pre-existing private theorem
        # is rejected (protects direct `_private.<Mod>.0.<thm>` lookups in classic clients).
        del_priv = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(priv_thm_sigs={}))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], base_priv, del_priv)
        self.assertIsNotNone(mismatch)
        self.assertIn("pre-existing private theorem signature changed or removed", mismatch)

        # Public or pre-existing private docstring deletion/mutation -> rejected!
        bad_pub_doc = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                pub_docs={"Cslib.Demo.IsGood": "none"}
            ))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], base_priv, bad_pub_doc)
        self.assertIsNotNone(mismatch)
        self.assertIn("resolved docstring on public/non-private declaration changed", mismatch)

        bad_priv_doc = {
            mod: sf._hash_private_surface_record(_sample_private_surface_raw(
                priv_docs={"_private.CslibFrontier.Demo.A.0.pick": "plain:mutated"}
            ))
        }
        mismatch, _ = sf.compare_private_surfaces([mod], base_priv, bad_priv_doc)
        self.assertIsNotNone(mismatch)
        self.assertIn("resolved docstring on pre-existing private declaration changed", mismatch)

    def test_prepare_fails_closed_exit_0_on_dirty_tree_or_missing_artifacts(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            a = repo / "CslibFrontier/Demo/A.lean"
            a.write_text("module\npublic theorem a : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            a.write_text("module\npublic theorem a : True := by trivial\n")
            _git(repo, "commit", "-am", "clean proof")
            gh_out = repo / "prep.out"
            rc = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out),
            ])
            self.assertEqual(rc, 0)
            self.assertIn("eligible=false", gh_out.read_text())

            a.write_text("module\npublic theorem a : True := sorry\n")
            gh_out2 = repo / "prep2.out"
            rc2 = sf.main([
                "prepare",
                "--root", str(repo),
                "--base", base,
                "--snapshot-out", str(repo / "snap.json"),
                "--modules-file", str(repo / "mods.txt"),
                "--github-output", str(gh_out2),
            ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("eligible=false", txt2)
            self.assertIn("uncommitted", txt2)

    def test_certify_checks_artifacts_private_surface_exact_axioms_and_oserror(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lib = root / ".lake/build/lib/lean"
            mod = "CslibFrontier.Demo.A"
            _write_fake_split_artifacts(lib, mod)
            recs, err = sf.snapshot_base_artifacts(lib, [mod])
            self.assertIsNone(err)
            before_priv = {mod: sf._hash_private_surface_record(_sample_private_surface_raw())}

            snap = root / "before.json"
            snap.write_text(
                json.dumps(_sample_snapshot(["Classical.choice", "propext", "Quot.sound"])),
                encoding="utf-8",
            )
            art = snap.with_suffix(".artifacts.json")
            art.write_text(
                json.dumps({"schema": 5, "modules": recs, "private_surface": before_priv}),
                encoding="utf-8",
            )
            mods_file = root / "mods.txt"
            mods_file.write_text(f"{mod}\n", encoding="utf-8")

            def _make_runner(after_payload: dict, ax_payload: dict, after_priv_raw: dict | None = None):
                priv_json = {
                    "ok": True,
                    "reason": "",
                    "modules": {mod: after_priv_raw or _sample_private_surface_raw()},
                }

                def _runner(cmd, **_kwargs):
                    if "snapshot-private" in cmd:
                        return subprocess.CompletedProcess(
                            args=cmd, returncode=0, stdout=json.dumps(priv_json) + "\n", stderr=""
                        )
                    if "--snapshot-out" in cmd:
                        out_path = Path(cmd[cmd.index("--snapshot-out") + 1])
                        out_path.write_text(json.dumps(after_payload), encoding="utf-8")
                        return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")
                    if "audit-axioms" in cmd:
                        return subprocess.CompletedProcess(
                            args=cmd, returncode=0, stdout=json.dumps(ax_payload) + "\n", stderr=""
                        )
                    raise AssertionError(f"unexpected subprocess cmd: {cmd}")
                return _runner

            # 1. All gates pass + new `let rec` private theorem -> certified=true & has_private_changes=true.
            gh_out = root / "gh_out.txt"
            summary = root / "notices.md"
            step_sum = root / "step.md"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot(["Classical.choice", "propext", "Quot.sound"]),
                    {"ok": True, "modules": 1, "constantsChecked": 7, "reason": "", "issues": []},
                    after_priv_raw=_sample_private_surface_raw(priv_thm_sigs={
                        "_private.CslibFrontier.Demo.A.0.pick": "thm([0:],p(n,d,c(Nat),True))",
                        "_private.CslibFrontier.Demo.A.0.hub.letrec_dup": "thm([0:],True)",
                    }),
                ),
            ):
                rc = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--summary-file", str(summary),
                    "--step-summary", str(step_sum),
                    "--github-output", str(gh_out),
                ])
            self.assertEqual(rc, 0)
            out1 = gh_out.read_text()
            self.assertIn("certified=true", out1)
            self.assertIn("has_private_changes=true", out1)
            self.assertIn("Signature-Lock Attestation", summary.read_text())
            self.assertIn("**7** full-module constant(s)", summary.read_text())
            self.assertIn(f"`{mod}`", step_sum.read_text())

            # 2. Axiom reduction (with identical fake .olean) -> rejected by Gate 2 exact-axiom check.
            gh_out2 = root / "gh_out2.txt"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot([]),
                    {"ok": True, "modules": 1, "constantsChecked": 7, "reason": "", "issues": []},
                ),
            ):
                rc2 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out2),
                ])
            self.assertEqual(rc2, 0)
            txt2 = gh_out2.read_text()
            self.assertIn("certified=false", txt2)
            self.assertIn("exact axiom set changed", txt2)

            # 3. Private non-standard axiom -> rejected by Gate 3 whole-module axiom audit.
            gh_out3 = root / "gh_out3.txt"
            with mock.patch.object(
                sf.subprocess,
                "run",
                side_effect=_make_runner(
                    _sample_snapshot(["Classical.choice", "propext", "Quot.sound"]),
                    {
                        "ok": False,
                        "modules": 1,
                        "constantsChecked": 7,
                        "reason": "1 non-standard axiom issue(s)",
                        "issues": [{"module": mod, "name": "_private.hidden", "axioms": ["sorryAx"]}],
                    },
                ),
            ):
                rc3 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out3),
                ])
            self.assertEqual(rc3, 0)
            txt3 = gh_out3.read_text()
            self.assertIn("certified=false", txt3)
            self.assertIn("whole-module private axiom audit failed", txt3)

            # 4. OSError launching subprocess -> fails closed with exit 0.
            gh_out4 = root / "gh_out4.txt"
            with mock.patch.object(sf.subprocess, "run", side_effect=OSError("spawn failed")):
                rc4 = sf.main([
                    "certify",
                    "--root", str(root),
                    "--before-snapshot", str(snap),
                    "--modules-file", str(mods_file),
                    "--github-output", str(gh_out4),
                ])
            self.assertEqual(rc4, 0)
            self.assertIn("certified=false", gh_out4.read_text())

    def test_lint_subcommand_delegates_to_quick_check_run_lint(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mods_file = root / "mods.txt"
            mods_file.write_text("CslibFrontier.Demo.A\nCslibFrontier.Demo.B\n", encoding="utf-8")
            with mock.patch.object(sf.quick_check, "run_lint", return_value=0) as mock_lint:
                rc = sf.main(["lint", "--root", str(root), "--modules-file", str(mods_file)])
            self.assertEqual(rc, 0)
            mock_lint.assert_called_once()
            passed_root, plan = mock_lint.call_args.args
            self.assertEqual(passed_root, root.resolve())
            self.assertEqual(plan.targets, ["CslibFrontier.Demo.A", "CslibFrontier.Demo.B"])
            self.assertEqual(
                plan.lint,
                {
                    "CslibFrontier.Demo.A": ["CslibFrontier.Demo.A"],
                    "CslibFrontier.Demo.B": ["CslibFrontier.Demo.B"],
                },
            )

    def test_helper_exes_match_declared_lakefile_targets(self):
        cfg = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        declared_exes = {
            exe["name"]
            for exe in cfg.get("lean_exe", [])
            if isinstance(exe, dict) and isinstance(exe.get("name"), str)
        }
        self.assertTrue(set(sf.HELPER_EXES).issubset(declared_exes), declared_exes)

    def test_workflow_wires_fastlane_fail_closed_only_on_pr(self):
        wf = (ROOT / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        self.assertIn("id: sig-fastlane-prep", wf)
        self.assertIn("id: build-fastlane", wf)
        self.assertIn("id: sig-fastlane-certify", wf)
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", wf)
        self.assertIn("vars.DISABLE_SIG_FASTLANE", wf)
        self.assertIn("vars.FORCE_FULL_CI", wf)
        self.assertIn("steps.sig-fastlane-certify.outputs.certified != 'true'", wf)
        self.assertIn("steps.sig-fastlane-certify.outputs.has_private_changes == 'true'", wf)
        self.assertIn("scripts/test_sig_fastlane.py", wf)


@unittest.skipUnless(
    shutil.which("lake") and shutil.which("lean"),
    "requires Lean 4 / Lake installation",
)
class RealLeanFastLaneTests(unittest.TestCase):
    """End-to-end Lean 4.37.0 tests covering AST allowlist, exported + private locks, and axioms."""

    def _setup_lake_repo(self, repo: Path) -> None:
        _init_repo(repo)
        (repo / "lean-toolchain").write_text(
            (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        (repo / "lakefile.toml").write_text(
            'name = "demo"\n'
            'defaultTargets = ["CslibFrontier"]\n'
            '[[lean_lib]]\n'
            'name = "CslibFrontier"\n'
            'roots = []\n'
            'globs = ["CslibFrontier.+"]\n'
            '[[lean_lib]]\n'
            'name = "CslibFrontierTests"\n'
            'roots = []\n'
            'globs = ["CslibFrontierTests.+"]\n'
            'allowNonModules = true\n',
            encoding="utf-8",
        )
        (repo / "scripts").mkdir()
        for rel in (
            "scripts/FastlaneAudit.lean",
            "scripts/SigSnapshot.lean",
            "scripts/check_sig_unchanged.py",
            "scripts/lean_outputs.py",
            "scripts/lean_source.py",
        ):
            shutil.copy2(ROOT / rel, repo / rel)

    def test_end_to_end_soundness_classic_clients_letrec_import_all_and_attacks(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup_lake_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)
            (repo / "CslibFrontierTests/Demo").mkdir(parents=True)
            syn = repo / "CslibFrontier/Demo/Syn.lean"
            hub = repo / "CslibFrontier/Demo/Hub.lean"
            client = repo / "CslibFrontier/Demo/Client.lean"
            classic_test = repo / "CslibFrontierTests/Demo/ClassicClient.lean"

            syn.write_text(
                "module\n"
                "public section\n"
                'syntax:max atomic("|" noWs) term:max : term\n'
                "macro_rules | `(|$x) => `($x)\n"
                "end\n",
                encoding="utf-8",
            )
            base_hub = (
                "module\n"
                "public import CslibFrontier.Demo.Syn\n"
                "meta import Lean\n"
                "public def f (n : Nat) : Nat := 0 + n\n"
                "public def g (n : Nat) : Nat := n\n"
                "public theorem f_to_g (n : Nat) : f n = g n := by\n"
                "  unfold f g; exact Nat.zero_add n\n"
                "private theorem pick : ∃ n : Nat, n = 1 := ⟨1, rfl⟩\n"
                "public def IsGood (m : Nat) : Prop := m = Classical.choose pick\n"
                "public noncomputable def chosen : Nat := Classical.choose pick\n"
                "private theorem priv_f_to_g (n : Nat) : f n = g n := Nat.zero_add n\n"
                "public theorem add_zero_right (n : Nat) :\n"
                "    |n = n → ∀ (a : Nat), match a with | 0 => n + 0 = n | _ => n + 0 = n := by\n"
                "  intro _ a; cases a <;> exact Nat.add_zero n\n"
                "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                "  cases Classical.em (n = 0) <;> exact Nat.add_zero n\n"
            )
            hub.write_text(base_hub, encoding="utf-8")
            client.write_text(
                "module\n"
                "public import CslibFrontier.Demo.Hub\n"
                "public theorem client_use (n : Nat) (h : f n = 7) : f (n + 0) = 7 := by\n"
                "  have _ := add_zero_right n rfl (a := 0)\n"
                "  simp; exact h\n",
                encoding="utf-8",
            )
            # Classic (non-module) test observing `.olean.private` of Hub via plain `import`.
            classic_test.write_text(
                "import CslibFrontier.Demo.Hub\n"
                "example : IsGood (Classical.choose (⟨1, rfl⟩ : ∃ n : Nat, n = 1)) := rfl\n"
                "example : chosen = Classical.choose (⟨1, rfl⟩ : ∃ n : Nat, n = 1) := rfl\n"
                "theorem classic_use_f (n : Nat) (h : f n = 7) : f (n + 0) = 7 := by\n"
                "  simp; exact h\n",
                encoding="utf-8",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base")
            base = _git(repo, "rev-parse", "HEAD")

            subprocess.run(
                ["lake", "build", "CslibFrontier", "CslibFrontierTests"],
                cwd=repo, check=True, capture_output=True,
            )
            client_olean = repo / ".lake/build/lib/lean/CslibFrontier/Demo/Client.olean"
            client_mtime_before = client_olean.stat().st_mtime_ns

            # 1. Valid proof-body refactor: changes `pick`'s proof (preserving type `∃ n, n = 1`),
            #    adds a `let rec` theorem inside `add_zero_right` -> certified=true,
            #    `has_private_changes=true` on BOTH prepare & certify (Finding 3!),
            #    Client.olean NOT rebuilt, and ClassicClient still builds cleanly!
            hub.write_text(
                base_hub
                .replace(
                    "private theorem pick : ∃ n : Nat, n = 1 := ⟨1, rfl⟩",
                    "private theorem pick : ∃ n : Nat, n = 1 := by refine ⟨1, ?_⟩; rfl",
                )
                .replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "let rec sneaky_dup (k : Nat) : k + 0 = k := Nat.add_zero k\n"
                    "  intro _ a; cases a <;> exact sneaky_dup n",
                ),
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "valid refactor with let rec and proof-irrelevant pick")

            snap = repo / "sig-before.json"
            mods_file = repo / "sig-modules.txt"
            prep_out = repo / "prep.out"
            cert_out = repo / "cert.out"
            notices = repo / "notices.md"

            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base,
                "--snapshot-out", str(snap), "--modules-file", str(mods_file),
                "--github-output", str(prep_out),
            ]), 0)
            prep_txt = prep_out.read_text()
            self.assertIn("eligible=true", prep_txt)
            self.assertIn("has_private_changes=true", prep_txt)

            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            self.assertEqual(client_olean.stat().st_mtime_ns, client_mtime_before)

            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--summary-file", str(notices),
                "--github-output", str(cert_out),
            ]), 0)
            cert_txt = cert_out.read_text()
            self.assertIn("certified=true", cert_txt)
            self.assertIn("has_private_changes=true", cert_txt)
            self.assertIn("Signature-Lock Attestation", notices.read_text())

            # 2. Findings 1a & 1b (rev-delta-19183-r4): changing `private theorem pick` from `n = 1`
            #    to `n = 2` leaves `.olean`/`.ir`/`.ir.sig` bit-identical while breaking ClassicClient.
            #    `certify` Gate 1b (`snapshot-private` `referencedThmTypes`) MUST reject it!
            hub.write_text(
                base_hub.replace(
                    "private theorem pick : ∃ n : Nat, n = 1 := ⟨1, rfl⟩",
                    "private theorem pick : ∃ n : Nat, n = 2 := ⟨2, rfl⟩",
                ),
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_1ab = repo / "cert_1ab.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_1ab),
            ]), 0)
            txt_1ab = cert_1ab.read_text()
            self.assertIn("certified=false", txt_1ab)
            self.assertIn(".olean.private changed", txt_1ab)

            # 3. Finding 1c (rev-delta-19183-r4): `run_tac addSimpTheorem` on `priv_f_to_g` under
            #    `set_option Elab.async false in` writes ONLY to `.olean.private`, leaving
            #    `.olean`/`.ir`/`.ir.sig` bit-identical. `certify` Gate 1b (`nonMetaPrivateExts`)
            #    MUST reject it even if `prepare` were bypassed!
            hub.write_text(
                base_hub.replace(
                    "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                    "  cases Classical.em (n = 0) <;> exact Nat.add_zero n",
                    "set_option Elab.async false in\n"
                    "public theorem classical_zero (n : Nat) : n + 0 = n := by\n"
                    "  run_tac do\n"
                    "    let env ← Lean.getEnv\n"
                    "    let privName := Lean.mkPrivateName env `priv_f_to_g\n"
                    "    Lean.Meta.addSimpTheorem Lean.Meta.simpExtension privName true false .global 10000\n"
                    "  cases Classical.em (n = 0) <;> exact Nat.add_zero n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_1c = repo / "cert_1c.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_1c),
            ]), 0)
            txt_1c = cert_1c.read_text()
            self.assertIn("certified=false", txt_1c)
            self.assertIn("non-metadata private EnvExtension", txt_1c)

            # 4. Attack 1c from R3: hidden `native_decide` inside `s!"{...}"` in unreachable private
            #    theorem is caught by BOTH Gate 1b (`nonThmConstants` sees the private `.axiomInfo`)
            #    AND Gate 3 (`audit-axioms`), while hidden `sorry` (with `--wfail` bypassed) is
            #    caught directly by Gate 3 (`audit-axioms`)!
            hub.write_text(
                base_hub
                + '\nset_option trustEvalAsAxioms true in\n'
                + 'private theorem hidden_native : True := by\n'
                + '  have _ : String := s!"{(let _ : 1 + 1 = 2 := (by native_decide); (0 : Nat))}"\n'
                + '  trivial\n',
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_native = repo / "cert_native.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_native),
            ]), 0)
            txt_native = cert_native.read_text()
            self.assertIn("certified=false", txt_native)
            ax_ok, ax_reason, _ = sf.audit_module_axioms_with_lean(
                repo, ["CslibFrontier.Demo.Hub"], lib_dir=repo / ".lake/build/lib/lean"
            )
            self.assertFalse(ax_ok)
            self.assertIn("native_decide", ax_reason)

            # 5. Axiom reduction -> rejected by `certify` (exported `.olean` `exportedAxiomsExt`).
            hub.write_text(
                base_hub.replace(
                    "cases Classical.em (n = 0) <;> exact Nat.add_zero n",
                    "exact Nat.add_zero n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(mods_file)]), 0)
            cert_shrink = repo / "cert_shrink.out"
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(snap),
                "--modules-file", str(mods_file), "--github-output", str(cert_shrink),
            ]), 0)
            self.assertIn("certified=false", cert_shrink.read_text())

            # 6. Batch-verify ALL source-level bypass attacks in FastlaneAudit.lean `audit-source`:
            #    R3 attacks (1a/1b/2a/2b/3/where_attr) + R4 attacks (1c run_tac, Elab.async,
            #    `#exit` + trailing junk, `let rec @[simp high]`).
            hub.write_text(base_hub, encoding="utf-8")
            subprocess.run(["lake", "build", "CslibFrontier.Demo.Hub"], cwd=repo, check=True, capture_output=True)

            source_attacks = {
                "1a_guillemet_comment": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "have «/-» : True := trivial\n  intro _ a; cases a <;> exact Nat.add_zero n\n"
                    "attribute [simp high] f_to_g\nprivate theorem «-/» : True := trivial",
                ),
                "1a_guillemet_quote": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    'have «"» : True := trivial\n  intro _ a; cases a <;> exact Nat.add_zero n\n'
                    'attribute [simp high] f_to_g\nprivate theorem «"» : True := trivial',
                ),
                "1b_interp_quote_parity": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    'have _ : String := s!"{\'"\'}"\n  intro _ a; cases a <;> exact Nat.add_zero n\n'
                    'attribute [simp high] f_to_g\nprivate theorem _close : True := by\n'
                    '  have _ : Char := \'"\'\n  trivial',
                ),
                "2a_indented_deprecated_module": (
                    base_hub + '  deprecated_module "moved" (since := "2026-12-20")\n'
                ),
                "2b_indented_run_elab": (
                    base_hub
                    + "  run_elab Lean.Meta.addSimpTheorem Lean.Meta.simpExtension `f_to_g true false .global 10000\n"
                ),
                "3_pipe_before_match_binder_rename": base_hub.replace(
                    "∀ (a : Nat), match a", "∀ (b : Nat), match b"
                ).replace("intro _ a; cases a", "intro _ b; cases b"),
                "where_attribute_smuggle": base_hub.replace(
                    "exact Nat.add_zero n",
                    "exact aux n\nwhere\n  @[simp] aux (m : Nat) : m + 0 = m := Nat.add_zero m",
                    1,
                ),
                "letrec_attribute_smuggle": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "let rec @[simp high] aux (m : Nat) : m + 0 = m := Nat.add_zero m\n"
                    "  intro _ a; cases a <;> exact aux n",
                ),
                "run_tac_in_proof": base_hub.replace(
                    "intro _ a; cases a <;> exact Nat.add_zero n",
                    "run_tac pure ()\n  intro _ a; cases a <;> exact Nat.add_zero n",
                ),
                "elab_async_option": (
                    base_hub.replace(
                        "public theorem classical_zero",
                        "set_option Elab.async false in\npublic theorem classical_zero",
                    )
                ),
                "tactic_elab_async_option": (
                    base_hub.replace(
                        "intro _ a; cases a <;> exact Nat.add_zero n",
                        "set_option Elab.async false in\n  intro _ a; cases a <;> exact Nat.add_zero n",
                    )
                ),
                "term_elab_async_option": (
                    base_hub.replace(
                        "intro _ a; cases a <;> exact Nat.add_zero n",
                        "intro _ a; cases a <;> exact (set_option Elab.async false in Nat.add_zero n)",
                    )
                ),
                "hash_exit_trailing_command": (
                    base_hub + "\n#exit\nattribute [simp high] f_to_g\n"
                ),
            }
            lib_dir = repo / ".lake/build/lib/lean"
            spec = []
            for tag, mutated in source_attacks.items():
                bf = repo / f"atk_{tag}_base.lean"
                hf = repo / f"atk_{tag}_head.lean"
                bf.write_text(base_hub, encoding="utf-8")
                hf.write_text(mutated, encoding="utf-8")
                spec.append({"module": f"CslibFrontier.Demo.Atk_{tag}", "baseFile": str(bf), "headFile": str(hf)})
            spec_path = repo / "atk_spec.json"
            spec_path.write_text(json.dumps(spec), encoding="utf-8")
            atk_proc = subprocess.run(
                ["lake", "env", "lean", "--run", str(repo / "scripts/FastlaneAudit.lean"),
                 "audit-source", "--lib-dir", str(lib_dir), str(spec_path)],
                cwd=repo, capture_output=True, text=True,
            )
            self.assertEqual(
                atk_proc.returncode, 0, f"stdout={atk_proc.stdout}\nstderr={atk_proc.stderr}"
            )
            atk_payload = json.loads(atk_proc.stdout.strip().splitlines()[-1])
            self.assertFalse(atk_payload["ok"])
            self.assertEqual(len(atk_payload["results"]), len(source_attacks))
            for tag, item in zip(source_attacks.keys(), atk_payload["results"]):
                self.assertFalse(item["ok"], f"attack {tag} bypassed FastlaneAudit audit-source!")

            # 7. Finding 2 (rev-delta-19183-r4): whitespace-free `import all«Mod»` AND
            #    `import/-c-/all«Mod»` rejected at `prepare` AND by `check-import-all`!
            _git(repo, "reset", "--hard", base)
            client.write_text(
                "module\n"
                "import/-c-/all«CslibFrontier».Demo.Hub\n"
                "public theorem client_use (n : Nat) : f n = g n := priv_f_to_g n\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "client uses import/-c-/all«Mod»")
            base_all = _git(repo, "rev-parse", "HEAD")
            hub.write_text(base_hub + "\n-- comment\n", encoding="utf-8")
            _git(repo, "commit", "-am", "hub comment edit with guillemet import-all client")
            prep_all = repo / "prep_all.out"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_all,
                "--snapshot-out", str(repo / "snap_all.json"),
                "--modules-file", str(repo / "mods_all.txt"),
                "--github-output", str(prep_all),
            ]), 0)
            prep_all_txt = prep_all.read_text()
            self.assertIn("eligible=false", prep_all_txt)
            self.assertIn("import all", prep_all_txt)

            # Also test Lean-native `check_import_all_with_lean` directly on the guillemet client!
            lean_hits, lean_err = sf.check_import_all_with_lean(
                repo, ["CslibFrontier.Demo.Hub"], [client]
            )
            self.assertIsNone(lean_err)
            self.assertEqual(lean_hits, [("CslibFrontier/Demo/Client.lean", "CslibFrontier.Demo.Hub")])

    def test_private_env_extension_exploits_and_shadowing_all_rejected(self):
        """Regression test for all 7 rev-delta-19183-r5 count-preserving private EnvExtension exploits."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup_lake_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)

            # Custom `register_simp_attr` defining `my_simps` (mirrors repo custom simp sets).
            (repo / "CslibFrontier/Demo/CustomAttr.lean").write_text(
                "module\npublic meta import Lean\npublic section\nregister_simp_attr my_simps\nend\n",
                encoding="utf-8",
            )

            common_defs = (
                "public def f (n : Nat) : Nat := 0 + n\n"
                "public def g (n : Nat) : Nat := n\n"
                "public def h (n : Nat) : Nat := n + 0\n"
                "public theorem pub_ok (n : Nat) : n + 0 = n := by exact Nat.add_zero n\n"
            )
            bases = {
                "Ex1Simp": (
                    "module\n" + common_defs
                    + "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n\n"
                    + "attribute [simp] priv_lem\n"
                ),
                "Ex2ScopedSimp": (
                    "module\n" + common_defs
                    + "namespace MyNS\n"
                    + "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n\n"
                    + "attribute [scoped simp] priv_lem\n"
                    + "end MyNS\n"
                ),
                "Ex3Grind": (
                    "module\n" + common_defs
                    + "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n\n"
                    + "attribute [grind =] priv_lem\n"
                ),
                "Ex4GrindPat": (
                    "module\n" + common_defs
                    + "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n\n"
                    + "grind_pattern priv_lem => f n\n"
                ),
                "Ex5Inst": (
                    "module\n" + common_defs
                    + "public class MyFlag (n : Nat) : Prop where\n  ok : True\n"
                    + "private theorem priv_inst : MyFlag 0 := ⟨trivial⟩\n"
                    + "attribute [instance] priv_inst\n"
                ),
                "Ex6CustomSimp": (
                    "module\npublic import CslibFrontier.Demo.CustomAttr\n" + common_defs
                    + "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n\n"
                    + "attribute [my_simps] priv_lem\n"
                ),
                "Ex7Shadow": (
                    "module\n" + common_defs
                    + "namespace Outer\n"
                    + "private theorem helper (n : Nat) : h n = g n := Nat.add_zero n\n"
                    + "namespace Inner\n"
                    + "attribute [simp] helper\n"
                    + "end Inner\n"
                    + "end Outer\n"
                ),
            }
            for name, src in bases.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base private-ext cases")
            base_sha = _git(repo, "rev-parse", "HEAD")

            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            lib_dir = repo / ".lake/build/lib/lean"

            # Positive control: editing ONLY `pub_ok` in `Ex1Simp` (leaving `priv_lem` untouched)
            # still certifies cleanly!
            (repo / "CslibFrontier/Demo/Ex1Simp.lean").write_text(
                bases["Ex1Simp"].replace(
                    "public theorem pub_ok (n : Nat) : n + 0 = n := by exact Nat.add_zero n",
                    "public theorem pub_ok (n : Nat) : n + 0 = n := by\n  have hp := Nat.add_zero n\n  exact hp",
                ),
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "public-only proof edit in Ex1Simp")
            pos_snap = repo / "pos.json"
            pos_mods = repo / "pos.mods"
            pos_prep = repo / "pos.prep"
            pos_cert = repo / "pos.cert"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_sha,
                "--snapshot-out", str(pos_snap), "--modules-file", str(pos_mods),
                "--github-output", str(pos_prep),
            ]), 0)
            self.assertIn("eligible=true", pos_prep.read_text())
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(pos_mods)]), 0)
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(pos_snap),
                "--modules-file", str(pos_mods), "--github-output", str(pos_cert),
            ]), 0)
            self.assertIn("certified=true", pos_cert.read_text())

            # Restore base build and capture pre-build private surfaces for all 7 modules in one call.
            _git(repo, "reset", "--hard", base_sha)
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            all_mods = [f"CslibFrontier.Demo.{n}" for n in bases]
            before_priv, err = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err)

            # Apply all 7 count-preserving mutations and rebuild in one parallel Lake invocation.
            mutations = {
                "Ex1Simp": bases["Ex1Simp"].replace(
                    "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n",
                    "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n",
                ),
                "Ex2ScopedSimp": bases["Ex2ScopedSimp"].replace(
                    "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n",
                    "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n",
                ),
                "Ex3Grind": bases["Ex3Grind"].replace(
                    "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n",
                    "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n",
                ),
                "Ex4GrindPat": bases["Ex4GrindPat"].replace(
                    "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n",
                    "private theorem priv_lem (n : Nat) : f n = h n := by unfold f h; rw [Nat.zero_add, Nat.add_zero]",
                ),
                "Ex5Inst": bases["Ex5Inst"].replace(
                    "private theorem priv_inst : MyFlag 0 := ⟨trivial⟩",
                    "private theorem priv_inst : MyFlag 1 := ⟨trivial⟩",
                ),
                "Ex6CustomSimp": bases["Ex6CustomSimp"].replace(
                    "private theorem priv_lem (n : Nat) : f n = g n := Nat.zero_add n",
                    "private theorem priv_lem (n : Nat) : h n = g n := Nat.add_zero n",
                ),
                "Ex7Shadow": bases["Ex7Shadow"].replace(
                    "namespace Inner\nattribute [simp] helper",
                    "namespace Inner\nprivate theorem helper (n : Nat) : f n = g n := Nat.zero_add n\nattribute [simp] helper",
                ),
            }
            for name, src in mutations.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            after_priv, err2 = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err2)

            for mod in all_mods:
                self.assertTrue(before_priv[mod]["dispatchingExts"], f"{mod} missing dispatchingExts!")
                mismatch, _ = sf.compare_private_surfaces([mod], {mod: before_priv[mod]}, {mod: after_priv[mod]})
                self.assertIsNotNone(mismatch, f"exploit {mod} bypassed dispatching-ext lock!")
                self.assertIn("dispatching EnvExtension", mismatch)

    def test_uniform_export_summary_and_direct_private_exploits_all_rejected(self):
        """Regression test for all 7+1 rev-delta-19183-r6 uniform-export, summary, and direct-_private exploits."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup_lake_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)

            # Custom uniform-export SimpleScopedEnvExtensions (mirroring ValidProg/PositivityLemma)
            # and a fixed-size summary PersistentEnvExtension (exp=1, srv=1, priv=1).
            (repo / "CslibFrontier/Demo/CustomExts.lean").write_text(
                "module\n"
                "public meta import Lean\n"
                "public meta section\n"
                "open Lean Meta\n"
                "initialize myNameExt : SimpleScopedEnvExtension Name (Array Name) ←\n"
                "  registerSimpleScopedEnvExtension {\n"
                "    initial := #[]\n"
                "    addEntry := fun s n => s.push n\n"
                "  }\n"
                "initialize registerBuiltinAttribute {\n"
                "  name := `my_name_rule\n"
                "  descr := \"uniform-export name-list attr\"\n"
                "  add := fun decl _ kind => myNameExt.add decl kind\n"
                "}\n"
                "initialize myDiscrExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Name) (DiscrTree Name) ←\n"
                "  registerSimpleScopedEnvExtension {\n"
                "    initial := {}\n"
                "    addEntry := fun s (ks, n) => s.insertKeyValue ks n\n"
                "  }\n"
                "initialize registerBuiltinAttribute {\n"
                "  name := `my_discr_rule\n"
                "  descr := \"uniform-export discr-tree attr\"\n"
                "  add := fun decl _ kind => do\n"
                "    let info ← getConstInfo decl\n"
                "    let (ks, _) ← MetaM.run' do\n"
                "      let (_, _, body) ← forallMetaTelescopeReducing info.type\n"
                "      pure (← DiscrTree.mkPath body, ())\n"
                "    myDiscrExt.add (ks, decl) kind\n"
                "}\n"
                "initialize mySummaryExt : PersistentEnvExtension (Array Name) Name (Array Name) ←\n"
                "  registerPersistentEnvExtension {\n"
                "    mkInitial := pure #[]\n"
                "    addImportedFn := fun _ => pure #[]\n"
                "    addEntryFn := fun s n => s.push n\n"
                "    exportEntriesFnEx := fun _ s => {\n"
                "      exported := #[#[]],\n"
                "      server := #[s],\n"
                "      «private» := #[s],\n"
                "    }\n"
                "  }\n"
                "initialize registerBuiltinAttribute {\n"
                "  name := `my_summary_rule\n"
                "  descr := \"fixed-size summary PersistentEnvExtension\"\n"
                "  add := fun decl _ _ => modifyEnv fun env => mySummaryExt.addEntry env decl\n"
                "}\n"
                "end\n",
                encoding="utf-8",
            )

            pub_ok = "public theorem pub_ok (n : Nat) : n + 0 = n := by exact Nat.add_zero n\n"
            bases = {
                "Ex1Symm": (
                    "module\n" + pub_ok
                    + "public inductive MyRel : Nat → Nat → Prop | mk (a b : Nat) : MyRel a b\n"
                    + "private theorem priv_symm {a b : Nat} (_h : MyRel a b) : MyRel b a := .mk b a\n"
                    + "attribute [symm] priv_symm\n"
                ),
                "Ex2ScopedSymm": (
                    "module\n" + pub_ok
                    + "public inductive MyRel : Nat → Nat → Prop | mk (a b : Nat) : MyRel a b\n"
                    + "namespace MyNS\n"
                    + "private theorem priv_symm {a b : Nat} (_h : MyRel a b) : MyRel b a := .mk b a\n"
                    + "attribute [scoped symm] priv_symm\n"
                    + "end MyNS\n"
                ),
                "Ex3Refl": (
                    "module\n" + pub_ok
                    + "public inductive MyRel : Nat → Nat → Prop | mk (a : Nat) : MyRel a a\n"
                    + "private theorem priv_refl (a : Nat) : MyRel a a := .mk a\n"
                    + "attribute [refl] priv_refl\n"
                ),
                "Ex4Ext": (
                    "module\n" + pub_ok
                    + "public structure Box where val : Nat\n"
                    + "private theorem priv_ext {a b : Box} (h : a.val = b.val) : a = b := by\n"
                    + "  cases a; cases b; cases h; rfl\n"
                    + "attribute [ext] priv_ext\n"
                ),
                "Ex5NameExt": (
                    "module\npublic import CslibFrontier.Demo.CustomExts\n" + pub_ok
                    + "public inductive TagA : Nat → Prop | mk (a : Nat) : TagA a\n"
                    + "public inductive TagB : Nat → Prop | mk (a : Nat) : TagB a\n"
                    + "private theorem priv_vp (a : Nat) : TagA a := .mk a\n"
                    + "attribute [my_name_rule] priv_vp\n"
                ),
                "Ex6DiscrExt": (
                    "module\npublic import CslibFrontier.Demo.CustomExts\n" + pub_ok
                    + "public inductive TagA : Nat → Prop | mk (a : Nat) : TagA a\n"
                    + "private theorem priv_pos (a : Nat) : TagA a := .mk a\n"
                    + "attribute [my_discr_rule] priv_pos\n"
                ),
                "Ex7SummaryShadow": (
                    "module\npublic import CslibFrontier.Demo.CustomExts\n" + pub_ok
                    + "public inductive TagA : Nat → Prop | mk (a : Nat) : TagA a\n"
                    + "public inductive TagB : Nat → Prop | mk (a : Nat) : TagB a\n"
                    + "namespace Outer\n"
                    + "private theorem helper (a : Nat) : TagA a := .mk a\n"
                    + "namespace Inner\n"
                    + "attribute [my_summary_rule] helper\n"
                    + "end Inner\n"
                    + "end Outer\n"
                ),
                "Ex8DirectPrivate": (
                    "module\n" + pub_ok
                    + "private theorem bare_priv (n : Nat) : n + 0 = n := by exact Nat.add_zero n\n"
                ),
            }
            for name, src in bases.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base uniform-export and summary ext cases")
            base_sha = _git(repo, "rev-parse", "HEAD")

            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            lib_dir = repo / ".lake/build/lib/lean"

            # Positive control: editing ONLY `pub_ok` in `Ex1Symm` (leaving `priv_symm` untouched)
            # still certifies cleanly!
            (repo / "CslibFrontier/Demo/Ex1Symm.lean").write_text(
                bases["Ex1Symm"].replace(
                    pub_ok,
                    "public theorem pub_ok (n : Nat) : n + 0 = n := by\n  have h := Nat.add_zero n\n  exact h\n",
                ),
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "public-only proof edit in Ex1Symm")
            pos_snap = repo / "pos6.json"
            pos_mods = repo / "pos6.mods"
            pos_prep = repo / "pos6.prep"
            pos_cert = repo / "pos6.cert"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_sha,
                "--snapshot-out", str(pos_snap), "--modules-file", str(pos_mods),
                "--github-output", str(pos_prep),
            ]), 0)
            self.assertIn("eligible=true", pos_prep.read_text())
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(pos_mods)]), 0)
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(pos_snap),
                "--modules-file", str(pos_mods), "--github-output", str(pos_cert),
            ]), 0)
            self.assertIn("certified=true", pos_cert.read_text())

            # Restore base build and capture pre-build private surfaces for all 8 modules in one call.
            _git(repo, "reset", "--hard", base_sha)
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            all_mods = [f"CslibFrontier.Demo.{n}" for n in bases]
            before_priv, err = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err)

            mutations = {
                "Ex1Symm": bases["Ex1Symm"].replace(
                    "private theorem priv_symm {a b : Nat} (_h : MyRel a b) : MyRel b a := .mk b a",
                    "private theorem priv_symm {a b : Nat} (_hx : a = 0) (_h : MyRel a b) : MyRel b a := .mk b a",
                ),
                "Ex2ScopedSymm": bases["Ex2ScopedSymm"].replace(
                    "private theorem priv_symm {a b : Nat} (_h : MyRel a b) : MyRel b a := .mk b a",
                    "private theorem priv_symm {a b : Nat} (_hx : a = 0) (_h : MyRel a b) : MyRel b a := .mk b a",
                ),
                "Ex3Refl": bases["Ex3Refl"].replace(
                    "private theorem priv_refl (a : Nat) : MyRel a a := .mk a",
                    "private theorem priv_refl (a : Nat) (_hx : a = 0) : MyRel a a := .mk a",
                ),
                "Ex4Ext": bases["Ex4Ext"].replace(
                    "private theorem priv_ext {a b : Box} (h : a.val = b.val) : a = b := by\n"
                    "  cases a; cases b; cases h; rfl",
                    "private theorem priv_ext {a b : Box} (h : b.val = a.val) : a = b := by\n"
                    "  cases a; cases b; cases h; rfl",
                ),
                "Ex5NameExt": bases["Ex5NameExt"].replace(
                    "private theorem priv_vp (a : Nat) : TagA a := .mk a",
                    "private theorem priv_vp (a : Nat) : TagB a := .mk a",
                ),
                "Ex6DiscrExt": bases["Ex6DiscrExt"].replace(
                    "private theorem priv_pos (a : Nat) : TagA a := .mk a",
                    "private theorem priv_pos (a : Nat) (_hx : a = 0) : TagA a := .mk a",
                ),
                "Ex7SummaryShadow": bases["Ex7SummaryShadow"].replace(
                    "namespace Inner\nattribute [my_summary_rule] helper",
                    "namespace Inner\nprivate theorem helper (a : Nat) : TagB a := .mk a\nattribute [my_summary_rule] helper",
                ),
                "Ex8DirectPrivate": bases["Ex8DirectPrivate"].replace(
                    "private theorem bare_priv (n : Nat) : n + 0 = n := by exact Nat.add_zero n",
                    "private theorem bare_priv (n : Nat) : 0 + n = n := by exact Nat.zero_add n",
                ),
            }
            for name, src in mutations.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            after_priv, err2 = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err2)

            for name in bases:
                mod = f"CslibFrontier.Demo.{name}"
                mismatch, _ = sf.compare_private_surfaces([mod], {mod: before_priv[mod]}, {mod: after_priv[mod]})
                self.assertIsNotNone(mismatch, f"exploit {mod} bypassed R7 lock!")
                if name == "Ex8DirectPrivate":
                    self.assertEqual(before_priv[mod]["dispatchingExts"], [])
                    self.assertIn("pre-existing private theorem signature changed or removed", mismatch)
                else:
                    self.assertTrue(before_priv[mod]["dispatchingExts"], f"{mod} missing dispatchingExts!")
                    self.assertIn("dispatching EnvExtension", mismatch)

    def test_docstring_add_decl_doc_and_inherit_doc_exploits_all_rejected(self):
        """Regression test for all 4 rev-delta-19183-r7 docstring exploits plus documented-helper positive control."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup_lake_repo(repo)
            (repo / "CslibFrontier/Demo").mkdir(parents=True)

            bases = {
                "Doc1AddDeclDoc": (
                    "module\n"
                    "namespace Outer\n"
                    "public theorem helper : True := trivial\n"
                    "namespace Inner\n"
                    "/-- real outer doc -/\n"
                    "add_decl_doc helper\n"
                    "end Inner\n"
                    "end Outer\n"
                ),
                "Doc2VersoAddDeclDoc": (
                    "module\n"
                    "set_option doc.verso true\n"
                    "namespace Outer\n"
                    "public theorem helper : True := trivial\n"
                    "namespace Inner\n"
                    "/-- real verso outer doc -/\n"
                    "add_decl_doc helper\n"
                    "end Inner\n"
                    "end Outer\n"
                ),
                "Doc3InheritPriv": (
                    "module\n"
                    "/-- real priv doc -/\n"
                    "private theorem p : True := trivial\n"
                    "@[inherit_doc p]\n"
                    "public theorem q : True := trivial\n"
                ),
                "Doc4InheritWhere": (
                    "module\n"
                    "public theorem foo : True := aux\n"
                    "where\n"
                    "  /-- real where doc -/\n"
                    "  aux : True := trivial\n"
                    "@[inherit_doc foo.aux]\n"
                    "public theorem q : True := trivial\n"
                ),
            }
            for name, src in bases.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base docstring exploit cases")
            base_sha = _git(repo, "rev-parse", "HEAD")

            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)

            # Positive control: adding a brand-new documented `private theorem fresh_helper` that
            # does NOT shadow `add_decl_doc` certifies cleanly end-to-end (`prepare` -> `build` -> `certify`).
            (repo / "CslibFrontier/Demo/Doc1AddDeclDoc.lean").write_text(
                bases["Doc1AddDeclDoc"]
                + "/-- fresh helper doc -/\nprivate theorem fresh_helper : True := trivial\n",
                encoding="utf-8",
            )
            _git(repo, "commit", "-am", "add non-shadowing documented private helper")
            pos_snap = repo / "docpos.json"
            pos_mods = repo / "docpos.mods"
            pos_prep = repo / "docpos.prep"
            pos_cert = repo / "docpos.cert"
            self.assertEqual(sf.main([
                "prepare", "--root", str(repo), "--base", base_sha,
                "--snapshot-out", str(pos_snap), "--modules-file", str(pos_mods),
                "--github-output", str(pos_prep),
            ]), 0)
            self.assertIn("eligible=true", pos_prep.read_text())
            self.assertEqual(sf.main(["build", "--root", str(repo), "--modules-file", str(pos_mods)]), 0)
            self.assertEqual(sf.main([
                "certify", "--root", str(repo), "--before-snapshot", str(pos_snap),
                "--modules-file", str(pos_mods), "--github-output", str(pos_cert),
            ]), 0)
            self.assertIn("certified=true", pos_cert.read_text())

            # Restore base build and verify all 4 docstring exploits fail closed end-to-end.
            _git(repo, "reset", "--hard", base_sha)
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            lib_dir = repo / ".lake/build/lib/lean"
            all_mods = [f"CslibFrontier.Demo.{n}" for n in bases]
            before_priv, err = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err)

            mutations = {
                "Doc1AddDeclDoc": bases["Doc1AddDeclDoc"].replace(
                    "namespace Inner\n",
                    "namespace Inner\nprivate theorem helper : True := trivial\n",
                ),
                "Doc2VersoAddDeclDoc": bases["Doc2VersoAddDeclDoc"].replace(
                    "namespace Inner\n",
                    "namespace Inner\nprivate theorem helper : True := trivial\n",
                ),
                "Doc3InheritPriv": bases["Doc3InheritPriv"].replace(
                    "/-- real priv doc -/\n", "",
                ),
                "Doc4InheritWhere": bases["Doc4InheritWhere"].replace(
                    "  /-- real where doc -/\n", "",
                ),
            }
            for name, src in mutations.items():
                (repo / f"CslibFrontier/Demo/{name}.lean").write_text(src, encoding="utf-8")
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            after_priv, err2 = sf.snapshot_private_surface_with_lean(repo, all_mods, lib_dir=lib_dir)
            self.assertIsNone(err2)

            for name in bases:
                mod = f"CslibFrontier.Demo.{name}"
                mismatch, _ = sf.compare_private_surfaces([mod], {mod: before_priv[mod]}, {mod: after_priv[mod]})
                self.assertIsNotNone(mismatch, f"docstring exploit {mod} bypassed R8 lock!")
                self.assertIn("resolved docstring", mismatch)


class WorkflowWiringTests(unittest.TestCase):
    def test_parallel_defs_step_behavior_with_and_without_private_helper_changes(self):
        steps = {
            s.get("name"): s
            for s in _job_steps(WORKFLOW.read_text(encoding="utf-8"), "lean-checks")
        }
        pdef = steps["Parallel-definition and duplicate-statement notices (advisory)"]

        # 1. Certified + NO private helper changes -> exits 0, preserves attestation, skips scans.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-") as tmp:
            runner_temp = Path(tmp)
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=ROOT,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "false",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(notices.read_text(encoding="utf-8"), sentinel)

        # 2. Certified + private helper changes -> preserves attestation AND runs `--theorems` only.
        with tempfile.TemporaryDirectory(prefix="sig-fastlane-wf-priv-") as tmp:
            tmp_path = Path(tmp)
            work = tmp_path / "work"
            work.mkdir()
            _init_repo(work)
            (work / "README").write_text("base\n", encoding="utf-8")
            _git(work, "add", "README")
            _git(work, "commit", "-m", "base")
            base_sha = _git(work, "rev-parse", "HEAD")
            (work / "README").write_text("head\n", encoding="utf-8")
            _git(work, "commit", "-am", "head")
            (work / "scripts/ci").mkdir(parents=True)
            shutil.copy2(ROOT / "scripts/ci/comparison_base.sh", work / "scripts/ci")
            (work / "scripts/parallel_defs.py").write_text(
                "import pathlib, sys\n"
                "args = sys.argv[1:]\n"
                "sf = pathlib.Path(args[args.index('--summary-file') + 1])\n"
                "kind = 'THEOREMS' if '--theorems' in args else 'DEFS'\n"
                "sf.open('a').write(f'RAN:{kind}\\n')\n",
                encoding="utf-8",
            )
            runner_temp = tmp_path / "runner_temp"
            runner_temp.mkdir()
            notices = runner_temp / "lean-advisory-notices.md"
            sentinel = "### Signature-Lock Attestation\n"
            notices.write_text(sentinel, encoding="utf-8")
            res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", pdef["run"]],
                cwd=work,
                env=_clean_env({
                    "RUNNER_TEMP": str(runner_temp),
                    "GITHUB_EVENT_NAME": "pull_request",
                    "RECORDED_BASE": base_sha,
                    "SIG_FASTLANE_CERTIFIED": "true",
                    "SIG_FASTLANE_PRIVATE_CHANGES": "true",
                }),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            out_txt = notices.read_text(encoding="utf-8")
            self.assertTrue(out_txt.startswith(sentinel), out_txt)
            self.assertIn("RAN:THEOREMS\n", out_txt)
            self.assertNotIn("RAN:DEFS\n", out_txt)

        prep = steps["Prepare SigSnapshot refactor fast-lane"]
        self.assertIn("github.event_name == 'pull_request'", prep["if"])
        self.assertIn("github.base_ref == 'main'", prep["if"])
        self.assertIn("steps.pr-handoff.outputs.restored == 'true'", prep["if"])
        self.assertIn("vars.DISABLE_SIG_FASTLANE != 'true'", prep["if"])
        self.assertIn("vars.FORCE_FULL_CI != 'true'", prep["if"])
        self.assertIn("vars.FORCE_FULL_CI != '1'", prep["if"])
        self.assertIn('echo "eligible=false"', prep["run"])
        cert = steps["Certify unchanged public signatures (SigSnapshot)"]
        self.assertIn('echo "certified=false"', cert["run"])
        fast_post = steps["Post-build audits (SigSnapshot fast-lane)"]
        self.assertIn("steps.sig-fastlane-certify.outcome == 'success'", fast_post["if"])
        self.assertIn("steps.sig-fastlane-certify.outputs.certified == 'true'", fast_post["if"])
        self.assertIn("--no-build-check", fast_post["run"])


if __name__ == "__main__":
    unittest.main()
