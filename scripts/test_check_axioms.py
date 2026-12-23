#!/usr/bin/env python3
"""Unit and real-Lean tests for `scripts/CheckAxioms.lean`."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "CheckAxioms.lean"


@unittest.skipUnless(shutil.which("lean"), "Lean toolchain is required")
class CheckAxiomsTests(unittest.TestCase):
    def _compile_fixture(self, src: Path, build: Path, rel: str) -> None:
        olean = (build / rel).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        env = {**os.environ, "LEAN_PATH": str(build)}
        res = subprocess.run(
            ["lean", f"--root={src}", "-o", str(olean), str(src / rel)],
            cwd=ROOT,
            env=env,
            text=True,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def _run_check(self, src: Path, build: Path, *extra: str) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "LEAN_PATH": str(build)}
        return subprocess.run(
            ["lean", "--run", str(SCRIPT), "--src-dir", str(src), *extra],
            cwd=ROOT,
            env=env,
            text=True,
            capture_output=True,
            timeout=60,
        )

    def test_clean_modules_pass_and_disallowed_public_and_private_axioms_fail(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-") as tmp:
            root = Path(tmp)
            src = root / "src"
            build = root / "build"
            (src / "CslibFrontier").mkdir(parents=True)

            # 1. Clean module-system files (including propext/Classical.choice/Quot.sound) pass.
            (src / "CslibFrontier" / "Good.lean").write_text(
                "module\n"
                "public theorem good_rfl : (1 : Nat) = 1 := rfl\n"
                "private theorem good_priv : True := trivial\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/Good.lean")
            ok = self._run_check(src, build)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn("Axiom audit passed:", ok.stdout)

            # 2. Unreferenced private `sorry` inside a `module` file MUST be caught!
            (src / "CslibFrontier" / "PrivateSorry.lean").write_text(
                "module\n"
                "private theorem hidden_sorry : False := sorry\n"
                "public theorem innocent : True := trivial\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/PrivateSorry.lean")
            priv_bad = self._run_check(src, build)
            self.assertEqual(priv_bad.returncode, 1, priv_bad.stdout + priv_bad.stderr)
            self.assertIn("sorryAx", priv_bad.stderr)
            (src / "CslibFrontier" / "PrivateSorry.lean").unlink()

            # 3. Custom public axiom MUST be caught!
            (src / "CslibFrontier" / "CustomAx.lean").write_text(
                "module\n"
                "public axiom bogusAxiom : False\n"
                "public theorem usesBogus : False := bogusAxiom\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/CustomAx.lean")
            ax_bad = self._run_check(src, build)
            self.assertEqual(ax_bad.returncode, 1, ax_bad.stdout + ax_bad.stderr)
            self.assertIn("bogusAxiom", ax_bad.stderr)
            (src / "CslibFrontier" / "CustomAx.lean").unlink()

            # 4. Multi-segment `--root-name CslibFrontier.Sub` resolves nested directories cleanly.
            (src / "CslibFrontier" / "Sub").mkdir(parents=True)
            (src / "CslibFrontier" / "Sub" / "Leaf.lean").write_text(
                "module\npublic theorem sub_ok : True := trivial\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/Sub/Leaf.lean")
            sub_ok = self._run_check(src, build, "--root-name", "CslibFrontier.Sub")
            self.assertEqual(sub_ok.returncode, 0, sub_ok.stdout + sub_ok.stderr)
            self.assertIn("across 1 CslibFrontier.Sub modules", sub_ok.stdout)

    @unittest.skipUnless(shutil.which("lake"), "Lake toolchain is required")
    def test_lake_split_olean_catches_public_sorry_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-lake-") as tmp:
            repo = Path(tmp)
            build_dir = self._init_lake_repo(repo)
            mod = repo / "CslibFrontier" / "Target.lean"

            # 1. Public theorem `sorry` in real Lake split `.olean`/`.olean.private` build.
            mod.write_text(
                "module\npublic theorem pub_sorry : False := sorry\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            self.assertTrue((build_dir / "CslibFrontier" / "Target.olean.private").is_file())
            res_sorry = self._run_check(repo, build_dir)
            self.assertEqual(res_sorry.returncode, 1, res_sorry.stdout + res_sorry.stderr)
            self.assertIn("sorryAx", res_sorry.stderr)

            # 2. `native_decide` in real Lake split `.olean`/`.olean.private` build.
            mod.write_text(
                "module\nset_option trustEvalAsAxioms true in\n"
                "public theorem pub_nd : 1 + 1 = 2 := by native_decide\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            res_nd = self._run_check(repo, build_dir)
            self.assertEqual(res_nd.returncode, 1, res_nd.stdout + res_nd.stderr)
            self.assertIn("pub_nd", res_nd.stderr)
            self.assertTrue(
                "native_decide" in res_nd.stderr or "ofReduceBool" in res_nd.stderr,
                res_nd.stderr,
            )

            # 3. Incremental mode over a real Lake split `.olean`/`.olean.private` build with a
            # non-`public` (private) `import` MUST catch disallowed axioms in the imported module.
            mod.write_text(
                "module\npublic theorem pub_clean : True := trivial\n",
                encoding="utf-8",
            )
            priv_bad = repo / "CslibFrontier" / "PrivBad.lean"
            priv_bad.write_text(
                "module\npublic axiom hiddenPrivAxiom : False\n",
                encoding="utf-8",
            )
            consumer = repo / "CslibFrontier" / "Consumer.lean"
            consumer.write_text(
                "module\nimport CslibFrontier.PrivBad\n"
                "public theorem uses_priv_bad : False := hiddenPrivAxiom\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            self.assertTrue((build_dir / "CslibFrontier" / "Consumer.olean.private").is_file())
            res_priv = self._run_check(repo, build_dir, "--modules", "CslibFrontier.Consumer")
            self.assertEqual(res_priv.returncode, 1, res_priv.stdout + res_priv.stderr)
            self.assertIn("hiddenPrivAxiom", res_priv.stderr)

            # Unrelated clean module still passes in incremental mode on the same split build.
            res_clean = self._run_check(repo, build_dir, "--modules", "CslibFrontier.Target")
            self.assertEqual(res_clean.returncode, 0, res_clean.stdout + res_clean.stderr)
            self.assertIn("incremental, 1 requested", res_clean.stdout)

    def test_incremental_modules_and_modules_file_catch_direct_and_transitive_axioms(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-inc-") as tmp:
            root = Path(tmp)
            src = root / "src"
            build = root / "build"
            (src / "CslibFrontier").mkdir(parents=True)

            (src / "CslibFrontier" / "Base.lean").write_text(
                "module\npublic theorem base_ok : True := trivial\n",
                encoding="utf-8",
            )
            (src / "CslibFrontier" / "Derived.lean").write_text(
                "module\npublic import CslibFrontier.Base\n"
                "public theorem derived_ok : True := base_ok\n",
                encoding="utf-8",
            )
            (src / "CslibFrontier" / "Barrel.lean").write_text(
                "module\npublic import CslibFrontier.Base\n",
                encoding="utf-8",
            )
            (src / "CslibFrontier" / "Bad.lean").write_text(
                "module\npublic axiom syntheticAxiom : False\n",
                encoding="utf-8",
            )
            (src / "CslibFrontier" / "UsesBad.lean").write_text(
                "module\npublic import CslibFrontier.Bad\n"
                "public theorem fromBad : False := syntheticAxiom\n",
                encoding="utf-8",
            )
            for rel in (
                "CslibFrontier/Base.lean",
                "CslibFrontier/Derived.lean",
                "CslibFrontier/Barrel.lean",
                "CslibFrontier/Bad.lean",
                "CslibFrontier/UsesBad.lean",
            ):
                self._compile_fixture(src, build, rel)

            # 1. Incremental `--modules` audits requested module + transitive closure without
            # loading unrelated modules (so `Bad.lean` does not taint `Derived`).
            ok_inc = self._run_check(src, build, "--modules", "CslibFrontier.Derived")
            self.assertEqual(ok_inc.returncode, 0, ok_inc.stdout + ok_inc.stderr)
            self.assertIn("Axiom audit passed (incremental, 1 requested):", ok_inc.stdout)
            self.assertIn("across 2 CslibFrontier modules", ok_inc.stdout)

            # 2. `--modules-file` works with blank lines and barrel-only modules.
            mods_file = root / "mods.txt"
            mods_file.write_text("\nCslibFrontier.Derived\n  CslibFrontier.Barrel  \n", encoding="utf-8")
            ok_file = self._run_check(src, build, "--modules-file", str(mods_file))
            self.assertEqual(ok_file.returncode, 0, ok_file.stdout + ok_file.stderr)
            self.assertIn("incremental, 2 requested", ok_file.stdout)

            # 3. Direct custom axiom is caught in incremental mode.
            bad_direct = self._run_check(src, build, "--modules", "CslibFrontier.Bad")
            self.assertEqual(bad_direct.returncode, 1, bad_direct.stdout + bad_direct.stderr)
            self.assertIn("syntheticAxiom", bad_direct.stderr)

            # 4. Transitive custom axiom in an imported module is caught in incremental mode.
            bad_trans = self._run_check(src, build, "--module", "CslibFrontier.UsesBad")
            self.assertEqual(bad_trans.returncode, 1, bad_trans.stdout + bad_trans.stderr)
            self.assertIn("syntheticAxiom", bad_trans.stderr)

            # 5. Fail-closed on out-of-root module, empty modules file, and bare `--modules`.
            out_of_root = self._run_check(src, build, "--modules", "OtherRoot.Foo")
            self.assertNotEqual(out_of_root.returncode, 0)
            self.assertIn("outside CslibFrontier", out_of_root.stderr)

            empty_file = root / "empty.txt"
            empty_file.write_text("   \n\n", encoding="utf-8")
            empty_res = self._run_check(src, build, "--modules-file", str(empty_file))
            self.assertNotEqual(empty_res.returncode, 0)
            self.assertIn("no modules specified", empty_res.stderr)

            bare_flag = self._run_check(src, build, "--modules")
            self.assertNotEqual(bare_flag.returncode, 0)
            self.assertIn("missing module name(s)", bare_flag.stderr)

            empty_root = self._run_check(src, build, "--root-name", "")
            self.assertNotEqual(empty_root.returncode, 0)
            self.assertIn("empty module name", empty_root.stderr)

    def test_empty_directory_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-empty-") as tmp:
            src = Path(tmp) / "src"
            build = Path(tmp) / "build"
            (src / "CslibFrontier").mkdir(parents=True)
            res = self._run_check(src, build)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("no Lean modules found", res.stderr)

    @staticmethod
    def _init_lake_repo(repo: Path, extra_libs: tuple[str, ...] = ()) -> Path:
        (repo / "lean-toolchain").write_text(
            (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        targets = [*extra_libs, "CslibFrontier"]
        targets_toml = ", ".join(f'"{t}"' for t in targets)
        lib_blocks = []
        for lib in targets:
            lib_blocks.append(
                f'[[lean_lib]]\nname = "{lib}"\nroots = []\nglobs = ["{lib}.+"]\n'
            )
            (repo / lib).mkdir(parents=True, exist_ok=True)
        (repo / "lakefile.toml").write_text(
            'name = "ax_fixture"\n'
            f"defaultTargets = [{targets_toml}]\n"
            + "".join(lib_blocks),
            encoding="utf-8",
        )
        return repo / ".lake" / "build" / "lib" / "lean"

    @unittest.skipUnless(shutil.which("lake"), "Lake toolchain is required")
    def test_lake_subsumes_info_shadowed_sorry_is_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-shadow-") as tmp:
            repo = Path(tmp)
            build_dir = self._init_lake_repo(repo, extra_libs=("ExtDep",))

            # `ShadowA` has `sorry` and `ShadowB` proves the exact same theorem with `rfl`.
            # Lean's `subsumesInfo` overwrites `ShadowA`'s proof with `ShadowB`'s in `kenv`,
            # so looking up only `kenv.find?` would silently pass.
            (repo / "CslibFrontier" / "ShadowA.lean").write_text(
                "module\npublic theorem DupShared.t : (1 : Nat) = 1 := sorry\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "ShadowB.lean").write_text(
                "module\npublic theorem DupShared.t : (1 : Nat) = 1 := rfl\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "AxShadowA.lean").write_text(
                "module\npublic axiom DupAx.t : (1 : Nat) = 1\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "AxShadowB.lean").write_text(
                "module\npublic theorem DupAx.t : (1 : Nat) = 1 := rfl\n",
                encoding="utf-8",
            )
            # Reverse poisoning check: `CleanDup` proves `DupExt.t := rfl` and is audited before
            # `UsesExtDup`, while `ExtDep.SorryDup` provides `DupExt.t := sorry` in `kenv`.
            # Auditing `CleanDup` must not mark `DupExt.t` clean in the `kenv` cache.
            (repo / "ExtDep" / "SorryDup.lean").write_text(
                "module\npublic theorem DupExt.t : (1 : Nat) = 1 := sorry\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CleanDup.lean").write_text(
                "module\npublic theorem DupExt.t : (1 : Nat) = 1 := rfl\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtDup.lean").write_text(
                "module\npublic import ExtDep.SorryDup\n"
                "public theorem usesExtDup : (1 : Nat) = 1 := DupExt.t\n",
                encoding="utf-8",
            )
            # Reversed-order external theorem shadowing: `AUsesExtDup` sorts before `ZCleanDup`,
            # so `ExtDep.SorryDup` loads first and `ZCleanDup` (`rfl`) overwrites it in `kenv`.
            (repo / "CslibFrontier" / "AUsesExtDup.lean").write_text(
                "module\npublic import ExtDep.SorryDup\n"
                "public theorem aUsesExtDup : (1 : Nat) = 1 := DupExt.t\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "ZCleanDup.lean").write_text(
                "module\npublic theorem DupExt.t : (1 : Nat) = 1 := rfl\n",
                encoding="utf-8",
            )
            # Order-independent external axiom shadowing: `CleanAx` loads before `ExtDep.OneAx`,
            # yet `subsumesInfo` keeps `CleanAx`'s `rfl` theorem in `kenv`.
            (repo / "ExtDep" / "OneAx.lean").write_text(
                "module\npublic axiom DupOne.t : (1 : Nat) = 1\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CleanAx.lean").write_text(
                "module\npublic theorem DupOne.t : (1 : Nat) = 1 := rfl\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesAx.lean").write_text(
                "module\npublic import ExtDep.OneAx\n"
                "public theorem usesAx : (1 : Nat) = 1 := DupOne.t\n",
                encoding="utf-8",
            )
            # Zero-axiom private-`import` `False` cycles (`sorry` and `axiom` variants):
            # topological load order places `ExtDep` before `A` before `Z`, so `Z`'s `Dup*.t`
            # overwrites `ExtDep`'s entry in `kenv`, forming a closed cycle `a_false -> Dup*.t -> a_false`.
            (repo / "ExtDep" / "CycleSorry.lean").write_text(
                "module\npublic theorem DupCycle.t : False := sorry\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CycleA.lean").write_text(
                "module\nimport ExtDep.CycleSorry\n"
                "public theorem a_false : False := DupCycle.t\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CycleZ.lean").write_text(
                "module\nimport CslibFrontier.CycleA\n"
                "public theorem DupCycle.t : False := a_false\n",
                encoding="utf-8",
            )
            (repo / "ExtDep" / "CycleAx.lean").write_text(
                "module\npublic axiom DupCycleAx.t : False\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CycleAxA.lean").write_text(
                "module\nimport ExtDep.CycleAx\n"
                "public theorem a_ax_false : False := DupCycleAx.t\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "CycleAxZ.lean").write_text(
                "module\nimport CslibFrontier.CycleAxA\n"
                "public theorem DupCycleAx.t : False := a_ax_false\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            self.assertTrue((build_dir / "CslibFrontier" / "ShadowA.olean.private").is_file())
            self.assertTrue((build_dir / "CslibFrontier" / "ShadowB.olean.private").is_file())

            res_thm = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.ShadowA", "CslibFrontier.ShadowB"
            )
            self.assertEqual(res_thm.returncode, 1, res_thm.stdout + res_thm.stderr)
            self.assertIn("DupShared.t", res_thm.stderr)
            self.assertIn("CslibFrontier.ShadowA", res_thm.stderr)
            self.assertIn("sorryAx", res_thm.stderr)

            res_ax = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.AxShadowA", "CslibFrontier.AxShadowB"
            )
            self.assertEqual(res_ax.returncode, 1, res_ax.stdout + res_ax.stderr)
            self.assertIn("DupAx.t", res_ax.stderr)
            self.assertIn("CslibFrontier.AxShadowA", res_ax.stderr)

            res_poison = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CleanDup", "CslibFrontier.UsesExtDup"
            )
            self.assertEqual(res_poison.returncode, 1, res_poison.stdout + res_poison.stderr)
            self.assertIn("usesExtDup", res_poison.stderr)
            self.assertIn("sorryAx", res_poison.stderr)

            res_rev = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.AUsesExtDup", "CslibFrontier.ZCleanDup"
            )
            self.assertEqual(res_rev.returncode, 1, res_rev.stdout + res_rev.stderr)
            self.assertIn("aUsesExtDup", res_rev.stderr)
            self.assertIn("sorryAx", res_rev.stderr)

            res_ext_ax = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CleanAx", "CslibFrontier.UsesAx"
            )
            self.assertEqual(res_ext_ax.returncode, 1, res_ext_ax.stdout + res_ext_ax.stderr)
            self.assertIn("usesAx", res_ext_ax.stderr)
            self.assertIn("DupOne.t", res_ext_ax.stderr)

            res_cycle_sorry = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CycleA", "CslibFrontier.CycleZ"
            )
            self.assertEqual(
                res_cycle_sorry.returncode, 1, res_cycle_sorry.stdout + res_cycle_sorry.stderr
            )
            self.assertIn("a_false", res_cycle_sorry.stderr)
            self.assertIn("DupCycle.t", res_cycle_sorry.stderr)
            self.assertIn("sorryAx", res_cycle_sorry.stderr)

            res_cycle_sorry_single = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CycleZ"
            )
            self.assertEqual(
                res_cycle_sorry_single.returncode,
                1,
                res_cycle_sorry_single.stdout + res_cycle_sorry_single.stderr,
            )
            self.assertIn("sorryAx", res_cycle_sorry_single.stderr)

            res_cycle_ax = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CycleAxA", "CslibFrontier.CycleAxZ"
            )
            self.assertEqual(
                res_cycle_ax.returncode, 1, res_cycle_ax.stdout + res_cycle_ax.stderr
            )
            self.assertIn("a_ax_false", res_cycle_ax.stderr)
            self.assertIn("DupCycleAx.t", res_cycle_ax.stderr)

            res_cycle_ax_single = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.CycleAxZ"
            )
            self.assertEqual(
                res_cycle_ax_single.returncode,
                1,
                res_cycle_ax_single.stdout + res_cycle_ax_single.stderr,
            )
            self.assertIn("DupCycleAx.t", res_cycle_ax_single.stderr)

            # Auditing only the clean shadowing module still passes.
            res_clean = self._run_check(repo, build_dir, "--modules", "CslibFrontier.ShadowB")
            self.assertEqual(res_clean.returncode, 0, res_clean.stdout + res_clean.stderr)

    @unittest.skipUnless(shutil.which("lake"), "Lake toolchain is required")
    def test_lake_external_partial_def_sorry_is_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-partial-") as tmp:
            repo = Path(tmp)
            build_dir = self._init_lake_repo(repo, extra_libs=("ExtDep",))

            (repo / "ExtDep" / "Partial.lean").write_text(
                "module\n"
                "public partial def extBadPartial (n : Nat) : Nat :=\n"
                "  if n = 0 then sorry else extBadPartial (n - 1)\n",
                encoding="utf-8",
            )
            (repo / "ExtDep" / "UnsafeRecDef.lean").write_text(
                "module\n"
                "public unsafe def extFoo._unsafe_rec (n : Nat) : Nat := sorry\n"
                "public def extFoo (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            (repo / "ExtDep" / "UnsafeRecBidirectional.lean").write_text(
                "module\n"
                "public unsafe def extRevBadImpl (n : Nat) : Nat := sorry\n"
                "@[implemented_by extRevBadImpl]\n"
                "public def extRevImpl (n : Nat) : Nat := n\n"
                "public noncomputable def extRevImpl._unsafe_rec (n : Nat) : Nat := n\n"
                "public def extRevCSBad (n : Nat) : Nat := sorry\n"
                "public def extRevCS (n : Nat) : Nat := n\n"
                "@[csimp] public theorem extRevCSEq : @extRevCS = @extRevCSBad := sorry\n"
                "public noncomputable def extRevCS._unsafe_rec (n : Nat) : Nat := n\n"
                "@[implemented_by extRevBadImpl]\n"
                "public def extRevOp (n : Nat) : Nat := n\n"
                "public opaque extRevOp._unsafe_rec : Nat → Nat := fun n => n\n"
                "public unsafe def extDbl._unsafe_rec._unsafe_rec (n : Nat) : Nat := sorry\n"
                "public def extDbl._unsafe_rec (n : Nat) : Nat := n\n"
                "@[implemented_by extDbl._unsafe_rec]\n"
                "public def extDblSpec (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesPartial.lean").write_text(
                "module\n"
                "public import ExtDep.Partial\n"
                "public def callExtPartial (n : Nat) : Nat := extBadPartial n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesUnsafeRecDef.lean").write_text(
                "module\n"
                "public import ExtDep.UnsafeRecDef\n"
                "public def callExtFoo (n : Nat) : Nat := extFoo n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesRevUnsafeRecImpl.lean").write_text(
                "module\n"
                "public import ExtDep.UnsafeRecBidirectional\n"
                "public def callFooNC (n : Nat) : Nat := extRevImpl._unsafe_rec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesRevUnsafeRecCSimp.lean").write_text(
                "module\n"
                "public import ExtDep.UnsafeRecBidirectional\n"
                "public def callRevCS (n : Nat) : Nat := extRevCS._unsafe_rec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesRevUnsafeRecOpaque.lean").write_text(
                "module\n"
                "public import ExtDep.UnsafeRecBidirectional\n"
                "public noncomputable def callRevOp (n : Nat) : Nat := extRevOp._unsafe_rec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesChainedUnsafeRec.lean").write_text(
                "module\n"
                "public import ExtDep.UnsafeRecBidirectional\n"
                "public def callExtDbl (n : Nat) : Nat := extDblSpec n\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)
            self.assertTrue((build_dir / "ExtDep" / "Partial.olean.private").is_file())
            self.assertTrue((build_dir / "ExtDep" / "UnsafeRecDef.olean.private").is_file())
            self.assertTrue(
                (build_dir / "ExtDep" / "UnsafeRecBidirectional.olean.private").is_file()
            )

            res_partial = self._run_check(repo, build_dir, "--modules", "CslibFrontier.UsesPartial")
            self.assertEqual(res_partial.returncode, 1, res_partial.stdout + res_partial.stderr)
            self.assertIn("callExtPartial", res_partial.stderr)
            self.assertIn("sorryAx", res_partial.stderr)

            res_defn_rec = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesUnsafeRecDef"
            )
            self.assertEqual(res_defn_rec.returncode, 1, res_defn_rec.stdout + res_defn_rec.stderr)
            self.assertIn("callExtFoo", res_defn_rec.stderr)
            self.assertIn("sorryAx", res_defn_rec.stderr)

            res_rev_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesRevUnsafeRecImpl"
            )
            self.assertEqual(res_rev_impl.returncode, 1, res_rev_impl.stdout + res_rev_impl.stderr)
            self.assertIn("callFooNC", res_rev_impl.stderr)
            self.assertIn("sorryAx", res_rev_impl.stderr)

            res_rev_csimp = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesRevUnsafeRecCSimp"
            )
            self.assertEqual(
                res_rev_csimp.returncode, 1, res_rev_csimp.stdout + res_rev_csimp.stderr
            )
            self.assertIn("callRevCS", res_rev_csimp.stderr)
            self.assertIn("sorryAx", res_rev_csimp.stderr)

            res_rev_op = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesRevUnsafeRecOpaque"
            )
            self.assertEqual(res_rev_op.returncode, 1, res_rev_op.stdout + res_rev_op.stderr)
            self.assertIn("callRevOp", res_rev_op.stderr)
            self.assertIn("sorryAx", res_rev_op.stderr)

            res_chained_rec = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesChainedUnsafeRec"
            )
            self.assertEqual(
                res_chained_rec.returncode, 1, res_chained_rec.stdout + res_chained_rec.stderr
            )
            self.assertIn("callExtDbl", res_chained_rec.stderr)
            self.assertIn("sorryAx", res_chained_rec.stderr)

            res = self._run_check(repo, build_dir)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("callExtPartial", res.stderr)
            self.assertIn("callExtFoo", res.stderr)
            self.assertIn("callFooNC", res.stderr)
            self.assertIn("callRevCS", res.stderr)
            self.assertIn("callRevOp", res.stderr)
            self.assertIn("callExtDbl", res.stderr)
            self.assertIn("sorryAx", res.stderr)

    @unittest.skipUnless(shutil.which("lake"), "Lake toolchain is required")
    def test_lake_external_implemented_by_and_init_sorry_are_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-extattrs-") as tmp:
            repo = Path(tmp)
            build_dir = self._init_lake_repo(repo, extra_libs=("ExtDep",))

            (repo / "ExtDep" / "CSimpHook.lean").write_text(
                "module\n"
                "public def csSpec (n : Nat) : Nat := n\n"
                "public def csBad (n : Nat) : Nat := sorry\n"
                "public theorem csEq : @csSpec = @csBad := sorry\n"
                "public def csExtSpec (n : Nat) : Nat := n\n"
                "@[csimp] public theorem csExtEq : @csExtSpec = @csBad := sorry\n"
                "namespace ScopedCS\n"
                "public def csScopedSpec (n : Nat) : Nat := n\n"
                "public theorem csScopedEq : @csScopedSpec = @csBad := sorry\n"
                "attribute [scoped csimp] csScopedEq\n"
                "end ScopedCS\n",
                encoding="utf-8",
            )
            (repo / "ExtDep" / "Impl.lean").write_text(
                "module\n"
                "public import ExtDep.CSimpHook\n"
                "public unsafe def extBadImpl (n : Nat) : Nat := sorry\n"
                "@[implemented_by extBadImpl]\n"
                "public def extSpec (n : Nat) : Nat := n\n"
                "public unsafe def extCleanUnsafeImpl (n : Nat) : Nat := unsafeCast n\n"
                "@[implemented_by extCleanUnsafeImpl]\n"
                "public def extCleanSpec (n : Nat) : Nat := n\n"
                "public unsafe def extChainLeaf (n : Nat) : Nat := sorry\n"
                "@[implemented_by extChainLeaf]\n"
                "public unsafe def extChainMid (n : Nat) : Nat := n\n"
                "@[implemented_by extChainMid]\n"
                "public def extChainSpec (n : Nat) : Nat := n\n"
                "private unsafe def extPrivLeaf (n : Nat) : Nat := sorry\n"
                "@[implemented_by extPrivLeaf]\n"
                "private def extPrivInner (n : Nat) : Nat := n\n"
                "public def extPrivSpec (n : Nat) : Nat := extPrivInner n\n"
                "public unsafe def extImplCallsCSimp (n : Nat) : Nat := csExtSpec n\n"
                "@[implemented_by extImplCallsCSimp]\n"
                "public def extImplStrictSpec (n : Nat) : Nat := n\n"
                "public unsafe def extLcProofInitFn : IO Nat := pure (unsafeCast (0 : Nat))\n"
                "@[init extLcProofInitFn]\n"
                "public opaque extLcProofInitVal : Nat\n"
                "public unsafe def extImplCallsLcProofInit (n : Nat) : Nat := n + extLcProofInitVal\n"
                "@[implemented_by extImplCallsLcProofInit]\n"
                "public def extImplStrictInitSpec (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            (repo / "ExtDep" / "InitHook.lean").write_text(
                "module\n"
                "public def extBadInitFn : IO Nat := sorry\n"
                "@[init extBadInitFn]\n"
                "public opaque extInitVal : Nat\n"
                "@[builtin_init extBadInitFn]\n"
                "public def extBuiltinVal : Nat := 0\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtImpl.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callExtSpec (n : Nat) : Nat := extSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "LocalImplExt.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "@[implemented_by extBadImpl]\n"
                "public def localSpec (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "LocalUnsafeImpl.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "@[implemented_by extCleanUnsafeImpl]\n"
                "public def localUnsafeImpl (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "AUsesCleanExtImpl.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callCleanExtSpec (n : Nat) : Nat := extCleanSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "LocalUnsafeCast.lean").write_text(
                "module\n"
                "public unsafe def localUnsafeCast (n : Nat) : Nat := unsafeCast n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesChainedImpl.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callChainSpec (n : Nat) : Nat := extChainSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesPrivImpl.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callPrivSpec (n : Nat) : Nat := extPrivSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesImplStrict.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callImplStrictSpec (n : Nat) : Nat := extImplStrictSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesImplStrictInit.lean").write_text(
                "module\n"
                "public import ExtDep.Impl\n"
                "public def callImplStrictInit (n : Nat) : Nat := extImplStrictInitSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "DirectExtInit.lean").write_text(
                "module\n"
                "public import ExtDep.InitHook\n"
                "@[init extBadInitFn]\n"
                "public opaque localInitVal : Nat\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtInit.lean").write_text(
                "module\n"
                "public import ExtDep.InitHook\n"
                "public def readExtInit : Nat := extInitVal\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "DirectBuiltinInit.lean").write_text(
                "module\n"
                "public import ExtDep.InitHook\n"
                "@[builtin_init extBadInitFn]\n"
                "public def localVal : Nat := 0\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtBuiltinInit.lean").write_text(
                "module\n"
                "public import ExtDep.InitHook\n"
                "public def readExtBuiltin : Nat := extBuiltinVal\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "LocalCSimpAttr.lean").write_text(
                "module\n"
                "public import ExtDep.CSimpHook\n"
                "attribute [csimp] csEq\n"
                "public def callCS (n : Nat) : Nat := csSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "LocalCSimpUnused.lean").write_text(
                "module\n"
                "public import ExtDep.CSimpHook\n"
                "attribute [csimp] csEq\n"
                "public def idleCS : Nat := 0\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtCSimp.lean").write_text(
                "module\n"
                "public import ExtDep.CSimpHook\n"
                "public def callExtCS (n : Nat) : Nat := csExtSpec n\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesExtScopedCSimp.lean").write_text(
                "module\n"
                "public import ExtDep.CSimpHook\n"
                "public def callExtScopedCS (n : Nat) : Nat := ScopedCS.csScopedSpec n\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)

            # 1. External `@[implemented_by]` `sorry` reached via an external function is caught.
            res_ext_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesExtImpl"
            )
            self.assertEqual(res_ext_impl.returncode, 1, res_ext_impl.stdout + res_ext_impl.stderr)
            self.assertIn("callExtSpec", res_ext_impl.stderr)
            self.assertIn("sorryAx", res_ext_impl.stderr)

            # 2. In-root `@[implemented_by]` targeting an external `sorry` is caught.
            res_local_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.LocalImplExt"
            )
            self.assertEqual(
                res_local_impl.returncode, 1, res_local_impl.stdout + res_local_impl.stderr
            )
            self.assertIn("localSpec", res_local_impl.stderr)
            self.assertIn("sorryAx", res_local_impl.stderr)

            # 3. External stdlib-style `unsafeCast` (`lcProof`) `@[implemented_by]` passes cleanly,
            # while in-root `@[implemented_by]` targeting `lcProof` and direct in-root `unsafeCast`
            # remain rejected, and `cache.extImpl` never poisons `cache.strict` in one run.
            res_clean_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.AUsesCleanExtImpl"
            )
            self.assertEqual(
                res_clean_impl.returncode, 0, res_clean_impl.stdout + res_clean_impl.stderr
            )
            res_local_unsafe_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.LocalUnsafeImpl"
            )
            self.assertEqual(
                res_local_unsafe_impl.returncode,
                1,
                res_local_unsafe_impl.stdout + res_local_unsafe_impl.stderr,
            )
            self.assertIn("localUnsafeImpl", res_local_unsafe_impl.stderr)
            self.assertIn("lcProof", res_local_unsafe_impl.stderr)

            res_local_unsafe = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.LocalUnsafeCast"
            )
            self.assertEqual(
                res_local_unsafe.returncode, 1, res_local_unsafe.stdout + res_local_unsafe.stderr
            )
            self.assertIn("lcProof", res_local_unsafe.stderr)

            self.assertLess("CslibFrontier.AUsesCleanExtImpl", "CslibFrontier.LocalUnsafeCast")
            self.assertLess("CslibFrontier.AUsesCleanExtImpl", "CslibFrontier.LocalUnsafeImpl")

            res_combined_cast = self._run_check(
                repo,
                build_dir,
                "--modules",
                "CslibFrontier.AUsesCleanExtImpl",
                "CslibFrontier.LocalUnsafeCast",
            )
            self.assertEqual(
                res_combined_cast.returncode,
                1,
                res_combined_cast.stdout + res_combined_cast.stderr,
            )
            self.assertIn("localUnsafeCast", res_combined_cast.stderr)
            self.assertIn("lcProof", res_combined_cast.stderr)
            self.assertNotIn("callCleanExtSpec", res_combined_cast.stderr)

            res_combined_impl = self._run_check(
                repo,
                build_dir,
                "--modules",
                "CslibFrontier.AUsesCleanExtImpl",
                "CslibFrontier.LocalUnsafeImpl",
            )
            self.assertEqual(
                res_combined_impl.returncode,
                1,
                res_combined_impl.stdout + res_combined_impl.stderr,
            )
            self.assertIn("localUnsafeImpl", res_combined_impl.stderr)
            self.assertIn("lcProof", res_combined_impl.stderr)
            self.assertNotIn("callCleanExtSpec", res_combined_impl.stderr)

            # 4. Chained and private `@[implemented_by]` targets, plus strict edges reached via an
            # external `@[implemented_by]` body, are caught.
            res_chain = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesChainedImpl"
            )
            self.assertEqual(res_chain.returncode, 1, res_chain.stdout + res_chain.stderr)
            self.assertIn("callChainSpec", res_chain.stderr)
            self.assertIn("sorryAx", res_chain.stderr)

            res_priv_impl = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesPrivImpl"
            )
            self.assertEqual(
                res_priv_impl.returncode, 1, res_priv_impl.stdout + res_priv_impl.stderr
            )
            self.assertIn("callPrivSpec", res_priv_impl.stderr)
            self.assertIn("sorryAx", res_priv_impl.stderr)

            res_impl_strict = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesImplStrict"
            )
            self.assertEqual(
                res_impl_strict.returncode, 1, res_impl_strict.stdout + res_impl_strict.stderr
            )
            self.assertIn("callImplStrictSpec", res_impl_strict.stderr)
            self.assertIn("sorryAx", res_impl_strict.stderr)

            res_impl_strict_init = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesImplStrictInit"
            )
            self.assertEqual(
                res_impl_strict_init.returncode,
                1,
                res_impl_strict_init.stdout + res_impl_strict_init.stderr,
            )
            self.assertIn("callImplStrictInit", res_impl_strict_init.stderr)
            self.assertIn("lcProof", res_impl_strict_init.stderr)

            # 5. In-root and external `@[init]` and `@[builtin_init]` (including on plain `def`)
            # targeting an external `sorry` are caught.
            res_direct_init = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.DirectExtInit"
            )
            self.assertEqual(
                res_direct_init.returncode, 1, res_direct_init.stdout + res_direct_init.stderr
            )
            self.assertIn("localInitVal", res_direct_init.stderr)
            self.assertIn("sorryAx", res_direct_init.stderr)

            res_trans_init = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesExtInit"
            )
            self.assertEqual(
                res_trans_init.returncode, 1, res_trans_init.stdout + res_trans_init.stderr
            )
            self.assertIn("readExtInit", res_trans_init.stderr)
            self.assertIn("sorryAx", res_trans_init.stderr)

            res_direct_builtin = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.DirectBuiltinInit"
            )
            self.assertEqual(
                res_direct_builtin.returncode,
                1,
                res_direct_builtin.stdout + res_direct_builtin.stderr,
            )
            self.assertIn("localVal", res_direct_builtin.stderr)
            self.assertIn("sorryAx", res_direct_builtin.stderr)

            res_trans_builtin = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesExtBuiltinInit"
            )
            self.assertEqual(
                res_trans_builtin.returncode,
                1,
                res_trans_builtin.stdout + res_trans_builtin.stderr,
            )
            self.assertIn("readExtBuiltin", res_trans_builtin.stderr)
            self.assertIn("sorryAx", res_trans_builtin.stderr)

            # 6. In-root `attribute [csimp]` (both referenced and unreferenced) and external
            # `@[csimp]` pointing at a `sorry` theorem/target are caught.
            res_local_csimp = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.LocalCSimpAttr"
            )
            self.assertEqual(
                res_local_csimp.returncode, 1, res_local_csimp.stdout + res_local_csimp.stderr
            )
            self.assertIn("callCS", res_local_csimp.stderr)
            self.assertIn("sorryAx", res_local_csimp.stderr)

            res_unused_csimp = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.LocalCSimpUnused"
            )
            self.assertEqual(
                res_unused_csimp.returncode, 1, res_unused_csimp.stdout + res_unused_csimp.stderr
            )
            self.assertIn("csEq", res_unused_csimp.stderr)
            self.assertIn("sorryAx", res_unused_csimp.stderr)

            res_ext_csimp = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesExtCSimp"
            )
            self.assertEqual(
                res_ext_csimp.returncode, 1, res_ext_csimp.stdout + res_ext_csimp.stderr
            )
            self.assertIn("callExtCS", res_ext_csimp.stderr)
            self.assertIn("sorryAx", res_ext_csimp.stderr)

            res_ext_scoped_csimp = self._run_check(
                repo, build_dir, "--modules", "CslibFrontier.UsesExtScopedCSimp"
            )
            self.assertEqual(
                res_ext_scoped_csimp.returncode,
                1,
                res_ext_scoped_csimp.stdout + res_ext_scoped_csimp.stderr,
            )
            self.assertIn("callExtScopedCS", res_ext_scoped_csimp.stderr)
            self.assertIn("sorryAx", res_ext_scoped_csimp.stderr)

    @unittest.skipUnless(shutil.which("lake"), "Lake toolchain is required")
    def test_lake_mutual_empty_inductive_disallowed_axiom_is_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-mutind-") as tmp:
            repo = Path(tmp)
            build_dir = self._init_lake_repo(repo, extra_libs=("ExtDep",))

            (repo / "ExtDep" / "MutInd.lean").write_text(
                "module\n"
                "public axiom extMutAxiom : Prop\n"
                "mutual\n"
                "  public inductive MutEmptyA : Type where\n"
                "  public inductive MutEmptyB : extMutAxiom → Type where\n"
                "end\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier" / "UsesMut.lean").write_text(
                "module\n"
                "public import ExtDep.MutInd\n"
                "public def usesMutEmpty : Type := MutEmptyA\n",
                encoding="utf-8",
            )
            subprocess.run(["lake", "build"], cwd=repo, check=True, capture_output=True)

            res = self._run_check(repo, build_dir)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("usesMutEmpty", res.stderr)
            self.assertIn("extMutAxiom", res.stderr)


if __name__ == "__main__":
    unittest.main()
