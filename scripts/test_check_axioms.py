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
            (repo / "lean-toolchain").write_text(
                (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            (repo / "lakefile.toml").write_text(
                'name = "ax_fixture"\n'
                'defaultTargets = ["CslibFrontier"]\n'
                '[[lean_lib]]\n'
                'name = "CslibFrontier"\n'
                'roots = []\n'
                'globs = ["CslibFrontier.+"]\n',
                encoding="utf-8",
            )
            (repo / "CslibFrontier").mkdir()
            mod = repo / "CslibFrontier" / "Target.lean"
            build_dir = repo / ".lake" / "build" / "lib" / "lean"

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


if __name__ == "__main__":
    unittest.main()
