"""Unit tests for scripts/check_single_def_vectors.py."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_single_def_vectors as csdv  # noqa: E402


class SingleDefVectorsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="single-def-vectors-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoHash.lean",
            "module\n"
            "-- upstream: candidate\n"
            "public import CslibFrontier.Init\n"
            "public section\n"
            "namespace Cslib.Crypto.DemoHash\n"
            "def hash (xs : List Nat) : Nat := xs.length\n"
            "theorem hash_collision_bound (xs : List Nat) : hash xs = xs.length := rfl\n"
            "end Cslib.Crypto.DemoHash\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/DemoHash.lean",
            "module\n"
            "-- upstream: local-only (test)\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem vec_empty : hash [] = 0 := by decide\n"
            "private def checkThree : Bool := hash [1, 2, 3] == 3\n"
            "theorem vec_helper : checkThree = true := by decide\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = csdv.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_empty_repo_without_standards_files_exits_zero(self) -> None:
        for mode in (("--base", self.base_sha), ("--all",), ("--report",)):
            with self.subTest(mode=mode):
                code, out, err = self.run_main(*mode)
                self.assertEqual((code, err), (0, ""))
                self.assertIn("no standards files matching", out)

        code, out, err = self.run_main("--report", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["summary"]["standards_files"], 0)
        self.assertTrue(payload["summary"]["ok"])

    def test_valid_single_definition_entries_pass(self) -> None:
        self.write(
            "results/standards-demo.md",
            "# Demo standard\n\n"
            "| Kind | Count |\n"
            "|---|---|\n"
            "| Summary | 1 |\n\n"
            "```markdown\n"
            "| Algorithm | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Fake | `NonExistent.foo` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `nope` |\n"
            "```\n\n"
            "<!--\n"
            "| Algorithm | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Commented | `NonExistent.bar` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `nope` |\n"
            "-->\n\n"
            "| Standard | Canonical constant | Security theorem | Test vector | Status |\n"
            "|---|---|---|---|---|\n"
            "| Demo-1 | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.DemoHash.hash_collision_bound` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty`, `vec_helper` | Verified |\n"
            "| Demo-2 | — | — | — | Planned |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 verified", out)
        self.assertIn("1 skipped", out)

        json_path = self.root / "out" / "report.json"
        code, _, err = self.run_main("--report", "--json", str(json_path))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertTrue(payload["summary"]["ok"])
        self.assertEqual(payload["summary"]["ok_entries"], 1)
        self.assertEqual(payload["summary"]["skipped_entries"], 1)
        self.assertEqual(
            payload["entries"][0]["verified_vectors"],
            ["vec_empty", "vec_helper"],
        )

    def test_standards_catalog_schema_and_unrecognized_schema_error(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSBox.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.DemoAES\n"
            "def sbox (b : Nat) : Nat := b\n"
            "theorem sbox_eq_table : sbox 0 = 0 := by decide +kernel\n"
            "end Cslib.Crypto.DemoAES\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/DemoGuard.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "#guard hash [1, 2] == 2\n",
        )
        # Realistic catalog schema matching results/standards-{nist,ietf-cfrg,c2sp}.md.
        self.write(
            "results/standards-catalog.md",
            "# Standards Catalog\n\n"
            "## Coverage Summary\n\n"
            "| Standard & Spec Revision | Primitive & Coverage | Lean Modules & Key Declarations "
            "| Test Vectors / Witnesses | Security Game & Reduction Theorem | Hardness Assumption | Assurance Badges |\n"
            "|---|---|---|---|---|---|---|\n"
            "| **Demo-Hash** | Hash | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) "
            "(`hash`, `hash_collision_bound`) | [DemoGuard.lean](../CslibFrontierTests/Crypto/DemoGuard.lean) "
            "(interpreter `#guard` vectors) | `hash_collision_bound` | None | Spec & Wire, Test Vectors |\n"
            "| **Demo-AES** | S-Box | [DemoSBox.lean](../CslibFrontier/Crypto/Primitives/DemoSBox.lean) "
            "(`DemoAES.sbox`, `sbox_eq_table`) | Kernel-exhaustive `decide +kernel` proofs directly in "
            "[DemoSBox.lean](../CslibFrontier/Crypto/Primitives/DemoSBox.lean) | `sbox_eq_table` | None | Spec & Wire, Test Vectors |\n"
            "| **Demo-Open** | Draft | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) "
            "(`hash`) | — (no dedicated test file yet) | Open | None | Spec & Wire |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha, "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["summary"]["entries_checked"], 3)
        self.assertEqual(payload["summary"]["ok_entries"], 3)
        self.assertEqual(payload["entries"][0]["verification_modes"], ["interpreter_guard"])
        self.assertEqual(payload["entries"][1]["verification_modes"], ["kernel_decide"])

        # Catalog row claiming `decide +kernel` when only `#guard` exists must fail.
        self.write(
            "results/standards-catalog-bad-decide.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **Bad** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`) "
            "| `decide +kernel` in [DemoGuard.lean](../CslibFrontierTests/Crypto/DemoGuard.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("missing_decide_proof", err)
        (self.root / "results/standards-catalog-bad-decide.md").unlink()

        # Unrecognized table schema must NOT silently exit 0 with 0 verified.
        self.write(
            "results/standards-unknown.md",
            "| Weird Col A | Weird Col B |\n"
            "|---|---|\n"
            "| foo | bar |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("unrecognized_standards_schema", err)

        # Explicit opt-out comment allows a catalog-only file cleanly.
        self.write(
            "results/standards-unknown.md",
            "<!-- single-def-vectors: catalog-only -->\n"
            "| Weird Col A | Weird Col B |\n"
            "|---|---|\n"
            "| foo | bar |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_catalog_catches_cross_module_drift_and_partial_local_shadow(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSBox.lean",
            "module\npublic section\nnamespace Cslib.Crypto.DemoAES\ndef sbox (b : Nat) : Nat := b\nend Cslib.Crypto.DemoAES\n",
        )
        self.write(
            "CslibFrontier/Crypto/Primitives/ToyCopy.lean",
            "module\npublic section\nnamespace Cslib.Crypto.ToyCopy\ndef hash (xs : List Nat) : Nat := 0\nend Cslib.Crypto.ToyCopy\n",
        )
        # Cross-module drift: test imports DemoSBox + ToyCopy (NOT DemoHash), and checks
        # ToyCopy.hash under the short name `hash`. Target `DemoHash.hash` must be skipped!
        self.write(
            "CslibFrontierTests/Crypto/CatalogCrossDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoSBox\n"
            "import CslibFrontier.Crypto.Primitives.ToyCopy\n"
            "open Cslib.Crypto.ToyCopy\n"
            "#guard hash [1] == 0\n",
        )
        self.write(
            "results/standards-cat-drift.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **Cross** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`), "
            "[DemoSBox.lean](../CslibFrontier/Crypto/Primitives/DemoSBox.lean) (`sbox`) "
            "| [CatalogCrossDrift.lean](../CslibFrontierTests/Crypto/CatalogCrossDrift.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)

        # Partial local shadow: one verified guard on canonical `Cslib.Crypto.DemoHash.hash` MUST
        # NOT swallow a second guard that calls a locally shadowed `private def hash`.
        self.write(
            "CslibFrontierTests/Crypto/CatalogPartialShadow.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def hash (xs : List Nat) : Nat := 999\n"
            "#guard Cslib.Crypto.DemoHash.hash [1] == 1\n"
            "#guard hash [1] == 999\n",
        )
        self.write(
            "results/standards-cat-drift.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **Partial** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`) "
            "| [CatalogPartialShadow.lean](../CslibFrontierTests/Crypto/CatalogPartialShadow.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)
        self.assertIn("shadows", err)

    def test_import_all_variants_and_transitive_import_reachability(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/Other.lean",
            "module\npublic section\ndef otherFn (x : Nat) : Nat := x\n",
        )
        self.write(
            "CslibFrontier/Crypto/Primitives/Reexport.lean",
            "module\npublic import CslibFrontier.Crypto.Primitives.DemoHash\n",
        )
        # Test importing ONLY an unrelated module must fail (cross-module drift guard).
        self.write(
            "CslibFrontierTests/Crypto/UnrelatedImport.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.Other\n"
            "theorem vec_x : Cslib.Crypto.DemoHash.hash [] = 0 := by decide\n",
        )
        self.write(
            "results/standards-imports.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Cross | `Cslib.Crypto.DemoHash.hash` | [UnrelatedImport.lean](../CslibFrontierTests/Crypto/UnrelatedImport.lean) `vec_x` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("missing_library_import", err)

        # Transitive import and all Lean 4 `import all` forms pass.
        for imp_line in (
            "import CslibFrontier.Crypto.Primitives.Reexport",
            "import all CslibFrontier.Crypto.Primitives.DemoHash",
            "public import all CslibFrontier.Crypto.Primitives.DemoHash",
            "meta import all CslibFrontier.Crypto.Primitives.DemoHash",
        ):
            with self.subTest(imp_line=imp_line):
                self.write(
                    "CslibFrontierTests/Crypto/UnrelatedImport.lean",
                    f"module\n{imp_line}\n"
                    "theorem vec_x : Cslib.Crypto.DemoHash.hash [] = 0 := by decide\n",
                )
                code, _, err = self.run_main("--base", self.base_sha)
                self.assertEqual((code, err), (0, ""))

    def test_catches_two_definition_drift_toy_copy_and_namespace_shadow(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/ToyDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def toyHash (xs : List Nat) : Nat := xs.length\n"
            "theorem vec_toy : toyHash [1] = 1 := by decide\n",
        )
        self.write(
            "results/standards-drift.md",
            "| Item | Canonical constant | Test file | Vector declaration |\n"
            "|---|---|---|---|\n"
            "| Toy | `DemoHash.hash` | `CslibFrontierTests/Crypto/ToyDrift.lean` | `vec_toy` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)

        # Namespace-qualified local shadow (`namespace DemoHash; private def hash := 999`)
        # must ALSO be caught when the test calls `DemoHash.hash`!
        self.write(
            "CslibFrontierTests/Crypto/ShadowDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "namespace DemoHash\n"
            "private def hash (xs : List Nat) : Nat := 999\n"
            "end DemoHash\n"
            "theorem vec_shadow : DemoHash.hash [1, 2] = 999 := by decide\n",
        )
        self.write(
            "results/standards-drift.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Shadow | `Cslib.Crypto.DemoHash.hash` "
            "| [ShadowDrift.lean](../CslibFrontierTests/Crypto/ShadowDrift.lean) `vec_shadow` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)
        self.assertIn("locally shadowed", err)

        # Explicit non-shadowed qualification (`_root_.Cslib.Crypto.DemoHash.hash`) passes.
        self.write(
            "CslibFrontierTests/Crypto/ShadowDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "namespace DemoHash\n"
            "private def hash (xs : List Nat) : Nat := 999\n"
            "end DemoHash\n"
            "theorem vec_shadow : _root_.Cslib.Crypto.DemoHash.hash [1, 2] = 2 := by decide\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

    def test_rejects_decl_name_and_dead_proof_body_bypasses_and_handles_short_helper_name(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/Bypasses.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem hash : 1 = 1 := by decide\n"
            "theorem dead_let : 1 = 1 := by\n"
            "  let _ := hash\n"
            "  decide\n"
            "-- Single-letter helper `f` (substring of `def`) legitimately reaches `hash`.\n"
            "private def f : Bool := hash [] == 0\n"
            "theorem vec_f : f = true := by decide\n",
        )
        self.write(
            "results/standards-bypasses.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| DeclName | `Cslib.Crypto.DemoHash.hash` | [Bypasses.lean](../CslibFrontierTests/Crypto/Bypasses.lean) `hash` |\n"
            "| DeadLet | `Cslib.Crypto.DemoHash.hash` | [Bypasses.lean](../CslibFrontierTests/Crypto/Bypasses.lean) `dead_let` |\n"
            "| ShortHelper | `Cslib.Crypto.DemoHash.hash` | [Bypasses.lean](../CslibFrontierTests/Crypto/Bypasses.lean) `vec_f` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("two_definition_drift"), 2)
        self.assertNotIn("ShortHelper", err)

        # Verify distinct entry keys for multiple rows referencing the same constant.
        entries = csdv.parse_standards_text(
            self.root,
            "results/standards-bypasses.md",
            (self.root / "results/standards-bypasses.md").read_text(encoding="utf-8"),
        )
        self.assertEqual(len({e.key for e in entries}), 3)

    def test_strict_spec_file_resolution_and_file_level_sorry_code(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/Empty.lean",
            "module\npublic section\ndef unrelated : Nat := 0\n",
        )
        self.write(
            "results/standards-strict-spec.md",
            "| Item | Spec file | Canonical constant | Test vector |\n"
            "|---|---|---|---|\n"
            "| WrongFile | [Empty.lean](../CslibFrontier/Crypto/Primitives/Empty.lean) "
            "| `Cslib.Crypto.DemoHash.hash` | [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)
        (self.root / "results/standards-strict-spec.md").unlink()

        # File-level mode reports `sorry_in_vector_test` (not `missing_decide_proof`) when
        # candidate tests referencing the canonical constant contain `sorry`.
        self.write(
            "CslibFrontierTests/Crypto/SorryOnly.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "theorem vec_s : Cslib.Crypto.DemoHash.hash [] = 0 := by sorry\n",
        )
        self.write(
            "results/standards-sorry-file.md",
            "| Item | Canonical constant | Test file |\n"
            "|---|---|---|\n"
            "| SorryFile | `Cslib.Crypto.DemoHash.hash` | `CslibFrontierTests/Crypto/SorryOnly.lean` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("sorry_in_vector_test", err)
        self.assertNotIn("missing_decide_proof", err)

    def test_ignores_comments_and_strings_and_rejects_native_decide_and_sorry(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/Sneaky.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "theorem vec_comment : 1 = 1 := by\n"
            "  -- Cslib.Crypto.DemoHash.hash\n"
            "  decide\n"
            "theorem vec_string : \"Cslib.Crypto.DemoHash.hash\" = \"Cslib.Crypto.DemoHash.hash\" := by decide\n"
            "theorem vec_native : Cslib.Crypto.DemoHash.hash [] = 0 := by native_decide\n"
            "theorem vec_sorry : decide (Cslib.Crypto.DemoHash.hash [] = 0) = true := by sorry\n",
        )
        self.write(
            "results/standards-sneaky.md",
            "| Item | Constant | Test vector |\n"
            "|---|---|---|\n"
            "| Comment | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_comment` |\n"
            "| String | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_string` |\n"
            "| Native | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_native` |\n"
            "| Sorry | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_sorry` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("two_definition_drift"), 2)
        self.assertIn("uses_native_decide", err)
        self.assertIn("sorry_in_vector_test", err)

    def test_catches_security_theorem_drift(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/Other.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.Other\n"
            "def otherHash (x : Nat) : Nat := x\n"
            "theorem unrelated_thm : otherHash 0 = 0 := rfl\n"
            "def hash (xs : List Nat) : Nat := 0\n"
            "theorem wrong_module_thm : hash [] = 0 := rfl\n"
            "end Cslib.Crypto.Other\n",
        )
        self.write(
            "results/standards-thm-drift.md",
            "| Item | Canonical constant | Security theorem | Test file |\n"
            "|---|---|---|---|\n"
            "| Drift | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.Other.unrelated_thm` "
            "| `CslibFrontierTests.Crypto.DemoHash` |\n"
            "| CrossMod | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.Other.wrong_module_thm` "
            "| `CslibFrontierTests.Crypto.DemoHash` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertEqual(err.count("security_theorem_drift"), 2)
        self.assertIn("does not import", err)

        # File-level Schema A parity: a verified canonical `decide` test must not swallow
        # a sibling `decide` test calling a locally shadowed `private def hash`.
        self.write(
            "CslibFrontierTests/Crypto/FilePartialShadow.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def hash (xs : List Nat) : Nat := 999\n"
            "theorem vec_ok : Cslib.Crypto.DemoHash.hash [1] = 1 := by decide\n"
            "theorem vec_shadow : hash [1] = 999 := by decide\n",
        )
        self.write(
            "results/standards-thm-drift.md",
            "| Item | Canonical constant | Test file |\n"
            "|---|---|---|\n"
            "| Partial | `Cslib.Crypto.DemoHash.hash` | `CslibFrontierTests/Crypto/FilePartialShadow.lean` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)
        self.assertIn("locally shadows", err)

    def test_ratchet_baseline_and_custom_glob(self) -> None:
        self.write(
            "custom/std-alpha.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Broken | `Cslib.Crypto.DemoHash.hash` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `vec_x` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "legacy broken entry")
        legacy_base = self.git("rev-parse", "HEAD").strip()

        code, _, err = self.run_main("--base", legacy_base, "--standards-glob", "custom/std-*.md")
        self.assertEqual((code, err), (0, ""))

        code, _, err = self.run_main("--all", "--standards-glob", "custom/std-*.md")
        self.assertEqual(code, 1)
        self.assertIn("missing_test_file", err)

        entries = csdv.parse_standards_text(
            self.root,
            "custom/std-alpha.md",
            (self.root / "custom/std-alpha.md").read_text(encoding="utf-8"),
        )
        baseline = self.write(
            "scripts/std_baseline.json",
            json.dumps({
                entries[0].key: {
                    "file": "custom/std-alpha.md",
                    "why": "tracked follow-up",
                }
            }),
        )
        code, out, err = self.run_main(
            "--all",
            "--standards-glob",
            "custom/std-*.md",
            "--baseline",
            str(baseline),
        )
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 baselined", out)

        code, out, err = self.run_main("--report", "--standards-glob", "custom/std-*.md")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("missing_test_file", out)

    def test_ratchet_triggers_when_referenced_test_file_breaks(self) -> None:
        self.write(
            "results/standards-live.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Live | `Cslib.Crypto.DemoHash.hash` | [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "add clean standards file")
        clean_base = self.git("rev-parse", "HEAD").strip()

        self.write(
            "CslibFrontierTests/Crypto/DemoHash.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem vec_empty : hash [] = 0 := rfl\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("missing_decide_proof", err)

    def test_file_level_anonymous_example_and_missing_import(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/AnonVec.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "example : Cslib.Crypto.DemoHash.hash [1] = 1 := by decide\n",
        )
        self.write(
            "results/standards-anon.md",
            "| Item | Canonical constant | Test file |\n"
            "|---|---|---|\n"
            "| Anon | `Cslib.Crypto.DemoHash.hash` | `CslibFrontierTests/Crypto/AnonVec.lean` |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 verified", out)

        self.write(
            "CslibFrontierTests/Crypto/AnonVec.lean",
            "module\n"
            "example : Cslib.Crypto.DemoHash.hash [1] = 1 := by decide\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("missing_library_import", err)

    def test_ratchet_catches_deleted_and_renamed_referenced_files(self) -> None:
        self.write(
            "results/standards-del.md",
            "| Item | Spec file | Canonical constant | Test vector |\n"
            "|---|---|---|---|\n"
            "| Del | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) "
            "| `Cslib.Crypto.DemoHash.hash` | [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "commit clean standards entry")
        clean_base = self.git("rev-parse", "HEAD").strip()

        # Deleting the referenced test file without touching results/standards-del.md must fail!
        test_path = self.root / "CslibFrontierTests/Crypto/DemoHash.lean"
        saved_test = test_path.read_text(encoding="utf-8")
        test_path.unlink()
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("missing_test_file", err)

        # Renaming the referenced test file away without updating standards must also fail!
        self.write("CslibFrontierTests/Crypto/DemoHashMoved.lean", saved_test)
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("missing_test_file", err)
        (self.root / "CslibFrontierTests/Crypto/DemoHashMoved.lean").unlink()
        self.write("CslibFrontierTests/Crypto/DemoHash.lean", saved_test)

        # Deleting the referenced spec file without touching results/standards-del.md must fail!
        spec_path = self.root / "CslibFrontier/Crypto/Primitives/DemoHash.lean"
        spec_path.unlink()
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("missing_spec_file", err)

    def test_catalog_explicit_decl_names_prevent_unlisted_shadow_fp_and_toy_bypass(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/ExplicitSpec.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.ExplicitDemo\n"
            "def sha256 (x : Nat) : Nat := x\n"
            "def msg : Nat := 0\n"
            "def blockSize : Nat := 64\n"
            "theorem helper_thm : True := trivial\n"
            "end Cslib.Crypto.ExplicitDemo\n",
        )
        # 1. False-positive regression: local `private def msg` must NOT shadow unlisted `Demo.msg`
        #    when the catalog row explicitly lists only (`sha256`).
        self.write(
            "CslibFrontierTests/Crypto/HashTest.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.ExplicitSpec\n"
            "open Cslib.Crypto.ExplicitDemo\n"
            "private def msg : Nat := 42\n"
            "#guard sha256 msg == 42\n",
        )
        self.write(
            "results/standards-explicit.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **SHA-256** | [ExplicitSpec.lean](../CslibFrontier/Crypto/Primitives/ExplicitSpec.lean) (`sha256`) "
            "| [HashTest.lean](../CslibFrontierTests/Crypto/HashTest.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        # 2. False-negative regression: calling a toy copy alongside an unlisted `blockSize`
        #    constant must FAIL when (`sha256`) is explicitly listed.
        self.write(
            "CslibFrontierTests/Crypto/BypassTest.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.ExplicitSpec\n"
            "open Cslib.Crypto.ExplicitDemo\n"
            "private def toySha256 (x : Nat) : Nat := 999\n"
            "#guard toySha256 0 == 999 && blockSize == 64\n",
        )
        self.write(
            "results/standards-explicit.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **SHA-256** | [ExplicitSpec.lean](../CslibFrontier/Crypto/Primitives/ExplicitSpec.lean) (`sha256`) "
            "| [BypassTest.lean](../CslibFrontierTests/Crypto/BypassTest.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)

        # 3. Module-level fallback (no explicit decls) includes only defining decls, never theorems.
        self.write(
            "CslibFrontierTests/Crypto/FallbackTest.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.ExplicitSpec\n"
            "open Cslib.Crypto.ExplicitDemo\n"
            "private def helper_thm : Nat := 7\n"
            "#guard sha256 helper_thm == 7\n",
        )
        self.write(
            "results/standards-explicit.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **SHA-256** | [ExplicitSpec.lean](../CslibFrontier/Crypto/Primitives/ExplicitSpec.lean) "
            "| [FallbackTest.lean](../CslibFrontierTests/Crypto/FallbackTest.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_unicode_identifiers_prefixed_guards_and_fenced_optout(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/UniHash.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.UniHash\n"
            "def hash₀ (xs : List Nat) : Nat := xs.length\n"
            "end Cslib.Crypto.UniHash\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/UniHash.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.UniHash\n"
            "open Cslib.Crypto.UniHash in\n"
            "set_option maxHeartbeats 400000 in\n"
            "#guard hash₀ [1, 2] == 2\n"
            "open Cslib.Crypto.UniHash\n"
            "theorem vec₀ : hash₀ [] = 0 := by decide\n",
        )
        self.write(
            "results/standards-unicode.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Uni-A | `Cslib.Crypto.UniHash.hash₀` "
            "| [UniHash.lean](../CslibFrontierTests/Crypto/UniHash.lean) `vec₀` |\n\n"
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **Uni-B** | [UniHash.lean](../CslibFrontier/Crypto/Primitives/UniHash.lean) (`hash₀`) "
            "| [UniHash.lean](../CslibFrontierTests/Crypto/UniHash.lean) | Test Vectors |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha, "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["summary"]["ok_entries"], 2)
        self.assertIn("interpreter_guard", payload["entries"][1]["verification_modes"])
        self.assertIn("kernel_decide", payload["entries"][1]["verification_modes"])

        # Opt-out comment inside a fenced code block must NOT suppress unrecognized-schema failure.
        self.write(
            "results/standards-fenced-optout.md",
            "```markdown\n"
            "<!-- single-def-vectors: catalog-only -->\n"
            "```\n\n"
            "| Weird Col A | Weird Col B |\n"
            "|---|---|\n"
            "| foo | bar |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("unrecognized_standards_schema", err)

        # Whitespace-only exempt reason must NOT suppress unrecognized-schema failure.
        self.write(
            "results/standards-fenced-optout.md",
            "<!-- single-def-vectors: exempt (   ) -->\n"
            "| Weird Col A | Weird Col B |\n"
            "|---|---|\n"
            "| foo | bar |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("unrecognized_standards_schema", err)

        # Non-empty exempt reason passes cleanly.
        self.write(
            "results/standards-fenced-optout.md",
            "<!-- single-def-vectors: exempt (prose summary only) -->\n"
            "| Weird Col A | Weird Col B |\n"
            "|---|---|\n"
            "| foo | bar |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_ratchet_catches_implicit_schema_a_spec_and_security_mutations(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSec.lean",
            "module\n"
            "public import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "public section\n"
            "namespace Cslib.Crypto.DemoSec\n"
            "theorem demo_sec_thm (xs : List Nat) : Cslib.Crypto.DemoHash.hash xs = xs.length := rfl\n"
            "end Cslib.Crypto.DemoSec\n",
        )
        # Schema A entry WITHOUT explicit `Spec file` column and WITHOUT explicit security file link.
        self.write(
            "results/standards-implicit.md",
            "| Item | Canonical constant | Security theorem | Test vector |\n"
            "|---|---|---|---|\n"
            "| Implicit | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.DemoSec.demo_sec_thm` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "commit implicit schema A entry")
        clean_base = self.git("rev-parse", "HEAD").strip()

        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual((code, err), (0, ""))

        spec_path = self.root / "CslibFrontier/Crypto/Primitives/DemoHash.lean"
        saved_spec = spec_path.read_text(encoding="utf-8")
        sec_path = self.root / "CslibFrontier/Crypto/Primitives/DemoSec.lean"
        saved_sec = sec_path.read_text(encoding="utf-8")

        # 1. Deleting the implicitly resolved spec file must trigger ratchet failure.
        spec_path.unlink()
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)

        # 2. Privatizing the implicitly resolved spec constant must trigger ratchet failure.
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoHash.lean",
            saved_spec.replace("def hash ", "private def hash "),
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)

        # 3. Renaming the implicitly resolved spec constant must trigger ratchet failure.
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoHash.lean",
            saved_spec.replace("def hash ", "def hashV2 "),
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)
        self.write("CslibFrontier/Crypto/Primitives/DemoHash.lean", saved_spec)

        # 4. Deleting an implicitly resolved security-theorem file (not imported by test) must fail.
        sec_path.unlink()
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_security_theorem", err)

        # 5. Privatizing an implicitly resolved security theorem must fail.
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSec.lean",
            saved_sec.replace("theorem demo_sec_thm", "private theorem demo_sec_thm"),
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_security_theorem", err)

    def test_malformed_spec_and_security_files_and_sorry_in_guard(self) -> None:
        # Unclosed block comment in explicit `spec_file` must report a clean violation (no traceback).
        self.write(
            "CslibFrontier/Crypto/Primitives/BrokenSpec.lean",
            "module\n/- unclosed block comment\ndef brokenHash (x : Nat) : Nat := x\n",
        )
        self.write(
            "results/standards-parse-spec.md",
            "| Item | Spec file | Canonical constant | Test vector |\n"
            "|---|---|---|---|\n"
            "| BadSpec | [BrokenSpec.lean](../CslibFrontier/Crypto/Primitives/BrokenSpec.lean) "
            "| `brokenHash` | [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("spec_parse_error", err)
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("spec_parse_error", out)
        (self.root / "results/standards-parse-spec.md").unlink()

        # Unclosed block comment in explicit `security_files` must report a clean violation (no traceback).
        self.write(
            "CslibFrontier/Crypto/Primitives/BrokenSec.lean",
            "module\n/- unclosed block comment\ntheorem broken_thm : True := trivial\n",
        )
        self.write(
            "results/standards-parse-sec.md",
            "| Item | Canonical constant | Security theorem | Test vector |\n"
            "|---|---|---|---|\n"
            "| BadSec | `Cslib.Crypto.DemoHash.hash` "
            "| [BrokenSec.lean](../CslibFrontier/Crypto/Primitives/BrokenSec.lean) `broken_thm` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("security_parse_error", err)
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("security_parse_error", out)
        (self.root / "results/standards-parse-sec.md").unlink()

        # `#guard` containing `sorry` or `admit` in a Schema B catalog test must fail with `sorry_in_vector_test`.
        self.write(
            "CslibFrontierTests/Crypto/SorryGuard.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "#guard (by sorry : Bool) || hash [1, 2] == 2\n",
        )
        self.write(
            "results/standards-sorry-guard.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **SorryGuard** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`) "
            "| [SorryGuard.lean](../CslibFrontierTests/Crypto/SorryGuard.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("sorry_in_vector_test", err)

    def test_module_private_decls_rejected_and_ratchet_caught(self) -> None:
        # Lean 4 `module`-private declarations (outside `public section`, no `private` keyword)
        # must be rejected for canonical constants, security theorems, and catalog fallback.
        self.write(
            "CslibFrontier/Crypto/Primitives/ModPriv.lean",
            "module\n"
            "public import CslibFrontier.Init\n"
            "namespace Cslib.Crypto.ModPriv\n"
            "def hiddenHash (xs : List Nat) : Nat := xs.length\n"
            "theorem hiddenSec (xs : List Nat) : hiddenHash xs = xs.length := rfl\n"
            "end Cslib.Crypto.ModPriv\n"
            "public section\n"
            "namespace Cslib.Crypto.ModPriv\n"
            "def visibleOther (x : Nat) : Nat := x\n"
            "end Cslib.Crypto.ModPriv\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/ModPrivTest.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.ModPriv\n"
            "open Cslib.Crypto.ModPriv\n"
            "theorem vec_hidden : hiddenHash [] = 0 := by decide\n"
            "#guard hiddenHash [] == 0\n",
        )
        # 1. Schema A canonical constant + security theorem.
        self.write(
            "results/standards-modpriv.md",
            "| Item | Canonical constant | Security theorem | Test vector |\n"
            "|---|---|---|---|\n"
            "| PrivConst | `Cslib.Crypto.ModPriv.hiddenHash` | `Cslib.Crypto.ModPriv.hiddenSec` "
            "| [ModPrivTest.lean](../CslibFrontierTests/Crypto/ModPrivTest.lean) `vec_hidden` |\n"
            "| PrivSec | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.ModPriv.hiddenSec` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)
        self.assertIn("unresolved_security_theorem", err)

        # 2. Schema B explicit declaration and module-level fallback.
        self.write(
            "results/standards-modpriv.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **ModPrivExplicit** | [ModPriv.lean](../CslibFrontier/Crypto/Primitives/ModPriv.lean) (`hiddenHash`) "
            "| [ModPrivTest.lean](../CslibFrontierTests/Crypto/ModPrivTest.lean) | Test Vectors |\n"
            "| **ModPrivFallback** | [ModPriv.lean](../CslibFrontier/Crypto/Primitives/ModPriv.lean) "
            "| [ModPrivTest.lean](../CslibFrontierTests/Crypto/ModPrivTest.lean) | Test Vectors |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)
        self.assertIn("two_definition_drift", err)
        (self.root / "results/standards-modpriv.md").unlink()

        # 3. Ratchet: moving an implicitly resolved spec constant or security theorem outside
        #    `public section` (without the `private` keyword) must trigger ratchet failure.
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSecMod.lean",
            "module\n"
            "public import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "public section\n"
            "namespace Cslib.Crypto.DemoSecMod\n"
            "theorem sec_thm (xs : List Nat) : Cslib.Crypto.DemoHash.hash xs = xs.length := rfl\n"
            "end Cslib.Crypto.DemoSecMod\n",
        )
        self.write(
            "results/standards-modpriv-ratchet.md",
            "| Item | Canonical constant | Security theorem | Test vector |\n"
            "|---|---|---|---|\n"
            "| Ratchet | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.DemoSecMod.sec_thm` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "commit public module declarations")
        clean_base = self.git("rev-parse", "HEAD").strip()

        spec_path = self.root / "CslibFrontier/Crypto/Primitives/DemoHash.lean"
        saved_spec = spec_path.read_text(encoding="utf-8")
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoHash.lean",
            saved_spec.replace("public section\n", ""),
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_spec_constant", err)
        self.write("CslibFrontier/Crypto/Primitives/DemoHash.lean", saved_spec)

        sec_path = self.root / "CslibFrontier/Crypto/Primitives/DemoSecMod.lean"
        saved_sec = sec_path.read_text(encoding="utf-8")
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoSecMod.lean",
            saved_sec.replace("public section\n", ""),
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("unresolved_security_theorem", err)

    def test_multi_vector_partial_sorry_native_decide_and_signature_embedded_sorry(self) -> None:
        # 1. Schema A file-level mode: one valid `decide` proof MUST NOT swallow sibling `sorry`
        #    or `native_decide` declarations, nor signature-embedded `sorry`/`native_decide`.
        cases_schema_a = [
            (
                "sorry_in_vector_test",
                "theorem vec_ok : hash [] = 0 := by decide\n"
                "theorem vec_bad : hash [1] = 1 := by sorry\n",
            ),
            (
                "uses_native_decide",
                "theorem vec_ok : hash [] = 0 := by decide\n"
                "theorem vec_bad : hash [1] = 1 := by native_decide\n",
            ),
            (
                "sorry_in_vector_test",
                "theorem vec_sig_sorry : hash (by sorry) = 0 := by decide\n",
            ),
            (
                "sorry_in_vector_test",
                "theorem vec_ok : hash [] = 0 := by decide\n"
                "theorem vec_sig_sorry (h : True := by sorry) : hash [1] = 1 := by decide\n",
            ),
            (
                "uses_native_decide",
                "theorem vec_sig_native (h : 0 = 0 := by native_decide) : hash [] = 0 := by decide\n",
            ),
        ]
        self.write(
            "results/standards-partial-a.md",
            "| Item | Canonical constant | Test file |\n"
            "|---|---|---|\n"
            "| PartialA | `Cslib.Crypto.DemoHash.hash` | `CslibFrontierTests/Crypto/PartialA.lean` |\n",
        )
        for expected_code, body in cases_schema_a:
            with self.subTest(schema="A", expected_code=expected_code, body=body):
                self.write(
                    "CslibFrontierTests/Crypto/PartialA.lean",
                    "module\n"
                    "import CslibFrontier.Crypto.Primitives.DemoHash\n"
                    "open Cslib.Crypto.DemoHash\n"
                    + body,
                )
                code, _, err = self.run_main("--all")
                self.assertEqual(code, 1)
                self.assertIn(expected_code, err)

        # Explicit Schema A vector decl with signature-embedded `sorry`/`native_decide` must fail.
        self.write(
            "CslibFrontierTests/Crypto/PartialA.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem vec_sig_sorry : hash (by sorry) = 0 := by decide\n"
            "theorem vec_sig_native (h : 0 = 0 := by native_decide) : hash [] = 0 := by decide\n",
        )
        self.write(
            "results/standards-partial-a.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| SigSorry | `Cslib.Crypto.DemoHash.hash` | [PartialA.lean](../CslibFrontierTests/Crypto/PartialA.lean) `vec_sig_sorry` |\n"
            "| SigNative | `Cslib.Crypto.DemoHash.hash` | [PartialA.lean](../CslibFrontierTests/Crypto/PartialA.lean) `vec_sig_native` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("sorry_in_vector_test", err)
        self.assertIn("uses_native_decide", err)
        (self.root / "results/standards-partial-a.md").unlink()

        # 2. Schema B catalog mode: partial `sorry`/`admit` in `#guard` or theorem, signature-embedded
        #    `sorry`, and `native_decide` inside `#guard` must fail unconditionally.
        cases_schema_b = [
            (
                "sorry_in_vector_test",
                "#guard hash [1] == 1\n"
                "#guard (by sorry : Bool) || hash [2] == 2\n",
            ),
            (
                "sorry_in_vector_test",
                "#guard hash [1] == 1\n"
                "theorem vec_bad : hash [2] = 2 := by sorry\n",
            ),
            (
                "sorry_in_vector_test",
                "theorem vec_ok : hash [] = 0 := by decide\n"
                "theorem vec_sig_sorry : hash (by admit) = 0 := by decide\n",
            ),
            (
                "uses_native_decide",
                "#guard hash [1] == 1\n"
                "#guard (by native_decide : Bool) && hash [2] == 2\n",
            ),
        ]
        self.write(
            "results/standards-partial-b.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **PartialB** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`) "
            "| [PartialB.lean](../CslibFrontierTests/Crypto/PartialB.lean) | Test Vectors |\n",
        )
        for expected_code, body in cases_schema_b:
            with self.subTest(schema="B", expected_code=expected_code, body=body):
                self.write(
                    "CslibFrontierTests/Crypto/PartialB.lean",
                    "module\n"
                    "import CslibFrontier.Crypto.Primitives.DemoHash\n"
                    "open Cslib.Crypto.DemoHash\n"
                    + body,
                )
                code, _, err = self.run_main("--all")
                self.assertEqual(code, 1)
                self.assertIn(expected_code, err)

        # `#guard_msgs in #guard ...` and `#guard (let x := ... in ...)` are both recognized cleanly.
        self.write(
            "CslibFrontierTests/Crypto/PartialB.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "#guard_msgs in #guard hash [1, 2] == 2\n"
            "#guard (let n := hash [1] in n == 1)\n",
        )
        code, out, err = self.run_main("--all", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(len(payload["entries"][0]["verified_vectors"]), 2)

    def test_schema_b_formatted_badges_foundations_dep_isolation_and_missing_sec_file(self) -> None:
        # 1. Markdown-formatted `Assurance Badges` (`**Test Vectors**`, `` `Test Vectors` ``)
        #    must still enforce vector checks.
        self.write(
            "CslibFrontierTests/Crypto/EmptyTest.lean",
            "module\nimport CslibFrontier.Crypto.Primitives.DemoHash\n",
        )
        for badge_cell in ("`Spec & Wire`, `Test Vectors`", "**Test Vectors**", "_Spec & Wire_, **`Test Vectors`**"):
            with self.subTest(badge_cell=badge_cell):
                self.write(
                    "results/standards-badges.md",
                    "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
                    "|---|---|---|---|\n"
                    "| **BadgeDemo** | [DemoHash.lean](../CslibFrontier/Crypto/Primitives/DemoHash.lean) (`hash`) "
                    f"| [EmptyTest.lean](../CslibFrontierTests/Crypto/EmptyTest.lean) | {badge_cell} |\n",
                )
                code, _, err = self.run_main("--all")
                self.assertEqual(code, 1)
                self.assertIn("two_definition_drift", err)
        (self.root / "results/standards-badges.md").unlink()

        # 2. Generic `CslibFrontier.Foundations.*` imports shared by unrelated Crypto modules must
        #    NOT bypass `missing_library_import` in Schema B.
        self.write(
            "CslibFrontier/Foundations/Data/Finset/Expect.lean",
            "module\npublic section\ndef expectVal : Nat := 0\n",
        )
        self.write(
            "CslibFrontier/Crypto/Primitives/AMDCodeDemo.lean",
            "module\n"
            "public import CslibFrontier.Foundations.Data.Finset.Expect\n"
            "public section\n"
            "namespace Cslib.Crypto.AMDCodeDemo\n"
            "def amdEncode (x : Nat) : Nat := x + expectVal\n"
            "end Cslib.Crypto.AMDCodeDemo\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/UnrelatedFoundations.lean",
            "module\n"
            "import CslibFrontier.Foundations.Data.Finset.Expect\n"
            "#guard expectVal == 0\n",
        )
        self.write(
            "results/standards-foundations.md",
            "| Standard & Spec Revision | Lean Modules & Key Declarations | Test Vectors / Witnesses | Assurance Badges |\n"
            "|---|---|---|---|\n"
            "| **AMD** | [AMDCodeDemo.lean](../CslibFrontier/Crypto/Primitives/AMDCodeDemo.lean) (`amdEncode`) "
            "| [UnrelatedFoundations.lean](../CslibFrontierTests/Crypto/UnrelatedFoundations.lean) | Spec & Wire |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("missing_library_import", err)
        (self.root / "results/standards-foundations.md").unlink()

        # 3. Schema A row linking a nonexistent security file without a theorem name must fail.
        self.write(
            "results/standards-missing-sec.md",
            "| Item | Canonical constant | Security theorem | Test vector |\n"
            "|---|---|---|---|\n"
            "| MissingSec | `Cslib.Crypto.DemoHash.hash` "
            "| [NoSuchSec.lean](../CslibFrontier/Crypto/Primitives/NoSuchSec.lean) "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("missing_security_file", err)


if __name__ == "__main__":
    unittest.main()
