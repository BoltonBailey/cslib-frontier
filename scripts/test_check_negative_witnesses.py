"""Unit tests for scripts/check_negative_witnesses.py."""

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
import check_negative_witnesses as cnw  # noqa: E402

HEADER = (
    "module\n"
    "-- upstream: candidate\n"
    "public import CslibFrontier.Crypto.Game\n"
    "public section\n"
    "namespace Cslib.Crypto.Demo\n\n"
)


class NegativeWitnessesTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="negative-witnesses-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Crypto/Legacy/Old.lean",
            HEADER
            + "def legacyUnwitnessedGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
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
            code = cnw.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_unchanged_and_renamed_legacy_games_are_grandfathered(self) -> None:
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        self.git("mv", "CslibFrontier/Crypto/Legacy/Old.lean", "CslibFrontier/Crypto/Legacy/Moved.lean")
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_rejects_false_positive_non_witness_probes(self) -> None:
        false_probes = [
            "theorem p_forall_gt : ∀ n > 0, toyForgingGame n = toyForgingGame n := fun _ _ => rfl",
            "theorem p_forall_ne : ∀ x ≠ 0, toyForgingGame x = toyForgingGame x := fun _ _ => rfl",
            "theorem p_sum_one : ∑ b, toyForgingGame 0 b = 1 := rfl",
            "theorem p_exists_upper : ∃ c > 0, Game.succProbability (toyForgingGame 0) ≤ c := rfl",
            "theorem p_sub_zero : Game.succProbability (toyForgingGame 0) = 1 - 1 := rfl",
            "theorem p_decide_wrap : decide (Game.succProbability (toyForgingGame 0) = 1) = true := rfl",
            "theorem p_paren_imp : ((hn : 0 < n) → Game.succProbability (toyForgingGame n) ≤ 1) := rfl",
            "theorem p_let_upper : let c := 1; Game.succProbability (toyForgingGame c) ≤ 1 := rfl",
            "theorem p_set_neg : {b | ¬ b = true} = {false} ∧ Game.succProbability (toyForgingGame 0) ≤ 1 := rfl",
            "theorem p_reduction (hn : 0 < n) : Game.succProbability (toyForgingGame n) ≤ Game.succProbability (otherGame n) := rfl",
            "theorem p_zero_collapse : Game.SuccWithin (fun a _ => toyForgingGame a) Within (fun _ _ => 0) := rfl",
            "theorem p_body_only_neg : ¬ False := by let _ := toyForgingGame 0; exact id",
            "theorem p_trivial_neg (g := toyForgingGame 0) : ¬ False := id",
            "theorem p_trivial_false_arrow (g := toyForgingGame 0) : False -> False := id",
            "theorem p_nested_exists_and : (∃ c, 1 ≤ c ∧ Game.IndistinguishableWithin (fun _ => toyForgingGame 0) (fun _ => PMF.pure false) Within (fun _ _ => 0)) ∧ True := rfl",
            "theorem p_ascii_arrow : 0 < n -> Game.succProbability (toyForgingGame n) ≤ 1 := rfl",
            "theorem p_or_eq_one : True ∨ Game.succProbability (toyForgingGame 0) = 1 := Or.inl trivial",
            "theorem p_neg_or_true : ¬ Game.Indistinguishable (fun _ => toyForgingGame 0) (fun _ => PMF.pure false) ∨ True := Or.inr trivial",
            "theorem p_iff_rfl : Game.succProbability (toyForgingGame 0) = 1 ↔ Game.succProbability (toyForgingGame 0) = 1 := Iff.rfl",
            "theorem p_imp_iff_rfl : True → Game.succProbability (toyForgingGame 0) = 1 ↔ True → Game.succProbability (toyForgingGame 0) = 1 := Iff.rfl",
            "theorem p_imp_ascii_iff_rfl : True -> Game.succProbability (toyForgingGame 0) = 1 <-> True -> Game.succProbability (toyForgingGame 0) = 1 := Iff.rfl",
            "theorem p_or_and_eq_one : True ∨ False ∧ Game.succProbability (toyForgingGame 0) = 1 := Or.inl trivial",
            "theorem p_and_false_or_true : 0 < Game.succProbability (toyForgingGame 0) ∧ False ∨ True := Or.inr trivial",
            "theorem p_and_iff_rfl : Game.succProbability (toyForgingGame 0) = 1 ∧ True ↔ Game.succProbability (toyForgingGame 0) = 1 ∧ True := Iff.rfl",
            "theorem p_and_false_imp_false : Game.succProbability (toyForgingGame 0) = 1 ∧ False → False := fun h => h.2",
            "theorem p_or_forall_imp : True ∨ ∀ (_ : Unit), True → Game.succProbability (toyForgingGame 0) = 1 := Or.inl trivial",
            "theorem p_or_let_imp : True ∨ let _ := 0; True → Game.succProbability (toyForgingGame 0) = 1 := Or.inl trivial",
            "theorem p_neg_forall_attack : ¬ ∀ A, IsPPT A → Game.succProbability (toyForgingGame A) = 1 := rfl",
            "theorem p_neg_exists_and_attack : ¬ ∃ A, True ∧ Game.succProbability (toyForgingGame A) = 1 := rfl",
            "theorem p_and_neg_exists_attack : True ∧ ¬ ∃ A, True ∧ Game.succProbability (toyForgingGame A) = 1 := rfl",
            "theorem p_neg_paren_attack : ¬ (Game.succProbability (toyForgingGame 0) = 1) := rfl",
            "theorem p_attack_imp_false : Game.succProbability (toyForgingGame 0) > 0 → False := rfl",
            "theorem p_conj_crosstalk_thm : Game.succProbability (otherGame 0) = 1 ∧ Game.succProbability (toyForgingGame 0) = 0 := rfl",
            "example : Game.succProbability (otherGame 0) = 1 ∧ Game.succProbability (toyForgingGame 0) = 0 := rfl",
            "theorem p_let_crosstalk : let g₁ := otherGame 0; let g₂ := toyForgingGame 0; Game.succProbability g₁ = 1 ∧ Game.succProbability g₂ = 0 := rfl",
            "example : Game.succProbability (otherGame 0) = 1 := by let _ := toyForgingGame 0; rfl",
            "theorem p_div_paren_zero : Game.succProbability (toyForgingGame 0) = (1 : ℝ≥0) / (0 : ℝ≥0) := rfl",
            "theorem p_le_div_paren_zero : (1 : ℝ≥0) / (0 : ℝ≥0) ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_inv_paren_zero : Game.succProbability (toyForgingGame 0) = (0)⁻¹ := rfl",
            "theorem p_inv_typed_zero : Game.succProbability (toyForgingGame 0) = (0 : ℝ≥0)⁻¹ := rfl",
            "theorem p_div_zero_pow : (1 : ℝ≥0) / (0 : ℝ≥0) ^ 2 ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_div_sub_zero : (1 : ℝ≥0) / (1 - 1) ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_inv_sub_zero : (1 - 1 : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_div_mul_zero : (1 : ℝ≥0) / (1 * 0) ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_inv_mul_zero : (1 * 0 : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_div_zero_mul : (1 : ℝ≥0) / (0 * q) ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_inv_zero_mul : (0 * 1 : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem p_exists_div_var : ∃ n : ℕ, (1 : ℝ≥0) / n ≤ Game.succProbability (toyForgingGame 0) := ⟨0, by simp⟩",
            "theorem p_exists_inv_var : ∃ n : ℕ, (n : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := ⟨0, by simp⟩",
            "theorem p_exists_div_typed_var : ∃ n : ℕ, (1 : ℝ≥0) / (n : ℝ≥0) ≤ Game.succProbability (toyForgingGame 0) := ⟨0, by simp⟩",
            "theorem p_exists_inv_mul_var : ∃ n : ℕ, (2 * n : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := ⟨0, by simp⟩",
            "theorem p_exists_let_div_var : ∃ n : ℕ, let d := n; (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := ⟨0, by simp⟩",
            "private example : ¬ (1 = 2) := by let _ := toyForgingGame 0; decide",
            "private example : ¬ (true = false) := by let _ := toyForgingGame 0; decide",
            "private example (n : ℕ) : ¬ (n = n + 1) := by let _ := toyForgingGame 0; omega",
            "private example : let x := 1; ¬ (x = 2) := by let _ := toyForgingGame 0; decide",
            "theorem p_sorry : Game.succProbability (toyForgingGame 0) = 1 := by sorry",
        ]
        # Verify EVERY probe individually AND all together fail to witness `toyForgingGame`.
        for probe in false_probes:
            with self.subTest(probe=probe):
                self.write(
                    "CslibFrontier/Crypto/NewScheme/Security.lean",
                    HEADER
                    + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
                    + probe + "\n"
                    + "end Cslib.Crypto.Demo\n",
                )
                code, _, err = self.run_main("--base", self.base_sha)
                self.assertEqual(code, 1, f"probe falsely witnessed game: {probe}")
                self.assertIn("toyForgingGame", err)

    def test_valid_direct_attacks_and_inline_examples_pass(self) -> None:
        attack_theorems = [
            "theorem attack_eq_one : Game.succProbability (toyForgingGame 0) = 1 := rfl",
            "theorem attack_forall_eq_one : ∀ n > 0, Game.succProbability (toyForgingGame n) = 1 := fun _ _ => rfl",
            "theorem attack_exists_eq_one : ∃ a, Game.advantage (toyForgingGame a) (PMF.pure false) = 1 := rfl",
            "theorem attack_gt_zero : Game.succProbability (toyForgingGame 0) > 0 := rfl",
            "theorem attack_gt_half : Game.succProbability (toyForgingGame 0) > 1 / 2 := rfl",
            "theorem attack_lt_zero : 0 < Game.advantage (toyForgingGame 0) (PMF.pure false) := rfl",
            "theorem attack_ne_zero : Game.succProbability (toyForgingGame 0) ≠ 0 := rfl",
            "theorem attack_lower : 1 / 2 ≤ Game.advantage (toyForgingGame 0) (PMF.pure false) := rfl",
            "theorem attack_univ_inv_order (d : Nat) : (F.order d : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame d) := rfl",
            "theorem attack_univ_inv_q : ∀ q > 0, (q : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame q) := fun _ _ => rfl",
            "theorem attack_univ_q_exists_adv (q : Nat) : ∃ a, (q : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame a) := rfl",
            "theorem attack_univ_div_q (q : Nat) : (1 : ℝ≥0) / q ≤ Game.succProbability (toyForgingGame q) := rfl",
            "theorem attack_pure : toyForgingGame 0 = PMF.pure true := rfl",
            "theorem attack_ascii_neg : Game.Indistinguishable (fun _ => toyForgingGame 0) (fun _ => PMF.pure false) -> False := rfl",
            "theorem attack_neg_forall_le_zero : ¬ ∀ A, IsPPT A → Game.advantage (toyForgingGame A) (PMF.pure false) ≤ 0 := rfl",
            "theorem attack_pr_bracket : Pr[toyForgingGame 0] = 1 := rfl",
            "theorem attack_via_let : let g := toyForgingGame 0; Game.succProbability g = 1 := rfl",
            "theorem attack_via_let_multiline :\n    let g : Game :=\n      toyForgingGame 0\n    Game.succProbability g = 1 := rfl",
            "theorem attack_via_let_chain : let g₁ := toyForgingGame 0; let g₂ := g₁; Game.succProbability g₂ = 1 := rfl",
            "theorem attack_via_default_binder (g := toyForgingGame 0) : Game.succProbability g = 1 := rfl",
            "theorem attack_conj : True ∧ ¬ Game.Indistinguishable (fun _ => toyForgingGame 0) (fun _ => PMF.pure false) := rfl",
            "private example : Game.succProbability (toyForgingGame 0) = 1 := rfl",
        ]
        for thm in attack_theorems:
            with self.subTest(thm=thm):
                self.write(
                    "CslibFrontier/Crypto/NewScheme/Security.lean",
                    HEADER
                    + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
                    + thm + "\n"
                    + "end Cslib.Crypto.Demo\n",
                )
                code, out, err = self.run_main("--base", self.base_sha)
                self.assertEqual((code, err), (0, ""))
                self.assertIn("passed", out)

    def test_linked_predicate_refutation_and_import_all_variants(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Alpha/Security.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.Alpha\n"
            "def realExperiment (x : Nat) : Experiment := pure true\n"
            "def AlphaSecure (s : Nat) : Prop := Game.Indistinguishable (fun _ => ProbComp.eval (realExperiment s)) (fun _ => PMF.pure false)\n"
            "end Cslib.Crypto.Alpha\n",
        )
        # Unrelated test file mentioning generic `realExperiment` without importing Alpha must NOT pass.
        self.write(
            "CslibFrontierTests/Crypto/Unrelated.lean",
            "module\n"
            "import CslibFrontier.Crypto.Beta.Security\n"
            "theorem unrelated_eq_one : Game.succProbability (ProbComp.eval (realExperiment 0)) = 1 := rfl\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.Alpha.realExperiment", err)

        # Standard and `import all` forms in the Alpha test file all satisfy the check.
        for imp_line in (
            "import CslibFrontier.Crypto.Alpha.Security",
            "import all CslibFrontier.Crypto.Alpha.Security",
            "public import all CslibFrontier.Crypto.Alpha.Security",
            "meta import all CslibFrontier.Crypto.Alpha.Security",
        ):
            with self.subTest(imp_line=imp_line):
                self.write(
                    "CslibFrontierTests/Crypto/AlphaSecurity.lean",
                    f"module\n{imp_line}\n"
                    "open Cslib.Crypto.Alpha\n"
                    "theorem not_alphaSecure_zero : ¬ AlphaSecure 0 := by intro h; exact h\n",
                )
                code, out, err = self.run_main("--base", self.base_sha)
                self.assertEqual((code, err), (0, ""))
                self.assertIn("passed", out)

    def test_annotations_require_real_distinct_witness_theorem(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/RefTest.lean",
            "module\n"
            "import CslibFrontier.Crypto.RefDemo.Security\n"
            "theorem real_attack : Game.succProbability (Cslib.Crypto.Demo.annotatedGame) = 1 := rfl\n"
            "theorem vacuous_true : True := trivial\n"
            "theorem other_attack : Game.succProbability (otherGame 0) = 1 := rfl\n"
            "theorem sneaky_tautology : ¬ (1 = 2) := by let _ := Cslib.Crypto.Demo.sneakyRefGame; decide\n"
            "theorem sorry_attack : Game.succProbability (Cslib.Crypto.Demo.badRefGame) = 1 := by sorry\n",
        )
        # Valid non-vacuous theorem reference + documented exemption pass.
        self.write(
            "CslibFrontier/Crypto/RefDemo/Security.lean",
            HEADER
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean real_attack\n"
            + "def annotatedGame : Game := PMF.pure false\n"
            + "-- negative-witness: exempt (paired ideal world witnessed via real game)\n"
            + "def idealGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        # Self-reference, vacuous `True := trivial`, unrelated attack, sorry-ed target, empty exempt,
        # and string decoy must ALL fail!
        self.write(
            "CslibFrontier/Crypto/RefDemo/Security.lean",
            HEADER
            + "-- negative-witness: selfRefGame\n"
            + "def selfRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean vacuous_true\n"
            + "def vacuousRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean other_attack\n"
            + "def unrelatedRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean sneaky_tautology\n"
            + "def sneakyRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean sorry_attack\n"
            + "def badRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: exempt ()\n"
            + "def emptyExemptGame : Game := PMF.pure false\n"
            + "def decoy : String := \"-- negative-witness: exempt (inside string)\"\n"
            + "def stringDecoyGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        for name in (
            "selfRefGame",
            "vacuousRefGame",
            "unrelatedRefGame",
            "sneakyRefGame",
            "badRefGame",
            "emptyExemptGame",
            "stringDecoyGame",
        ):
            self.assertIn(name, err)

    def test_ignores_non_game_helpers_private_defs_internal_file_and_game_framework(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Game/Helper.lean",
            HEADER + "def helperGame : Game := PMF.pure false\nend Cslib.Crypto.Demo\n",
        )
        self.write(
            "CslibFrontier/Crypto/Internal.lean",
            HEADER + "def internalFileGame : Game := PMF.pure false\nend Cslib.Crypto.Demo\n",
        )
        self.write(
            "CslibFrontier/Crypto/NonGames/Helpers.lean",
            HEADER
            + "private def privateGame : Game := PMF.pure false\n"
            + "def myDistinguisher : Experiment := pure true\n"
            + "def myDist : Experiment := pure true\n"
            + "def myStage : Experiment := pure true\n"
            + "def myBody : Experiment := pure true\n"
            + "def myAdversary : Experiment := pure true\n"
            + "def myGameRounds : ℕ := 4\n"
            + "def myGameType : Type := Bool\n"
            + "namespace Internal\n"
            + "def internalGame : Game := PMF.pure false\n"
            + "end Internal\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("0 new game(s)", out)

    def test_report_and_json_modes(self) -> None:
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 game(s)", out)
        self.assertIn("1 missing", out)

        code, out, err = self.run_main("--report", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["tool"], "check_negative_witnesses")
        self.assertEqual(payload["summary"]["games_checked"], 1)
        self.assertEqual(payload["summary"]["missing"], 1)
        self.assertFalse(payload["summary"]["ok"])

        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("legacyUnwitnessedGame", err)

    def test_pr_bracket_notation_unicode_identifiers_and_annotation_trailing_prose(self) -> None:
        # `Pr[...]` must match without requiring an inner `*Game`/`*Experiment` identifier.
        self.assertTrue(cnw._is_prob_or_game_expr("Pr[e]"))
        self.assertTrue(cnw._is_prob_or_game_expr("Pr[dlChallenge A a]"))
        self.assertEqual(cnw.classify_conclusion(": Pr[e] = 1"), (False, True))
        self.assertEqual(cnw.classify_conclusion(": Pr[dlChallenge A a] = 1"), (False, True))
        self.assertEqual(
            cnw.classify_conclusion(": ¬ ∀ A, IsPPT A → Game.advantage (myGame A) (idealGame A) ≤ 0"),
            (True, False),
        )

        # First-token binding in `_parse_annotation_target` must ignore trailing prose.
        self.assertEqual(
            cnw._parse_annotation_target(
                self.root,
                "CslibFrontier/Crypto/Uni/Security.lean",
                "CslibFrontierTests/Crypto/Foo.lean attack_thm (breaks weak key)",
            ),
            ("CslibFrontierTests/Crypto/Foo.lean", "attack_thm"),
        )
        self.assertEqual(
            cnw._parse_annotation_target(
                self.root,
                "CslibFrontier/Crypto/Uni/Security.lean",
                "attack_game₀ (breaks weak key)",
            ),
            (None, "attack_game₀"),
        )

        # End-to-end Unicode game identifiers + annotated trailing prose.
        self.write(
            "CslibFrontierTests/Crypto/UniRef.lean",
            "module\n"
            "import CslibFrontier.Crypto.Uni.Security\n"
            "theorem attack_game₁ : Cslib.Crypto.Demo.cpaGame₁ = PMF.pure true := rfl\n",
        )
        self.write(
            "CslibFrontier/Crypto/Uni/Security.lean",
            HEADER
            + "def cpaGame₀ : Game := PMF.pure false\n"
            + "theorem attack_game₀ : Game.succProbability cpaGame₀ = 1 := rfl\n"
            + "-- negative-witness: CslibFrontierTests/Crypto/UniRef.lean attack_game₁ (breaks weak key)\n"
            + "def cpaGame₁ : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("2 new game(s), all witnessed", out)

    def test_transitive_import_reachability_blocks_cross_module_and_category_collisions(self) -> None:
        # Commit pre-existing unrelated `realGame` witnesses in a top-level category sibling AND
        # in a Garbling test importing only `Garbling.Switch.Asymptotic`.
        self.write(
            "CslibFrontier/Crypto/Computational/KeyExchange.lean",
            "module\npublic section\nnamespace Cslib.Crypto.KeyExchange\n"
            "def realGame : Game := PMF.pure true\n"
            "theorem realGame_xorEavesdropper : Game.succProbability realGame = 1 := rfl\n"
            "end Cslib.Crypto.KeyExchange\n",
        )
        self.write(
            "CslibFrontier/Crypto/Primitives/Garbling/Switch/Asymptotic.lean",
            "module\npublic section\nnamespace Cslib.Crypto.Garbling.Switch\n"
            "def realGame : Game := PMF.pure true\n"
            "end Cslib.Crypto.Garbling.Switch\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/GarblingSwitch.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic\n"
            "open Cslib.Crypto.Garbling.Switch\n"
            "theorem realGame_mux_one : Game.succProbability realGame = 1 := rfl\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "existing unrelated realGame witnesses")
        clean_base = self.git("rev-parse", "HEAD").strip()

        # Brand-new unwinnable `realGame` under `CslibFrontier/Crypto/Computational/` must FAIL!
        self.write(
            "CslibFrontier/Crypto/Computational/BrandNewScheme.lean",
            "module\npublic section\nnamespace Cslib.Crypto.BrandNewScheme\n"
            "def realGame : Game := PMF.pure false\n"
            "end Cslib.Crypto.BrandNewScheme\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.BrandNewScheme.realGame", err)

        # Brand-new unwinnable `realGame` under `CslibFrontier/Crypto/Primitives/Garbling/` must FAIL!
        self.write(
            "CslibFrontier/Crypto/Primitives/Garbling/BrandNew/Privacy.lean",
            "module\npublic section\nnamespace Cslib.Crypto.Garbling.BrandNew\n"
            "def realGame : Game := PMF.pure false\n"
            "end Cslib.Crypto.Garbling.BrandNew\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.BrandNewScheme.realGame", err)
        self.assertIn("Cslib.Crypto.Garbling.BrandNew.realGame", err)

        # Transitive import reachability (`Test -> Reexport -> BrandNew`) legitimately witnesses it.
        self.write(
            "CslibFrontier/Crypto/Primitives/Garbling/BrandNew/Reexport.lean",
            "module\npublic import CslibFrontier.Crypto.Primitives.Garbling.BrandNew.Privacy\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/BrandNewGarbling.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.Garbling.BrandNew.Reexport\n"
            "theorem brandNew_attack : Game.succProbability Cslib.Crypto.Garbling.BrandNew.realGame = 1 := rfl\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.BrandNewScheme.realGame", err)
        self.assertNotIn("Cslib.Crypto.Garbling.BrandNew.realGame", err)

    def test_namespace_safe_matching_framework_advantage_and_receiver_dot_notation(self) -> None:
        # 1. Single-file `def advantage` / `Game.advantage` collision must NOT witness `unwinnableGame`.
        self.write(
            "CslibFrontier/Crypto/SingleAdv/Security.lean",
            HEADER
            + "def unwinnableGame : Game := PMF.pure false\n"
            + "def advantage : ℝ≥0 := Game.advantage unwinnableGame (PMF.pure false)\n"
            + "def otherGame : Game := PMF.pure true\n"
            + "theorem other_attack : Game.advantage otherGame (PMF.pure false) = 1 := rfl\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.Demo.unwinnableGame", err)
        self.assertNotIn("Cslib.Crypto.Demo.otherGame", err)
        (self.root / "CslibFrontier/Crypto/SingleAdv/Security.lean").unlink()

        # 2. Explicit namespace qualifier `LWE.realGame` must NOT match `ModuleLWE.realGame` even
        #    when a test imports both modules, while matching `LWE.realGame` itself.
        self.write(
            "CslibFrontier/Crypto/Lat/LWE.lean",
            "module\npublic section\nnamespace Cslib.Crypto.LWE\n"
            "def realGame (n : Nat) : Game := PMF.pure true\n"
            "end Cslib.Crypto.LWE\n",
        )
        self.write(
            "CslibFrontier/Crypto/Lat/ModuleLWE.lean",
            "module\npublic section\nnamespace Cslib.Crypto.ModuleLWE\n"
            "def realGame (n : Nat) : Game := PMF.pure false\n"
            "end Cslib.Crypto.ModuleLWE\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/LatCombined.lean",
            "module\n"
            "import CslibFrontier.Crypto.Lat.LWE\n"
            "import CslibFrontier.Crypto.Lat.ModuleLWE\n"
            "open Cslib.Crypto\n"
            "theorem lwe_only_attack : Game.succProbability (LWE.realGame 0) = 1 := rfl\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.ModuleLWE.realGame", err)
        self.assertNotIn("Cslib.Crypto.LWE.realGame", err)

        # 3. Genuine receiver dot-notation (`xorScheme.hidingGame`, `F.batchSchnorrSmallGame`,
        #    `S.indCpaGame`, `E.cpaGame`) continues to witness cleanly.
        self.write(
            "CslibFrontier/Crypto/ReceiverDemo/Scheme.lean",
            "module\npublic section\n"
            "namespace Cslib.Crypto.CommitmentScheme\n"
            "def hidingGame (x : Nat) : Game := PMF.pure true\n"
            "end Cslib.Crypto.CommitmentScheme\n"
            "namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily\n"
            "def batchSchnorrSmallGame (x : Nat) : Game := PMF.pure true\n"
            "end Cslib.Crypto.DecodablePrimeOrderGroupFamily\n"
            "namespace Cslib.Crypto.SymmetricCipher\n"
            "def cpaGame (x : Nat) : Game := PMF.pure true\n"
            "def indCpaGame (x : Nat) : Game := PMF.pure true\n"
            "end Cslib.Crypto.SymmetricCipher\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/ReceiverDemo.lean",
            "module\n"
            "import CslibFrontier.Crypto.ReceiverDemo.Scheme\n"
            "theorem wit_xor : Game.succProbability (xorScheme.hidingGame 0) = 1 := rfl\n"
            "theorem wit_batch (F : Family) : Game.succProbability (F.batchSchnorrSmallGame 0) = 1 := rfl\n"
            "theorem wit_cpa (E : Cipher) : Game.succProbability (E.cpaGame 0) = 1 := rfl\n"
            "theorem wit_indcpa (S : Scheme) : Game.succProbability (S.indCpaGame 0) = 1 := rfl\n",
        )
        (self.root / "CslibFrontier/Crypto/Lat/LWE.lean").unlink()
        (self.root / "CslibFrontier/Crypto/Lat/ModuleLWE.lean").unlink()
        (self.root / "CslibFrontierTests/Crypto/LatCombined.lean").unlink()
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("4 new game(s), all witnessed", out)

    def test_typed_literals_negated_upper_bounds_unsafe_denoms_sig_sorry_and_numbered_games(self) -> None:
        # 1. False probes that MUST be rejected: signature-embedded sorry/admit/native_decide,
        #    negated typed positive lower bounds, negated positive-security upper bounds,
        #    double-negated `= 0`, and zero/Nat.zero/`let`/default-binder denominators.
        false_probes = [
            "theorem p_sig_sorry : Game.succProbability (toyForgingGame (by sorry)) = 1 := rfl",
            "theorem p_binder_sorry (h : True := by sorry) : Game.succProbability (toyForgingGame 0) = 1 := rfl",
            "theorem p_sig_admit : Game.succProbability (toyForgingGame (by admit)) = 1 := rfl",
            "theorem p_sig_native (h : 0 = 0 := by native_decide) : Game.succProbability (toyForgingGame 0) = 1 := rfl",
            "private example : Game.succProbability (toyForgingGame (by sorry)) = 1 := rfl",
            "private example (h : True := by native_decide) : Game.succProbability (toyForgingGame 0) = 1 := rfl",
            "example : ¬ ((1 : ℝ≥0∞) ≤ (Game.advantage (toyForgingGame 0) (PMF.pure false) : ℝ≥0∞) + (Fintype.card Bool : ℝ≥0∞)⁻¹) := rfl",
            "theorem p_neg_exists_gt (ε : ℝ≥0) : ¬ ∃ a, Game.succProbability (toyForgingGame a) > ε := rfl",
            "theorem p_neg_adv_gt (ε : ℝ≥0) : ¬ (Game.advantage (toyForgingGame 0) (PMF.pure false) > ε) := rfl",
            "theorem p_neg_le_prob (ε : ℝ≥0) : ¬ (ε ≤ Game.succProbability (toyForgingGame 0)) := rfl",
            "theorem p_neg_prob_ge (ε : ℝ≥0) : ¬ (Game.succProbability (toyForgingGame 0) ≥ ε) := rfl",
            "theorem p_neg_lt_prob (ε : ℝ≥0) : ¬ (ε < Game.succProbability (toyForgingGame 0)) := rfl",
            "theorem p_gt_imp_false (ε : ℝ≥0) : Game.succProbability (toyForgingGame 0) > ε → False := rfl",
            "theorem p_double_neg_zero : ¬ ¬ (Game.succProbability (toyForgingGame 0) = 0) := rfl",
            "theorem p_double_imp_false : (Game.succProbability (toyForgingGame 0) = 0 → False) → False := rfl",
            "theorem p_neg_imp_false : ¬ (Game.succProbability (toyForgingGame 0) = 0 → False) := rfl",
            "theorem p_let_zero_denom : let d : ℕ := 0; (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_let_chain_zero : let a : ℕ := 0; let b := a; (1 : ℝ≥0) / b ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_default_zero_denom (d : ℕ := 0) : (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_nat_zero_denom : (1 : ℝ≥0) / Nat.zero ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_typed_nat_zero_denom : (1 : ℝ≥0) / (Nat.zero : ℝ≥0) ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_nat_zero_inv : (Nat.zero : ℝ≥0)⁻¹ ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_let_sub_denom : let d : ℕ := 1 - 1; (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := by simp",
            "theorem p_let_if_denom : let d : ℕ := if true then 0 else 1; (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := by simp",
        ]
        for probe in false_probes:
            with self.subTest(kind="false_probe", probe=probe):
                self.write(
                    "CslibFrontier/Crypto/R4Hardening/Security.lean",
                    HEADER
                    + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
                    + probe + "\n"
                    + "end Cslib.Crypto.Demo\n",
                )
                code, _, err = self.run_main("--base", self.base_sha)
                self.assertEqual(code, 1, f"probe falsely witnessed game: {probe}")
                self.assertIn("toyForgingGame", err)

        # 2. Valid witnesses that MUST pass: typed literals `(0 : T)` / `(1 : T)` / `((1 : T) / 2 : T)`,
        #    two-sided separations `¬ (probA ≤ c * probB)`, genuine upper-bound refutations,
        #    single negations of `= 0`, and safe positive `let`/default-binder denominators.
        valid_witnesses = [
            "theorem w_typed_eq_one : Game.succProbability (toyForgingGame 0) = (1 : ℝ≥0) := rfl",
            "theorem w_typed_eq_one_enn : Game.succProbability (toyForgingGame 0) = (1 : ℝ≥0∞) := rfl",
            "theorem w_typed_gt_zero : Game.succProbability (toyForgingGame 0) > (0 : ℝ≥0) := rfl",
            "theorem w_typed_lt_zero : (0 : ℝ≥0) < Game.advantage (toyForgingGame 0) (PMF.pure false) := rfl",
            "theorem w_typed_ne_zero : Game.succProbability (toyForgingGame 0) ≠ (0 : ℝ≥0) := rfl",
            "theorem w_typed_half_le : ((1 : ℝ≥0) / 2 : ℝ≥0) ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem w_typed_one_ge : Game.succProbability (toyForgingGame 0) ≥ (1 : ℝ≥0) := rfl",
            "theorem w_two_sided_sep : ¬ (Game.succProbability (toyForgingGame 0) ≤ (1 : ℕ) * Game.succProbability (otherGame 0)) := rfl",
            "theorem w_neg_upper_le (ε : ℝ≥0) : ¬ (Game.succProbability (toyForgingGame 0) ≤ ε) := rfl",
            "theorem w_neg_upper_lt : ¬ (Game.succProbability (toyForgingGame 0) < 1) := rfl",
            "theorem w_neg_eq_zero : ¬ (Game.succProbability (toyForgingGame 0) = 0) := rfl",
            "theorem w_eq_zero_imp_false : Game.succProbability (toyForgingGame 0) = 0 → False := rfl",
            "theorem w_let_pos_denom : let d : ℕ := 2; (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := rfl",
            "theorem w_default_pos_denom (d : ℕ := 2) : (1 : ℝ≥0) / d ≤ Game.succProbability (toyForgingGame 0) := rfl",
        ]
        for thm in valid_witnesses:
            with self.subTest(kind="valid_witness", thm=thm):
                self.write(
                    "CslibFrontier/Crypto/R4Hardening/Security.lean",
                    HEADER
                    + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
                    + thm + "\n"
                    + "end Cslib.Crypto.Demo\n",
                )
                code, out, err = self.run_main("--base", self.base_sha)
                self.assertEqual((code, err), (0, ""), f"valid witness rejected: {thm}")
                self.assertIn("passed", out)

        # 3. Numbered / subscripted games returning `ProbComp Bool` or `PMF Bool` are detected.
        self.write(
            "CslibFrontier/Crypto/R4Hardening/Security.lean",
            HEADER
            + "def cpaGame₀ : ProbComp Bool := pure false\n"
            + "def indExperiment1 : PMF Bool := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.Demo.cpaGame₀", err)
        self.assertIn("Cslib.Crypto.Demo.indExperiment1", err)


if __name__ == "__main__":
    unittest.main()
