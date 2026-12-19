"""Unit tests for scripts/check_game_spelling.py."""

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
import check_game_spelling as cgs  # noqa: E402

HEADER = (
    "module\n"
    "-- upstream: candidate\n"
    "public import CslibFrontier.Init\n"
    "public section\n"
    "namespace Cslib.Crypto.Demo\n\n"
)


class RuleUnitTests(unittest.TestCase):
    def scan(self, body: str, rel: str = "CslibFrontier/Crypto/Demo.lean") -> list[cgs.Finding]:
        return cgs.scan_text(rel, HEADER + body + "\nend Cslib.Crypto.Demo\n")

    def active_rules(self, body: str, rel: str = "CslibFrontier/Crypto/Demo.lean") -> list[tuple[str, str]]:
        return [(f.declaration, f.rule) for f in self.scan(body, rel) if not f.exempt]

    def test_clean_canonical_spelling_and_proof_bodies_pass(self) -> None:
        src = (
            "open scoped ENNReal in\n"
            "theorem clean_hop (G₁ G₂ : ProbComp Bool) :\n"
            "    ProbComp.eval G₁ = ProbComp.eval G₂ := by\n"
            "  -- ENNReal ℝ≥0∞ StateT.lift ProbComp.eval G₁ true\n"
            "  have h : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp\n"
            "  have _ := ProbComp.eval G₁ true\n"
            "  have _ := StateT.lift G₁\n"
            "  exact rfl\n\n"
            "theorem inner_true_arg (exp : Bool → ℕ → ProbComp Bool) (n : ℕ) :\n"
            "    Game.succProbability (ProbComp.eval (exp true n)) ≤ 1 := by\n"
            "  exact Game.succProbability_le_one _\n\n"
            "theorem clean_advantage_le (g₁ g₂ : Game) :\n"
            "    Game.advantage g₁ g₂ ≤ 1 := by\n"
            "  sorry\n\n"
            "def string_and_comment_mentions : String :=\n"
            "  \"ENNReal ℝ≥0∞ StateT.lift ProbComp.eval e true\"\n\n"
            "def raw_string_mentions : String :=\n"
            "  r#\"ENNReal ℝ≥0∞ StateT.lift ProbComp.eval e true\"#\n"
        )
        self.assertEqual(self.active_rules(src), [])

    def test_private_module_default_and_internal_are_ignored(self) -> None:
        src = (
            "module\n"
            "public import CslibFrontier.Init\n"
            "namespace Cslib.Crypto.Demo\n"
            "-- Outside public section in a `module`: private by default.\n"
            "theorem module_private (x : ℝ≥0∞) : ProbComp.eval e true = x := by sorry\n"
            "def privateAdvantage : ℝ≥0 := 0\n\n"
            "public section\n"
            "private theorem explicit_private (x : ENNReal) : StateT.lift p = x := by sorry\n"
            "private def helperAdvantage : ℝ≥0 := 0\n\n"
            "namespace Internal\n"
            "theorem internal_ns (x : ℝ≥0∞) : ProbComp.eval e true = x := by sorry\n"
            "def internalAdvantage : ℝ≥0 := 0\n"
            "end Internal\n"
            "end Cslib.Crypto.Demo\n"
        )
        self.assertEqual(cgs.scan_text("CslibFrontier/Crypto/Demo.lean", src), [])
        self.assertEqual(
            cgs.scan_text(
                "CslibFrontier/Crypto/Internal/Bridge.lean",
                HEADER + "theorem foo (x : ℝ≥0∞) : True := trivial\nend Cslib.Crypto.Demo\n",
            ),
            [],
        )
        self.assertEqual(
            cgs.scan_text(
                "CslibFrontier/Crypto/Internal.lean",
                HEADER + "theorem foo (x : ℝ≥0∞) : True := trivial\nend Cslib.Crypto.Demo\n",
            ),
            [],
        )

    def test_flags_all_four_rules_on_public_signatures(self) -> None:
        src = (
            "theorem leak_ennreal (ε : ℝ≥0∞) : ε = ε := rfl\n"
            "theorem leak_ennreal_word (ε : ENNReal) : ε = ENNReal.ofReal 0 := by sorry\n"
            "theorem leak_root_ennreal (ε : _root_.ENNReal) : ε = ε := rfl\n"
            "theorem leak_eval_direct (e : ProbComp Bool) : ProbComp.eval e true = 1 := by sorry\n"
            "theorem leak_eval_paren (e : ProbComp Bool) : (ProbComp.eval e) true = 1 := by sorry\n"
            "theorem leak_eval_toreal (g : ℕ → ProbComp Bool) :\n"
            "    (ProbComp.eval (g 0) true).toReal ≤ 1 := by sorry\n"
            "theorem leak_eval_at (e : ProbComp Bool) : @ProbComp.eval Bool e true = 1 := by sorry\n"
            "theorem leak_eval_bool_true (e : ProbComp Bool) : ProbComp.eval e Bool.true = 1 := by sorry\n"
            "theorem leak_eval_paren_true (e : ProbComp Bool) : ProbComp.eval e (true) = 1 := by sorry\n"
            "theorem leak_eval_proj (f : ℕ → S) : ProbComp.eval (f 0).game true = 1 := by sorry\n"
            "theorem leak_eval_named (e : ProbComp Bool) : ProbComp.eval (α := Bool) e true = 1 := by sorry\n"
            "theorem leak_statet (f : StateT.lift p = q) : True := trivial\n"
            "noncomputable def fooAdvantage (n : ℕ) : ℝ≥0 := 0\n"
            "noncomputable abbrev advantage (n : ℕ) : ℝ≥0 := 0\n"
            "structure BadStruct where\n"
            "  mass : ℝ≥0∞\n"
        )
        got = self.active_rules(src)
        self.assertEqual(
            got,
            [
                ("Cslib.Crypto.Demo.leak_ennreal", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.leak_ennreal_word", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.leak_root_ennreal", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.leak_eval_direct", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_paren", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_toreal", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_at", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_bool_true", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_paren_true", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_proj", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_eval_named", "raw-eval-true"),
                ("Cslib.Crypto.Demo.leak_statet", "raw-statet-lift"),
                ("Cslib.Crypto.Demo.fooAdvantage", "bespoke-advantage-def"),
                ("Cslib.Crypto.Demo.advantage", "bespoke-advantage-def"),
                ("Cslib.Crypto.Demo.BadStruct.mass", "ennreal-in-signature"),
            ],
        )

    def test_allowed_bridge_and_canonical_game_files(self) -> None:
        ennreal_src = "theorem bridge (ε : ℝ≥0∞) : ε = ε := rfl\n"
        for bridge_path in (
            "CslibFrontier/Crypto/Game.lean",
            "CslibFrontier/Crypto/Game/CloseTo.lean",
            "CslibFrontier/Crypto/Game/CloseTo/Sub.lean",
            "CslibFrontier/Crypto/Game/Eval.lean",
            "CslibFrontier/Crypto/Game/StatisticalIndistinguishability.lean",
        ):
            with self.subTest(bridge_path=bridge_path):
                self.assertEqual(self.active_rules(ennreal_src, rel=bridge_path), [])

        adv_src = "abbrev advantage (g₁ g₂ : Game) : ℝ≥0 := 0\n"
        self.assertEqual(self.active_rules(adv_src, rel="CslibFrontier/Crypto/Game.lean"), [])
        self.assertEqual(
            self.active_rules(adv_src, rel="CslibFrontier/Crypto/Game/Experiment.lean"),
            [],
        )
        # Raw StateT.lift is still flagged even in ENNReal bridge files.
        lift_src = "theorem bad_bridge (h : StateT.lift p = q) : True := trivial\n"
        self.assertEqual(
            self.active_rules(lift_src, rel="CslibFrontier/Crypto/Game/CloseTo.lean"),
            [("Cslib.Crypto.Demo.bad_bridge", "raw-statet-lift")],
        )

    def test_inline_and_file_exemptions(self) -> None:
        src = (
            "-- game-spelling: exempt (bridges CloseTo distance)\n"
            "/--\n"
            "Long multi-line docstring line 1.\n"
            "Line 2.\n"
            "Line 3.\n"
            "Line 4.\n"
            "Line 5.\n"
            "Line 6.\n"
            "Line 7.\n"
            "-/\n"
            "theorem exempted_with_long_doc (ε : ℝ≥0∞) : ε = ε := rfl\n\n"
            "-- Earlier exemption must NOT bleed onto this declaration.\n"
            "theorem not_exempted (ε : ℝ≥0∞) : ε = ε := rfl\n\n"
            "-- game-spelling: exempt[ennreal-in-signature] (only ENNReal is bridged)\n"
            "theorem partial_exempt (ε : ℝ≥0∞) (h : StateT.lift p = q) : ε = ε := rfl\n\n"
            "-- game-spelling: exempt ()\n"
            "theorem empty_reason (ε : ℝ≥0∞) : ε = ε := rfl\n\n"
            "def decoy : String := \"-- game-spelling: exempt (inside string)\"\n"
            "theorem string_decoy (ε : ℝ≥0∞) : ε = ε := rfl\n"
        )
        findings = self.scan(src)
        active = [(f.declaration, f.rule) for f in findings if not f.exempt]
        exempt = [(f.declaration, f.rule, f.exempt_reason) for f in findings if f.exempt]
        self.assertEqual(
            active,
            [
                ("Cslib.Crypto.Demo.not_exempted", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.partial_exempt", "raw-statet-lift"),
                ("Cslib.Crypto.Demo.empty_reason", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.string_decoy", "ennreal-in-signature"),
            ],
        )
        self.assertEqual(
            exempt,
            [
                ("Cslib.Crypto.Demo.exempted_with_long_doc", "ennreal-in-signature", "bridges CloseTo distance"),
                ("Cslib.Crypto.Demo.partial_exempt", "ennreal-in-signature", "only ENNReal is bridged"),
            ],
        )

        # File-level exemption before the first declaration covers the file.
        file_exempt_src = (
            "module\n"
            "-- game-spelling: exempt-file (legacy measure bridge)\n"
            "public section\n"
            "theorem a (ε : ℝ≥0∞) : ε = ε := rfl\n"
            "theorem b (h : StateT.lift p = q) : True := trivial\n"
        )
        findings = cgs.scan_text("CslibFrontier/Crypto/Bridge.lean", file_exempt_src)
        self.assertEqual([f for f in findings if not f.exempt], [])
        self.assertEqual(len(findings), 2)

        # Field-level exemptions inside a structure/class must scope strictly to that field.
        struct_src = (
            "structure MixedStruct where\n"
            "  -- game-spelling: exempt (internal bridge field)\n"
            "  exemptMass : ℝ≥0∞\n"
            "  leakedMass : ℝ≥0∞\n"
            "  -- game-spelling: exempt[ennreal-in-signature] (only ENNReal bridged)\n"
            "  partialField : ℝ≥0∞ → StateT.lift p = q\n"
            "  trailingExempt : ℝ≥0∞ -- game-spelling: exempt (inline field comment)\n"
        )
        s_findings = self.scan(struct_src)
        s_active = [(f.declaration, f.rule) for f in s_findings if not f.exempt]
        s_exempt = [(f.declaration, f.rule, f.exempt_reason) for f in s_findings if f.exempt]
        self.assertEqual(
            s_active,
            [
                ("Cslib.Crypto.Demo.MixedStruct.leakedMass", "ennreal-in-signature"),
                ("Cslib.Crypto.Demo.MixedStruct.partialField", "raw-statet-lift"),
            ],
        )
        self.assertEqual(
            s_exempt,
            [
                ("Cslib.Crypto.Demo.MixedStruct.exemptMass", "ennreal-in-signature", "internal bridge field"),
                ("Cslib.Crypto.Demo.MixedStruct.partialField", "ennreal-in-signature", "only ENNReal bridged"),
                ("Cslib.Crypto.Demo.MixedStruct.trailingExempt", "ennreal-in-signature", "inline field comment"),
            ],
        )


class RatchetCLITests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="game-spelling-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            HEADER
            + "theorem legacy_ennreal (ε : ℝ≥0∞) : ε = ε := rfl\n"
            + "noncomputable def legacyAdvantage : ℝ≥0 := 0\n"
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
            code = cgs.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_unchanged_and_grandfathered_legacy_pass_while_new_leaks_fail(self) -> None:
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        # Adding a clean theorem to Legacy.lean keeps legacy_ennreal grandfathered.
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            HEADER
            + "theorem clean_new : True := trivial\n"
            + "theorem legacy_ennreal (ε : ℝ≥0∞) : ε = ε := rfl\n"
            + "noncomputable def legacyAdvantage : ℝ≥0 := 0\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        # Adding a new ENNReal theorem fails.
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            HEADER
            + "theorem new_bad (ε : ℝ≥0∞) : ε = ε := rfl\n"
            + "theorem legacy_ennreal (ε : ℝ≥0∞) : ε = ε := rfl\n"
            + "noncomputable def legacyAdvantage : ℝ≥0 := 0\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("new_bad", err)
        self.assertNotIn("legacy_ennreal", err)

    def test_fixing_legacy_tightens_ratchet_and_rename_preserves_grandfather(self) -> None:
        self.git("mv", "CslibFrontier/Crypto/Legacy.lean", "CslibFrontier/Crypto/Renamed.lean")
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

        # Remove legacy violations and commit.
        self.write(
            "CslibFrontier/Crypto/Renamed.lean",
            HEADER + "theorem clean : True := trivial\nend Cslib.Crypto.Demo\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "clean up legacy")
        clean_base = self.git("rev-parse", "HEAD").strip()

        # Reintroducing legacy_ennreal now fails!
        self.write(
            "CslibFrontier/Crypto/Renamed.lean",
            HEADER + "theorem legacy_ennreal (ε : ℝ≥0∞) : ε = ε := rfl\nend Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("legacy_ennreal", err)

    def test_report_and_json_modes(self) -> None:
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("2 active finding(s)", out)

        code, out, err = self.run_main("--report", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["tool"], "check_game_spelling")
        self.assertEqual(payload["summary"]["active_findings"], 2)
        self.assertEqual(
            payload["summary"]["by_rule"],
            {"bespoke-advantage-def": 1, "ennreal-in-signature": 1},
        )

        # --all fails on legacy findings.
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("legacy_ennreal", err)


if __name__ == "__main__":
    unittest.main()
