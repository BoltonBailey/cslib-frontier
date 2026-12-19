# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and real-repo smoke tests for `tools/viz/crypto_trust.py` and the Standards scorecard."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import crypto_trust  # noqa: E402
import history as h  # noqa: E402
import repo_meta as rm  # noqa: E402
import standards  # noqa: E402

REPO = Path(__file__).resolve().parents[2]

_CATALOG_HEADER = (
    "| Standard & Spec Revision | Primitive & Coverage | Lean Modules & Key Declarations | "
    "Test Vectors / Witnesses | Security Game & Reduction Theorem | Hardness Assumption | "
    "Assurance Badges |\n"
    "|---|---|---|---|---|---|---|\n"
)


def _write(root: Path, rel: str, text: str) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


class CryptoTrustUnitTests(unittest.TestCase):
    """Deterministic fixture tests covering all five live trust & spelling checks."""

    def test_all_five_checks_on_clean_and_flagged_standards(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)

            # 1. Clean standard: zero gaps (with one via_certified_program + one exempt entry),
            #    `import all` only inside comments/strings (must NOT flag!), clean game spelling
            #    with an explicit exemption, witnessed game, and kernel `decide` test vector.
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/CleanSpec.lean",
                "/- copyright -- import all FakeMod -/\n"
                "import CslibFrontier.Init\n"
                "namespace Cslib.Crypto.Clean\n"
                "/-- Docstring mentioning import all CslibFrontier.Init and ENNReal safely. -/\n"
                "def cleanHash (x : Nat) : Nat := x + 1\n"
                "def cleanNote : String := \"import all CslibFrontier.Init\"\n"
                "-- game-spelling: exempt[ennreal-in-signature] (bridge lemma)\n"
                "theorem cleanBridge (p : ENNReal) : p = p := rfl\n"
                "def cleanSecGame : ProbComp Bool := pure true\n"
                "theorem clean_attack : Pr[cleanSecGame] > 0 := by decide\n"
                "-- negative-witness: exempt (ideal structural reference)\n"
                "def cleanIdealGame : ProbComp Bool := pure false\n"
                "end Cslib.Crypto.Clean\n",
            )
            _write(
                repo,
                "CslibFrontierTests/Crypto/CleanSpec.lean",
                "import CslibFrontier.Crypto.Demo.CleanSpec\n"
                "open Cslib.Crypto.Clean\n"
                "theorem clean_vec : cleanHash 2 = 3 := by decide\n",
            )

            # 2. Flagged standard: baselined reduction gap, security premise, and hardness gaps;
            #    real `import all`; all 4 game-spelling rules; partial negative witnesses (1 witnessed,
            #    1 missing); and two-definition shadowing drift in single-def vector test.
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/FlaggedSpec.lean",
                "public import all CslibFrontier.Init\n"
                "namespace Cslib.Crypto.Flagged\n"
                "def flaggedFunc (x : Nat) : Nat := x * 2\n"
                "theorem leakEnnreal (x : ENNReal) : x = x := rfl\n"
                "theorem leakEval (g : Nat) : ProbComp.eval g true = 0 := by sorry\n"
                "theorem leakLift (x : StateT.lift 0) : True := trivial\n"
                "def customAdvantage : Nat := 0\n"
                "def witnessedGame : ProbComp Bool := pure true\n"
                "def unwitnessedGame : ProbComp Bool := pure false\n"
                "theorem witnessed_break : Pr[witnessedGame] > 0 := by decide\n"
                "theorem flaggedHeadline : True := trivial\n"
                "end Cslib.Crypto.Flagged\n",
            )
            _write(
                repo,
                "CslibFrontierTests/Crypto/FlaggedSpec.lean",
                "import CslibFrontier.Crypto.Demo.FlaggedSpec\n"
                "def flaggedFunc (x : Nat) : Nat := x * 2\n"
                "theorem drifted_vec : flaggedFunc 3 = 6 := by decide\n",
            )

            # 3. Sibling module with similar prefix name & missing-only game (must NOT leak
            #    gaps onto CleanSpec and must report status="missing" for 0/1 witnessed games).
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/CleanSpecExtra.lean",
                "import CslibFrontier.Init\n"
                "namespace Cslib.Crypto.Extra\n"
                "def extraGame : ProbComp Bool := pure false\n"
                "end Cslib.Crypto.Extra\n",
            )

            # 4. Non-Crypto module standard -> game_spelling and negative_witnesses must be "na".
            _write(
                repo,
                "CslibFrontier/Foundations/Demo/Codec.lean",
                "import CslibFrontier.Init\n"
                "namespace Cslib.Foundations.Demo\n"
                "def encodeByte (x : Nat) : Nat := x\n"
                "end Cslib.Foundations.Demo\n",
            )

            # Baselines
            _write(
                repo,
                "scripts/reduction_witnesses_baseline.json",
                json.dumps({
                    "Cslib.Crypto.Clean.viaRed": {
                        "module": "CslibFrontier/Crypto/Demo/CleanSpec.lean",
                        "kind": "via_certified_program",
                        "why": "certified via word program",
                    },
                    "Cslib.Crypto.Clean.exemptRed": {
                        "module": "CslibFrontier/Crypto/Demo/CleanSpec.lean",
                        "kind": "exempt",
                        "why": "information-theoretic",
                    },
                    "Cslib.Crypto.Flagged.openRed": {
                        "module": "CslibFrontier/Crypto/Demo/FlaggedSpec.lean",
                        "kind": "gap",
                        "why": "missing PPT witness",
                    },
                    "Cslib.Crypto.Extra.otherRed": {
                        "module": "CslibFrontier/Crypto/Demo/CleanSpecExtra.lean",
                        "kind": "gap",
                        "why": "belongs only to CleanSpecExtra",
                    },
                }),
            )
            _write(
                repo,
                "scripts/security_premises_baseline.json",
                json.dumps({
                    "Cslib.Crypto.Flagged.badPremise": {
                        "module": "CslibFrontier/Crypto/Demo/FlaggedSpec.lean",
                        "premises": ["hAdv"],
                        "why": "conditional helper",
                    },
                }),
            )
            _write(
                repo,
                "scripts/hardness_assumptions_baseline.json",
                json.dumps({
                    "docstrings": {
                        "Cslib.Crypto.FlaggedAssump": "missing citation in docstring",
                    },
                    "locators": {
                        "Cslib.Crypto.FlaggedAssump": "locator pending",
                    },
                    "headlines": {
                        "Cslib.Crypto.Flagged.flaggedHeadline": "novel assumption headline note",
                    },
                }),
            )
            _write(
                repo,
                "manual/programs-crypto-and-probability/assumptions.md",
                "# Assumptions\n\n## Test\n\n"
                "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
                "|---|---|---|---|---|\n"
                "| `FlaggedAssump` | novel | Novel to this library. | Demo. | — |\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# NIST Demo\n\n"
                + _CATALOG_HEADER
                + "| **DEMO 1** — Clean Spec | Hash · Core | "
                "[CleanSpec.lean](../CslibFrontier/Crypto/Demo/CleanSpec.lean) (`cleanHash`) | "
                "[CleanSpec.lean](../CslibFrontierTests/Crypto/CleanSpec.lean) (`decide`) | "
                "Clean security | None | Test Vectors, Security Proof |\n"
                + "| **DEMO 2** — Flagged Spec | MAC · Core | "
                "[FlaggedSpec.lean](../CslibFrontier/Crypto/Demo/FlaggedSpec.lean) (`flaggedFunc`, `flaggedHeadline`) | "
                "[FlaggedSpec.lean](../CslibFrontierTests/Crypto/FlaggedSpec.lean) (`decide`) | "
                "Flagged security | `FlaggedAssump` | Test Vectors, Security Proof |\n"
                + "| **DEMO 3** — Extra Spec | Game · Core | "
                "[CleanSpecExtra.lean](../CslibFrontier/Crypto/Demo/CleanSpecExtra.lean) (`extraGame`) | "
                "— | Unwitnessed game | None | Security Proof |\n"
                + "| **DEMO 4** — Codec Spec | Codec · Core | "
                "[Codec.lean](../CslibFrontier/Foundations/Demo/Codec.lean) (`encodeByte`) | "
                "— | Algebraic | None | Spec & Wire |\n",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            payload = standards.build_payload(
                repo,
                ctx={"lib": lib, "assumptions": rm.parse_assumptions(repo)},
            )
            self.assertEqual(payload["schema_version"], 1)
            sc = payload["scorecard"]
            self.assertEqual(
                [c["slug"] for c in sc["checks"]],
                ["gaps", "import_all", "game_spelling", "negative_witnesses", "single_def"],
            )

            # Repo-wide baselines summary
            rb = sc["repo_baselines"]
            self.assertTrue(rb["available"])
            self.assertEqual(rb["reduction_witnesses"], 4)
            self.assertEqual(rb["reduction_witnesses_gaps"], 2)
            self.assertEqual(rb["reduction_witnesses_via"], 1)
            self.assertEqual(rb["reduction_witnesses_exempt"], 1)
            self.assertEqual(rb["security_premises"], 1)
            self.assertEqual(rb["hardness_assumptions_docstrings"], 1)
            self.assertEqual(rb["hardness_assumptions_locators"], 1)
            self.assertEqual(rb["hardness_assumptions_headlines"], 1)

            by_id = {s["id"]: s for s in payload["standards"]}

            # Verify DEMO 1 (clean standard)
            tr1 = by_id["nist-demo-1"]["trust"]
            self.assertTrue(tr1["all_clean"])
            self.assertEqual(tr1["status"], "clean")
            self.assertEqual((tr1["passed"], tr1["applicable"], tr1["flagged"]), (5, 5, 0))
            self.assertEqual(tr1["gaps"]["status"], "clean")
            self.assertEqual(tr1["gaps"]["total"], 0)
            self.assertEqual(tr1["gaps"]["reduction_via"], 1)
            self.assertEqual(tr1["gaps"]["reduction_exempt"], 1)
            self.assertEqual(tr1["import_all"]["status"], "clean")
            self.assertEqual(tr1["import_all"]["count"], 0)
            self.assertEqual(tr1["game_spelling"]["status"], "clean")
            self.assertEqual(tr1["game_spelling"]["active"], 0)
            self.assertEqual(tr1["game_spelling"]["exempt"], 1)
            self.assertEqual(tr1["negative_witnesses"]["status"], "clean")
            self.assertEqual(tr1["negative_witnesses"]["games_checked"], 2)
            self.assertEqual(tr1["negative_witnesses"]["witnessed"], 1)
            self.assertEqual(tr1["negative_witnesses"]["exempt"], 1)
            self.assertEqual(tr1["negative_witnesses"]["missing"], 0)
            self.assertEqual(tr1["single_def"]["status"], "ok")
            self.assertGreaterEqual(tr1["single_def"]["verified_vectors"], 1)
            self.assertIn("decide", tr1["single_def"]["verification_modes"])
            self.assertEqual(tr1["single_def"]["spec_constant"], "Cslib.Crypto.Clean.cleanHash")

            # Verify DEMO 2 (flagged standard across all 5 checks)
            tr2 = by_id["nist-demo-2"]["trust"]
            self.assertFalse(tr2["all_clean"])
            self.assertEqual(tr2["status"], "flagged")
            self.assertEqual((tr2["passed"], tr2["applicable"], tr2["flagged"]), (0, 5, 5))
            self.assertEqual(tr2["gaps"]["status"], "baselined")
            self.assertEqual(tr2["gaps"]["reduction_gaps"], 1)
            self.assertEqual(tr2["gaps"]["premise_gaps"], 1)
            self.assertEqual(tr2["gaps"]["assumption_gaps"], 3)
            self.assertEqual(tr2["gaps"]["total"], 5)
            self.assertEqual(tr2["import_all"]["status"], "flagged")
            self.assertEqual(tr2["import_all"]["count"], 1)
            self.assertEqual(
                tr2["import_all"]["files"],
                [{"path": "CslibFrontier/Crypto/Demo/FlaggedSpec.lean", "lines": [1]}],
            )
            self.assertEqual(tr2["game_spelling"]["status"], "flagged")
            self.assertEqual(tr2["game_spelling"]["active"], 4)
            self.assertEqual(
                tr2["game_spelling"]["by_rule"],
                {
                    "bespoke-advantage-def": 1,
                    "ennreal-in-signature": 1,
                    "raw-eval-true": 1,
                    "raw-statet-lift": 1,
                },
            )
            self.assertEqual(tr2["negative_witnesses"]["status"], "partial")
            self.assertEqual(tr2["negative_witnesses"]["games_checked"], 2)
            self.assertEqual(tr2["negative_witnesses"]["witnessed"], 1)
            self.assertEqual(tr2["negative_witnesses"]["missing"], 1)
            self.assertEqual(
                [mg["decl"] for mg in tr2["negative_witnesses"]["missing_games"]],
                ["Cslib.Crypto.Flagged.unwitnessedGame"],
            )
            self.assertEqual(tr2["single_def"]["status"], "failed")
            self.assertIn(
                "two_definition_drift",
                [v["code"] for v in tr2["single_def"]["violations"]],
            )

            # Verify DEMO 3 (missing negative witness + exact baseline ownership)
            tr3 = by_id["nist-demo-3"]["trust"]
            self.assertEqual(tr3["gaps"]["status"], "baselined")
            self.assertEqual(tr3["gaps"]["reduction_gaps"], 1)
            self.assertEqual(tr3["negative_witnesses"]["status"], "missing")
            self.assertEqual(tr3["negative_witnesses"]["witnessed"], 0)
            self.assertEqual(tr3["negative_witnesses"]["missing"], 1)

            # Verify DEMO 4 (non-Crypto module -> N/A on game_spelling and negative_witnesses)
            tr4 = by_id["nist-demo-4"]["trust"]
            self.assertTrue(tr4["all_clean"])
            self.assertEqual((tr4["passed"], tr4["applicable"]), (3, 3))
            self.assertEqual(tr4["game_spelling"]["status"], "na")
            self.assertEqual(tr4["negative_witnesses"]["status"], "na")

            # Aggregate summary reconciliation
            fsum = sc["summary"]["formalized"]
            self.assertEqual(fsum["total"], 4)
            self.assertEqual(fsum["all_clean"], 2)
            self.assertEqual(fsum["with_findings"], 2)
            self.assertEqual(fsum["by_check"]["gaps"]["baselined"], 2)
            self.assertEqual(fsum["by_check"]["import_all"]["flagged"], 1)
            self.assertEqual(fsum["by_check"]["game_spelling"]["flagged"], 1)
            self.assertEqual(fsum["by_check"]["negative_witnesses"]["partial"], 1)
            self.assertEqual(fsum["by_check"]["negative_witnesses"]["missing"], 1)
            self.assertEqual(fsum["by_check"]["single_def"]["failed"], 1)

    def test_graceful_degradation_when_baselines_and_scripts_unavailable(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/Minimal.lean",
                "-- comment mentioning import all Foo\n"
                "import CslibFrontier.Init\n"
                "import all CslibFrontier.Init\n"
                "def x : Nat := 1\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# Minimal\n\n"
                + _CATALOG_HEADER
                + "| **MIN 1** — Minimal | Core · Spec | "
                "[Minimal.lean](../CslibFrontier/Crypto/Demo/Minimal.lean) (`x`) | "
                "— | — | — | Spec & Wire |\n",
            )

            none_mods = {
                "select_guide": None,
                "proof_lengths": None,
                "game_spelling": None,
                "negative_witnesses": None,
                "single_def": None,
            }
            with mock.patch.object(crypto_trust, "_load_script_modules", return_value=none_mods):
                payload = standards.build_payload(repo)

            sc = payload["scorecard"]
            self.assertFalse(sc["repo_baselines"]["available"])
            tr = payload["standards"][0]["trust"]
            self.assertFalse(tr["gaps"]["available"])
            self.assertEqual(tr["gaps"]["status"], "unavailable")
            self.assertEqual(tr["game_spelling"]["status"], "unavailable")
            self.assertEqual(tr["negative_witnesses"]["status"], "unavailable")
            self.assertEqual(tr["single_def"]["status"], "unavailable")
            # Fallback comment-stripped `import all` check still flags line 3 and ignores line 1!
            self.assertEqual(tr["import_all"]["status"], "flagged")
            self.assertEqual(tr["import_all"]["files_total"], 1)
            self.assertEqual(
                tr["import_all"]["files"],
                [{"path": "CslibFrontier/Crypto/Demo/Minimal.lean", "lines": [3]}],
            )

    def test_regression_sibling_stubbing_order_and_annotated_target(self) -> None:
        """Non-reaching sibling of an earlier game file must not erase witnesses for a later game file."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Sub/AFirst.lean",
                "import CslibFrontier.Init\n"
                "namespace Cslib.Crypto.Sub\n"
                "def firstGame : ProbComp Bool := pure false\n"
                "end Cslib.Crypto.Sub\n",
            )
            _write(
                repo,
                "CslibFrontier/Crypto/Sub/BSecond.lean",
                "import CslibFrontier.Init\n"
                "namespace Cslib.Crypto.Sub\n"
                "def secondGame : ProbComp Bool := pure true\n"
                "-- negative-witness: CslibFrontier/Crypto/Other/ExplicitWit.lean explicit_break\n"
                "def thirdGame : ProbComp Bool := pure true\n"
                "end Cslib.Crypto.Sub\n",
            )
            # Sibling imports ONLY BSecond (NOT AFirst); alphabetically AFirst is scanned first.
            _write(
                repo,
                "CslibFrontier/Crypto/Sub/CWitness.lean",
                "import CslibFrontier.Crypto.Sub.BSecond\n"
                "open Cslib.Crypto.Sub\n"
                "theorem second_break : Pr[secondGame] > 0 := by decide\n",
            )
            _write(
                repo,
                "CslibFrontier/Crypto/Other/ExplicitWit.lean",
                "import CslibFrontier.Crypto.Sub.BSecond\n"
                "open Cslib.Crypto.Sub\n"
                "theorem explicit_break : Pr[thirdGame] > 0 := by decide\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# Sub\n\n"
                + _CATALOG_HEADER
                + "| **SUB 1** — Sub | Demo · Games | "
                "[AFirst.lean](../CslibFrontier/Crypto/Sub/AFirst.lean) (`firstGame`), "
                "[BSecond.lean](../CslibFrontier/Crypto/Sub/BSecond.lean) (`secondGame`, `thirdGame`) | "
                "— | Games | None | Security Proof |\n",
            )

            payload = standards.build_payload(repo)
            nw = payload["standards"][0]["trust"]["negative_witnesses"]
            self.assertEqual(nw["games_checked"], 3)
            self.assertEqual(nw["witnessed"], 2)
            self.assertEqual(nw["missing"], 1)
            self.assertEqual(nw["status"], "partial")
            self.assertEqual(
                [g["decl"] for g in nw["missing_games"]],
                ["Cslib.Crypto.Sub.firstGame"],
            )

    def test_regression_select_guide_header_import_all_and_multiline(self) -> None:
        """Header parser catches `import /- note -/ all`, multiline `import\\n  all`, `public\\nimport`,
        while ignoring raw strings `r#\"...\"#` and char literals ` '\"' `."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/TrickyHeader.lean",
                "import /- inline note -/ all CslibFrontier.Init\n"
                "import\n"
                "  all CslibFrontier.Other\n"
                "public\n"
                "import all CslibFrontier.Third\n"
                "def rawStr : String := r#\"import all FakeRaw\"#\n"
                "def chLit : Char := '\"'\n"
                "def strAfterChar : String := \"import all FakeAfterChar\"\n",
            )
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/CleanRaw.lean",
                "public\n"
                "import CslibFrontier.Init\n"
                "def rawStr : String := r#\"import all FakeRaw\"#\n"
                "def chLit : Char := '\"'\n"
                "def okStr : String := \"import all FakeAfterChar\"\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# Header\n\n"
                + _CATALOG_HEADER
                + "| **HDR 1** — Tricky | Demo · Header | "
                "[TrickyHeader.lean](../CslibFrontier/Crypto/Demo/TrickyHeader.lean) (`rawStr`) | "
                "— | — | None | Spec & Wire |\n"
                + "| **HDR 2** — Clean | Demo · Header | "
                "[CleanRaw.lean](../CslibFrontier/Crypto/Demo/CleanRaw.lean) (`rawStr`) | "
                "— | — | None | Spec & Wire |\n",
            )

            payload = standards.build_payload(repo)
            by_id = {s["id"]: s for s in payload["standards"]}
            ia1 = by_id["nist-hdr-1"]["trust"]["import_all"]
            self.assertEqual(ia1["status"], "flagged")
            self.assertEqual(ia1["count"], 3)
            self.assertEqual(ia1["files_total"], 1)
            self.assertEqual(
                ia1["files"],
                [{"path": "CslibFrontier/Crypto/Demo/TrickyHeader.lean", "lines": [1, 2, 4]}],
            )
            ia2 = by_id["nist-hdr-2"]["trust"]["import_all"]
            self.assertEqual(ia2["status"], "clean")
            self.assertEqual(ia2["count"], 0)

            # Verify `_FastImportGraph` picks up multiline `public\nimport`.
            mods = crypto_trust._load_script_modules()
            g = crypto_trust._make_fast_import_graph(
                mods["game_spelling"], repo, select_guide_mod=mods["select_guide"]
            )
            self.assertEqual(
                g.direct_imports("CslibFrontier/Crypto/Demo/CleanRaw.lean"),
                {"CslibFrontier.Init"},
            )
            self.assertEqual(
                g.direct_imports("CslibFrontier/Crypto/Demo/TrickyHeader.lean"),
                {"CslibFrontier.Init", "CslibFrontier.Other", "CslibFrontier.Third"},
            )

    def test_regression_umbrella_import_and_generic_receiver_dot_notation(self) -> None:
        """Umbrella `import CslibFrontier` fallback (no `CslibFrontier.lean`) and unlinked Crypto
        test witnessing a generic short-name `game` via receiver dot-notation."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Dot/Core.lean",
                "namespace Cslib.Crypto.Dot\n"
                "structure Ctx where\n  n : Nat\n"
                "def Ctx.game (_ : Ctx) : ProbComp Bool := pure true\n"
                "end Cslib.Crypto.Dot\n",
            )
            _write(
                repo,
                "CslibFrontier/Crypto/Dot/Wrapper.lean",
                "import CslibFrontier.Crypto.Dot.Core\n"
                "def mkCtx : Cslib.Crypto.Dot.Ctx := ⟨0⟩\n",
            )
            # Unlinked Crypto test importing via umbrella `import CslibFrontier` (no root
            # `CslibFrontier.lean`) and calling `mkCtx.game` without mentioning `Dot` or `Core`.
            _write(
                repo,
                "CslibFrontierTests/Crypto/UnlinkedDot.lean",
                "import CslibFrontier\n"
                "theorem dot_break : Pr[mkCtx.game] > 0 := by decide\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# Dot\n\n"
                + _CATALOG_HEADER
                + "| **DOT 1** — Generic Dot | Demo · Game | "
                "[Core.lean](../CslibFrontier/Crypto/Dot/Core.lean) (`Ctx.game`) | "
                "— | Game | None | Security Proof |\n",
            )

            payload = standards.build_payload(repo)
            nw = payload["standards"][0]["trust"]["negative_witnesses"]
            self.assertEqual(nw["games_checked"], 1)
            self.assertEqual(nw["witnessed"], 1)
            self.assertEqual(nw["missing"], 0)
            self.assertEqual(nw["status"], "clean")

    def test_regression_fast_import_graph_cycle_cache_poisoning(self) -> None:
        """Cycle `A -> B`, `B -> {C, D}`, `C -> A`, `D -> C` must not cache a truncated reach set for D."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(repo, "CslibFrontier/Cyc/A.lean", "import CslibFrontier.Cyc.B\n")
            _write(
                repo,
                "CslibFrontier/Cyc/B.lean",
                "import CslibFrontier.Cyc.C\nimport CslibFrontier.Cyc.D\n",
            )
            _write(repo, "CslibFrontier/Cyc/C.lean", "import CslibFrontier.Cyc.A\n")
            _write(repo, "CslibFrontier/Cyc/D.lean", "import CslibFrontier.Cyc.C\n")

            mods = crypto_trust._load_script_modules()
            g = crypto_trust._make_fast_import_graph(
                mods["game_spelling"], repo, select_guide_mod=mods["select_guide"]
            )
            expected = {
                "CslibFrontier.Cyc.A",
                "CslibFrontier.Cyc.B",
                "CslibFrontier.Cyc.C",
                "CslibFrontier.Cyc.D",
            }
            self.assertEqual(g.reachable_modules("CslibFrontier/Cyc/A.lean"), expected)
            self.assertEqual(g.reachable_modules("CslibFrontier/Cyc/D.lean"), expected)

    def test_regression_sec_cell_baseline_without_lib_meta_and_non_cslibfrontier_guard(self) -> None:
        """`lib_meta=None` resolves `sec_cell`-linked headline baselines, and non-`CslibFrontier.`
        modules in `lib_meta` are never mapped to `CslibFrontier/...` paths."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/Spec.lean",
                "namespace Cslib.Crypto.Demo\n"
                "def prim (x : Nat) : Nat := x\n"
                "end Cslib.Crypto.Demo\n",
            )
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/SecOnly.lean",
                "namespace Cslib.Crypto.Demo\n"
                "theorem secHeadline : True := trivial\n"
                "end Cslib.Crypto.Demo\n",
            )
            _write(repo, "scripts/reduction_witnesses_baseline.json", "{}")
            _write(repo, "scripts/security_premises_baseline.json", "{}")
            _write(
                repo,
                "scripts/hardness_assumptions_baseline.json",
                json.dumps({
                    "docstrings": {},
                    "locators": {},
                    "headlines": {
                        "Cslib.Crypto.Demo.secHeadline": "tracked novel headline in sec_cell module",
                    },
                }),
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# SecCell\n\n"
                + _CATALOG_HEADER
                + "| **SEC 1** — SecCell | Demo · Spec | "
                "[Spec.lean](../CslibFrontier/Crypto/Demo/Spec.lean) (`prim`) | "
                "— | Proof in [SecOnly.lean](../CslibFrontier/Crypto/Demo/SecOnly.lean) | "
                "None | Security Proof |\n",
            )

            # Call with ctx=None (`lib_meta=None`)!
            payload = standards.build_payload(repo)
            gaps = payload["standards"][0]["trust"]["gaps"]
            self.assertEqual(gaps["status"], "baselined")
            self.assertEqual(gaps["assumption_gaps"], 1)
            self.assertEqual(gaps["items"][0]["file"], "CslibFrontier/Crypto/Demo/SecOnly.lean")

            # Upstream `Cslib.*` module in `lib_meta` must not map to `CslibFrontier/...`.
            fake_lib = type("FakeLib", (), {
                "decl_map": {"Cslib.Upstream.foo": ("Cslib.Upstream", "t", 1)},
                "tail_map": {"foo": [("Cslib.Upstream", "Cslib.Upstream.foo")]},
                "ambiguous_full": set(),
            })()
            self.assertEqual(
                crypto_trust._resolve_decl_file("Cslib.Upstream.foo", fake_lib, {}),
                set(),
            )

    def test_regression_exempt_only_partial_witness_and_uncapped_totals(self) -> None:
        """`witnessed=0, exempt=1, missing=1` yields `status='partial'`, and truncated
        `import_all.files` / `single_def.violations` retain exact uncapped totals."""
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/ExemptPartial.lean",
                "namespace Cslib.Crypto.EP\n"
                "-- negative-witness: exempt (ideal helper)\n"
                "def idealGame : ProbComp Bool := pure false\n"
                "def realGame : ProbComp Bool := pure true\n"
                "end Cslib.Crypto.EP\n",
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# EP\n\n"
                + _CATALOG_HEADER
                + "| **EP 1** — ExemptPartial | Demo · Game | "
                "[ExemptPartial.lean](../CslibFrontier/Crypto/Demo/ExemptPartial.lean) (`idealGame`) | "
                "— | Game | None | Security Proof |\n",
            )
            payload = standards.build_payload(repo)
            nw = payload["standards"][0]["trust"]["negative_witnesses"]
            self.assertEqual(nw["games_checked"], 2)
            self.assertEqual(nw["witnessed"], 0)
            self.assertEqual(nw["exempt"], 1)
            self.assertEqual(nw["missing"], 1)
            self.assertEqual(nw["status"], "partial")

            # Uncapped `files_total` when > MAX_ITEMS_PER_CHECK files have `import all`.
            many_files = [f"CslibFrontier/Crypto/M{i}.lean" for i in range(25)]
            ia_res = crypto_trust._score_import_all_for_standard(
                many_files,
                set(many_files),
                {f: [1] for f in many_files},
            )
            self.assertEqual(ia_res["files_total"], 25)
            self.assertEqual(len(ia_res["files"]), crypto_trust.MAX_ITEMS_PER_CHECK)

            # Uncapped `violations_total` when > MAX_ITEMS_PER_CHECK violations exist.
            fake_viols = tuple(
                type("V", (), {"code": f"err_{i}", "message": f"detail {i}"})()
                for i in range(24)
            )
            fake_audit = type("A", (), {
                "status": "failed",
                "verified_vectors": (),
                "verification_modes": (),
                "violations": fake_viols,
                "resolved_constant": "Cslib.X",
                "entry": type("E", (), {"spec_constant": "X"})(),
            })()
            sd_res = crypto_trust._score_single_def_for_standard(
                {"source_path": "results/standards-nist.md", "line": 10},
                True,
                {("results/standards-nist.md", 10): fake_audit},
            )
            self.assertEqual(sd_res["violations_total"], 24)
            self.assertEqual(len(sd_res["violations"]), crypto_trust.MAX_ITEMS_PER_CHECK)

    def test_standards_js_syntax_and_ui_edge_cases(self) -> None:
        """Runs under bare stdlib Python (no PIL) to check JS syntax and scorecard UI edge cases."""
        js_path = Path(__file__).resolve().parent / "site" / "standards.js"
        node = shutil.which("node")
        gjs = shutil.which("gjs")
        if not node and not gjs:
            self.skipTest("neither node nor gjs is installed")
        if node:
            proc = subprocess.run([node, "--check", str(js_path)], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        if gjs:
            # Verify syntax + edge cases: single_def baselined (tb-warn, not tb-crit),
            # disabled `.std-sc-main` when applicable == 0, exempt-only partial `Partial (1/2)`,
            # and `fFlag === 0` green card primaryTarget matching `:clean`.
            synthetic_payload = {
                "meta": {
                    "sha": "0" * 40,
                    "time": 1795000000,
                    "repoUrl": "https://github.com/o/r",
                    "apiRoot": "../",
                    "libRoot": "CslibFrontier",
                    "areas": ["Crypto"],
                    "lean": False,
                    "prs": False,
                    "agents": False,
                    "stats": False,
                },
                "standards": {
                    "schema_version": 1,
                    "bodies": [{"key": "nist", "label": "NIST", "short_label": "NIST", "path": "results/standards-nist.md", "count": 1}],
                    "badges": [],
                    "counts": {"total": 1, "formalized": 1, "foundations_only": 0, "by_body": {"nist": 1}, "by_badge": {}},
                    "assumptions": [],
                    "review_guide": [],
                    "review_guides": {},
                    "scorecard": {
                        "checks": [dict(c) for c in crypto_trust.CHECKS_META],
                        "summary": {
                            "all": {
                                "total": 1, "all_clean": 0, "with_findings": 1,
                                "by_check": {
                                    "gaps": {"clean": 1, "baselined": 0, "unavailable": 0, "applicable": 1},
                                    "import_all": {"clean": 0, "flagged": 0, "na": 1, "applicable": 0},
                                    "game_spelling": {"clean": 1, "flagged": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                    "negative_witnesses": {"clean": 0, "partial": 1, "missing": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                    "single_def": {"ok": 0, "baselined": 1, "failed": 0, "skipped": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                },
                            },
                            "formalized": {
                                "total": 1, "all_clean": 0, "with_findings": 1,
                                "by_check": {
                                    "gaps": {"clean": 1, "baselined": 0, "unavailable": 0, "applicable": 1},
                                    "import_all": {"clean": 0, "flagged": 0, "na": 1, "applicable": 0},
                                    "game_spelling": {"clean": 1, "flagged": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                    "negative_witnesses": {"clean": 0, "partial": 1, "missing": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                    "single_def": {"ok": 0, "baselined": 1, "failed": 0, "skipped": 0, "na": 0, "unavailable": 0, "applicable": 1},
                                },
                            },
                        },
                        "repo_baselines": {"available": True},
                    },
                    "standards": [{
                        "id": "nist-edge", "body": "nist", "body_label": "NIST",
                        "spec_id": "EDGE 1", "title": "Edge", "spec_urls": [],
                        "primitive": "P", "coverage": "", "modules": [], "decls": [],
                        "tests": [], "tests_note": "", "security": "", "assumptions_text": "",
                        "assumptions": [], "badges": [], "foundations_only": False,
                        "results": [], "source_path": "results/standards-nist.md", "line": 5,
                        "trust": {
                            "passed": 2, "applicable": 4, "flagged": 2, "unavailable": 0,
                            "all_clean": False, "status": "flagged",
                            "gaps": {"available": True, "reduction_gaps": 0, "reduction_via": 0, "reduction_exempt": 0, "premise_gaps": 0, "assumption_gaps": 0, "total": 0, "items": [], "status": "clean"},
                            "import_all": {"files_checked": 0, "count": 0, "files_total": 0, "files": [], "status": "na"},
                            "game_spelling": {"available": True, "files_checked": 1, "active": 0, "exempt": 0, "by_rule": {}, "findings": [], "status": "clean"},
                            "negative_witnesses": {"available": True, "games_checked": 2, "witnessed": 0, "exempt": 1, "missing": 1, "by_kind": {"exempt": 1}, "missing_games": [{"file": "CslibFrontier/Crypto/A.lean", "line": 3, "decl": "g"}], "status": "partial"},
                            "single_def": {"available": True, "status": "baselined", "verified_vectors": 0, "verification_modes": [], "violations_total": 24, "violations": [{"code": "drift", "detail": "d"}], "spec_constant": ""},
                        },
                    }],
                },
            }
            with tempfile.TemporaryDirectory() as td:
                pfile = Path(td) / "p.json"
                pfile.write_text(json.dumps(synthetic_payload), encoding="utf-8")
                hfile = Path(td) / "h.js"
                hfile.write_text(
                    f"const [okP, bP] = imports.gi.GLib.file_get_contents({json.dumps(str(pfile))});\n"
                    "if (!okP) throw new Error('p read');\n"
                    "const payload = JSON.parse(new TextDecoder().decode(bP));\n"
                    "const ids = {};\n"
                    "['tiles','trust-scorecard','q','sort','bodies','badges','count','list','detail','review-guide'].forEach((id) => {\n"
                    "  ids[id] = { id, hidden: false, value: '', innerHTML: '', dataset: {}, setAttribute(){}, querySelectorAll(){return [];}, querySelector(){return null;}, scrollIntoView(){}, classList:{toggle(){}} };\n"
                    "});\n"
                    "const document = { getElementById: (id) => ids[id] || null };\n"
                    "const window = { innerWidth: 1200, addEventListener(){} };\n"
                    "const location = { hash: '#s=nist-edge', pathname: '/viz/standards.html', search: '' };\n"
                    "const V = { data: payload, meta: payload.meta, int: (v) => String(Math.round(v)), esc: (s) => String(s).replace(/[&<>\"']/g, (c) => ({'&':'&amp;','<':'&lt;','>':'&gt;','\"':'&quot;',\"'\":'&#39;'}[c])), header(){}, source:(p,l)=>p+(l?'#L'+l:''), apiModule:(m)=>m, apiDecl:(m,n)=>m+'#'+n, getHash(){ return { s: 'nist-edge' }; }, setHash(){} };\n"
                    f"const [okS, bS] = imports.gi.GLib.file_get_contents({json.dumps(str(js_path))});\n"
                    "if (!okS) throw new Error('js read');\n"
                    "new Function('V','document','window','location', new TextDecoder().decode(bS))(V, document, window, location);\n"
                    "const scHtml = ids['trust-scorecard'].innerHTML;\n"
                    "if (!scHtml.includes('tb-warn tbadge-sm\">1 baselined</span>')) throw new Error('single_def baselined badge mismatch');\n"
                    "if (scHtml.includes('1 failed</span>')) throw new Error('baselined wrongly shown as failed');\n"
                    "if (!scHtml.includes('data-sc-slug=\"import_all\"><button type=\"button\" class=\"std-sc-main\" data-trust=\"import_all:clean\" aria-pressed=\"false\"')) throw new Error('missing import_all button');\n"
                    "if (!scHtml.match(/data-sc-slug=\"import_all\"><button[^>]*disabled>/)) throw new Error('import_all main button not disabled when applicable==0');\n"
                    "if (!scHtml.includes('· formalized</div>')) throw new Error('missing formalized note');\n"
                    "const detHtml = ids['detail'].innerHTML;\n"
                    "if (!detHtml.includes('Partial (1/2)')) throw new Error('exempt-only partial numerator mismatch: ' + detHtml);\n"
                    "if (!detHtml.includes('showing 1 of 24')) throw new Error('missing uncapped violations_total count');\n",
                    encoding="utf-8",
                )
                proc = subprocess.run([gjs, str(hfile)], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)

    def test_standards_page_embeds_scorecard(self) -> None:
        try:
            import pages
            import style
        except ModuleNotFoundError as err:
            self.skipTest(f"optional viz dependency unavailable: {err}")
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            out = Path(tmpdir) / "site"
            _write(
                repo,
                "CslibFrontier/Crypto/Demo/One.lean",
                "import CslibFrontier.Init\n"
                "namespace Cslib.Crypto.One\n"
                "def oneFn (n : Nat) : Nat := n\n"
                "end Cslib.Crypto.One\n",
            )
            _write(
                repo,
                "CslibFrontierTests/Crypto/One.lean",
                "import CslibFrontier.Crypto.Demo.One\n"
                "open Cslib.Crypto.One\n"
                "theorem one_vec : oneFn 1 = 1 := by decide\n",
            )
            _write(repo, "scripts/reduction_witnesses_baseline.json", "{}")
            _write(repo, "scripts/security_premises_baseline.json", "{}")
            _write(
                repo,
                "scripts/hardness_assumptions_baseline.json",
                '{"docstrings":{},"locators":{},"headlines":{}}',
            )
            _write(
                repo,
                "results/standards-nist.md",
                "# NIST\n\n"
                + _CATALOG_HEADER
                + "| **ONE 1** — One | Demo · Spec | "
                "[One.lean](../CslibFrontier/Crypto/Demo/One.lean) (`oneFn`) | "
                "[One.lean](../CslibFrontierTests/Crypto/One.lean) (`decide`) | "
                "None | None | Test Vectors, Spec & Wire |\n",
            )
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.name", "t"], cwd=repo, check=True)
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)

            H = h.History(repo, "HEAD")
            style.setup(style.LIGHT)
            with mock.patch("lean_census.registered_results", return_value=[]):
                pages.build(out, H, None, [], [], "https://github.com/o/r")

            html_text = (out / "standards.html").read_text(encoding="utf-8")
            self.assertIn('id="trust-scorecard"', html_text)
            m = re.search(
                r'<script id="data" type="application/json">(.*?)</script>', html_text, re.S
            )
            self.assertIsNotNone(m)
            data = json.loads(m.group(1))
            std_p = data["standards"]
            self.assertIn("scorecard", std_p)
            self.assertEqual(std_p["scorecard"]["summary"]["formalized"]["all_clean"], 1)
            self.assertTrue(std_p["standards"][0]["trust"]["all_clean"])


class RealRepoScorecardSmokeTests(unittest.TestCase):
    """Verify live scorecard integrity and non-regression against the real repository."""

    def test_real_repo_scorecard_consistent_and_available(self) -> None:
        t0 = time.perf_counter()
        payload = standards.build_payload(
            REPO,
            ctx={"assumptions": rm.parse_assumptions(REPO)},
        )
        elapsed = time.perf_counter() - t0
        # Generous non-flaky ceiling for shared CI runners (catches full-tree 2,884-file regressions).
        self.assertLess(
            elapsed,
            120.0,
            f"standards.build_payload took {elapsed:.2f}s (ceiling < 120.0s)",
        )
        self.assertEqual(payload["schema_version"], 1)
        sc = payload["scorecard"]
        self.assertEqual(len(sc["checks"]), 5)
        self.assertTrue(sc["repo_baselines"]["available"])

        all_stds = payload["standards"]
        form_stds = [s for s in all_stds if not s["foundations_only"]]
        self.assertEqual(sc["summary"]["all"]["total"], len(all_stds))
        self.assertEqual(sc["summary"]["formalized"]["total"], len(form_stds))

        # Every check must be live (available, never degraded to `unavailable`) on the real repo.
        for s in all_stds:
            tr = s["trust"]
            self.assertEqual(tr["unavailable"], 0, s["id"])
            for slug in ("gaps", "import_all", "game_spelling", "negative_witnesses", "single_def"):
                self.assertIn(slug, tr)
                self.assertNotEqual(tr[slug]["status"], "unavailable", f"{s['id']}.{slug}")
                if slug != "import_all":
                    self.assertTrue(tr[slug]["available"], f"{s['id']}.{slug}")

        expected_all_clean = sum(1 for s in form_stds if s["trust"]["all_clean"])
        self.assertEqual(sc["summary"]["formalized"]["all_clean"], expected_all_clean)
        expected_flagged = sum(1 for s in form_stds if s["trust"]["flagged"] > 0)
        self.assertEqual(sc["summary"]["formalized"]["with_findings"], expected_flagged)


if __name__ == "__main__":
    unittest.main()
