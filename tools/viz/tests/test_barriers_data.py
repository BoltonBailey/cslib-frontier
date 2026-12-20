# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and real-repo smoke tests for `tools/viz/barriers_data.py` and `barriers.html`."""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

VIZ_DIR = Path(__file__).resolve().parents[1]
REPO = Path(__file__).resolve().parents[3]
if str(VIZ_DIR) not in sys.path:
    sys.path.insert(0, str(VIZ_DIR))

import barriers_data as bd  # noqa: E402


def _write(root: Path, rel: str, text: str) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


class BarriersDataUnitTests(unittest.TestCase):
    def _make_fixture_repo(self, root: Path) -> None:
        _write(
            root,
            "references.bib",
            "@article{BakerGillSolovay1975,\n"
            "  author = {Theodore Baker and John Gill and Robert Solovay},\n"
            "  title = {Relativizations of the P =? NP Question},\n"
            "  year = {1975}\n"
            "}\n"
            "@article{RazborovRudich1997,\n"
            "  author = {Alexander A. Razborov and Steven Rudich},\n"
            "  title = {Natural Proofs},\n"
            "  year = {1997}\n"
            "}\n"
            "@article{AaronsonWigderson2009,\n"
            "  author = {Scott Aaronson and Avi Wigderson},\n"
            "  title = {Algebrization: A New Barrier in Complexity Theory},\n"
            "  year = {2009}\n"
            "}\n"
            "@article{Haken1985,\n"
            "  author = {Armin Haken},\n"
            "  title = {The Intractability of Resolution},\n"
            "  year = {1985}\n"
            "}\n",
        )
        _write(
            root,
            "CslibFrontier/Computability/Complexity/Classes/Oracle/Collapse.lean",
            "namespace Cslib.Complexity\n"
            "/-- Baker-Gill-Solovay relativization barrier. </script> -/\n"
            "theorem baker_gill_solovay : True := trivial\n"
            "end Cslib.Complexity\n",
        )
        _write(
            root,
            "CslibFrontier/Computability/Circuit/Boolean/NaturalProof.lean",
            "namespace Cslib.Circuits.Boolean\n"
            "theorem not_isUseful_of_isNatural : True := trivial\n"
            "end Cslib.Circuits.Boolean\n",
        )
        _write(
            root,
            "CslibFrontier/Computability/Complexity/Classes/Oracle/Algebrization.lean",
            "namespace Cslib.Complexity\n"
            "theorem algebrization_separation : True := trivial\n"
            "end Cslib.Complexity\n",
        )
        _write(
            root,
            "CslibFrontier/Computability/Complexity/ProofSystem/Resolution.lean",
            "namespace Cslib.ProofComplexity\n"
            "theorem haken_resolution_lb : True := trivial\n"
            "end Cslib.ProofComplexity\n",
        )
        _write(
            root,
            "CslibFrontierResults/Entries/DemoBarriers.lean",
            "import CslibFrontierResults.Registry\n"
            "import CslibFrontier.Computability.Circuit.Boolean.NaturalProof\n"
            "import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization\n"
            "import CslibFrontier.Computability.Complexity.ProofSystem.Resolution\n\n"
            "register_result \"demo-natural-proof\" where\n"
            "  title := \"Razborov-Rudich natural proof barrier </script>\"\n"
            "  topic := \"circuit complexity\"\n"
            "  sources := [{ paper := RazborovRudich1997, theorem := \"Thm 4.1\", locator := \"p. 12\" }]\n"
            "  theorems := [Cslib.Circuits.Boolean.not_isUseful_of_isNatural]\n"
            "  review := .agentReviewed\n"
            "  reviewNote := \"Checked against RazborovRudich1997 Theorem 4.1 (agent review).\"\n"
            "  scope := \"Natural proof obstruction against P/poly circuit lower bounds.\"\n\n"
            "register_result \"demo-algebrization\" where\n"
            "  title := \"Aaronson-Wigderson algebrization barrier\"\n"
            "  topic := \"relativization\"\n"
            "  sources := [{ paper := AaronsonWigderson2009, theorem := \"Thm 5.11\", locator := \"p. 27\" }]\n"
            "  theorems := [Cslib.Complexity.algebrization_separation]\n"
            "  review := .agentReviewed\n"
            "  reviewNote := \"Checked against AaronsonWigderson2009 Theorem 5.11 (agent review).\"\n"
            "  scope := \"Algebrizing separation for BPP and NP.\"\n\n"
            "register_result \"demo-resolution\" where\n"
            "  title := \"Haken pigeonhole resolution lower bound\"\n"
            "  topic := \"proof complexity\"\n"
            "  sources := [{ paper := Haken1985, theorem := \"Thm 1\", locator := \"p. 297\" }]\n"
            "  theorems := [Cslib.ProofComplexity.haken_resolution_lb]\n"
            "  review := .recorded\n"
            "  scope := \"Exponential Resolution proof-complexity lower bound for PHP.\"\n",
        )

    def test_classify_barrier_pillar_handles_all_four_and_excludes_unrelated(self) -> None:
        self.assertEqual(
            bd.classify_barrier_pillar(
                {"id": "x", "title": "Algebrizing separation", "module": "Computability.Complexity.Classes.Oracle.Algebrization"}
            ),
            "algebrization",
        )
        self.assertEqual(
            bd.classify_barrier_pillar(
                {"id": "natural-proofs", "title": "Natural proof", "module": "Computability.Circuit.Boolean.NaturalProof"}
            ),
            "natural_proofs",
        )
        self.assertEqual(
            bd.classify_barrier_pillar(
                {"id": "bgs", "title": "Oracle separation", "topic": "relativization", "module": "Computability.Complexity.Classes.Oracle.BakerGillSolovay"}
            ),
            "relativization",
        )
        self.assertEqual(
            bd.classify_barrier_pillar(
                {"id": "res", "title": "Haken PHP", "topic": "proof complexity", "module": "Computability.Complexity.ProofSystem.Resolution"}
            ),
            "circuit_proof",
        )
        # Unrelated crypto ROM / ML entries must NOT be misclassified as barriers.
        self.assertIsNone(
            bd.classify_barrier_pillar(
                {"id": "fujisaki-okamoto", "title": "ROM IND-CCA KEM", "topic": "cryptography", "module": "Crypto.Protocols.KEM.FO"}
            )
        )
        self.assertIsNone(
            bd.classify_barrier_pillar(
                {"id": "rlm-stability", "title": "Oracle inequality of regularized ERM", "topic": "statistical learning", "module": "MachineLearning.RLM"}
            )
        )
        # Specific non-barrier false-positive regressions must remain excluded.
        for non_id in (
            "cakepb-clique-encode-correct",
            "buss-hay-pnplog-eq-pnpparallel",
            "depth-preserving-bfnw-capp",
            "middle-slice-mod-two",
            "cai-furer-immerman-linear-width",
        ):
            self.assertIsNone(
                bd.classify_barrier_pillar(
                    {"id": non_id, "title": "non-barrier", "topic": "circuit complexity", "module": "Foo"}
                ),
                f"{non_id} should not be classified as a barrier",
            )

        # Descriptive-complexity FO locality must not be swept into circuit_proof.
        self.assertIsNone(
            bd.classify_barrier_pillar(
                {
                    "id": "locality-bounded-degree-bndp",
                    "title": "Hanf-to-Gaifman locality for bounded-degree FO",
                    "topic": "descriptive complexity",
                    "module": "Logics.FirstOrder.Locality.BoundedDegree",
                    "registry_file": "CslibFrontierResults/Entries/LocalityBoundedDegree.lean",
                }
            )
        )
        # Williams unavoidable constructivity entries belong in natural_proofs.
        self.assertEqual(
            bd.classify_barrier_pillar(
                {
                    "id": "williams-unavoidable-constructivity",
                    "title": "Unavoidable constructive useful property from NEXP ⊄ P/poly",
                    "topic": "circuit complexity",
                    "module": "",
                    "registry_file": "CslibFrontierResults/Entries/WilliamsNaturalProofs.lean",
                }
            ),
            "natural_proofs",
        )

    def test_infer_separations_precision(self) -> None:
        self.assertIn(
            "P vs P/poly & Circuit LBs",
            bd.infer_separations("circuit_proof", "mossel-shpilka-trevisan-local-prg-linear-barrier t-local PRGs"),
        )
        self.assertNotIn(
            "Proof Complexity (Res / CP / PC / Frege / SoS)",
            bd.infer_separations("circuit_proof", "mossel-shpilka-trevisan-local-prg-linear-barrier t-local PRGs"),
        )
        self.assertIn(
            "P vs NP",
            bd.infer_separations("algebrization", "aaronson-wigderson-algebrization-p-eq-np"),
        )
        self.assertIn(
            "P vs NP",
            bd.infer_separations("relativization", "bennett-gill-random-oracle-separations"),
        )
        self.assertNotIn(
            "BPP / MA / IP",
            bd.infer_separations("circuit_proof", "stabbing-planes-bounded-weight-depth-lb IP-lifted Tseitin"),
        )
        self.assertNotIn(
            "Proof Complexity (Res / CP / PC / Frege / SoS)",
            bd.infer_separations("algebrization", "aaronson-wigderson-merlin-arthur-upper-bounds univariate polynomial interpolation"),
        )
        self.assertNotIn(
            "P vs NP",
            bd.infer_separations("relativization", "aaronson-kuperberg-unitary-oracle-collapse Baker–Gill–Solovay-style quantum"),
        )

    def test_build_and_write_barriers_page_all_four_pillars_and_xss_escape(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            out = Path(tmpdir) / "out"
            self._make_fixture_repo(repo)
            out_html = bd.write_barriers_page(out, repo, emit_json=True)
            self.assertTrue(out_html.is_file())
            for asset in ("barriers.js", "barriers.css", "viz.css", "viz.js", "barriers-data.json"):
                self.assertTrue((out / asset).is_file())

            raw = out_html.read_text(encoding="utf-8")
            self.assertNotIn(bd.DATA_PLACEHOLDER, raw)
            m = re.search(r'<script id="data" type="application/json">(.*?)</script>', raw, re.S)
            self.assertIsNotNone(m)
            self.assertNotIn("</script>", m.group(1))
            payload = json.loads(m.group(1))["barriers"]
            by_p = payload["summary"]["by_pillar"]
            self.assertEqual(by_p["relativization"], 1)
            self.assertEqual(by_p["natural_proofs"], 1)
            self.assertEqual(by_p["algebrization"], 1)
            self.assertEqual(by_p["circuit_proof"], 1)
            self.assertEqual(len(payload["matrix"]), len(bd.SEPARATION_ROWS))
            # Unregistered landmark module must NOT be mislabeled `"original"`.
            mod_entries = [b for b in payload["barriers"] if not b["result_id"]]
            self.assertTrue(mod_entries)
            self.assertTrue(all(b["review"] == "unregistered" for b in mod_entries))
            self.assertIn("unregistered", payload["reviews"])


class BarriersFrontendAndWiringTests(unittest.TestCase):
    def test_dom_ids_and_wiring_match(self) -> None:
        html_text = (VIZ_DIR / "site" / "barriers.html").read_text(encoding="utf-8")
        js_text = (VIZ_DIR / "site" / "barriers.js").read_text(encoding="utf-8")
        viz_js = (VIZ_DIR / "site" / "viz.js").read_text(encoding="utf-8")
        build_py = (VIZ_DIR / "build.py").read_text(encoding="utf-8")
        site_data_py = (VIZ_DIR / "site_data.py").read_text(encoding="utf-8")

        html_ids = set(re.findall(r'\bid="([^"]+)"', html_text))
        for js_id in re.findall(r'getElementById\("([^"]+)"\)', js_text):
            self.assertIn(js_id, html_ids, f"barriers.js references missing id #{js_id}")
        self.assertIn('["barriers.html", "Barriers"]', viz_js)
        self.assertIn("import barriers_data", build_py)
        self.assertIn("barriers_data.write_barriers_page", build_py)
        self.assertIn('"viz/barriers.html"', site_data_py)


class BarriersRealRepoSmokeTests(unittest.TestCase):
    def test_real_repo_indexes_all_four_barrier_pillars(self) -> None:
        if not (REPO / "CslibFrontierResults").is_dir():
            self.skipTest("full checkout absent")
        data = bd.build_barriers_data(REPO)
        by_p = data["summary"]["by_pillar"]
        self.assertGreater(by_p["relativization"], 3)
        self.assertGreater(by_p["natural_proofs"], 3)
        self.assertGreater(by_p["algebrization"], 0)
        self.assertGreater(by_p["circuit_proof"], 10)
        self.assertGreater(data["summary"]["total_theorems"], 50)
        # Every registered barrier must resolve a module, every pillar must have live escapes,
        # and P vs NP × Algebrization must be non-zero.
        missing_mods = [b["id"] for b in data["barriers"] if not b["module"]]
        self.assertEqual(missing_mods, [], f"barriers missing module: {missing_mods[:5]}")
        for p in data["pillars"]:
            self.assertGreater(len(p["escapes"]), 0, f"pillar {p['key']} has 0 escapes")
        p_vs_np = next(row for row in data["matrix"] if row["separation"] == "P vs NP")
        self.assertGreater(p_vs_np["counts"]["algebrization"], 0)
        by_id = {b["result_id"]: b for b in data["barriers"] if b["result_id"]}
        self.assertIn("williams-unavoidable-constructivity", by_id)
        self.assertEqual(by_id["williams-unavoidable-constructivity"]["pillar"], "natural_proofs")
        self.assertNotIn("locality-bounded-degree-bndp", by_id)
        if "mossel-shpilka-trevisan-local-prg-linear-barrier" in by_id:
            self.assertIn(
                "P vs P/poly & Circuit LBs",
                by_id["mossel-shpilka-trevisan-local-prg-linear-barrier"]["separations"],
            )
        self.assertTrue(all(b["review"] != "original" for b in data["barriers"] if not b["result_id"]))


if __name__ == "__main__":
    unittest.main()
