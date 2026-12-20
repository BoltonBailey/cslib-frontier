# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and smoke tests for `tools/viz/search_data.py` and the Search / Kernel-Trust Card UI."""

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

import search_data as sd  # noqa: E402


def _write(root: Path, rel: str, text: str) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


class SearchDataUnitTests(unittest.TestCase):
    """Deterministic fixture tests for axiom guards, test evidence, search data, and HTML output."""

    def _make_fixture_repo(self, root: Path) -> None:
        _write(
            root,
            "references.bib",
            "@article{DemoAuthor2025,\n"
            "  author = {Alice Demo and Bob Proof},\n"
            "  title = {Verified Primitives and Barriers},\n"
            "  year = {2025},\n"
            "  journal = {Journal of Formal Verification}\n"
            "}\n",
        )
        _write(
            root,
            "CslibFrontier/Crypto/Demo/Cipher.lean",
            "/-!\n# Demo Cipher\nFast deterministic cipher. </script> safety check.\n-/\n"
            "namespace Cslib.Crypto.Demo\n"
            "/-- Invertibility of the demo cipher over byte blocks. -/\n"
            "theorem cipher_inv (k x : Nat) : x + k - k = x := by omega\n"
            "/-- Keyed block map. -/\n"
            "def cipherBlock (k x : Nat) : Nat := x + k\n"
            "end Cslib.Crypto.Demo\n",
        )
        _write(
            root,
            "CslibFrontier/Algorithms/Demo/Sort.lean",
            "/-!\n# Demo Sort\nPure constructive sort helper.\n-/\n"
            "namespace Cslib.Algorithms.Demo\n"
            "/-- Axiom-free identity lemma on natural numbers. -/\n"
            "theorem sort_id (n : Nat) : n = n := rfl\n"
            "/-- Choice-free quotient lemma. -/\n"
            "theorem sort_quot (n : Nat) : n + 0 = n := by simp\n"
            "end Cslib.Algorithms.Demo\n",
        )
        _write(
            root,
            "CslibFrontierResults/Entries/DemoCipher.lean",
            "import CslibFrontierResults.Registry\n"
            "import CslibFrontier.Crypto.Demo.Cipher\n"
            "register_result \"demo-cipher-inv\" where\n"
            "  title := \"Demo cipher invertibility </script>\"\n"
            "  topic := \"symmetric cryptography\"\n"
            "  sources := [\n"
            "    { paper := DemoAuthor2025,\n"
            "      theorem := \"Theorem 1\",\n"
            "      locator := \"§2, p. 4\" }\n"
            "  ]\n"
            "  theorems := [\n"
            "    Cslib.Crypto.Demo.cipher_inv\n"
            "  ]\n"
            "  review := .humanReviewed\n"
            "  reviewNote := \"Verified against DemoAuthor2025; non-vacuity in "
            "CslibFrontierTests/Crypto/DemoNonvacuity.lean.\"\n"
            "  scope := \"Exact byte-block invertibility for the demo cipher.\"\n",
        )
        _write(
            root,
            "CslibFrontierTests/Axioms.lean",
            "-- Global axiom audit enforcing propext, Classical.choice, Quot.sound.\n"
            "/-- info: 'Cslib.Algorithms.Demo.sort_id' does not depend on any axioms -/\n"
            "#guard_msgs (whitespace := lax) in\n"
            "#print axioms Cslib.Algorithms.Demo.sort_id\n\n"
            "/--\n"
            "info: 'Cslib.Algorithms.Demo.sort_quot' depends on\n"
            "axioms: [propext, Quot.sound]\n"
            "-/\n"
            "#guard_msgs (whitespace := lax) in\n"
            "#print axioms Cslib.Algorithms.Demo.sort_quot\n",
        )
        _write(
            root,
            "CslibFrontierTests/Crypto/Vectors/DemoCipherVectors.lean",
            "import CslibFrontier.Crypto.Demo.Cipher\n"
            "/-! Official FIPS 197 test vectors for DemoCipher. -/\n"
            "theorem kat_zero : Cslib.Crypto.Demo.cipherBlock 0 0 = 0 := by decide\n"
            "#guard Cslib.Crypto.Demo.cipherBlock 1 2 == 3\n",
        )
        _write(
            root,
            "CslibFrontierTests/Crypto/DemoNonvacuity.lean",
            "import CslibFrontier.Crypto.Demo.Cipher\n"
            "/-! Non-vacuity and tightness counterexample witnesses for DemoCipher. -/\n"
            "example : True := trivial\n",
        )

    def test_scan_axiom_guards_handles_axiom_free_and_multiline(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            self._make_fixture_repo(repo)
            # Add an unrelated earlier `/-- info: ... -/` comment before a single-line guard
            # and verify bare tail names do NOT leak onto unrelated theorems.
            _write(
                repo,
                "CslibFrontierTests/SingleLineGuard.lean",
                "/-- info: some unrelated comment -/\n"
                "example : True := trivial\n"
                "/-- info: 'Cslib.Demo.single_line_thm' depends on axioms: [propext] -/\n"
                "#guard_msgs in #print axioms single_line_thm\n",
            )
            guards = sd.scan_axiom_guards(repo)
            self.assertIn("Cslib.Algorithms.Demo.sort_id", guards)
            self.assertEqual(guards["Cslib.Algorithms.Demo.sort_id"]["axioms"], [])
            self.assertEqual(
                guards["Cslib.Algorithms.Demo.sort_id"]["file"],
                "CslibFrontierTests/Axioms.lean",
            )
            self.assertIn("Cslib.Algorithms.Demo.sort_quot", guards)
            self.assertEqual(
                guards["Cslib.Algorithms.Demo.sort_quot"]["axioms"],
                ["propext", "Quot.sound"],
            )
            self.assertIn("Cslib.Demo.single_line_thm", guards)
            self.assertEqual(guards["Cslib.Demo.single_line_thm"]["axioms"], ["propext"])
            # Bare tail names and unqualified printed IDs must NOT match unrelated declarations.
            self.assertNotIn("sort_id", guards)
            self.assertNotIn("single_line_thm", guards)
            self.assertIsNone(sd._lookup_axiom_guard(guards, "Cslib.Other.sort_id"))
            self.assertIsNone(sd._lookup_axiom_guard(guards, "Cslib.Other.single_line_thm"))

    def test_build_search_data_populates_trust_card_fields(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            self._make_fixture_repo(repo)
            data = sd.build_search_data(repo)
            self.assertEqual(data["schema_version"], 1)
            by_name = {e["name"]: e for e in data["entries"]}

            cipher = by_name["Cslib.Crypto.Demo.cipher_inv"]
            self.assertEqual(cipher["kind"], "result")
            self.assertEqual(cipher["result_id"], "demo-cipher-inv")
            self.assertEqual(cipher["area"], "Crypto")
            self.assertIn("x + k - k = x", cipher["sig"])
            self.assertEqual(cipher["review"], "human")
            self.assertEqual(cipher["axiom"]["mode"], "audit_ceiling")
            self.assertEqual(cipher["axiom"]["axioms"], list(sd.STANDARD_AXIOMS))
            self.assertEqual(len(cipher["vectors"]), 1)
            self.assertEqual(
                cipher["vectors"][0]["path"],
                "CslibFrontierTests/Crypto/Vectors/DemoCipherVectors.lean",
            )
            self.assertEqual(cipher["vectors"][0]["modes"], ["decide", "#guard"])
            self.assertEqual(len(cipher["nonvacuity"]), 1)
            self.assertEqual(len(cipher["counterexamples"]), 1)
            self.assertIn("DemoAuthor2025", data["bib"])

            sort_id = by_name["Cslib.Algorithms.Demo.sort_id"]
            self.assertTrue(sort_id["axiom"]["guarded"])
            self.assertTrue(sort_id["axiom"]["standard"])
            self.assertTrue(sort_id["axiom"]["axiom_free"])
            self.assertTrue(sort_id["axiom"]["choice_free"])
            self.assertEqual(sort_id["axiom"]["axioms"], [])
            self.assertEqual(sort_id["review"], "unregistered")
            self.assertIn("unregistered", data["reviews"])

            sort_quot = by_name["Cslib.Algorithms.Demo.sort_quot"]
            self.assertTrue(sort_quot["axiom"]["guarded"])
            self.assertTrue(sort_quot["axiom"]["standard"])
            self.assertFalse(sort_quot["axiom"]["axiom_free"])
            self.assertTrue(sort_quot["axiom"]["choice_free"])
            self.assertEqual(sort_quot["axiom"]["axioms"], ["propext", "Quot.sound"])

            summary = data["summary"]
            self.assertGreaterEqual(summary["registered_results"], 1)
            self.assertGreaterEqual(summary["axiom_guarded"], 2)
            self.assertGreaterEqual(summary["axiom_free"], 1)
            self.assertGreaterEqual(summary["with_vectors"], 1)
            self.assertGreaterEqual(summary["with_nonvacuity"], 1)
            self.assertGreaterEqual(summary["with_counterexamples"], 1)
            # Union count must never double-count entries carrying both non-vacuity and counterexamples.
            self.assertEqual(summary["with_witnesses"], 2)
            self.assertLess(
                summary["with_witnesses"],
                summary["with_nonvacuity"] + summary["with_counterexamples"],
            )

    def test_write_search_page_escapes_script_tags_and_copies_assets(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            out = Path(tmpdir) / "out"
            self._make_fixture_repo(repo)
            out_html = sd.write_search_page(out, repo, emit_json=True)
            self.assertTrue(out_html.is_file())
            for asset in ("search.js", "trust-card.js", "search.css", "viz.css", "viz.js", "search-data.json"):
                self.assertTrue((out / asset).is_file(), f"missing asset {asset}")
            raw_html = out_html.read_text(encoding="utf-8")
            self.assertNotIn(sd.DATA_PLACEHOLDER, raw_html)
            # Embedded JSON must escape `</script>` inside titles/docstrings.
            m = re.search(r'<script id="data" type="application/json">(.*?)</script>', raw_html, re.S)
            self.assertIsNotNone(m)
            self.assertNotIn("</script>", m.group(1))
            parsed = json.loads(m.group(1))
            self.assertEqual(parsed["search"]["schema_version"], 1)
            self.assertEqual(parsed["search"]["compact"], 1)
            self.assertTrue(
                any("</script>" in rm[0] for rm in parsed["search"]["res_pool"].values())
            )

    def test_cone_sorry_and_nonstandard_guarded_axioms_are_flagged(self) -> None:
        info = sd._build_axiom_info(
            "Cslib.Demo.thm", {}, has_global_audit=True, cone_sorry=True
        )
        self.assertEqual(info["mode"], "cone_sorry")
        self.assertEqual(info["axioms"], ["sorryAx"])
        self.assertFalse(info["guarded"])
        self.assertFalse(info["standard"])

        nonstd = sd._build_axiom_info(
            "Cslib.Demo.bad",
            {"Cslib.Demo.bad": {"name": "Cslib.Demo.bad", "axioms": ["Lean.ofReduceBool"], "file": "T.lean", "line": 3}},
            has_global_audit=True,
        )
        self.assertTrue(nonstd["guarded"])
        self.assertFalse(nonstd["standard"])
        self.assertFalse(nonstd["choice_free"])

    def test_compact_payload_preserves_all_entries_and_trust_evidence(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            self._make_fixture_repo(repo)
            raw = sd.build_search_data(repo)
            compact = sd.compact_search_payload(raw)
            self.assertEqual(compact["compact"], 1)
            self.assertEqual(len(compact["entries"]), len(raw["entries"]))
            self.assertEqual(compact["summary"], raw["summary"])
            # Verify guarded axiom encoding and default ceiling code `0`.
            ax_codes = {row[2]: row[12] for row in compact["entries"]}
            self.assertEqual(ax_codes["Cslib.Crypto.Demo.cipher_inv"], 0)
            self.assertIsInstance(ax_codes["Cslib.Algorithms.Demo.sort_id"], list)
            self.assertEqual(ax_codes["Cslib.Algorithms.Demo.sort_id"][0], [])
            self.assertEqual(
                ax_codes["Cslib.Algorithms.Demo.sort_quot"][0],
                ["propext", "Quot.sound"],
            )

    def test_build_py_registers_search_hook(self) -> None:
        build_src = (VIZ_DIR / "build.py").read_text(encoding="utf-8")
        self.assertIn("import search_data", build_src)
        self.assertIn('"search"', build_src)
        self.assertIn("search_data.write_search_page", build_src)
        site_data_src = (VIZ_DIR / "site_data.py").read_text(encoding="utf-8")
        self.assertIn('"viz/search.html"', site_data_src)


class SearchFrontendContractTests(unittest.TestCase):
    """Static DOM-ID, filter-syntax, and nav-wiring checks for `search.html`, `search.js`, `trust-card.js`."""

    def test_dom_ids_and_filter_syntax_match_template(self) -> None:
        html_text = (VIZ_DIR / "site" / "search.html").read_text(encoding="utf-8")
        search_js = (VIZ_DIR / "site" / "search.js").read_text(encoding="utf-8")
        trust_js = (VIZ_DIR / "site" / "trust-card.js").read_text(encoding="utf-8")
        viz_js = (VIZ_DIR / "site" / "viz.js").read_text(encoding="utf-8")

        html_ids = set(re.findall(r'\bid="([^"]+)"', html_text))
        for js_id in re.findall(r'getElementById\("([^"]+)"\)', search_js):
            if js_id in {"pg-prev", "pg-next"}:
                continue  # Dynamically rendered pager buttons.
            self.assertIn(js_id, html_ids, f"search.js references missing DOM id #{js_id}")

        for filter_tok in ("area:", "axiom:", "has:vectors", "has:nonvacuity", "has:counterexample"):
            self.assertIn(filter_tok, html_text)
        for key in ('k === "area"', 'k === "axiom"', 'k === "has"'):
            self.assertIn(key, search_js)

        self.assertIn("window.CsfTrustCard", trust_js)
        for fn in ("renderCompactPills", "renderHtml", "mount"):
            self.assertIn(fn, trust_js)
        self.assertIn('["search.html", "Theorem search"]', viz_js)


class SearchRealRepoSmokeTests(unittest.TestCase):
    """Fast smoke checks against real repository test files (zero heavy builds)."""

    def test_real_repo_has_guarded_axioms_and_test_evidence(self) -> None:
        if not (REPO / "CslibFrontierTests/Axioms.lean").is_file():
            self.skipTest("full checkout absent")
        guards = sd.scan_axiom_guards(REPO)
        self.assertGreater(len(guards), 100)
        self.assertTrue(any(g["axioms"] == [] for g in guards.values()))
        self.assertTrue(
            any("Classical.choice" not in g["axioms"] and g["axioms"] for g in guards.values())
        )
        lib_dir = REPO / "CslibFrontier"
        lib_short = {
            p.relative_to(lib_dir).with_suffix("").as_posix().replace("/", ".")
            for p in lib_dir.rglob("*.lean")
        }
        vecs, nv, ce = sd.scan_test_evidence(REPO, lib_short)
        self.assertGreater(len(vecs), 5)
        self.assertGreater(len(nv), 20)
        self.assertGreater(len(ce), 10)


if __name__ == "__main__":
    unittest.main()
