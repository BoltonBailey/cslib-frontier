# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and repository-integration tests for `tools/maps/`."""

from __future__ import annotations

import json
import pathlib
import re
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))

import algorithms  # noqa: E402
import blueprints  # noqa: E402
import build as maps_build  # noqa: E402
import common  # noqa: E402
import crypto  # noqa: E402
import models  # noqa: E402
import pages  # noqa: E402
import reductions  # noqa: E402


def _make_synthetic_repo(root: pathlib.Path) -> pathlib.Path:
    """Create a minimal self-contained repository fixture exercising every extractor."""
    def write(rel: str, content: str) -> None:
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    write("references.bib", """
@book{BonehShoup2023,
  author = {Boneh, Dan and Shoup, Victor},
  title  = {A Graduate Course in Applied Cryptography},
  year   = {2023}
}
@article{Karp1972,
  author = {Karp, Richard M.},
  title  = {Reducibility Among Combinatorial Problems},
  year   = {1972},
  doi    = {10.1007/978-1-4684-2001-2_9}
}
""")
    write("guide/CslibFrontierGuide/NPCompleteness.lean", """
import VersoManual
import CslibFrontier.Computability.Complexity.Problems.Clique
#doc (Manual) "NP-Completeness" =>
%%%
tag := "np-completeness"
%%%
""")
    write("CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean", """
/-!
# 3-SAT

Boolean satisfiability in 3-CNF [Karp1972].
-/
public theorem polyTimeReducible_SAT_ThreeSAT : PolyTimeReducible encCNF encCNF SAT ThreeSAT := sorry
public theorem ThreeSAT_npComplete : NPComplete encCNF ThreeSAT := sorry
""")
    write("CslibFrontier/Computability/Complexity/Problems/Clique.lean", """
/-!
# Clique

Decision problem for k-cliques [Karp1972].
-/
structure CliqueInstance where
  /-- Input graph. -/
  graph : Graph
  /-- Target clique size. -/
  size : ℕ
  deriving DecidableEq

/-- Binary encoding of a clique instance as `(graph, size)` with nested list pairs. -/
enc_structure encCliqueInstance : CliqueInstance where
  graph : (encList (encPair encNat encNat)), size : encNat

/-- Single-line parameterized encoding. -/
enc_structure encDeclared (encR : Rel ↪ List Bool) : Declared Rel ℕ where numVars : encUnary, body : encR

namespace SelfClosingDoor
enc_structure encoding : DoorConfig where flag : encBool
public theorem Reachability_pspaceComplete : PSPACEComplete encoding Reachability := sorry
end SelfClosingDoor

public theorem polyTimeReducible_ThreeSAT_Clique :
    PolyTimeReducible encCNF encCliqueInstance ThreeSAT Clique := sorry
public theorem Clique_npComplete : NPComplete encCliqueInstance Clique := sorry
public theorem Clique_levinHard : LevinHard Clique.npRelation := sorry
""")
    write("manual/programs-crypto-and-probability/assumptions.md", """# Assumptions inventory

## Group-based assumptions

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `PrimeOrderGroupFamily.DDH` | standard | [BonehShoup2023] Def. 10.6, p. 417 | Asymptotic uniform PPT. | [DDH.lean](../../CslibFrontierTests/Crypto/DDH.lean) `not_ddh_trivial` |
| `PrimeOrderGroupFamily.CDH` | standard | [BonehShoup2023] Def. 10.3, p. 410 | Computational DH. | — |
| `Protocols.ROMSignature.EUFCMA` | standard | [BonehShoup2023] Def. 13.1, p. 512 | ROM signature EUF-CMA. | — |
| `SignatureScheme.EUFCMA` | standard | [BonehShoup2023] Def. 13.1, p. 512 | Standard signature EUF-CMA. | — |
| `MyNovelAssumption` | novel | — | Novel to this library; locator not verified. | — |

## UOV and anonymous-credential game instances

- **Ordinary UOV:** finite experiment for oil-and-vinegar.

## Generic vocabulary

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Game.Indistinguishable` | vocabulary | — | Generic two-world game notion. | — |
| `Protocols.UC.Computational.Witness` | vocabulary | — | UC witness predicate. | — |
""")
    write("scripts/security_premises_baseline.json", json.dumps({
        "Cslib.Crypto.ElGamal.indcpa_elGamal": {
            "module": "CslibFrontier/Crypto/Computational/ElGamal.lean",
            "premises": ["hSetup"],
            "why": "Setup check tracked in baseline.",
        }
    }))
    write("scripts/reduction_witnesses_baseline.json", json.dumps({
        "Cslib.Crypto.ElGamal.badRed": {
            "module": "CslibFrontier/Crypto/Computational/ElGamal.lean",
            "kind": "gap",
            "headline": "Cslib.Crypto.ElGamal.indcpa_elGamal",
            "why": "tracked in #5293",
        }
    }))
    write("CslibFrontier/Crypto/Computational/ElGamal.lean", """
namespace Cslib.Crypto.PrimeOrderGroupFamily
public def DDH : Prop := True
public def CDH : Prop := True
public theorem indcpa_elGamal (F : PrimeOrderGroupFamily) (h : F.DDH setup) (h2 : F.CDH setup) :
    True := trivial
end Cslib.Crypto.PrimeOrderGroupFamily
""")
    write("CslibFrontier/Crypto/Protocols/PolynomialCommitment/Basic.lean", """
public theorem binding_polyCommit {Witness : Type} (w : Witness) : True := trivial
""")
    write("CslibFrontier/Crypto/Protocols/UC/Basic.lean", """
public theorem emulates_dummy (h : SignatureScheme.EUFCMA S) : True := trivial
""")
    write("scripts/Cdcl.lean", "def main : IO Unit := pure ()\n")
    write("CslibFrontier/Algorithms/Lean/CDCL/Dimacs.lean", """
/-!
# Verified CDCL SAT Solver

Solves CNF formulas and emits LRAT certificates [Karp1972].

## Main results

* `answerFor_sound`: returned model satisfies the input CNF.
-/
public theorem answerFor_sound : True := trivial
""")
    write("CslibFrontier/Algorithms/WordRAM/Dijkstra.lean", """
/-!
# Word-RAM Dijkstra

Single-source shortest paths on the certified Word RAM.
-/
public theorem executes_dijkstra : True := trivial
""")
    write("ROADMAP.md", """# Roadmap

## Programs

| Program | Issues |
| --- | --- |
| Frontier program: ambitious landmarks | [#897](https://github.com/cslib-community/cslib-frontier/issues/897) |

### Landmark theorems, in priority order

1. [Williams's NEXP ⊄ ACC⁰](roadmap/circuits.md) ([#889](https://github.com/cslib-community/cslib-frontier/issues/889))

### Optional landmark projects

- **MIP\\* = RE — optional, large** ([#6105](https://github.com/cslib-community/cslib-frontier/issues/6105)): Tensor-product strategies.
""")
    write("roadmap/circuits.md", """# Circuits and algebraic complexity

## Lower bounds

- **Williams's NEXP ⊄ ACC⁰** ([#889](https://github.com/cslib-community/cslib-frontier/issues/889)): Prove circuit lower bounds from derandomized satisfiability.
""")
    write("results/arora-barak-2007.md", """# Arora–Barak audit

Tracked in [#4771](https://github.com/cslib-community/cslib-frontier/issues/4771).

## Chapter 7

| Item | Page | Disposition |
|---|---|---|
| 7.41, expander Chernoff | 145 / 161 | **Covered (corrected statement); source issue.** Printed positive exponent; fixed by `Cslib.RotationMap.chernoff_le` in [Chernoff.lean](../CslibFrontier/Foundations/Chernoff.lean). |
| 7.35, random expander | 140 / 156 | **Source issue.** Printed constant impossible; formal counterexample in [ExpTest.lean](../CslibFrontierTests/ExpTest.lean). |
| 8.3, dIP = NP | 148 / 164 | **Covered, with a corrected definition.** Typo in Def 8.2 soundness clause. |
| Proposition 6.5 | 112 / 128 | **Source issue.** Missing bound hypothesis. |
| Theorem E.7, vertex expansion | 613 | **Source issue.** Inequality $|\\Gamma(S)| \\ge (1+c)|S|$ inverted. |
""")
    write("results/extra-book-exercises.md", """# Extra Book — Exercises

| Exercise | Page | Class | Endpoint |
|---|---|---|---|
| 3 §4 | 42 / 50 | **S** | **Source issue:** missing nonemptiness hypothesis. |
""")
    write("results/multibook-2026.md", """# Multi-Book Audit

## Summary

| Kind | Total | Covered | Source issue |
|---|---|---|---|
| Theorem | 10 | 8 | **Source issue.** Scorecard must be ignored. |

## Chapter 2

| Item | Kind | Page | Disposition |
|---|---|---|---|
| Thm. 2.12, main bound | Theorem | 55 | **Covered (source corrected).** Fixed factor of 2. |
| §3.7.1 | Section | 91 | **Covered, source-corrected.** Repaired base case. |
| Proposition A.6 | Proposition | 301 | **Source issue.** Counterexample at n = 0. |
| Lemma 2.1 | Lemma | 40 | **Covered.** Exact match, not an erratum. |
""")
    return root


class SyntheticExtractorTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = _make_synthetic_repo(pathlib.Path(self._tmp.name))
        self.bib = common.load_bibliography(self.root)
        self.guide = common.load_guide_links(self.root)
        self.doc = common.DocIndex.empty()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_reductions_and_enc_structure(self) -> None:
        res = reductions.extract(self.root, self.doc, self.bib, self.guide)
        pids = {p["id"] for p in res["problems"]}
        self.assertTrue({"SAT", "ThreeSAT", "Clique", "SelfClosingDoor.Reachability"}.issubset(pids))
        self.assertNotIn("Reachability", pids)
        pairs = {(e["from"], e["to"]) for e in res["edges"]}
        self.assertIn(("SAT", "ThreeSAT"), pairs)
        self.assertIn(("ThreeSAT", "Clique"), pairs)
        clique = next(p for p in res["problems"] if p["id"] == "Clique")
        self.assertIn("NP-complete", clique["classes"])
        self.assertTrue(clique["levinHard"])
        self.assertEqual(clique["guide"]["href"], "../guide/NP-Completeness/#np-completeness")
        enc_map = {e["name"]: e for e in res["encodings"]}
        self.assertEqual(set(enc_map), {"encCliqueInstance", "encDeclared", "SelfClosingDoor.encoding"})
        # Balanced nested parentheses preserved intact.
        self.assertEqual(enc_map["encCliqueInstance"]["fields"][0]["enc"], "encList (encPair encNat encNat)")
        self.assertEqual([f["framed"] for f in enc_map["encCliqueInstance"]["fields"]], [True, False])
        # Single-line parameterized `enc_structure` parsed cleanly.
        self.assertEqual([f["name"] for f in enc_map["encDeclared"]["fields"]], ["numVars", "body"])
        scd = next(p for p in res["problems"] if p["id"] == "SelfClosingDoor.Reachability")
        self.assertEqual(scd["encoding"], "SelfClosingDoor.encoding")

    def test_crypto_assumptions_and_baselines(self) -> None:
        res = crypto.extract(self.root, self.doc, self.bib)
        self.assertEqual(res["stats"]["assumptions"], 7)
        self.assertEqual(res["stats"]["sections"], 3)
        self.assertEqual(res["stats"]["standard"], 4)
        self.assertEqual(res["stats"]["novel"], 1)
        self.assertEqual(res["stats"]["vocabulary"], 2)
        self.assertEqual(res["stats"]["locatorUnverified"], 1)
        self.assertEqual(res["stats"]["withNonvacuity"], 1)
        by_id = {a["id"]: a for a in res["assumptions"]}
        self.assertIsNotNone(by_id["PrimeOrderGroupFamily.CDH"]["defLine"])
        self.assertIsNotNone(by_id["PrimeOrderGroupFamily.DDH"]["defLine"])
        # `(Witness : Type)` in PolynomialCommitment must NOT match `Protocols.UC.Computational.Witness`.
        self.assertEqual(by_id["Protocols.UC.Computational.Witness"]["theoremCount"], 0)
        # Modules under `Crypto/Protocols/UC/` must NOT falsely trigger `Protocols.ROMSignature.EUFCMA`.
        self.assertEqual(by_id["Protocols.ROMSignature.EUFCMA"]["theoremCount"], 0)
        self.assertEqual(by_id["SignatureScheme.EUFCMA"]["theoremCount"], 1)
        elg = next(t for t in res["theorems"] if "indcpa_elGamal" in t["short"])
        self.assertIsNotNone(elg["premiseFlag"])
        self.assertTrue(elg["reductionGap"])
        self.assertIn("PrimeOrderGroupFamily.DDH", elg["assumptions"])
        self.assertIn("PrimeOrderGroupFamily.CDH", elg["assumptions"])

    def test_algorithms_models_and_cli(self) -> None:
        res = algorithms.extract(self.root, self.doc, self.bib, self.guide)
        by_id = {e["id"]: e for e in res["entries"]}
        self.assertEqual(by_id["Algorithms/Lean/CDCL"]["model"], "Pure Executable Lean")
        self.assertEqual(by_id["Algorithms/Lean/CDCL"]["cli"]["exe"], "cdcl")
        self.assertIn("Karp1972", res["bib"])
        self.assertEqual(by_id["Algorithms/WordRAM/Dijkstra"]["model"], "Certified Word RAM")

    def test_blueprints_and_errata_support_escaped_titles_and_multibook_formats(self) -> None:
        bp = blueprints.extract_blueprints(self.root)
        self.assertEqual(len(bp["landmarks"]), 1)
        self.assertEqual(bp["landmarks"][0]["issues"], [889])
        self.assertEqual(len(bp["optional"]), 1)
        self.assertEqual(bp["optional"][0]["title"], "MIP* = RE")
        self.assertEqual(bp["stats"]["directions"], 1)

        err = blueprints.extract_errata(self.root, self.doc)
        self.assertEqual(err["stats"]["books"], 3)
        self.assertEqual(err["stats"]["total"], 9)
        self.assertEqual(err["stats"]["corrected"], 4)
        self.assertEqual(err["stats"]["sourceIssue"], 5)
        self.assertEqual(err["stats"]["counterexamples"], 2)
        ids_by_book: dict[str, set[str]] = {}
        for e in err["entries"]:
            ids_by_book.setdefault(e["book"], set()).add(e["id"])
        self.assertEqual(ids_by_book["arora-barak-2007"],
                         {"7.41", "7.35", "8.3", "Proposition 6.5", "Theorem E.7"})
        # Summary scorecard (`Theorem | 10 | ...`) and plain `Covered.` row ignored; 4-col items kept.
        self.assertEqual(ids_by_book["multibook-2026"], {"Thm. 2.12", "§3.7.1", "Proposition A.6"})
        ab = next(b for b in err["books"] if b["id"] == "arora-barak-2007")
        self.assertEqual(ab["trackingIssues"][0], 4771)

    def test_doc_index_resolves_exact_anchors_and_pages_emit_search_index(self) -> None:
        idx_file = self.root / "decl.bmp"
        idx_file.write_text(json.dumps({
            "declarations": {
                "Cslib.Complexity.Clique_npComplete": {
                    "kind": "theorem",
                    "docLink": "./CslibFrontier/Computability/Complexity/Problems/Clique.html#Cslib.Complexity.Clique_npComplete",
                }
            }
        }), encoding="utf-8")
        out_dir = self.root / "out"
        summary = maps_build.build_all(
            repo=self.root, output=out_dir, index_path=idx_file, strict_models=False,
        )
        self.assertEqual(summary["reductions"]["encodings"], 3)
        for slug in pages.PAGES:
            html_file = out_dir / f"{slug}.html"
            self.assertTrue(html_file.is_file(), f"missing {slug}.html")
            txt = html_file.read_text(encoding="utf-8")
            self.assertNotIn("</script></script>", txt)
            m = re.search(r'<script id="data" type="application/json">(.*?)</script>', txt)
            self.assertIsNotNone(m)
            payload = json.loads(m.group(1))
            self.assertTrue(payload["meta"]["hasIndex"])
        red_html = (out_dir / "reductions.html").read_text(encoding="utf-8")
        self.assertIn("#Cslib.Complexity.Clique_npComplete", red_html)
        search = json.loads((out_dir / "search-index.json").read_text(encoding="utf-8"))
        self.assertGreater(len(search), 0)
        for item in search:
            self.assertEqual(set(item), {"title", "kind", "subtitle", "url", "keywords"})
            self.assertTrue(item["url"].startswith("maps/"))
            self.assertNotIn(" ", item["url"], f"raw space in {item['url']}")
            self.assertLessEqual(item["url"].count("#"), 1, f"extra '#' in {item['url']}")

    def test_inferred_reduction_does_not_leak_across_adjacent_theorems(self) -> None:
        ham = self.root / "CslibFrontier/Computability/Complexity/Problems/Ham.lean"
        ham.write_text("""
public theorem DirHamPath_npHard : NPHard encCNF DirHamPath :=
  ThreeSAT_npHard.trans helper1

/-- Adjacent theorem must not leak into `DirHamPath_npHard`'s proof scan. -/
public theorem DirHamCycle_npHard : NPHard encCNF DirHamCycle :=
  ThreeSAT_npHard.trans helper2

public theorem DirHamPath_npComplete : NPComplete encCNF DirHamPath :=
  ⟨mem, DirHamPath_npHard⟩
""", encoding="utf-8")
        res = reductions.extract(self.root, self.doc, self.bib, self.guide)
        pairs = {(e["from"], e["to"]) for e in res["edges"]}
        self.assertIn(("ThreeSAT", "DirHamPath"), pairs)
        self.assertIn(("ThreeSAT", "DirHamCycle"), pairs)
        self.assertNotIn(("DirHamCycle", "DirHamPath"), pairs)
        self.assertNotIn(("DirHamPath", "DirHamCycle"), pairs)

    def test_crypto_premise_baseline_respects_qualified_siblings(self) -> None:
        uc = self.root / "CslibFrontier/Crypto/Protocols/UC/Composition.lean"
        uc.write_text("""
namespace Cslib.Crypto.Protocols.UC
public theorem Realizes.compose_trans : True := trivial
public theorem RealizesWithin.compose_trans : True := trivial
end Cslib.Crypto.Protocols.UC
""", encoding="utf-8")
        bl_path = self.root / "scripts/security_premises_baseline.json"
        bl = json.loads(bl_path.read_text(encoding="utf-8"))
        bl["Cslib.Crypto.Protocols.UC.Realizes.compose_trans"] = {
            "module": "CslibFrontier/Crypto/Protocols/UC/Composition.lean",
            "premises": ["h"],
            "why": "only Realizes is in baseline",
        }
        bl_path.write_text(json.dumps(bl), encoding="utf-8")
        res = crypto.extract(self.root, self.doc, self.bib)
        flagged = [t["short"] for t in res["theorems"] if t["premiseFlag"]]
        self.assertIn("Realizes.compose_trans", flagged)
        self.assertNotIn("RealizesWithin.compose_trans", flagged)
        self.assertEqual(res["stats"]["flaggedTheorems"], len(bl))

    def test_algorithms_submodule_headlines_question_mark_and_lrat_folder(self) -> None:
        ms = self.root / "CslibFrontier/Algorithms/WordRAM/MergeSort.lean"
        ms.write_text("""/-!
# Merge Sort

## Main results

* `Cslib.Algorithms.WordRAM.MergeSort.filterMap_getElem?_eq_mergeSort`: agrees on `xs`.
-/
public theorem filterMap_getElem?_eq_mergeSort : True := trivial
""", encoding="utf-8")
        sub_dir = self.root / "CslibFrontier/Algorithms/WordRAM/SubPkg"
        sub_dir.mkdir(parents=True, exist_ok=True)
        (sub_dir / "Basic.lean").write_text("/-!\n# SubPkg\n-/\npublic def base : Nat := 0\n", encoding="utf-8")
        (sub_dir / "Extra.lean").write_text(
            "/-!\n# Extra\n\n## Main results\n\n* `extra_bound`: proved in Extra.\n-/\n"
            "public theorem extra_bound : True := trivial\n",
            encoding="utf-8",
        )
        cnf_dir = self.root / "CslibFrontier/Logics/Propositional/CNF"
        cnf_dir.mkdir(parents=True, exist_ok=True)
        (cnf_dir / "LRAT.lean").write_text("public theorem lrat_a : True := trivial\n", encoding="utf-8")
        (cnf_dir / "LRATFile.lean").write_text("public theorem lrat_b : True := trivial\n", encoding="utf-8")
        pb_dir = self.root / "CslibFrontier/Logics/Propositional/PseudoBoolean"
        pb_dir.mkdir(parents=True, exist_ok=True)
        (pb_dir / "Basic.lean").write_text("public theorem pb_ok : True := trivial\n", encoding="utf-8")

        res = algorithms.extract(self.root, self.doc, self.bib, self.guide)
        by_id = {e["id"]: e for e in res["entries"]}
        self.assertEqual(by_id["Algorithms/WordRAM/MergeSort"]["headlines"][0]["short"],
                         "filterMap_getElem?_eq_mergeSort")
        sub_hl = by_id["Algorithms/WordRAM/SubPkg"]["headlines"][0]
        self.assertEqual(sub_hl["module"], "CslibFrontier/Algorithms/WordRAM/SubPkg/Extra.lean")
        self.assertEqual(sub_hl["line"], 8)
        self.assertEqual(by_id["Logics/Propositional/CNF/LRAT"]["folder"],
                         "CslibFrontier/Logics/Propositional/CNF")
        self.assertEqual(by_id["Logics/Propositional/PseudoBoolean"]["name"],
                         "VeriPB Pseudo-Boolean")

    def test_errata_strict_doc_index_skips_mathlib_and_test_fallbacks(self) -> None:
        idx_file = self.root / "err_idx.bmp"
        idx_file.write_text(json.dumps({
            "declarations": {
                "Cslib.RotationMap.chernoff_le": {
                    "kind": "theorem",
                    "docLink": "./CslibFrontier/Foundations/Chernoff.html#Cslib.RotationMap.chernoff_le",
                }
            }
        }), encoding="utf-8")
        loaded = common.DocIndex.load(idx_file)
        md = (
            "| Item | Page | Disposition |\n|---|---|---|\n"
            "| 17.2 | 10 | **Source issue.** Mathlib `geometric_hahn_banach_open` and "
            "`Cslib.RotationMap.chernoff_le` in [Chernoff.lean](../CslibFrontier/Foundations/Chernoff.lean) "
            "with test `fourierCoeff_nae` in [Test.lean](../CslibFrontierTests/Test.lean). |\n"
        )
        _, rows = blueprints.parse_errata_file("results/t.md", "t", md, loaded)
        hrefs = {t["name"]: t["apiHref"] for t in rows[0]["theorems"]}
        self.assertEqual(hrefs["geometric_hahn_banach_open"], "")
        self.assertEqual(hrefs["fourierCoeff_nae"], "")
        self.assertTrue(hrefs["Cslib.RotationMap.chernoff_le"].endswith("#Cslib.RotationMap.chernoff_le"))


class LiveRepositoryTests(unittest.TestCase):
    """Fast checks against the actual `cslib-frontier` checkout."""

    def test_models_and_bridges_all_exist_in_repository(self) -> None:
        if not (REPO / "CslibFrontier").is_dir():
            self.skipTest("CslibFrontier/ not present")
        res = models.extract(REPO, common.DocIndex.empty(), common.load_guide_links(REPO), strict=True)
        self.assertEqual(len(res["models"]), len(models.MODEL_SPECS))
        self.assertEqual(len(res["bridges"]), len(models.BRIDGE_SPECS))
        for m in res["models"]:
            self.assertGreater(m["modules"], 0, f"model {m['id']} has 0 modules")
        for b in res["bridges"]:
            self.assertIsNotNone(b["line"])
            self.assertGreater(b["line"], 0)

    def test_assumptions_inventory_parses_all_sections_and_rows(self) -> None:
        inv = REPO / crypto.ASSUMPTIONS_REL
        if not inv.is_file():
            self.skipTest("assumptions.md not present")
        bib = common.load_bibliography(REPO)
        rows, secs = crypto.parse_assumptions_md(inv.read_text(encoding="utf-8"), bib)
        self.assertGreaterEqual(len(secs), 11)
        self.assertGreaterEqual(len(rows), 180)
        statuses = {r["status"] for r in rows}
        self.assertEqual(statuses, {"standard", "novel", "vocabulary"})

    def test_blueprint_subtrees_and_errata_parse_live_files(self) -> None:
        if not (REPO / "ROADMAP.md").is_file():
            self.skipTest("ROADMAP.md not present")
        # Every configured subtree path in `blueprints.py` must exist in the checkout.
        configured = [
            *(r for rels in blueprints.LANDMARK_SUBTREES.values() for r in rels),
            *(r for _, prim, rels, _ in blueprints.RECENT_LANDED_SHOWCASE for r in [prim, *rels]),
            *(r for rels in blueprints.AREA_SUBTREES.values() for r in rels),
        ]
        for rel in configured:
            self.assertTrue((REPO / rel).exists(), f"missing blueprint path: {rel}")

        bp = blueprints.extract_blueprints(REPO)
        self.assertGreaterEqual(bp["stats"]["landmarks"], 7)
        self.assertGreaterEqual(bp["stats"]["optional"], 4)
        self.assertGreaterEqual(bp["stats"]["programs"], 10)
        self.assertGreaterEqual(bp["stats"]["directions"], 200)

        err = blueprints.extract_errata(REPO, common.DocIndex.empty())
        self.assertGreaterEqual(err["stats"]["books"], 4)
        g_ids = {e["id"] for e in err["entries"] if e["book"] == "goldreich-2007"}
        self.assertTrue(
            {"Proposition 6.5", "Theorem 7.18", "Proposition 10.6", "Theorem 10.8",
             "Theorem 10.9", "Theorem E.7"}.issubset(g_ids),
            f"missing prefixed goldreich rows: {g_ids}",
        )
        ab_ids = {e["id"] for e in err["entries"] if e["book"] == "arora-barak-2007"}
        self.assertIn("8.3", ab_ids)

    def test_live_reductions_and_crypto_baseline_regressions(self) -> None:
        if not (REPO / "CslibFrontier").is_dir():
            self.skipTest("CslibFrontier/ not present")
        bib = common.load_bibliography(REPO)
        red = reductions.extract(REPO, common.DocIndex.empty(), bib, {})
        inferred_pairs = {(e["from"], e["to"]) for e in red["edges"] if not e["explicit"]}
        for bogus in (
            ("DirHamCycle", "DirHamPath"),
            ("DirHamPath", "DirHamCycle"),
            ("DirHamCycle", "HamPath"),
            ("HamCycle", "HamPath"),
            ("PlanarThreeSATThree", "DrawnPlanarThreeSATThree"),
            ("SharpThresholdInfluence", "GapSharpThresholdInfluence"),
        ):
            self.assertNotIn(bogus, inferred_pairs)

        cry = crypto.extract(REPO, common.DocIndex.empty(), bib)
        self.assertEqual(cry["stats"]["flaggedTheorems"], cry["baselines"]["premisesTotal"])


if __name__ == "__main__":
    unittest.main()
