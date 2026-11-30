"""Unit tests for tools/class_inclusions/build.py."""

from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import build as ci  # noqa: E402


def theorem(module: str, name: str) -> dict:
    return {"kind": "theorem", "docLink": f"./CslibFrontier/{module}.html#{name}"}


def _base_extra_index() -> dict:
    names = ["P_subset_NP", "NC_subset_AC", "NC_mono", "AC_subset_NC_succ",
             "NC_subset_PPoly", "AC_subset_PPoly"]
    return {"declarations": {f"Cslib.{n}": theorem("M", f"Cslib.{n}") for n in names}}


class CloseTests(unittest.TestCase):
    def test_chains_inclusions(self) -> None:
        sub, non = ci.close(["A", "B", "C"], [("A", "subset", "B"), ("B", "subset", "C")],
                            complements=False)
        self.assertIn(("A", "C"), sub)
        self.assertNotIn(("C", "A"), sub)
        self.assertEqual(non, set())

    def test_equality_gives_both_directions(self) -> None:
        sub, _ = ci.close(["A", "B"], [("A", "eq", "B")], complements=False)
        self.assertIn(("A", "B"), sub)
        self.assertIn(("B", "A"), sub)

    def test_non_inclusion_propagates_outward(self) -> None:
        # Z ⊄ Y with Z ⊆ A and B ⊆ Y gives A ⊄ B.
        facts = [("Z", "subset", "A"), ("B", "subset", "Y"), ("Z", "not_subset", "Y")]
        _, non = ci.close(["A", "B", "Y", "Z"], facts, complements=False)
        self.assertIn(("A", "B"), non)
        self.assertIn(("Z", "Y"), non)
        self.assertNotIn(("B", "A"), non)

    def test_strict_inclusion_refutes_reverse(self) -> None:
        sub, non = ci.close(["A", "B"], [("A", "ssubset", "B")], complements=False)
        self.assertIn(("A", "B"), sub)
        self.assertIn(("B", "A"), non)

    def test_complements(self) -> None:
        # NP ⊆ P would give coNP ⊆ P, since P is closed under complement.
        sub, _ = ci.close(["P", "NP", "coNP"], [("NP", "subset", "P")], complements=True)
        self.assertIn(("coNP", "P"), sub)
        sub, _ = ci.close(["P", "NP", "coNP"], [("NP", "subset", "P")], complements=False)
        self.assertNotIn(("coNP", "P"), sub)

    def test_witness_chains_are_contiguous_and_sound(self) -> None:
        facts = [
            ("L", "subset", "NL", "L_subset_NL"),
            ("NL", "subset", "P", "NL_subset_P"),
            ("P", "ssubset", "EXP", "P_ssubset_EXP"),
            ("EXP", "subset", "NEXP", "EXP_subset_NEXP"),
        ]
        sub_w, non_w = ci.close_with_witnesses(["L", "NL", "P", "EXP", "NEXP"], facts, False)
        chain = sub_w[("L", "NEXP")]
        self.assertEqual([s["lhs"] for s in chain], ["L", "NL", "P", "EXP"])
        self.assertEqual([s["rhs"] for s in chain], ["NL", "P", "EXP", "NEXP"])
        # NEXP ⊄ L is witnessed by EXP ⊄ P (reverse of P ⊊ EXP) with EXP ⊆ NEXP and L ⊆ P.
        wit = non_w[("NEXP", "L")]
        self.assertEqual((wit["z"], wit["y"]), ("EXP", "P"))
        self.assertEqual(wit["base"]["ref"], "P_ssubset_EXP")
        self.assertEqual([s["rhs"] for s in wit["left"]], ["NEXP"])
        self.assertEqual([s["lhs"] for s in wit["right"]], ["L", "NL"])

    def test_hasse_reduction_merges_equivalences_and_drops_transitive_edges(self) -> None:
        facts = [("L", "eq", "SL", "SL_eq_L"), ("L", "subset", "P", "L_subset_P"),
                 ("P", "ssubset", "EXP", "P_ssubset_EXP"), ("L", "subset", "EXP", "L_subset_EXP")]
        sub_w, non_w = ci.close_with_witnesses(["L", "SL", "P", "EXP"], facts, False)
        h = ci.hasse_reduction(["L", "SL", "P", "EXP"], sub_w, non_w, sub_w, non_w)
        self.assertEqual([c["members"] for c in h["clusters"]], [["L", "SL"], ["P"], ["EXP"]])
        self.assertEqual([(e["from"], e["to"]) for e in h["edges"]], [("L", "P"), ("P", "EXP")])
        self.assertEqual(h["separations"], [{"low": "P", "high": "EXP"}])


class LiteratureTests(unittest.TestCase):
    def test_literature_layer_is_consistent(self) -> None:
        for _, grid in ci.GRIDS:
            literature = [f for f in ci.LITERATURE if f[0] in grid and f[2] in grid]
            known, false = ci.close(list(grid), literature, complements=grid is ci.UNIFORM)
            self.assertEqual(known & false, set())

    def test_key_uniform_relations_and_open_problems(self) -> None:
        # NISZK = coNISZK is open (GSV99 Thm. 1.3; Bouland et al. 2017) and must not be assumed.
        self.assertNotIn("NISZK", ci.CO_CLOSED)
        lit = [f for f in ci.LITERATURE if f[0] in ci.UNIFORM and f[2] in ci.UNIFORM]
        known, false = ci.close(list(ci.UNIFORM), lit, complements=True)
        # Confirmed inclusions and equalities (including NIPZK ⊆ coSBP ⊆ PP = PostBQP).
        for pair in [
            ("NP", "EXPSPACE"), ("SL", "L"), ("L", "SL"), ("RL", "BPL"), ("RL", "NL"),
            ("BPL", "P"), ("NP", "PCP[log,1]"), ("PCP[log,1]", "NP"), ("PCP[log,1]", "Π₂ᵖ"),
            ("NIPZK", "PP"), ("NIPZK", "PostBQP"),
            ("NISZK", "AM"), ("NISZK", "Σ₂ᵖ"), ("NISZK", "Π₂ᵖ"), ("MA", "Σ₂ᵖ"), ("AM", "Π₂ᵖ"),
            ("UP", "⊕P"), ("⊕P", "P^#P"), ("PP", "PostBQP"), ("PostBQP", "PP"),
            ("NEXP", "MIP"), ("MIP", "NEXP"),
        ]:
            self.assertIn(pair, known, f"expected {pair} in known")
        # Confirmed non-inclusions.
        for pair in [
            ("EXPSPACE", "coNP"), ("PSPACE", "BPL"), ("PSPACE", "SL"),
            ("MIP", "PCP[log,1]"), ("MIP", "coNP"), ("NEXP", "UP"),
        ]:
            self.assertIn(pair, false, f"expected {pair} in false")
        # Famous open problems must remain undecided (including NISZK ⊆ PP and NISZK ⊆ PostBQP).
        for pair in [
            ("EXPSPACE", "EXP"), ("EXPSPACE", "NEXP"), ("EXPSPACE", "MIP"),
            ("NP", "P"), ("BPP", "P"), ("BPL", "NL"), ("NL", "BPL"),
            ("AM", "Σ₂ᵖ"), ("BQP", "PH"), ("PH", "BQP"), ("⊕P", "PP"), ("PP", "⊕P"),
            ("NEXP", "BPP"), ("NEXP", "⊕P"), ("NISZK", "PP"), ("NISZK", "PostBQP"),
            ("NISZK", "NIPZK"), ("ZPP", "⊕P"),
        ]:
            self.assertNotIn(pair, known | false, f"expected {pair} to stay open")

    def test_algebraic_and_circuit_separations(self) -> None:
        alg_lit = [f for f in ci.LITERATURE if f[0] in ci.ALGEBRAIC and f[2] in ci.ALGEBRAIC]
        known, false = ci.close(list(ci.ALGEBRAIC), alg_lit, complements=False)
        self.assertIn(("VP", "VNP"), known)
        self.assertIn(("VP", "VP̄"), known)
        self.assertIn(("VNP", "VP"), false)
        # Border collapse and GCT remain open.
        for pair in [("VP̄", "VP"), ("VNP", "VP̄"), ("VP̄", "VNP")]:
            self.assertNotIn(pair, known | false)

        cir_lit = [f for f in ci.LITERATURE if f[0] in ci.CIRCUIT and f[2] in ci.CIRCUIT]
        ck, cf = ci.close(list(ci.CIRCUIT), cir_lit, complements=False)
        self.assertIn(("AC⁰[2]", "AC⁰"), cf)
        self.assertIn(("ACC⁰", "AC⁰[2]"), cf)
        self.assertNotIn(("P/poly", "ACC⁰"), ck | cf)

    def test_complement_pairs_are_symmetric(self) -> None:
        for a, b in ci.COMPLEMENT.items():
            self.assertEqual(ci.COMPLEMENT[b], a)
            self.assertNotIn(a, ci.CO_CLOSED)

    def test_curated_declarations_exist_in_repository_source(self) -> None:
        lib = REPO / "CslibFrontier"
        if not lib.is_dir():
            self.skipTest("CslibFrontier/ not present")
        # Gather every short declaration token declared across complexity, circuit, and WordRAM files.
        roots = [lib / "Computability" / "Complexity", lib / "Computability" / "Circuit",
                 lib / "Computability" / "PCP"]
        import re
        decl_re = re.compile(r"\b(def|abbrev|theorem)\s+([A-Za-z0-9_']+)\b")
        defs: set[str] = set()
        thms: set[str] = set()
        for r in roots:
            for p in r.rglob("*.lean"):
                for kind, tok in decl_re.findall(p.read_text(encoding="utf-8")):
                    (thms if kind == "theorem" else defs).add(tok)
        for cls, (_, full_decl, _) in ci.CLASS_META.items():
            short = full_decl.rsplit(".", 1)[-1]
            self.assertIn(short, defs, f"missing class definition {full_decl} for {cls}")
        for _, _, full_decl, _, _ in ci.FRONTIER_HIGHLIGHTS:
            short = full_decl.rsplit(".", 1)[-1]
            self.assertIn(short, thms, f"missing frontier highlight theorem {full_decl}")


class IndexTests(unittest.TestCase):
    def test_reads_local_theorems_and_ignores_predicate_dot_helpers(self) -> None:
        index = {"declarations": {
            "Cslib.Complexity.P_subset_NP": theorem("Classes/NP", "Cslib.Complexity.P_subset_NP"),
            "Cslib.Circuits.Arithmetic.VP_ssubset_VNP":
                theorem("Circuit/Arithmetic/Separation/AllFields",
                        "Cslib.Circuits.Arithmetic.VP_ssubset_VNP"),
            "Cslib.Circuits.Arithmetic.IsVNPComplete.VNP_subset_VP":
                theorem("Circuit/Arithmetic/VNP",
                        "Cslib.Circuits.Arithmetic.IsVNPComplete.VNP_subset_VP"),
            "Cslib.Complexity.NP_def": {"kind": "def", "docLink": "./CslibFrontier/X.html#d"},
            "Mathlib.Foo.P_subset_NP": {"kind": "theorem", "docLink": "./Mathlib/Foo.html#x"},
        }}
        loaded = ci.load_theorems(index)
        self.assertEqual(loaded["P_subset_NP"], (
            "Cslib.Complexity.P_subset_NP",
            "../CslibFrontier/Classes/NP.html#Cslib.Complexity.P_subset_NP"))
        self.assertIn("VP_ssubset_VNP", loaded)
        self.assertNotIn("VNP_subset_VP", loaded)

    def test_render_links_direct_marks_and_rejects_contradictions(self) -> None:
        index = _base_extra_index()
        index["declarations"]["Cslib.Circuits.Arithmetic.VP_ssubset_VNP"] = theorem(
            "AllFields", "Cslib.Circuits.Arithmetic.VP_ssubset_VNP"
        )
        page = ci.render(index)
        self.assertIn('href="../CslibFrontier/M.html#Cslib.P_subset_NP"', page)
        self.assertIn('href="../CslibFrontier/AllFields.html#Cslib.Circuits.Arithmetic.VP_ssubset_VNP"', page)
        self.assertIn('class="known"', page)
        self.assertIn('id="zoo-data"', page)
        # The library cannot prove what the literature layer calls open.
        index["declarations"]["Cslib.NP_subset_P"] = theorem("M", "Cslib.NP_subset_P")
        with self.assertRaisesRegex(ValueError, "NP vs P"):
            ci.render(index)

    def test_missing_extra_theorem_is_reported(self) -> None:
        with self.assertRaisesRegex(ValueError, "NC_subset_AC"):
            ci.render({"declarations": {}})

    def test_cli_writes_page_script_and_search_index(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            t = pathlib.Path(tmp)
            idx_path = t / "declaration-data.bmp"
            out_dir = t / "out"
            idx_path.write_text(json.dumps(_base_extra_index()), encoding="utf-8")
            rc = ci.main(["--index", str(idx_path), "--output", str(out_dir)])
            self.assertEqual(rc, 0)
            self.assertTrue((out_dir / "index.html").is_file())
            self.assertTrue((out_dir / "zoo.js").is_file())
            entries = json.loads((out_dir / "search-index.json").read_text(encoding="utf-8"))
            self.assertGreaterEqual(len(entries), len(ci.UNIFORM) + len(ci.CIRCUIT))
            for e in entries:
                self.assertEqual(set(e), {"title", "kind", "subtitle", "url", "keywords"})
                self.assertTrue(e["url"].startswith("class-inclusions/index.html#"))
                self.assertEqual(e["url"].count("#"), 1, f"unescaped '#' in {e['url']}")
                self.assertNotIn(" ", e["url"], f"unescaped space in {e['url']}")
            psharp = next(e for e in entries if e["title"].startswith("P^#P "))
            self.assertIn("cls=P%5E%23P", psharp["url"])


if __name__ == "__main__":
    unittest.main()
