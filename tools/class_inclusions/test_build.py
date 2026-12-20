"""Unit tests for tools/class_inclusions/build.py."""

from __future__ import annotations

import contextlib
import io
import gzip
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))
import build as ci  # noqa: E402
import verify_edges as ve  # noqa: E402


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
    def test_layer_ranks_go_upward_and_align_complements(self) -> None:
        for tab_id, title, grid, intro in ci.GRID_SPECS:
            nodes = list(grid)
            literature = [f for f in ci.LITERATURE if f[0] in grid and f[2] in grid]
            known, false = ci.close_with_witnesses(nodes, literature,
                                                   complements=tab_id in ci.COMPLEMENT_TABS)
            h = ci.hasse_reduction(nodes, {}, {}, known, false)
            rank = {c["id"]: c["rank"] for c in h["clusters"]}
            of = {m: c["id"] for c in h["clusters"] for m in c["members"]}
            for e in h["edges"]:
                self.assertLess(rank[e["from"]], rank[e["to"]], f"{tab_id}: {e}")
            for a, b in ci.COMPLEMENT.items():
                if a in grid and b in grid:
                    self.assertEqual(rank[of[a]], rank[of[b]], f"{tab_id}: {a}/{b}")

    def test_literature_layer_is_consistent(self) -> None:
        for tab_id, _, grid, _ in ci.GRID_SPECS:
            literature = [f for f in ci.LITERATURE if f[0] in grid and f[2] in grid]
            known, false = ci.close(list(grid), literature, complements=tab_id in ci.COMPLEMENT_TABS)
            self.assertEqual(known & false, set())

    def test_key_uniform_relations_and_open_problems(self) -> None:
        # NISZK = coNISZK is open (GSV99 Thm. 1.3; Bouland et al. 2017) and must not be assumed.
        self.assertNotIn("NISZK", ci.CO_CLOSED)
        lit = [f for f in ci.LITERATURE if f[0] in ci.UNIFORM and f[2] in ci.UNIFORM]
        known, false = ci.close(list(ci.UNIFORM), lit, complements=True)
        # Confirmed inclusions and equalities (including NIPZK ⊆ coSBP ⊆ PP = PostBQP).
        for pair in [
            ("NP", "EXPSPACE"), ("SL", "L"), ("L", "SL"), ("RL", "BPL"), ("RL", "NL"),
            ("BPL", "P"), ("BPL", "L"), ("RL", "L"), ("BPL", "NL"), ("NP", "PCP[log,1]"), ("PCP[log,1]", "NP"), ("PCP[log,1]", "Π₂ᵖ"),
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
            ("NP", "P"), ("BPP", "P"), ("NL", "BPL"), ("NL", "L"),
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
                 lib / "Computability" / "PCP", lib / "Logics"]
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


    def test_full_name_references_exist_in_repository_source(self) -> None:
        # Optional EXTRA / COMPOUND_EXTRA / CAPTURES references would silently vanish if renamed, so
        # each must be the exact full name of a theorem (`--strict-references` re-checks the
        # doc-gen4 index on deploy).
        lib = REPO / "CslibFrontier"
        if not lib.is_dir():
            self.skipTest("CslibFrontier/ not present")
        names: set[str] = set()
        for path in lib.rglob("*.lean"):
            names |= lean_theorem_full_names(path.read_text(encoding="utf-8"))
        self.assertGreater(len(ci.full_name_references()), 30)
        for full in ci.full_name_references():
            self.assertIn(full, names, f"{full} is not a theorem declared in CslibFrontier/")
        # A real short name under a wrong namespace must not pass.
        self.assertIn("Cslib.Logic.FO.Ordered.Definable.dtcDefinable", names)
        self.assertNotIn("Cslib.Complexity.Definable.dtcDefinable", names)

    def test_lean_theorem_full_names_tracks_namespaces_and_sections(self) -> None:
        src = """namespace Cslib.A
noncomputable section Foo
mutual
theorem x : True := trivial
end
end Foo
@[expose] public section Exposed
public theorem pub_t : True := trivial
end Exposed
namespace B
@[simp] protected theorem y : True := trivial
theorem C.z : True := trivial
end B
private theorem hidden : True := trivial
theorem _root_.top : True := trivial
end Cslib.A
lemma w : True := trivial
"""
        self.assertEqual(lean_theorem_full_names(src),
                         {"Cslib.A.x", "Cslib.A.pub_t", "Cslib.A.B.y", "Cslib.A.B.C.z", "top", "w"})


def lean_theorem_full_names(text: str) -> set[str]:
    """Fully qualified names of the public theorems and lemmas declared in Lean source `text`."""
    return set(ve.parse_public_theorems("<memory>", text))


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

    def test_library_facts_escapes_relations_and_stays_linear(self) -> None:
        base_thms = ci.load_theorems(_base_extra_index())
        thms = {
            **base_thms,
            "PCP_log_subset_NP": ("Cslib.PCP_log_subset_NP", "../CslibFrontier/M.html#x"),
            "P_not_subset_NP": ("Cslib.P_not_subset_NP", "../CslibFrontier/M.html#y"),
            "_subset_NP": ("Cslib._subset_NP", "../CslibFrontier/M.html#z1"),
            "P_subset_": ("Cslib.P_subset_", "../CslibFrontier/M.html#z2"),
        }
        facts = ci.library_facts(ci.UNIFORM, thms)
        self.assertIn(("PCP[log,1]", "subset", "NP", "PCP_log_subset_NP"), facts)
        self.assertIn(("P", "not_subset", "NP", "P_not_subset_NP"), facts)
        self.assertFalse(any(f[3] in ("_subset_NP", "P_subset_") for f in facts))

        # Metacharacters in RELATIONS must be matched literally (via re.escape), not as regex wildcards.
        with mock.patch.object(ci, "RELATIONS", ("a.b",)):
            grid = {"A": "A", "B": "B"}
            escaped_facts = ci.library_facts(
                grid,
                {
                    "A_a.b_B": ("Cslib.A_a.b_B", "../CslibFrontier/M.html#1"),
                    "A_axb_B": ("Cslib.A_axb_B", "../CslibFrontier/M.html#2"),
                },
            )
        self.assertEqual(escaped_facts, [("A", "a.b", "B", "A_a.b_B")])

        # Long multi-underscore names stay strictly linear.
        adversarial = "a_" * 8192 + "b"
        t0 = time.perf_counter()
        ci.library_facts(ci.UNIFORM, {**base_thms, adversarial: ("Cslib." + adversarial, "../CslibFrontier/M.html#a")})
        self.assertLess((time.perf_counter() - t0) * 1000.0, 150.0)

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
        # Never place a `<nav>` inside `<main>` (doc-gen4 `style.css` captures bare `nav` as fixed
        # viewport-tall overlay), link standalone API docs to `../api.html`, hide crossnav under
        # the shared shell, reserve sidebar space on desktop, and isolate sticky matrix headers.
        main_body = page.split("<main ", 1)[1].split("</main>", 1)[0]
        self.assertNotIn("<nav", main_body)
        self.assertIn('<div class="zoo-crossnav" role="navigation"', main_body)
        self.assertIn('href="../api.html">API docs</a>', main_body)
        self.assertIn('html[data-csf-surface="docgen"] .zoo-crossnav{display:none}', page)
        self.assertIn("@media screen and (min-width:1001px){", page)
        self.assertIn("body>nav.nav{left:1ex;width:var(--zoo-nav-w);max-width:none}", page)
        self.assertIn("main.class-inclusions{margin-left:calc(var(--zoo-nav-w) + 2em);", page)
        self.assertIn(".grid-scroll{position:relative;z-index:0;isolation:isolate;", page)
        self.assertIn(".grid tbody th{position:sticky;left:0;z-index:1;", page)
        self.assertIn(".grid thead th{position:sticky;top:0;z-index:2}", page)
        self.assertIn(".grid thead th:first-child{left:0;z-index:3;", page)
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
            idx_path.write_bytes(gzip.compress(json.dumps(_base_extra_index()).encode("utf-8")))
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

    def test_cli_strict_references_rejects_missing_or_unusable_full_names(self) -> None:
        name = "Cslib.Logic.FO.Ordered.Definable.dtcDefinable"
        complete = _base_extra_index()
        for ref in ci.full_name_references():
            complete["declarations"][ref] = theorem("Complexity/Refs", ref)
        wrong_kind = json.loads(json.dumps(complete))
        wrong_kind["declarations"][name]["kind"] = "def"
        nonlocal_link = json.loads(json.dumps(complete))
        nonlocal_link["declarations"][name]["docLink"] = "./Mathlib/Foo.html#x"
        missing = json.loads(json.dumps(complete))
        del missing["declarations"][name]
        for label, index, rc_expected in [("complete", complete, 0), ("missing", missing, 1),
                                          ("def", wrong_kind, 1), ("nonlocal", nonlocal_link, 1)]:
            with self.subTest(label), tempfile.TemporaryDirectory() as tmp:
                t = pathlib.Path(tmp)
                idx_path = t / "declaration-data.bmp"
                idx_path.write_text(json.dumps(index), encoding="utf-8")
                err = io.StringIO()
                with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                    rc = ci.main(["--strict-references", "--index", str(idx_path), "--output", str(t / "o")])
                self.assertEqual(rc, rc_expected, err.getvalue())
                if rc_expected:
                    self.assertIn(name, err.getvalue())

    def test_inspector_navigation_follows_the_url(self) -> None:
        node = shutil.which("node")
        if not node:
            self.skipTest("node is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            page = pathlib.Path(tmp) / "index.html"
            page.write_text(ci.render(_base_extra_index()), encoding="utf-8")

            def run(steps: list[dict]) -> list[dict]:
                proc = subprocess.run([node, str(HERE / "dom_harness.js"), str(page), str(HERE / "zoo.js")],
                                      input=json.dumps(steps), capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                return json.loads(proc.stdout)

            fresh = lambda h: run([{"load": h}])[0]  # noqa: E731
            pinned, cleared, cell_only, clicked, closed, other_tab, back, search = run([
                {"load": "#tab=uniform&cls=NP&cell=PP%3ANP"},
                {"hash": "#tab=uniform"},
                {"hash": "#tab=uniform&cell=PP%3ANP"},
                {"click": 'g.h-node[data-primary="QMA"]'},
                {"key": "Escape"},
                {"hash": "#tab=circuit"},
                {"hash": "#tab=uniform"},
                {"q": "QMA"},
            ])
            self.assertEqual((pinned["select"], pinned["selectedCells"], pinned["drawerOpen"]), ("NP", ["PP:NP"], True))
            # Clearing the selection in the URL clears drawer, dropdown and lists alike.
            self.assertEqual((cleared["select"], cleared["lists"], cleared["drawerOpen"]), ("", 0, False))
            self.assertEqual(len(cleared["picker"]), len(ci.UNIFORM))
            # Navigating to a URL behaves exactly like loading it.
            self.assertEqual(cell_only, fresh("#tab=uniform&cell=PP%3ANP"))
            self.assertEqual(cell_only["select"], "PP")
            self.assertEqual(clicked["hash"], "#tab=uniform&cls=QMA")
            # Closing the drawer keeps the lists, and the URL says so.
            self.assertEqual((closed["hash"], closed["select"], closed["drawerOpen"]), ("#tab=uniform&insp=QMA", "QMA", False))
            self.assertEqual(closed, fresh(closed["hash"]))
            self.assertEqual((other_tab["select"], back["select"], back["lists"]), ("", "", 0))
            # Search on a fresh tab narrows the class picker and fades the diagram.
            self.assertIn("QMA", search["picker"])
            self.assertLess(len(search["picker"]), 5)
            self.assertGreater(search["faded"], 20)

    def test_uniform_separation_paths_clear_unrelated_nodes(self) -> None:
        js_bin = shutil.which("node") or shutil.which("gjs")
        if not js_bin:
            self.skipTest("neither node nor gjs is installed")
        index = _base_extra_index()
        for name in (
            "L_ssubset_PSPACE",
            "NL_ssubset_PSPACE",
            "P_ssubset_EXP",
            "NP_ssubset_NEXP",
            "PSPACE_ssubset_EXPSPACE",
        ):
            index["declarations"][f"Cslib.{name}"] = theorem("M", f"Cslib.{name}")
        page = ci.render(index)
        m = re.search(r'<script id="zoo-data" type="application/json">(.*?)</script>', page, re.S)
        self.assertIsNotNone(m)
        payload = m.group(1)
        zoo_js = (HERE / "zoo.js").read_text(encoding="utf-8")
        driver = (
            "const PAYLOAD = " + json.dumps(payload) + ";\n"
            "const hosts = {};\n"
            "const mkEl = (id) => ({ id, innerHTML: '', hidden: false, value: '', dataset: {},\n"
            "  classList: { add(){}, remove(){}, toggle(){} },\n"
            "  setAttribute(){}, addEventListener(){}, querySelector(){ return null; },\n"
            "  querySelectorAll(){ return []; } });\n"
            "const location = { hash: '', pathname: '/', search: '' };\n"
            "const history = { replaceState(){} };\n"
            "const window = { addEventListener(){} };\n"
            "const document = {\n"
            "  getElementById(id) {\n"
            "    if (id === 'zoo-data') return { textContent: PAYLOAD };\n"
            "    if (id.startsWith('hasse-')) return (hosts[id] = hosts[id] || mkEl(id));\n"
            "    return mkEl(id);\n"
            "  },\n"
            "  querySelector() { return null; },\n"
            "  querySelectorAll() { return []; },\n"
            "  addEventListener() {},\n"
            "};\n"
            + zoo_js + "\n"
            "const out = hosts['hasse-uniform'].innerHTML;\n"
            "if (typeof process !== 'undefined') process.stdout.write(out);\n"
            "else print(out);\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            script = pathlib.Path(tmp) / "run_zoo.js"
            script.write_text(driver, encoding="utf-8")
            proc = subprocess.run([js_bin, str(script)], capture_output=True, text=True, check=True)
        svg = proc.stdout
        vb = re.search(r'viewBox="0 0 ([0-9.]+) ([0-9.]+)"', svg)
        self.assertIsNotNone(vb)
        vb_w, vb_h = float(vb.group(1)), float(vb.group(2))

        boxes: dict[str, tuple[float, float, float, float]] = {}
        for gm in re.finditer(
            r'<g class="h-node"[^>]*data-cluster="([^"]+)"[^>]*>.*?<rect x="([^"]+)" y="([^"]+)" width="([^"]+)" height="([^"]+)"',
            svg,
        ):
            cid, rx, ry, rw, rh = gm.group(1), float(gm.group(2)), float(gm.group(3)), float(gm.group(4)), float(gm.group(5))
            boxes[cid] = (rx, ry, rx + rw, ry + rh)
        self.assertGreater(len(boxes), 20)

        def sample_path(d: str) -> list[tuple[float, float]]:
            tokens = re.findall(r'[MLQC]|-?\d+(?:\.\d+)?', d)
            pts: list[tuple[float, float]] = []
            i = 0
            cx = cy = 0.0
            while i < len(tokens):
                cmd = tokens[i]
                i += 1
                if cmd == "M":
                    cx, cy = float(tokens[i]), float(tokens[i + 1])
                    i += 2
                    pts.append((cx, cy))
                elif cmd == "L":
                    nx, ny = float(tokens[i]), float(tokens[i + 1])
                    i += 2
                    steps = max(4, int(max(abs(nx - cx), abs(ny - cy)) / 2))
                    for s in range(1, steps + 1):
                        t = s / steps
                        pts.append((cx + (nx - cx) * t, cy + (ny - cy) * t))
                    cx, cy = nx, ny
                elif cmd == "Q":
                    qx, qy, nx, ny = map(float, tokens[i:i + 4])
                    i += 4
                    for s in range(1, 25):
                        t = s / 24
                        mt = 1 - t
                        pts.append((mt * mt * cx + 2 * mt * t * qx + t * t * nx,
                                    mt * mt * cy + 2 * mt * t * qy + t * t * ny))
                    cx, cy = nx, ny
                elif cmd == "C":
                    x1, y1, x2, y2, nx, ny = map(float, tokens[i:i + 6])
                    i += 6
                    for s in range(1, 65):
                        t = s / 64
                        mt = 1 - t
                        pts.append((
                            mt**3 * cx + 3 * mt**2 * t * x1 + 3 * mt * t**2 * x2 + t**3 * nx,
                            mt**3 * cy + 3 * mt**2 * t * y1 + 3 * mt * t**2 * y2 + t**3 * ny,
                        ))
                    cx, cy = nx, ny
                else:
                    raise AssertionError(f"Unexpected SVG path command {cmd!r} in {d!r}")
            return pts

        seps = list(re.finditer(
            r'<path class="h-edge h-sep"[^>]*data-u="([^"]+)" data-v="([^"]+)" d="([^"]+)"',
            svg,
        ))
        self.assertGreaterEqual(len(seps), 4)
        for sm in seps:
            u, v, d = sm.group(1), sm.group(2), sm.group(3)
            for px, py in sample_path(d):
                self.assertTrue(0 <= px <= vb_w and 0 <= py <= vb_h,
                                f"{u} ⊊ {v} point ({px:.1f},{py:.1f}) outside viewBox {vb_w}x{vb_h}")
                for cid, (x0, y0, x1, y1) in boxes.items():
                    if cid in (u, v):
                        continue
                    self.assertFalse(
                        x0 - 1.0 <= px <= x1 + 1.0 and y0 - 1.0 <= py <= y1 + 1.0,
                        f"separation {u} ⊊ {v} passes near/inside {cid} at ({px:.1f},{py:.1f})",
                    )


class KernelVerificationTests(unittest.TestCase):
    def test_co_closed_and_complement_theorem_tables_are_consistent(self) -> None:
        for cls in ci.CO_CLOSED_THEOREMS:
            self.assertIn(cls, ci.CO_CLOSED, f"{cls} in CO_CLOSED_THEOREMS missing from CO_CLOSED")
        for a, b in ci.COMPLEMENT.items():
            self.assertIn((a, b), ci.COMPLEMENT_THEOREMS,
                          f"missing COMPLEMENT_THEOREMS entry for ({a}, {b})")

    def test_library_complement_closure_uses_verified_theorems_only(self) -> None:
        # Without `compl_mem_P` and `mem_coNP`, `P ⊆ NP` does NOT close to `P ⊆ coNP` in the library layer.
        idx_no_co = _base_extra_index()
        page_no_co = ci.render(idx_no_co)
        m0 = re.search(r'<script id="zoo-data" type="application/json">(.*?)</script>', page_no_co, re.S)
        self.assertIsNotNone(m0)
        u0 = next(t for t in json.loads(m0.group(1))["tabs"] if t["id"] == "uniform")
        self.assertEqual(u0["cells"]["P:coNP"]["s"], "known")

        # Once `compl_mem_P` and `mem_coNP` are in the index, `P ⊆ coNP` becomes a verified library chain
        # citing both Lean theorems in `aux`.
        idx_co = _base_extra_index()
        idx_co["declarations"]["Cslib.Complexity.compl_mem_P"] = theorem("P", "Cslib.Complexity.compl_mem_P")
        idx_co["declarations"]["Cslib.Complexity.mem_coNP"] = theorem("NP", "Cslib.Complexity.mem_coNP")
        page_co = ci.render(idx_co)
        self.assertIn("Cslib.Complexity.compl_mem_P", page_co)
        m1 = re.search(r'<script id="zoo-data" type="application/json">(.*?)</script>', page_co, re.S)
        self.assertIsNotNone(m1)
        u1 = next(t for t in json.loads(m1.group(1))["tabs"] if t["id"] == "uniform")
        self.assertEqual(u1["cells"]["P:coNP"]["s"], "chained")
        step = u1["cells"]["P:coNP"]["chain"][0]
        self.assertEqual(step["kind"], "complement")
        aux_decls = {a["decl"] for a in step["aux"]}
        self.assertEqual(aux_decls, {"Cslib.Complexity.compl_mem_P", "Cslib.Complexity.mem_coNP"})
        self.assertEqual(u1["classes"]["P"]["coClosedDecl"], "Cslib.Complexity.compl_mem_P")

    def test_complement_of_propagated_non_inclusion_preserves_derivation(self) -> None:
        # 1. Uniform: EXPSPACE ⊄ coNP from NP ⊊ NEXP and NEXP ⊆ EXPSPACE when NEXP has no co-partner.
        _, non_u = ci.close_with_witnesses(
            ["NP", "coNP", "NEXP", "EXPSPACE"],
            [
                ("NP", "ssubset", "NEXP", "NP_ssubset_NEXP"),
                ("NEXP", "subset", "EXPSPACE", "NEXP_subset_EXPSPACE"),
            ],
            complements=True,
            co_closed={"EXPSPACE": "deterministic space"},
            complement_pairs={"NP": "coNP", "coNP": "NP"},
        )
        wit_u = non_u[("EXPSPACE", "coNP")]
        base_u = wit_u["base"]
        self.assertEqual(base_u["kind"], "complement")
        self.assertEqual((base_u["from_lhs"], base_u["from_rhs"]), ("EXPSPACE", "NP"))
        self.assertEqual(base_u["ref"], "")
        self.assertIn("non_via", base_u)
        self.assertEqual((base_u["non_via"]["z"], base_u["non_via"]["y"]), ("NEXP", "NP"))
        self.assertEqual(base_u["non_via"]["base"]["ref"], "NP_ssubset_NEXP")
        self.assertEqual(base_u["non_via"]["base"]["stated"], "NP ⊊ NEXP")
        self.assertEqual(len(base_u["non_via"]["left"]), 1)

        # 2. Direct separation complement preserves both `ref` and `stated`.
        _, non_d = ci.close_with_witnesses(
            ["NP", "coNP", "EXP"],
            [("NP", "ssubset", "EXP", "NP_ssubset_EXP")],
            complements=True,
            co_closed={"EXP": "deterministic time"},
            complement_pairs={"NP": "coNP", "coNP": "NP"},
        )
        base_d = non_d[("EXP", "coNP")]["base"]
        self.assertEqual(base_d["kind"], "complement")
        self.assertEqual(base_d["ref"], "NP_ssubset_EXP")
        self.assertEqual(base_d["stated"], "NP ⊊ EXP")
        self.assertNotIn("non_via", base_d)

        # 3. Descriptive end-to-end render: Π₁¹ ⊄ FO via Definable.compl must keep the full
        # FO(DTC) ⊆ SO∃ propagation in `nonVia` and must not misattribute
        # `exists_dtcDefinable_not_foDefinable` directly.
        idx = _base_extra_index()
        desc_decls = [
            "Cslib.Logic.FO.Ordered.Definable.compl",
            "Cslib.Logic.SO.Ordered.compl_sigmaOneDefinable_iff_piOneDefinable",
            "Cslib.Logic.SO.Ordered.compl_piOneDefinable_iff_sigmaOneDefinable",
            "Cslib.Logic.SO.Ordered.sigmaOneDefinable_one_iff_eso",
            "Cslib.Logic.FO.Ordered.exists_dtcDefinable_not_foDefinable",
            "Cslib.Logic.FO.Ordered.DTCDefinable.tcDefinable",
            "Cslib.Logic.FO.Ordered.kromDefinable_iff_tcDefinable",
            "Cslib.Logic.FO.Ordered.KromDefinable.esoDefinable",
        ]
        for d in desc_decls:
            idx["declarations"][d] = theorem("Logics/Desc", d)
        page = ci.render(idx)
        m = re.search(r'<script id="zoo-data" type="application/json">(.*?)</script>', page, re.S)
        self.assertIsNotNone(m)
        desc_tab = next(t for t in json.loads(m.group(1))["tabs"] if t["id"] == "descriptive")
        cell = desc_tab["cells"]["Π₁¹:FO"]
        self.assertEqual(cell["s"], "refuted_chained")
        base = cell["non"]["base"]
        self.assertEqual(base["kind"], "complement")
        self.assertEqual(base["from"], "SO∃ ⊄ FO")
        self.assertNotIn("decl", base)
        self.assertIn("nonVia", base)
        self.assertEqual((base["nonVia"]["z"], base["nonVia"]["y"]), ("FO(DTC)", "FO"))
        self.assertEqual(base["nonVia"]["base"]["decl"], "Cslib.Logic.FO.Ordered.exists_dtcDefinable_not_foDefinable")
        self.assertGreaterEqual(len(base["nonVia"]["left"]), 3)

    def test_verify_edges_rejects_conditional_or_sorry_theorems(self) -> None:
        good_src = """namespace Cslib.Complexity
/-!
Multi-line docstring
to verify line preservation.
-/
theorem P_subset_NP {α : Type} (enc : α ↪ List Bool) : P enc ⊆ NP enc := by
  exact Subset.rfl
end Cslib.Complexity
"""
        parsed = ve.parse_public_theorems("CslibFrontier/Computability/Complexity/Test.lean", good_src)
        self.assertIn("Cslib.Complexity.P_subset_NP", parsed)
        self.assertEqual(parsed["Cslib.Complexity.P_subset_NP"]["line"], 6)
        binders, ret = ve.split_binders_and_type(parsed["Cslib.Complexity.P_subset_NP"]["signature"], "P_subset_NP")
        self.assertEqual(ve.conditional_binders(binders), [])
        self.assertFalse(ve.has_top_level_arrow(ret))
        self.assertTrue(ve.relation_matches_type("subset", ret))
        self.assertIsNone(ve.BYPASS_RE.search(parsed["Cslib.Complexity.P_subset_NP"]["body"]))

        # Conditional binders across (), {}, ⦃⦄, [], including nested parens, Nonempty, and Inhabited.
        for sig, expected in [
            ("theorem P_eq_NP (hPRG : LogSeedPRGExists) (enc : α ↪ List Bool) : P enc = NP enc",
             ["(hPRG : LogSeedPRGExists)"]),
            ("theorem P_eq_NP (h : (L ∈ NP enc) → (L ∈ P enc)) (enc : α ↪ List Bool) : P enc = NP enc",
             ["(h : (L ∈ NP enc) → (L ∈ P enc))"]),
            ("theorem P_eq_NP {h : P enc = NP enc} (enc : α ↪ List Bool) : P enc = NP enc",
             ["{h : P enc = NP enc}"]),
            ("theorem P_eq_NP ⦃h : P enc ⊆ NP enc⦄ (enc : α ↪ List Bool) : P enc = NP enc",
             ["⦃h : P enc ⊆ NP enc⦄"]),
            ("theorem P_eq_NP [Fact (P enc = NP enc)] (enc : α ↪ List Bool) : P enc = NP enc",
             ["[Fact (P enc = NP enc)]"]),
            ("theorem NP_subset_P [Nonempty (NP enc ⊆ P enc)] (enc : α ↪ List Bool) : NP enc ⊆ P enc",
             ["[Nonempty (NP enc ⊆ P enc)]"]),
            ("theorem NP_subset_P [(Fact (NP enc ⊆ P enc))] (enc : α ↪ List Bool) : NP enc ⊆ P enc",
             ["[(Fact (NP enc ⊆ P enc))]"]),
            ("theorem NP_subset_P [Inhabited (P enc = NP enc)] (enc : α ↪ List Bool) : NP enc ⊆ P enc",
             ["[Inhabited (P enc = NP enc)]"]),
        ]:
            b, _ = ve.split_binders_and_type(sig, sig.split()[1])
            self.assertEqual(ve.conditional_binders(b), expected, sig)

        # Enclosing conditional `variable` declarations (including comment-split multi-line ones)
        # must be tracked into `scope_variables`.
        var_src = """namespace Cslib.Complexity
section Bad
variable {α : Type}
  -- intervening line comment must not split variable continuation
  (h : P enc = NP enc)
theorem P_eq_NP (enc : α ↪ List Bool) : P enc = NP enc := by exact h
end Bad
theorem L_subset_P {α : Type} (enc : α ↪ List Bool) : L enc ⊆ P enc := by exact Subset.rfl
end Cslib.Complexity
"""
        parsed_var = ve.parse_public_theorems("CslibFrontier/Computability/Complexity/Var.lean", var_src)
        self.assertEqual(parsed_var["Cslib.Complexity.P_eq_NP"]["scope_variables"], ["(h : P enc = NP enc)"])
        self.assertEqual(parsed_var["Cslib.Complexity.L_subset_P"]["scope_variables"], [])

        # Parenthesized `→`/`->`, `∀`/`forall`, compound `∨`/`∧`/`↔` return types, and bypasses.
        for bad_ret in [
            "P enc = NP enc → EXP enc = NEXP enc",
            "P enc = NP enc -> EXP enc = NEXP enc",
            "(P enc = NP enc → NP enc ⊆ P enc)",
            "(¬ (P enc ⊆ NP enc) → False)",
            "∀ (_ : P enc = NP enc), NP enc ⊆ P enc",
            "forall (_ : P enc = NP enc), NP enc ⊆ P enc",
        ]:
            self.assertTrue(ve.has_top_level_arrow(bad_ret), bad_ret)

        for rel, bad_ret in [
            ("subset", "¬ (P enc ⊆ NP enc)"),
            ("subset", "Not (P enc ⊆ NP enc)"),
            ("subset", "NP enc ⊆ P enc ∨ True"),
            ("subset", "NP enc ⊆ P enc ∧ True"),
            ("subset", "NP enc ⊆ P enc ↔ NP enc ⊆ P enc"),
            ("subset", "∀ (_ : P enc = NP enc), NP enc ⊆ P enc"),
            ("ssubset", "P enc ⊆ NP enc"),
            ("ssubset", "P enc ⊂ NP enc ∨ True"),
            ("eq", "P enc = NP enc ∨ True"),
            ("not_subset", "¬ (P enc ⊆ NP enc) ∨ True"),
            ("not_subset", "¬ (P enc ⊆ NP enc) ↔ False"),
            ("not_subset", "¬ (P enc ⊆ NP enc ∧ False)"),
            ("not_subset", "(¬ (P enc ⊆ NP enc) → False)"),
            ("not_subset", "¬ (¬ (P enc ⊆ NP enc))"),
        ]:
            self.assertFalse(ve.relation_matches_type(rel, bad_ret), f"{rel}: {bad_ret}")

        self.assertTrue(ve.relation_matches_type("not_subset", "¬ (P enc ⊆ NP enc)"))
        self.assertTrue(ve.relation_matches_type("not_subset", "Not (P enc ⊆ NP enc)"))
        self.assertIsNotNone(ve.BYPASS_RE.search("theorem foo : True := by sorry"))
        self.assertIsNotNone(ve.BYPASS_RE.search("theorem bar : True := by native_decide"))

        # Lex-order comment stripping: `-- ... /-` before a later `/- ... -/`, nested `/- /- -/ -/`,
        # and indented `mutual` sibling theorems must not erase `sorry` or swallow declarations.
        lex_src = """namespace Cslib.Complexity
-- line comment containing /- must not open a block comment
theorem NP_subset_P {α : Type} (enc : α ↪ List Bool) : NP enc ⊆ P enc := by
  sorry
/- outer /- nested "unmatched quote -/ still comment -/
mutual
  theorem helper : True := trivial
  theorem P_eq_NP {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
    sorry
end
end Cslib.Complexity
"""
        parsed_lex = ve.parse_public_theorems("CslibFrontier/Computability/Complexity/Lex.lean", lex_src)
        self.assertIn("Cslib.Complexity.NP_subset_P", parsed_lex)
        self.assertIn("Cslib.Complexity.P_eq_NP", parsed_lex)
        self.assertEqual(parsed_lex["Cslib.Complexity.NP_subset_P"]["line"], 3)
        self.assertEqual(parsed_lex["Cslib.Complexity.P_eq_NP"]["line"], 8)
        self.assertIsNotNone(ve.BYPASS_RE.search(parsed_lex["Cslib.Complexity.NP_subset_P"]["body"]))
        self.assertIsNotNone(ve.BYPASS_RE.search(parsed_lex["Cslib.Complexity.P_eq_NP"]["body"]))
        self.assertIsNone(ve.BYPASS_RE.search(parsed_lex["Cslib.Complexity.helper"]["body"]))

    def test_verify_edges_audits_optional_theorems_and_emits_valid_lean_header(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            t = pathlib.Path(tmp)
            p_extra = t / "CslibFrontier" / "Computability" / "Circuit" / "Extra.lean"
            p_extra.parent.mkdir(parents=True)
            p_extra.write_text(
                "namespace Cslib\n"
                "theorem NC_subset_AC : True := trivial\n"
                "theorem NC_mono : True := trivial\n"
                "theorem AC_subset_NC_succ : True := trivial\n"
                "theorem NC_subset_PPoly : True := trivial\n"
                "theorem AC_subset_PPoly : True := trivial\n"
                "end Cslib\n",
                encoding="utf-8",
            )
            p = t / "CslibFrontier" / "Logics" / "FirstOrder" / "Ordered" / "Opt.lean"
            p.parent.mkdir(parents=True)
            p.write_text(
                "namespace Cslib.Logic.FO.Ordered\n"
                "theorem Definable.compl : True := by sorry\n"
                "theorem ifpDefinable_iff_encodedLanguage_mem_P : True := trivial\n"
                "end Cslib.Logic.FO.Ordered\n",
                encoding="utf-8",
            )
            errors, _ = ve.audit_repository(t)
            self.assertTrue(
                any("Definable.compl" in e and "kernel bypass" in e for e in errors),
                f"expected optional CO_CLOSED sorry to be reported, got {errors}",
            )
            out_lean = t / "CheckZoo.lean"
            n_emitted = ve.emit_lean_verifier(t, out_lean)
            lines = out_lean.read_text(encoding="utf-8").splitlines()
            import_idxs = [i for i, ln in enumerate(lines) if ln.startswith("import ")]
            doc_idxs = [i for i, ln in enumerate(lines) if ln.startswith("/-!")]
            print_lines = [ln for ln in lines if ln.startswith("#print axioms ")]
            self.assertEqual(n_emitted, len(print_lines))
            self.assertEqual(n_emitted, 7)
            self.assertTrue(import_idxs and doc_idxs)
            self.assertLess(max(import_idxs), min(doc_idxs))
            self.assertIn("#print axioms Cslib.Logic.FO.Ordered.Definable.compl", print_lines)
            self.assertIn(
                "#print axioms Cslib.Logic.FO.Ordered.ifpDefinable_iff_encodedLanguage_mem_P",
                print_lines,
            )

    def test_verify_edges_passes_on_repository_source(self) -> None:
        lib = REPO / "CslibFrontier"
        if not lib.is_dir():
            self.skipTest("CslibFrontier/ not present")
        errors, report = ve.audit_repository(REPO)
        self.assertEqual(errors, [], "\n".join(errors))
        self.assertGreater(report["zoo_theorems_audited"], 200)
        self.assertGreaterEqual(report["verified_co_closed"], 27)
        with tempfile.TemporaryDirectory() as tmp:
            out_lean = pathlib.Path(tmp) / "VerifyZoo.lean"
            n_emitted = ve.emit_lean_verifier(REPO, out_lean)
            lines = out_lean.read_text(encoding="utf-8").splitlines()
            import_idxs = [i for i, ln in enumerate(lines) if ln.startswith("import ")]
            doc_idxs = [i for i, ln in enumerate(lines) if ln.startswith("/-!")]
            print_idxs = [i for i, ln in enumerate(lines) if ln.startswith("#print axioms ")]
            self.assertEqual(n_emitted, len(print_idxs))
            self.assertGreater(n_emitted, 300)
            self.assertLess(max(import_idxs), min(doc_idxs))
            self.assertLess(max(doc_idxs), min(print_idxs))


if __name__ == "__main__":
    unittest.main()
