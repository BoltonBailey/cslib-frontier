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
        self.assertIn("Cslib.Complexity.CatalyticStep.CL_subset_NP_inter_coNP", names)
        self.assertNotIn("Cslib.Complexity.CL_subset_NP_inter_coNP", names)

    def test_lean_theorem_full_names_tracks_namespaces_and_sections(self) -> None:
        src = """namespace Cslib.A
noncomputable section Foo
mutual
theorem x : True := trivial
end
end Foo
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
                         {"Cslib.A.x", "Cslib.A.B.y", "Cslib.A.B.C.z", "top", "w"})


def lean_theorem_full_names(text: str) -> set[str]:
    """Fully qualified names of the public theorems and lemmas declared in Lean source `text`."""
    scopes: list[list[str]] = []
    out: set[str] = set()
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    for line in text.splitlines():
        line = line.split("--", 1)[0].strip()
        m = re.match(r"(namespace|(?:(?:public|noncomputable)\s+)*section|mutual|end)\b\s*([^\s]*)", line)
        if m:
            kw, arg = m.groups()
            if kw == "namespace":
                scopes.append(arg.split("."))
            elif kw.endswith("section") or kw == "mutual":
                scopes.append([])
            elif scopes:
                scopes.pop()
            continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?((?:private|protected)\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)",
                     line)
        if not m or (m.group(1) or "").strip() == "private":
            continue
        name = m.group(2)
        if name.startswith("_root_."):
            out.add(name[len("_root_."):])
        else:
            out.add(".".join([p for scope in scopes for p in scope] + [name]))
    return out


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
        name = "Cslib.Complexity.CatalyticStep.CL_subset_NP_inter_coNP"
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


if __name__ == "__main__":
    unittest.main()
