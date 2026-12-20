# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for the codebase visualization data layer and layout helpers."""

from __future__ import annotations

import csv
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import history as h  # noqa: E402
from plots_structure import squarify  # noqa: E402


class ScanBlob(unittest.TestCase):
    def test_counts_code_comments_and_declarations(self):
        src = b"""/-
Copyright header
-/
module

public import CslibFrontier.Init
import Complexity.Foundations.Data.Bits

/-! # Module doc
with /- a nested -/ comment
class of problems described in prose, not a declaration -/

/-- A docstring. -/
@[simp] theorem foo : True := trivial  -- trailing comment
private lemma bar : True := by
  trivial
noncomputable def baz : Nat := 0
instance : Inhabited Nat := \xe2\x9f\xa80\xe2\x9f\xa9
  theorem indented_is_not_counted : True := trivial
"""
        info = h.scan_blob(src)
        self.assertEqual(info.lines, src.count(b"\n"))
        self.assertEqual(info.imports, ("CslibFrontier.Init", "CslibFrontier.Foundations.Data.Bits"))
        self.assertEqual(info.decls, {"theorem": 1, "lemma": 1, "def": 1, "instance": 1})
        # module, 2 imports, foo, bar, trivial, baz, instance, indented theorem
        self.assertEqual(info.code, 9)

    def test_blob_cache_round_trip_and_scanner_change(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            path = Path(tmpdir) / "blobs.jsonl.gz"
            cache = h.BlobCache(path)
            cache.data = {"a": h.scan_blob(b"import Complexity.A\nimport Complexity.B\n"),
                          "b": h.scan_blob(b"import CslibFrontier.A\ndef x := 1\n")}
            cache.save()
            loaded = h.BlobCache(path)
            self.assertEqual(loaded.data, cache.data)
            self.assertIs(loaded["a"].imports[0], loaded["b"].imports[0])
            with mock.patch.object(h, "CACHE_VERSION", h.CACHE_VERSION + 1):
                self.assertEqual(h.BlobCache(path).data, {})

    def test_code_after_block_comment_on_same_line(self):
        self.assertEqual(h.scan_blob(b"/- c -/ def x := 1\n").code, 1)
        self.assertEqual(h.scan_blob(b"/- c -/\n").code, 0)
        self.assertEqual(h.scan_blob(b"").lines, 0)
        self.assertEqual(h.scan_blob(b"def x := 1").lines, 1)

    def test_counts_public_meta_local_decls_and_avoids_modifier_backtracking(self):
        src = (
            b"public theorem pub_t : True := trivial\n"
            b"@[expose] public def pub_d : Nat := 0\n"
            b"public meta abbrev pub_m := Nat\n"
            b"local instance : Inhabited Nat := \xe2\x9f\xa80\xe2\x9f\xa9\n"
        )
        self.assertEqual(
            h.scan_blob(src).decls,
            {"theorem": 1, "def": 1, "abbrev": 1, "instance": 1},
        )
        # Repeated modifier lines must not trigger O(n^2) backtracking.
        self.assertEqual(h.scan_blob(b"private\n" * 6000).decls, {})


class Paths(unittest.TestCase):
    def test_rename_normalisation(self):
        self.assertEqual(h.normalize_path("Complexity/Crypto/A.lean"), "CslibFrontier/Crypto/A.lean")
        self.assertEqual(h.normalize_path("ComplexityTests/A.lean"), "CslibFrontierTests/A.lean")
        self.assertEqual(h.normalize_path("Complexity.lean"), "CslibFrontier.lean")
        self.assertEqual(h.normalize_path("ComplexityFoo/A.lean"), "ComplexityFoo/A.lean")
        self.assertEqual(h.normalize_module("Complexity.Crypto.A"), "CslibFrontier.Crypto.A")

    def test_areas(self):
        self.assertEqual(h.area_of("CslibFrontier/Crypto/Primitives/A.lean"), "Crypto")
        for promoted in ("GameTheory", "MachineLearning", "Languages", "Tactic", "Privacy"):
            self.assertEqual(h.area_of(f"CslibFrontier/{promoted}/A.lean"), promoted)
        self.assertEqual(h.area_of("CslibFrontier/UnlistedFutureRoot/A.lean"), h.OTHER)
        self.assertEqual(h.area_of("CslibFrontier/Init.lean"), h.OTHER)
        self.assertEqual(h.subarea_of("CslibFrontier/Crypto/Primitives/A.lean"), "Crypto/Primitives")
        self.assertEqual(h.subarea_of("CslibFrontier/Probability/A.lean"), "Probability")

    def test_root_rename_commit_when_new_prefix_precedes_old(self):
        import site_data as sd
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            repo = tmp / "repo"
            repo.mkdir()
            git = lambda *args: subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True,
                env={"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@e",
                     "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@e",
                     "HOME": tmpdir, "PATH": "/usr/bin:/bin"})
            git("init", "-q")
            (repo / "CslibFrontier" / "Crypto").mkdir(parents=True)
            (repo / "CslibFrontier" / "Crypto" / "A.lean").write_text("theorem t : True := trivial\n")
            git("add", ".")
            git("commit", "-q", "-m", "feat: add A (#1)")
            (repo / "Cslib" / "Crypto").mkdir(parents=True)
            git("mv", "CslibFrontier/Crypto/A.lean", "Cslib/Crypto/A.lean")
            git("commit", "-q", "-m", "chore: rename root (#2)")
            # "Cslib/" < "CslibFrontier/", so git --raw emits the addition before the deletion.
            with mock.patch.object(h, "RENAMES", [("CslibFrontier", "Cslib")]), \
                 mock.patch.object(h, "LIBRARY_ROOT", "Cslib/"):
                H = h.History(repo, cache=tmp / "blobs.jsonl.gz")
                self.assertEqual(len(H.commits[1].changes), 1)
                self.assertEqual(H.commits[1].changes[0][0], "Cslib/Crypto/A.lean")
                self.assertIsNotNone(H.commits[1].changes[0][1])
                self.assertEqual(set(H.head()), {"Cslib/Crypto/A.lean"})
                self.assertEqual(H.touches()["Cslib/Crypto/A.lean"], 2)
                mods = sd.modules(H, None)
                commits_idx = mods["fields"].index("commits")
                self.assertEqual(mods["rows"][0][commits_idx], 2)


class Graphs(unittest.TestCase):
    def test_longest_chain(self):
        g = {"a": {"b", "c"}, "b": {"d"}, "c": set(), "d": set(), "e": {"a"}}
        n, chain = h.longest_chain(g)
        self.assertEqual(n, 4)
        self.assertEqual(chain, ["e", "a", "b", "d"])
        self.assertEqual(h.longest_chain({}), (0, []))


class Census(unittest.TestCase):
    def test_summary_and_series(self):
        import lean_census as lc
        report = {"modules": {
            "CslibFrontier.Crypto.A": {"kinds": {"theorem": 3, "abbrev": 2}, "generated": 7,
                                       "uses": []},
            "CslibFrontier.GameTheory.B": {"kinds": {"structure": 1, "instance": 4},
                                           "generated": 1, "uses": []},
            "CslibFrontier.Init": {"kinds": {"def": 1}, "generated": 0, "uses": []}}}
        summary = lc.summarize(report)
        self.assertEqual(summary["by_area"]["Crypto"], {"Theorems": 3, "Definitions": 2})
        self.assertEqual(summary["by_area"]["GameTheory"], {"Types": 1, "Instances": 4})
        self.assertEqual(summary["by_area"][h.OTHER], {"Definitions": 1})
        self.assertEqual(summary["generated"], 8)
        c1 = h.Commit("a" * 40, 1795000000, "x", "s", [])
        c2 = h.Commit("b" * 40, 1795000000 + 3600, "x", "s", [])  # same UTC day
        c3 = h.Commit("c" * 40, 1795000000 + 86400, "x", "s", [])
        series = lc.extend([], c1, summary)
        series = lc.extend(series, c2, summary)
        self.assertEqual([e["sha"][0] for e in series], ["b"])
        series = lc.extend(series, c3, summary)
        self.assertEqual([e["sha"][0] for e in series], ["b", "c"])

    def test_missing_previous_series_starts_empty(self):
        import lean_census as lc
        self.assertEqual(lc.load_previous(None), [])
        self.assertEqual(lc.load_previous("/nonexistent/lean-history.json"), [])

    def test_registry_fails_closed_when_required(self):
        import lean_census as lc
        failed = subprocess.CompletedProcess(["python3"], 1, stdout="", stderr="missing build")
        saved = (lc._registry, lc._registry_ok)
        try:
            lc._registry, lc._registry_ok = None, False
            with mock.patch.object(lc.subprocess, "run", return_value=failed), \
                 mock.patch("sys.stderr", io.StringIO()):
                self.assertEqual(lc.registered_results(Path("."), require=False), [])
                self.assertFalse(lc.registry_available())
                with self.assertRaises(SystemExit):
                    lc.registered_results(Path("."), require=True)
            lc._registry, lc._registry_ok = None, False
            with mock.patch.object(lc.subprocess, "run", return_value=failed):
                with self.assertRaises(SystemExit):
                    lc.registered_results(Path("."), require=True)
        finally:
            lc._registry, lc._registry_ok = saved


class Audits(unittest.TestCase):
    def test_dispositions(self):
        from plots_results import classify, parse
        self.assertEqual(classify("Covered in the native model."), "Covered")
        self.assertEqual(classify("New formalization."), "Covered")
        self.assertEqual(classify("Source issue; corrected endpoint covered"),
                         "Covered, source corrected")
        self.assertEqual(classify("Covered (corrected statement); source issue"),
                         "Covered, source corrected")
        self.assertEqual(classify("Covered, with a corrected definition."),
                         "Covered, source corrected")
        self.assertEqual(classify("Partial (space measure)"), "Partial")
        self.assertEqual(classify("Endpoint not located; model convention needed"), "Not located")
        self.assertEqual(classify("Source issue"), "Source issue")
        self.assertEqual(classify("Source specification needed"), "Source issue")
        self.assertEqual(classify("Not reusable."), "Not reusable")
        self.assertEqual(classify("Routine representation reformulation, outside implementation scope."),
                         "Not reusable")
        self.assertEqual(classify("Unverified"), "Other")
        text = """| Draft result | Page | Disposition |
|---|---|---|
| 1.8, alphabet reduction | 19 / 35 | **Endpoint not located.** No compiler. |
| 2.3, $P\\subseteq NP$ | 41 / 57 | **Covered.** `P_subset_NP`. |
| 3.2(1) | 16 / 132 | **Partial.** Only slices. |
| 2.3, $P\\subseteq NP$ | 41 / 57 | **Partial.** Rechecked later. |
"""
        self.assertEqual(sorted(parse(text)), [(1, "Not located"), (2, "Partial"), (3, "Partial")])

    def test_kind_normalization(self):
        import audits
        cases = [
            ("Definition", "Definition"),
            ("Notation", "Definition"),
            ("Model", "Definition"),
            ("Construction", "Definition"),
            ("Algorithm", "Definition"),
            ("Theorem", "Theorem"),
            ("Proposition", "Theorem"),
            ("Corollary", "Theorem"),
            ("Main Result", "Theorem"),
            ("Lemma", "Lemma"),
            ("Claim", "Lemma"),
            ("Fact", "Lemma"),
            ("Observation", "Lemma"),
            ("Exercise", "Exercise"),
            ("Problem", "Exercise"),
            ("Routine", "Exercise"),
        ]
        for raw, expected in cases:
            canon, _ = audits.normalize_kind(raw)
            self.assertEqual(canon, expected, msg=f"normalize_kind({raw!r})")

    def test_four_col_new_format_and_not_reusable_rationale(self):
        import audits
        text = """## Chapter 1: Strategic Games

| Item | Kind | Page | Disposition & Lean Mapping |
|---|---|---|---|
| 1.1, Strategic game | Definition | 4 | **Covered.** `Cslib.GameTheory.CostGame` in [CostGame.lean](../CslibFrontier/GameTheory/CostGame.lean). |
| 1.2, Nash's Theorem | Proposition | 6 | **Covered.** `Cslib.GameTheory.exists_isMixedNash`. |
| 1.3, Best-response support | Claim | 7 | **Partial.** Proved for $|S| \\le 2$; finite general case open. |
| 1.4, Notation check | Construction | 9 | **Not located.** Not yet formalized. |
| Ex. 1.5, 2x2 payoff drill | Exercise | 24 | **Not reusable.** Routine numerical calculation on a fixed 2x2 matrix with no reusable theorem. |
| 1.6, Typo in bound | Corollary | 12 | **Covered, source corrected.** Corrected strict inequality proved in `Cslib.GameTheory.bound_lt`. |
"""
        rows, titles = audits.parse_with_chapters(text, book="nrtv", source_path="results/nrtv-2007.md")
        self.assertEqual(titles, {1: "Strategic Games"})
        by_id = {r.id: r for r in rows}
        self.assertEqual(len(by_id), 6)
        self.assertEqual((by_id["1.1"].kind, by_id["1.1"].cls), ("Definition", "Covered"))
        self.assertEqual(by_id["1.1"].theorems, ("Cslib.GameTheory.CostGame",))
        self.assertEqual((by_id["1.2"].kind, by_id["1.2"].raw_kind), ("Theorem", "Proposition"))
        self.assertEqual((by_id["1.3"].kind, by_id["1.3"].raw_kind, by_id["1.3"].cls),
                         ("Lemma", "Claim", "Partial"))
        self.assertIn("$|S|", by_id["1.3"].rationale)
        self.assertEqual((by_id["1.4"].kind, by_id["1.4"].cls), ("Definition", "Not located"))
        self.assertEqual((by_id["Ex. 1.5"].kind, by_id["Ex. 1.5"].cls), ("Exercise", "Not reusable"))
        self.assertIn("Routine numerical calculation", by_id["Ex. 1.5"].rationale)
        self.assertEqual(by_id["Ex. 1.5"].source_path, "results/nrtv-2007.md")
        self.assertEqual(by_id["Ex. 1.5"].page, "24")
        self.assertEqual((by_id["1.6"].kind, by_id["1.6"].cls),
                         ("Theorem", "Covered, source corrected"))

    def test_printed_items_keep_independent_counters(self):
        import audits

        text = """## Chapter 2. Arrays
| Printed item | Source label | Statement | Disposition and Lean mapping |
|---|---|---|---|
| [Property 2.1](a#L1) | — | First statement. | **Missing.** No match found. |
| [Corollary 2.1](a#L2) | `cor:test` | Second statement. | **Covered.** [`test_bound`](b.lean) |
"""
        rows, titles = audits.parse_with_chapters(text, book="ods")
        self.assertEqual(titles, {2: "Arrays"})
        self.assertEqual([(r.id, r.kind, r.raw_kind, r.cls) for r in rows], [
            ("Property 2.1", "Lemma", "Property", "Not located"),
            ("Corollary 2.1", "Theorem", "Corollary", "Covered"),
        ])
        self.assertEqual(rows[1].title, "Second statement.")
        self.assertEqual(rows[1].theorems, ("test_bound",))

    def test_legacy_three_col_appendices_and_subparts(self):
        import audits
        text = """## Chapter 5: Space Complexity

| Draft result | File / PDF page / printed page | Disposition and remaining endpoint |
|---|---|---|
| Lemma 5.1 | `r2.pdf` / 43 / 159 | **Covered.** `Cslib.Complexity.lemma_5_1`. |
| Theorem 5.3 | `r2.pdf` / 46 / 162 | **Partial.** Missing bound $|S|/|Y|$. |
| 14.7, determinant part | 258 / 274 | **Source issue.** Counterexample exists. |
| 14.7, permanent part | 258 / 274 | **Partial.** Formula half done. |

## Appendix B: Lower Bounds

| Draft result | File / PDF page / printed page | Disposition and remaining endpoint |
|---|---|---|
| Theorem B.3, monotone CLIQUE | r6 / 13 / 521 | **Covered.** `Cslib.Circuits.monotone_clique`. |
| No numbered results | r6 / 1 / 509 | Scope note only. |
"""
        rows, titles = audits.parse_with_chapters(text, book="goldreich",
                                                  source_path="results/goldreich-2007.md")
        by_id = {r.id: r for r in rows}
        self.assertEqual(titles, {5: "Space Complexity", "B": "Lower Bounds"})
        self.assertEqual(set(by_id), {
            "5.1", "5.3", "14.7 (determinant part)", "14.7 (permanent part)", "B.3"
        })
        self.assertEqual(by_id["5.1"].kind, "Lemma")
        self.assertEqual(by_id["5.3"].kind, "Theorem")
        self.assertEqual(by_id["B.3"].chapter, "B")
        self.assertEqual(by_id["B.3"].kind, "Theorem")

    def test_companion_exercises_and_routine_blocks(self):
        import audits
        ex_text = """# Companion exercises

| Chapter | Exercises | T rows | C rows | S items | Owned |
|---|---|---|---|---|---|
| 1 | 5 | 2 | 1 | 1 | — |

## Chapter 1 exercises

| Exercise | Printed / PDF page | Class | Endpoint and disposition |
|---|---|---|---|
| 1 §5 | 32 / 48 | **T** | Alphabet reduction. Not located. |
| 1 §6 | 32 / 48 | **T** | Undirected HAMPATH. **Partial:** endpoint gap remains. |
| 1 §7 | 33 / 49 | **C** | HALT is NP-hard. Covered: `Cslib.Complexity.haltingProblem_npHard`. |
| 1 §8 | 34 / 50 | **S** | Rice's theorem. **False as stated:** needs nontriviality on computable functions. |
| 1 §9 | 34 / 50 | **R** | Grade-school addition drill. |

Routine (R): §1, §2 (asymptotic comparisons and recurrences); §3 (sculpture riddle beyond §10).

## Chapter 7 exercises

Routine (R):
- §1: elementary summability, not reused.
- §9(a): uniform distribution is stationary on regular graphs; direct computation.

## Chapter 5 exercises

Routine (R): 5.6(2) string equality, 5.6(3) pattern occurrences (see §5.4 and Theorem 5.1); 5.30(1) fits the §5.4 framework.
"""
        rows = audits.parse(ex_text, book="arora-barak",
                            source_path="results/arora-barak-2007-exercises.md")
        by_id = {r.id: r for r in rows}
        self.assertEqual(by_id["Ex. 1 §5"].cls, "Not located")
        self.assertEqual(by_id["Ex. 1 §6"].cls, "Partial")
        self.assertEqual(by_id["Ex. 1 §7"].cls, "Covered")
        self.assertEqual(by_id["Ex. 1 §7"].theorems, ("Cslib.Complexity.haltingProblem_npHard",))
        self.assertEqual(by_id["Ex. 1 §8"].cls, "Source issue")
        self.assertEqual(by_id["Ex. 1 §9"].cls, "Not reusable")
        # Inline Routine (R) grouped & parenthesized rationales:
        for rid in ("Ex. 1 §1", "Ex. 1 §2"):
            self.assertEqual((by_id[rid].kind, by_id[rid].cls), ("Exercise", "Not reusable"))
            self.assertIn("asymptotic comparisons", by_id[rid].rationale)
        self.assertEqual(by_id["Ex. 1 §3"].cls, "Not reusable")
        self.assertNotIn("Ex. 1 §10", by_id)  # §10 inside parens must not be split
        # Bullet Routine (R) block:
        self.assertEqual(by_id["Ex. 7 §1"].cls, "Not reusable")
        self.assertEqual(by_id["Ex. 7 §9(a)"].cls, "Not reusable")
        # Goldreich numbered Routine (R) containing an internal `§5.4` mention:
        self.assertIn("Ex. 5.6(2)", by_id)
        self.assertIn("Ex. 5.6(3)", by_id)
        self.assertIn("Ex. 5.30(1)", by_id)
        self.assertNotIn("Ex. 5 §5", by_id)
        self.assertTrue(all(r.kind == "Exercise" for r in rows))
        self.assertTrue(all(r.source_path == "results/arora-barak-2007-exercises.md" for r in rows))

    def test_summarize_percentages_and_formalizable_zero_edge_cases(self):
        import audits
        mk = lambda rid, kind, cls: audits.Row(
            book="b", id=rid, chapter=1, title="", cls=cls, status=cls, line=1,
            theorems=(), kind=kind,
        )
        rows = [
            mk("1.1", "Definition", "Covered"),
            mk("1.2", "Theorem", "Covered, source corrected"),
            mk("1.3", "Theorem", "Partial"),
            mk("1.4", "Theorem", "Source issue"),
            mk("1.5", "Lemma", "Not located"),
            mk("Ex. 1.1", "Exercise", "Not reusable"),
            mk("Ex. 1.2", "Exercise", "Not reusable"),
        ]
        res = audits.summarize(rows)
        sm = res["summary"]
        self.assertEqual(sm["total"], 7)
        self.assertEqual(sm["not_reusable"], 2)
        self.assertEqual(sm["formalizable"], 5)
        self.assertEqual(sm["covered"], 2)
        self.assertEqual(sm["covered_direct"], 1)
        self.assertEqual(sm["source_corrected"], 1)
        self.assertEqual(sm["partial"], 1)
        self.assertEqual(sm["source_issue"], 1)
        self.assertEqual(sm["not_located"], 1)
        self.assertEqual(sm["remaining"], 3)
        self.assertEqual(sum(sm["counts"].values()), 7)
        self.assertEqual(sm["covered_of_formalizable_pct"], 40.0)
        self.assertEqual(sm["covered_of_total_pct"], 28.6)
        self.assertEqual(sm["partial_of_formalizable_pct"], 20.0)
        self.assertEqual(sm["not_reusable_pct"], 28.6)
        # Exercise bucket has formalizable == 0 (all Not reusable) -> formalizable pcts are None.
        ex = res["by_kind"]["Exercise"]
        self.assertEqual(ex["total"], 2)
        self.assertEqual(ex["formalizable"], 0)
        self.assertIsNone(ex["covered_of_formalizable_pct"])
        self.assertIsNone(ex["partial_of_formalizable_pct"])
        self.assertEqual(ex["covered_of_total_pct"], 0.0)
        self.assertEqual(ex["not_reusable_pct"], 100.0)
        # Empty bucket -> all percentages are None.
        empty = audits.summarize([])["summary"]
        self.assertEqual(empty["total"], 0)
        self.assertIsNone(empty["covered_of_formalizable_pct"])
        self.assertIsNone(empty["covered_of_total_pct"])
        self.assertIsNone(empty["not_reusable_pct"])

    def test_textbooks_payload_and_multi_book_plots_results(self):
        import audits
        import plots_results
        import site_data as sd
        import style
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            repo = tmp / "repo"
            out = tmp / "out"
            (repo / "results").mkdir(parents=True)
            git = lambda *args: subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True,
                env={"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@e",
                     "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@e",
                     "HOME": tmpdir, "PATH": "/usr/bin:/bin"})
            git("init", "-q")
            # Write 3 diverse books: legacy + exercises, new 4-col, and formalizable == 0 edge case.
            (repo / "results/arora-barak-2007.md").write_text(
                "## Chapter 1: Models\n\n"
                "| Draft result | Page | Disposition |\n|---|---|---|\n"
                "| Theorem 1.1, Halting | 25 | **Covered.** `Cslib.halting`. |\n"
            )
            (repo / "results/arora-barak-2007-exercises.md").write_text(
                "## Chapter 1 exercises\n\n"
                "| Exercise | Page | Class | Endpoint |\n|---|---|---|---|\n"
                "| 1 §5 | 32 | **C** | Covered: `Cslib.ex5`. |\n\n"
                "Routine (R): §1 (trivial calculation).\n"
            )
            (repo / "results/nrtv-2007.md").write_text(
                "## Chapter 1: Games\n\n"
                "| Item | Kind | Page | Disposition & Lean Mapping |\n|---|---|---|---|\n"
                "| 1.1, Strategic game | Definition | 4 | **Covered.** `Cslib.Game`. |\n"
                "| 1.2, Nash | Theorem | 6 | **Partial.** Two-player done. |\n"
                "| Ex. 1.3 | Exercise | 20 | **Not reusable.** Concrete 2x2 drill. |\n"
            )
            (repo / "results/libkin-2004.md").write_text(
                "## Chapter 2: FO\n\n"
                "| Item | Kind | Page | Disposition & Lean Mapping |\n|---|---|---|---|\n"
                "| Ex. 2.1 | Exercise | 30 | **Not reusable.** Textbook warmup only. |\n"
            )
            git("add", ".")
            git("commit", "-q", "-m", "doc: add sample audits")
            H = type("FakeHistory", (), {})()
            H.repo = repo
            H.commits = [h.Commit("1" * 40, 1795000000, "x", "doc: add sample audits", [])]

            rows_by_book, ch_titles = audits.load_with_chapters(repo)
            self.assertEqual(set(rows_by_book), {"arora-barak", "nrtv", "libkin"})
            daily_audit = sd.audit_daily(H, ["2026-11-29"])
            res_payload = {"results": [{"id": "halt", "title": "Halting",
                                        "theorems": [["Cslib.halting", "M"]]}]}
            tb = sd.textbooks(H, rows_by_book, res_payload, daily_audit, ch_titles)
            self.assertEqual(tb["schema_version"], 2)
            self.assertEqual(tb["kinds"], audits.KINDS)
            self.assertEqual(tb["classes"], audits.CLASSES)
            self.assertEqual(len(tb["row_fields"]), 13)
            self.assertEqual([b["key"] for b in tb["books"]], ["arora-barak", "nrtv", "libkin"])
            ab = tb["books"][0]
            self.assertEqual(ab["exercises_path"], "results/arora-barak-2007-exercises.md")
            self.assertEqual(ab["summary"]["covered"], 2)
            self.assertEqual(ab["summary"]["not_reusable"], 1)
            self.assertEqual(ab["summary"]["covered_of_formalizable_pct"], 100.0)
            # Per-row source_path distinguishes main file vs exercises file.
            row_by_id = {r[0]: r for r in ab["rows"]}
            self.assertEqual(row_by_id["1.1"][11], "results/arora-barak-2007.md")
            self.assertEqual(row_by_id["Ex. 1 §5"][11], "results/arora-barak-2007-exercises.md")
            self.assertIn("trivial calculation", row_by_id["Ex. 1 §1"][10])
            # formalizable == 0 book (libkin) has null formalizable pct.
            libkin = tb["books"][2]
            self.assertEqual(libkin["summary"]["formalizable"], 0)
            self.assertIsNone(libkin["summary"]["covered_of_formalizable_pct"])

            # Render static textbook-coverage in both light and dark themes and verify CSV.
            for theme in (style.LIGHT, style.DARK):
                style.setup(theme)
                paths = plots_results.coverage(H, out)
                self.assertTrue(all(p.exists() for p in paths))
            style.setup(style.LIGHT)
            with open(out / "textbook-coverage.csv", newline="") as f:
                csv_rows = list(csv.reader(f))
            self.assertEqual(csv_rows[0], ["book", "chapter", "kind", "disposition", "results"])
            self.assertGreaterEqual(len(csv_rows), 7)

            # Empty repo (0 books) must render cleanly without crashing.
            empty_repo = tmp / "empty_repo"
            empty_repo.mkdir()
            H_empty = type("FakeHistory", (), {})()
            H_empty.repo = empty_repo
            H_empty.commits = []
            self.assertTrue(all(p.exists() for p in plots_results.coverage(H_empty, tmp / "out_empty")))

    def test_covered_history_respects_ref(self):
        import audits
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            repo = tmp / "repo"
            (repo / "results").mkdir(parents=True)
            git = lambda *args: subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True,
                env={"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@e",
                     "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@e",
                     "HOME": tmpdir, "PATH": "/usr/bin:/bin"}).stdout.strip()
            git("init", "-q")
            (repo / "results/nrtv-2007.md").write_text(
                "## Chapter 1: Games\n\n"
                "| Item | Kind | Page | Disposition & Lean Mapping |\n|---|---|---|---|\n"
                "| 1.1, Game | Definition | 4 | **Covered.** `Cslib.Game`. |\n"
                "| 1.2, Nash | Theorem | 6 | **Not located.** Open. |\n"
            )
            git("add", ".")
            git("commit", "-q", "-m", "doc: initial audit")
            sha1 = git("rev-parse", "HEAD")

            (repo / "results/nrtv-2007.md").write_text(
                "## Chapter 1: Games\n\n"
                "| Item | Kind | Page | Disposition & Lean Mapping |\n|---|---|---|---|\n"
                "| 1.1, Game | Definition | 4 | **Covered.** `Cslib.Game`. |\n"
                "| 1.2, Nash | Theorem | 6 | **Covered.** `Cslib.Nash`. |\n"
            )
            git("add", ".")
            git("commit", "-q", "-m", "doc: cover Nash")
            sha2 = git("rev-parse", "HEAD")

            book = audits.BOOKS_BY_KEY["nrtv"]
            hist_earlier = audits.covered_history(repo, book, ref=sha1)
            hist_head = audits.covered_history(repo, book, ref=sha2)
            self.assertEqual([n for _, n in hist_earlier], [1])
            self.assertEqual([n for _, n in hist_head], [1, 2])


class UnusedImports(unittest.TestCase):
    def test_imports_through_dependencies_count_as_used(self):
        from plots_lean import checked_imports, unused_imports
        # 0 = Lib.A imports 1 = Lib.B (which imports 3 = Mathlib.X) and 2 = Lib.C; A uses only a
        # Mathlib.X constant, so B is needed (through its own import) and C is not.
        report = {"moduleGraph": {"names": ["Lib.A", "Lib.B", "Lib.C", "Mathlib.X"],
                                  "imports": [[1, 2], [3], [], []],
                                  "used": [[3], [3], []]}}
        self.assertEqual(unused_imports(report), {"Lib.A": ["Lib.C"]})
        self.assertEqual(checked_imports(report), 3)
        # An umbrella that declares nothing imports to re-export, and is not reported or counted.
        report["modules"] = {"Lib.A": {"kinds": {}}, "Lib.B": {"kinds": {"def": 1}},
                             "Lib.C": {"kinds": {}}}
        self.assertEqual(unused_imports(report), {})
        self.assertEqual(checked_imports(report), 1)

    def test_deduplicates_phases_and_ignores_init(self):
        from plots_lean import checked_imports, unused_imports
        report = {
            "modules": {"Lib.A": {"kinds": {"theorem": 1}}, "Lib.B": {"kinds": {"def": 1}}},
            "moduleGraph": {
                "names": ["Lib.A", "Lib.B", "Init"],
                "imports": [[2, 2, 1, 1], [2, 2], []],
                "used": [[], []],
            },
        }
        self.assertEqual(checked_imports(report), 1)
        self.assertEqual(unused_imports(report), {"Lib.A": ["Lib.B"]})


class LeanPlots(unittest.TestCase):
    def test_empty_registry_empty_series_and_small_top(self):
        import plots_lean
        import style
        H = type("FakeHistory", (), {})()
        H.blobs = {"a": h.BlobInfo(4, 2, (), {"theorem": 1})}
        H.head = lambda: {"CslibFrontier/Foundations/A.lean": "a"}
        base_report = {
            "modules": {"CslibFrontier.Foundations.A": {"kinds": {"theorem": 1, "def": 1},
                                                        "generated": 2, "uses": []}},
            "cones": {},
            "results": {},
            "top": [{"name": "Cslib.foo", "module": "CslibFrontier.Foundations.A",
                     "kind": "def", "refs": 3}],
            "unused": [{"name": 'Cslib."quoted",bar', "module": "CslibFrontier.Foundations.A",
                        "kind": "def"}],
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            out = Path(tmpdir)
            for theme in (style.LIGHT, style.DARK):
                style.setup(theme)
                plots_lean.declarations(H, out, (base_report, []))
                plots_lean.result_cones(H, out, (base_report, []))
                plots_lean.load_bearing(H, out, (base_report, []))
                plots_lean.load_bearing(H, out, ({**base_report, "top": []}, []))
                plots_lean.unused_definitions(H, out, (base_report, []))
            style.setup(style.LIGHT)
            with open(out / "unused-definitions.csv", newline="") as f:
                rows = list(csv.reader(f))
            self.assertEqual(rows, [["name", "kind", "module"],
                                    ['Cslib."quoted",bar', "def", "CslibFrontier.Foundations.A"]])


class PageData(unittest.TestCase):
    """The briefing's windows, on a two-commit history."""

    def setUp(self):
        info = lambda code, thm, imports=(): h.BlobInfo(code + 2, code, tuple(imports),
                                                         {"theorem": thm} if thm else {})
        self.blobs = {"a1": info(10, 1), "a2": info(14, 2), "b1": info(5, 0, ["CslibFrontier.Crypto.A"])}
        t0 = 1795000000
        self.H = type("FakeHistory", (), {})()
        self.H.blobs = self.blobs
        self.H.commits = [
            h.Commit("1" * 40, t0, "x", "feat: add A (#1)", [("CslibFrontier/Crypto/A.lean", "a1")]),
            h.Commit("2" * 40, t0 + 2 * 86400, "x", "feat: add B, grow A (#2)",
                     [("CslibFrontier/Crypto/A.lean", "a2"), ("CslibFrontier/Logics/B.lean", "b1")]),
        ]

    def test_changes_cover_only_the_window(self):
        import site_data as sd
        c = sd.changes(self.H, 1)
        self.assertEqual(c["commits"], 1)
        self.assertEqual(c["code"], 4 + 5)
        self.assertEqual(c["theorems"], 1)
        self.assertEqual(c["added"], [["CslibFrontier.Logics.B", 5]])
        self.assertEqual(c["grown"], [["CslibFrontier.Crypto.A", 4]])
        self.assertEqual(c["area_code"], {"Crypto": 4, "Logics": 5})
        self.assertEqual(c["largest"][0]["pr"], 2)

    def test_rolling_measures_before_and_after(self):
        import site_data as sd
        r = sd.rolling(self.H)
        self.assertEqual(r["1"]["lib_code"], 10)
        self.assertEqual(r["0"]["lib_code"], 19)
        self.assertEqual(r["0"]["modules"], 2)
        self.assertEqual(r["0"]["chain"], 2)
        self.assertEqual(r["commits"], {"1": 1, "7": 2})

    def test_embedded_json_cannot_close_its_script(self):
        import json
        import pages
        for payload in ({"s": "</script><b>"}, {"s": "<!-- <script>"}):
            encoded = pages._json(payload)
            self.assertNotIn("<", encoded)
            self.assertNotIn("</", encoded)
            self.assertEqual(json.loads(encoded), payload)


class PullRequests(unittest.TestCase):
    def setUp(self):
        info = lambda code: h.BlobInfo(code + 1, code, (), {})
        self.H = type("FakeHistory", (), {})()
        self.H.blobs = {"a": info(10), "b": info(30), "c": info(4)}
        t0 = 1795000000
        self.t0 = t0
        self.H.commits = [
            h.Commit("1" * 40, t0 + 100, "x", "feat(Crypto): add A (#5)",
                     [("CslibFrontier/Crypto/Primitives/A.lean", "a")]),
            h.Commit("2" * 40, t0 + 200, "x", "refactor: grow A, add B (#6)",
                     [("CslibFrontier/Crypto/Primitives/A.lean", "b"),
                      ("CslibFrontier/Logics/B.lean", "c")]),
        ]

    def raw(self, n, title, state, created, merged=None, closed=None):
        iso = lambda t: (__import__("datetime").datetime.fromtimestamp(t, __import__("datetime").timezone.utc)
                         .isoformat().replace("+00:00", "Z")) if t else None
        return {"number": n, "title": title, "state": state, "createdAt": iso(created),
                "mergedAt": iso(merged), "closedAt": iso(closed), "author": {"login": "a"},
                "additions": 3, "deletions": 1, "changedFiles": 1, "reviews": {"totalCount": 0},
                "commits": {"totalCount": 1}}

    def test_kinds(self):
        import prs
        self.assertEqual([prs.kind(t) for t in ("feat(X): y", "refactor: y", "perf(Z): y",
                                                 "fix: y", "doc: y", "")], [0, 1, 1, 2, 2, 2])

    def test_records_join_areas_through_the_squash_commit(self):
        import prs
        t0 = self.t0
        raw = [self.raw(5, "feat(Crypto): add A", "MERGED", t0, t0 + 100),
               self.raw(6, "refactor: grow A, add B", "MERGED", t0 + 50, t0 + 200),
               self.raw(7, "feat: open", "OPEN", t0 + 150)]
        recs = {r["n"]: r for r in prs.records(self.H, raw)}
        self.assertEqual((recs[5]["area"], recs[5]["sub"]), ("Crypto", "Crypto/Primitives"))
        # #6 changed A by 20 code lines and added B with 4: Crypto is its main area.
        self.assertEqual(recs[6]["area"], "Crypto")
        self.assertIsNone(recs[7]["area"])
        self.assertEqual([recs[n]["kind"] for n in (5, 6, 7)], [0, 1, 0])
        import numpy as np
        w = prs.wip(list(recs.values()), np.array([t0 + 60, t0 + 160, t0 + 300]))
        self.assertEqual(list(w), [2, 2, 1])
        self.assertEqual(list(prs.wip([], np.array([t0]))), [0])

    def test_zero_net_delta_leaves_area_unclassified(self):
        import prs
        info = lambda code: h.BlobInfo(code + 1, code, (), {})
        H = type("FakeHistory", (), {})()
        H.blobs = {"a1": info(10), "a2": info(10)}
        H.commits = [
            h.Commit("1" * 40, self.t0, "x", "feat: add A (#1)",
                     [("CslibFrontier/Crypto/A.lean", "a1")]),
            h.Commit("2" * 40, self.t0 + 60, "x", "refactor: rewrite A (#2)",
                     [("CslibFrontier/Crypto/A.lean", "a2")]),
        ]
        recs = {r["n"]: r for r in prs.records(H, [
            self.raw(1, "feat: add A", "MERGED", self.t0 - 10, self.t0),
            self.raw(2, "refactor: rewrite A", "MERGED", self.t0 + 10, self.t0 + 60),
        ])}
        self.assertEqual(recs[1]["area"], "Crypto")
        self.assertIsNone(recs[2]["area"])

    def test_short_and_empty_charts(self):
        import prs
        import streams
        import style
        t0 = 1795003200  # divisible by 6 * 3600 (21600)
        self.assertEqual(t0 % streams.STEP, 0)
        info = lambda code: h.BlobInfo(code + 1, code, (), {})
        H = type("FakeHistory", (), {})()
        H.blobs = {"a": info(0), "b": info(10)}
        H.commits = [h.Commit("1" * 40, t0, "x", "doc: init (#1)",
                              [("CslibFrontier/Crypto/A.lean", "a")])]
        with tempfile.TemporaryDirectory() as tmpdir:
            out = Path(tmpdir)
            style.setup(style.LIGHT)
            # streams: single commit on a 6h boundary + zero total_final code
            dates, rows = streams.series(H)
            self.assertEqual(len(dates), 1)
            self.assertEqual(rows, [{"Crypto": 0}])
            self.assertTrue(all(p.exists() for p in streams.streamgraph(H, out)))
            # streams: completely empty commit history
            H_empty = type("FakeHistory", (), {})()
            H_empty.blobs = {}
            H_empty.commits = []
            self.assertEqual(streams.series(H_empty), ([], []))
            self.assertTrue(all(p.exists() for p in streams.streamgraph(H_empty, out)))
            # waterfall & growth_vs_cleanup: empty, unmerged-only, 1-3 six-hour buckets
            self.assertTrue(all(p.exists() for p in prs.waterfall(H, out, [])))
            self.assertTrue(all(p.exists() for p in prs.growth_vs_cleanup(H, out, [])))
            unmerged = prs.records(H, [self.raw(1, "feat: open", "OPEN", t0)])
            self.assertTrue(all(p.exists() for p in prs.waterfall(H, out, unmerged)))
            for buckets in (1, 2, 3):
                raw = [self.raw(i + 1, "feat: p", "MERGED", t0 - 3600, t0 - (buckets - 1 - i) * 21600)
                       for i in range(buckets)]
                H_b = type("FakeHistory", (), {})()
                H_b.blobs = {"b": info(10)}
                H_b.commits = [h.Commit("1" * 40, t0, "x", "feat: p (#1)",
                                        [("CslibFrontier/Crypto/A.lean", "b")])]
                recs = prs.records(H_b, raw)
                self.assertTrue(all(p.exists() for p in prs.waterfall(H_b, out, recs)))
                self.assertTrue(all(p.exists() for p in prs.growth_vs_cleanup(H_b, out, recs)))

    def test_stream_series_follow_sub_areas(self):
        import streams
        dates, rows = streams.series(self.H)
        self.assertEqual(rows[-1], {"Crypto/Primitives": 30, "Logics": 4})


class PullRequestUpdates(unittest.TestCase):
    def test_update_replaces_and_adds_until_older(self):
        import github_prs as g
        pr = lambda n, c, u, title="t": {"number": n, "createdAt": c, "updatedAt": u, "title": title}
        previous = [pr(1, "2026-11-01", "2026-11-02"), pr(2, "2026-11-03", "2026-11-05", "old")]
        pages = [[pr(3, "2026-11-06", "2026-11-07"), pr(2, "2026-11-03", "2026-11-06", "new")],
                 [pr(1, "2026-11-01", "2026-11-02")],  # not newer: stop here
                 [pr(9, "2026-10-01", "2026-10-02")]]  # never reached
        seen = []

        def fake_pages(query, repo, tok):
            for page in pages:
                seen.append(page)
                yield page
        orig = g._pages
        g._pages = fake_pages
        try:
            out = g.update(previous, tok="x")
        finally:
            g._pages = orig
        self.assertEqual([(p["number"], p["title"]) for p in out], [(1, "t"), (2, "new"), (3, "t")])
        self.assertEqual(len(seen), 2)

    def test_update_sends_recent_query_via_post_and_retries(self):
        import http.client
        import github_prs as g

        pr = lambda n, c, u, title="t": {"number": n, "createdAt": c, "updatedAt": u, "title": title}
        previous = [pr(1, "2026-11-01T00:00:00Z", "2026-11-02T00:00:00Z"),
                    pr(2, "2026-11-03T00:00:00Z", "2026-11-05T12:00:00Z", "old")]
        calls = []
        responses = iter([
            http.client.RemoteDisconnected("drop"),
            {"data": None},
            {"data": {"repository": {"pullRequests": {
                "pageInfo": {"hasNextPage": True, "endCursor": "c1"},
                # PR 4 updated within the 30-min overlap window (11:45 >= 11:30); PR 3 is new.
                "nodes": [pr(3, "2026-11-06T00:00:00Z", "2026-11-06T01:00:00Z"),
                          pr(4, "2026-11-05T00:00:00Z", "2026-11-05T11:45:00Z")],
            }}}},
            {"data": {"repository": {"pullRequests": {
                "pageInfo": {"hasNextPage": True, "endCursor": "c2"},
                "nodes": [pr(1, "2026-11-01T00:00:00Z", "2026-11-02T00:00:00Z")],
            }}}},
        ])

        def fake_post(body, tok):
            calls.append((body, tok))
            nxt = next(responses)
            if isinstance(nxt, BaseException):
                raise nxt
            return nxt

        with mock.patch.object(g, "_post", side_effect=fake_post), \
             mock.patch.object(g.time, "sleep"):
            out = g.update(previous, tok="secret")
        self.assertEqual([p["number"] for p in out], [1, 2, 4, 3])
        self.assertEqual(len(calls), 4)
        for body, tok in calls:
            self.assertEqual(body["query"], g.RECENT)
            self.assertNotEqual(body["query"], g.QUERY)
            self.assertIn("UPDATED_AT, direction: DESC", body["query"])
            self.assertEqual(tok, "secret")
        fetch_calls = []
        fetch_resp = {"data": {"repository": {"pullRequests": {
            "pageInfo": {"hasNextPage": False, "endCursor": None},
            "nodes": [pr(1, "2026-11-01T00:00:00Z", "2026-11-02T00:00:00Z")],
        }}}}
        with mock.patch.object(g, "_post", side_effect=lambda b, t: (fetch_calls.append(b), fetch_resp)[1]):
            self.assertEqual(len(g.fetch(tok="secret")), 1)
        self.assertEqual(fetch_calls[0]["query"], g.QUERY)

    def test_update_without_stamps_refetches(self):
        import github_prs as g
        orig = g.fetch
        g.fetch = lambda repo, tok: ["full"]
        try:
            self.assertEqual(g.update([{"number": 1, "createdAt": "x"}], tok="x"), ["full"])
        finally:
            g.fetch = orig


class AtlasLayout(unittest.TestCase):
    def test_atlas_uses_nested_layout_and_caches(self):
        import atlas
        import evolution as ev
        info = lambda code, imps=(): h.BlobInfo(code + 1, code, tuple(imps), {})
        H = type("FakeHistory", (), {})()
        H.blobs = {"a": info(10), "b": info(20, ("CslibFrontier.Crypto.A",))}
        H.commits = [
            h.Commit("1" * 40, 1795000000, "x", "feat: add (#1)",
                     [("CslibFrontier/Crypto/A.lean", "a"),
                      ("CslibFrontier/Logics/B.lean", "b")]),
        ]
        with mock.patch.object(ev, "layout", side_effect=AssertionError("evolution.layout called")):
            R = atlas.Atlas(H, 320, 180)
        self.assertEqual(R.mods, ["CslibFrontier.Crypto.A", "CslibFrontier.Logics.B"])
        st = ev.State(H)
        st.apply(H.commits[0])
        st.refresh()
        img = R.draw(1795000000, st, smooth=1)
        self.assertEqual(img.size, (320, 180))
        # Cached layout avoids recomputing on a second Atlas call when blobs expose fingerprint.
        class CachedBlobs(dict):
            fingerprint = "1-test"
        H.blobs = CachedBlobs(H.blobs)
        with tempfile.TemporaryDirectory() as tmpdir, \
             mock.patch.object(h, "HERE", Path(tmpdir)), \
             mock.patch.object(ev, "layout", side_effect=AssertionError("evolution.layout called")):
            pos1 = atlas.nested_layout(H)
            with mock.patch("networkx.spring_layout", side_effect=AssertionError("uncached")):
                pos2 = atlas.nested_layout(H)
            self.assertEqual(pos1, pos2)


class AreaPaletteAndTokens(unittest.TestCase):
    def test_twelve_areas_match_style_and_css_tokens(self):
        import re
        import style
        expected = [
            "Computability", "Foundations", "Algorithms", "Crypto", "Logics",
            "DataStructure", "Probability", "GameTheory", "MachineLearning",
            "Languages", "Tactic", "Privacy",
        ]
        self.assertEqual(h.AREAS, expected)
        self.assertEqual(len(style.LIGHT.series), len(expected))
        self.assertEqual(len(style.DARK.series), len(expected))
        self.assertEqual(len(set(style.LIGHT.series)), len(expected))
        self.assertEqual(len(set(style.DARK.series)), len(expected))
        lc_map = style.area_colors(style.LIGHT)
        dc_map = style.area_colors(style.DARK)
        self.assertEqual(set(lc_map), set(expected) | {h.OTHER})
        self.assertEqual(set(dc_map), set(expected) | {h.OTHER})
        css = (Path(__file__).resolve().parent / "site" / "viz.css").read_text()
        for idx, (lhex, dhex) in enumerate(zip(style.LIGHT.series, style.DARK.series), 1):
            self.assertRegex(css, rf"--s{idx}:\s*{re.escape(lhex)}\b")
            self.assertRegex(css, rf"--s{idx}:\s*{re.escape(dhex)}\b")


class RepoMetadataAndTrust(unittest.TestCase):
    def test_bib_parsing_citations_links_and_edition_notes(self):
        import repo_meta as rm
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "references.bib").write_text(
                "@article{Regev2009,\n"
                "  author = {Regev, Oded},\n"
                "  title = {On Lattices, Learning with Errors, and {Quantum} Computation},\n"
                "  journal = {Journal of the {ACM}},\n"
                "  year = {2009},\n"
                "  doi = {10.1145/1568318.1568324},\n"
                "  eprint = {quant-ph/0505123},\n"
                "  archivePrefix = {arXiv},\n"
                "  note = {Locators follow author's version of May 2, 2009}\n"
                "}\n\n"
                "@inproceedings{Goles1985,\n"
                "  author = {Goles, Eric and Fogelman-Souli{\\'e}, Fran{\\c{c}}oise and Pellegrin, Didier},\n"
                "  title = {Decreasing Energy Functions--A Survey},\n"
                "  booktitle = {CRYPTO},\n"
                "  year = {1985},\n"
                "  note = {Locators follow ePrint 2020/123, https://example.org/paper.pdf}\n"
                "}\n"
            )
            bib = rm.parse_bib(repo)
            self.assertEqual(set(bib), {"Regev2009", "Goles1985"})
            r = bib["Regev2009"]
            self.assertEqual(r["line"], 1)
            self.assertEqual(r["authors"], "Oded Regev")
            self.assertEqual(r["year"], "2009")
            self.assertEqual(r["venue"], "Journal of the ACM")
            self.assertEqual(r["doi"], "10.1145/1568318.1568324")
            self.assertEqual(r["arxiv"], "quant-ph/0505123")
            self.assertEqual(r["ref"], "ref_Regev2009")
            self.assertIn("May 2, 2009", r["note"])
            g = bib["Goles1985"]
            self.assertEqual(g["authors"], "Goles, Fogelman-Soulié & Pellegrin")
            self.assertIn("–", g["title"])
            self.assertEqual(g["iacr"], "2020/123")
            self.assertEqual(r["file"], "references.bib")

    def test_bib_sharded_loading_and_duplicate_key_rejection(self):
        import repo_meta as rm
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "references.bib").write_text(
                "@article{Middle2020,\n  author = {Miller, Ada},\n  title = {Middle},\n  year = {2020}\n}\n",
                encoding="utf-8",
            )
            bib_dir = repo / "bib"
            bib_dir.mkdir()
            (bib_dir / "crypto.bib").write_text(
                "@article{Zeta2025,\n  author = {Zhang, Bo},\n  title = {Zeta},\n  year = {2025}\n}\n",
                encoding="utf-8",
            )
            (bib_dir / "complexity.bib").write_text(
                "@article{Alpha2024,\n  author = {Alon, Noga},\n  title = {Alpha},\n  year = {2024}\n}\n",
                encoding="utf-8",
            )
            bib = rm.parse_bib(repo)
            self.assertEqual(list(bib), ["Alpha2024", "Middle2020", "Zeta2025"])
            self.assertEqual(bib["Alpha2024"]["file"], "bib/complexity.bib")
            self.assertEqual(bib["Middle2020"]["file"], "references.bib")
            self.assertEqual(bib["Zeta2025"]["file"], "bib/crypto.bib")

            (bib_dir / "dup.bib").write_text(
                "@article{middle2020,\n  author = {Dup},\n  title = {Dup},\n  year = {2020}\n}\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "Duplicate BibTeX key `middle2020`"):
                rm.parse_bib(repo)
            (bib_dir / "dup.bib").unlink()
            outside = repo / "outside.bib"
            outside.write_text("@article{Out2026,\n  title = {Out},\n  year = {2026}\n}\n", encoding="utf-8")
            (bib_dir / "link.bib").symlink_to(outside)
            self.assertNotIn("Out2026", rm.parse_bib(repo))

    def test_bib_corporate_authors_tex_math_boundaries_and_live_bib(self):
        import repo_meta as rm
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "references.bib").write_text(
                "@techreport{NIST203,\n"
                "  author = {{National Institute of Standards and Technology}},\n"
                "  title = {Module-Lattice {KEM} \\texttt{ML-KEM}},\n"
                "  year = {2024}\n}\n"
                "@article{MITHardness,\n"
                "  author = {{MIT Hardness Group} and Brunner, Josh and Demaine, Erik D. and Frei, Fabian},\n"
                "  title = {Tree Evaluation in {$O(\\log n \\cdot \\log\\log n)$} and {$\\omega \\le 9/4$}},\n"
                "  year = {2026}\n}\n"
                "@article{BoruvkaLupanov,\n"
                "  author = {Bor{\\r{u}}vka, Otakar and {\\L}ukasiewicz, Jan and Erd{\\H{o}}s, P{\\'a}l},\n"
                "  title = {Basis $\\wedge$, $\\vee$, $\\neg$, {NP}$^A \\cap$ co{NP}$^A$, "
                "$\\exists\\mathbb{R}$, $\\{0, \\ldots, n\\}$, and \\mathcal{P}\\textsubscript{2}\\textsuperscript{n}},\n"
                "  year = {1926}\n}\n"
            )
            bib = rm.parse_bib(repo)
            self.assertEqual(
                bib["NIST203"]["authors"],
                "National Institute of Standards and Technology",
            )
            self.assertEqual(bib["NIST203"]["title"], "Module-Lattice KEM ML-KEM")
            self.assertEqual(
                bib["MITHardness"]["authors"],
                "MIT Hardness Group, Brunner, Demaine et al.",
            )
            self.assertEqual(
                bib["MITHardness"]["title"],
                "Tree Evaluation in O(log n · log log n) and ω ≤ 9/4",
            )
            self.assertEqual(bib["BoruvkaLupanov"]["authors"], "Borůvka, Łukasiewicz & Erdős")
            self.assertEqual(
                bib["BoruvkaLupanov"]["title"],
                "Basis ∧, ∨, ¬, NP^A ∩ coNP^A, ∃ℝ, {0, …, n}, and P₂ⁿ",
            )
        # A styling command whose argument holds brace groups is unwrapped, not left as `\emph`.
        self.assertEqual(
            rm.clean_tex(r'Reprinted in \emph{The Collected Works of J. Richard B{\"u}chi}, 1990'),
            "Reprinted in The Collected Works of J. Richard Büchi, 1990",
        )
        self.assertEqual(rm.clean_tex(r"\emph{A {B {C}} \textbf{d {E}} f}"), "A B C d E f")
        # Math accents and `\pmod` are rendered, not left as control words.
        self.assertEqual(
            rm.clean_tex(r"Learning {DNF} in Time $2^{\tilde{O}(n^{1/3})}$"),
            "Learning DNF in Time 2^Õ(n^1/3)",
        )
        self.assertEqual(rm.clean_tex(r"Bounding $\bar{d}$-Distance"), "Bounding d\u0304-Distance")
        self.assertEqual(rm.clean_tex(r"$x^m + y^m \equiv z^m \pmod p$"), "x^m + y^m ≡ z^m (mod p)")
        self.assertEqual(rm.clean_tex(r"$a \bmod n$, $\widehat{f g}$, $a \dots b$"), "a mod n, f g, a … b")
        # Verify the repository's entire `references.bib` parses with zero corrupted macros.
        live_repo = Path(__file__).resolve().parents[2]
        if (live_repo / "references.bib").is_file():
            live_bib = rm.parse_bib(live_repo)
            self.assertGreater(len(live_bib), 100)
            for key, entry in live_bib.items():
                for fld in ("authors", "title", "venue", "note"):
                    val = entry.get(fld, "")
                    self.assertNotIn("\\", val, f"uncleaned TeX command in {key}.{fld}: {val!r}")
                    for bad in ("łog", "ømega", "łdots", "łambda", "Standards & Technology"):
                        self.assertNotIn(bad, val, f"corrupted TeX in {key}.{fld}: {val!r}")

    def test_registry_source_scan_assumptions_and_honest_badges(self):
        import repo_meta as rm
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontierResults" / "Entries").mkdir(parents=True)
            (repo / "CslibFrontierResults" / "Entries" / "Sample.lean").write_text(
                "import CslibFrontierResults.Registry\n"
                "import CslibFrontier.Crypto.Sample\n\n"
                'register_result "dh-kem" where\n'
                '  title := "DH-KEM is \\\n    IND-CCA secure"\n'
                '  topic := "cryptography"\n'
                "  sources := [\n"
                '    { paper := KL20, theorem := "Theorem 12.22", locator := "p. 435" }\n'
                "  ]\n"
                "  theorems := [Cslib.Crypto.GapCDH.dhKEM]\n"
                "  corollaries := [Cslib.Crypto.dhKEM_cor]\n"
                "  review := .externalAgentReviewed\n"
                '  reviewNote := "Checked by external reviewer"\n'
                '  scope := "Standard ROM."\n\n'
                'register_result "orig-thm" where\n'
                '  title := "Original separation"\n'
                '  topic := "circuit complexity"\n'
                "  original := true\n"
                "  sources := []\n"
                "  theorems := [Cslib.Circuits.orig]\n"
                '  scope := "Mentions review := .humanReviewed in prose."\n'
            )
            reg = rm.scan_registry_sources(repo)
            self.assertEqual(set(reg), {"dh-kem", "orig-thm"})
            dh = reg["dh-kem"]
            self.assertEqual(dh["title"], "DH-KEM is IND-CCA secure")
            self.assertEqual(dh["registry_file"], "CslibFrontierResults/Entries/Sample.lean")
            self.assertEqual(dh["registry_line"], 4)
            self.assertEqual(reg["orig-thm"]["review_status"], "recorded")
            self.assertEqual(dh["review_status"], "external_agent_reviewed")
            self.assertEqual(dh["review_note"], "Checked by external reviewer")
            self.assertEqual(dh["corollaries"], ["Cslib.Crypto.dhKEM_cor"])
            # Agent checks are NEVER classified as human review (AGENTS.md).
            srcs = [["KL20", "Theorem 12.22", "p. 435"]]
            self.assertEqual(rm.classify_review(dh, srcs), "external_agent")
            mixed = [*srcs, ["Earlier", "Theorem 1", "unverified"]]
            self.assertEqual(rm.classify_review(dh, mixed), "external_agent")
            self.assertFalse(rm.locators_complete(mixed))
            self.assertFalse(rm.locators_complete([["KL20", "not verified", "p. 123"]]))
            self.assertEqual(rm.classify_review({"review_status": "agent_reviewed"}, srcs), "agent")
            self.assertEqual(rm.classify_review({"review_status": "human_reviewed"}, srcs), "human")
            self.assertEqual(rm.classify_review({"review_status": "recorded"}, srcs), "recorded_located")
            self.assertEqual(
                rm.classify_review({"review_status": "recorded"}, [["KL20", "", ""]]),
                "recorded_unverified",
            )
            self.assertEqual(rm.classify_review(reg["orig-thm"], []), "original")

            # Assumptions parsing: dot-notation match in Crypto vs. zero false positive on "SIS" epidemic!
            ass_dir = repo / "manual" / "programs-crypto-and-probability"
            ass_dir.mkdir(parents=True)
            (ass_dir / "assumptions.md").write_text(
                "## Group\n\n"
                "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
                "|---|---|---|---|---|\n"
                "| `DecodablePrimeOrderGroupFamily.GapCDH` | standard | [KL20] p. 434 | Any setup. | "
                "[GapTest.lean](../../CslibFrontierTests/Crypto/GapTest.lean) `not_gapCDH` |\n"
                "| `SIS` | standard | [Ajtai1996] p. 4 (locator not verified) | l_inf. | — |\n"
                "| `TotientHard` | novel | — | Equivalent to factoring. | — |\n"
            )
            ass = rm.parse_assumptions(repo)
            self.assertEqual(len(ass), 3)
            matched = rm.match_assumptions(
                ass, "Crypto.Sample", "cryptography", "Standard ROM.",
                ["theorem dhKEM {F : DecodablePrimeOrderGroupFamily} (h : F.GapCDH setup) : Secure"],
            )
            self.assertEqual([m["name"] for m in matched], ["DecodablePrimeOrderGroupFamily.GapCDH"])
            self.assertTrue(matched[0]["locator_verified"])
            self.assertEqual(matched[0]["nonvacuity_file"], "CslibFrontierTests/Crypto/GapTest.lean")
            self.assertEqual(matched[0]["nonvacuity_decl"], "not_gapCDH")
            # Non-crypto epidemic paper mentioning "SIS" must NOT match lattice `Cslib.Crypto.SIS`.
            false_pos = rm.match_assumptions(
                ass, "GameTheory.NetworkContagion", "game theory",
                "SIS contagion model threshold.", ["theorem sis_eq (SIS : Nat) : SIS = SIS"],
            )
            self.assertEqual(false_pos, [])

            # All 7 execution models classify cleanly.
            self.assertEqual(rm.classify_model("Algorithms.WordRAM.DFS", "algorithms", "", []), "Word RAM")
            self.assertEqual(rm.classify_model("Crypto.Sample", "cryptography", "", []), "ProbComp / Crypto")
            self.assertEqual(rm.classify_model("Computability.QueryComplexity.A", "query complexity", "", []), "FreeM Query")
            self.assertEqual(rm.classify_model("Computability.Circuit.A", "circuit complexity", "", []), "Circuit")
            self.assertEqual(rm.classify_model("Computability.Complexity.CookLevin", "NP-completeness", "", []), "Multi-tape TM")
            self.assertEqual(rm.classify_model("Algorithms.Lean.Sort", "algorithms", "", []), "Executable Lean")
            self.assertEqual(rm.classify_model("GameTheory.Nash", "game theory", "", []), "Mathematical")

    def test_api_docs_db_overlay_and_end_to_end_pages_build(self):
        import json
        import re
        import sqlite3
        import pages
        import site_data as sd
        import style
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            repo = tmp / "repo"
            out = tmp / "site"
            git = lambda *args: subprocess.run(
                ["git", "-C", str(repo), *args], check=True, capture_output=True, text=True,
                env={"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@e",
                     "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@e",
                     "HOME": tmpdir, "PATH": "/usr/bin:/bin"})
            (repo / "CslibFrontier" / "GameTheory" / "Auction").mkdir(parents=True)
            (repo / "CslibFrontier" / "Algorithms" / "WordRAM").mkdir(parents=True)
            (repo / "CslibFrontierTests" / "GameTheory" / "Auction").mkdir(parents=True)
            (repo / "CslibFrontierResults" / "Entries").mkdir(parents=True)
            (repo / "guide" / "CslibFrontierGuide").mkdir(parents=True)
            (repo / "results").mkdir(parents=True)
            git("init", "-q")

            (repo / "CslibFrontier" / "GameTheory" / "Auction" / "VCG.lean").write_text(
                "/-!\n# VCG mechanism\n\nVickrey–Clarke–Groves truthfulness for finite auctions.\n-/\n"
                "namespace Cslib.GameTheory\n\n"
                "/-- **VCG truthfulness:** truthful bidding is dominant. -/\n"
                "theorem vcg_truthful (n : Nat := 1) : n = n := rfl\n\n"
                "end Cslib.GameTheory\n"
            )
            (repo / "CslibFrontier" / "Algorithms" / "WordRAM" / "BidSort.lean").write_text(
                "import CslibFrontier.GameTheory.Auction.VCG\n"
                "/-!\n# Bid sorting on the word RAM\n\nLinear-time bucket sort for auction bids.\n-/\n"
                "namespace Cslib.Algorithms.WordRAM\n\n"
                "/-- Sorts bids in O(n) word-RAM steps. -/\n"
                "theorem bidSort_spec : True := trivial\n\n"
                "end Cslib.Algorithms.WordRAM\n"
            )
            (repo / "CslibFrontierTests" / "GameTheory" / "Auction" / "VCG.lean").write_text(
                "import CslibFrontier.GameTheory.Auction.VCG\n"
            )
            (repo / "guide" / "CslibFrontierGuide" / "Auctions.lean").write_text(
                "import VersoManual\n"
                "import CslibFrontier.GameTheory.Auction.VCG\n"
                '#doc (Manual) "Auction Mechanisms" =>\n%%%\ntag := "auction-mechanisms"\n%%%\n'
                "See {name}`Cslib.GameTheory.vcg_truthful`.\n"
            )
            (repo / "references.bib").write_text(
                "@book{NRTV2007,\n  author = {Nisan, Noam and Roughgarden, Tim},\n"
                "  title = {Algorithmic Game Theory},\n  year = {2007},\n  publisher = {CUP}\n}\n"
            )
            (repo / "CslibFrontierResults" / "Entries" / "VCG.lean").write_text(
                "import CslibFrontierResults.Registry\n"
                "import CslibFrontier.GameTheory.Auction.VCG\n"
                'register_result "vcg-truthful" where\n'
                '  title := "VCG is dominant-strategy truthful"\n'
                '  topic := "mechanism design"\n'
                '  sources := [{ paper := NRTV2007, theorem := "Theorem 9.18", locator := "p. 217" }]\n'
                "  theorems := [Cslib.GameTheory.vcg_truthful]\n"
                '  scope := "Finite bidder set."\n'
            )
            (repo / "CslibFrontierResults" / "Entries" / "BidSort.lean").write_text(
                "import CslibFrontierResults.Registry\n"
                "import CslibFrontier.Algorithms.WordRAM.BidSort\n"
                'register_result "bid-sort" where\n'
                '  title := "Word-RAM bid sort"\n'
                '  topic := "algorithms"\n'
                '  sources := [{ paper := NRTV2007, theorem := unverified, locator := unverified }]\n'
                "  theorems := [Cslib.Algorithms.WordRAM.bidSort_spec]\n"
                '  scope := "WordRAM linear time."\n'
            )
            # Add an ambiguous short name `gap_pos` across both modules to test disambiguation.
            with (repo / "CslibFrontier" / "GameTheory" / "Auction" / "VCG.lean").open("a") as fh:
                fh.write("\ntheorem gap_pos : 0 < 1 := Nat.zero_lt_one\n")
            with (repo / "CslibFrontier" / "Algorithms" / "WordRAM" / "BidSort.lean").open("a") as fh:
                fh.write("\ntheorem gap_pos : 0 < 2 := Nat.zero_lt_succ 1\n")
            (repo / "results" / "nrtv-2007.md").write_text(
                "## Chapter 9: Mechanism Design\n\n"
                "| Item | Kind | Page | Disposition & Lean Mapping |\n|---|---|---|---|\n"
                "| 9.18, VCG | Theorem | 217 | **Covered.** `vcg_truthful`, `gap_pos`. |\n"
                "| 9.19, Ambiguous | Lemma | 218 | **Covered.** `gap_pos`. |\n"
            )
            (repo / "results" / "katz-lindell-2020.md").write_text(
                "## Chapter 3: Private-Key Encryption\n\n"
                "| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |\n"
                "|---|---|---|---|\n"
                "| Thm. 3.33, CTR mode | Theorem | §3.6.3, p. 93 | **Covered.** PRF case. |\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "feat: add VCG and BidSort (#1)")

            # Optional read-only `api-docs.db` with a docstring override check.
            from contextlib import closing
            db_path = repo / "docbuild" / ".lake" / "build" / "api-docs.db"
            db_path.parent.mkdir(parents=True)
            with closing(sqlite3.connect(db_path)) as db, db:
                db.executescript(
                    "CREATE TABLE modules (name TEXT PRIMARY KEY, source_url TEXT);"
                    "CREATE TABLE name_info (module_name TEXT, position INT, kind TEXT, name TEXT, render INT);"
                    "CREATE TABLE declaration_ranges (module_name TEXT, position INT, start_line INT);"
                    "CREATE TABLE declaration_markdown_docstrings (module_name TEXT, position INT, text TEXT);"
                )
                db.execute("INSERT INTO modules VALUES ('CslibFrontier.GameTheory.Auction.VCG', 'u')")
                db.execute("INSERT INTO name_info VALUES ('CslibFrontier.GameTheory.Auction.VCG', 0, 'theorem', 'Cslib.GameTheory.vcg_truthful', 1)")
                db.execute("INSERT INTO declaration_ranges VALUES ('CslibFrontier.GameTheory.Auction.VCG', 0, 8)")
                db.execute("INSERT INTO declaration_markdown_docstrings VALUES ('CslibFrontier.GameTheory.Auction.VCG', 0, 'VCG is dominant-strategy truthful.')")

            H = h.History(repo, cache=tmp / "blobs.jsonl.gz")
            stats_sample = {
                "schema": 1,
                "tokei": "tokei 12.1.2",
                "head": H.commits[-1].sha,
                "categories": [
                    {"id": "library", "label": "Library"},
                    {"id": "tests", "label": "Tests"},
                ],
                "snapshots": [{
                    "date": "2026-11-30",
                    "commit": H.commits[-1].sha,
                    "categories": {
                        "library": {"code": 12, "comments": 8, "blanks": 4, "files": 2},
                        "tests": {"code": 1, "comments": 0, "blanks": 0, "files": 1},
                    },
                }],
            }
            style.setup(style.LIGHT)
            written = pages.build(
                out, H, None, [], ["Growth"], "https://github.com/o/r",
                stats_data=stats_sample,
            )
            names = {p.name for p in written}
            self.assertEqual(
                names,
                {"index.html", "modules.html", "results.html", "textbooks.html",
                 "standards.html", "areas.html", "architecture.html", "atlas.html",
                 "quality.html", "search-index.json"},
            )
            load_payload = lambda fn: json.loads(
                re.search(r'<script id="data" type="application/json">(.*?)</script>',
                          (out / fn).read_text(), re.S).group(1)
            )
            # Verify index Tokei summary.
            idx_p = load_payload("index.html")
            self.assertEqual(idx_p["tokei"]["totals"]["code"], 13)
            self.assertEqual(idx_p["tokei"]["totals"]["lines"], 25)
            self.assertEqual(idx_p["headline"]["results"], 2)
            self.assertEqual(idx_p["headline"]["standards"], 0)

            # Verify results: signatures (with nested `:=` intact!), api-docs.db docstring,
            # bib, guide, test, review, model, and module-import fallback DAG.
            res_p = load_payload("results.html")["results"]
            by_id = {r["id"]: r for r in res_p["results"]}
            vcg = by_id["vcg-truthful"]
            self.assertEqual(vcg["area"], "GameTheory")
            self.assertEqual(vcg["review"], "recorded_located")
            self.assertEqual(vcg["registry_file"], "CslibFrontierResults/Entries/VCG.lean")
            self.assertEqual(vcg["registry_line"], 3)
            self.assertIn("theorem vcg_truthful (n : Nat := 1) : n = n", vcg["theorem_details"][0]["sig"])
            self.assertEqual(vcg["theorem_details"][0]["doc"], "VCG is dominant-strategy truthful.")
            self.assertEqual(res_p["bib"]["NRTV2007"]["ref"], "ref_NRTV2007")
            self.assertEqual(res_p["guides"][vcg["guides"][0]]["url"],
                             "guide/Auction-Mechanisms/#auction-mechanisms")
            self.assertEqual(vcg["tests"], ["CslibFrontierTests/GameTheory/Auction/VCG.lean"])
            self.assertEqual(vcg["used_by"], ["bid-sort"])
            bs = by_id["bid-sort"]
            self.assertEqual(bs["model"], "Word RAM")
            self.assertEqual(bs["review"], "recorded_unverified")
            self.assertEqual(bs["deps"], ["vcg-truthful"])

            # Verify textbooks declaration link mapping: unique global link works, ambiguous
            # short name `gap_pos` is NOT globally guessed (so 9.19 stays safely unlinked), while
            # 9.18 disambiguates `gap_pos` through its linked VCG result module!
            tb_p = load_payload("textbooks.html")["textbooks"]
            self.assertEqual(tb_p["summary"]["total"], 2)
            self.assertEqual([b["key"] for b in tb_p["books"]], ["nrtv"])
            [katz_index] = tb_p["citation_indexes"]
            self.assertEqual(katz_index["bib_key"], "KatzLindell2020")
            self.assertNotIn("summary", katz_index)
            [katz_row] = katz_index["rows"]
            self.assertEqual(katz_row[tb_p["row_fields"].index("id")], "Thm. 3.33")
            self.assertEqual(katz_row[tb_p["row_fields"].index("page")], "§3.6.3, p. 93")
            self.assertEqual(list(idx_p["audit_totals"]), ["nrtv"])
            self.assertEqual(
                tb_p["decl_links"]["vcg_truthful"],
                ["CslibFrontier.GameTheory.Auction.VCG", "Cslib.GameTheory.vcg_truthful"],
            )
            self.assertNotIn("gap_pos", tb_p["decl_links"])
            self.assertNotIn("nrtv:9.19:gap_pos", tb_p["decl_links"])
            self.assertEqual(
                tb_p["decl_links"]["nrtv:9.18:gap_pos"],
                ["CslibFrontier.GameTheory.Auction.VCG", "gap_pos"],
            )

            # Verify atlas compact representation round-trips module names and cross-subarea arcs.
            at_p = load_payload("atlas.html")["atlas"]
            self.assertEqual(len(at_p["mods"]), 2)
            self.assertEqual(len(at_p["arcs"]), 1)

            # Verify search-index.json uses root-relative `viz/...` URLs and supported kinds
            # (area entries emit `"kind": "Page"`, never `"Area"`).
            sidx = json.loads((out / "search-index.json").read_text())
            self.assertTrue(all(row["url"].startswith("viz/") for row in sidx))
            self.assertNotIn("Area", {row["kind"] for row in sidx})
            gt_entry = next(r for r in sidx if r["url"] == "viz/areas.html#area=GameTheory")
            self.assertEqual(gt_entry["kind"], "Page")
            self.assertIn("viz/atlas.html", {row["url"] for row in sidx})
            self.assertIn("viz/quality.html", {row["url"] for row in sidx})
            # Verify quality.html module short keys match modules.html `name` column.
            mod_p = load_payload("modules.html")["modules"]
            mod_names = {row[mod_p["fields"].index("name")] for row in mod_p["rows"]}
            qual_p = load_payload("quality.html")["quality"]
            for hub in qual_p["topology"]["top_hubs"]:
                self.assertIn(hub["module"].removeprefix("CslibFrontier."), mod_names)
            self.assertIn("viz/textbooks.html#book=nrtv", {row["url"] for row in sidx})
            katz_book = next(r for r in sidx if r["url"] == "viz/textbooks.html#book=katz-lindell")
            self.assertEqual(katz_book["subtitle"], "Citation index · 1 indexed item")
            self.assertIn("KatzLindell2020", katz_book["keywords"])


class ResultDependencyDAG(unittest.TestCase):
    def test_transitive_reduction_and_reverse_dependents(self):
        import site_data as sd
        # Diamond + chain: d -> {c, b, a}, c -> {b, a}, b -> {a}, a -> {}; plus mutual cycle x <-> y.
        raw = {
            "a": [],
            "b": ["a"],
            "c": ["a", "b"],
            "d": ["a", "b", "c", "d"],
            "x": ["y"],
            "y": ["x"],
        }
        d_deps, d_used, t_deps, t_used = sd.transitive_reduction(raw)
        self.assertEqual(d_deps["a"], [])
        self.assertEqual(d_deps["b"], ["a"])
        self.assertEqual(d_deps["c"], ["b"])
        self.assertEqual(d_deps["d"], ["c"])
        self.assertEqual(d_used["a"], ["b"])
        self.assertEqual(d_used["b"], ["c"])
        self.assertEqual(d_used["c"], ["d"])
        self.assertEqual(d_used["d"], [])
        self.assertEqual((t_deps["d"], t_used["a"]), (3, 3))
        # Mutual cycle keeps both edges; long 6-cycle also reaches full transitive closure.
        self.assertEqual((d_deps["x"], d_deps["y"]), (["y"], ["x"]))
        cyc6 = {f"c{i}": [f"c{(i + 1) % 6}"] for i in range(6)}
        _, _, t6_deps, t6_used = sd.transitive_reduction(cyc6)
        self.assertTrue(all(v == 5 for v in t6_deps.values()))
        self.assertTrue(all(v == 5 for v in t6_used.values()))

    def test_lean_decls_records_depends_on_results(self):
        import os
        import shutil
        import lean_census as lc
        if not shutil.which("lake"):
            self.skipTest("lake not installed (PR workflow skips Lean)")
        repo = Path(__file__).resolve().parents[2]
        if not (repo / ".lake" / "packages").is_dir():
            self.skipTest("Lake packages not materialized")
        exe = lc.compile_census(repo)
        lean_bin = subprocess.run(
            ["lake", "env", "which", "lean"], cwd=repo, check=True, capture_output=True, text=True
        ).stdout.strip()
        with tempfile.TemporaryDirectory() as tmpdir:
            fix = Path(tmpdir)
            (fix / "Fix").mkdir()
            (fix / "Fix" / "A.lean").write_text("theorem thmA : True := trivial\n")
            (fix / "Fix" / "B.lean").write_text(
                "import Fix.A\ntheorem helper : True := thmA\ntheorem thmB : True := helper\n"
            )
            (fix / "Fix" / "C.lean").write_text("import Fix.B\ntheorem thmC : True := thmB\n")
            env = {**os.environ, "LEAN_PATH": str(fix)}
            for name in ("A", "B", "C"):
                subprocess.run(
                    [lean_bin, "-R", str(fix), "-o", str(fix / "Fix" / f"{name}.olean"),
                     str(fix / "Fix" / f"{name}.lean")],
                    check=True, env=env, capture_output=True,
                )
            reqs = "Fix.A\nFix.B\nFix.C\nheadline r-a thmA\nheadline r-b thmB\nheadline r-c thmC\n"
            proc = subprocess.run(
                [str(exe), str(fix)], input=reqs, check=True, capture_output=True, text=True,
            )
            import json
            import site_data as sd
            cones = json.loads(proc.stdout.strip().splitlines()[-1])["cones"]
            self.assertEqual(cones["r-a"]["depends_on_results"], [])
            self.assertEqual(cones["r-b"]["depends_on_results"], ["r-a"])
            self.assertEqual(cones["r-c"]["depends_on_results"], ["r-a", "r-b"])
            d_deps, d_used, t_deps, t_used = sd.transitive_reduction(
                {k: v["depends_on_results"] for k, v in cones.items()}
            )
            self.assertEqual(d_deps, {"r-a": [], "r-b": ["r-a"], "r-c": ["r-b"]})
            self.assertEqual(d_used, {"r-a": ["r-b"], "r-b": ["r-c"], "r-c": []})
            self.assertEqual((t_deps["r-c"], t_used["r-a"]), (2, 2))


class Squarify(unittest.TestCase):
    def test_areas_are_proportional_and_inside(self):
        vals = [50, 20, 13, 10, 5, 1, 1]
        rects = squarify(vals, 0, 0, 6, 4)
        total = sum(vals)
        for v, (x, y, w, hh) in zip(vals, rects):
            self.assertAlmostEqual(w * hh, v / total * 24, places=6)
            self.assertGreaterEqual(x, -1e-9)
            self.assertGreaterEqual(y, -1e-9)
            self.assertLessEqual(x + w, 6 + 1e-9)
            self.assertLessEqual(y + hh, 4 + 1e-9)

    def test_nonpositive_values_and_degenerate_bounds_do_not_divide_by_zero(self):
        import math

        rects = squarify([50, 0, -5, 10], 1.0, 2.0, 6.0, 4.0)
        self.assertEqual(rects[1], (1.0, 2.0, 0.0, 0.0))
        self.assertEqual(rects[2], (1.0, 2.0, 0.0, 0.0))
        self.assertAlmostEqual(rects[0][2] * rects[0][3], 50 / 60 * 24.0, places=6)
        self.assertAlmostEqual(rects[3][2] * rects[3][3], 10 / 60 * 24.0, places=6)
        self.assertEqual(squarify([0, -1], 0.0, 0.0, 6.0, 4.0), [(0.0, 0.0, 0.0, 0.0)] * 2)
        self.assertEqual(squarify([10, 20], 0.0, 0.0, 0.0, 4.0), [(0.0, 0.0, 0.0, 0.0)] * 2)
        self.assertEqual(squarify([10, 20], 0.0, 0.0, 6.0, -1.0), [(0.0, 0.0, 0.0, 0.0)] * 2)
        self.assertEqual(squarify([], 0.0, 0.0, 6.0, 4.0), [])

        # IEEE-754 special values, underflowing squares, and overflowing box areas stay finite.
        edge_cases = (
            ([10.0, float("nan"), 5.0], 0.0, 0.0, 10.0, 10.0),
            ([float("inf"), 1.0, float("-inf")], 0.0, 0.0, 10.0, 10.0),
            ([10.0, 5.0], 0.0, 0.0, 10.0, float("nan")),
            ([10.0, 5.0], 0.0, 0.0, float("inf"), 10.0),
            ([10.0, 5.0], float("nan"), float("inf"), 10.0, 10.0),
            ([1.0, 2.0, 3.0], 0.0, 0.0, 1e-160, 1.0),
            ([1.0, 2.0, 3.0], 0.0, 0.0, 1e-160, 1e-100),
            ([1e100, 1e-100, 1e-100], 0.0, 0.0, 1e-100, 1.0),
            ([1.0, 2.0, 3.0], 0.0, 0.0, 1e200, 1e200),
            ([1e308, 1e308], 0.0, 0.0, 10.0, 10.0),
            ([1e-308, 1e-308], 0.0, 0.0, 10.0, 10.0),
        )
        for vals, x, y, w, hh in edge_cases:
            with self.subTest(vals=vals, w=w, h=hh):
                out = squarify(vals, x, y, w, hh)
                self.assertEqual(len(out), len(vals))
                for rx, ry, rw, rh in out:
                    self.assertTrue(
                        all(math.isfinite(c) for c in (rx, ry, rw, rh)),
                        f"non-finite rect {(rx, ry, rw, rh)}",
                    )
                    self.assertGreaterEqual(rw, 0.0)
                    self.assertGreaterEqual(rh, 0.0)
        # Mixed NaN keeps valid positive values proportional while NaN gets zero area.
        mixed = squarify([10.0, float("nan"), 5.0], 0.0, 0.0, 10.0, 10.0)
        self.assertEqual(mixed[1], (0.0, 0.0, 0.0, 0.0))
        self.assertAlmostEqual(mixed[0][2] * mixed[0][3] + mixed[2][2] * mixed[2][3], 100.0, places=6)

    def test_large_input_runs_without_quadratic_pop_blowup(self):
        vals = [(i % 97) + 1 for i in range(4096)]
        rects = squarify(vals, 0.0, 0.0, 16.0, 9.0)
        self.assertEqual(len(rects), 4096)
        self.assertTrue(all(w >= 0 and hh >= 0 for _, _, w, hh in rects))
        self.assertAlmostEqual(sum(w * hh for _, _, w, hh in rects), 144.0, places=4)


class PlotAndVizHardening(unittest.TestCase):
    def _empty_history(self):
        H = type("FakeHistory", (), {})()
        H.commits = []
        H.blobs = {}
        H.head = lambda: {}
        H.touches = lambda: h.Counter()
        return H

    def test_treemap_clamps_tiny_cell_padding_and_handles_empty_or_single_touch(self):
        import plots_structure as ps
        from matplotlib.patches import Rectangle

        # Extreme ratio reproducing Systems (aw ~ 0.00055 < 0.06): no negative width/height patches.
        H = type("FakeHistory", (), {})()
        H.blobs = {
            "big": h.BlobInfo(1000001, 1000000, (), {}),
            "tiny": h.BlobInfo(6, 5, (), {}),
        }
        tree = {
            "CslibFrontier/Computability/Main.lean": "big",
            "CslibFrontier/Systems/Tiny.lean": "tiny",
        }
        H.head = lambda: tree
        H.touches = lambda: h.Counter({p: 1 for p in tree})
        seen_dims: list[tuple[float, float]] = []
        orig_rect = Rectangle

        def capture_rect(xy, width, height, *args, **kwargs):
            seen_dims.append((float(width), float(height)))
            return orig_rect(xy, width, height, *args, **kwargs)

        with tempfile.TemporaryDirectory() as tmpdir, \
             mock.patch.object(ps, "Rectangle", side_effect=capture_rect):
            out = ps.treemap(H, Path(tmpdir))
            self.assertTrue(all(p.exists() for p in out))
        self.assertTrue(seen_dims)
        self.assertTrue(all(w >= 0.0 and hh >= 0.0 for w, hh in seen_dims), seen_dims)

        # Empty library history renders without ValueError from max() / LogNorm.
        with tempfile.TemporaryDirectory() as tmpdir:
            out_empty = ps.treemap(self._empty_history(), Path(tmpdir))
            self.assertTrue(all(p.exists() for p in out_empty))

    def test_empty_and_zero_inputs_for_hotspots_matrix_hubs_and_cadence(self):
        import numpy as np
        import plots_structure as ps

        H_empty = self._empty_history()
        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir)
            for fn in (ps.hotspots, ps.import_matrix, ps.change_coupling, ps.hubs, ps.cadence):
                with self.subTest(fn=fn.__name__):
                    files = fn(H_empty, out_dir)
                    self.assertTrue(all(p.exists() for p in files))
            # All-zero, single-value, and sub-1e-3 matrices all render cleanly under LogNorm.
            for label, mat in (
                ("all_zero", np.zeros((2, 2))),
                ("single_value", np.array([[1.0, 0.0], [0.0, 0.0]])),
                ("tiny_pos", np.array([[0.0, 2e-4], [5e-4, 0.0]])),
            ):
                with self.subTest(matrix=label):
                    files = ps._matrix_plot(
                        mat, ["A/X", "B/Y"], "T", "S", "C", f"m-{label}", out_dir, "D", str
                    )
                    self.assertTrue(all(p.exists() for p in files))
            # Init-only history has empty `top` in hubs().
            H_init = type("FakeHistory", (), {})()
            H_init.blobs = {"i": h.BlobInfo(5, 3, (), {})}
            H_init.head = lambda: {"CslibFrontier/Init.lean": "i"}
            files = ps.hubs(H_init, out_dir)
            self.assertTrue(all(p.exists() for p in files))

    def test_read_commits_and_churn_ref_and_zero_additions(self):
        import plots_growth as pg

        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            repo = root / "repo"
            repo.mkdir()
            subprocess.run(["git", "-C", str(repo), "init", "-q", "-b", "main"], check=True)
            subprocess.run(["git", "-C", str(repo), "config", "user.email", "t@e.invalid"], check=True)
            subprocess.run(["git", "-C", str(repo), "config", "user.name", "T"], check=True)
            (repo / "CslibFrontier" / "Crypto").mkdir(parents=True)
            (repo / "CslibFrontier" / "Crypto" / "A.lean").write_text("def x := 1\n")
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(["git", "-C", str(repo), "commit", "-qm", "c1"], check=True)
            c1 = subprocess.run(
                ["git", "-C", str(repo), "rev-parse", "HEAD"], check=True, capture_output=True, text=True
            ).stdout.strip()
            (repo / "CslibFrontier" / "Crypto" / "A.lean").write_text("def x := 1\ndef y := 2\n")
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(["git", "-C", str(repo), "commit", "-qm", "c2"], check=True)

            # Option-like ref is rejected by `--end-of-options`, not interpreted as a git flag.
            with self.assertRaises(subprocess.CalledProcessError):
                h.read_commits(repo, "--all")

            # History retains `H.ref`, and `churn(H)` logs `H.ref` (c1, 1 line added) rather than HEAD (2 lines).
            H = h.History(repo, ref=c1, cache=root / "blobs.jsonl.gz")
            self.assertEqual(H.ref, c1)
            out_files = pg.churn(H, root / "out")
            csv_path = [p for p in out_files if p.suffix == ".csv"][0]
            rows = list(csv.DictReader(csv_path.read_text().splitlines()))
            self.assertEqual(sum(int(r["lines_added"]) for r in rows), 1)

            # A.sum() == 0 (deletion-only or empty log) does not raise or produce NaN/inf.
            fake_log = "C 1795000000\n0\t5\tCslibFrontier/Crypto/A.lean\n"
            with mock.patch.object(
                pg.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, stdout=fake_log, stderr="")
            ):
                out_del = pg.churn(H, root / "out_del")
                self.assertTrue(all(p.exists() for p in out_del))

    def test_evolution_and_atlas_guards_edges_glow_span_ffmpeg_sfdp_and_atomic_cache(self):
        import atlas
        import evolution as ev

        info = lambda code, imps=(): h.BlobInfo(code + 1, code, tuple(imps), {})
        H = type("FakeHistory", (), {})()
        H.blobs = {"a": info(10), "b": info(20, ("CslibFrontier.Crypto.A",))}
        # Equal commit timestamps (glow_span == 0) AND unmapped edge module in state.edges.
        H.commits = [
            h.Commit("1" * 40, 1795000000, "x", "c1", [("CslibFrontier/Crypto/A.lean", "a")]),
            h.Commit("2" * 40, 1795000000, "x", "c2", [("CslibFrontier/Logics/B.lean", "b")]),
        ]
        st = ev.State(H)
        for c in H.commits:
            st.apply(c)
        st.refresh()
        st.edges.append(("CslibFrontier.Missing.Mod", "CslibFrontier.Crypto.A"))
        pos = {"CslibFrontier.Crypto.A": (0.0, 0.0), "CslibFrontier.Logics.B": (1.0, 1.0)}
        R_ev = ev.Renderer(H, 160, 90, pos=pos)
        self.assertEqual(R_ev.draw(1795000000, st, smooth=1).size, (160, 90))
        with mock.patch.object(atlas, "nested_layout", return_value=pos):
            R_at = atlas.Atlas(H, 160, 90)
        self.assertEqual(R_at.draw(1795000000, st, smooth=1).size, (160, 90))

        # Non-finite y-coordinates (NaN/inf) must be filtered out before cKDTree and edge rendering.
        for bad_y in (float("nan"), float("inf")):
            bad_pos = {"CslibFrontier.Crypto.A": (0.0, bad_y), "CslibFrontier.Logics.B": (1.0, 1.0)}
            with self.subTest(bad_y=bad_y):
                R_ev_bad = ev.Renderer(H, 160, 90, pos=bad_pos)
                self.assertEqual(R_ev_bad.draw(1795000000, st, smooth=1).size, (160, 90))
                with mock.patch.object(atlas, "nested_layout", return_value=bad_pos):
                    R_at_bad = atlas.Atlas(H, 160, 90)
                self.assertEqual(R_at_bad.draw(1795000000, st, smooth=1).size, (160, 90))

        # atlas.poster creates missing output directories cleanly.
        with tempfile.TemporaryDirectory() as tmpdir, \
             mock.patch.object(atlas, "nested_layout", return_value=pos):
            nested_out = Path(tmpdir) / "nested" / "out"
            [poster_path] = atlas.poster(H, nested_out, width=160, height=90)
            self.assertTrue(poster_path.is_file())

        # Missing binary checks fail cleanly before launching subprocesses.
        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir)
            with mock.patch.object(ev.shutil, "which", return_value=None):
                with self.assertRaisesRegex(SystemExit, "sfdp"):
                    ev._sfdp(["a"], [], {})
            with mock.patch.object(atlas.shutil, "which", return_value=None):
                with self.assertRaisesRegex(SystemExit, "ffmpeg"):
                    atlas.video(H, out_dir, seconds=0.1, fps=5, width=64, height=64, hold=0)

        # `_sfdp` passes explicit `timeout`; `has_sfdp` catches TimeoutExpired cleanly.
        with mock.patch.object(ev.shutil, "which", return_value="/usr/bin/sfdp"), \
             mock.patch.object(
                 ev.subprocess,
                 "run",
                 return_value=subprocess.CompletedProcess([], 0, stdout="node 0 1.0 2.0\n", stderr=""),
             ) as run_mock:
            out_pos = ev._sfdp(["a"], [], {})
            self.assertEqual(out_pos, {"a": (1.0, 2.0)})
            self.assertEqual(run_mock.call_args.kwargs.get("timeout"), ev.SFDP_TIMEOUT)

        prev_ok = ev._sfdp_ok
        try:
            ev._sfdp_ok = None
            with mock.patch.object(ev.shutil, "which", return_value="/usr/bin/sfdp"), \
                 mock.patch.object(
                     ev.subprocess, "run", side_effect=subprocess.TimeoutExpired(["sfdp"], 15)
                 ):
                self.assertFalse(ev.has_sfdp())
        finally:
            ev._sfdp_ok = prev_ok

        # Atomic cache write preserves old cache and cleans temp file when `os.replace` fails.
        with tempfile.TemporaryDirectory() as tmpdir:
            cache_dir = Path(tmpdir)
            old_cache = cache_dir / "layout-old.json"
            old_cache.write_text('{"keep": [0, 0]}')
            new_cache = cache_dir / "layout-new.json"
            with mock.patch.object(ev.os, "replace", side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    ev._write_json_atomic(new_cache, {"a": [1, 2]}, stale_glob="layout-*.json")
            self.assertTrue(old_cache.exists())
            self.assertEqual([p.name for p in cache_dir.iterdir()], ["layout-old.json"])
            # On success, new cache is published and old cache is pruned.
            ev._write_json_atomic(new_cache, {"a": [1, 2]}, stale_glob="layout-*.json")
            self.assertEqual([p.name for p in cache_dir.iterdir()], ["layout-new.json"])

        # Equal-timestamp video works without ZeroDivisionError, and mid-stream errors close/terminate ffmpeg.
        class FakeFFmpeg:
            def __init__(self, fail_write: bool = False):
                self.stdin = io.BytesIO()
                self.terminated = False
                self.waited = False
                self._alive = True
                if fail_write:
                    def _boom(_b):
                        raise BrokenPipeError("pipe closed")
                    self.stdin.write = _boom  # type: ignore[method-assign]

            def poll(self):
                return None if self._alive else 0

            def terminate(self):
                self.terminated = True
                self._alive = False

            def kill(self):
                self._alive = False

            def wait(self, timeout=None):
                self.waited = True
                self._alive = False
                return 0

        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir)
            for mod_name, fn, patch_layout in (
                ("evolution", ev.video, mock.patch.object(ev, "layout", return_value=pos)),
                ("atlas", atlas.video, mock.patch.object(atlas, "nested_layout", return_value=pos)),
            ):
                # Equal timestamps succeed (no ZeroDivisionError on glow_span == 0).
                ff_ok = FakeFFmpeg(fail_write=False)
                with self.subTest(mod=mod_name, case="equal_ts"), \
                     patch_layout, \
                     mock.patch.object(ev.shutil, "which", return_value="/usr/bin/tool"), \
                     mock.patch.object(atlas.shutil, "which", return_value="/usr/bin/tool"), \
                     mock.patch.object(subprocess, "Popen", return_value=ff_ok):
                    res = fn(H, out_dir, seconds=0.2, fps=5, width=64, height=64, hold=0)
                    self.assertTrue(res[1].exists())
                    self.assertTrue(ff_ok.stdin.closed)
                    self.assertTrue(ff_ok.waited)

                # Mid-stream write failure closes stdin and terminates/waits ffmpeg cleanly.
                ff_err = FakeFFmpeg(fail_write=True)
                with self.subTest(mod=mod_name, case="cleanup_on_error"), \
                     patch_layout, \
                     mock.patch.object(ev.shutil, "which", return_value="/usr/bin/tool"), \
                     mock.patch.object(atlas.shutil, "which", return_value="/usr/bin/tool"), \
                     mock.patch.object(subprocess, "Popen", return_value=ff_err):
                    with self.assertRaises(BrokenPipeError):
                        fn(H, out_dir, seconds=0.2, fps=5, width=64, height=64, hold=0)
                    self.assertTrue(ff_err.stdin.closed)
                    self.assertTrue(ff_err.terminated)
                    self.assertTrue(ff_err.waited)

    def test_save_optimizes_png_and_skips_oversized_svg_and_omit_census(self):
        import json
        import matplotlib.pyplot as plt
        from PIL import Image
        import lean_census as lc
        import style as s

        s.setup(s.LIGHT)
        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir)
            fig, ax = plt.subplots()
            ax.plot([0, 1], [0, 1])
            with mock.patch.object(s, "MAX_SVG_BYTES", 10):
                paths = s.save(fig, out_dir, "tiny")
            self.assertEqual([p.name for p in paths], ["tiny.png"])
            self.assertFalse((out_dir / "tiny.svg").exists())
            with Image.open(out_dir / "tiny.png") as im:
                self.assertEqual(im.mode, "P")

            # Omit writing lean-census.json when write_census=False while keeping lean-history.json.
            with tempfile.TemporaryDirectory() as repo_tmp:
                repo = Path(repo_tmp)
                (repo / "CslibFrontier").mkdir()
                (repo / "CslibFrontier/A.lean").write_text("theorem t : True := trivial\n")
                subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
                subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=repo, check=True)
                subprocess.run(["git", "config", "user.name", "t"], cwd=repo, check=True)
                subprocess.run(["git", "add", "."], cwd=repo, check=True)
                subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)
                H = h.History(repo, "HEAD")
                with mock.patch.object(lc, "registered_results", return_value=[]), \
                     mock.patch.object(lc, "run", return_value={"modules": {}}):
                    lc.collect(H, repo / ".lake/build/lib/lean", None, out_dir, write_census=False)
                self.assertFalse((out_dir / "lean-census.json").exists())
                self.assertTrue((out_dir / "lean-history.json").exists())
                hist = json.loads((out_dir / "lean-history.json").read_text())
                self.assertEqual(len(hist["entries"]), 1)


class StandardsExplorerTests(unittest.TestCase):
    """Parsing, payload assembly, cross-linking, and search-index checks for `viz/standards.html`."""

    def test_parse_catalog_and_end_to_end_pages_build(self):
        import json
        import re
        import pages
        import standards
        import style

        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            out = Path(tmpdir) / "site"
            (repo / "CslibFrontier/Crypto/Protocols/OPRF").mkdir(parents=True)
            (repo / "CslibFrontierTests/Crypto").mkdir(parents=True)
            (repo / "CslibFrontierResults/Entries").mkdir(parents=True)
            (repo / "manual/programs-crypto-and-probability").mkdir(parents=True)
            (repo / "results").mkdir(parents=True)

            (repo / "CslibFrontier/Crypto/Protocols/OPRF/Spec.lean").write_text(
                "namespace Cslib.Crypto.OPRF\n"
                "/-- Honest OPRF correctness. -/\n"
                "theorem oprf_correct : True := trivial\n"
                "end Cslib.Crypto.OPRF\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontierTests/Crypto/OPRF.lean").write_text(
                "-- test vectors\n",
                encoding="utf-8",
            )
            (repo / "manual/programs-crypto-and-probability/assumptions.md").write_text(
                "# Assumptions inventory\n\n"
                "## Group-based assumptions\n\n"
                "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
                "|---|---|---|---|---|\n"
                "| `DecodablePrimeOrderGroupFamily.GapCDH` | standard | [KatzLindell2020] §12.4.4 | Any setup law. | — |\n",
                encoding="utf-8",
            )
            (repo / "results/standards-ietf-cfrg.md").write_text(
                "# IETF & IRTF-CFRG Standards\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **RFC 9497** — OPRF (https://www.rfc-editor.org/rfc/rfc9497) | OPRF · Spec & security | [Spec.lean](../CslibFrontier/Crypto/Protocols/OPRF/Spec.lean) (`oprf_correct`) | [OPRF.lean](../CslibFrontierTests/Crypto/OPRF.lean) (RFC KAT) | Honest correctness & `oprf-res` | `DecodablePrimeOrderGroupFamily.GapCDH` (standard) | Test Vectors, Security Proof, Asymptotic PPT, UC |\n\n"
                "## Spec-Author Review Guide\n\n"
                "1. **Pinned spec & test vectors:** Check `CslibFrontierTests/` vectors.\n"
                "2. **Canonical security game:** Inspect the Lean game.\n",
                encoding="utf-8",
            )
            (repo / "results/standards-nist.md").write_text(
                "# NIST Standards\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **NIST FIPS 203** — ML-KEM (https://doi.org/10.6028/NIST.FIPS.203) | KEM · K-PKE & FO | [Spec.lean](../CslibFrontier/Crypto/Protocols/OPRF/Spec.lean) (`oprf_correct`) | — | IND-CPA | — | Security Proof, QROM |\n\n"
                "## Spec-Author Review Guide\n\n"
                "1. **NIST check:** Check FIPS parameters.\n",
                encoding="utf-8",
            )
            (repo / "results/standards-c2sp.md").write_text(
                "# C2SP Specifications\n\n"
                "> [!NOTE]\n"
                "> **Honest status:** Component primitives only; standalone spec wire formats remain open.\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **c2sp.org/age** — File Encryption Foundations (https://c2sp.org/age) | File Encryption Foundations · Component primitives | [Spec.lean](../CslibFrontier/Crypto/Protocols/OPRF/Spec.lean) (`oprf_correct`) | — | Component foundation only | — | Foundations only, Concrete Witnesses |\n\n"
                "## Spec-Author Review Guide\n\n"
                "1. **C2SP check:** Confirm wire framing is not fabricated.\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontierResults/Entries/OPRF.lean").write_text(
                'register_result "oprf-res" where\n'
                '  title := "OPRF correctness"\n'
                '  topic := "cryptography"\n'
                '  original := true\n'
                '  sources := []\n'
                '  theorems := [Cslib.Crypto.OPRF.oprf_correct]\n'
                '  scope := "Test."\n',
                encoding="utf-8",
            )

            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.name", "t"], cwd=repo, check=True)
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)

            H = h.History(repo, "HEAD")
            reg_rows = [{
                "id": "oprf-res",
                "title": "OPRF correctness",
                "topic": "cryptography",
                "module": "CslibFrontier.Crypto.Protocols.OPRF.Spec",
                "theorems": ["Cslib.Crypto.OPRF.oprf_correct"],
                "corollaries": [],
                "sources": [],
                "original": True,
                "review": "recorded",
                "review_note": "",
                "scope": "Test.",
                "registry_file": "CslibFrontierResults/Entries/OPRF.lean",
                "registry_line": 1,
            }]
            style.setup(style.LIGHT)
            with mock.patch("lean_census.registered_results", return_value=reg_rows):
                written = pages.build(out, H, None, [], [], "https://github.com/o/r")

            self.assertIn("standards.html", {p.name for p in written})
            load_payload = lambda fn: json.loads(
                re.search(r'<script id="data" type="application/json">(.*?)</script>',
                          (out / fn).read_text(encoding="utf-8"), re.S).group(1)
            )
            idx_p = load_payload("index.html")
            self.assertEqual(idx_p["headline"]["standards"], 2)
            self.assertEqual(idx_p["headline"]["standards_foundations"], 1)
            self.assertEqual(idx_p["headline"]["standards_test_vectors"], 1)
            self.assertEqual(idx_p["headline"]["standards_security_proofs"], 2)

            std_p = load_payload("standards.html")["standards"]
            self.assertEqual(std_p["schema_version"], 1)
            self.assertEqual(std_p["counts"]["total"], 3)
            self.assertEqual(std_p["counts"]["formalized"], 2)
            self.assertEqual(std_p["counts"]["foundations_only"], 1)
            self.assertEqual(std_p["counts"]["by_body"], {"ietf-cfrg": 1, "nist": 1, "c2sp": 1})
            self.assertEqual(len(std_p["review_guide"]), 2)
            self.assertEqual(std_p["review_guide"][0]["title"], "Pinned spec & test vectors")
            self.assertEqual(set(std_p["review_guides"]), {"ietf-cfrg", "nist", "c2sp"})
            self.assertEqual(std_p["review_guides"]["nist"][0]["title"], "NIST check")
            self.assertEqual(std_p["review_guides"]["c2sp"][0]["title"], "C2SP check")
            c2sp_body = next(b for b in std_p["bodies"] if b["key"] == "c2sp")
            self.assertIn("Component primitives only", c2sp_body["note"])

            by_id = {s["id"]: s for s in std_p["standards"]}
            self.assertIn("nist-fips-203", by_id)
            self.assertIn("c2sp-org-age", by_id)
            self.assertTrue(by_id["c2sp-org-age"]["foundations_only"])
            self.assertFalse(by_id["nist-fips-203"]["foundations_only"])
            oprf = by_id["ietf-cfrg-rfc-9497"]
            self.assertEqual(oprf["spec_urls"], ["https://www.rfc-editor.org/rfc/rfc9497"])
            self.assertEqual(oprf["primitive"], "OPRF")
            self.assertEqual(oprf["coverage"], "Spec & security")
            self.assertEqual(oprf["modules"], ["Crypto.Protocols.OPRF.Spec"])
            self.assertEqual(oprf["tests"], ["CslibFrontierTests/Crypto/OPRF.lean"])
            self.assertEqual(
                oprf["decls"],
                [["oprf_correct", "CslibFrontier.Crypto.Protocols.OPRF.Spec",
                  "Cslib.Crypto.OPRF.oprf_correct", 3]],
            )
            self.assertEqual(len(oprf["assumptions"]), 1)
            self.assertEqual(
                std_p["assumptions"][oprf["assumptions"][0]]["name"],
                "DecodablePrimeOrderGroupFamily.GapCDH",
            )
            self.assertEqual(oprf["results"], [["oprf-res", "OPRF correctness"]])
            self.assertIn("Test Vectors", oprf["badges"])
            self.assertIn("UC", oprf["badges"])

            sidx = json.loads((out / "search-index.json").read_text(encoding="utf-8"))
            by_url = {row["url"]: row for row in sidx}
            self.assertIn("viz/standards.html", by_url)
            self.assertEqual(by_url["viz/standards.html"]["kind"], "Page")
            deep_url = "viz/standards.html#s=ietf-cfrg-rfc-9497"
            self.assertIn(deep_url, by_url)
            self.assertEqual(by_url[deep_url]["kind"], "standard")
            self.assertIn("RFC 9497", by_url[deep_url]["title"])

    def test_paired_module_decl_resolution_beats_global_and_sibling_clashes(self):
        import repo_meta as rm
        import standards

        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Unrelated").mkdir(parents=True)
            (repo / "CslibFrontier/Crypto/AES").mkdir(parents=True)
            (repo / "CslibFrontier/Crypto/DRBG").mkdir(parents=True)
            (repo / "results").mkdir(parents=True)

            # Root-namespace `State` in an unrelated module + `sbox` in two sibling AES modules.
            (repo / "CslibFrontier/Unrelated/GlobalState.lean").write_text(
                "structure State where\n  x : Nat\n", encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/DRBG/Basic.lean").write_text(
                "namespace Cslib.CtrDrbg\nstructure State where\n  k : Nat\nend Cslib.CtrDrbg\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/AES/SBox.lean").write_text(
                "namespace Cslib.Crypto.AES\ndef sbox (x : Nat) : Nat := x\nend Cslib.Crypto.AES\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/AES/Canright.lean").write_text(
                "namespace Cslib.Crypto.AES.Canright\ndef sbox (x : Nat) : Nat := x\n"
                "theorem sbox_eq : True := trivial\nend Cslib.Crypto.AES.Canright\n",
                encoding="utf-8",
            )
            (repo / "results/standards-nist.md").write_text(
                "# NIST Standards\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **NIST SP 800-90A** — CTR_DRBG | DRBG · State | [Basic.lean](../CslibFrontier/Crypto/DRBG/Basic.lean) (`State`) | — | — | — | Spec & Wire |\n"
                "| **NIST FIPS 197** — AES | S-Box · Equivalence | [SBox.lean](../CslibFrontier/Crypto/AES/SBox.lean) (`sbox`), [Canright.lean](../CslibFrontier/Crypto/AES/Canright.lean) (`sbox_eq`) | — | — | — | Spec & Wire |\n",
                encoding="utf-8",
            )
            lib_paths = sorted(str(p.relative_to(repo)) for p in (repo / "CslibFrontier").rglob("*.lean"))
            lib = rm.LibraryIndex(repo, lib_paths)
            payload = standards.build_payload(repo, ctx={"lib": lib, "assumptions": []})
            by_id = {s["id"]: s for s in payload["standards"]}
            drbg_decl = by_id["nist-sp-800-90a"]["decls"][0]
            self.assertEqual(drbg_decl[:3], ["State", "CslibFrontier.Crypto.DRBG.Basic", "Cslib.CtrDrbg.State"])
            aes_sbox = by_id["nist-fips-197"]["decls"][0]
            self.assertEqual(aes_sbox[:3], ["sbox", "CslibFrontier.Crypto.AES.SBox", "Cslib.Crypto.AES.sbox"])
            # Trailing empty Markdown table cells are preserved (removeprefix/removesuffix).
            self.assertEqual(standards._md_cells("| a ||"), ["a", ""])

    def test_repository_standards_catalogs_are_valid(self):
        import repo_meta as rm
        import standards

        repo = Path(__file__).resolve().parents[2]
        raw_payload = standards.build_payload(repo)
        self.assertGreaterEqual(raw_payload["counts"]["total"], 25)
        self.assertEqual(raw_payload["counts"]["formalized"], 28)
        self.assertEqual(raw_payload["counts"]["foundations_only"], 4)
        self.assertEqual(
            {b["key"] for b in raw_payload["bodies"]},
            {"ietf-cfrg", "nist", "c2sp"},
        )
        # All three per-body Spec-Author Review Guides are preserved and non-empty.
        self.assertEqual(set(raw_payload["review_guides"]), {"ietf-cfrg", "nist", "c2sp"})
        for bkey, steps in raw_payload["review_guides"].items():
            self.assertGreaterEqual(len(steps), 5, f"review guide too short for {bkey}")
        c2sp_body = next(b for b in raw_payload["bodies"] if b["key"] == "c2sp")
        self.assertIn("Honest status on main", c2sp_body["note"])

        referenced_paths: set[str] = set()
        for s in raw_payload["standards"]:
            self.assertTrue(s["spec_id"], s)
            self.assertTrue(s["title"], s)
            self.assertTrue(s["badges"], s)
            self.assertFalse(
                s["id"].startswith(f"{s['body']}-{s['body']}-"),
                f"double-prefixed slug: {s['id']}",
            )
            if s["body"] == "c2sp":
                self.assertTrue(s["foundations_only"], s["id"])
                for disallowed in ("Security Proof", "Asymptotic PPT", "Test Vectors"):
                    self.assertNotIn(disallowed, s["badges"], s["id"])
            if "pqpake" in s["id"]:
                self.assertNotIn("Asymptotic PPT", s["badges"], s["id"])
            if s["id"] == "nist-fips-180-4":
                self.assertNotIn("Security Proof", s["badges"], s["id"])
                self.assertNotIn("Asymptotic PPT", s["badges"], s["id"])
            for mod in s["modules"]:
                rel = Path("CslibFrontier") / (mod.replace(".", "/") + ".lean")
                self.assertTrue((repo / rel).is_file(), f"{s['id']}: missing {rel}")
                referenced_paths.add(rel.as_posix())
            for tp in s["tests"]:
                self.assertTrue((repo / tp).is_file(), f"{s['id']}: missing {tp}")

        # Verify EVERY listed declaration resolves to one of that row's listed modules!
        lib = rm.LibraryIndex(repo, sorted(referenced_paths))
        payload = standards.build_payload(repo, ctx={"lib": lib, "assumptions": rm.parse_assumptions(repo)})
        for s in payload["standards"]:
            row_mods = {f"CslibFrontier.{m}" for m in s["modules"]}
            for raw_decl, full_mod, full_name, line in s["decls"]:
                self.assertTrue(full_mod, f"{s['id']}: unresolved declaration `{raw_decl}`")
                self.assertIn(
                    full_mod,
                    row_mods,
                    f"{s['id']}: `{raw_decl}` resolved to `{full_mod}` ({full_name}:{line}), "
                    f"which is not among this row's modules {sorted(row_mods)}",
                )


if __name__ == "__main__":
    unittest.main()
