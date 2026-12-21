"""Unit tests for scripts/parallel_defs.py: the changed lines on a scratch repository, the selection
and reports on rows shaped like the output of `scripts/ParallelDefs.lean` (parallel definitions and
duplicate statements), the driver's advisory exits, and, when Lean is available, the reader on
compiled fixture modules (`CompiledFixtureTests`, `CompiledCollisionTests`,
`CompiledStatementFixtureTests`)."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import parallel_defs as p  # noqa: E402

TIERS = p.parse_tiers("200:0.3,120:0.6")


class FreshnessTests(unittest.TestCase):
    def test_uses_central_preflight_with_library_only_scope(self) -> None:
        for current in (False, True):
            with self.subTest(current=current), \
                 mock.patch.object(p.lo, "lake_outputs_current", return_value=current) as probe:
                self.assertEqual(p.outputs_current(), current)
                probe.assert_called_once_with(("CslibFrontier",))


def pair(a: str, b: str, size: int, sizes: tuple[int, int], am: str = "CslibFrontier.New",
         bm: str = "CslibFrontier.Old", private: bool = False, constants: tuple[str, ...] = ()
         ) -> dict:
    return {"pair": size, "a": a, "am": am, "al": 10, "b": b, "bm": bm, "bl": 20, "bp": private,
            "bx": False, "as": sizes[0], "bs": sizes[1], "c": list(constants)}


def group(*thms: tuple[str, str, bool], ext: tuple[tuple[str, str], ...] = (),
          exact: bool = True, size: int = 40) -> dict:
    """A duplicate-statement row; each theorem is `(name, module, examined)`."""
    return {"group": size, "exact": exact,
            "thms": [{"n": n, "m": m, "l": 10 * (i + 1), "p": n.startswith("priv"), "x": x,
                      "al": None} for i, (n, m, x) in enumerate(thms)],
            "ext": [{"n": n, "m": m} for n, m in ext]}


ALIAS = {"alias": "Cslib.MCSP.MCSPAt", "am": "CslibFrontier.MCSP.Magnification", "al": 86,
         "b": "Cslib.GapMCSP.yesSet", "bm": "CslibFrontier.MCSP.Basic", "bl": 40, "bp": False}


class ChangedLinesTests(unittest.TestCase):
    def test_added_ranges(self) -> None:
        diff = ("diff --git a/X.lean b/X.lean\n@@ -1,2 +0,0 @@\n-x\n-y\n@@ -3 +3 @@\n-a\n+b\n"
                "@@ -10,0 +11,2 @@\n+c\n+d\n@@ -20,2 +22,0 @@\n-e\n-f\n@@ -30,2 +31 @@\n")
        # A pure deletion (`+22,0`, `+0,0`) marks the lines around the place of the deleted text.
        self.assertEqual(p.added_ranges(diff), [(1, 1), (3, 3), (11, 12), (22, 23), (31, 31)])

    def test_requests(self) -> None:
        stdin = p.requests(["CslibFrontier.A", "CslibFrontier.B", "CslibFrontier.C"],
                           {"CslibFrontier/B.lean": None, "CslibFrontier/C.lean": [(3, 4), (9, 9)]},
                           ["Cslib.thing"])
        self.assertEqual(stdin.splitlines(), ["env CslibFrontier.A", "lines CslibFrontier.B *",
                                              "lines CslibFrontier.C 3-4,9-9", "decl Cslib.thing"])
        stdin = p.requests(["CslibFrontier.A"], {}, [], theorems=True, external=True)
        self.assertEqual(stdin.splitlines(), ["theorems", "external", "env CslibFrontier.A"])
        self.assertEqual(p.requests(["CslibFrontier.A"], {}, [], theorems=True).splitlines(),
                         ["theorems", "env CslibFrontier.A"])

    def test_changed_ranges_on_a_repository(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)

            def git(*args: str) -> None:
                subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

            def write(rel: str, text: str) -> None:
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_text(text)

            git("init", "-q")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            # Review 6400055370: forced colour must not hide the hunk headers.
            git("config", "color.ui", "always")
            write("CslibFrontier/Old.lean", "".join(f"line {i}\n" for i in range(1, 11)))
            write("CslibFrontier/Gone.lean", "x\n")
            write("CslibFrontier/Deleted.lean", "a\nb\nc\n")
            git("add", ".")
            git("commit", "-qm", "base")
            git("update-ref", "refs/remotes/origin/main", "HEAD")
            git("checkout", "-q", "-b", "side")
            lines = (root / "CslibFrontier/Old.lean").read_text().splitlines(keepends=True)
            lines[3] = "changed 4\n"
            lines.insert(7, "inserted\n")
            write("CslibFrontier/Old.lean", "".join(lines))
            write("CslibFrontier/Deleted.lean", "a\nc\n")
            write("CslibFrontier/New.lean", "def x := 1\n")
            write("CslibFrontierTests/New.lean", "example : True := trivial\n")
            (root / "CslibFrontier/Gone.lean").unlink()
            # Untracked files count as added; deleted files and files outside `CslibFrontier/` are
            # not examined, and a pure deletion marks the lines around it.
            self.assertEqual(p.changed_ranges(root, "origin/main"),
                             {"CslibFrontier/New.lean": None,
                              "CslibFrontier/Deleted.lean": [(1, 2)],
                              "CslibFrontier/Old.lean": [(4, 4), (8, 8)]})

    def test_reader_output_ignores_other_lines(self) -> None:
        # Review 6400055370: an elaboration message from `lean --run` must not break parsing.
        stdout = ("ParallelDefs.lean:1:0: warning: something new in this toolchain\n"
                  '{"examined": 0, "modules": 1, "missing": []}\n')
        done = subprocess.CompletedProcess([], 0, stdout=stdout, stderr="")
        with mock.patch.object(p.subprocess, "run", return_value=done):
            self.assertEqual(p.run_reader(pathlib.Path("build"), "env A\n", 120, 4),
                             [{"examined": 0, "modules": 1, "missing": []}])


class SelectionTests(unittest.TestCase):
    def test_tiers(self) -> None:
        self.assertEqual(TIERS, [(200, 0.3), (120, 0.6)])
        for spec in ("", "200:2", "0:0.5", "x:0.3"):
            with self.assertRaises(ValueError, msg=spec):
                p.parse_tiers(spec)

    def test_pairs_reach_a_tier(self) -> None:
        rows = [ALIAS,
                pair("New.big", "Old.big", 549, (1147, 1155)),       # 48% of 1147: tier 1
                pair("New.copy", "Old.copy", 149, (230, 559)),       # 65% of 230: tier 2
                pair("New.diluted", "Old.diluted", 450, (2000, 1600)),   # 28%: no tier
                pair("New.small", "Old.small", 119, (119, 119)),     # below both sizes
                {"examined": 5, "modules": 3, "missing": []}]
        found = p.select(rows, TIERS, same_module=False)
        self.assertEqual([f.name for f in found],
                         ["Cslib.MCSP.MCSPAt", "New.big", "New.copy"])
        self.assertEqual(found[0].size, 0)
        self.assertEqual((found[1].path, found[1].line, found[1].other_path, found[1].other_line),
                         ("CslibFrontier/New.lean", 10, "CslibFrontier/Old.lean", 20))
        self.assertAlmostEqual(found[2].share, 149 / 230)

    def test_same_module_candidates_are_left_out_by_default(self) -> None:
        rows = [pair("A.x", "A.y", 300, (400, 400), am="CslibFrontier.A", bm="CslibFrontier.A"),
                dict(ALIAS, bm=ALIAS["am"])]
        self.assertEqual(p.select(rows, TIERS, same_module=False), [])
        self.assertEqual(len(p.select(rows, TIERS, same_module=True)), 2)

    def test_summary_constants_skip_plumbing(self) -> None:
        row = pair("N.x", "O.x", 300, (400, 400), constants=(
            "Finset.card", "Nat.instSemiring", "Monoid.toNPow", "HMul.hMul", "Nat",
            "Cslib.Thing", "Finset.card", "Polynomial.eval"))
        found = p.select([row], TIERS, same_module=False)
        self.assertEqual(found[0].constants, ("Finset.card", "Cslib.Thing", "Polynomial.eval"))


class StatementSelectionTests(unittest.TestCase):
    ROWS = [group(("New.dup", "CslibFrontier.New", True), ("privOld.dup", "CslibFrontier.Old", False)),
            group(("New.local", "CslibFrontier.New", True), ("New.local'", "CslibFrontier.New", True)),
            group(("New.core", "CslibFrontier.New", True), ext=(("Nat.add_comm", "Init.Core"),),
                  exact=False),
            {"examined": 4, "theorems": 9, "modules": 2, "external": 3, "missing": []}]

    def test_groups_across_modules_or_with_a_dependency(self) -> None:
        found = p.select_groups(self.ROWS, same_module=False)
        self.assertEqual([[t.name for t in g.theorems] for g in found],
                         [["New.dup", "privOld.dup"], ["New.core"]])
        self.assertEqual(found[1].external, [("Nat.add_comm", "Init.Core")])
        self.assertFalse(found[1].exact)
        self.assertEqual(len(p.select_groups(self.ROWS, same_module=True)), 3)

    def test_examined_theorems_come_first(self) -> None:
        row = group(("Old.a", "CslibFrontier.Old", False), ("New.b", "CslibFrontier.New", True))
        [found] = p.select_groups([row], same_module=False)
        self.assertEqual([(t.name, t.path, t.examined) for t in found.theorems],
                         [("New.b", "CslibFrontier/New.lean", True),
                          ("Old.a", "CslibFrontier/Old.lean", False)])


class ReportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.found = p.select([ALIAS, pair("New.big", "Old.big", 549, (1147, 1155),
                                           private=True, constants=("Finset.card",))],
                              TIERS, same_module=False)

    def test_texts(self) -> None:
        self.assertEqual(self.found[0].text(),
                         "`Cslib.MCSP.MCSPAt` is `Cslib.GapMCSP.yesSet` "
                         "(CslibFrontier/MCSP/Basic.lean:40) applied to its arguments: a second name "
                         "for an existing notion.")
        self.assertEqual(self.found[1].text(),
                         "`New.big` and `Old.big` (private) (CslibFrontier/Old.lean:20) share a "
                         "549-node subterm, 48% of the smaller body, built from `Finset.card`.")

    def test_markdown(self) -> None:
        self.assertIn("No candidate parallel definitions among the 4 examined declarations.",
                      p.markdown([], 4, 10))
        text = p.markdown(self.found, 7, 1)
        self.assertIn("2 candidate(s) among the 7 examined declarations. The first 1 are listed;",
                      text)
        self.assertIn("- CslibFrontier/MCSP/Magnification.lean:86: `Cslib.MCSP.MCSPAt` is", text)
        self.assertNotIn("New.big", text)

    def test_statement_texts(self) -> None:
        exact, symmetric = p.select_groups(StatementSelectionTests.ROWS, same_module=False)
        exact.theorems[0].proof = "Nat.add_comm"
        self.assertEqual(exact.text(),
                         "`New.dup` (CslibFrontier/New.lean:10, proved as `Nat.add_comm`) has the "
                         "same statement as `privOld.dup` (CslibFrontier/Old.lean:20, private).")
        self.assertEqual(symmetric.text(),
                         "`New.core` (CslibFrontier/New.lean:10) has the same statement as "
                         "`Nat.add_comm` (in `Init.Core`) (up to the order of hypotheses and "
                         "instance arguments, the sides of `=` and `↔`, and `≥`, `>` and `≠`).")
        three = p.Group(9, True, exact.theorems + [p.Theorem("C.c", "CslibFrontier/C.lean", 3)],
                        [("Nat.x", "Init.Core")])
        self.assertIn("`privOld.dup` (CslibFrontier/Old.lean:20, private), `C.c` "
                      "(CslibFrontier/C.lean:3) and `Nat.x` (in `Init.Core`).", three.text())

    def test_statement_markdown_and_annotations(self) -> None:
        found = p.select_groups(StatementSelectionTests.ROWS, same_module=False)
        text = p.markdown(found, 4, 10, theorems=True)
        self.assertTrue(text.startswith("### Duplicate-statement notice (advisory)"))
        self.assertIn("2 group(s) of theorems with the same statement among the 4 examined "
                      "theorems.", text)
        self.assertIn("- `New.dup` (CslibFrontier/New.lean:10)", text)
        self.assertIn("No theorem among the 4 examined has the statement",
                      p.markdown([], 4, 10, theorems=True))
        [line] = p.annotations(found, 1)
        self.assertTrue(line.startswith("::notice file=CslibFrontier/New.lean,line=10,"
                                        "title=Possible duplicate statement::`New.dup`"))

    def test_statement_source_links_and_partial_coverage(self) -> None:
        found = p.select_groups(StatementSelectionTests.ROWS, same_module=False)
        source = "https://github.com/example/library/blob/merge-sha"
        text = p.markdown(found, 4, 10, theorems=True, source_url=source,
                          missing=["CslibFrontier.Unbuilt"])
        self.assertIn(f"({source}/CslibFrontier/New.lean#L10)", text)
        self.assertIn(f"({source}/CslibFrontier/Old.lean#L20)", text)
        self.assertIn("`Nat.add_comm` (in `Init.Core`)", text)
        self.assertIn("**Incomplete comparison:**", text)
        self.assertIn("Statement-key equality cannot find specializations", text)

    def test_annotations_are_escaped(self) -> None:
        from github_actions import escape_github
        self.assertIs(p.escape, escape_github)
        finding = p.Finding("a", "CslibFrontier/x,y:z.lean", 3, "b%", "CslibFrontier/O.lean", 4, 300,
                            0.5)
        [line] = p.annotations([finding], 10)
        self.assertTrue(line.startswith("::notice file=CslibFrontier/x%2Cy%3Az.lean,line=3,"
                                        "title=Possible parallel definition::"))
        self.assertIn("`b%25`", line)
        self.assertEqual(len(p.annotations(self.found, 1)), 1)

    def test_both_declarations_link_to_the_checked_revision(self) -> None:
        source = "https://github.com/example/library/blob/tested-sha"
        text = p.markdown(self.found, 7, 10, source_url=source)
        self.assertIn(f"[CslibFrontier/MCSP/Magnification.lean:86]"
                      f"({source}/CslibFrontier/MCSP/Magnification.lean#L86)", text)
        self.assertIn(f"[CslibFrontier/MCSP/Basic.lean:40]"
                      f"({source}/CslibFrontier/MCSP/Basic.lean#L40)", text)
        self.assertEqual(p.location("CslibFrontier/A B.lean", 3, source),
                         f"[CslibFrontier/A B.lean:3]({source}/CslibFrontier/A%20B.lean#L3)")

    def test_empty_report_discloses_missing_comparisons_and_scope(self) -> None:
        text = p.markdown([], 4, 10, missing=["CslibFrontier.Unbuilt"])
        self.assertIn("No candidate parallel definitions", text)
        self.assertIn("**Incomplete comparison:** 1 library module(s)", text)
        self.assertIn("`CslibFrontier.Unbuilt`", text)
        self.assertIn("Inspect the separate Duplicate-statement notice", text)
        self.assertIn("Repeated-proof-block notice", text)
        self.assertIn("An empty report does not replace source search", text)

    def test_github_source_url_requires_a_repository_and_revision(self) -> None:
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertIsNone(p.github_source_url())
            os.environ["GITHUB_REPOSITORY"] = "example/library"
            self.assertIsNone(p.github_source_url())
            os.environ["GITHUB_SHA"] = "merge-sha"
            self.assertEqual(p.github_source_url(),
                             "https://github.com/example/library/blob/merge-sha")


class DriverTests(unittest.TestCase):
    """`main` is advisory: every path exits 0."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.build = self.root / "build"
        self.summary = self.root / "summary.md"
        changed = mock.patch.object(p, "changed_ranges",
                                    lambda root, ref: {"CslibFrontier/New.lean": None})
        changed.start()
        self.addCleanup(changed.stop)
        (self.root / "CslibFrontier").mkdir()
        (self.root / "CslibFrontier/New.lean").write_text("def x := 1\n")

    def run_main(self, *flags: str) -> tuple[int, str]:
        out = io.StringIO()
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(self.summary)}), \
                contextlib.redirect_stdout(out):
            code = p.main(["--no-build-check", *flags], root=self.root, build_dir=self.build)
        return code, out.getvalue()

    def test_missing_build_outputs_skip(self) -> None:
        code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertIn("skipped: no build outputs", out)
        self.assertIn("skipped: no build outputs", self.summary.read_text())
        (self.build / "CslibFrontier").mkdir(parents=True)
        code, out = self.run_main()
        self.assertEqual(code, 0)
        self.assertIn("skipped: 1 changed module(s) are not built", out)

    def test_reader_failure_does_not_fail(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        with mock.patch.object(p, "run_reader", side_effect=RuntimeError("boom")):
            code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertIn("skipped: the tool failed (boom)", out)
        self.assertIn("This is not a completed duplication check", self.summary.read_text())

    def test_findings_go_to_the_summary_and_annotations(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        rows = [ALIAS, {"examined": 3, "modules": 2, "missing": []}]
        with mock.patch.object(p, "run_reader", return_value=rows) as reader, \
                mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": "example/library",
                                             "GITHUB_SHA": "merge-sha"}):
            code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertEqual(reader.call_args.args[1].splitlines(), ["lines CslibFrontier.New *"])
        self.assertEqual(reader.call_args.args[2:], (120, 4))
        self.assertIn("1 candidate(s) among the 3 examined declarations.", out)
        self.assertIn("::notice file=CslibFrontier/MCSP/Magnification.lean,line=86,", out)
        self.assertIn("`Cslib.MCSP.MCSPAt` is `Cslib.GapMCSP.yesSet`", self.summary.read_text())
        self.assertIn("https://github.com/example/library/blob/merge-sha/"
                      "CslibFrontier/MCSP/Basic.lean#L40", self.summary.read_text())
        self.assertIn("Record the disposition in the PR", self.summary.read_text())

    def test_summary_file_captures_pure_markdown_without_workflow_commands_and_records_skips(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        artifact_copy = self.root / "lean-advisory-notices.md"
        rows = [ALIAS, {"examined": 3, "modules": 2, "missing": ["CslibFrontier.Missing"]}]
        with mock.patch.object(p, "run_reader", return_value=rows):
            code, out = self.run_main("--github", "--summary-file", str(artifact_copy))
        self.assertEqual(code, 0)
        self.assertIn("::notice ", out)
        copied = artifact_copy.read_text()
        self.assertIn("1 candidate(s) among the 3 examined declarations.", copied)
        self.assertIn("**Incomplete comparison:** 1 library module(s)", copied)
        self.assertNotIn("::notice", copied)

        with mock.patch.object(p, "run_reader", side_effect=RuntimeError("reader crashed")):
            code, _ = self.run_main("--theorems", "--github", "--summary-file", str(artifact_copy))
        self.assertEqual(code, 0)
        copied = artifact_copy.read_text()
        self.assertIn("Duplicate-statement notice skipped: the tool failed (reader crashed)", copied)
        self.assertNotIn("::notice", copied)

    def test_theorems_mode(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        rows = StatementSelectionTests.ROWS
        with mock.patch.object(p, "run_reader", return_value=rows) as reader:
            code, out = self.run_main("--theorems", "--github")
        self.assertEqual(code, 0)
        self.assertEqual(reader.call_args.args[1].splitlines(),
                         ["theorems", "external", "lines CslibFrontier.New *"])
        self.assertIn("2 group(s) of theorems with the same statement", out)
        self.assertIn("title=Possible duplicate statement::", out)
        self.assertIn("### Duplicate-statement notice", self.summary.read_text())
        with mock.patch.object(p, "run_reader", return_value=rows) as reader:
            self.run_main("--theorems", "--no-external")
        self.assertNotIn("external", reader.call_args.args[1].splitlines())

    def test_all_examines_every_module_even_unbuilt(self) -> None:
        (self.root / "CslibFrontier/Old.lean").write_text("theorem t : True := trivial\n")
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        stats = {"examined": 1, "theorems": 1, "modules": 1, "external": 0,
                 "missing": ["CslibFrontier.Old"]}
        with mock.patch.object(p, "run_reader", return_value=[stats]) as reader:
            code, out = self.run_main("--theorems", "--all")
        self.assertEqual(code, 0)
        self.assertEqual(reader.call_args.args[1].splitlines()[2:],
                         ["lines CslibFrontier.New *", "lines CslibFrontier.Old *"])
        self.assertIn("No theorem among the 1 examined", out)
        self.assertIn("1 library module(s) have no build outputs", out)

    def test_tool_failure_in_theorems_mode(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        with mock.patch.object(p, "run_reader", side_effect=RuntimeError("boom")):
            code, out = self.run_main("--theorems")
        self.assertEqual(code, 0)
        self.assertIn("Duplicate-statement notice skipped: the tool failed (boom)", out)

    def test_nothing_changed(self) -> None:
        with mock.patch.object(p, "changed_ranges", lambda root, ref: {}):
            code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertIn("no `CslibFrontier/` definitions added or modified", out)
        self.assertIn("no `CslibFrontier/` definitions added or modified", self.summary.read_text())

    def test_missing_statistics_are_a_skip(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        with mock.patch.object(p, "run_reader", return_value=[]):
            code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertIn("skipped: the tool failed", out)
        self.assertIn("no coverage statistics", self.summary.read_text())
        self.assertNotIn("No candidate parallel definitions", self.summary.read_text())

    def test_partial_coverage_reaches_the_summary(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        rows = [{"examined": 3, "modules": 2, "missing": ["CslibFrontier.Unbuilt"]}]
        with mock.patch.object(p, "run_reader", return_value=rows):
            code, out = self.run_main("--github")
        self.assertEqual(code, 0)
        self.assertIn("**Incomplete comparison:**", out)
        self.assertIn("**Incomplete comparison:**", self.summary.read_text())
        self.assertIn("`CslibFrontier.Unbuilt`", self.summary.read_text())

    def test_both_mode_matches_two_pass_output_byte_for_byte(self) -> None:
        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        defs_rows = [ALIAS, {"examined": 3, "modules": 2, "missing": []}]
        thms_rows = StatementSelectionTests.ROWS
        both_rows = defs_rows + thms_rows

        two_pass_summary = self.root / "two_pass_summary.md"
        both_summary = self.root / "both_summary.md"
        with mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": "example/library",
                                          "GITHUB_SHA": "merge-sha"}):
            with mock.patch.object(p, "run_reader", return_value=defs_rows):
                c1, out1 = self.run_main("--github", "--summary-file", str(two_pass_summary))
            with mock.patch.object(p, "run_reader", return_value=thms_rows):
                c2, out2 = self.run_main("--theorems", "--github", "--summary-file",
                                         str(two_pass_summary))
            self.summary.write_text("")
            with mock.patch.object(p, "run_reader", return_value=both_rows) as reader:
                cb, outb = self.run_main("--both", "--github", "--summary-file", str(both_summary))
        self.assertEqual((c1, c2, cb), (0, 0, 0))
        self.assertEqual(reader.call_count, 1)
        self.assertEqual(reader.call_args.args[1].splitlines(),
                         ["both", "external", "lines CslibFrontier.New *"])
        self.assertEqual(outb, out1 + out2)
        self.assertEqual(both_summary.read_text(), two_pass_summary.read_text())

    def test_both_mode_nothing_changed_failure_and_mutual_exclusion(self) -> None:
        with mock.patch.object(p, "changed_ranges", lambda root, ref: {}):
            code, out = self.run_main("--both", "--github")
        self.assertEqual(code, 0)
        self.assertIn("no `CslibFrontier/` definitions added or modified", out)
        self.assertIn("no `CslibFrontier/` theorems added or modified", out)

        (self.build / "CslibFrontier").mkdir(parents=True)
        (self.build / "CslibFrontier/New.olean").write_text("")
        with mock.patch.object(p, "run_reader", side_effect=RuntimeError("boom")):
            code, out = self.run_main("--both")
        self.assertEqual(code, 0)
        self.assertIn("Parallel-definition notice skipped: the tool failed (boom)", out)
        self.assertIn("Duplicate-statement notice skipped: the tool failed (boom)", out)

        with mock.patch.object(p, "run_reader", return_value=[]):
            code, out = self.run_main("--both")
        self.assertEqual(code, 0)
        self.assertIn("Parallel-definition notice skipped: the tool failed", out)
        self.assertIn("Duplicate-statement notice skipped: the tool failed", out)

        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exc:
            self.run_main("--both", "--theorems")
        self.assertNotEqual(exc.exception.code, 0)


# A compiled module for `CompiledFixtureTests`. Declarations from `-- new` on are examined.
FIXTURE = """module
public import Init
public section

def oldBounded (L : Nat → Prop) (count : Nat → Nat) : Prop :=
  ∀ n, (L n → count n * 3 ≥ 2 * (n + 1) * (n + 2) * (n + 3)) ∧
    (¬ L n → count n * 3 ≤ (n + 1) * (n + 2) * (n + 3))

structure OldReceiver where
  choose : Nat → List Bool → List Bool × (Bool × Bool) × List Bool
  guess : Nat → List Bool → List Bool → Bool

-- new

/-- The same notion for a promise problem: a parallel definition. -/
def newBounded (yes no : Nat → Prop) (count : Nat → Nat) : Prop :=
  ∀ n, (yes n → count n * 3 ≥ 2 * (n + 1) * (n + 2) * (n + 3)) ∧
    (no n → count n * 3 ≤ (n + 1) * (n + 2) * (n + 3))

/-- Reuse: mentions `oldBounded`, so it is not reported against it. -/
def wrapBounded (L : Nat → Prop) (count : Nat → Nat) : Prop :=
  oldBounded L count ∧ ∀ n, (L n → count n * 3 ≥ 2 * (n + 1) * (n + 2) * (n + 3))

abbrev aliasBounded (L : Nat → Prop) (count : Nat → Nat) : Prop := oldBounded L count

structure NewReceiver where
  choose : Nat → List Bool → List Bool × (Bool × Bool) × List Bool
  guess : Nat → List Bool → List Bool → Bool

private def hiddenBounded (L : Nat → Prop) (count : Nat → Nat) : Prop :=
  ∀ n, (L n → count n * 3 ≥ 2 * (n + 1) * (n + 2) * (n + 3)) ∧ True

instance : Inhabited OldReceiver := ⟨⟨fun _ _ => ([], (true, true), []), fun _ _ _ => true⟩⟩

@[deprecated oldBounded (since := "2026-10-25")]
def oldBounded' (L : Nat → Prop) (count : Nat → Nat) : Prop :=
  ∀ n, (L n → count n * 3 ≥ 2 * (n + 1) * (n + 2) * (n + 3)) ∧ False

end
"""


@unittest.skipUnless(shutil.which("lake") and (p.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledFixtureTests(unittest.TestCase):
    """`scripts/ParallelDefs.lean` on a compiled module."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        build = root / "build"
        build.mkdir()
        (root / "ParallelFixture.lean").write_text(FIXTURE)
        subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                        str(build / "ParallelFixture.olean"), str(root / "ParallelFixture.lean")],
                       cwd=p.ROOT, check=True, capture_output=True)
        first = FIXTURE.splitlines().index("-- new") + 1
        last = len(FIXTURE.splitlines())
        cls.build = build
        cls.rows = p.run_reader(build, f"lines ParallelFixture {first}-{last}\n", 20, 4)
        cls.pairs = {(r["a"], r["b"]): r for r in cls.rows if "pair" in r}

    def test_examined_declarations(self) -> None:
        # `newBounded`, `wrapBounded`, `aliasBounded` and `NewReceiver`, but not its fields, the
        # private definition, the instance or the deprecated definition.
        self.assertEqual(self.rows[-1], {"examined": 4, "modules": 1, "missing": []})

    def test_parallel_definition_and_structure(self) -> None:
        bounded = self.pairs[("newBounded", "oldBounded")]
        self.assertGreaterEqual(bounded["pair"], 40)
        self.assertGreaterEqual(bounded["pair"] / min(bounded["as"], bounded["bs"]), 0.3)
        self.assertFalse(bounded["bp"] or bounded["bx"])
        receiver = self.pairs[("NewReceiver", "OldReceiver")]
        self.assertEqual(receiver["pair"], receiver["as"])

    def test_reuse_is_not_reported(self) -> None:
        self.assertNotIn(("wrapBounded", "oldBounded"), self.pairs)
        self.assertNotIn(("aliasBounded", "oldBounded"), self.pairs)

    def test_private_counterparts_are_compared(self) -> None:
        self.assertTrue(self.pairs[("newBounded", "hiddenBounded")]["bp"])
        self.assertFalse([b for _, b in self.pairs if b == "oldBounded'"])

    def test_docstring_edits_are_not_examined(self) -> None:
        lines = FIXTURE.splitlines()
        doc = next(i for i, text in enumerate(lines, 1)
                   if text.startswith("/-- The same notion for a promise problem"))
        build = self.build

        def examined(spec: str) -> int:
            return p.run_reader(build, f"lines ParallelFixture {spec}\n", 20, 4)[-1]["examined"]

        self.assertEqual(examined(f"{doc}-{doc}"), 0)
        self.assertEqual(examined(f"{doc + 1}-{doc + 1}"), 1)

    def test_alias(self) -> None:
        lines = FIXTURE.splitlines()
        line = next(i for i, text in enumerate(lines, 1) if text.startswith("abbrev aliasBounded"))
        aliases = [r for r in self.rows if "alias" in r]
        self.assertEqual(aliases, [{"alias": "aliasBounded", "am": "ParallelFixture", "al": line,
                                    "b": "oldBounded", "bm": "ParallelFixture", "bl": 5,
                                    "bp": False}])

    def test_duplicate_env_and_lines_deduplicates_module(self) -> None:
        first = FIXTURE.splitlines().index("-- new") + 1
        last = len(FIXTURE.splitlines())
        for stdin in (
            f"env ParallelFixture\nlines ParallelFixture {first}-{last}\n",
            f"lines ParallelFixture {first}-{last}\nenv ParallelFixture\n",
            f"env ParallelFixture\nenv ParallelFixture\nlines ParallelFixture {first}-{last}\n",
        ):
            with self.subTest(stdin=stdin):
                rows = p.run_reader(self.build, stdin, 20, 4)
                self.assertEqual(rows, self.rows)

    def test_incomplete_split_outputs_fail_closed(self) -> None:
        for drop in ((".private",), (".server",), (".server", ".private")):
            with self.subTest(drop=drop), tempfile.TemporaryDirectory() as inc_dir:
                inc = pathlib.Path(inc_dir)
                for src in self.build.glob("ParallelFixture.*"):
                    if not any(src.name.endswith(suffix) for suffix in drop):
                        shutil.copy2(src, inc / src.name)
                with self.assertRaises(RuntimeError) as raised:
                    p.run_reader(inc, "lines ParallelFixture *\n", 20, 4)
                self.assertIn("incomplete split module outputs", str(raised.exception))


def _find_colliding_const_names() -> tuple[str, str]:
    """Find two distinct unqualified Lean constant names with identical `Expr.hash` (32-bit)."""
    script = """import Lean
open Lean
private def checkPair (a b : Name) : Bool :=
  let rec wrap : Nat → Expr → Expr
    | 0, e => e
    | n + 1, e => .app (.const `Nat.succ []) (wrap n e)
  let ea := wrap 12 (.const a [])
  let eb := wrap 12 (.const b [])
  ea.hash == eb.hash && ea != eb

#eval show IO Unit from do
  if checkPair `c15494 `c98335 then
    IO.println "PAIR c15494 c98335"
    return
  let mut seen : Std.HashMap UInt64 Name := {}
  for i in [0:500000] do
    let n : Name := .str .anonymous s!"c{i}"
    let h := (Expr.const n []).hash
    if let some m := seen[h]? then
      if checkPair m n then
        IO.println s!"PAIR {m} {n}"
        return
    seen := seen.insert h n
  throw <| IO.userError "no 32-bit Expr.hash collision found in 500000 names"
"""
    out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=p.ROOT, input=script,
                         text=True, check=True, capture_output=True)
    for line in out.stdout.splitlines():
        if line.startswith("PAIR "):
            _, a, b = line.split()
            return a, b
    raise AssertionError(f"expected PAIR line from Lean collision probe, got: {out.stdout!r}")


def _succ_chain(name: str, depth: int = 12) -> str:
    expr = name
    for _ in range(depth):
        expr = f"Nat.succ ({expr})"
    return expr


@unittest.skipUnless(shutil.which("lake") and (p.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledCollisionTests(unittest.TestCase):
    """Regression tests for 32-bit `Expr.hash` collisions in `scripts/ParallelDefs.lean`.

    Regression for the false-positive match on PR #5668 reported by coordinator-6605: before
    keying `bigSubterms`, `table` and `occurrences` by structural `Expr` equality, distinct
    subterms sharing an `Expr.hash` were merged across declarations, dropped inside a single
    declaration (`big.insert e.hash`), and double-counted toward `maxShared`.
    """

    @classmethod
    def setUpClass(cls) -> None:
        cls.const_a, cls.const_b = _find_colliding_const_names()
        chain_a = _succ_chain(cls.const_a, 12)
        chain_b = _succ_chain(cls.const_b, 12)
        src = f"""module
public import Init
public section

def {cls.const_a} : Nat := 1
def {cls.const_b} : Nat := 2

def oldA1 : Nat := {chain_a}
def oldB1 : Nat := {chain_b}
def oldB2 : Nat := {chain_b}
def bothUnexamined : Nat × Nat := ({chain_a}, {chain_b})

def withLam (α : Type) (P : α → Nat → Prop) : α → Prop :=
  fun x => P x 1 ∧ P x 2 ∧ P x 3 ∧ P x 4 ∧ P x 5

-- new

def newA : Nat := {chain_a}
def newB : Nat := {chain_b}
def bothExamined : Nat × Nat := ({chain_a}, {chain_b})

def withForall (α : Type) (P : α → Nat → Prop) : Prop :=
  ∀ x : α, P x 1 ∧ P x 2 ∧ P x 3 ∧ P x 4 ∧ P x 5

end
"""
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        build = root / "build"
        build.mkdir()
        (root / "CollisionFixture.lean").write_text(src)
        subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                        str(build / "CollisionFixture.olean"),
                        str(root / "CollisionFixture.lean")],
                       cwd=p.ROOT, check=True, capture_output=True)
        lines = src.splitlines()
        first = lines.index("-- new") + 1
        last = len(lines)
        cls.build = build
        cls.spec = f"lines CollisionFixture {first}-{last}\n"
        cls.both_line = next(i for i, line in enumerate(lines, 1)
                             if line.startswith("def bothExamined "))
        # `chain_a` occurs in 4 defs (`oldA1`, `bothUnexamined`, `newA`, `bothExamined`);
        # `chain_b` occurs in 5 defs (`oldB1`, `oldB2`, `bothUnexamined`, `newB`, `bothExamined`).
        cls.rows_all = p.run_reader(build, cls.spec, 15, 10)
        cls.pairs_all = {frozenset((r["a"], r["b"])): r for r in cls.rows_all if "pair" in r}
        cls.rows_cap4 = p.run_reader(build, cls.spec, 15, 4)
        cls.pairs_cap4 = {frozenset((r["a"], r["b"])): r for r in cls.rows_cap4 if "pair" in r}

    def test_colliding_constants_are_not_falsely_paired(self) -> None:
        for a in ("newA", "oldA1"):
            for b in ("newB", "oldB1", "oldB2"):
                self.assertNotIn(frozenset((a, b)), self.pairs_all, f"false pair {(a, b)}")

    def test_intra_body_collision_preserves_both_subterms(self) -> None:
        # Both `bothExamined` (pass 1 `bigSubterms`) and `bothUnexamined` (pass 2
        # `matchingSubterms`) contain BOTH colliding `Nat.succ` chains of size 25.
        for x, y, expected, forbidden in (
            ("newA", "oldA1", self.const_a, self.const_b),
            ("newA", "bothUnexamined", self.const_a, self.const_b),
            ("newA", "bothExamined", self.const_a, self.const_b),
            ("bothExamined", "oldA1", self.const_a, self.const_b),
            ("newB", "oldB1", self.const_b, self.const_a),
            ("newB", "oldB2", self.const_b, self.const_a),
            ("newB", "bothUnexamined", self.const_b, self.const_a),
            ("newB", "bothExamined", self.const_b, self.const_a),
            ("bothExamined", "oldB1", self.const_b, self.const_a),
            ("bothExamined", "oldB2", self.const_b, self.const_a),
        ):
            with self.subTest(pair=(x, y)):
                row = self.pairs_all[frozenset((x, y))]
                self.assertEqual(row["pair"], 25)
                self.assertIn(expected, row["c"])
                self.assertNotIn(forbidden, row["c"])
        # Examining `bothExamined` alone verifies `bigSubterms` itself does not overwrite one
        # colliding subterm with the other inside the same body.
        solo_spec = f"lines CollisionFixture {self.both_line}-{self.both_line}\n"
        solo = {(r["a"], r["b"]): r for r in p.run_reader(self.build, solo_spec, 15, 10)
                if "pair" in r}
        for other, expected, forbidden in (
            ("oldA1", self.const_a, self.const_b),
            ("newA", self.const_a, self.const_b),
            ("oldB1", self.const_b, self.const_a),
            ("newB", self.const_b, self.const_a),
        ):
            with self.subTest(solo_other=other):
                row = solo[("bothExamined", other)]
                self.assertEqual(row["pair"], 25)
                self.assertIn(expected, row["c"])
                self.assertNotIn(forbidden, row["c"])

    def test_max_shared_counts_structural_expr_not_raw_hash(self) -> None:
        # `chain_a` (4 defs) survives `max_shared=4` despite colliding `chain_b` (5 defs; 7 raw
        # unique defs hitting the same 32-bit hash). `chain_b` itself is filtered out (> 4).
        for x, y in (
            ("newA", "oldA1"),
            ("newA", "bothUnexamined"),
            ("newA", "bothExamined"),
            ("bothExamined", "oldA1"),
        ):
            row = self.pairs_cap4[frozenset((x, y))]
            self.assertEqual(row["pair"], 25)
            self.assertIn(self.const_a, row["c"])
            self.assertNotIn(self.const_b, row["c"])
        for x, y in (
            ("newB", "oldB1"),
            ("newB", "oldB2"),
            ("newB", "bothUnexamined"),
            ("newB", "bothExamined"),
            ("bothExamined", "oldB1"),
            ("bothExamined", "oldB2"),
        ):
            self.assertNotIn(frozenset((x, y)), self.pairs_cap4)

    def test_lam_and_forall_root_hash_collision_not_matched(self) -> None:
        # In Lean 4, `Expr.lam` and `Expr.forallE` mix identically in `Expr.hash` with no tag.
        # `withLam` and `withForall` share their inner body (`P x 1 ∧ ... ∧ P x 5`), not the root.
        row = self.pairs_all[frozenset(("withForall", "withLam"))]
        self.assertLess(row["pair"], min(row["as"], row["bs"]))


# A compiled module for `CompiledStatementFixtureTests`.
STATEMENT_FIXTURE = """module
public import Init
public section

theorem add_comm_copy (n m : Nat) : n + m = m + n := Nat.add_comm n m

private theorem add_comm_private (x y : Nat) : x + y = y + x := by omega

@[deprecated add_comm_copy (since := "2026-11-01")]
theorem add_comm_old (n m : Nat) : n + m = m + n := by omega

theorem ge_copy (a b : Nat) (h : a ≤ b) : b ≥ a := h

theorem le_copy (a b : Nat) (h : a ≤ b) : a ≤ b := h

theorem and_left (a b : Nat) (h : a ≤ b ∧ b ≤ a) : a ≤ b := h.1

theorem and_right (a b : Nat) (h : a ≤ b ∧ b ≤ a) : b ≤ a := h.2

theorem inst_ab {α : Type} [Inhabited α] [BEq α] (x : α) :
    (x == default) = (x == default) := rfl

theorem inst_ba {α : Type u} [BEq α] [Inhabited α] (y : α) :
    (y == default) = (y == default) := rfl

theorem hyp_ab (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

theorem hyp_ba (a b : Nat) (h₁ : a ≤ b) (c : Nat) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

theorem my_add_zero (n : Nat) : n + 0 = n := rfl

@[expose] def bump (n : Nat) : Nat := n + 1

theorem bump_eq (n : Nat) : bump n = n + 1 := rfl

@[expose] def suppliedDefault : Nat := 3

theorem refl_default (n : Nat := suppliedDefault) : n = n := rfl

theorem refl_plain (n : Nat) : n = n := rfl

end
"""


@unittest.skipUnless(shutil.which("lake") and (p.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledStatementFixtureTests(unittest.TestCase):
    """`scripts/ParallelDefs.lean` comparing statements on a compiled module and on Lean core."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        build = root / "build"
        build.mkdir()
        (root / "StatementFixture.lean").write_text(STATEMENT_FIXTURE)
        subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                        str(build / "StatementFixture.olean"),
                        str(root / "StatementFixture.lean")],
                       cwd=p.ROOT, check=True, capture_output=True)
        cls.build = build
        cls.rows = p.run_reader(build, "theorems\nexternal\nlines StatementFixture *\n", 0, 0)
        cls.groups = {frozenset(t["n"] for t in r["thms"]): r for r in cls.rows if "thms" in r}

    def line(self, name: str) -> int:
        return next(i for i, text in enumerate(STATEMENT_FIXTURE.splitlines(), 1)
                    if text.startswith(f"theorem {name} "))

    def test_statistics(self) -> None:
        # All theorems but the deprecated one and the equation lemma of `bump`.
        self.assertEqual(self.rows[-1]["examined"], 14)
        self.assertEqual(self.rows[-1]["theorems"], 14)
        self.assertGreater(self.rows[-1]["external"], 100)

    def test_private_copy_and_core_theorem(self) -> None:
        row = self.groups[frozenset({"add_comm_copy", "add_comm_private"})]
        self.assertTrue(row["exact"])
        self.assertIn({"n": "Nat.add_comm", "m": "Init.Data.Nat.Basic"}, row["ext"])
        copy = next(t for t in row["thms"] if t["n"] == "add_comm_copy")
        self.assertEqual((copy["l"], copy["p"], copy["al"]),
                         (self.line("add_comm_copy"), False, "Nat.add_comm"))
        self.assertTrue(next(t for t in row["thms"] if t["n"] == "add_comm_private")["p"])

    def test_normalizations(self) -> None:
        for names in ({"ge_copy", "le_copy"}, {"inst_ab", "inst_ba"}, {"hyp_ab", "hyp_ba"}):
            self.assertFalse(self.groups[frozenset(names)]["exact"], names)
        self.assertIn("Nat.le_trans",
                      [x["n"] for x in self.groups[frozenset({"hyp_ab", "hyp_ba"})]["ext"]])

    def test_default_argument_dropped(self) -> None:
        # The key drops the default `suppliedDefault`, so the fingerprint must not count it: the
        # theorem without the default finds the one with it, and conversely.
        self.assertIn(frozenset({"refl_default", "refl_plain"}), self.groups)
        for name, other in (("refl_plain", "refl_default"), ("refl_default", "refl_plain")):
            line = self.line(name)
            rows = p.run_reader(self.build, f"theorems\nlines StatementFixture {line}-{line}\n",
                                0, 0)
            self.assertIn({name, other}, [{t["n"] for t in r["thms"]} for r in rows if "thms" in r])

    def test_different_statements_stay_apart(self) -> None:
        for names in self.groups:
            self.assertFalse({"and_left", "and_right"} <= names)
            self.assertNotIn("bump_eq", names)

    def test_core_only(self) -> None:
        row = self.groups[frozenset({"my_add_zero"})]
        self.assertEqual(row["ext"], [{"n": "Nat.add_zero", "m": "Init.Core"}])

    def test_without_dependencies_and_with_lines(self) -> None:
        line = self.line("hyp_ab")
        rows = p.run_reader(self.build, f"theorems\nlines StatementFixture {line}-{line}\n", 0, 0)
        self.assertEqual([[(t["n"], t["x"]) for t in r["thms"]] for r in rows if "thms" in r],
                         [[("hyp_ab", True), ("hyp_ba", False)]])
        self.assertEqual(rows[-1]["examined"], 1)
        self.assertEqual(rows[-1]["external"], 0)

    def test_env_and_lines_for_same_module_no_self_duplicate(self) -> None:
        bump_line = self.line("bump_eq")
        hyp_line = self.line("hyp_ab")
        # Sending `env M` alongside `lines M ...` must not load `M` twice or flag `[T, T]`.
        for stdin in (
            f"theorems\nenv StatementFixture\nlines StatementFixture {bump_line}-{bump_line}\n",
            f"theorems\nlines StatementFixture {bump_line}-{bump_line}\nenv StatementFixture\n",
        ):
            with self.subTest(stdin=stdin):
                rows = p.run_reader(self.build, stdin, 0, 0)
                self.assertEqual([r for r in rows if "thms" in r], [])
                self.assertEqual(rows[-1]["examined"], 1)
                self.assertEqual(rows[-1]["theorems"], 14)
                self.assertEqual(rows[-1]["modules"], 1)
        # Multiple `lines` directives for the same module merge ranges without duplicating `M`.
        rows = p.run_reader(
            self.build,
            f"theorems\nenv StatementFixture\nlines StatementFixture {bump_line}-{bump_line}\n"
            f"lines StatementFixture {hyp_line}-{hyp_line}\n",
            0, 0,
        )
        self.assertEqual([[(t["n"], t["x"]) for t in r["thms"]] for r in rows if "thms" in r],
                         [[("hyp_ab", True), ("hyp_ba", False)]])
        self.assertEqual(rows[-1]["examined"], 2)
        self.assertEqual(rows[-1]["theorems"], 14)
        self.assertEqual(rows[-1]["modules"], 1)

    def test_theorems_mode_rejects_incomplete_split_outputs_and_accepts_classic(self) -> None:
        for drop in ((".private",), (".server",), (".server", ".private")):
            with self.subTest(drop=drop), tempfile.TemporaryDirectory() as inc_dir:
                inc = pathlib.Path(inc_dir)
                for src in self.build.glob("StatementFixture.*"):
                    if not any(src.name.endswith(suffix) for suffix in drop):
                        shutil.copy2(src, inc / src.name)
                with self.assertRaises(RuntimeError) as raised:
                    p.run_reader(inc, "theorems\nlines StatementFixture *\n", 0, 0)
                self.assertIn("incomplete split module outputs", str(raised.exception))
        # Control: a classic non-`module` `.olean` (no `.server`/`.private`) still succeeds.
        with tempfile.TemporaryDirectory() as classic_dir:
            root = pathlib.Path(classic_dir)
            build = root / "build"
            build.mkdir()
            (root / "ClassicThm.lean").write_text("theorem classic_ok : 1 = 1 := rfl\n")
            subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                            str(build / "ClassicThm.olean"), str(root / "ClassicThm.lean")],
                           cwd=p.ROOT, check=True, capture_output=True)
            rows = p.run_reader(build, "theorems\nlines ClassicThm *\n", 0, 0)
            self.assertEqual(rows[-1]["modules"], 1)
            self.assertEqual(rows[-1]["theorems"], 1)
            self.assertEqual(rows[-1]["examined"], 1)


# The statements from #4466, including the Fin-index notation and generated additive theorem.
# Mathlib states these identities in reverse using natural-number indices (`xs[i.1]`).
LIST_STATEMENT_FIXTURE = """module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public section
open scoped BigOperators

@[to_additive]
theorem prod_map_eq_prod_fin {α β : Type*} [CommMonoid β] (xs : List α) (f : α → β) :
    (xs.map f).prod = ∏ i : Fin xs.length, f xs[i] := by
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  rfl

theorem index_left (xs : List Nat) (i j : Fin xs.length)
    (h : xs[i] ≤ xs[j] ∧ xs[j] ≤ xs[i]) : xs[i] ≤ xs[j] := h.1

theorem index_right (xs : List Nat) (i j : Fin xs.length)
    (h : xs[i] ≤ xs[j] ∧ xs[j] ≤ xs[i]) : xs[j] ≤ xs[i] := h.2

theorem list_left (xs ys : List Nat) (i : Nat) (hx : i < xs.length) (hy : i < ys.length)
    (h : xs[i] ≤ ys[i] ∧ ys[i] ≤ xs[i]) : xs[i] ≤ ys[i] := h.1

theorem list_right (xs ys : List Nat) (i : Nat) (hx : i < xs.length) (hy : i < ys.length)
    (h : xs[i] ≤ ys[i] ∧ ys[i] ≤ xs[i]) : ys[i] ≤ xs[i] := h.2
"""


@unittest.skipUnless(shutil.which("lake") and (p.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledListStatementFixtureTests(unittest.TestCase):
    """The real list-indexing statements, through compilation and the dependency reader."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        build = root / "build"
        build.mkdir()
        source = root / "ListStatementFixture.lean"
        source.write_text(LIST_STATEMENT_FIXTURE)
        subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                        str(build / "ListStatementFixture.olean"), str(source)],
                       cwd=p.ROOT, check=True, capture_output=True)
        cls.rows = p.run_reader(build, "theorems\nexternal\nlines ListStatementFixture *\n", 0, 0)

    def test_reversed_product_and_generated_sum_find_mathlib(self) -> None:
        for operation in ("prod", "sum"):
            with self.subTest(operation=operation):
                name = f"{operation}_map_eq_{operation}_fin"
                row = next((r for r in self.rows
                            if any(t["n"] == name for t in r.get("thms", []))), None)
                self.assertIsNotNone(row, name)
                self.assertFalse(row["exact"])
                self.assertIn({"n": f"Fin.{operation}_univ_fun_getElem",
                               "m": "Mathlib.Algebra.BigOperators.Fin"}, row["ext"])

    def test_different_indices_and_lists_stay_apart(self) -> None:
        self.assertEqual(self.rows[-1]["examined"], 6)
        for row in self.rows:
            names = {t["n"] for t in row.get("thms", [])}
            self.assertFalse({"index_left", "index_right"} <= names)
            self.assertFalse({"list_left", "list_right"} <= names)


@unittest.skipUnless(shutil.which("lake") and (p.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledBothFixtureTests(unittest.TestCase):
    """Single-pass `both` mode and lazy `.olean` early-exit on compiled fixtures."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        cls.build = root / "build"
        cls.build.mkdir()
        (root / "BothA.lean").write_text(
            "def oldVal (n : Nat) : Nat := (n + 1) * (n + 2) + (n + 3) * (n + 4)\n"
            "theorem old_thm (a b : Nat) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := "
            "Nat.le_antisymm h1 h2\n"
        )
        (root / "BothB.lean").write_text(
            "def newVal (m : Nat) : Nat := (m + 1) * (m + 2) + (m + 3) * (m + 4)\n"
            "theorem new_thm (x y : Nat) (h2 : y ≤ x) (h1 : x ≤ y) : x = y := "
            "Nat.le_antisymm h1 h2\n"
        )
        for mod in ("BothA", "BothB"):
            subprocess.run(["lake", "env", "lean", f"--root={root}", "-o",
                            str(cls.build / f"{mod}.olean"), str(root / f"{mod}.lean")],
                           cwd=p.ROOT, check=True, capture_output=True)
        # An unreadable `env`-only `.olean` proves 0-examined early-exit does not read `env` files.
        (cls.build / "UnreadableEnv.olean").write_text("not an olean")

    def test_both_matches_two_separate_passes(self) -> None:
        defs_rows = p.run_reader(self.build, "env BothA\nlines BothB *\n", 10, 4)
        thms_rows = p.run_reader(self.build, "theorems\nenv BothA\nlines BothB *\n", 10, 4)
        both_rows = p.run_reader(self.build, "both\nenv BothA\nlines BothB *\n", 10, 4)
        self.assertEqual(both_rows, defs_rows + thms_rows)

    def test_lazy_early_exit_skips_env_oleans_and_external_scans(self) -> None:
        zero_defs = p.run_reader(
            self.build, "env UnreadableEnv\nenv BothA\nlines BothB 2-2\n", 10, 4
        )
        self.assertEqual(zero_defs, [{"examined": 0, "modules": 3, "missing": []}])
        zero_thms = p.run_reader(
            self.build, "theorems\nexternal\nenv UnreadableEnv\nenv BothA\nlines BothB 1-1\n",
            10, 4,
        )
        self.assertEqual(zero_thms, [{"examined": 0, "theorems": 0, "modules": 3,
                                      "external": 0, "missing": []}])


if __name__ == "__main__":
    unittest.main()
