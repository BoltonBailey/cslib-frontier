#!/usr/bin/env python3
"""Unit tests for scripts/upstream_plan.py using isolated temporary checkouts."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import upstream_plan  # noqa: E402


APACHE = (
    "/-\n"
    "Copyright (c) 2026 Ada Lovelace. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: Ada Lovelace\n"
    "-/\n\n"
)


class RepoFixtureTestCase(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="test-upstream-plan-")
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.repo = self.base / "repo"
        (self.repo / "CslibFrontier").mkdir(parents=True)
        (self.repo / "scripts").mkdir(parents=True)
        self.write(
            "CslibFrontier/Init.lean",
            APACHE
            + "module\n"
            + "-- upstream: local-only (project root)\n\n"
            + "public import Cslib.Init\n",
        )

    def write(self, rel: str, content: str) -> Path:
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def run_cli(self, *args: str) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                code = upstream_plan.main(list(args), root=self.repo)
            except SystemExit as exc:
                code = exc.code if isinstance(exc.code, int) else 1
        return code, out.getvalue(), err.getvalue()


class MarkerParsingTests(unittest.TestCase):
    def test_classifies_all_repository_marker_forms(self) -> None:
        plain = upstream_plan.parse_marker("candidate")
        self.assertEqual(plain.kind, "cslib-candidate")

        ann = upstream_plan.parse_marker("candidate (addition to `Cslib/Probability/PMF.lean`)")
        self.assertEqual(ann.kind, "cslib-annotated")
        self.assertEqual(ann.target_dest, "Cslib/Probability/PMF.lean")
        self.assertTrue(ann.is_addition)

        false_ml = upstream_plan.parse_marker(
            "candidate (the `Primcodable` coding of Mathlib's `L.BoundedFormula` is a named def)"
        )
        self.assertEqual(false_ml.kind, "cslib-annotated")

        ml_new = upstream_plan.parse_marker(
            "candidate (Mathlib, a new file `Mathlib/Probability/Distributions/Gaussian/` "
            "`Borell.lean`)"
        )
        self.assertEqual(ml_new.kind, "mathlib-candidate")
        self.assertEqual(
            ml_new.target_dest, "Mathlib/Probability/Distributions/Gaussian/Borell.lean"
        )
        self.assertEqual(ml_new.dest_kind, "new-file")
        self.assertFalse(ml_new.split_target)

        ml_add = upstream_plan.parse_marker(
            "candidate (Mathlib, `Mathlib/Data/Fintype/BigOperators.lean`, "
            "next to `Fintype.card_filter_piFinset_eq`)"
        )
        self.assertEqual(ml_add.kind, "mathlib-candidate")
        self.assertEqual(ml_add.target_dest, "Mathlib/Data/Fintype/BigOperators.lean")
        self.assertEqual(ml_add.dest_kind, "existing-or-beside")

        ml_dir = upstream_plan.parse_marker(
            "candidate (Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/`)"
        )
        self.assertEqual(ml_dir.kind, "mathlib-candidate")
        self.assertEqual(ml_dir.dest_kind, "directory")

        ml_short = upstream_plan.parse_marker("candidate (Mathlib GroupTheory/Perm/Cycle)")
        self.assertEqual(ml_short.kind, "mathlib-candidate")
        self.assertEqual(ml_short.target_dest, "Mathlib/GroupTheory/Perm/Cycle")

        ml_split = upstream_plan.parse_marker(
            "candidate (the `Real` lemmas to Mathlib, `Mathlib/Analysis/SpecialFunctions/Log/Base`; "
            "`Cslib.BitString.logb_card` to cslib)"
        )
        self.assertEqual(ml_split.kind, "mathlib-candidate")
        self.assertTrue(ml_split.split_target)

        ml_bare = upstream_plan.parse_marker("candidate (Mathlib)")
        self.assertEqual(ml_bare.kind, "mathlib-candidate")
        self.assertIsNone(ml_bare.target_dest)
        self.assertEqual(ml_bare.dest_kind, "unspecified")

        core = upstream_plan.parse_marker("candidate (Batteries, `Batteries/Data/Except.lean`)")
        self.assertEqual(core.kind, "core-candidate")
        self.assertEqual(core.target_dest, "Batteries/Data/Except.lean")

        sub = upstream_plan.parse_marker("submitted #1111 @3441fa81")
        self.assertEqual(sub.kind, "submitted")
        self.assertEqual(sub.pr, 1111)
        self.assertEqual(sub.sha, "3441fa81")
        self.assertEqual(sub.group_label, "#1111")

        vend = upstream_plan.parse_marker(
            "vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)"
        )
        self.assertEqual(vend.kind, "vendored")
        self.assertEqual((vend.owner, vend.branch, vend.sha), ("crei", "crei/tidy-universal", "7f7c0696"))

        subset = upstream_plan.parse_marker("subset of alice/topic @abcdef01")
        self.assertEqual(subset.kind, "vendored")
        self.assertEqual((subset.owner, subset.branch), ("alice", "alice/topic"))

        merged = upstream_plan.parse_marker("merged @deadbeef01")
        self.assertEqual(merged.kind, "merged")
        self.assertEqual(merged.sha, "deadbeef01")

        local = upstream_plan.parse_marker("local-only (scaffolding)")
        self.assertEqual(local.kind, "local-only")
        self.assertEqual(local.note, "scaffolding")

    def test_lexer_joins_wrapped_marker_and_ignores_nested_comments_and_strings(self) -> None:
        text = (
            APACHE
            + "module\n"
            + "/- outer /- inner\n-- upstream: submitted #999\n-/ still comment -/\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/`\n"
            + "-- `Borell.lean`)\n"
            + "-- vendored: adapted lemma name\n\n"
            + "public import CslibFrontier.Init\n"
            + "public /- note -/ import CslibFrontier.Foundations.PubDep\n"
            + "import all\n  CslibFrontier.Foundations.PrivDep\n\n"
            + "/-!\n# Borell Theorem\n-/\n\n"
            + "public section\n"
            + 'def rawStr : String := r#"\n-- upstream: vendored x:y @1234567\n"#\n'
            + "theorem foo' (x' : Nat) : x' = x' := rfl -- -- upstream: merged @1234567\n"
            + "private lemma helper' : True := trivial\n"
            + "section Inner\n"
            + "def innerPub : Nat := 1\n"
            + "end Inner\n"
            + "theorem stillPub : True := trivial\n"
            + "end\n"
            + "def privateByModuleDefault : Nat := 0\n"
            + "public def explicitPub : Nat := 2\n"
        )
        has_mod, imports = upstream_plan.parse_header_imports(text)
        self.assertTrue(has_mod)
        self.assertEqual(
            [(i.module, i.is_public, i.is_all) for i in imports],
            [
                ("CslibFrontier.Init", True, False),
                ("CslibFrontier.Foundations.PubDep", True, False),
                ("CslibFrontier.Foundations.PrivDep", False, True),
            ],
        )
        spans, has_vnote, authors, docs, code = upstream_plan.lex_comments_and_code(text)
        self.assertEqual(len(spans), 1)
        info = upstream_plan.parse_marker(spans[0].status)
        self.assertEqual(info.kind, "mathlib-candidate")
        self.assertEqual(info.target_dest, "Mathlib/Probability/Borell.lean")
        self.assertEqual(info.dest_kind, "new-file")
        self.assertTrue(has_vnote)
        self.assertEqual(authors, "Ada Lovelace")
        self.assertEqual(len(docs), 1)
        # Public decls: rawStr, foo', innerPub, stillPub, explicitPub = 5.
        self.assertEqual(upstream_plan.count_public_decls(code, has_mod), 5)


class DagAndClosureTests(RepoFixtureTestCase):
    def test_diamond_dag_merged_shim_leaves_and_slice(self) -> None:
        self.write(
            "references.bib",
            "@book{AroraBarak09,\n  title = {Computational Complexity}\n}\n\n"
            "@misc{MilewskiDao,\n  title = {Dao of FP}\n}\n\n"
            "@article{Sipser2013,\n  title = {Theory of Computation}\n}\n",
        )
        self.write(
            "CslibFrontier/Foundations/MergedShim.lean",
            APACHE
            + "module -- shake: keep-all\n"
            + "-- upstream: merged @12345678\n\n"
            + "public import Cslib.Foundations.MergedShim\n",
        )
        # Diamond: Top -> {Left (public), Right (private)} -> Base -> {Init, MergedShim}.
        self.write(
            "CslibFrontier/Foundations/Base.lean",
            APACHE
            + "module\n-- upstream: candidate\n\n"
            + "public import CslibFrontier.Init\n"
            + "public import CslibFrontier.Foundations.MergedShim\n\n"
            + "/-!\n# Base\n\nFollows [AroraBarak09, Theorem 1] and [MilewskiDao].\n-/\n\n"
            + "public section\ndef baseDef : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Foundations/Left.lean",
            APACHE
            + "module\n-- upstream: candidate\n\n"
            + "public import CslibFrontier.Foundations.Base\n\n"
            + "public section\ndef leftDef : Nat := baseDef\n",
        )
        self.write(
            "CslibFrontier/Foundations/Right.lean",
            APACHE
            + "module\n-- upstream: candidate\n\n"
            + "public import CslibFrontier.Init\n"
            + "import CslibFrontier.Foundations.Base\n\n"
            + "/-!\n# Right\n\nUses [Sipser2013].\n-/\n\n"
            + "public section\ntheorem rightThm : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Foundations/Top.lean",
            APACHE
            + "module\n-- upstream: candidate\n\n"
            + "public import CslibFrontier.Foundations.Left\n"
            + "import CslibFrontier.Foundations.Right\n\n"
            + "public section\ntheorem topThm : True := trivial\n",
        )

        graph_single = upstream_plan.scan_repository(self.repo, workers=1)
        graph_multi = upstream_plan.scan_repository(self.repo, workers=2)
        self.assertEqual(
            graph_single.compute_summary(top=5),
            graph_multi.compute_summary(top=5),
        )

        leaves = graph_single.compute_leaves(target="cslib")
        self.assertEqual(leaves["total_leaves"], 1)
        base_leaf = leaves["leaves"][0]
        self.assertEqual(base_leaf["module"], "CslibFrontier.Foundations.Base")
        # Both Left and Right have Base as their sole active local dependency.
        self.assertEqual(base_leaf["direct_unblocks"], 2)
        self.assertEqual(base_leaf["public_importers"], 1)
        self.assertEqual(base_leaf["private_importers"], 1)
        # Diamond fan-out is {Left, Right, Top} = 3 (not double-counted as 4).
        self.assertEqual(base_leaf["transitive_fanout"], 3)
        self.assertEqual(base_leaf["citations"], ["AroraBarak09", "MilewskiDao"])

        sl = graph_single.compute_slice(["CslibFrontier.Foundations.Top"], include_bib=True)
        self.assertIsNone(sl["cycle"])
        self.assertTrue(sl["directly_exportable_cslib"])
        self.assertEqual(sl["total_modules"], 4)
        self.assertEqual(sl["max_layer"], 2)
        mods = [m["module"] for m in sl["modules"]]
        self.assertEqual(mods[0], "CslibFrontier.Foundations.Base")
        self.assertEqual(mods[-1], "CslibFrontier.Foundations.Top")
        self.assertEqual(
            set(mods[1:3]),
            {"CslibFrontier.Foundations.Left", "CslibFrontier.Foundations.Right"},
        )
        self.assertEqual(
            sl["breakdown"]["merged_shims"], ["CslibFrontier.Foundations.MergedShim"]
        )
        self.assertEqual(sl["citations"], ["AroraBarak09", "MilewskiDao", "Sipser2013"])
        self.assertIn("@book{AroraBarak09,", sl["bibtex"])
        self.assertIn("@misc{MilewskiDao,", sl["bibtex"])
        self.assertIn("@article{Sipser2013,", sl["bibtex"])

        top_item = sl["modules"][-1]
        self.assertEqual(top_item["local_public_deps"], ["CslibFrontier.Foundations.Left"])
        self.assertEqual(top_item["local_private_deps"], ["CslibFrontier.Foundations.Right"])

    def test_slice_partitions_vendored_submitted_mathlib_and_annotated_blockers(self) -> None:
        self.write(
            "CslibFrontier/Machine/Vendored.lean",
            APACHE + "module\n-- upstream: vendored crei:crei/tidy @abcdef12\n",
        )
        self.write(
            "CslibFrontier/Machine/Submitted.lean",
            APACHE + "module\n-- upstream: submitted #1111 @3441fa81\n",
        )
        self.write(
            "CslibFrontier/Foundations/MathHelper.lean",
            APACHE + "module\n-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Basic.lean`)\n",
        )
        self.write(
            "CslibFrontier/Foundations/CslibAdd.lean",
            APACHE + "module\n-- upstream: candidate (addition to `Cslib/Foo.lean`)\n",
        )
        self.write(
            "CslibFrontier/Complexity/Headline.lean",
            APACHE
            + "module\n-- upstream: candidate\n\n"
            + "public import CslibFrontier.Init\n"
            + "public import CslibFrontier.Machine.Vendored\n"
            + "import CslibFrontier.Machine.Submitted\n"
            + "import CslibFrontier.Foundations.MathHelper\n"
            + "import CslibFrontier.Foundations.CslibAdd\n",
        )
        code, out, err = self.run_cli("slice", "--json", "CslibFrontier.Complexity.Headline")
        self.assertEqual(code, 0, err)
        data = json.loads(out)
        self.assertFalse(data["directly_exportable_cslib"])
        bd = data["breakdown"]
        self.assertEqual(bd["cslib_candidate"], ["CslibFrontier.Complexity.Headline"])
        self.assertEqual(bd["cslib_annotated"], ["CslibFrontier.Foundations.CslibAdd"])
        self.assertEqual(bd["mathlib_candidate"], ["CslibFrontier.Foundations.MathHelper"])
        self.assertEqual(bd["submitted"], {"#1111": ["CslibFrontier.Machine.Submitted"]})
        self.assertEqual(bd["vendored"], {"crei:crei/tidy": ["CslibFrontier.Machine.Vendored"]})

    def test_cycles_and_self_loops_are_guarded_cleanly(self) -> None:
        self.write(
            "CslibFrontier/Bad/A.lean",
            APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.Bad.B\n",
        )
        self.write(
            "CslibFrontier/Bad/B.lean",
            APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.Bad.A\n",
        )
        self.write(
            "CslibFrontier/Bad/Self.lean",
            APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.Bad.Self\n",
        )
        self.write(
            "CslibFrontier/Good/Leaf.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )

        graph = upstream_plan.scan_repository(self.repo)
        self.assertEqual(len(graph.cycles), 2)
        leaves = graph.compute_leaves(target="cslib")
        self.assertEqual([e["module"] for e in leaves["leaves"]], ["CslibFrontier.Good.Leaf"])
        batches = graph.compute_batches(target="cslib")
        for b in batches["batches"]:
            for m in b["modules"]:
                self.assertFalse(m.startswith("CslibFrontier.Bad."))

        code, out, _ = self.run_cli("slice", "--json", "CslibFrontier.Bad.A")
        self.assertEqual(code, 1)
        data = json.loads(out)
        self.assertEqual(
            data["cycle"],
            ["CslibFrontier.Bad.A", "CslibFrontier.Bad.B", "CslibFrontier.Bad.A"],
        )


class ReadinessAndBatchBudgetTests(RepoFixtureTestCase):
    def test_baselines_docstring_issues_and_submitted_stacking(self) -> None:
        self.write(
            "scripts/projection_chains_baseline.json",
            json.dumps({"CslibFrontier/Algo/Proj.lean": 3}),
        )
        self.write(
            "scripts/security_premises_baseline.json",
            json.dumps({"Decl.one": {"module": "CslibFrontier/Crypto/Sec.lean", "premises": ["h"]}}),
        )
        self.write(
            "scripts/reduction_witnesses_baseline.json",
            json.dumps({"Decl.red": {"module": "CslibFrontier/Crypto/Sec.lean", "kind": "gap"}}),
        )
        self.write(
            "CslibFrontier/Algo/Proj.lean",
            APACHE
            + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n"
            + "/-!\n# Proj\n\nFormalizes Theorem 2 (#4400). "
            + "Check `6 * #6 + 14 * #14 <= 41` and cslib PR #1129.\n"
            + "Full running time remains open in `#3076`.\n-/\n",
        )
        self.write(
            "CslibFrontier/Crypto/Sec.lean",
            APACHE
            + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n"
            + "-- upstream: submitted #1062 @b2b8dcdf\n",
        )
        self.write(
            "CslibFrontier/Crypto/SubBase.lean",
            APACHE + "module\n-- upstream: submitted #1069 @1d14c55a\n",
        )
        self.write(
            "CslibFrontier/Crypto/OnSub.lean",
            APACHE
            + "module\n-- upstream: candidate\nimport CslibFrontier.Crypto.SubBase\n",
        )

        graph = upstream_plan.scan_repository(self.repo)
        proj = graph.modules["CslibFrontier.Algo.Proj"]
        self.assertEqual(proj.issue_refs, (3076, 4400))
        self.assertEqual(proj.open_gap_refs, (3076,))
        self.assertIn("baseline:projection_chains(3)", proj.warnings)
        self.assertIn("docstring-open-gap:#3076", proj.warnings)
        self.assertIn("docstring-issue-ref:#4400", proj.warnings)

        sec = graph.modules["CslibFrontier.Crypto.Sec"]
        self.assertIn("baseline:security_premises(1)", sec.warnings)
        self.assertIn("baseline:reduction_witnesses_gap(1)", sec.warnings)
        self.assertIn("embedded-upstream-block:submitted:#1062", sec.warnings)

        strict_leaves = graph.compute_leaves(target="cslib")
        self.assertEqual(strict_leaves["total_leaves"], 2)
        self.assertEqual(strict_leaves["clean_leaves"], 0)
        self.assertEqual(graph.compute_leaves(target="cslib", clean_only=True)["total_leaves"], 0)

        stacked = graph.compute_leaves(target="cslib", allow_submitted=True)
        self.assertEqual(stacked["total_leaves"], 3)
        on_sub = next(e for e in stacked["leaves"] if e["module"] == "CslibFrontier.Crypto.OnSub")
        self.assertIn("imports-submitted:#1069", on_sub["warnings"])

    def test_batches_respect_file_and_line_budgets_and_stay_downward_closed(self) -> None:
        # Chain L1 (10L) -> L2 (10L) -> L3 (10L) -> Big (50L), plus sibling S (10L) unblocking U1..U4.
        self.write(
            "CslibFrontier/Graph/L1.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Graph/L2.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Graph.L1\n",
        )
        self.write(
            "CslibFrontier/Graph/L3.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Graph.L2\n",
        )
        self.write(
            "CslibFrontier/Graph/Big.lean",
            APACHE
            + "module\n-- upstream: candidate\npublic import CslibFrontier.Graph.L3\n"
            + "-- pad\n" * 60,
        )
        for i in range(4):
            self.write(
                f"CslibFrontier/Graph/Client{i}.lean",
                APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.Graph.L2\n",
            )

        graph = upstream_plan.scan_repository(self.repo)
        res = graph.compute_batches(
            target="cslib", max_files=2, max_lines=40, area="Graph", allow_overlap=True
        )
        self.assertGreater(len(res["batches"]), 0)
        for b in res["batches"]:
            self.assertLessEqual(b["file_count"], 2)
            self.assertLessEqual(b["total_loc"], 40)
            self.assertTrue(graph.is_downward_closed(b["modules"]), b)
            self.assertNotIn("CslibFrontier.Graph.L3", b["modules"])
            self.assertNotIn("CslibFrontier.Graph.Big", b["modules"])

        # Top batch should be the 2-file closure {L1, L2}, which directly unblocks L3 + 4 clients = 5.
        top_batch = res["batches"][0]
        self.assertEqual(
            top_batch["modules"],
            ["CslibFrontier.Graph.L1", "CslibFrontier.Graph.L2"],
        )
        self.assertEqual(top_batch["direct_unblocks"], 5)

        # Disjoint mode never repeats a module across returned batches.
        disjoint = graph.compute_batches(target="cslib", max_files=3, max_lines=50)
        seen: set[str] = set()
        for b in disjoint["batches"]:
            self.assertTrue(seen.isdisjoint(b["modules"]))
            seen.update(b["modules"])
            self.assertTrue(graph.is_downward_closed(b["modules"]))


class MathlibExportAndOutputTests(RepoFixtureTestCase):
    def setUp(self) -> None:
        super().setUp()
        self.mathlib = self.base / "mathlib4"
        (self.mathlib / "Mathlib").mkdir(parents=True)
        (self.mathlib / "lakefile.lean").write_text("-- mathlib4\n", encoding="utf-8")
        self.write(
            "references.bib",
            "@book{ODonnell2014,\n  title = {Analysis of Boolean Functions}\n}\n",
        )

    def test_prepare_mathlib_exports_clean_closure_and_rewrites_imports(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Prob/Stein.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Gaussian/`\n"
            + "-- `Stein.lean`)\n\n"
            + "public import CslibFrontier.Init\n"
            + "public import Mathlib.Probability.Notation\n\n"
            + "/-!\n# Stein identity\n\nFollows [ODonnell2014].\n-/\n\n"
            + "public section\ntheorem stein : True := trivial\n",
        )
        self.write(
            "CslibFrontier/Foundations/Prob/Hermite.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Gaussian/Hermite.lean`)\n\n"
            + "public import CslibFrontier.Foundations.Prob.Stein\n"
            + "import Mathlib.Analysis.SpecialFunctions.Exp\n\n"
            + "/-!\n# Hermite space\n\nBuilds on `CslibFrontier.Foundations.Prob.Stein`.\n-/\n\n"
            + "public section\ntheorem hermite : True := stein\n",
        )

        bib_out = self.base / "slice.bib"
        code, out, err = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "--closure",
            "--emit-bib",
            str(bib_out),
            "CslibFrontier.Foundations.Prob.Hermite",
        )
        self.assertEqual(code, 0, out + err)
        stein_dest = self.mathlib / "Mathlib/Probability/Gaussian/Stein.lean"
        herm_dest = self.mathlib / "Mathlib/Probability/Gaussian/Hermite.lean"
        self.assertTrue(stein_dest.is_file())
        self.assertTrue(herm_dest.is_file())

        stein_txt = stein_dest.read_text(encoding="utf-8")
        self.assertIn("Authors: Ada Lovelace", stein_txt)
        self.assertIn("module\n", stein_txt)
        self.assertNotIn("-- upstream:", stein_txt)
        self.assertNotIn("`Stein.lean`)", stein_txt)
        self.assertNotIn("CslibFrontier", stein_txt)
        self.assertNotIn("Cslib.Init", stein_txt)
        self.assertIn("public import Mathlib.Probability.Notation\n", stein_txt)
        self.assertIn("public section\n", stein_txt)

        herm_txt = herm_dest.read_text(encoding="utf-8")
        self.assertIn("public import Mathlib.Probability.Gaussian.Stein\n", herm_txt)
        self.assertIn("import Mathlib.Analysis.SpecialFunctions.Exp\n", herm_txt)
        self.assertIn("`Mathlib.Probability.Gaussian.Stein`", herm_txt)
        self.assertNotIn("CslibFrontier", herm_txt)

        self.assertIn("@book{ODonnell2014,", bib_out.read_text(encoding="utf-8"))

        # Re-running against the now-existing files refuses without overwriting.
        herm_dest.write_text("-- existing mathlib content\n", encoding="utf-8")
        code2, out2, err2 = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "CslibFrontier.Foundations.Prob.Hermite",
        )
        self.assertNotEqual(code2, 0)
        self.assertIn("refusing to overwrite", out2 + err2)
        self.assertEqual(herm_dest.read_text(encoding="utf-8"), "-- existing mathlib content\n")

    def test_mathlib_candidate_with_cslib_import_flagged_and_refused(self) -> None:
        self.write(
            "CslibFrontier/Foundations/BlockedML.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Data/Blocked.lean`)\n\n"
            + "public import CslibFrontier.Init\n"
            + "public import Cslib.Foundations.Data.BitString\n\n"
            + "public section\nnamespace Cslib\ndef x : Nat := 0\nend Cslib\n",
        )
        code, out, err = self.run_cli("leaves", "--target", "mathlib", "--json")
        self.assertEqual(code, 0, err)
        leaves = json.loads(out)
        self.assertEqual(leaves["total_leaves"], 1)
        self.assertEqual(leaves["clean_leaves"], 0)
        entry = leaves["leaves"][0]
        self.assertIn("imports-cslib:Cslib.Foundations.Data.BitString", entry["warnings"])
        self.assertIn("cslib-namespace", entry["warnings"])

        # Refused when exporting to a Mathlib checkout.
        code2, out2, err2 = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "CslibFrontier.Foundations.BlockedML",
        )
        self.assertNotEqual(code2, 0)
        self.assertIn("Cslib.Foundations.Data.BitString", out2 + err2)
        self.assertFalse((self.mathlib / "Mathlib/Data/Blocked.lean").exists())

        # Can stage draft into --out-dir when --allow-cslib-imports is explicitly set.
        stage = self.base / "stage"
        code3, out3, err3 = self.run_cli(
            "prepare-mathlib",
            "--out-dir",
            str(stage),
            "--allow-cslib-imports",
            "CslibFrontier.Foundations.BlockedML",
        )
        self.assertEqual(code3, 0, out3 + err3)
        self.assertTrue((stage / "Mathlib/Data/Blocked.lean").is_file())

    def test_summary_and_markdown_outputs_are_deterministic(self) -> None:
        self.write(
            "CslibFrontier/Foundations/CleanCs.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/CleanMl.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Extra.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        c1, j1, e1 = self.run_cli("--json")
        c2, j2, e2 = self.run_cli("summary", "--json")
        self.assertEqual((c1, c2, e1, e2), (0, 0, "", ""))
        self.assertEqual(j1, j2)
        parsed = json.loads(j1)
        self.assertEqual(parsed["marker_census"]["cslib-candidate"]["modules"], 1)
        self.assertEqual(parsed["marker_census"]["mathlib-candidate"]["modules"], 1)
        self.assertEqual(parsed["marker_census"]["local-only"]["modules"], 1)

        for cmd in (
            ("summary", "--markdown"),
            ("leaves", "--target", "all", "--markdown"),
            ("batches", "--target", "cslib", "--markdown"),
            ("batches", "--target", "mathlib", "--markdown"),
            ("slice", "--markdown", "CslibFrontier.Foundations.CleanCs"),
            ("prepare-mathlib", "--dry-run", "--markdown", "CslibFrontier.Foundations.CleanMl"),
        ):
            with self.subTest(cmd=cmd):
                code, md, err = self.run_cli(*cmd)
                self.assertEqual(code, 0, err)
                self.assertIn("|", md)

    def test_prepare_mathlib_directory_proposal_dest_override_and_symlinks(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Graph/Threshold.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/RandomGraph/`)\n\n"
            + "public import CslibFrontier.Init\n"
            + "public import Mathlib.Combinatorics.SimpleGraph.Basic\n",
        )
        self.write(
            "CslibFrontier/Foundations/Bare.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib)\n\n"
            + "public import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/AddOnly.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Log.lean`, next to `Nat.clog`)\n\n"
            + "public import CslibFrontier.Init\n",
        )

        # Directory proposal exports to `Mathlib/Combinatorics/RandomGraph/Threshold.lean`.
        code, out, err = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "CslibFrontier.Foundations.Graph.Threshold",
        )
        self.assertEqual(code, 0, out + err)
        self.assertTrue((self.mathlib / "Mathlib/Combinatorics/RandomGraph/Threshold.lean").is_file())

        # Bare `candidate (Mathlib)` refuses without --dest, succeeds with --dest.
        code_no_dest, _, _ = self.run_cli(
            "prepare-mathlib", "--mathlib", str(self.mathlib), "CslibFrontier.Foundations.Bare"
        )
        self.assertNotEqual(code_no_dest, 0)
        code_dest, out_d, err_d = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "--dest",
            "Mathlib/Data/Bare.lean",
            "CslibFrontier.Foundations.Bare",
        )
        self.assertEqual(code_dest, 0, out_d + err_d)
        self.assertTrue((self.mathlib / "Mathlib/Data/Bare.lean").is_file())

        # Broken symlink at destination is refused without clobbering.
        sym = self.mathlib / "Mathlib/Data/BrokenSym.lean"
        sym.symlink_to(self.mathlib / "Mathlib/Data/DoesNotExist.lean")
        code_sym, _, _ = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "--dest",
            "Mathlib/Data/BrokenSym.lean",
            "CslibFrontier.Foundations.Bare",
        )
        self.assertNotEqual(code_sym, 0)
        self.assertTrue(sym.is_symlink())

        # Addition-to-existing-file marker refuses file write cleanly.
        code_add, out_add, err_add = self.run_cli(
            "prepare-mathlib", "--mathlib", str(self.mathlib), "CslibFrontier.Foundations.AddOnly"
        )
        self.assertNotEqual(code_add, 0)
        self.assertIn("integrate manually", out_add + err_add)
        self.assertFalse((self.mathlib / "Mathlib/Data/Nat/Log.lean").exists())

    def test_checkout_collision_warnings_for_cslib_and_mathlib(self) -> None:
        cslib = self.base / "cslib"
        (cslib / "Cslib/Foundations").mkdir(parents=True)
        (cslib / "Cslib/Foundations/Collides.lean").write_text("-- upstream\n", encoding="utf-8")
        (self.mathlib / "Mathlib/Data").mkdir(parents=True, exist_ok=True)
        (self.mathlib / "Mathlib/Data/Exists.lean").write_text("-- mathlib\n", encoding="utf-8")

        self.write(
            "CslibFrontier/Foundations/Collides.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/ExistsMl.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, `Mathlib/Data/Exists.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        code, out, err = self.run_cli(
            "leaves",
            "--target",
            "all",
            "--cslib",
            str(cslib),
            "--mathlib",
            str(self.mathlib),
            "--json",
        )
        self.assertEqual(code, 0, err)
        by_mod = {e["module"]: e for e in json.loads(out)["leaves"]}
        self.assertIn("cslib-dest-exists", by_mod["CslibFrontier.Foundations.Collides"]["warnings"])
        self.assertIn("mathlib-dest-exists", by_mod["CslibFrontier.Foundations.ExistsMl"]["warnings"])
        self.assertEqual(
            by_mod["CslibFrontier.Foundations.ExistsMl"]["mathlib_dest_status"], "existing-file"
        )

    def test_path_traversal_and_symlink_escape_rejected(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Bare.lean",
            APACHE + "module\n-- upstream: candidate (Mathlib)\npublic import CslibFrontier.Init\n",
        )
        outside = self.base / "escaped.lean"
        for bad_dest in (
            "Mathlib/../../escaped.lean",
            "../escaped.lean",
            "Mathlib/./Bad.lean",
            "Mathlib//Bad.lean",
            r"Mathlib\Data\Bad.lean",
            "Mathlib/Foo.Bar/Bad.lean",
            "Mathlib/Foo/..",
            "/tmp/escaped.lean",
            "Mathlib.lean",
        ):
            with self.subTest(dest=bad_dest):
                code, out, err = self.run_cli(
                    "prepare-mathlib",
                    "--out-dir",
                    str(self.base / "stage"),
                    "--dest",
                    bad_dest,
                    "CslibFrontier.Foundations.Bare",
                )
                self.assertNotEqual(code, 0, out + err)
                self.assertFalse(outside.exists())

        # Marker-embedded traversal path must also be rejected and excluded from module map.
        self.write(
            "CslibFrontier/Foundations/EvilMarker.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, a new file `Mathlib/../../escaped.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/EvilClient.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, a new file `Mathlib/Data/Client.lean`)\n"
            + "public import CslibFrontier.Foundations.EvilMarker\n",
        )
        stage = self.base / "stage2"
        code_m, out_m, err_m = self.run_cli(
            "prepare-mathlib",
            "--out-dir",
            str(stage),
            "--closure",
            "CslibFrontier.Foundations.EvilClient",
        )
        self.assertNotEqual(code_m, 0, out_m + err_m)
        self.assertFalse(outside.exists())
        self.assertFalse((stage / "Mathlib/Data/Client.lean").exists())

        # Symlinked ancestor directory inside Mathlib/ escaping checkout must be rejected.
        ext_dir = self.base / "outside_dir"
        ext_dir.mkdir()
        (self.mathlib / "Mathlib/Escape").symlink_to(ext_dir)
        code_sym, out_sym, err_sym = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "--dest",
            "Mathlib/Escape/Leak.lean",
            "CslibFrontier.Foundations.Bare",
        )
        self.assertNotEqual(code_sym, 0, out_sym + err_sym)
        self.assertIn("escapes", out_sym + err_sym)
        self.assertFalse((ext_dir / "Leak.lean").exists())

        # Symlinked Mathlib root directory itself is also rejected.
        sym_stage = self.base / "sym_stage"
        sym_stage.mkdir()
        (sym_stage / "Mathlib").symlink_to(ext_dir)
        code_root, out_root, err_root = self.run_cli(
            "prepare-mathlib",
            "--out-dir",
            str(sym_stage),
            "--dest",
            "Mathlib/Data/Leak.lean",
            "CslibFrontier.Foundations.Bare",
        )
        self.assertNotEqual(code_root, 0, out_root + err_root)
        self.assertFalse((ext_dir / "Data/Leak.lean").exists())

    def test_merged_shim_and_missing_local_imports_blocked_everywhere(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Shim.lean",
            APACHE
            + "module -- shake: keep-all\n-- upstream: merged @deadbeef\n"
            + "public import Cslib.Foundations.Shim\n",
        )
        self.write(
            "CslibFrontier/Foundations/MlUsesShim.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, a new file `Mathlib/Data/UsesShim.lean`)\n"
            + "public import CslibFrontier.Init\n"
            + "public import CslibFrontier.Foundations.Shim\n",
        )
        self.write(
            "CslibFrontier/Foundations/MlMissing.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, a new file `Mathlib/Data/Missing.lean`)\n"
            + "public import CslibFrontier.NoSuch.Dep\n",
        )
        self.write(
            "CslibFrontier/Foundations/CsMissing.lean",
            APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.NoSuch.Dep\n",
        )
        self.write(
            "CslibFrontier/Foundations/CsChildOfMissing.lean",
            APACHE + "module\n-- upstream: candidate\nimport CslibFrontier.Foundations.CsMissing\n",
        )

        graph = upstream_plan.scan_repository(self.repo)
        shim_rec = graph.modules["CslibFrontier.Foundations.MlUsesShim"]
        self.assertIn("imports-cslib:Cslib.Foundations.Shim", shim_rec.warnings)
        self.assertIn("imports-merged-shim:CslibFrontier.Foundations.Shim", shim_rec.warnings)

        summary = graph.compute_summary(top=5)
        cs_r = summary["readiness"]["cslib"]
        ml_r = summary["readiness"]["mathlib"]
        self.assertEqual(cs_r["ready_leaves"], 0)
        self.assertEqual(cs_r["pure_candidate_closure"], 0)
        self.assertEqual(cs_r["stackable_on_submitted_only"], 0)
        # MlMissing excluded from ready_leaves & closures; MlUsesShim flagged as importing Cslib.
        self.assertEqual(ml_r["ready_leaves"], 1)
        self.assertEqual(ml_r["cslib_import_free_leaves"], 0)
        self.assertEqual(ml_r["clean_leaves"], 0)
        self.assertEqual(ml_r["directly_imports_non_init_cslib"], 1)
        self.assertEqual(ml_r["pure_mathlib_closure"], 0)
        self.assertEqual(ml_r["pure_mathlib_and_cslib_free_closure"], 0)

        sl = graph.compute_slice(["CslibFrontier.Foundations.MlUsesShim"])
        self.assertFalse(sl["pure_mathlib_slice"])
        self.assertFalse(sl["mathlib_cslib_import_free"])
        self.assertEqual(sl["cslib_non_init_imports"], ["Cslib.Foundations.Shim"])

        # Both MlUsesShim and MlMissing refuse export even under --out-dir --allow-cslib-imports.
        stage = self.base / "stage"
        for mod in (
            "CslibFrontier.Foundations.MlUsesShim",
            "CslibFrontier.Foundations.MlMissing",
        ):
            with self.subTest(mod=mod):
                code, out, err = self.run_cli(
                    "prepare-mathlib",
                    "--out-dir",
                    str(stage),
                    "--allow-cslib-imports",
                    mod,
                )
                self.assertNotEqual(code, 0, out + err)
        self.assertFalse(stage.exists())

    def test_rewrite_for_mathlib_skips_comments_overlapping_dropped_imports(self) -> None:
        src_trailing = (
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Data/B.lean`)\n"
            + "public import CslibFrontier.Init -- see `CslibFrontier.Foundations.A`\n"
            + "public import CslibFrontier.Foundations.A\n"
            + "import Mathlib.Data.Nat.Basic\n"
        )
        out1, unmapped1, blockers1, dropped1 = upstream_plan.rewrite_for_mathlib(
            src_trailing, {"CslibFrontier.Foundations.A": "Mathlib.Data.A"}
        )
        self.assertEqual((unmapped1, blockers1, dropped1), ([], [], ["CslibFrontier.Init"]))
        self.assertIn("public import Mathlib.Data.A\nimport Mathlib.Data.Nat.Basic\n", out1)
        self.assertNotIn("CslibFrontier", out1)

        src_inline_block = (
            APACHE
            + "module\n"
            + "public /- ref `CslibFrontier.Foundations.A` -/ import CslibFrontier.Init\n"
            + "public import CslibFrontier.Foundations.A\n"
            + "/-!\nSee `CslibFrontier.Foundations.A`.\n-/\n"
        )
        out2, _, _, dropped2 = upstream_plan.rewrite_for_mathlib(
            src_inline_block, {"CslibFrontier.Foundations.A": "Mathlib.Data.A"}
        )
        self.assertEqual(dropped2, ["CslibFrontier.Init"])
        self.assertIn("public import Mathlib.Data.A\n", out2)
        self.assertIn("See `Mathlib.Data.A`.", out2)
        self.assertNotIn("CslibFrontier", out2)

        # Explicit guard rejects overlapping edit spans.
        with self.assertRaises(ValueError):
            upstream_plan._apply_non_overlapping_edits("abcdef", [(0, 4, "x"), (2, 5, "y")])

    def test_brace_expanded_mathlib_marker_and_dest_override_with_closure(self) -> None:
        self.write(
            "CslibFrontier/Foundations/Expect.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, `Mathlib/Algebra/{,Order/}BigOperators/Expect.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/BadBrace.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, `Mathlib/Algebra/{Unclosed/Foo.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        graph = upstream_plan.scan_repository(self.repo)
        exp_rec = graph.modules["CslibFrontier.Foundations.Expect"]
        self.assertEqual(
            exp_rec.marker.all_dests,
            (
                "Mathlib/Algebra/BigOperators/Expect.lean",
                "Mathlib/Algebra/Order/BigOperators/Expect.lean",
            ),
        )
        self.assertIn("multi-dest", exp_rec.warnings)
        code, out, err = self.run_cli(
            "prepare-mathlib", "--mathlib", str(self.mathlib), "CslibFrontier.Foundations.Expect"
        )
        self.assertNotEqual(code, 0)
        self.assertIn("multiple destinations", out + err)

        bad_rec = graph.modules["CslibFrontier.Foundations.BadBrace"]
        self.assertEqual(bad_rec.marker.dest_kind, "invalid")
        self.assertIn("invalid-mathlib-dest", bad_rec.warnings)

        # `--dest` works together with `--closure` for a single target expanding to >= 2 modules.
        self.write(
            "CslibFrontier/Foundations/DepNew.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib, a new file `Mathlib/Data/DepNew.lean`)\n"
            + "public import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Foundations/BareTop.lean",
            APACHE
            + "module\n-- upstream: candidate (Mathlib)\n"
            + "public import CslibFrontier.Foundations.DepNew\n",
        )
        code_cl, out_cl, err_cl = self.run_cli(
            "prepare-mathlib",
            "--mathlib",
            str(self.mathlib),
            "--closure",
            "--dest",
            "Mathlib/Data/BareTop.lean",
            "CslibFrontier.Foundations.BareTop",
        )
        self.assertEqual(code_cl, 0, out_cl + err_cl)
        self.assertTrue((self.mathlib / "Mathlib/Data/DepNew.lean").is_file())
        top_written = (self.mathlib / "Mathlib/Data/BareTop.lean").read_text(encoding="utf-8")
        self.assertIn("public import Mathlib.Data.DepNew\n", top_written)

    def test_opaque_submitted_boundary_filters_offsets_header_and_cli(self) -> None:
        # Submitted module locally imports both a vendored module and a candidate helper.
        self.write(
            "CslibFrontier/Core/Vend.lean",
            APACHE + "module\n-- upstream: vendored crei:crei/tidy @7f7c0696\n",
        )
        self.write(
            "CslibFrontier/Core/BehindSub.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )
        self.write(
            "CslibFrontier/Core/Sub.lean",
            APACHE
            + "module\n-- upstream: submitted #1111 @3441fa81\n"
            + "import CslibFrontier.Core.Vend\n"
            + "import CslibFrontier.Core.BehindSub\n",
        )
        self.write(
            "CslibFrontier/Crypto/StackClient.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Core.Sub\n",
        )
        # Unrelated Privacy leaf with zero downstream importers.
        self.write(
            "CslibFrontier/Privacy/Solo.lean",
            APACHE + "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n",
        )
        # Mathlib leaf with 2500 header comment lines, multiline docstring spans, and `open ... in`.
        deep_comments = "-- header comment\n" * 2500
        self.write(
            "CslibFrontier/Foundations/DeepDoc.lean",
            APACHE
            + "module\n"
            + "-- upstream: candidate (Mathlib, a new file `Mathlib/Data/DeepDoc.lean`)\n"
            + deep_comments
            + "public import CslibFrontier.Init\n\n"
            + "/-!\n# Deep Doc\n\n"
            + "```lean\ndef exampleBlock : Nat :=\n  1 + 2 + 3\n```\n\n"
            + "> Quoted line 1\n> Quoted line 2\n\n"
            + "$$\n\\sum_{i=1}^{n} x_i = y\n$$\n\n"
            + "See `multi\nline_code_identifier` and earlier note (#8100). "
            + "General case remains open in #7502.\n-/\n\n"
            + "public section\n"
            + "open Nat in theorem prefixedPub : True := trivial\n",
        )

        graph = upstream_plan.scan_repository(self.repo)

        # Opaque submitted boundary: only StackClient is exported, never BehindSub or Vend.
        self.assertEqual(
            graph.expand_cslib_export_closure(["CslibFrontier.Crypto.StackClient"]),
            ["CslibFrontier.Crypto.StackClient"],
        )
        sl = graph.compute_slice(["CslibFrontier.Crypto.StackClient"])
        self.assertEqual(sl["total_modules"], 4)  # Full slice still inspected.
        self.assertTrue(sl["directly_exportable_cslib"])
        self.assertEqual(
            sl["suggested_command"],
            "python3 scripts/upstream.py --dry-run CslibFrontier.Crypto.StackClient",
        )
        sub_batches = graph.compute_batches(
            target="cslib", allow_submitted=True, area="Crypto", allow_overlap=True
        )
        self.assertEqual(
            [b["modules"] for b in sub_batches["batches"]],
            [["CslibFrontier.Crypto.StackClient"]],
        )
        summary = graph.compute_summary(top=5)
        self.assertEqual(summary["readiness"]["cslib"]["stackable_on_submitted_only"], 1)

        # `frontier_direct_unblocks` respects `--area` and excludes pure-submitted dependents.
        priv = graph.compute_leaves(target="cslib", area="Privacy", clean_only=True)
        self.assertEqual(priv["total_leaves"], 1)
        self.assertEqual(priv["frontier_direct_unblocks"], 0)
        ml_sub = graph.compute_leaves(target="mathlib", allow_submitted=True)
        self.assertEqual(ml_sub["frontier_direct_unblocks"], 0)  # StackClient NOT counted!

        # Deep header comments, exact docstring offsets, and `open ... in` public declaration count.
        deep = graph.modules["CslibFrontier.Foundations.DeepDoc"]
        self.assertTrue(deep.imports_init)
        self.assertEqual(deep.open_gap_refs, (7502,))
        self.assertEqual(deep.issue_refs, (7502, 8100))
        self.assertIn("docstring-open-gap:#7502", deep.warnings)
        self.assertIn("docstring-issue-ref:#8100", deep.warnings)
        self.assertEqual(deep.public_decls, 1)

        # Mistyped subcommand fails as an invalid subcommand choice, not a `summary` flag error.
        bad_code, _, bad_err = self.run_cli("not-a-subcommand")
        self.assertNotEqual(bad_code, 0)
        self.assertIn("invalid choice", bad_err)


if __name__ == "__main__":
    unittest.main()
