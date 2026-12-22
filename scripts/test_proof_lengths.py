"""Unit tests for scripts/proof_lengths.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import proof_lengths as pl  # noqa: E402


class ProofLengthsTests(unittest.TestCase):
    def test_self_check_passes(self) -> None:
        pl.self_check()

    def test_private_meta_def_terminates_preceding_theorem(self) -> None:
        # Regression: `CslibFrontier/Tactic/Negligible.lean:92 natCast_mul_ofNat_eq` was
        # previously miscounted at 507 body lines because `private meta def` right after it
        # was not recognized as a top-level command boundary.
        source = (
            "module\n"
            "-- upstream: candidate\n\n"
            "theorem natCast_mul_ofNat_eq (m : Nat) : m = m :=\n"
            "  rfl\n\n"
            "/-- Helper declaration in meta phase. -/\n"
            "private meta def helper (x : Nat) : Nat :=\n"
            "  let y := x + 1\n"
            "  let z := y + 2\n"
            "  z\n\n"
            "private meta partial def helperRec (n : Nat) : Nat :=\n"
            "  match n with\n"
            "  | 0 => 0\n"
            "  | k + 1 => helperRec k\n"
        )
        rows = pl.scan(source, "CslibFrontier/Tactic/Negligible.lean")
        self.assertEqual(
            [(r["name"], r["body_lines"], r["group"]) for r in rows],
            [("natCast_mul_ofNat_eq", 1, "Tactics")],
        )

    def test_codec_commands_cannot_lengthen_the_previous_proof(self) -> None:
        proof = "theorem untouched : True := by\n" + "  skip\n" * 60 + "  trivial\n"
        for header in ("private enc_structure e", "word_enc_structure w", "enc_inductive i",
                       "dec_structure e d", "dec_inductive i d eq", "public port_equiv p"):
            with self.subTest(header=header):
                text = proof + header + " : T where\n"
                fields = [f"  f{k} : encNat" for k in range(15)]
                old, new = text + ", ".join(fields), text + ",\n".join(fields)
                self.assertEqual(pl.scan(new, "A.lean")[0]["body_lines"], 61)
                self.assertEqual(pl.long_proofs({"A.lean": old}, {"A.lean": new}), [])

    def test_long_proofs_are_new_or_clearly_longer(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + f"  {name}_step\n" * lines + "\n"

        old = {"A.lean": proof("grown", 61) + proof("touched", 61)
               + proof("moved", 80) + proof("orig_rename", 80)}
        new = {"A.lean": proof("grown", 72) + proof("touched", 71) + proof("short", 60),
               "B.lean": proof("moved", 80) + proof("new", 61)
               + proof("orig_rename", 80).replace("theorem orig_rename", "theorem renamed")}
        self.assertEqual([row["name"] for row in pl.long_proofs(old, new)], ["grown", "new"])
        # Only the same declaration supplies an old length, also when it moves with a changed body.
        shared = "public section\nnamespace {0}\n" + proof("shared", 90) + "end {0}\nend\n"
        later = shared.format("B.C").replace("_step", "_other").replace("  shared_other\n", "", 20)
        old = {"A.lean": shared.format("A"), "M.lean": shared.format("M").replace("_step", "_m")}
        new = {"A.lean": shared.format("A"), "B.lean": later,
               "N.lean": shared.format("M").replace("_step", "_n")}
        self.assertEqual([(row["full_name"], row["body_lines"]) for row in pl.long_proofs(old, new)],
                         [("B.C.shared", 70)])

    def test_names_exclude_root_and_universe_parameters(self) -> None:
        source = ("namespace N\ntheorem a.{u₁, u₂} (x : Nat) : x = x := rfl\n"
                  "theorem _root_.M.b.{u} : True := trivial\n")
        self.assertEqual([row["full_name"] for row in pl.scan(source, "A.lean")], ["N.a", "M.b"])

    def test_meta_command_boundaries(self) -> None:
        cases = (
            "meta def f : Nat := 0\n  ",
            "private meta def f : Nat := 0\n",
            "public meta def f : Nat := 0\n",
            "protected meta def f : Nat := 0\n",
            "private meta partial def f : Nat := 0\n",
            "meta structure S where\n  x : Nat\n",
            "meta section\n",
            "public meta section\n",
            "@[expose] public meta section\n",
            "@[expose]\npublic meta section\n",
        )
        for boundary in cases:
            with self.subTest(boundary=boundary.splitlines()[0]):
                source = (
                    "theorem t : True := by\n"
                    "  trivial\n\n"
                    f"{boundary}"
                    "  -- body/inner line\n"
                    "  let ignored := 1\n"
                    "  ignored\n"
                )
                rows = pl.scan(source, "CslibFrontier/Tactic/Example.lean")
                self.assertEqual([(r["name"], r["body_lines"]) for r in rows], [("t", 1)])

    def test_meta_prefixed_section_is_one_command_start(self) -> None:
        source = (
            "theorem first : True :=\n"
            "  True.intro\n"
            "public meta section\n"
            "meta def helper : Nat := 1\n"
            "end\n"
            "@[expose]\n"
            "public meta section\n"
            "meta theorem mt : True := by\n"
            "  trivial\n"
            "private meta lemma ml : True :=\n"
            "  True.intro\n"
            "end\n"
        )
        _, syntax = pl.masks(source)
        starts = pl.command_starts(syntax)
        heads = [syntax[s:].splitlines()[0] for s in starts]
        self.assertEqual(
            heads,
            [
                "theorem first : True :=",
                "public meta section",
                "meta def helper : Nat := 1",
                "end",
                "@[expose]",
                "meta theorem mt : True := by",
                "private meta lemma ml : True :=",
                "end",
            ],
        )
        rows = pl.scan(source, "CslibFrontier/Tactic/Example.lean")
        self.assertEqual(
            [(r["name"], r["kind"], r["body_lines"]) for r in rows],
            [("first", "theorem", 1), ("mt", "theorem", 1), ("ml", "lemma", 1)],
        )

    def test_real_tactic_negligible_theorem_count(self) -> None:
        path = pl.ROOT / "CslibFrontier/Tactic/Negligible.lean"
        if not path.is_file():
            self.skipTest(f"{path} not present")
        rows = pl.scan(path.read_text(encoding="utf-8"), "CslibFrontier/Tactic/Negligible.lean")
        by_name = {r["name"]: r for r in rows}
        self.assertIn("natCast_mul_ofNat_eq", by_name)
        self.assertEqual(by_name["natCast_mul_ofNat_eq"]["body_lines"], 1)
        self.assertEqual(by_name["natCast_mul_ofNat_eq"]["group"], "Tactics")

    def test_single_line_open_in_prefix_declarations_and_examples(self) -> None:
        # Regression (PR #12412): `open Classical in private theorem foo ...` on one line was
        # previously invisible to `DECL` and `EXAMPLE_DECL`.
        source = (
            "module\n"
            "-- upstream: candidate\n\n"
            "namespace Demo\n"
            "open Classical in private theorem inline_open (n : Nat) : n = n := by\n"
            "  rfl\n\n"
            "open scoped BigOperators in theorem inline_scoped : True := by\n"
            "  trivial\n\n"
            "open Classical in open scoped BigOperators in @[simp] private lemma chained_open : True := by\n"
            "  trivial\n\n"
            "open Classical in\n"
            "private theorem multiline_open : True := by\n"
            "  trivial\n\n"
            "open Classical in example : True := by\n"
            "  trivial\n"
            "end Demo\n"
        )
        rows = pl.scan(source, "CslibFrontier/Crypto/Demo.lean")
        self.assertEqual(
            [(r["full_name"], r["kind"], r["line"], r["body_lines"]) for r in rows],
            [
                ("Demo.inline_open", "theorem", 5, 1),
                ("Demo.inline_scoped", "theorem", 8, 1),
                ("Demo.chained_open", "lemma", 11, 1),
                ("Demo.multiline_open", "theorem", 15, 1),
            ],
        )
        ex_rows = [r for r, _ in pl.scan_example_bodies(source, "CslibFrontier/Crypto/Demo.lean")]
        self.assertEqual(
            [(r["full_name"], r["line"], r["body_lines"]) for r in ex_rows],
            [("Demo.example (line 18)", 18, 1)],
        )

    def test_groups_are_unshadowed_and_preserve_existing_names(self) -> None:
        prefixes = [prefix for _, prefix in pl.GROUPS]
        for idx, prefix in enumerate(prefixes):
            for earlier in prefixes[:idx]:
                self.assertFalse(
                    prefix.startswith(earlier),
                    f"group prefix {prefix!r} is shadowed by earlier prefix {earlier!r}",
                )

        def group_of(rel: str) -> str:
            rows = pl.scan("theorem t : True := True.intro\n", f"CslibFrontier/{rel}")
            return rows[0]["group"]

        # Preserve every original group label and path assignment.
        expected = {
            "Computability/Circuit/Frontier/X.lean": "Circuits: frontier",
            "Computability/Circuit/Boolean/X.lean": "Circuits: Boolean",
            "Computability/Circuit/Monotone/X.lean": "Circuits: monotone",
            "Computability/Circuit/Arithmetic/X.lean": "Circuits: arithmetic",
            "Computability/Circuit/Basic.lean": "Circuits: shared infrastructure",
            "Computability/Machines/Turing/MultiTape/Universal/X.lean": "Machines: universal interpreter",
            "Computability/Machines/Turing/MultiTape/Complexity/X.lean": "Machines: complexity calculus",
            "Computability/Machines/Other.lean": "Machines: other",
            "Computability/Complexity/CookLevin/X.lean": "Cook-Levin",
            "Computability/Complexity/X.lean": "Complexity classes and reductions",
            "Computability/PCP/X.lean": "PCP",
            "Computability/LogSpaceDerandomization/X.lean": "Logspace derandomization",
            "Computability/DecisionTree/X.lean": "Decision trees",
            "Computability/Communication/X.lean": "Communication complexity",
            "Foundations/BooleanAnalysis/X.lean": "Boolean analysis",
            "Foundations/Combinatorics/Expander/X.lean": "Expanders",
            "Foundations/LinearAlgebra/X.lean": "Linear algebra",
            "Foundations/Combinatorics/X.lean": "Combinatorics: other",
            "Foundations/Data/X.lean": "Shared data structures",
            "Foundations/Probability/X.lean": "Probability foundations",
            "Probability/X.lean": "Probability constructions",
            "Logics/Propositional/X.lean": "Propositional logic",
            "Logics/FirstOrder/X.lean": "First/second-order logic",
            "Crypto/X.lean": "Cryptography",
            # Newly bucketed top-level areas and major subdirectories.
            "Algorithms/WordRAM/X.lean": "Algorithms: Word RAM",
            "Algorithms/Lean/X.lean": "Algorithms: Lean",
            "Algorithms/Dijkstra/X.lean": "Algorithms: other",
            "DataStructure/Dictionary/X.lean": "Data structures: dictionaries",
            "DataStructure/PriorityQueue/X.lean": "Data structures: other",
            "Databases/X.lean": "Databases",
            "Computability/Distributed/X.lean": "Distributed computing",
            "Computability/PolyTime/X.lean": "Polynomial-time computability",
            "Computability/WordRAM/X.lean": "Word RAM",
            "Computability/QueryComplexity/X.lean": "Query complexity",
            "Computability/MCSP/X.lean": "MCSP",
            "Computability/WangTile/X.lean": "Wang tiles",
            "Computability/Probabilistic/X.lean": "Probabilistic computability",
            "Computability/Automata/X.lean": "Computability: other",
            "Foundations/Geometry/X.lean": "Geometry foundations",
            "Foundations/Analysis/X.lean": "Analysis foundations",
            "Foundations/Quantum/X.lean": "Quantum foundations",
            "Foundations/Algebra/X.lean": "Algebra foundations",
            "Foundations/NumberTheory/X.lean": "Foundations: other",
            "GameTheory/X.lean": "Game theory",
            "MachineLearning/X.lean": "Machine learning",
            "Languages/X.lean": "Languages",
            "Privacy/X.lean": "Privacy",
            "Tactic/X.lean": "Tactics",
        }
        for rel, label in expected.items():
            with self.subTest(rel=rel):
                self.assertEqual(group_of(rel), label)

    def test_every_top_level_library_directory_is_bucketed(self) -> None:
        lib = pl.ROOT / "CslibFrontier"
        if not lib.is_dir():
            self.skipTest(f"{lib} not present")
        top_dirs = sorted(p.name for p in lib.iterdir() if p.is_dir())
        for dirname in top_dirs:
            rel = f"{dirname}/Placeholder.lean"
            with self.subTest(directory=dirname):
                matched = any(rel.startswith(prefix) for _, prefix in pl.GROUPS)
                self.assertTrue(matched, f"CslibFrontier/{dirname}/ falls into Other library modules")

    def test_normalize_and_match_path_filters(self) -> None:
        self.assertEqual(
            pl.normalize_path_filters(["CslibFrontier/Crypto/", "./CslibFrontier/Crypto",
                                       "CslibFrontier/GameTheory/Market/Negishi.lean"]),
            ["CslibFrontier/Crypto", "CslibFrontier/GameTheory/Market/Negishi.lean"],
        )
        self.assertEqual(
            pl.normalize_path_filters([str(pl.ROOT / "CslibFrontier" / "Crypto")]),
            ["CslibFrontier/Crypto"],
        )
        for bad in ("scripts/proof_lengths.py", "../CslibFrontier", ".", "CslibFrontierTests"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pl.normalize_path_filters([bad])
        filters = ["CslibFrontier/Crypto", "CslibFrontier/GameTheory/Market/Negishi.lean"]
        self.assertTrue(pl.matches_paths("CslibFrontier/Crypto/A.lean", filters))
        self.assertTrue(pl.matches_paths("CslibFrontier/GameTheory/Market/Negishi.lean", filters))
        self.assertFalse(pl.matches_paths("CslibFrontier/CryptoExtra/A.lean", filters))
        self.assertFalse(pl.matches_paths("CslibFrontier/GameTheory/Market/Other.lean", filters))
        self.assertTrue(pl.matches_paths("CslibFrontier/Anything.lean", []))

    def test_file_totals_reports_files_and_declaration_deltas(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + "  trivial\n" * lines + "\n"

        old = {
            "CslibFrontier/A.lean": proof("big", 100) + proof("dead", 10) + proof("same", 5),
            "CslibFrontier/Removed.lean": proof("gone", 12),
        }
        new = {
            "CslibFrontier/A.lean": proof("big", 30) + proof("helper", 20) + proof("same", 5),
            "CslibFrontier/NewHelper.lean": proof("shared", 15),
        }
        per_file, changed = pl.file_totals(old, new)
        self.assertEqual(
            [(r["file"], r["before_proofs"], r["after_proofs"],
              r["before_lines"], r["after_lines"], r["delta"]) for r in per_file],
            [
                ("CslibFrontier/A.lean", 3, 3, 115, 55, -60),
                ("CslibFrontier/NewHelper.lean", 0, 1, 0, 15, 15),
                ("CslibFrontier/Removed.lean", 1, 0, 12, 0, -12),
            ],
        )
        self.assertEqual(
            [(r["full_name"], r["before_lines"], r["after_lines"], r["delta"]) for r in changed],
            [
                ("big", 100, 30, -70),
                ("helper", 0, 20, 20),
                ("shared", 0, 15, 15),
                ("gone", 12, 0, -12),
                ("dead", 10, 0, -10),
            ],
        )

    def test_base_and_file_totals_honor_ref_in_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "PATH": os.environ.get("PATH", ""),
            }

            def git(*args: str) -> str:
                return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

            git("init", "-q")
            (repo / "CslibFrontier").mkdir()
            target = repo / "CslibFrontier" / "Sample.lean"
            target.write_text("theorem big : True := by\n" + "  trivial\n" * 100, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            target.write_text("theorem big : True := by\n" + "  trivial\n" * 40, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "shrink")
            c2 = git("rev-parse", "HEAD")

            target.write_text(
                "theorem big : True := by\n" + "  trivial\n" * 40
                + "theorem added_long : True := by\n" + "  trivial\n" * 70,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "later")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf_base = io.StringIO()
                with contextlib.redirect_stdout(buf_base):
                    pl.report_changes(c1, False, head_ref=c2)
                self.assertIn("0 added or lengthened proofs", buf_base.getvalue())
                self.assertNotIn("added_long", buf_base.getvalue())

                buf_totals = io.StringIO()
                with contextlib.redirect_stdout(buf_totals):
                    pl.report_file_totals(c1, c2, 20, [])
                out = buf_totals.getvalue()
                self.assertIn("100 -> 40\t-60", out)
                self.assertNotIn("added_long", out)

                target.unlink()
                added = repo / "CslibFrontier" / "New.lean"
                added.write_text("theorem new_proof : True := by\n" + "  trivial\n" * 70,
                                 encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "at comparison path: CslibFrontier/Typo"):
                    pl.report_file_totals(c1, None, 20, ["CslibFrontier/Typo"])
                with self.assertRaisesRegex(ValueError, "at comparison path: CslibFrontier/New"):
                    pl.report_file_totals(c1, c2, 20, ["CslibFrontier/New.lean"])
                buf_working = io.StringIO()
                with contextlib.redirect_stdout(buf_working):
                    pl.report_file_totals(c1, None, 20,
                                          ["CslibFrontier/Sample.lean", "CslibFrontier/New.lean"])
                self.assertIn("100 -> 0\t-100", buf_working.getvalue())
                self.assertIn("0 -> 70\t+70", buf_working.getvalue())
                buf_base_working = io.StringIO()
                with contextlib.redirect_stdout(buf_base_working):
                    pl.report_changes(c1, False)
                self.assertNotIn("new_proof", buf_base_working.getvalue())
            finally:
                pl.ROOT = old_root

    def _init_temp_repo(self, tmp: str) -> tuple[pathlib.Path, object]:
        repo = pathlib.Path(tmp)
        env = {
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
            "PATH": os.environ.get("PATH", ""),
        }

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

        git("init", "-q")
        (repo / "CslibFrontier").mkdir()
        return repo, git

    def test_warn_over_and_limit_cli_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            target = repo / "CslibFrontier" / "Sample.lean"
            target.write_text("theorem small : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            target.write_text(
                "theorem small : True := by\n  trivial\n"
                "theorem mid : True := by\n" + "  trivial\n" * 65,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "update")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                for args in (
                    ["--top", "5"],
                    ["--path", "CslibFrontier/Sample.lean", "--top", "5"],
                    ["--file-totals", c1],
                ):
                    with self.subTest(valid_args=args):
                        buf = io.StringIO()
                        with contextlib.redirect_stdout(buf):
                            pl.main(args)
                        self.assertTrue(buf.getvalue())

                for bad_args, pattern in (
                    (["--warn-over", "200"], "--warn-over and --limit require --base"),
                    (["--limit", "5"], "--warn-over and --limit require --base"),
                    (["--top", "5", "--warn-over", "200"], "--warn-over and --limit require --base"),
                    (["--base", c1, "--warn-over", "59"], "--warn-over must be 0 or >= 60"),
                    (["--base", c1, "--warn-over", "-1"], "--warn-over must be 0 or >= 60"),
                    (["--base", c1, "--limit", "-1"], "--limit must be non-negative"),
                ):
                    with self.subTest(bad_args=bad_args):
                        err = io.StringIO()
                        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as ctx:
                            pl.main(bad_args)
                        self.assertEqual(ctx.exception.code, 2)
                        self.assertIn(pattern, err.getvalue())
            finally:
                pl.ROOT = old_root

    def test_report_changes_warn_over_tier_and_github_annotations(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + "  trivial\n" * lines + "\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            big = repo / "CslibFrontier" / "Big.lean"
            other = repo / "CslibFrontier" / "Other.lean"
            big.write_text(proof("legacy_big", 600) + proof("keep", 10), encoding="utf-8")
            other.write_text(proof("small", 5), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            big.write_text(
                proof("legacy_big", 10)
                + proof("huge_one", 210)
                + proof("huge_two", 220)
                + proof("mid_proof", 80),
                encoding="utf-8",
            )
            other.write_text(proof("small", 5) + proof("mid_other", 70), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "refactor-and-add")
            c2 = git("rev-parse", "HEAD")

            summary_path = repo / "step_summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--limit", "1"])
                out = buf.getvalue()
                self.assertIn("### Compression-pass target (> 200 lines, advisory)", out)
                self.assertIn("2 added or lengthened proofs over 200 lines", out)
                self.assertIn("`huge_two` (CslibFrontier/Big.lean:", out)
                self.assertIn("`huge_one` (CslibFrontier/Big.lean:", out)
                self.assertIn("[file proof lines: 610 -> 520, -90]", out)
                self.assertIn("### Long-proof notice (advisory)", out)
                self.assertIn("4 added or lengthened proofs over 60 lines", out)

                warnings = [line for line in out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(warnings), 1)
                self.assertIn("file=CslibFrontier/Big.lean", warnings[0])
                self.assertIn("`huge_two` has 220 proof-body lines (> 200)", warnings[0])

                summary = summary_path.read_text(encoding="utf-8")
                self.assertIn("### Compression-pass target (> 200 lines, advisory)", summary)
                self.assertIn("### Long-proof notice (advisory)", summary)
                self.assertNotIn("::warning", summary)

                buf_zero_limit = io.StringIO()
                with contextlib.redirect_stdout(buf_zero_limit):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--limit", "0"])
                self.assertIn("### Compression-pass target (> 200 lines, advisory)",
                              buf_zero_limit.getvalue())
                self.assertNotIn("::warning", buf_zero_limit.getvalue())

                buf_disabled = io.StringIO()
                with contextlib.redirect_stdout(buf_disabled):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--warn-over", "0"])
                disabled_out = buf_disabled.getvalue()
                self.assertNotIn("### Compression-pass target", disabled_out)
                self.assertNotIn("::warning", disabled_out)
                self.assertIn("4 added or lengthened proofs over 60 lines", disabled_out)
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_escape_github(self) -> None:
        raw = "a%b\rc\nd:e,f"
        self.assertEqual(pl.escape_github(raw), "a%25b%0Dc%0Ad:e,f")
        self.assertEqual(pl.escape_github(raw, True), "a%25b%0Dc%0Ad%3Ae%2Cf")
        self.assertEqual(pl.escape_github(raw, prop=True), "a%25b%0Dc%0Ad%3Ae%2Cf")

    def test_report_changes_threshold_crossings_preserve_long_proofs(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + f"  {name}_step\n" * lines + "\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            cross = repo / "CslibFrontier" / "Cross.lean"
            moved = repo / "CslibFrontier" / "Moved.lean"
            dest = repo / "CslibFrontier" / "Dest.lean"
            cross.write_text(
                proof("cross_199", 199)
                + proof("cross_200", 200)
                + proof("cross_large", 195)
                + proof("at_200", 195)
                + proof("touched_over", 205)
                + proof("grown_over", 205)
                + proof("shrunk_over", 250)
                + proof("cross_custom", 79),
                encoding="utf-8",
            )
            moved.write_text(proof("moved_verbatim", 210), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            cross.write_text(
                proof("cross_199", 201)
                + proof("cross_200", 201)
                + proof("cross_large", 206)
                + proof("at_200", 200)
                + proof("touched_over", 215)
                + proof("grown_over", 216)
                + proof("shrunk_over", 220)
                + proof("cross_custom", 81),
                encoding="utf-8",
            )
            moved.unlink()
            dest.write_text(proof("moved_verbatim", 210), encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "crossings")
            c2 = git("rev-parse", "HEAD")

            solo = repo / "CslibFrontier" / "Solo.lean"
            solo.write_text(proof("sole_cross", 199), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "solo-base")
            c3 = git("rev-parse", "HEAD")

            solo.write_text(proof("sole_cross", 201), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "solo-cross")
            c4 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                _, _, old_src, new_src = pl.comparison_sources(c1, c2, [])
                self.assertEqual(
                    [row["full_name"] for row in pl.long_proofs(old_src, new_src)],
                    ["grown_over", "cross_large"],
                )

                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                compression_block, notice_block = out.split("### Long-proof notice (advisory)")
                self.assertIn("4 added or lengthened proofs over 200 lines", compression_block)
                for expected in ("grown_over", "cross_large", "cross_199", "cross_200"):
                    self.assertIn(f"`{expected}`", compression_block)
                for excluded in ("at_200", "touched_over", "shrunk_over", "moved_verbatim", "cross_custom"):
                    self.assertNotIn(f"`{excluded}`", compression_block)
                self.assertIn("2 added or lengthened proofs over 60 lines", notice_block)
                notice_bullets = [line for line in notice_block.splitlines() if line.startswith("- ")]
                self.assertEqual(len(notice_bullets), 2)
                self.assertTrue(any("`grown_over`" in line for line in notice_bullets))
                self.assertTrue(any("`cross_large`" in line for line in notice_bullets))
                self.assertFalse(any("`cross_199`" in line or "`cross_200`" in line
                                     for line in notice_bullets))
                warnings = [line for line in out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(warnings), 4)
                self.assertTrue(any("`cross_199` has 201 proof-body lines (> 200)" in w for w in warnings))
                self.assertTrue(any("`cross_200` has 201 proof-body lines (> 200)" in w for w in warnings))

                buf_custom = io.StringIO()
                with contextlib.redirect_stdout(buf_custom):
                    pl.main(["--base", c1, "--ref", c2, "--warn-over", "80", "--github"])
                custom_comp, custom_notice = buf_custom.getvalue().split("### Long-proof notice (advisory)")
                self.assertIn("`cross_custom`", custom_comp)
                self.assertIn("2 added or lengthened proofs over 60 lines", custom_notice)

                buf_solo = io.StringIO()
                with contextlib.redirect_stdout(buf_solo):
                    pl.main(["--base", c3, "--ref", c4, "--github"])
                solo_out = buf_solo.getvalue()
                self.assertIn("1 added or lengthened proofs over 200 lines", solo_out)
                self.assertIn("`sole_cross` (CslibFrontier/Solo.lean:1) [file proof lines: 199 -> 201, +2]",
                              solo_out)
                self.assertIn("0 added or lengthened proofs over 60 lines", solo_out)
                solo_warnings = [line for line in solo_out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(solo_warnings), 1)
                self.assertIn("`sole_cross` has 201 proof-body lines (> 200)", solo_warnings[0])
            finally:
                pl.ROOT = old_root

    def test_report_changes_per_file_summary_silent_for_small_pr_and_tactic_defs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            small = repo / "CslibFrontier" / "Small.lean"
            small.write_text("theorem base : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Small +4 proof-line change plus long `def`/`instance := by` bodies (>100 lines each,
            # exceeding both LONG_PROOF=60 and LARGE_FILE_DELTA=100; proof_lengths.py ignores them,
            # matching policy/review.md).
            small.write_text(
                "theorem base : True := by\n  trivial\n"
                "theorem tiny_add : True := by\n" + "  trivial\n" * 4
                + "def long_tactic_def : Nat := by\n" + "  have _ : True := trivial\n" * 105 + "  exact 0\n"
                + "instance long_tactic_inst : Nonempty Nat := by\n"
                + "  have _ : True := trivial\n" * 105 + "  exact ⟨0⟩\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "small-plus-tactic-defs")
            c2 = git("rev-parse", "HEAD")

            # Exactly at LARGE_FILE_DELTA (+100 net lines): still silent.
            small.write_text(
                "theorem base : True := by\n  trivial\n"
                + "theorem block_a : True := by\n" + "  trivial\n" * 50
                + "theorem block_b : True := by\n" + "  trivial\n" * 50,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "at-boundary")
            c3 = git("rev-parse", "HEAD")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                for rev in (c2, c3):
                    summary_path.write_text("", encoding="utf-8")
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        pl.main(["--base", c1, "--ref", rev, "--github"])
                    out = buf.getvalue()
                    self.assertIn("0 added or lengthened proofs over 60 lines", out)
                    self.assertNotIn("### Per-file proof-body summary (advisory)", out)
                    self.assertNotIn("long_tactic_def", out)
                    self.assertNotIn("long_tactic_inst", out)
                    self.assertNotIn("### Per-file proof-body summary (advisory)",
                                     summary_path.read_text(encoding="utf-8"))
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_report_changes_per_file_summary_triggers_on_large_delta_without_long_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            big = repo / "CslibFrontier" / "ManyShort.lean"
            tiny = repo / "CslibFrontier" / "Tiny.lean"
            big.write_text("theorem old_t : True := by\n  trivial\n", encoding="utf-8")
            tiny.write_text("theorem keep : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Add +120 net proof lines spread across six 20-line public theorems (0 proofs > 60 lines),
            # plus an unrelated +4-line change in Tiny.lean.
            short_thms = "".join(
                f"theorem short_{i} : True := by\n" + "  trivial\n" * 20 for i in range(1, 7)
            )
            big.write_text("theorem old_t : True := by\n  trivial\n" + short_thms, encoding="utf-8")
            tiny.write_text(
                "theorem keep : True := by\n  trivial\n"
                "theorem tiny : True := by\n" + "  trivial\n" * 4,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "large-delta-short-theorems")
            c2 = git("rev-parse", "HEAD")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                self.assertIn("0 added or lengthened proofs over 60 lines", out)
                self.assertIn("### Per-file proof-body summary (advisory)", out)
                self.assertIn(
                    "Net proof-body lines across 2 changed file(s): 2 -> 126 (+124); "
                    "1 file(s) adding > 100 lines.",
                    out,
                )
                self.assertIn(
                    "Note: 1 file(s) add > 100 net proof-body lines despite 0 added or lengthened proofs > 60 lines.",
                    out,
                )
                self.assertIn("| `CslibFrontier/ManyShort.lean` | 1 -> 121 | +120 |", out)
                # Non-flagged file is omitted from the table.
                self.assertNotIn("`CslibFrontier/Tiny.lean`", out)
                self.assertIn("### Per-file proof-body summary (advisory)",
                              summary_path.read_text(encoding="utf-8"))
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_report_changes_note_qualifies_unchanged_long_proof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            f = repo / "CslibFrontier" / "UnchangedLong.lean"
            unchanged_long = "theorem pre_existing_long : True := by\n" + "  trivial\n" * 100
            f.write_text(unchanged_long, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            short_additions = "".join(
                f"theorem s_{i} : True := by\n" + "  trivial\n" * 20 for i in range(1, 7)
            )
            f.write_text(unchanged_long + short_additions, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "add-120-short")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertIn(
                    "Note: 1 file(s) add > 100 net proof-body lines despite 0 added or lengthened proofs > 60 lines.",
                    out,
                )
                # Adding a lengthened >60-line proof suppresses the "despite 0 ..." note.
                f.write_text(
                    unchanged_long + short_additions
                    + "theorem newly_long : True := by\n" + "  trivial\n" * 70,
                    encoding="utf-8",
                )
                git("add", ".")
                git("commit", "-q", "-m", "add-long-proof")
                c3 = git("rev-parse", "HEAD")
                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    pl.main(["--base", c1, "--ref", c3])
                out2 = buf2.getvalue()
                self.assertIn("### Per-file proof-body summary (advisory)", out2)
                self.assertNotIn("despite 0 added or lengthened proofs > 60 lines", out2)
            finally:
                pl.ROOT = old_root

    def test_report_changes_per_file_summary_caps_at_top_15_flagged_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            keep = repo / "CslibFrontier" / "Keep.lean"
            keep.write_text("theorem k : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            keep.write_text(
                "theorem k : True := by\n  trivial\n"
                "theorem k2 : True := by\n  trivial\n",
                encoding="utf-8",
            )
            for idx in range(1, 19):
                f = repo / "CslibFrontier" / f"Big{idx:02d}.lean"
                # 100 + idx lines spread across three short theorems (<= 40 lines each).
                a = 35
                b = 35
                c = 30 + idx
                f.write_text(
                    f"theorem t1_{idx} : True := by\n" + "  trivial\n" * a
                    + f"theorem t2_{idx} : True := by\n" + "  trivial\n" * b
                    + f"theorem t3_{idx} : True := by\n" + "  trivial\n" * c,
                    encoding="utf-8",
                )
            git("add", ".")
            git("commit", "-q", "-m", "big18")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertIn("Showing top 15 of 18 files adding > 100 net proof-body lines", out)
                self.assertIn("`CslibFrontier/Big18.lean`", out)
                self.assertIn("`CslibFrontier/Big04.lean`", out)
                self.assertNotIn("`CslibFrontier/Big03.lean`", out)
                self.assertNotIn("`CslibFrontier/Keep.lean`", out)
            finally:
                pl.ROOT = old_root

    def test_count_packed_semicolons_syntax_cases(self) -> None:
        cases = (
            ("no semicolons", "  intro x\n  exact x\n", 0),
            ("two tactics", "  rw [h]; exact h2\n", 1),
            ("three tactics", "  intro x; rw [h]; exact x\n", 2),
            ("same-line lets", "  let a := 1; let b := 2; a + b\n", 2),
            ("trailing eol semicolons", "  let a := 1;\n  let b := 2;\n  a + b\n", 0),
            ("trailing semicolon before spaces", "  rw [h];   \n  exact h2\n", 0),
            ("combinator excluded", "  cases x <;> cases y <;> rfl\n", 0),
            ("combinator mixed with pack", "  intro x; cases x <;> rfl\n", 1),
            ("tactic array excluded", "  split_ifs <;> [exact h1; exact h2; exact h3]\n", 0),
            ("nested tactic array excluded", "  split_ifs <;> [by_cases h <;> [rfl; rfl]; exact h3]\n", 0),
            ("packed inside tactic array parens and braces",
             "  split_ifs <;> [(rw [h1]; exact h2); { intro x; exact x }]\n", 2),
            ("packed inside nested brackets in tactic array",
             "  split_ifs <;> [rw [show x = y by a; b]; rfl]\n", 1),
            ("matrix literal excluded", "  let M := !![1, 2; 3, 4]\n", 0),
            ("packed subproof inside matrix literal",
             "  let M := !![(by rw [h]; exact 1), 2; 3, 4]\n", 1),
            ("ram DSL flat statements excluded",
             "  have h := exec (ram[a ← #1; b ← #2; c ← a + b])\n", 0),
            ("ram_exact DSL multiline with nested blocks excluded",
             "  have h := exec (ram_exact[\n"
             "    a ← #1; b ← #2;\n"
             "    if a < b then [a ← b; c ← #0] else [c ← #1; d ← #2];\n"
             "    while a < c do [a ← *a; a ← a + b];\n"
             "    d ← a])\n", 0),
            ("pm DSL with field indexing and nested blocks excluded",
             "  have h := exec (pm[r ← base[f]; base[f] ← r';\n"
             "    if r = null then [a := b; c := d] else [e := f]; g := h])\n", 0),
            ("ram DSL preserves packed subproof in quotation and parens",
             "  have h := exec (ram[a ← #(by rw [h1]; exact 1); ⟪by rw [h2]; exact p⟫; b ← a])\n", 2),
            ("ram DSL nested inside quotation excluded",
             "  have h := exec (ram[a ← #1; ⟪ram[x ← #1; y ← #2]⟫; b ← #2])\n", 0),
            ("param identifier not treated as ram DSL",
             "  have h := param[by rw [a]; exact b]\n", 1),
            ("program identifier not treated as ram DSL",
             "  have h := program[by rw [a]; exact b]\n", 1),
            ("dotted ram not treated as ram DSL",
             "  have h := x.ram[by rw [a]; exact b]\n", 1),
            ("myVar identifier not treated as Var notation",
             "  have h := myVar[by rw [a]; exact b]\n", 1),
            ("quantum approx notation excluded", "  have h : x ≈[φ; ε] y := hx\n", 0),
            ("quantum family approx notation excluded", "  have h : A ≈ᶠ[μ, φ; δ] B := hA\n", 0),
            ("laurent polynomial notation excluded",
             "  obtain ⟨φ, hφ⟩ : ∃ φ, φ = algebraMap E E[T;T⁻¹] := ⟨_, rfl⟩\n"
             "  have h : (1 : E[T; T⁻¹]) = 1 := rfl\n", 0),
            ("cov Var eVar notations excluded",
             "  have h1 := cov[fun x => ⟪u, x⟫, fun x => ⟪v, x⟫; stdGaussian]\n"
             "  have h2 := Var[X; μ]\n"
             "  have h3 := eVar[X; μ]\n", 0),
            ("packed subproof inside cov still counted",
             "  have h := cov[fun x => (by rw [h]; exact f x), g; μ]\n", 1),
            ("idiomatic dsimp omega", "  have h := by dsimp only [T]; omega\n", 0),
            ("idiomatic simp at linarith", "  simp [h] at hx ⊢; linarith\n", 0),
            ("idiomatic simp_all grind", "  simp_all; grind\n", 0),
            ("idiomatic multiline simp only nlinarith",
             "  · simp only [bDiff, ha, hb, decide_true, ↓reduceIte,\n"
             "      zero_ne_one, false_iff]; nlinarith\n", 0),
            ("idiomatic multiline simp only with nested parens ring",
             "  simp only [stratifiedPotential, h2, Finset.sum_singleton,\n"
             "    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), pr₀]; ring\n", 0),
            ("idiomatic multiline simp_all omega",
             "  simp_all [a,\n"
             "    b]; omega\n", 0),
            ("multiline simp with packed subproof inside brackets",
             "  simp only [a,\n"
             "    (by rw [h]; exact b)]; ring\n", 1),
            ("multiline simp followed by non-terminal norm_num",
             "  simp only [a,\n"
             "    b]; norm_num [h1, h2] at h; omega\n", 2),
            ("separate-line simp does not exempt next line",
             "  simp only [a]\n"
             "  rw [b]; omega\n", 1),
            ("tuple comma stops simp scan before next arm",
             "  exact ⟨by simp only [a], by rw [b]; omega⟩\n", 1),
            ("idiomatic two inline pairs",
             "  exact f (by dsimp only [s]; omega) (by simp [h]; norm_num)\n", 0),
            ("idiomatic pair beside packed tuple arm",
             "  exact ⟨by simp [a]; norm_num, by rw [b]; exact c⟩\n", 1),
            ("rw before idiomatic simp omega", "  rw [h]; simp [a]; omega\n", 1),
            ("non-terminal norm_num", "  simp [a]; norm_num [h1, h2] at h; omega\n", 2),
            ("unbalanced paren boundary", "  have h := (by simp [a]); omega\n", 1),
            ("unbalanced bracket boundary", "  rw [show x = y by simp]; omega\n", 1),
            ("simp followed by rw", "  simp [a]; rw [b]; omega\n", 2),
            ("simp followed by ring_nf", "  simp [a]; ring_nf\n", 1),
            ("simp_custom identifier", "  simp_custom; omega\n", 1),
            ("qualified simp identifier", "  Foo.simp; omega\n", 1),
            # Local goal-closing tactics & `wram_simp` head (PR #12495 regression).
            ("idiomatic simp only fits", "  have h := by simp only [List.length_append]; fits\n", 0),
            ("idiomatic simp only at hw fits", "  have h := by simp only [ppzCounterLen] at hw; fits\n", 0),
            ("idiomatic wram_simp fits", "  refine ⟨?_, by wram_simp [hlen]; fits⟩\n", 0),
            ("idiomatic wram_simp omega", "  have h := by wram_simp [a]; omega\n", 0),
            ("idiomatic wram_simp disch fits", "  have h := by wram_simp (disch := omega) [a]; fits\n", 0),
            ("wram_simp with packed disch counts inner only",
             "  have h := by wram_simp (disch := rw [h]; omega) [a]; fits\n", 1),
            ("idiomatic dsimp wram_omega", "  have h := by dsimp only [termBase]; wram_omega\n", 0),
            ("idiomatic dsimp stride_omega", "  have h := by dsimp only [s]; stride_omega\n", 0),
            ("idiomatic dsimp cast_linarith and bang",
             "  exact ⟨by dsimp only [σ]; cast_linarith, by simp only [a]; cast_linarith! [h]⟩\n", 0),
            ("idiomatic dsimp cast_nlinarith and linarith bang",
             "  exact ⟨by dsimp only [t]; cast_nlinarith!, by simp only [a]; nlinarith!⟩\n", 0),
            ("idiomatic dsimp finset_card", "  have h := by dsimp only [n]; finset_card [hdisj]\n", 0),
            ("idiomatic dsimp enc_len", "  have h := by dsimp only [M]; enc_len\n", 0),
            ("idiomatic simp only fin_index and circuit_bound",
             "  exact ⟨by simp only [r]; fin_index, by dsimp only [c]; circuit_bound⟩\n", 0),
            ("idiomatic simp only negligible and lrat_tauto",
             "  exact ⟨by simp only [f]; negligible using hle, by simp only [p]; lrat_tauto⟩\n", 0),
            ("idiomatic simp only decide_parse and decide_step_band",
             "  exact ⟨by simp only [x]; decide_parse, by simp only [y]; decide_step_band⟩\n", 0),
            ("idiomatic dsimp complexity/ppt closers",
             "  exact ⟨by dsimp only [f]; polytime, by dsimp only [g]; logspace,\n"
             "    by dsimp only [h]; space [enc], by dsimp only [k]; degree,\n"
             "    by dsimp only [p]; ppt, by simp only [Fin.cons_zero]; realize_ppt⟩\n", 0),
            # Non-terminal / partial project tactics remain counted as packed `;`.
            ("partial update_simp still counted", "  wram_simp at ha ⊢; update_simp\n", 1),
            ("partial ennreal_to_real still counted", "  simp only [a]; ennreal_to_real\n", 1),
            ("partial supp_cases still counted", "  simp only [hrel] at hm; supp_cases hm\n", 1),
            ("partial pmf_swap still counted", "  simp only [← PMF.bind_pure_comp]; pmf_swap\n", 1),
            ("partial game_trans and peel_binds still counted",
             "  exact ⟨by dsimp only [g]; game_trans [m], by dsimp only [c]; peel_binds α⟩\n", 2),
            ("chained wram_simp still counts first", "  wram_simp [a]; wram_simp [b]; omega\n", 1),
            ("unfold before wram_simp omega still counts unfold", "  unfold Fits; wram_simp; omega\n", 1),
            ("non-simp head before fits still counted", "  rw [h]; fits\n", 1),
            ("non-terminal closer chain still counted", "  simp only [a]; fits; exact h\n", 2),
            ("query lrat_tauto? not treated as closer", "  simp only [a]; lrat_tauto?\n", 1),
            ("internal wram_omega_silent not treated as closer", "  simp only [a]; wram_omega_silent\n", 1),
            ("double bang linarith!! not treated as closer", "  simp only [a]; linarith!!\n", 1),
            ("prefixed wram_simp_custom not treated as head", "  wram_simp_custom; omega\n", 1),
            ("qualified wram_simp not treated as head", "  Foo.wram_simp; omega\n", 1),
        )
        for label, body, expected in cases:
            with self.subTest(case=label):
                self.assertEqual(pl.count_packed_semicolons(body), expected)

        # Comments, strings, raw strings, char literals, and statement-side `;` are ignored by scan().
        source = (
            'theorem masked (h : (by have := 1; omega : True)) : ";" = ";" := by\n'
            "  -- a; b; c; d; e; f\n"
            "  /- nested; /- inner; -/ outer; -/\n"
            '  have s := "a; b; c; d"\n'
            '  have r := r#"a; b; c; d"#\n'
            "  have c := ';'\n"
            "  rw [h1]; exact rfl  -- trailing; comment\n"
        )
        rows = pl.scan(source, "CslibFrontier/Mask.lean")
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["body_lines"], 4)
        self.assertEqual(rows[0]["packed_semicolons"], 1)
        self.assertEqual(rows[0]["unpacked_lines"], 5)

    def test_semicolon_packed_proofs_thresholds_and_exclusions(self) -> None:
        def mk_proof(name: str, plain_lines: int, packed_lines: int, tag: str = "step") -> str:
            body = (
                f"  have _{tag} := trivial\n" * plain_lines
                + f"  rw [_{tag}]; exact _{tag}\n" * packed_lines
            )
            return f"theorem {name} : True := by\n{body}\n"

        old = {
            "CslibFrontier/A.lean": (
                mk_proof("cross_100", 105, 4, "old")
                + mk_proof("cross_60_mod", 62, 1, "old")
                + mk_proof("grow_packed_cross_60", 32, 12, "old")
                + mk_proof("grow_already_over_60", 37, 12, "old")
                + mk_proof("newly_cross_60_one_semi", 58, 1, "old")
                + mk_proof("duck_60_two_semis", 61, 0, "old")
                + mk_proof("unpack_same_total", 45, 10, "old")
                + mk_proof("unpack_shorter", 45, 10, "old")
                + mk_proof("cosmetic_packed", 39, 12, "old")
                + mk_proof("noise_plus_one", 94, 4, "old")
                + mk_proof("shorter_plus_one", 99, 4, "old")
                + mk_proof("no_new_pack", 100, 10, "old")
                + mk_proof("fewer_semis", 105, 15, "old")
                + mk_proof("jump_only", 88, 2, "old")
                + mk_proof("tiny_jump", 14, 0, "old")
                + mk_proof("tiny_jump_shorter", 18, 0, "old")
                + mk_proof("moved_verbatim", 40, 12, "same")
                + mk_proof("moved_packed", 50, 2, "old")
            ),
        }
        new = {
            "CslibFrontier/A.lean": (
                # Crosses >100 (95L, packed 4->10, +6, unpacked 105): flagged.
                mk_proof("cross_100", 85, 10, "new")
                # Crosses >60 (59L, packed 1->3, +2, unpacked 62): flagged.
                + mk_proof("cross_60_mod", 56, 3, "new")
                # PR #11048 regression: grew raw 44->51 with 12->12 (+0) packed `;`, newly crossing >60 (56->63 unpacked): flagged.
                + mk_proof("grow_packed_cross_60", 39, 12, "new")
                # Already >60 unpacked (49L+12=61), grew raw & unpacked (55L+12=67, +0 `;`) while <=60 raw: flagged.
                + mk_proof("grow_already_over_60", 43, 12, "new")
                # Newly crosses >60 unpacked via +1 `;` (59L+1=60 -> 59L+2=61): flagged.
                + mk_proof("newly_cross_60_one_semi", 57, 2, "new")
                # Ducks under 60L raw by adding 2 `;` (61L+0=61 -> 59L+2=61): flagged.
                + mk_proof("duck_60_two_semis", 57, 2, "new")
                # Unpacking semicolons onto separate lines (55L+10=65 -> 58L+7=65): ignored.
                + mk_proof("unpack_same_total", 51, 7, "new")
                # Unpacking & shortening (55L+10=65 -> 56L+8=64): ignored.
                + mk_proof("unpack_shorter", 48, 8, "new")
                # Cosmetic edit leaving raw and unpacked unchanged (51L+12=63 -> 51L+12=63): ignored.
                + mk_proof("cosmetic_packed", 39, 12, "new")
                # +1 semicolon while raw unchanged and unpacked grows (98L+4=102 -> 98L+5=103): flagged.
                + mk_proof("noise_plus_one", 93, 5, "new")
                # +1 semicolon while genuinely shortening raw & unpacked (103L+4=107 -> 98L+5=103): ignored.
                + mk_proof("shorter_plus_one", 93, 5, "new")
                # Shrunk below 100 without adding semicolons (95L, packed 10->10): ignored.
                + mk_proof("no_new_pack", 85, 10, "new")
                # Decreased semicolons (95L, packed 15->10): ignored.
                + mk_proof("fewer_semis", 85, 10, "new")
                # +4 jump without crossing 60/100 (80L, packed 2->6, unpacked 86): flagged.
                + mk_proof("jump_only", 74, 6, "new")
                # Tiny proof <20 lines jumping +4 without shrinking unpacked (14->12 raw, 14->16 unpacked): flagged.
                + mk_proof("tiny_jump", 8, 4, "new")
                # Tiny proof <20 lines jumping +4 while shrinking unpacked (18->12 raw, 18->16 unpacked): ignored.
                + mk_proof("tiny_jump_shorter", 8, 4, "new")
                # New proof crossing >60 with 5 packed (58L, unpacked 63): flagged.
                + mk_proof("new_cross_60", 53, 5, "new")
                # New proof crossing >60 with 3 packed (59L, unpacked 62): flagged.
                + mk_proof("new_cross_60_min", 56, 3, "new")
                # PR #11048 regression: new proof crossing >60 with 2 packed (59L, unpacked 61): flagged.
                + mk_proof("new_cross_60_two", 57, 2, "new")
                # New proof crossing >60 with 1 packed (60L, unpacked 61): flagged.
                + mk_proof("new_cross_60_one", 59, 1, "new")
                # New proof at exact 60 unpacked (59L + 1 `;` = 60): ignored.
                + mk_proof("new_at_60", 58, 1, "new")
                # New heavy proof >=20L with 8 packed (25L, unpacked 33): flagged.
                + mk_proof("new_heavy", 17, 8, "new")
                # Tiny new proof <20L with 8 packed (10L): ignored.
                + mk_proof("new_tiny_heavy", 2, 8, "new")
                # New proof crossing >200 (195L, packed 8, unpacked 203): flagged.
                + mk_proof("new_cross_200", 187, 8, "new")
            ),
            "CslibFrontier/B.lean": (
                # Verbatim move keeps same body -> ignored.
                mk_proof("moved_verbatim", 40, 12, "same")
                # Moved with body edit jumping 2->6 (+4) -> uses old count from A.lean.
                + mk_proof("moved_packed", 44, 6, "moved")
            ),
        }

        flagged = pl.semicolon_packed_proofs(old, new)
        self.assertEqual(
            [
                (r["name"], r["body_lines"], r["old_packed_semicolons"], r["packed_semicolons"],
                 r["delta_packed_semicolons"], r["crossed_thresholds"])
                for r in flagged
            ],
            [
                ("new_cross_200", 195, None, 8, None, (200,)),
                ("cross_100", 95, 4, 10, 6, (100,)),
                ("noise_plus_one", 98, 4, 5, 1, (100,)),
                ("grow_already_over_60", 55, 12, 12, 0, (60,)),
                ("new_cross_60", 58, None, 5, None, (60,)),
                ("grow_packed_cross_60", 51, 12, 12, 0, (60,)),
                ("new_cross_60_min", 59, None, 3, None, (60,)),
                ("cross_60_mod", 59, 1, 3, 2, (60,)),
                ("duck_60_two_semis", 59, 0, 2, 2, (60,)),
                ("new_cross_60_two", 59, None, 2, None, (60,)),
                ("newly_cross_60_one_semi", 59, 1, 2, 1, (60,)),
                ("new_cross_60_one", 60, None, 1, None, (60,)),
                ("jump_only", 80, 2, 6, 4, ()),
                ("moved_packed", 50, 2, 6, 4, ()),
                ("new_heavy", 25, None, 8, None, ()),
                ("tiny_jump", 12, 0, 4, 4, ()),
            ],
        )

        # `warn_over=0` drops the 200-line threshold while keeping 60/100 and heavy packing.
        flagged_no_warn = pl.semicolon_packed_proofs(old, new, warn_over=0)
        by_name_nw = {r["name"]: r for r in flagged_no_warn}
        self.assertEqual(by_name_nw["new_cross_200"]["crossed_thresholds"], ())
        self.assertEqual(by_name_nw["cross_100"]["crossed_thresholds"], (100,))

        # `long_proofs()` remains unaffected (physical body_lines > 60 only, preserving queue_pr.py).
        self.assertEqual(
            [r["name"] for r in pl.long_proofs(old, new)],
            ["new_cross_200"],
        )

    def test_semicolon_packing_regression_without_unpacked_reduction(self) -> None:
        # Regression (PR #12445): modified proofs adding net-new `;`-packing without reducing
        # unpacked lines must be flagged even when raw lines shrink below all review thresholds.
        old = {
            "CslibFrontier/Refactor.lean": (
                # Short proof (4 raw, 0 packed, 4 unpacked) -> 3 raw, 1 packed, 4 unpacked.
                "theorem short_packed : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  have h3 := trivial\n"
                "  exact h3\n\n"
                # Flat raw lines with net-new `;` (3 -> 3 raw, 3 -> 4 unpacked).
                "theorem flat_raw_packed : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  exact h2\n\n"
                # PR #12445 LowerBound.lean:807 pattern (4 -> 2 raw, 0 -> 2 packed, 4 -> 4 unpacked).
                "theorem lower_bound_cc : True := by\n"
                "  rw [himg, Finset.card_insert_of_notMem hnotmem,\n"
                "    Finset.card_erase_of_mem hCy,\n"
                "    Finset.card_erase_of_mem hCx]\n"
                "  omega\n\n"
                # PR #12445 TotalSpace.lean:703 pattern (3 -> 2 raw, 0 -> 1 packed, 3 -> 3 unpacked).
                "theorem total_space_rest : True := by\n"
                "  have h1 : a = b := hcard\n"
                "    rfl\n"
                "  exact h1\n\n"
                # Negative 1: legitimately shortens BOTH raw and unpacked (6 -> 3 raw, 6 -> 4 unpacked, 0 -> 1 packed).
                "theorem genuine_shrink_with_one_semi : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  have h3 := trivial\n"
                "  have h4 := trivial\n"
                "  have h5 := trivial\n"
                "  exact h5\n\n"
                # Negative 2: keeps packed_semicolons unchanged (4 -> 4 raw, 1 -> 1 packed, 5 -> 5 unpacked).
                "theorem unchanged_semi_count : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  have h3 := trivial\n"
                "  rw [h1]; exact h3\n\n"
                # Negative 3: idiomatic `simp only [...]; omega` does not count as packed `;`.
                "theorem idiomatic_simp_closer : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  simp only [h1]\n"
                "  omega\n\n"
                # Negative 4 (PR #12495 regression): upgrading `simp only [...]; omega` to
                # `simp only [...]; fits` or `wram_simp [...]; fits` must not add packed `;`.
                "theorem upgrade_omega_to_fits : True := by\n"
                "  have h1 := hfit.of_le (by simp only [List.length_append]; omega)\n"
                "  have h2 := hfit.of_le (by simp only [ppzCounterLen]; omega)\n"
                "  exact ⟨h1, h2⟩\n"
            ),
        }
        new = {
            "CslibFrontier/Refactor.lean": (
                "theorem short_packed : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  clear h1; exact h2\n\n"
                "theorem flat_raw_packed : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  clear h1; exact h2\n\n"
                "theorem lower_bound_cc : True := by\n"
                "  rw [himg]\n"
                "  clear himg; clear_value Cs; finset_card [Finset.disjoint_singleton.2 hne]\n\n"
                "theorem total_space_rest : True := by\n"
                "  have : v ∈ clauseVars a₂ := fst_mem_clauseVars hav₂\n"
                "  clear hd_eq hsub₂ hvd₁; finset_card [card_clauseVars_le_width a₂]\n\n"
                "theorem genuine_shrink_with_one_semi : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  rw [h1]; finset_card\n\n"
                "theorem unchanged_semi_count : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  have h4 := trivial\n"
                "  rw [h2]; exact h4\n\n"
                "theorem idiomatic_simp_closer : True := by\n"
                "  have h1 := trivial\n"
                "  have h2 := trivial\n"
                "  simp only [h1]; omega\n\n"
                "theorem upgrade_omega_to_fits : True := by\n"
                "  have h1 := by simp only [List.length_append]; fits\n"
                "  have h2 := by wram_simp [ppzCounterLen] at hw; fits\n"
                "  exact ⟨h1, h2⟩\n"
            ),
        }

        flagged = pl.semicolon_packed_proofs(old, new)
        self.assertEqual(
            [
                (r["name"], r["old_body_lines"], r["body_lines"],
                 r["old_packed_semicolons"], r["packed_semicolons"],
                 r["old_unpacked_lines"], r["unpacked_lines"], r["packing_regression"])
                for r in flagged
            ],
            [
                ("lower_bound_cc", 4, 2, 0, 2, 4, 4, True),
                ("short_packed", 4, 3, 0, 1, 4, 4, True),
                ("flat_raw_packed", 3, 3, 0, 1, 3, 4, True),
                ("total_space_rest", 3, 2, 0, 1, 3, 3, True),
            ],
        )

        # Verify report and `--github` notice formatting include the clear regression explanation.
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            target = repo / "CslibFrontier" / "Refactor.lean"
            target.write_text(old["CslibFrontier/Refactor.lean"], encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            target.write_text(new["CslibFrontier/Refactor.lean"], encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "pack")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                self.assertIn("### Semicolon-packing notice (advisory)", out)
                self.assertIn(
                    "- 3 lines (~4 unpacked, packed `;`: 0 -> 1, +1; unpacked 4 -> 4, "
                    "net-new `;`-packing without reducing unpacked lines): `short_packed`",
                    out,
                )
                self.assertIn(
                    "- 2 lines (~4 unpacked, packed `;`: 0 -> 2, +2; unpacked 4 -> 4, "
                    "net-new `;`-packing without reducing unpacked lines): `lower_bound_cc`",
                    out,
                )
                self.assertNotIn("genuine_shrink_with_one_semi", out)
                self.assertNotIn("unchanged_semi_count", out)
                self.assertNotIn("idiomatic_simp_closer", out)
                self.assertNotIn("upgrade_omega_to_fits", out)
                notices = [ln for ln in out.splitlines() if ln.startswith("::notice ")]
                self.assertEqual(len(notices), 4)
                self.assertTrue(any(
                    "`short_packed`" in n
                    and "unpacked 4 -> 4, net-new `;`-packing without reducing unpacked lines" in n
                    for n in notices
                ))
            finally:
                pl.ROOT = old_root

    def test_report_changes_semicolon_packing_notice_and_github_annotations(self) -> None:
        def mk_proof(name: str, plain_lines: int, packed_lines: int, tag: str = "step") -> str:
            body = (
                f"  have _{tag} := trivial\n" * plain_lines
                + f"  rw [_{tag}]; exact _{tag}\n" * packed_lines
            )
            return f"theorem {name} : True := by\n{body}\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            target = repo / "CslibFrontier" / "Packed.lean"
            target.write_text(
                mk_proof("welfare_bound", 110, 7, "old")
                + mk_proof("revenue_bound", 100, 4, "old"),
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Clean refactor using `<;>`, `<;> [...]`, `!![...]`, `ram_exact[...]`, and idiomatic
            # single-/multi-line `simp`/`dsimp; closer`: silent.
            target.write_text(
                "theorem welfare_bound : True := by\n"
                + "  have _ := by dsimp only [x]; omega\n" * 10
                + "  · simp only [a, b,\n      c, d]; nlinarith\n" * 5
                + "  have _ := exec (ram_exact[a ← #1; b ← #2; if a < b then [a ← b; c ← #0] else [c ← #1]])\n" * 5
                + "  split_ifs <;> [exact h1; exact h2; exact h3]\n" * 5
                + "  let _ := !![1, 2; 3, 4]\n" * 5
                + "  cases x <;> rfl\n" * 5
                + "\n"
                + mk_proof("revenue_bound", 80, 4, "clean"),
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "clean-idioms")
            c_clean = git("rev-parse", "HEAD")

            # Packed refactor ducking under 100 lines plus a +5 non-crossing jump.
            target.write_text(
                mk_proof("welfare_bound", 84, 14, "new")
                + mk_proof("revenue_bound", 77, 9, "new"),
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "packed-refactor")
            c_packed = git("rev-parse", "HEAD")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                # Clean idioms emit no semicolon-packing section and no ::notice.
                summary_path.write_text("", encoding="utf-8")
                buf_clean = io.StringIO()
                with contextlib.redirect_stdout(buf_clean):
                    pl.main(["--base", c1, "--ref", c_clean, "--github"])
                out_clean = buf_clean.getvalue()
                self.assertNotIn("### Semicolon-packing notice (advisory)", out_clean)
                self.assertNotIn("::notice ", out_clean)
                self.assertNotIn("### Semicolon-packing notice (advisory)",
                                 summary_path.read_text(encoding="utf-8"))

                # Packed refactor emits the advisory section, summary, and ::notice annotations.
                summary_path.write_text("", encoding="utf-8")
                buf_packed = io.StringIO()
                with contextlib.redirect_stdout(buf_packed):
                    pl.main(["--base", c1, "--ref", c_packed, "--github"])
                out = buf_packed.getvalue()
                self.assertIn("0 added or lengthened proofs over 60 lines", out)
                self.assertIn("### Semicolon-packing notice (advisory)", out)
                self.assertIn("2 added or modified proof(s) use sequential `;`-packing", out)
                self.assertIn(
                    "- 98 lines (~112 unpacked, packed `;`: 7 -> 14, +7; crosses >100): "
                    "`welfare_bound` (CslibFrontier/Packed.lean:1)",
                    out,
                )
                self.assertIn(
                    "- 86 lines (~95 unpacked, packed `;`: 4 -> 9, +5): "
                    "`revenue_bound` (CslibFrontier/Packed.lean:",
                    out,
                )
                # Threshold crossing comes before non-crossing jump.
                self.assertLess(out.index("`welfare_bound`"), out.index("`revenue_bound`"))

                notices = [line for line in out.splitlines() if line.startswith("::notice ")]
                self.assertEqual(len(notices), 2)
                self.assertIn("title=Semicolon-packed proof::", notices[0])
                self.assertIn("`welfare_bound` has 98 proof-body lines (~112 unpacked", notices[0])
                self.assertIn("crossing >100", notices[0])

                summary = summary_path.read_text(encoding="utf-8")
                self.assertIn("### Semicolon-packing notice (advisory)", summary)
                self.assertNotIn("::notice ", summary)

                # `--limit 1` caps ::notice annotations to 1; `--limit 0` suppresses them.
                buf_lim1 = io.StringIO()
                with contextlib.redirect_stdout(buf_lim1):
                    pl.main(["--base", c1, "--ref", c_packed, "--github", "--limit", "1"])
                notices_lim1 = [ln for ln in buf_lim1.getvalue().splitlines()
                                if ln.startswith("::notice ")]
                self.assertEqual(len(notices_lim1), 1)
                self.assertIn("`welfare_bound`", notices_lim1[0])

                buf_lim0 = io.StringIO()
                with contextlib.redirect_stdout(buf_lim0):
                    pl.main(["--base", c1, "--ref", c_packed, "--github", "--limit", "0"])
                self.assertIn("### Semicolon-packing notice (advisory)", buf_lim0.getvalue())
                self.assertNotIn("::notice ", buf_lim0.getvalue())
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_scan_example_bodies_and_exotic_syntax(self) -> None:
        source = (
            "module\n"
            "-- upstream: candidate\n\n"
            "namespace Foo.Bar\n"
            "example : True := by\n"
            "  rw [h]; exact trivial\n\n"
            "@[simp]\n"
            "private example (n : Nat) : n = n\n"
            "  | 0 => rfl\n"
            "  | k + 1 => rfl\n\n"
            "example.{u} (α : Type u) : α → α := id\n\n"
            "-- Non-example identifiers starting with `example` must not match.\n"
            "example.foo := trivial\n"
            "example' := trivial\n\n"
            "-- Exotic syntax with no := or equation clauses: skipped gracefully.\n"
            "#guard_msgs in\n"
            "example : Nat\n\n"
            "theorem kept : True := trivial\n"
            "end Foo.Bar\n"
        )
        # `scan()` remains theorem/lemma only.
        self.assertEqual([r["name"] for r in pl.scan(source, "CslibFrontier/Crypto/Ex.lean")], ["kept"])

        entries = pl.scan_example_bodies(source, "CslibFrontier/Crypto/Ex.lean")
        self.assertEqual(len(entries), 3)
        first, first_body = entries[0]
        second, second_body = entries[1]
        third, third_body = entries[2]
        self.assertEqual(first["kind"], "example")
        self.assertEqual(first["line"], 5)
        self.assertEqual(first["name"], "example (line 5)")
        self.assertEqual(first["full_name"], "Foo.Bar.example (line 5)")
        self.assertEqual(first["body_lines"], 1)
        self.assertEqual(first["packed_semicolons"], 1)
        self.assertEqual(first["unpacked_lines"], 2)
        self.assertEqual(first["status"], "candidate")
        self.assertEqual(first["group"], "Cryptography")
        self.assertEqual(first_body, "rw [h]; exact trivial")

        self.assertEqual(second["kind"], "example")
        self.assertEqual(second["line"], 8)
        self.assertEqual(second["name"], "example (line 8)")
        self.assertEqual(second["full_name"], "Foo.Bar.example (line 8)")
        self.assertEqual(second["body_lines"], 2)
        self.assertEqual(second_body, "| 0 => rfl\n| k + 1 => rfl")

        self.assertEqual(third["kind"], "example")
        self.assertEqual(third["line"], 13)
        self.assertEqual(third["full_name"], "Foo.Bar.example (line 13)")
        self.assertEqual(third["body_lines"], 1)
        self.assertEqual(third_body, "id")

        test_entries = pl.scan_example_bodies(source, "CslibFrontierTests/Crypto/ExTest.lean")
        self.assertEqual(test_entries[0][0]["group"], "Tests")

    def test_long_and_semicolon_packed_examples_preserve_long_proofs(self) -> None:
        def mk_example(plain_lines: int, packed_lines: int, tag: str) -> str:
            body = (
                f"  have _{tag} := trivial\n" * plain_lines
                + f"  rw [_{tag}]; exact _{tag}\n" * packed_lines
            )
            return f"example : True := by\n{body}\n"

        old = {
            "CslibFrontier/Ex.lean": (
                mk_example(65, 0, "unchanged")
                + mk_example(62, 1, "pack_mod_old")
                + mk_example(62, 0, "small_grow_old")
                + mk_example(62, 0, "big_grow_old")
            ),
            "CslibFrontierTests/ExTest.lean": mk_example(70, 0, "existing_test"),
        }
        new = {
            "CslibFrontier/Ex.lean": (
                # Line numbers shifted by blank comment, but body verbatim unchanged -> excluded.
                "-- shifted\n"
                + mk_example(65, 0, "unchanged")
                # Same example count (4 == 4): paired ordinal -> 59L, packed 1->3 (+2) crosses >60.
                + mk_example(56, 3, "pack_mod_new")
                # Same count: grew +5 (62 -> 67 <= +10) -> ignored.
                + mk_example(67, 0, "small_grow_new")
                # Same count: grew +12 (62 -> 74 > +10) -> flagged by long_examples.
                + mk_example(74, 0, "big_grow_new")
            ),
            "CslibFrontierTests/ExTest.lean": (
                # Existing verbatim example excluded even though count changed (1 -> 3).
                mk_example(70, 0, "existing_test")
                # New >60 example -> flagged.
                + mk_example(64, 0, "new_long_test")
                # New example crossing >60 with 3 packed (59L, unpacked 62) -> flagged.
                + mk_example(56, 3, "new_packed_test")
                # New example crossing >60 with 2 packed (59L, unpacked 61) -> flagged.
                + mk_example(57, 2, "new_two_packed_test")
                # New example at exact 60 unpacked (59L + 1 `;` = 60) -> ignored.
                + mk_example(58, 1, "new_at_60_test")
            ),
        }

        # Critical invariant: `long_proofs()` and `semicolon_packed_proofs()` ignore `example`s.
        self.assertEqual(pl.long_proofs(old, new), [])
        self.assertEqual(pl.semicolon_packed_proofs(old, new), [])

        long_ex = pl.long_examples(old, new)
        self.assertEqual(
            [(r["file"], r["body_lines"], r["kind"]) for r in long_ex],
            [
                ("CslibFrontier/Ex.lean", 74, "example"),
                ("CslibFrontierTests/ExTest.lean", 64, "example"),
            ],
        )

        packed_ex = pl.semicolon_packed_examples(old, new)
        self.assertEqual(
            [
                (r["file"], r["body_lines"], r["old_packed_semicolons"],
                 r["packed_semicolons"], r["delta_packed_semicolons"], r["crossed_thresholds"])
                for r in packed_ex
            ],
            [
                ("CslibFrontierTests/ExTest.lean", 59, None, 3, None, (60,)),
                ("CslibFrontier/Ex.lean", 59, 1, 3, 2, (60,)),
                ("CslibFrontierTests/ExTest.lean", 59, None, 2, None, (60,)),
            ],
        )

    def test_report_changes_examples_across_library_and_tests(self) -> None:
        def mk_example(plain_lines: int, packed_lines: int, tag: str) -> str:
            body = (
                f"  have _{tag} := trivial\n" * plain_lines
                + f"  rw [_{tag}]; exact _{tag}\n" * packed_lines
            )
            return f"example : True := by\n{body}\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            (repo / "CslibFrontierTests" / "KiCad").mkdir(parents=True)
            lib_file = repo / "CslibFrontier" / "Demo.lean"
            test_file = repo / "CslibFrontierTests" / "DemoTest.lean"
            kicad_file = repo / "CslibFrontierTests" / "KiCad" / "KiCadTest.lean"
            lib_file.write_text("theorem base : True := trivial\n", encoding="utf-8")
            test_file.write_text(mk_example(75, 0, "preexisting"), encoding="utf-8")
            kicad_file.write_text("example : True := trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            lib_file.write_text(
                "theorem base : True := trivial\n"
                "namespace Demo\n"
                + mk_example(65, 0, "lib_long")
                + "end Demo\n",
                encoding="utf-8",
            )
            test_file.write_text(
                mk_example(75, 0, "preexisting")
                + mk_example(55, 4, "test_packed"),
                encoding="utf-8",
            )
            kicad_file.write_text(
                "example : True := trivial\n"
                + mk_example(68, 0, "kicad_long"),
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "add-long-and-packed-examples")
            c2 = git("rev-parse", "HEAD")

            # Untracked test file should be ignored in working-tree `--base` mode.
            untracked_test = repo / "CslibFrontierTests" / "Untracked.lean"
            untracked_test.write_text(mk_example(90, 0, "untracked"), encoding="utf-8")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                # Critical invariant: `long_proofs()` is unchanged (0 theorems > 60 lines).
                _, _, old_lib, new_lib = pl.comparison_sources(c1, c2, [])
                self.assertEqual(pl.long_proofs(old_lib, new_lib), [])

                summary_path.write_text("", encoding="utf-8")
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                self.assertIn("0 added or lengthened proofs over 60 lines", out)
                self.assertIn("### Long unnamed example proofs (advisory)", out)
                self.assertLess(
                    out.index("### Long-proof notice (advisory)"),
                    out.index("### Long unnamed example proofs (advisory)"),
                )
                self.assertIn(
                    "- 68 lines: `example (line 2)` (CslibFrontierTests/KiCad/KiCadTest.lean:2)",
                    out,
                )
                self.assertIn(
                    "- 65 lines: `Demo.example (line 3)` (CslibFrontier/Demo.lean:3)",
                    out,
                )
                self.assertIn("### Semicolon-packing notice (advisory)", out)
                self.assertIn(
                    "- 59 lines (~63 unpacked, packed `;`: 4; crosses >60): "
                    "`example (line 78)` (CslibFrontierTests/DemoTest.lean:78)",
                    out,
                )

                notices = [line for line in out.splitlines() if line.startswith("::notice ")]
                ex_notices = [n for n in notices if "title=Long unnamed example proof::" in n]
                pack_notices = [n for n in notices if "title=Semicolon-packed proof::" in n]
                self.assertEqual(len(ex_notices), 2)
                self.assertEqual(len(pack_notices), 1)
                self.assertIn("file=CslibFrontierTests/KiCad/KiCadTest.lean", ex_notices[0])
                self.assertIn("file=CslibFrontier/Demo.lean", ex_notices[1])
                self.assertIn("file=CslibFrontierTests/DemoTest.lean", pack_notices[0])

                summary = summary_path.read_text(encoding="utf-8")
                self.assertIn("### Long unnamed example proofs (advisory)", summary)
                self.assertIn("### Semicolon-packing notice (advisory)", summary)
                self.assertNotIn("::notice ", summary)

                # `--limit 1` caps each notice section to 1.
                buf_lim = io.StringIO()
                with contextlib.redirect_stdout(buf_lim):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--limit", "1"])
                lim_ex_notices = [
                    ln for ln in buf_lim.getvalue().splitlines()
                    if ln.startswith("::notice ") and "title=Long unnamed example proof::" in ln
                ]
                self.assertEqual(len(lim_ex_notices), 1)

                # Working-tree mode (`--ref` omitted) ignores untracked test files.
                buf_wt = io.StringIO()
                with contextlib.redirect_stdout(buf_wt):
                    pl.main(["--base", c1])
                self.assertNotIn("Untracked.lean", buf_wt.getvalue())
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_inline_command_prefixes_and_multiline_or_nested_attributes(self) -> None:
        body70 = "  have h := True.intro\n" * 70 + "  exact trivial\n"
        source = (
            "module\n"
            "-- upstream: candidate\n\n"
            "namespace Demo\n"
            f"set_option maxHeartbeats 200000 in theorem t_inline_set_opt : True := by\n{body70}\n"
            f"attribute [local simp] Nat.add_zero in theorem t_inline_attr : True := by\n{body70}\n"
            "include h in theorem t_inline_include : True := by\n  exact trivial\n\n"
            "omit [DecidableEq α] in lemma t_inline_omit : True := by\n  exact trivial\n\n"
            "variable (x : Nat) in theorem t_inline_var : x = x := by\n  rfl\n\n"
            "unseal f in theorem t_inline_unseal : True := by\n  exact trivial\n\n"
            "#guard_msgs in theorem t_inline_guard : True := by\n  exact trivial\n\n"
            "set_option pp.all true in attribute [local simp] Nat.add_zero in "
            "open Classical in @[\n  simp,\n  ext] private theorem t_chained (a b : Unit) : a = b := by\n"
            "  cases a; cases b; rfl\n\n"
            f"@[simp,\n  ext] theorem t_ml_attr_same (a b : Unit) : a = b := by\n{body70}\n"
            "@[to_additive /-- doc line 1\n  doc line 2 -/]\n"
            "theorem t_to_add : True := by\n  exact trivial\n\n"
            "@[aesop safe [constructors]] theorem t_nested_attr : True := by\n  exact trivial\n\n"
            "@[fun_prop, aesop safe -30 apply (rule_sets := [PolyTime])]\n"
            "theorem t_nested_attr_nl : True := by\n  exact trivial\n\n"
            "set_option maxHeartbeats 200000 in\n"
            f"theorem t_two_line_set_opt : True := by\n{body70}\n"
            "@[simp]\ndef non_thm_attr : Nat := 1\n\n"
            "open Classical in def non_thm_open : Nat := 2\n\n"
            "attribute [local simp,\n  ext] Nat.add_zero\n\n"
            "theorem t_after_non_thm : True := by\n  exact trivial\n\n"
            "set_option maxHeartbeats 200000 in example : True := by\n  exact trivial\n\n"
            "attribute [local simp] Nat.add_zero in example : True := by\n  exact trivial\n\n"
            "#guard_msgs in example : True := by\n  exact trivial\n\n"
            "@[simp,\n  ext] example (a b : Unit) : a = b := by\n  cases a; cases b; rfl\n"
            "end Demo\n"
        )
        rows = pl.scan(source, "CslibFrontier/Crypto/Demo.lean")
        self.assertEqual(
            [(r["name"], r["body_lines"]) for r in rows],
            [
                ("t_inline_set_opt", 71),
                ("t_inline_attr", 71),
                ("t_inline_include", 1),
                ("t_inline_omit", 1),
                ("t_inline_var", 1),
                ("t_inline_unseal", 1),
                ("t_inline_guard", 1),
                ("t_chained", 1),
                ("t_ml_attr_same", 71),
                ("t_to_add", 1),
                ("t_nested_attr", 1),
                ("t_nested_attr_nl", 1),
                ("t_two_line_set_opt", 71),
                ("t_after_non_thm", 1),
            ],
        )
        by_name = {r["name"]: r for r in rows}
        lines = source.splitlines()
        self.assertIn("theorem t_two_line_set_opt", lines[by_name["t_two_line_set_opt"]["line"] - 1])
        # Direct `DECL.match(...)` compatibility on multi-line `@[...]` attribute headers.
        cmd = "@[fun_prop, aesop safe -30 apply (rule_sets := [PolyTime])]\ntheorem foo : True := trivial\n"
        matched = pl.DECL.match(cmd)
        self.assertIsNotNone(matched)
        self.assertEqual(matched[1], "theorem")
        self.assertEqual(matched[2], "foo")
        ex_rows = [r for r, _ in pl.scan_example_bodies(source, "CslibFrontier/Crypto/Demo.lean")]
        self.assertEqual([r["body_lines"] for r in ex_rows], [1, 1, 1, 1])

    def test_verbatim_copy_paste_of_long_proof_is_flagged(self) -> None:
        body65 = "\n".join(f"  have h{i} : {i} = {i} := rfl" for i in range(65)) + "\n  exact trivial\n"
        body66 = body65 + "  have extra : True := trivial\n"
        orig = f"theorem orig : True := by\n{body65}"
        orig_grown = f"theorem orig : True := by\n{body66}"
        copy_pasted = f"theorem copy_pasted : True := by\n{body65}"

        # Pasting verbatim copy below OR above `orig` flags `copy_pasted`.
        for after_text in (orig + "\n" + copy_pasted, copy_pasted + "\n" + orig):
            with self.subTest(order="below" if after_text.startswith("theorem orig") else "above"):
                self.assertEqual(
                    [(r["name"], r["body_lines"]) for r in pl.long_proofs({"T.lean": orig}, {"T.lean": after_text})],
                    [("copy_pasted", 66)],
                )

        # Growing `orig` by +1 line (<= LONG_GROWTH) while copy-pasting `orig`'s old body must not
        # double-count `orig`'s old body to excuse `copy_pasted`.
        self.assertEqual(
            [(r["name"], r["body_lines"]) for r in pl.long_proofs(
                {"A.lean": orig},
                {"A.lean": orig_grown + "\n" + copy_pasted},
            )],
            [("copy_pasted", 66)],
        )

        # Moving `orig` to another file AND pasting a duplicate above it flags the duplicate only.
        self.assertEqual(
            [r["name"] for r in pl.long_proofs({"A.lean": orig}, {"B.lean": copy_pasted + "\n" + orig})],
            ["copy_pasted"],
        )

        # Moving `f` + `g` with identical bodies while duplicating `f` into a third file (2 -> 3
        # copies) must flag the extra copy whether `g` is unchanged or edited (+1 line).
        f65 = f"theorem f : True := by\n{body65}"
        g65 = f"theorem g : True := by\n{body65}"
        g66 = f"theorem g : True := by\n{body66}"
        self.assertEqual(
            [(r["file"], r["name"]) for r in pl.long_proofs(
                {"A.lean": f65 + "\n" + g65},
                {"B.lean": f65, "C.lean": f65, "D.lean": g65},
            )],
            [("C.lean", "f")],
        )
        self.assertEqual(
            [(r["file"], r["name"]) for r in pl.long_proofs(
                {"A.lean": f65 + "\n" + g65},
                {"B.lean": f65, "C.lean": f65, "D.lean": g66},
            )],
            [("C.lean", "f")],
        )

        # Keeping `orig` unchanged and replacing a short theorem with `orig`'s 66L body flags `short`.
        short = "theorem short : True := by\n  exact trivial\n"
        self.assertEqual(
            [r["name"] for r in pl.long_proofs(
                {"T.lean": orig + "\n" + short},
                {"T.lean": orig + f"\ntheorem short : True := by\n{body65}"},
            )],
            ["short"],
        )

        # Pure rename is skipped; renaming into two copies flags the extra copy.
        renamed1 = f"theorem renamed1 : True := by\n{body65}"
        renamed2 = f"theorem renamed2 : True := by\n{body65}"
        self.assertEqual(pl.long_proofs({"T.lean": orig}, {"T.lean": renamed1}), [])
        self.assertEqual(
            [r["name"] for r in pl.long_proofs({"T.lean": orig}, {"T.lean": renamed1 + "\n" + renamed2})],
            ["renamed2"],
        )

        # Two pre-existing copies allow keeping both, while adding a 3rd flags the 3rd.
        orig2 = f"theorem orig2 : True := by\n{body65}"
        self.assertEqual(
            [r["name"] for r in pl.long_proofs(
                {"T.lean": orig + "\n" + orig2},
                {"T.lean": orig + "\n" + orig2 + "\n" + copy_pasted},
            )],
            ["copy_pasted"],
        )

        # Unnamed `example` copy-paste is also flagged (both unpaired 1->2 and paired edit+copy).
        ex65 = f"example : True := by\n{body65}"
        ex66 = f"example : True := by\n{body66}"
        ex1 = "example : True := by\n  exact trivial\n"
        self.assertEqual(len(pl.long_examples({"T.lean": ex65}, {"T.lean": ex65 + "\n" + ex65})), 1)
        self.assertEqual(
            [r["body_lines"] for r in pl.long_examples(
                {"T.lean": ex65 + "\n" + ex1},
                {"T.lean": ex66 + "\n" + ex65},
            )],
            [66],
        )

        # Semicolon-packed proof copy-paste is also flagged (59 raw lines, 6 packed `;` -> crosses >60).
        packed = "theorem p : True := by\n" + "  have h := trivial\n" * 53 + "  rw [h]; exact h\n" * 6
        packed_dup = packed.replace("theorem p ", "theorem p_copy ")
        self.assertEqual(
            [r["name"] for r in pl.semicolon_packed_proofs({"T.lean": packed}, {"T.lean": packed + "\n" + packed_dup})],
            ["p_copy"],
        )

    def test_signature_end_have_show_from_and_multiline_or_eq_typed_do_let(self) -> None:
        cases = (
            (
                "valid Lean 4 have with show ... from ... in type",
                "theorem t_have_show_from :\n"
                "    have h : show Prop from True := trivial\n"
                "    True := by\n"
                + "  have h1 : 1 = 1 := rfl\n" * 65
                + "  exact trivial\n",
                ("t_have_show_from", 3, 66),
            ),
            (
                "multiline let <- in do statement",
                "theorem t_do_ml : some 1 = do\n"
                "  let x : Nat\n"
                "    ← some 1\n"
                "  return x := by\n"
                + "  have h1 : 1 = 1 := rfl\n" * 70
                + "  rfl\n",
                ("t_do_ml", 4, 71),
            ),
            (
                "let with = inside subtype annotation before <-",
                "theorem t_do_eq : some 1 = do\n"
                "  let x : {k : Nat // k = 1} ← some ⟨1, rfl⟩\n"
                "  return x.1 := by\n"
                + "  have h1 : 1 = 1 := rfl\n" * 70
                + "  rfl\n",
                ("t_do_eq", 3, 71),
            ),
            (
                "multiline subtype-annotated let <- in do statement",
                "theorem t_do_ml_eq : some 1 = do\n"
                "  let x : {k : Nat // k = 1}\n"
                "    ← some ⟨1, rfl⟩\n"
                "  return x.1 := by\n"
                "  rfl\n",
                ("t_do_ml_eq", 4, 1),
            ),
            (
                "nested do let <- inside have type",
                "theorem t_nested_have_do :\n"
                "    have h : some 1 = do\n"
                "      let x ← some 1\n"
                "      return x := rfl\n"
                "    True := by\n"
                "  exact trivial\n",
                ("t_nested_have_do", 5, 1),
            ),
        )
        for label, src, expected in cases:
            with self.subTest(case=label):
                rows = pl.scan(src, "CslibFrontier/T.lean")
                self.assertEqual(
                    [(r["name"], r["statement_lines"], r["body_lines"]) for r in rows],
                    [expected],
                )

    def test_multiline_terminal_simp_continuations(self) -> None:
        cases = (
            ("multiline simp only then at h; omega",
             "  simp only [Nat.add_zero]\n    at h; omega\n", 0),
            ("multiline simp list then at h turnstile; nlinarith",
             "  simp only [a,\n    b]\n    at h ⊢; nlinarith\n", 0),
            ("multiline simp at wrapping location list",
             "  simp only [a] at h1\n    h2 ⊢; omega\n", 0),
            ("multiline simp only then bracket list",
             "  simp only\n    [a, b]; omega\n", 0),
            ("multiline simp disch then only list",
             "  simp (disch := omega)\n    only [a]; omega\n", 0),
            ("multiline simp then line-leading ; closer",
             "  simp only [a]\n    ; omega\n", 0),
            # Negative controls: separate tactics after `simp` must still count!
            ("separate rw line after simp",
             "  simp only [a]\n  rw [b]; omega\n", 1),
            ("parenthesized tactic block after simp (live repo pattern)",
             "  simp only [a, b]\n    (cases bs[j] <;> simp); omega\n", 1),
            ("separate rw at same column after simp at",
             "  simp only [a] at h1\n  rw [b]; omega\n", 1),
            ("separate rw indented after simp at",
             "  simp only [a] at h1\n    rw [b]; omega\n", 1),
            ("multiline simp at with non-terminal chain",
             "  simp only [a]\n    at h; norm_num; omega\n", 2),
            ("multiline simp at with non-closer tactic",
             "  simp only [a]\n    at h; rw [b]\n", 1),
        )
        for label, body, expected in cases:
            with self.subTest(case=label):
                self.assertEqual(pl.count_packed_semicolons(body), expected)

    def test_signature_end_pattern_matching_let_and_have(self) -> None:
        cases = (
            (
                "multiline let equation clauses (ByzantineQuorum.lean:147 pattern)",
                "theorem fin4_unauthenticated_read_fails_threshold :\n"
                "    let resp : Fin 4 → Nat\n"
                "      | 0 => 0\n"
                "      | 1 => 99\n"
                "      | 2 => 42\n"
                "      | 3 => 42\n"
                "    resp 2 = 42 ∧ resp 3 = 42 := by\n"
                "  decide\n",
                ("fin4_unauthenticated_read_fails_threshold", 7, 1),
            ),
            (
                "consecutive inline-multi-arm and multiline let clauses (ConcurrentObjects.lean pattern)",
                "theorem treiber_witness :\n"
                "    let s₀ : Nat := 0\n"
                "    let states : Nat → Nat\n"
                "      | 0 => s₀ | 1 => 1 | 2 => 2 | _ => 3\n"
                "    let labels : Nat → Bool\n"
                "      | 0 => true\n"
                "      | _ => false\n"
                "    states 0 = 0 ∧ labels 0 = true := by\n"
                "  intro s₀ states labels\n"
                "  decide\n",
                ("treiber_witness", 8, 2),
            ),
            (
                "multiline multi-argument pattern let (UCDynamicMultiSession.lean pattern)",
                "theorem dyn_witness :\n"
                "    let oracle : Sum Nat Bool → Unit → Nat\n"
                "      | .inl k, () => k\n"
                "      | .inr true, () => 1\n"
                "      | .inr false, () => 0\n"
                "    oracle (.inl 3) () = 3 := by\n"
                "  intro oracle\n"
                "  rfl\n",
                ("dyn_witness", 6, 2),
            ),
            (
                "consecutive inline single-line let clauses (FregeCounting.lean pattern)",
                "theorem inline_lets :\n"
                "    let σ₁ : Fin 2 → Bool | 0 => true | 1 => false\n"
                "    let σ₂ : Fin 2 → Bool | 0 => true | 1 => true\n"
                "    σ₁ 0 = σ₂ 0 := by\n"
                "  rfl\n",
                ("inline_lets", 4, 1),
            ),
            (
                "inline let clause with wrapped continuation line before theorem equations",
                "theorem inline_then_wrapped :\n"
                "    let f : Nat → Nat | 0 => 0\n"
                "      | _ => 1\n"
                "    ∀ n, f n ≤ 1\n"
                "  | 0 => Nat.zero_le 1\n"
                "  | _ => Nat.le_refl 1\n",
                ("inline_then_wrapped", 5, 2),
            ),
            (
                "pattern-matching have, letI, and haveI with or-patterns",
                "theorem have_and_inst_clauses :\n"
                "    have h : ∀ n : Nat, n = n\n"
                "      | 0 | 1 => rfl\n"
                "      | _ => rfl\n"
                "    letI f : Nat → Nat\n"
                "      | 0 => 0\n"
                "      | n + 1 => n\n"
                "    haveI g : ∀ n : Nat, f n ≤ n\n"
                "      | 0 => Nat.le_refl 0\n"
                "      | _ => Nat.le_succ _\n"
                "    f 0 = 0 := by\n"
                "  rfl\n",
                ("have_and_inst_clauses", 11, 1),
            ),
            (
                "nested match inside let clause arm and let clause inside match arm",
                "theorem nested_let_and_match (b : Bool) :\n"
                "    let f : Nat → Bool\n"
                "      | 0 => match b with\n"
                "        | true =>\n"
                "          let g : Nat → Bool\n"
                "            | 0 => true\n"
                "            | _ => false\n"
                "          g 0\n"
                "        | false => false\n"
                "      | _ =>\n"
                "        let y := false\n"
                "        y\n"
                "    f 0 = b := by\n"
                "  cases b <;> rfl\n",
                ("nested_let_and_match", 13, 1),
            ),
            (
                "match inside pending let type closed by dedented let clause or :=",
                "theorem match_in_let_type (o : Option Nat) :\n"
                "    let x : match o with\n"
                "      | some _ => Nat\n"
                "      | none => Nat := 0\n"
                "    let f : Nat → match o with\n"
                "        | some _ => Nat\n"
                "        | none => Nat\n"
                "      | 0 => x\n"
                "      | _ => 1\n"
                "    f 0 = 0 := by\n"
                "  cases o <;> rfl\n",
                ("match_in_let_type", 10, 1),
            ),
            (
                "let clause followed by theorem equation clauses",
                "theorem let_clauses_then_thm_clauses :\n"
                "    let f : Nat → Nat\n"
                "      | 0 => 0\n"
                "      | n + 1 => n\n"
                "    ∀ n, f n ≤ n\n"
                "  | 0 => Nat.le_refl 0\n"
                "  | n + 1 => Nat.le_succ n\n",
                ("let_clauses_then_thm_clauses", 6, 2),
            ),
            (
                "negative control: abs |x|, ||, <|, and unparenthesized fun inside pending have/let",
                "theorem abs_and_ops_in_pending_binders (x : Int) (a b : Bool) (o : Option Nat) :\n"
                "    have h1 : |x| = |x| := rfl\n"
                "    have h2 : |x| = id fun y => y := rfl\n"
                "    have h3 : |x| = 0 ∧ match o with | some _ => True | none => False := by trivial\n"
                "    have h4 : (a || b) = (a || b) := rfl\n"
                "    let c : Bool := id <| a || b\n"
                "    c = (a || b) := by\n"
                "  rfl\n",
                ("abs_and_ops_in_pending_binders", 7, 1),
            ),
            (
                "negative control: do-notation let <- | fallback containing match",
                "theorem do_let_fallback (b : Bool) : some 0 = do\n"
                "    let some x ← some (some 0)\n"
                "      | match b with\n"
                "        | true => return 0\n"
                "        | false => return 0\n"
                "    return x := by\n"
                "  cases b <;> rfl\n",
                ("do_let_fallback", 6, 1),
            ),
        )
        for label, src, expected in cases:
            with self.subTest(case=label):
                rows = pl.scan(src, "CslibFrontier/T.lean")
                self.assertEqual(
                    [(r["name"], r["statement_lines"], r["body_lines"]) for r in rows],
                    [expected],
                )

        # Inline `let ... |` inside unnamed `example` (FregeCounting.lean pattern).
        ex_src = (
            "example :\n"
            "    let σ : Fin 3 → Bool | 0 => true | 1 => false | 2 => true\n"
            "    σ 0 = true := by\n"
            "  rfl\n"
        )
        ex_rows = [r for r, _ in pl.scan_example_bodies(ex_src, "CslibFrontierTests/T.lean")]
        self.assertEqual([(r["statement_lines"], r["body_lines"]) for r in ex_rows], [(3, 1)])

        # Ambiguous non-spaced `|x| =>` starting a theorem line is still rejected.
        with self.assertRaisesRegex(ValueError, "Ambiguous `\\|` starting a statement line"):
            pl.scan("theorem ambig (x : Int) : Eq\n  |x| => rfl\n", "CslibFrontier/T.lean")

    def test_adversarial_linear_time_inputs(self) -> None:
        import time

        cases = (
            ("4000x @[simp] + def", lambda: pl.scan("@[simp]\n" * 4000 + "def f := 1\n", "T.lean"), []),
            ("4000x unclosed @[", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("@[\n" * 4000 + "]\ntheorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("2000x balanced nested open (\\n", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("open (\n" * 2000 + ")\n" * 2000 + "theorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("2000x balanced nested open (\\n + same-line )", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("open (\n" * 2000 + ")" * 2000 + "\ntheorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("2000x balanced nested attribute [\\n", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("attribute [\n" * 2000 + "]\n" * 2000 + "theorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("1000x chained open in + theorem", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("open A in " * 1000 + "theorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("1600x newline open in + theorem", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("open A in\n" * 1600 + "theorem t : True := trivial\n", "T.lean")], [("t", 1)]),
            ("1000x chained set_option in + def", lambda: pl.scan("set_option a b in " * 1000 + "def f := 1\n", "T.lean"), []),
            ("4000x flat simp + ; omega", lambda: pl.count_packed_semicolons("  " + "simp " * 4000 + "; omega\n"), 0),
            ("2000x nested simp (", lambda: pl.count_packed_semicolons("  simp (" * 2000 + ")" * 2000 + "; omega\n"), 0),
            ("4000x single-line let | clauses", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t : let f : Nat → Nat " + "| 0 => 0 " * 4000 + "\n  f 0 = 0 := by\n  rfl\n", "T.lean")], [("t", 1)]),
            ("4000x multiline let | clauses", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t :\n  let f : Nat → Nat\n" + "    | 0 => 0\n" * 4000 + "  f 0 = 0 := by\n  rfl\n", "T.lean")], [("t", 1)]),
            ("2000x consecutive inline let |", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t :\n" + "  let f : Nat → Nat | 0 => 0 | _ => 1\n" * 2000 + "  True := by\n  trivial\n", "T.lean")], [("t", 1)]),
            ("2000x nested parens let | pattern", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t :\n  let f : Nat → Nat\n    | " + "(" * 2000 + "0" + ")" * 2000 + " => 0\n  f 0 = 0 := by\n  rfl\n", "T.lean")], [("t", 1)]),
            ("4000x have with |x| before :=", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t (x : Int) :\n  have h : " + "|x| + " * 4000 + "0 = 0 := by trivial\n  True := by\n  trivial\n", "T.lean")], [("t", 1)]),
            ("2000x deep match + stray bind/with", lambda: [(r["name"], r["body_lines"]) for r in pl.scan("theorem t : " + "match 0 with | 0 => " * 2000 + "0" + " ←" * 2000 + " with" * 2000 + " := by\n  rfl\n", "T.lean")], [("t", 1)]),
        )
        for label, fn, expected in cases:
            with self.subTest(case=label):
                t0 = time.perf_counter()
                result = fn()
                elapsed = time.perf_counter() - t0
                self.assertEqual(result, expected)
                self.assertLess(elapsed, 0.5, f"{label} took {elapsed:.3f}s")

    def test_single_use_private_splits_positive_and_negative_controls(self) -> None:
        def mk_decl(header: str, n_lines: int, tail: str = "  exact trivial\n") -> str:
            body = "  have h := trivial\n" * (n_lines - 1) + tail
            return f"{header} : True := by\n{body}\n"

        # 1. Exact PR #12771 FinishLeaf.lean pattern: 18L + 36L + 46L = 100L combined.
        finish_leaf = (
            mk_decl("private theorem finishLeaf_realize_pre", 18)
            + mk_decl("private theorem realizesBounded_finishLeafPrefix", 36)
            + mk_decl(
                "theorem realizesBounded_finishLeafInsertLayout",
                46,
                "  have _ := realizesBounded_finishLeafPrefix; exact finishLeaf_realize_pre\n",
            )
        )
        # 2. Depth-3 chain: step1 (20L) -> step2 (25L) -> main_chain (30L) = 75L combined at root.
        chain3 = (
            mk_decl("private lemma step1", 20)
            + mk_decl("open Classical in private theorem step2", 25, "  exact step1\n")
            + mk_decl("public theorem main_chain", 30, "  exact step2\n")
        )
        # 3. Dotted private helper name `Ns.helper` (35L) -> `caller_dotted` (30L) = 65L.
        dotted = (
            mk_decl("private theorem Ns.dot_helper", 35)
            + mk_decl("theorem caller_dotted", 30, "  exact Ns.dot_helper\n")
        )
        # 4. Negative controls (NONE of these may be flagged!):
        negatives = (
            # Multi-caller helper (2 callers): MUST NOT be flagged.
            mk_decl("private theorem shared_two_callers", 30)
            + mk_decl("theorem caller_a", 45, "  exact shared_two_callers\n")
            + mk_decl("theorem caller_b", 45, "  exact shared_two_callers\n")
            # 2-call helper inside ONE caller (#12746 pattern: total_refs == 2): MUST NOT be flagged.
            + mk_decl("private theorem called_twice_in_one", 30)
            + mk_decl(
                "theorem single_caller_twice",
                45,
                "  have _ := called_twice_in_one\n  exact called_twice_in_one\n",
            )[:-1]
            + "\n"
            # Attributed private helper (@[simp]): MUST NOT be flagged.
            + mk_decl("@[simp] private theorem simp_helper", 30)
            + mk_decl("theorem uses_simp_helper", 45, "  exact simp_helper\n")
            # Tiny single-use private helper (< 15L): MUST NOT be flagged.
            + mk_decl("private theorem tiny_helper", 14)
            + mk_decl("theorem uses_tiny_helper", 55, "  exact tiny_helper\n")
            # Referenced in a `def` (not a theorem body): MUST NOT be flagged.
            + mk_decl("private theorem def_helper", 30)
            + "def uses_def_helper : True := def_helper\n\n"
            # Referenced in a theorem's statement (not proof body): MUST NOT be flagged.
            + mk_decl("private theorem stmt_helper", 30)
            + "theorem uses_stmt_helper (_h : stmt_helper = trivial) : True := by\n"
            + "  have h := trivial\n" * 44
            + "  exact trivial\n\n"
            # Combined length exactly 60 (35 + 25 = 60 <= 60): MUST NOT be flagged.
            + mk_decl("private theorem at_60_helper", 25)
            + mk_decl("theorem at_60_root", 35, "  exact at_60_helper\n")
            # Non-private declaration whose name starts with `private_`: MUST NOT be treated as private.
            + mk_decl("theorem private_named_pub", 30)
            + mk_decl("theorem calls_private_named", 45, "  exact private_named_pub\n")
            # Two same-short-name private helpers in different namespaces: conservative (not flagged).
            + "namespace A\n"
            + mk_decl("private theorem dup_aux", 30)
            + mk_decl("theorem root_a", 45, "  exact dup_aux\n")
            + "end A\nnamespace B\n"
            + mk_decl("private theorem dup_aux", 30)
            + mk_decl("theorem root_b", 45, "  exact dup_aux\n")
            + "end B\n"
        )

        # 5. Diff-scoping & old_combined regression tests:
        old = {
            "CslibFrontier/Diff.lean": (
                # Split existing 90L proof into 50L + new 40L single-use private helper -> FLAGGED.
                mk_decl("theorem split_existing", 90)
                # Shrink refactoring (NewmanRational/BuildHelpers regression): 70L + 36L (106L) -> 59L + 37L (96L) -> NOT flagged.
                + mk_decl("private theorem shrink_helper", 36)
                + mk_decl("theorem shrink_root", 70, "  exact shrink_helper\n")
                # Existing chain newly crossing >100: 45L + 45L (90L) -> 45L + 58L (103L) -> FLAGGED.
                + mk_decl("private theorem grow_cross_helper", 45)
                + mk_decl("theorem grow_cross_root", 45, "  exact grow_cross_helper\n")
                # Existing chain growing > LONG_GROWTH (10): 50L + 20L (70L) -> 50L + 35L (85L) -> FLAGGED.
                + mk_decl("private theorem grow_jump_helper", 20)
                + mk_decl("theorem grow_jump_root", 50, "  exact grow_jump_helper\n")
                # Untouched existing chain: 45L + 30L (75L) -> NOT flagged.
                + mk_decl("private theorem unchanged_helper", 30)
                + mk_decl("theorem unchanged_root", 45, "  exact unchanged_helper\n")
            ),
        }
        new = {
            "CslibFrontier/FinishLeaf.lean": finish_leaf,
            "CslibFrontier/Chain3.lean": chain3 + dotted,
            "CslibFrontier/Neg.lean": negatives,
            "CslibFrontier/Diff.lean": (
                mk_decl("private theorem split_existing_aux", 40)
                + mk_decl("theorem split_existing", 50, "  exact split_existing_aux\n")
                + mk_decl("private theorem shrink_helper", 37)
                + mk_decl("theorem shrink_root", 59, "  exact shrink_helper\n")
                + mk_decl("private theorem grow_cross_helper", 58)
                + mk_decl("theorem grow_cross_root", 45, "  exact grow_cross_helper\n")
                + mk_decl("private theorem grow_jump_helper", 35)
                + mk_decl("theorem grow_jump_root", 50, "  exact grow_jump_helper\n")
                + mk_decl("private theorem unchanged_helper", 30)
                + mk_decl("theorem unchanged_root", 45, "  exact unchanged_helper\n")
            ),
        }

        splits = pl.single_use_private_splits(old, new)
        self.assertEqual(
            [
                (
                    r["name"],
                    r["body_lines"],
                    r["combined_lines"],
                    r["crossed_thresholds"],
                    [(h["name"], h["body_lines"]) for h in r["helpers"]],
                )
                for r in splits
            ],
            [
                ("grow_cross_root", 45, 103, (60, 100), [("grow_cross_helper", 58)]),
                (
                    "realizesBounded_finishLeafInsertLayout",
                    46,
                    100,
                    (60,),
                    [("realizesBounded_finishLeafPrefix", 36), ("finishLeaf_realize_pre", 18)],
                ),
                ("split_existing", 50, 90, (60,), [("split_existing_aux", 40)]),
                ("grow_jump_root", 50, 85, (60,), [("grow_jump_helper", 35)]),
                ("main_chain", 30, 75, (60,), [("step2", 25), ("step1", 20)]),
                ("caller_dotted", 30, 65, (60,), [("Ns.dot_helper", 35)]),
            ],
        )
        # `long_proofs()` remains unaffected (physical body_lines > 60 only, preserving queue_pr.py).
        self.assertEqual(pl.long_proofs(old, new), [])

    def test_single_use_private_splits_moved_file_with_small_helper_edit_has_no_false_positive(self) -> None:
        def mk_decl(header: str, n_lines: int, tail: str = "  exact trivial\n") -> str:
            body = "  have h := trivial\n" * (n_lines - 1) + tail
            return f"{header} : True := by\n{body}\n"

        # Exact reproducer: moving A.lean -> B.lean with a +1L tweak to helper `mh`
        # (40+30=70 -> 41+30=71) must NOT falsely treat verbatim-moved `mroot` as old_len=0.
        old_moved = {
            "CslibFrontier/A.lean": (
                mk_decl("private theorem mh", 40)
                + mk_decl("theorem mroot", 30, "  exact mh\n")
            )
        }
        new_moved_small = {
            "CslibFrontier/B.lean": (
                mk_decl("private theorem mh", 41)
                + mk_decl("theorem mroot", 30, "  exact mh\n")
            )
        }
        self.assertEqual(pl.single_use_private_splits(old_moved, new_moved_small), [])

        # Positive control: moving A.lean -> B.lean while growing `mh` by > LONG_GROWTH (+15L) IS flagged.
        new_moved_large = {
            "CslibFrontier/B.lean": (
                mk_decl("private theorem mh", 55)
                + mk_decl("theorem mroot", 30, "  exact mh\n")
            )
        }
        large_splits = pl.single_use_private_splits(old_moved, new_moved_large)
        self.assertEqual(
            [(r["name"], r["body_lines"], r["combined_lines"]) for r in large_splits],
            [("mroot", 30, 85)],
        )

        # Positive control: a brand-new root (30L) adopting an existing +1L helper (35L -> 36L) IS flagged
        # because old_root = 0 so old_combined = 35 <= 60 < 66.
        old_brand_new_root = {
            "CslibFrontier/A.lean": mk_decl("private theorem mh", 35),
        }
        new_brand_new_root = {
            "CslibFrontier/B.lean": (
                mk_decl("private theorem mh", 36)
                + mk_decl("theorem fresh_root", 30, "  exact mh\n")
            )
        }
        fresh_splits = pl.single_use_private_splits(old_brand_new_root, new_brand_new_root)
        self.assertEqual(
            [(r["name"], r["body_lines"], r["combined_lines"]) for r in fresh_splits],
            [("fresh_root", 30, 66)],
        )

    def test_report_changes_emits_single_use_split_advisory_and_exits_zero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.invalid",
            }
            subprocess.check_call(["git", "init", "-q", "-b", "main"], cwd=repo, env=env)
            target = repo / "CslibFrontier" / "Split.lean"
            target.parent.mkdir(parents=True)
            target.write_text("theorem init_thm : True := trivial\n", encoding="utf-8")
            subprocess.check_call(["git", "add", "."], cwd=repo, env=env)
            subprocess.check_call(["git", "commit", "-qm", "base"], cwd=repo, env=env)
            base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()

            target.write_text(
                "private theorem h_pre : True := by\n"
                + "  have h := trivial\n" * 17
                + "  exact trivial\n\n"
                + "private theorem h_mid : True := by\n"
                + "  have h := trivial\n" * 35
                + "  exact trivial\n\n"
                + "theorem main_split : True := by\n"
                + "  have h := trivial\n" * 44
                + "  have _ := h_mid\n"
                + "  exact h_pre\n",
                encoding="utf-8",
            )
            summary = repo / "summary.md"
            out = io.StringIO()
            with mock.patch.object(pl, "ROOT", repo), \
                 mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                 contextlib.redirect_stdout(out):
                pl.main(["--base", base, "--github"])
            stdout = out.getvalue()
            self.assertIn("### Single-use private proof-split notice (advisory)", stdout)
            self.assertIn("100 combined with 2 single-use `private` helpers", stdout)
            self.assertIn("`h_mid` 36L, `h_pre` 18L", stdout)
            self.assertIn("::notice file=CslibFrontier/Split.lean,line=", stdout)
            self.assertIn("title=Single-use private proof split::", stdout)
            self.assertNotIn("::error", stdout)
            self.assertIn("Single-use private proof-split notice (advisory)", summary.read_text(encoding="utf-8"))

    def test_single_use_private_chains_linear_scaling_and_deep_chain(self) -> None:
        import time

        # 400-deep chain exercises O(k) memoized root resolution without quadratic blowup.
        parts = ["private theorem c0 : True := by\n  exact trivial\n"]
        for i in range(1, 400):
            parts.append(f"private theorem c{i} : True := by\n  exact c{i - 1}\n")
        parts.append("theorem root_deep : True := by\n  exact c399\n")
        deep_src = "\n".join(parts)

        t0 = time.perf_counter()
        chains = pl.scan_single_use_private_chains(deep_src, "CslibFrontier/Deep.lean", min_helper_lines=1)
        elapsed = time.perf_counter() - t0
        self.assertEqual(len(chains), 1)
        self.assertEqual(chains[0]["name"], "root_deep")
        self.assertEqual(chains[0]["combined_lines"], 401)
        self.assertLess(elapsed, 0.5, f"deep chain took {elapsed:.3f}s")

        # Repeated unclosed guillemets in unmasked syntax stay strictly linear.
        guillemet_src = (
            "private theorem p : True := by\n"
            + "  have h := trivial\n" * 20
            + "  exact trivial\n"
            + "theorem r : True := by\n"
            + "  have _ := " + "«" * 16384 + "\n"
            + "  exact p\n"
        )
        t0 = time.perf_counter()
        g_chains = pl.scan_single_use_private_chains(guillemet_src, "CslibFrontier/G.lean")
        self.assertEqual(len(g_chains), 1)
        self.assertLess(time.perf_counter() - t0, 0.5)


if __name__ == "__main__":
    unittest.main()
