# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for Living Textbook & Standards Editions (`tools/viz/editions.py`)."""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

VIZ_DIR = Path(__file__).resolve().parent
REPO_ROOT = VIZ_DIR.parents[1]
if str(VIZ_DIR) not in sys.path:
    sys.path.insert(0, str(VIZ_DIR))

import audits  # noqa: E402
import editions  # noqa: E402
import repo_meta as rm  # noqa: E402
import site_data as sd  # noqa: E402
import standards  # noqa: E402


class EditionsHelperTests(unittest.TestCase):
    def test_counterexample_index_endpoint_selection_and_module_comment_header(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Crypto/KEM/FO").mkdir(parents=True)
            (repo / "CslibFrontier/Util").mkdir(parents=True)
            (repo / "CslibFrontier/Languages").mkdir(parents=True)

            # Utility module imported by necessity file across subsystems (must NOT be linked).
            (repo / "CslibFrontier/Util/Nat.lean").write_text(
                "namespace Cslib.Util\ntheorem nat_helper : True := trivial\nend Cslib.Util\n",
                encoding="utf-8",
            )
            # Target module directly imported by sibling SpreadNecessity.lean.
            (repo / "CslibFrontier/Crypto/KEM/FO/Transform.lean").write_text(
                "namespace Cslib.Crypto.FO\n"
                "/-- FO security theorem. -/\n"
                "theorem fo_indcca (n : Nat) : n = n := rfl\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Unimported sibling in same directory (must NOT be linked).
            (repo / "CslibFrontier/Crypto/KEM/FO/Unrelated.lean").write_text(
                "namespace Cslib.Crypto.FO\n"
                "theorem fo_unrelated : True := trivial\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Dedicated sibling necessity module with `module -- shake: keep-all` header and
            # helper lemmas above the headline endpoint theorem (no `necessity` in leaf names).
            (repo / "CslibFrontier/Crypto/KEM/FO/SpreadNecessity.lean").write_text(
                "module -- shake: keep-all\n"
                "public import CslibFrontier.Crypto.KEM.FO.Transform\n"
                "import CslibFrontier.Util.Nat\n"
                "namespace Cslib.Crypto.FO\n"
                "theorem helper_a : True := trivial\n"
                "theorem helper_b : True := trivial\n"
                "theorem helper_c : True := trivial\n"
                "theorem fo_probe_decaps_attack : True := trivial\n"
                "end Cslib.Crypto.FO\n",
                encoding="utf-8",
            )
            # Same-module counterexample theorem.
            (repo / "CslibFrontier/Languages/Regularity.lean").write_text(
                "namespace Cslib.Language\n"
                "theorem pumping_lemma : True := trivial\n"
                "theorem pumping_converse_counterexample : True := trivial\n"
                "end Cslib.Language\n",
                encoding="utf-8",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            ce = editions.counterexample_index(repo, lib)

            # Transform gets SpreadNecessity via `module -- shake: keep-all` + direct sibling import,
            # preferring the bottom endpoint theorem over top-of-file helper_a.
            self.assertIn("Crypto.KEM.FO.Transform", ce)
            self.assertEqual(
                ce["Crypto.KEM.FO.Transform"][0][:2],
                ["Cslib.Crypto.FO.fo_probe_decaps_attack", "Crypto.KEM.FO.SpreadNecessity"],
            )
            self.assertNotIn(
                "Cslib.Crypto.FO.helper_a",
                [entry[0] for entry in ce["Crypto.KEM.FO.Transform"]],
            )
            # Utility across subsystems and unimported sibling are NOT linked.
            self.assertNotIn("Util.Nat", ce)
            self.assertNotIn("Crypto.KEM.FO.Unrelated", ce)
            # Same-module counterexample theorem is indexed on Languages.Regularity.
            self.assertIn("Languages.Regularity", ce)
            self.assertEqual(
                ce["Languages.Regularity"][0][:2],
                ["Cslib.Language.pumping_converse_counterexample", "Languages.Regularity"],
            )
            # Excluding the counterexample's own name filters it out cleanly.
            self.assertEqual(
                editions.counterexamples_for_modules(
                    ce,
                    ["Languages.Regularity"],
                    exclude_names=["pumping_converse_counterexample"],
                ),
                [],
            )

    def test_textbook_row_counterexamples_declaration_precision(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/GameTheory/Reputation").mkdir(parents=True)
            (repo / "CslibFrontier/Crypto/Computational/OneWay").mkdir(parents=True)

            # Multi-topic module: PageRank + MaxFlow + MaxFlow counterexample.
            (repo / "CslibFrontier/GameTheory/Reputation/Sybilproof.lean").write_text(
                "namespace Cslib.Rep\n"
                "def pageRank (n : Nat) : Nat := n\n"
                "def maxFlowRep (n : Nat) : Nat := n\n"
                "theorem maxFlowRep_maxFlowCounterexample : maxFlowRep 0 = 0 := rfl\n"
                "end Cslib.Rep\n",
                encoding="utf-8",
            )
            # Foundational OneWay module + sibling IterateCounterexample.
            (repo / "CslibFrontier/Crypto/Computational/OneWay.lean").write_text(
                "namespace Cslib.Crypto\n"
                "def OneWay (f : Nat → Nat) : Prop := True\n"
                "theorem iterate_ceil_rpow (f : Nat → Nat) : OneWay f := trivial\n"
                "theorem exists_lengthPreserving (f : Nat → Nat) : OneWay f := trivial\n"
                "end Cslib.Crypto\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/Computational/OneWay/IterateCounterexample.lean").write_text(
                "import CslibFrontier.Crypto.Computational.OneWay\n"
                "namespace Cslib.Crypto\n"
                "theorem helper_collapse : True := trivial\n"
                "theorem exists_oneWay_not_oneWay_iterate_ceil_rpow : ∃ f, OneWay f := ⟨id, trivial⟩\n"
                "end Cslib.Crypto\n",
                encoding="utf-8",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            ce_idx = editions.counterexample_index(repo, lib)

            rows_meta = [
                ("nrtv:27.2", "Theorem", {"pageRank"},
                 [("GameTheory.Reputation.Sybilproof", "Cslib.Rep.pageRank")]),
                ("nrtv:27.8", "Theorem", {"maxFlowRep"},
                 [("GameTheory.Reputation.Sybilproof", "Cslib.Rep.maxFlowRep")]),
                ("ab:10.1", "Definition", {"OneWay"},
                 [("Crypto.Computational.OneWay", "Cslib.Crypto.OneWay")]),
                ("ab:Ex.10.3", "Exercise", {"iterate_ceil_rpow"},
                 [("Crypto.Computational.OneWay", "Cslib.Crypto.iterate_ceil_rpow")]),
                ("goldreich:Ex.7.1", "Exercise", {"exists_lengthPreserving"},
                 [("Crypto.Computational.OneWay", "Cslib.Crypto.exists_lengthPreserving")]),
            ]
            row_ces = editions.textbook_row_counterexamples(repo, lib, ce_idx, rows_meta)
            # Only the exact matching theorem/exercise rows receive counterexamples.
            self.assertIn("nrtv:27.8", row_ces)
            self.assertEqual(
                row_ces["nrtv:27.8"][0][0],
                "Cslib.Rep.maxFlowRep_maxFlowCounterexample",
            )
            self.assertIn("ab:Ex.10.3", row_ces)
            self.assertEqual(
                row_ces["ab:Ex.10.3"][0][0],
                "Cslib.Crypto.exists_oneWay_not_oneWay_iterate_ceil_rpow",
            )
            # Zero false positives on PageRank, OneWay Definition, and unrelated exercise.
            self.assertNotIn("nrtv:27.2", row_ces)
            self.assertNotIn("ab:10.1", row_ces)
            self.assertNotIn("goldreich:Ex.7.1", row_ces)

    def test_extract_decl_sigs_inline_attrs_eq_compiler_and_match_types(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Algorithms/Graph").mkdir(parents=True)
            (repo / "CslibFrontier/Algorithms/Graph/BFS.lean").write_text(
                "namespace Cslib.Graph\n"
                "/-- BFS computes shortest-path distances. -/\n"
                "theorem bfs_shortest (n : Nat) : n = n := by\n"
                "  rfl\n"
                "\n"
                "/-- Inline simp attribute on theorem header. -/\n"
                "@[simp, scoped grind =] theorem mlkem_len (n : Nat) :\n"
                "    n + 0 = n := by\n"
                "  rfl\n"
                "\n"
                "/-- **`AvgP`**: distributional class. -/\n"
                "@[expose] def AvgP : Nat := 0\n"
                "\n"
                "/-- **`HeurP`**: next multi-line\n"
                "docstring that must NOT bleed into AvgP. -/\n"
                "@[expose] def HeurP : Nat := 1\n"
                "\n"
                "/-- Equation-compiler recursive definition. -/\n"
                "@[expose] def i2osp : Nat → Nat → Option (List Nat)\n"
                "  | 0, n => if n = 0 then some [] else none\n"
                "  | k + 1, n => i2osp k n\n"
                "\n"
                "/-- Theorem whose return type contains `match ... with`. -/\n"
                "theorem twoPhase_spec (b : Bool) :\n"
                "    match b with\n"
                "    | true => 0 = 0\n"
                "    | false => 1 = 1 := by\n"
                "  cases b <;> rfl\n"
                "\n"
                "/-- Continuation line starting with absolute-value bar. -/\n"
                "theorem abs_bound (x : Nat) :\n"
                "    |x| = |x| := by\n"
                "  rfl\n"
                "\n"
                "/-- Continuation line starting with `|...|` proved by equation-compiler arms. -/\n"
                "theorem abs_eq_arm_bound :\n"
                "    ∀ n : Nat,\n"
                "    |n| ≤ n\n"
                "  | 0 => Nat.le_refl 0\n"
                "  | k + 1 => Nat.le_refl (k + 1)\n"
                "\n"
                "/-- Continuation line starting with spaced `| x |` proved by equation-compiler arms. -/\n"
                "theorem abs_spaced_eq_arm :\n"
                "    ∀ n : Nat,\n"
                "    | n | ≤ n\n"
                "  | 0 => Nat.le_refl 0\n"
                "  | k + 1 => Nat.le_refl (k + 1)\n"
                "\n"
                '/-- Multi-line docstring with an English "wrapped\n'
                'quotation" ending on the closing line before -/\n'
                "theorem quote_doc_theorem (n : Nat) : n = n := rfl\n"
                "\n"
                "/-- Single-line or-pattern equation-compiler arms. -/\n"
                "def or_pat_def : Nat → Nat\n"
                "  | 0 | 1 | 2 => 0\n"
                "  | k + 1 => k\n"
                "\n"
                "/-- Multi-line or-pattern equation-compiler arms. -/\n"
                "def multiline_or_pat_def : Nat → Nat\n"
                "  | 0 | 1\n"
                "  | 2 | 3 => 0\n"
                "  | k + 1 => k\n"
                "end Cslib.Graph\n",
                encoding="utf-8",
            )
            lib = rm.LibraryIndex(repo, ["CslibFrontier/Algorithms/Graph/BFS.lean"])
            mod = "CslibFrontier.Algorithms.Graph.BFS"
            pairs = [
                (mod, "Cslib.Graph.bfs_shortest"),
                (mod, "Cslib.Graph.mlkem_len"),
                (mod, "Cslib.Graph.AvgP"),
                (mod, "Cslib.Graph.HeurP"),
                (mod, "Cslib.Graph.i2osp"),
                (mod, "Cslib.Graph.twoPhase_spec"),
                (mod, "Cslib.Graph.abs_bound"),
                (mod, "Cslib.Graph.abs_eq_arm_bound"),
                (mod, "Cslib.Graph.abs_spaced_eq_arm"),
                (mod, "Cslib.Graph.quote_doc_theorem"),
                (mod, "Cslib.Graph.or_pat_def"),
                (mod, "Cslib.Graph.multiline_or_pat_def"),
            ]
            sigs = editions.extract_decl_sigs(
                repo, lib, pairs, max_sig_chars=300, include_doc=True,
            )

            # Standard theorem
            line, sig, doc = sigs[f"{mod}:Cslib.Graph.bfs_shortest"]
            self.assertEqual(line, 3)
            self.assertIn("theorem bfs_shortest (n : Nat) : n = n", sig)
            self.assertEqual(doc, "BFS computes shortest-path distances.")

            # Inline @[simp, scoped grind =] theorem: exact line 7, no proof leak, no next-decl bleed
            line, sig, doc = sigs[f"{mod}:Cslib.Graph.mlkem_len"]
            self.assertEqual(line, 7)
            self.assertEqual(sig, "@[simp, scoped grind =] theorem mlkem_len (n : Nat) :\n    n + 0 = n")
            self.assertEqual(doc, "Inline simp attribute on theorem header.")

            # Single-line @[expose] def followed by multi-line docstring + HeurP: zero bleed
            line, sig, doc = sigs[f"{mod}:Cslib.Graph.AvgP"]
            self.assertEqual(line, 12)
            self.assertEqual(sig, "@[expose] def AvgP : Nat")
            self.assertNotIn("HeurP", sig)
            self.assertIn("AvgP", doc)

            # Equation-compiler def stops before `| 0, n =>`
            line, sig, _ = sigs[f"{mod}:Cslib.Graph.i2osp"]
            self.assertEqual(line, 19)
            self.assertEqual(sig, "@[expose] def i2osp : Nat → Nat → Option (List Nat)")
            self.assertNotIn("=>", sig)

            # `match ... with` inside return type is preserved intact
            line, sig, _ = sigs[f"{mod}:Cslib.Graph.twoPhase_spec"]
            self.assertEqual(line, 24)
            self.assertIn("match b with", sig)
            self.assertIn("| true => 0 = 0", sig)
            self.assertIn("| false => 1 = 1", sig)
            self.assertNotIn("cases b", sig)

            # Continuation line starting with `|x|` is preserved intact
            line, sig, _ = sigs[f"{mod}:Cslib.Graph.abs_bound"]
            self.assertEqual(line, 31)
            self.assertIn("|x| = |x|", sig)
            self.assertNotIn("rfl", sig)

            # Continuation line starting with `|...|` before equation-compiler `| 0 => ...` arms
            # must NOT truncate the conclusion at `|...|`, and must stop before `| 0 => ...`.
            line, sig, _ = sigs[f"{mod}:Cslib.Graph.abs_eq_arm_bound"]
            self.assertIn("|n| ≤ n", sig)
            self.assertNotIn("| 0 =>", sig)
            self.assertNotIn("Nat.le_refl", sig)

            line, sig, _ = sigs[f"{mod}:Cslib.Graph.abs_spaced_eq_arm"]
            self.assertIn("| n | ≤ n", sig)
            self.assertNotIn("| 0 =>", sig)

            # Single-line and multi-line Lean 4 or-pattern arms must stop cleanly before the arms.
            line, sig, _ = sigs[f"{mod}:Cslib.Graph.or_pat_def"]
            self.assertEqual(sig, "def or_pat_def : Nat → Nat")
            self.assertNotIn("=>", sig)
            self.assertNotIn("| 0", sig)

            line, sig, _ = sigs[f"{mod}:Cslib.Graph.multiline_or_pat_def"]
            self.assertEqual(sig, "def multiline_or_pat_def : Nat → Nat")
            self.assertNotIn("=>", sig)
            self.assertNotIn("| 2", sig)

            # Simulate `api-docs.db` pointing at a `/-- ... -/` line whose closing line has an
            # odd number of `"` prose quotation marks before `-/`.
            doc_start = lib.decl_map["Cslib.Graph.quote_doc_theorem"][2] - 2
            lib.decl_map["Cslib.Graph.quote_doc_theorem"] = (mod, "t", doc_start)
            ex = rm.TheoremExtractor(repo, lib)
            q_info = ex.extract("Cslib.Graph.quote_doc_theorem", mod)
            self.assertEqual(q_info.get("line"), doc_start + 2)
            self.assertEqual(q_info.get("sig"), "theorem quote_doc_theorem (n : Nat) : n = n")
            self.assertNotIn("/--", q_info.get("sig") or "")

            # Truncation strictly obeys max_sig_chars
            short = editions.extract_decl_sigs(
                repo,
                lib,
                [(mod, "Cslib.Graph.bfs_shortest")],
                max_sig_chars=24,
                include_doc=False,
            )
            key = f"{mod}:Cslib.Graph.bfs_shortest"
            self.assertEqual(len(short[key]), 2)
            self.assertTrue(short[key][1].endswith("…"))
            self.assertLessEqual(len(short[key][1]), 24)
            self.assertEqual(editions.extract_decl_sigs(repo, None, [(key, key)]), {})

    def test_api_docs_db_docstring_start_line_normalized_to_decl_header(self):
        """Regression for nightly docs.yml: api-docs.db `declaration_ranges.start_line`
        points to a leading `/-- ... -/` docstring (or standalone `@[...]`), so
        `LibraryIndex.decl_map`, `mod_headlines`, and `TheoremExtractor.extract` must
        all agree on the declaration header line."""
        from contextlib import closing
        import sqlite3

        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            rel = "CslibFrontier/Crypto/MLKEM/CiphertextEncoding.lean"
            p = repo / rel
            p.parent.mkdir(parents=True)
            p.write_text(
                "namespace Cslib.Crypto.MLKEM\n"
                "/-- ML-KEM-768 ciphertexts occupy 1088 bytes. -/\n"
                "@[simp] theorem ciphertextByteLength_mlkem768 : 1088 = 1088 := rfl\n"
                "\n"
                "/-- Macro-style decl only present in api-docs.db. -/\n"
                "@[expose]\n"
                "  def indentedHelper : Nat := 7\n"
                "end Cslib.Crypto.MLKEM\n",
                encoding="utf-8",
            )
            db_path = repo / "docbuild/.lake/build/api-docs.db"
            db_path.parent.mkdir(parents=True)
            with closing(sqlite3.connect(db_path)) as db:
                db.execute(
                    "CREATE TABLE name_info (module_name TEXT, position INT, name TEXT, kind TEXT, render INT)"
                )
                db.execute(
                    "CREATE TABLE declaration_ranges (module_name TEXT, position INT, start_line INT)"
                )
                db.execute(
                    "CREATE TABLE declaration_markdown_docstrings (module_name TEXT, position INT, text TEXT)"
                )
                mod = "CslibFrontier.Crypto.MLKEM.CiphertextEncoding"
                # Point start_line at the `/-- ... -/` docstring lines (2 and 5) just like doc-gen4.
                db.execute(
                    "INSERT INTO name_info VALUES (?, 1, ?, 'theorem', 1)",
                    (mod, "Cslib.Crypto.MLKEM.ciphertextByteLength_mlkem768"),
                )
                db.execute("INSERT INTO declaration_ranges VALUES (?, 1, 2)", (mod,))
                db.execute(
                    "INSERT INTO declaration_markdown_docstrings VALUES (?, 1, 'ML-KEM-768 doc.')",
                    (mod,),
                )
                db.execute(
                    "INSERT INTO name_info VALUES (?, 2, ?, 'def', 1)",
                    (mod, "Cslib.Crypto.MLKEM.indentedHelper"),
                )
                db.execute("INSERT INTO declaration_ranges VALUES (?, 2, 5)", (mod,))
                db.commit()

            lib = rm.LibraryIndex(repo, [rel], api_db=db_path)
            ex = rm.TheoremExtractor(repo, lib)

            # Scanned inline-attributed theorem: normalized from docstring line 2 -> header line 3.
            self.assertEqual(lib.decl_map["Cslib.Crypto.MLKEM.ciphertextByteLength_mlkem768"][2], 3)
            info = ex.extract(
                "Cslib.Crypto.MLKEM.ciphertextByteLength_mlkem768",
                "CslibFrontier.Crypto.MLKEM.CiphertextEncoding",
            )
            self.assertEqual(info.get("line"), 3)
            self.assertIn("ciphertextByteLength_mlkem768", info.get("sig") or "")

            # DB-only indented decl: normalized past docstring (5) and standalone `@[expose]` (6) -> line 7.
            self.assertEqual(lib.decl_map["Cslib.Crypto.MLKEM.indentedHelper"][2], 7)
            info2 = ex.extract(
                "Cslib.Crypto.MLKEM.indentedHelper",
                "CslibFrontier.Crypto.MLKEM.CiphertextEncoding",
            )
            self.assertEqual(info2.get("line"), 7)
            headlines = dict((n, ln) for n, _, ln in lib.mod_headlines["Crypto.MLKEM.CiphertextEncoding"])
            self.assertEqual(headlines["Cslib.Crypto.MLKEM.ciphertextByteLength_mlkem768"], 3)
            self.assertEqual(headlines["Cslib.Crypto.MLKEM.indentedHelper"], 7)

    def test_live_repo_signature_regressions_fixed(self):
        """Spot-check live-repo declarations dynamically (no hardcoded line numbers)."""
        targets = [
            (
                "CslibFrontier/Crypto/Computational/SIS/MLKEM/CiphertextEncoding.lean",
                "Cslib.Crypto.MLKEM.ciphertextByteLength_mlkem768",
                "ciphertextByteLength_mlkem768",
                ("rfl", "mlkem1024"),
            ),
            (
                "CslibFrontier/Computability/Complexity/Classes/AverageCase/Distributional.lean",
                "Cslib.Complexity.AvgP",
                "def AvgP",
                ("HeurP",),
            ),
            (
                "CslibFrontier/Crypto/Primitives/ByteString/BigEndian.lean",
                "Cslib.Crypto.i2osp",
                "def i2osp",
                ("=>", "os2ip"),
            ),
            (
                "CslibFrontier/Algorithms/Lean/Simplex/TwoPhase.lean",
                "Cslib.Algorithms.Lean.Simplex.twoPhase_spec",
                "| .optimal x y =>",
                ("unfold twoPhase",),
            ),
            (
                "CslibFrontier/Crypto/Computational/RLWE/CKKS.lean",
                "Cslib.Crypto.RLWE.CKKS.doubleAngleStep_iter_error_le",
                "|",
                ("| 0,", "=>"),
            ),
            (
                "CslibFrontier/Crypto/Computational/GenericGroup/BabyStepGiantStep.lean",
                "Cslib.Crypto.GenericGroup.babyStepGiantStep_sqrt",
                "babyStepGiantStep_sqrt",
                ("/--",),
            ),
            (
                "CslibFrontier/Computability/Languages/StarHeight.lean",
                "Cslib.ForMathlib.RegularExpression.starHeight",
                "def starHeight : RegularExpression α → ℕ",
                ("| .zero", "=>"),
            ),
            (
                "CslibFrontier/Computability/Circuit/Boolean/Formula/PatersonZwick/Potential.lean",
                "Cslib.Circuits.Boolean.PatersonZwick.tw_pos_of_two_le_leafCount",
                "1 ≤ tw F",
                ("| .var", "=>", "simp"),
            ),
            (
                "CslibFrontier/Crypto/Protocols/CompositeSig/Spec.lean",
                "Cslib.Crypto.CompositeSig.Algorithm.mldsaLevel",
                "def mldsaLevel : Algorithm → MLDSA.FIPS204.Level",
                ("| .mlDSA44", "=>"),
            ),
            (
                "CslibFrontier/Computability/Distributed/Raft/Defs.lean",
                "Cslib.Distributed.Raft.RaftAction.target?",
                "def RaftAction.target?",
                ("| .startElection", "=>"),
            ),
            (
                "CslibFrontier/Algorithms/Lean/Query/Select/SecondMin/Tournament.lean",
                "Cslib.Query.findSecondMin",
                "def findSecondMin : List α → FreeM (LEQuery α) (Option α)",
                ("| []", "=>"),
            ),
        ]
        present = [t for t in targets if (REPO_ROOT / t[0]).is_file()]
        if not present:
            self.skipTest("Live target files not present")
        lib = rm.LibraryIndex(REPO_ROOT, [t[0] for t in present])
        ex = rm.TheoremExtractor(REPO_ROOT, lib)
        for rel, full_name, must_contain, must_not_contain in present:
            self.assertIn(full_name, lib.decl_map, f"Expected live decl {full_name} in {rel}")
            full_mod = rel.removesuffix(".lean").replace("/", ".")
            expected_line = lib.decl_map[full_name][2]
            info = ex.extract(full_name, full_mod)
            self.assertEqual(info.get("line"), expected_line, f"Line mismatch for {full_name}")
            sig = info.get("sig") or ""
            self.assertIn(must_contain, sig, f"Missing expected header in {full_name}: {sig!r}")
            for bad in must_not_contain:
                self.assertNotIn(bad, sig, f"Unexpected bleed {bad!r} in {full_name}: {sig!r}")
            # Also verify starting on an immediately preceding `/--` docstring advances back to `expected_line`.
            src_lines = (REPO_ROOT / rel).read_text(encoding="utf-8", errors="replace").splitlines()
            doc_idx = expected_line - 2
            while doc_idx >= 0 and not src_lines[doc_idx].lstrip().startswith("/--"):
                if src_lines[doc_idx].strip().startswith(("theorem ", "lemma ", "def ", "end ")):
                    doc_idx = -1
                    break
                doc_idx -= 1
            if doc_idx >= 0:
                self.assertEqual(
                    rm._advance_to_decl_line(src_lines, doc_idx),
                    expected_line - 1,
                    f"_advance_to_decl_line stalled in docstring above {full_name}",
                )

    def test_playground_modules_live_repo_verified(self):
        pg = editions.playground_modules(REPO_ROOT)
        self.assertGreaterEqual(len(pg), 20)
        # Verify exact short module keys (no CslibFrontier. prefix) and real files on disk.
        for short_mod, entry in pg.items():
            self.assertFalse(short_mod.startswith("CslibFrontier."))
            self.assertEqual(len(entry), 2)
            lab_id, lab_title = entry
            self.assertTrue(lab_id and lab_title)
            mod_path = REPO_ROOT / "CslibFrontier" / (short_mod.replace(".", "/") + ".lean")
            self.assertTrue(mod_path.is_file(), f"Missing module for playground link: {mod_path}")
            js_path = REPO_ROOT / "tools" / "playground" / "site" / f"{lab_id}.js"
            self.assertTrue(js_path.is_file(), f"Missing lab JS for {lab_id}")
        # Tie-breaking prefers the owning subsystem lab for shared modules.
        self.assertEqual(pg["Languages.SQL.JoinSize"][0], "sql")
        self.assertEqual(pg["Computability.Streaming.Frequency"][0], "streaming")
        self.assertEqual(pg["Algorithms.Lean.StableMatching.Basic"][0], "matching")
        self.assertEqual(pg["Logics.Propositional.CNF.LRAT"][0], "sat")
        self.assertEqual(pg["Computability.Complexity.Problems.ThreeSAT"][0], "reductions")

    def test_textbooks_and_standards_living_edition_payloads(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "CslibFrontier/Languages/SQL").mkdir(parents=True)
            (repo / "CslibFrontier/Crypto/Protocols/OPRF").mkdir(parents=True)
            (repo / "results").mkdir(parents=True)
            (repo / "tools/playground/site").mkdir(parents=True)

            # Minimal real playground build.py + sql.js in temp repo.
            shutil.copy2(REPO_ROOT / "tools/playground/build.py", repo / "tools/playground/build.py")
            (repo / "tools/playground/site/sql.js").write_text(
                'const ref = apiLink("CslibFrontier/Languages/SQL/JoinSize", "joinSize");\n',
                encoding="utf-8",
            )

            (repo / "CslibFrontier/Languages/SQL/JoinSize.lean").write_text(
                "namespace Cslib.SQL\n"
                "/-- Exact bag equijoin cardinality. -/\n"
                "def joinSize (n : Nat) : Nat := n\n"
                "theorem joinSize_eq (n : Nat) : joinSize n = n := rfl\n"
                "theorem joinSize_null_counterexample : joinSize 0 = 0 := rfl\n"
                "end Cslib.SQL\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/Protocols/OPRF/Spec.lean").write_text(
                "namespace Cslib.Crypto.OPRF\n"
                "/-- Honest OPRF correctness. -/\n"
                "@[simp] theorem oprf_correct (n : Nat) : n = n := rfl\n"
                "end Cslib.Crypto.OPRF\n",
                encoding="utf-8",
            )
            (repo / "CslibFrontier/Crypto/Protocols/OPRF/DomainSepNecessity.lean").write_text(
                "module -- shake: keep-all\n"
                "import CslibFrontier.Crypto.Protocols.OPRF.Spec\n"
                "namespace Cslib.Crypto.OPRF\n"
                "theorem oprf_omitted_dst_counterexample : True := trivial\n"
                "end Cslib.Crypto.OPRF\n",
                encoding="utf-8",
            )
            (repo / "results/libkin-2004.md").write_text(
                "# Libkin Audit\n\n"
                "## Chapter 1: SQL\n\n"
                "| Item | Kind | Status | Formalized as / Notes |\n"
                "|------|------|--------|-----------------------|\n"
                "| **Theorem 1.1** — Join size | Theorem | Covered | `joinSize_eq` |\n",
                encoding="utf-8",
            )
            (repo / "results/standards-ietf-cfrg.md").write_text(
                "# IETF / IRTF-CFRG\n\n"
                "| Standard & Pinned Spec | Primitive & Coverage | Formalized Modules & Key Declarations | Test Vectors / Witnesses | Security Game & Reduction | Hardness Assumptions | Badges |\n"
                "|---|---|---|---|---|---|---|\n"
                "| **RFC 9497** — OPRF (https://www.rfc-editor.org/rfc/rfc9497) | OPRF · Spec | [Spec.lean](../CslibFrontier/Crypto/Protocols/OPRF/Spec.lean) (`oprf_correct`) | — | Honest correctness | — | Spec & Wire |\n",
                encoding="utf-8",
            )

            lib_paths = sorted(
                p.relative_to(repo).as_posix()
                for p in (repo / "CslibFrontier").rglob("*.lean")
            )
            lib = rm.LibraryIndex(repo, lib_paths)
            ctx = {"lib": lib, "assumptions": []}

            # Textbooks payload
            book = next(b for b in audits.BOOKS if b.key == "libkin")
            rows, ch_titles = audits.load_book(repo, book)

            class _FakeH:
                def __init__(self, r: Path):
                    self.repo = r

            tb = sd.textbooks(
                _FakeH(repo),
                {"libkin": rows},
                {"results": []},
                {},
                {"libkin": ch_titles},
                ctx=ctx,
            )
            # Context caching populated on first call
            self.assertIn("playgrounds", ctx)
            self.assertIn("counterexamples", ctx)
            self.assertEqual(
                tb["decl_links"]["joinSize_eq"],
                ["CslibFrontier.Languages.SQL.JoinSize", "Cslib.SQL.joinSize_eq"],
            )
            sig_key = "CslibFrontier.Languages.SQL.JoinSize:Cslib.SQL.joinSize_eq"
            self.assertIn(sig_key, tb["decl_sigs"])
            self.assertIn("theorem joinSize_eq (n : Nat) : joinSize n = n", tb["decl_sigs"][sig_key][1])
            self.assertEqual(tb["playgrounds"]["Languages.SQL.JoinSize"], ["sql", "3-Valued Bag SQL"])
            # Row-keyed counterexamples avoid cross-topic pollution.
            row_key = f"libkin:{rows[0].id}"
            self.assertEqual(
                tb["counterexamples"][row_key][0][:2],
                ["Cslib.SQL.joinSize_null_counterexample", "Languages.SQL.JoinSize"],
            )

            # Standards payload (reuses ctx cache and preserves inline-attr exact line 3)
            sp = standards.build_payload(repo, results_payload={"results": []}, ctx=ctx)
            std = sp["standards"][0]
            self.assertEqual(
                std["decls"],
                [["oprf_correct", "CslibFrontier.Crypto.Protocols.OPRF.Spec",
                  "Cslib.Crypto.OPRF.oprf_correct", 3]],
            )
            std_sig_key = "CslibFrontier.Crypto.Protocols.OPRF.Spec:Cslib.Crypto.OPRF.oprf_correct"
            self.assertIn(std_sig_key, sp["decl_sigs"])
            self.assertEqual(sp["decl_sigs"][std_sig_key][0], 3)
            self.assertEqual(
                sp["decl_sigs"][std_sig_key][1],
                "@[simp] theorem oprf_correct (n : Nat) : n = n",
            )
            self.assertEqual(sp["decl_sigs"][std_sig_key][2], "Honest OPRF correctness.")
            self.assertEqual(
                std["counterexamples"][0][:2],
                ["Cslib.Crypto.OPRF.oprf_omitted_dst_counterexample",
                 "Crypto.Protocols.OPRF.DomainSepNecessity"],
            )

    def test_frontend_js_contracts_and_optional_node_syntax(self):
        viz_js = (VIZ_DIR / "site" / "viz.js").read_text(encoding="utf-8")
        tb_js = (VIZ_DIR / "site" / "textbooks.js").read_text(encoding="utf-8")
        std_js = (VIZ_DIR / "site" / "standards.js").read_text(encoding="utf-8")

        # Shared timer-safe clipboard helper lives once in viz.js (not duplicated).
        self.assertIn("async function copyLeanSnippet", viz_js)
        self.assertIn("clearTimeout(btn._copyTimer)", viz_js)
        self.assertIn('const ok = document.execCommand("copy")', viz_js)
        self.assertNotIn("function copyLeanSnippet", tb_js)
        self.assertNotIn("function copyLeanSnippet", std_js)

        for name, js in (("textbooks.js", tb_js), ("standards.js", std_js)):
            self.assertIn("highlightLean", js, f"{name} must use V.highlightLean")
            self.assertIn("V.copyLeanSnippet", js, f"{name} must call shared V.copyLeanSnippet")
            self.assertIn("modules.html#m=", js, f"{name} must link to Module Explorer")
            self.assertIn('replace(/^CslibFrontier\\./, "")', js, f"{name} must strip CslibFrontier. prefix")
            self.assertIn(
                "playground/index.html#lab=",
                js,
                f"{name} must emit file://-compatible playground deep links",
            )
            self.assertNotIn(
                "playground/#lab=",
                js,
                f"{name} must not leave bare playground/#lab= URLs",
            )
            self.assertIn("ed-copy-btn", js, f"{name} must provide copyable #check / #print axioms")

        # Textbooks lazy-renders <details> signature cards on toggle.
        self.assertIn('addEventListener("toggle"', tb_js)

        node = shutil.which("node")
        if node:
            for js_name in ("viz.js", "textbooks.js", "standards.js"):
                res = subprocess.run(
                    [node, "--check", str(VIZ_DIR / "site" / js_name)],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, f"node --check failed on {js_name}: {res.stderr}")


if __name__ == "__main__":
    unittest.main()
