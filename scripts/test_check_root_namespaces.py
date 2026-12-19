"""Unit tests for scripts/check_root_namespaces.py."""

from __future__ import annotations

import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_root_namespaces as crn  # noqa: E402


def _run_git(root: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", *args], cwd=root, check=True, capture_output=True, text=True
    )
    return result.stdout.strip()


def _write(root: Path, rel: str, content: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


class ParserTests(unittest.TestCase):
    def test_allowed_and_rejected_root_namespaces(self):
        src = (
            "module\n"
            "public section\n"
            "namespace Cslib\n"
            "theorem ok1 : True := trivial\n"
            "end Cslib\n"
            "namespace Cslib.ForMathlib.Matrix\n"
            "theorem ok2 : True := trivial\n"
            "end Cslib.ForMathlib.Matrix\n"
            "namespace Turing\n"
            "def ok3 : Nat := 0\n"
            "end Turing\n"
            "theorem Cslib.ok4 : True := trivial\n"
            "theorem Matrix.bad1 : True := trivial\n"
            "def bareBad : Nat := 1\n"
            "theorem CslibFrontier.bad2 : True := trivial\n"
            "theorem TuringExtra.bad3 : True := trivial\n"
            "end\n"
        )
        self.assertEqual(
            crn.outside_declarations(src),
            [
                ("Matrix.bad1", 13),
                ("bareBad", 14),
                ("CslibFrontier.bad2", 15),
                ("TuringExtra.bad3", 16),
            ],
        )

    def test_root_prefix_handling(self):
        src = (
            "module\n"
            "public section\n"
            "namespace Cslib\n"
            "theorem _root_.Matrix.escaped : True := trivial\n"
            "theorem _root_.bareEscaped : True := trivial\n"
            "theorem _root_.Cslib.ForMathlib.Matrix.allowed : True := trivial\n"
            "theorem _root_.Turing.allowed : True := trivial\n"
            "end Cslib\n"
            "namespace Matrix\n"
            "theorem _root_.Cslib.ForMathlib.Matrix.fromMatrix : True := trivial\n"
            "end Matrix\n"
        )
        self.assertEqual(
            crn.outside_declarations(src),
            [("Matrix.escaped", 4), ("bareEscaped", 5)],
        )

    def test_private_and_module_visibility(self):
        module_src = (
            "module\n"
            "theorem modPrivate : True := trivial\n"
            "public theorem modPublic : True := trivial\n"
            "public section\n"
            "private theorem secPrivate : True := trivial\n"
            "protected theorem secProtected : True := trivial\n"
            "theorem secPublic : True := trivial\n"
            "end\n"
            "theorem afterPublicSection : True := trivial\n"
        )
        self.assertEqual(
            crn.outside_declarations(module_src),
            [("modPublic", 3), ("secProtected", 6), ("secPublic", 7)],
        )

        legacy_src = (
            "theorem legacyPublic : True := trivial\n"
            "private theorem legacyPrivate : True := trivial\n"
        )
        self.assertEqual(crn.outside_declarations(legacy_src), [("legacyPublic", 1)])

    def test_codec_header_names_visibility_and_qualification(self):
        src = """module
namespace Cslib.Demo
enc_structure encState : State where x : encNat
private enc_structure _root_.Hidden : State where x : encNat
word_enc_structure _root_.Word.code : State where x : wNat
enc_inductive encTag : Tag where | tag
dec_structure encPacket
  _root_.Packet.decode : Packet where x : decNat
dec_inductive
  eTag dTag tagEquiv : Tag where | tag
port_equiv hidden : Nat ≃ Nat where | n <=> n
public port_equiv visible : Nat ≃ Nat where | n <=> n
def quoted := by
  exact `(command|
    enc_structure phantom : S where x : encNat)
end Cslib.Demo
"""
        self.assertEqual(crn.exported_declarations(src), [
            ("Cslib.Demo.encState", 3), ("Word.code", 5), ("Cslib.Demo.encTag", 6),
            ("Cslib.Demo.encPacket", 7), ("Packet.decode", 7), ("Cslib.Demo.eTag", 9),
            ("Cslib.Demo.dTag", 9), ("Cslib.Demo.tagEquiv", 9), ("Cslib.Demo.visible", 12),
        ])
        self.assertEqual(crn.outside_declarations(src), [("Word.code", 5), ("Packet.decode", 7)])

    def test_nested_scopes_and_dotted_end(self):
        src = (
            "module\n"
            "@[expose] public section\n"
            "namespace A\n"
            "namespace B\n"
            "noncomputable section Inner\n"
            "def stacked : Nat := 0\n"
            "end Inner\n"
            "end A.B\n"
            "theorem stillPublicAtRoot : True := trivial\n"
            "namespace C.D\n"
            "theorem inCD : True := trivial\n"
            "end D\n"
            "theorem inC : True := trivial\n"
            "end C\n"
            "end\n"
            "public namespace E.F\n"
            "theorem inPublicNs : True := trivial\n"
            "end E.F\n"
            "theorem backToPrivate : True := trivial\n"
            "public meta section\n"
            "mutual\n"
            "  def mutA : Nat := 0\n"
            "  private def mutPriv : Nat := 1\n"
            "end\n"
            "end\n"
            "theorem finalPrivate : True := trivial\n"
        )
        self.assertEqual(
            crn.outside_declarations(src),
            [
                ("A.B.stacked", 6),
                ("stillPublicAtRoot", 9),
                ("C.D.inCD", 11),
                ("C.inC", 13),
                ("E.F.inPublicNs", 17),
                ("mutA", 22),
            ],
        )

    def test_declaration_kinds_and_prefixes(self):
        src = (
            "module\n"
            "public section\n"
            "instance : Inhabited Nat := ⟨0⟩\n"
            "instance (priority := 100) : Nonempty Nat := ⟨0⟩\n"
            "instance (priority := low) Matrix.namedInst : Nonempty Nat := ⟨0⟩\n"
            "def Matrix.univ.{u} (α : Type u) : Type u := α\n"
            "alias ⟨Matrix.mp, _⟩ := iff_self\n"
            "class inductive Foo.Bar where | mk\n"
            "irreducible_def Foo.baz : Nat := 1\n"
            "open Nat in @[simp] theorem Foo.afterIn : True := trivial\n"
            "structure Cslib.Holder where\n"
            "  alias : Nat\n"
            "end\n"
        )
        self.assertEqual(
            crn.outside_declarations(src),
            [
                ("Matrix.namedInst", 5),
                ("Matrix.univ", 6),
                ("Matrix.mp", 7),
                ("Foo.Bar", 8),
                ("Foo.baz", 9),
                ("Foo.afterIn", 10),
            ],
        )

    def test_to_additive_explicit_names(self):
        src = (
            "module\n"
            "public section\n"
            "@[to_additive (attr := simp) add_one_thm\n"
            "  /-- additive docstring -/]\n"
            "theorem mul_one_thm : True := trivial\n"
            "@[to_additive priv_add]\n"
            "private theorem priv_mul : True := trivial\n"
            "namespace Cslib\n"
            "@[to_additive ok_add]\n"
            "theorem ok_mul : True := trivial\n"
            "@[to_additive _root_.Matrix.escaped_add]\n"
            "theorem ok_mul2 : True := trivial\n"
            "@[to_additive existing _root_.Matrix.already_there]\n"
            "theorem ok_mul3 : True := trivial\n"
            "end Cslib\n"
            "end\n"
            "@[to_additive mod_priv_add]\n"
            "theorem mod_priv_mul : True := trivial\n"
        )
        self.assertEqual(
            crn.outside_declarations(src),
            [
                ("add_one_thm", 3),
                ("mul_one_thm", 5),
                ("Matrix.escaped_add", 11),
            ],
        )

    def test_nested_comments_and_string_literals(self):
        src = (
            "module\n"
            "public section\n"
            "namespace Cslib\n"
            "/- outer comment\n"
            "  /- nested comment\n"
            "  theorem Matrix.inNested : True := trivial\n"
            "  -/\n"
            "  end Cslib\n"
            "  theorem Matrix.stillInComment : True := trivial\n"
            "-/\n"
            'def s1 : String := "\\nend Cslib\\ntheorem Matrix.inStr : True := trivial"\n'
            'def s2 : String := r#"\n'
            "end Cslib\n"
            "theorem Matrix.inRawStr : True := trivial\n"
            '"#\n'
            "theorem stillInCslib : True := trivial\n"
            "end Cslib\n"
        )
        self.assertEqual(crn.outside_declarations(src), [])

    def test_upstream_exempt_markers(self):
        for marker in (
            "submitted #123 @abc",
            "vendored alice:my-branch @deadbeef (unsubmitted)",
            "merged @01234567",
        ):
            with self.subTest(marker=marker):
                src = (
                    f"module\n-- upstream: {marker}\npublic section\n"
                    "theorem Matrix.fromUpstream : True := trivial\n"
                )
                self.assertTrue(crn.is_exempt_source(src))
                self.assertEqual(crn.outside_declarations(src), [])

        # A candidate file with a later per-block submitted note is not exempt as a whole.
        candidate_src = (
            "module\n-- upstream: candidate\npublic section\n"
            "-- upstream: submitted #123 @abc\n"
            "theorem Matrix.notExempt : True := trivial\n"
        )
        self.assertFalse(crn.is_exempt_source(candidate_src))
        self.assertEqual(crn.outside_declarations(candidate_src), [("Matrix.notExempt", 5)])


class RatchetAndReportTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="root-ns-test-")
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        _run_git(self.root, "init", "-q")
        _run_git(self.root, "config", "user.name", "Test")
        _run_git(self.root, "config", "user.email", "test@example.com")
        _write(
            self.root,
            "CslibFrontier/Existing.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem Matrix.old1 : True := trivial\n"
            "theorem Matrix.old2 : True := trivial\n",
        )
        _run_git(self.root, "add", ".")
        _run_git(self.root, "commit", "-q", "-m", "base")
        self.base = _run_git(self.root, "rev-parse", "HEAD")

    def _run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with patch("sys.stdout", out), patch("sys.stderr", err):
            code = crn.main([*argv, "--root", str(self.root)])
        return code, out.getvalue(), err.getvalue()

    def test_preexisting_allowed_and_new_rejected_with_message(self):
        _write(
            self.root,
            "CslibFrontier/Existing.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem Matrix.old1 : True := trivial\n"
            "theorem Matrix.old2 : True := trivial\n"
            "theorem Cslib.ForMathlib.Matrix.good : True := trivial\n"
            "theorem Matrix.fresh : True := trivial\n",
        )
        # Files outside CslibFrontier/ are ignored.
        _write(
            self.root,
            "CslibFrontierTests/Sample.lean",
            "module\npublic section\ntheorem Matrix.testOnly : True := trivial\n",
        )
        code, _, err = self._run_main("--base", self.base)
        self.assertEqual(code, 1)
        self.assertEqual(
            err.strip(),
            "CslibFrontier/Existing.lean:7: Matrix.fresh is exported outside Cslib.*/Turing.*; "
            "place Mathlib-candidate declarations under Cslib.ForMathlib.Matrix.fresh "
            "(not Cslib.<Ns>, to avoid linter.ambiguousOpen) or make file-local helpers private",
        )

    def test_rename_and_module_split_do_not_false_positive(self):
        # Split Existing.lean into PartA.lean and PartB.lean (deleting Existing.lean).
        (self.root / "CslibFrontier/Existing.lean").unlink()
        _write(
            self.root,
            "CslibFrontier/PartA.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem Matrix.old1 : True := trivial\n",
        )
        _write(
            self.root,
            "CslibFrontier/PartB.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem Matrix.old2 : True := trivial\n",
        )
        code, out, err = self._run_main("--base", self.base)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("0 new exported declarations", out)

        # Also passes after committing the rename/split.
        _run_git(self.root, "add", "-A")
        _run_git(self.root, "commit", "-q", "-m", "split")
        code, _, err = self._run_main("--base", self.base)
        self.assertEqual((code, err), (0, ""))

    def test_new_exempt_file_passes_and_untracked_non_exempt_fails(self):
        _write(
            self.root,
            "CslibFrontier/Vendored.lean",
            "module\n-- upstream: vendored org:branch @1234567 (unsubmitted)\n"
            "public section\ntheorem Fin.upstreamHelper : True := trivial\n",
        )
        code, _, err = self._run_main("--base", self.base)
        self.assertEqual((code, err), (0, ""))

        _write(
            self.root,
            "CslibFrontier/NewBad.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem bareNew : True := trivial\n",
        )
        code, _, err = self._run_main("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier/NewBad.lean:4: bareNew is exported outside", err)

    def test_uses_merge_base_when_ref_diverges(self):
        _run_git(self.root, "checkout", "-q", "-b", "feature")
        _write(
            self.root,
            "CslibFrontier/Clean.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem Cslib.clean : True := trivial\n",
        )
        _run_git(self.root, "add", ".")
        _run_git(self.root, "commit", "-q", "-m", "feature")

        # Advance main to delete Existing.lean; feature's merge base still has Matrix.old1/old2.
        _run_git(self.root, "checkout", "-q", "-b", "other", self.base)
        (self.root / "CslibFrontier/Existing.lean").unlink()
        _run_git(self.root, "add", "-A")
        _run_git(self.root, "commit", "-q", "-m", "remove existing")
        _run_git(self.root, "checkout", "-q", "feature")

        code, _, err = self._run_main("--base", "other")
        self.assertEqual((code, err), (0, ""))

    def test_report_mode_prints_summary_and_exits_zero(self):
        _write(
            self.root,
            "CslibFrontier/Bare.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "def rootFn : Nat := 0\n",
        )
        _write(
            self.root,
            "CslibFrontier/Submitted.lean",
            "module\n-- upstream: submitted #123 @abcdef0\npublic section\n"
            "theorem List.ignored : True := trivial\n",
        )
        code, out, err = self._run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("3 exported declaration(s) outside Cslib.*/Turing.*", out)
        self.assertIn("in 2 of 2 non-exempt file(s) (1 exempt upstream-copy file(s) skipped)", out)
        self.assertIn("2  Matrix", out)
        self.assertIn("1  <root>", out)
        self.assertNotIn("List", out)


if __name__ == "__main__":
    unittest.main()
