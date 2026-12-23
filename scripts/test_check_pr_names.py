"""Unit tests for scripts/check_pr_names.py."""

from __future__ import annotations

import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_pr_names as cpn  # noqa: E402

LIBRARY = """\
module
-- upstream: candidate

public import CslibFrontier.Init

/-! # Demo

* `Cslib.Demo.ghostInDocstring` is only mentioned in this docstring.
-/

@[expose] public section

namespace Cslib.Demo

/-- A structure. -/
structure Pair (α : Type) extends Inhabited α where
  {width : ℕ}
  first : α
  second second' : α
  mk' ::

inductive Color where
  | red
  | green : Color

@[simp] theorem pair_first_eq {α : Type} (p : Pair α) : p.first = p.first := rfl

theorem foo_iff : True ↔ True := Iff.rfl

theorem hasCollision_of_le (hfA : True) (h_le : True) : True := hfA

noncomputable def nonceGame (n : ℕ) : ℕ := go n
where
  go (k : ℕ) : ℕ := k

private lemma hidden_helper : True := trivial

alias ⟨foo_mp, foo_mpr⟩ := foo_iff

section Inner
variable (padFn : ℕ → ℕ)
def secureGame : ℕ := 0
end Inner

end Cslib.Demo

namespace Finset
theorem prod_swap_demo : True := trivial
end Finset

theorem _root_.Nat.demo_root : True := trivial

theorem Iff.mp : True := trivial
"""

ENCODINGS = """\
namespace Cslib.Crypto.VOLE

enc_structure Native.encShare (eF : Encoding F) : Share F where
  key : eF
  tags : encList eF

enc_structure
  Native.encView
  (eF : Encoding F) (eResult : Encoding R) : View F R where
  share : Native.encShare eF
  result : eResult

end Cslib.Crypto.VOLE
"""

ENCODING_NAMES = ["Native.encShare", "Native.encView", "encViewFields", "encShare_apply",
                  "encView_apply", "Cslib.Crypto.VOLE.Native.encShareFields"]


class CheckPrNamesTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name)
        self.write("CslibFrontier/Demo/Basic.lean", LIBRARY)

    def write(self, rel: str, content: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def check(self, text: str, base: str | None = None) -> dict[str, cpn.Finding]:
        report = cpn.check(text, self.root, core=False, base=base)
        return {f.token: f for f in report.findings}

    # --- Extraction ---------------------------------------------------------------------------

    def test_extracts_backticked_spans_outside_code_blocks_and_comments(self) -> None:
        text = ("Adds `foo` and ``bar `x` baz``.\n\n```lean\ntheorem `inFence` : True\n```\n"
                "<!-- `inComment` -->\nThen `foo` again and `qux`.")
        self.assertEqual(cpn.extract_tokens(text), ["foo", "bar `x` baz", "qux"])

    def test_strip_markdown_fences_html_comments_and_variable_widths(self) -> None:
        # `<!--` inside a fenced code block must NOT swallow tokens after the fence.
        html_in_fence = (
            "```html\n<!-- unclosed comment inside fence\n```\n"
            "Uses `realDecl` and `secondDecl`.\n"
            "<!-- real comment with `hiddenDecl` -->\n"
            "And `thirdDecl`."
        )
        self.assertEqual(cpn.extract_tokens(html_in_fence),
                         ["realDecl", "secondDecl", "thirdDecl"])

        # A fence inside a closed HTML comment must NOT open a real fence.
        fence_in_comment = "<!--\n```lean\n`hiddenInComment`\n-->\nMentions `afterComment`."
        self.assertEqual(cpn.extract_tokens(fence_in_comment), ["afterComment"])

        # Variable-length 4-backtick outer fence contains a 3-backtick inner fence.
        nested_fence = (
            "````markdown\n"
            "```lean\n`innerFence`\n```\n"
            "`stillInOuterFence`\n"
            "````\n"
            "Mentions `outsideFence`."
        )
        self.assertEqual(cpn.extract_tokens(nested_fence), ["outsideFence"])

        # Single-line HTML comment between adjacent backtick spans keeps them separate.
        adjacent = "`firstToken`<!-- gap -->`secondToken`"
        self.assertEqual(cpn.extract_tokens(adjacent), ["firstToken", "secondToken"])

        # Unclosed `<!--` and degenerate `<!-->` / `<!--->` do not drop following tokens.
        self.assertEqual(cpn.extract_tokens("<!--> `keepA`"), ["keepA"])
        self.assertEqual(cpn.extract_tokens("<!---> `keepB`"), ["keepB"])
        self.assertEqual(cpn.extract_tokens("a <!-- unclosed `keepC`"), ["keepC"])

    def test_strip_markdown_skips_inline_code_spans_before_html_comments(self) -> None:
        # Inline `` `<!--` `` followed by a real HTML comment must NOT swallow tokens in between.
        inline_then_comment = (
            "We handle `<!--` comments and check `realDecl` and `secondDecl`.\n"
            "<!-- a real comment -->\n"
            "And `thirdDecl`."
        )
        self.assertEqual(
            cpn.extract_tokens(inline_then_comment),
            ["<!--", "realDecl", "secondDecl", "thirdDecl"],
        )

        # Inline `` `<!--` `` followed by a fenced HTML block must NOT desynchronize the fence.
        inline_then_fence = (
            "We handle `<!--` and check `realDecl`.\n"
            "```html\n<!-- example -->\n```\n"
            "And `afterFence`."
        )
        self.assertEqual(
            cpn.extract_tokens(inline_then_fence),
            ["<!--", "realDecl", "afterFence"],
        )

        # Multi-backtick and multi-line inline code spans containing `<!--` are skipped verbatim.
        multi_bt = (
            "Use `` `<!--` `` and `realDecl`.\n"
            "<!-- hidden `ghost` -->\n"
            "And `after`."
        )
        self.assertEqual(cpn.extract_tokens(multi_bt), ["`<!--`", "realDecl", "after"])

        multiline_span = (
            "Use ``multi\n<!-- not a comment\n`` and `realDecl`.\n"
            "<!-- real comment -->\n"
            "And `after`."
        )
        self.assertEqual(
            cpn.extract_tokens(multiline_span),
            ["multi\n<!-- not a comment", "realDecl", "after"],
        )

        # Unclosed inline backticks do NOT swallow a subsequent real HTML comment.
        unclosed_bt = "Stray `` before <!-- `hidden` --> and `realDecl`."
        self.assertEqual(cpn.extract_tokens(unclosed_bt), ["realDecl"])

    def test_nested_bracket_attributes_and_scoped_modifiers_resolve(self) -> None:
        self.write(
            "CslibFrontier/Demo/NestedAttrs.lean",
            "namespace Cslib.Demo.Attrs\n\n"
            "@[fun_prop, aesop safe -30 apply (rule_sets := [PolyTime])] "
            "theorem nested_same_line : True := trivial\n"
            "@[simp] @[aesop unsafe 80% tactic (rule_sets := [PPT, OraclePPT])] "
            "private def multi_nested_attr : Nat := 0\n"
            '@[to_additive nested_add_alias "doc with ] bracket"] '
            "theorem nested_mul_orig : True := trivial\n"
            "@[aesop (rule_sets := [PolyTime])] section InnerSec\n"
            "scoped[MyNS] def scoped_decl : Nat := 1\n"
            "scoped [MyNS] def spaced_scoped_decl : Nat := 2\n"
            "end InnerSec\n"
            "@[aesop (rule_sets := [PolyTime])] syntax \"nested_attr_tac\" : tactic\n"
            "structure AttributedFields where\n"
            "  @[aesop (rule_sets := [PolyTime])] taggedField : Nat\n"
            "end Cslib.Demo.Attrs\n",
        )
        names = [
            "Cslib.Demo.Attrs.nested_same_line",
            "Cslib.Demo.Attrs.multi_nested_attr",
            "Cslib.Demo.Attrs.nested_mul_orig",
            "Cslib.Demo.Attrs.nested_add_alias",
            "Cslib.Demo.Attrs.scoped_decl",
            "Cslib.Demo.Attrs.spaced_scoped_decl",
            "Cslib.Demo.Attrs.AttributedFields.taggedField",
            "nested_attr_tac",
        ]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in names)), {})

    def test_port_codec_and_enc_inductive_commands_resolve(self) -> None:
        self.write(
            "CslibFrontier/Demo/PortCodecDecls.lean",
            "namespace Cslib.Demo.Codec\n\n"
            "@[expose] port_equiv AuthWireQ.equivSum : Nat ≃ Nat where\n"
            "  | n <=> n\n\n"
            "word_enc_structure wAuth : Auth where\n  x : wordNat\n"
            "private port_equiv\n"
            "  simStateEquiv : Nat ≃ Nat where\n"
            "  | n <=> n\n\n"
            "dec_structure encSpendReqWire spendReqWireDecoder : SpendReqWire where\n"
            "  val : decNat\n\n"
            "private dec_structure\n"
            "  encSplitState\n"
            "  decSplitState : SplitState where\n"
            "  val : decNat\n\n"
            "dec_inductive encSigInput decSigInput sigInputEquiv : SigInput where\n"
            "  | mk : decNat\n\n"
            "enc_inductive encGate (n : Nat) : Gate n where\n"
            "  | leaf : encNat\n\n"
            "dec_structure _root_.Outer.encRootWire _root_.Outer.decRootWire : RootWire where\n"
            "  val : decNat\n\n"
            "structure FieldCollision where\n"
            "  dec_structure : Nat\n"
            "  port_equiv : Nat\n"
            "  afterField : Nat\n\n"
            "def quotedCodec := by\n"
            "  exact `(command|\n"
            "    dec_structure phantomEnc phantomDec : S where\n"
            "      f : decNat)\n\n"
            "dec_structure encTruncatedOnly\n"
            "theorem after_incomplete_custom : True := trivial\n\n"
            "end Cslib.Demo.Codec\n",
        )
        valid = [
            "Cslib.Demo.Codec.AuthWireQ.equivSum",
            "Cslib.Demo.Codec.wAuth", "wAuthFields", "wAuth_apply", "wAuth_fits",
            "Cslib.Demo.Codec.simStateEquiv",
            "Cslib.Demo.Codec.encSpendReqWire",
            "Cslib.Demo.Codec.encSpendReqWireFields",
            "Cslib.Demo.Codec.encSpendReqWire_apply",
            "Cslib.Demo.Codec.spendReqWireDecoder",
            "Cslib.Demo.Codec.encSplitState",
            "Cslib.Demo.Codec.encSplitStateFields",
            "Cslib.Demo.Codec.decSplitState",
            "Cslib.Demo.Codec.encSigInput",
            "Cslib.Demo.Codec.encSigInputPayload",
            "Cslib.Demo.Codec.encSigInput_apply",
            "Cslib.Demo.Codec.encSigInput_toSum",
            "Cslib.Demo.Codec.encSigInput_toSum_symm",
            "Cslib.Demo.Codec.encSigInput_elim",
            "Cslib.Demo.Codec.decSigInput",
            "Cslib.Demo.Codec.sigInputEquiv",
            "Cslib.Demo.Codec.encGate",
            "Cslib.Demo.Codec.encGatePayload",
            "Cslib.Demo.Codec.encGate_apply",
            "Cslib.Demo.Codec.encGate_toSum",
            "Cslib.Demo.Codec.encGate_elim",
            "Outer.encRootWire",
            "Outer.encRootWireFields",
            "Outer.decRootWire",
            "FieldCollision.dec_structure",
            "FieldCollision.port_equiv",
            "FieldCollision.afterField",
            "Cslib.Demo.Codec.encTruncatedOnly",
            "Cslib.Demo.Codec.after_incomplete_custom",
        ]
        for name in valid:
            with self.subTest(name=name):
                self.assertEqual(self.check(f"`{name}`"), {})
        invalid = ["phantomEnc", "phantomDec", "Cslib.Demo.Codec.Outer.encRootWire"]
        self.assertEqual(list(self.check(" ".join(f"`{n}`" for n in invalid))), invalid)

    def test_results_directory_modules_and_decls_resolve_and_track_removal(self) -> None:
        self.write(
            "CslibFrontierResults/Entries/DemoResult.lean",
            "namespace CslibFrontierResults\ndef demoResultEntry : Nat := 0\nend CslibFrontierResults\n",
        )
        self.assertEqual(
            self.check("`CslibFrontierResults.Entries.DemoResult` `Entries.DemoResult` "
                       "`CslibFrontierResults.demoResultEntry`"),
            {},
        )
        self.git("init", "-q")
        self.git("add", ".")
        self.commit("-m", "with results")
        base = self.git("rev-parse", "HEAD")
        (self.root / "CslibFrontierResults/Entries/DemoResult.lean").unlink()
        found = self.check("`CslibFrontierResults.Entries.DemoResult` `demoResultEntry`", base=base)
        self.assertTrue(found["CslibFrontierResults.Entries.DemoResult"].removed)
        self.assertTrue(found["demoResultEntry"].removed)

    def test_unterminated_comment_does_not_crash_and_local_files_parse_once(self) -> None:
        self.write("CslibFrontier/Demo/Broken.lean", "theorem beforeBroken : True := trivial\n/- open\n")
        # Must not raise ValueError when `masks()` fails on broken syntax.
        found = self.check("`beforeBroken` `Cslib.Demo.Pair`")
        self.assertEqual(list(found), ["beforeBroken"])

        # Local files must be parsed once (merged into `decls` and `local`), not twice.
        with mock.patch.object(cpn, "parse_source", wraps=cpn.parse_source) as spy:
            self.assertEqual(self.check("`Cslib.Demo.Pair` `Cslib.Demo.pair_first_eq`"), {})
        self.assertEqual(spy.call_count, 1)

    def test_adversarial_markdown_and_nested_attr_inputs_stay_linear(self) -> None:
        cases = {
            "unclosed_html": lambda n: "<!--" * (n // 4) + " `foo`",
            "nested_attrs": lambda n: "@[" + "[" * (n // 2) + "]" * (n // 2) + "] theorem f : True := trivial\n",
            "unclosed_attrs": lambda n: "@[" * (n // 2) + " theorem f : True := trivial\n",
            "many_fences": lambda n: "```\n" * (n // 4),
            "inline_bt_then_cm": lambda n: "`a` " * (n // 4) + "<!-- real -->",
            "unclosed_bt_distinct": lambda n: " ".join("`" * (i % 7 + 1) for i in range(n // 5)) + " <!-- real --> `end`",
            "many_cm_then_bt": lambda n: "<!--x-->" * (n // 8) + " `end`",
        }
        for name, make in cases.items():
            t0 = time.perf_counter()
            if "attr" in name:
                cpn.parse_source(make(64_000), cpn.Declarations())
            else:
                cpn.extract_tokens(make(64_000))
            elapsed = time.perf_counter() - t0
            self.assertLess(elapsed, 0.5, f"{name} took {elapsed:.3f}s")

    def test_candidates_skip_non_names(self) -> None:
        skipped = ["h k m + padFn 𝒩", "CslibFrontier/Demo/Basic.lean", "CarterWegman.lean",
                   "0", "c69067ba", "simp", "ε", "trace", "hx", "_leaf_le", "pull_request",
                   "GITHUB_EVENT_PATH",
                   "PRF", "lake build", "mk_all --check", "lint-style", "native_decide", "theorem",
                   "-1", "@[simp]", "x.1", "Y", ".symm", "maxHeartbeats", "linter.style.longLine",
                   "enc_structure", "enc_inductive", "dec_structure", "dec_inductive", "port_equiv"]
        for token in skipped:
            with self.subTest(token=token):
                self.assertFalse(cpn.is_candidate(token))
        kept = ["nonceSignOracle", "IsDiffUniversal", "secureNonceMAC_of_isPRF", "Nodup",
                "List.Nodup", "Cslib.Demo.Pair.first", ".Nodup", "foo_iff.mp", "Nat.succ_le'",
                "_root_.Nat.demo_root", "card_inv_le"]
        for token in kept:
            with self.subTest(token=token):
                self.assertTrue(cpn.is_candidate(token))

    # --- Resolution ---------------------------------------------------------------------------

    def test_declarations_resolve_by_full_name_and_suffix(self) -> None:
        names = ["Cslib.Demo.pair_first_eq", "Demo.pair_first_eq", "pair_first_eq", "Pair",
                 "Cslib.Demo.Pair", "Cslib.Demo", "Demo", "Nat.demo_root", "secureGame",
                 "Cslib.Demo.secureGame", "hidden_helper", "foo_mp", "Demo.foo_mpr"]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in names)), {})

    def test_members_and_generated_names_resolve(self) -> None:
        names = ["Pair.first", "Pair.width", "Pair.second", "Pair.second'", "Pair.toInhabited",
                 "Pair.mk'",
                 "Color.red", "Color.green", "Color.rec", "Pair.ext_iff", "pair_first_eq.eq_1",
                 "nonceGame.go", "foo_iff.mp", "pair_first_eq_apply"]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in names)), {})

    def test_to_additive_translation_and_modules_resolve(self) -> None:
        names = ["Finset.sum_swap_demo", "CslibFrontier.Demo.Basic", "Demo.Basic"]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in names)), {})

    def test_missing_names_are_reported_with_context(self) -> None:
        found = self.check("`nonceSignOracle`, `ghostInDocstring`, `Cslib.Wrong.secureGame`, "
                           "`Pair.third`, `padFn` and `nonceGame`.")
        self.assertEqual(list(found), ["nonceSignOracle", "ghostInDocstring",
                                       "Cslib.Wrong.secureGame", "Pair.third", "padFn"])
        self.assertEqual(found["nonceSignOracle"].mentions, 0)
        self.assertEqual(found["ghostInDocstring"].mentions, 1)
        self.assertEqual(found["Cslib.Wrong.secureGame"].declared_as, ["Cslib.Demo.secureGame"])
        self.assertEqual(found["padFn"].mentions, 1)
        self.assertIn("not found in any source file", found["nonceSignOracle"].note(None))
        self.assertIn("did you mean `Cslib.Demo.secureGame`",
                      found["Cslib.Wrong.secureGame"].note(None))

    def test_parent_projections_resolve_from_the_structure_file(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.write("CslibFrontier/Parent.lean", "class Base (α : Type) where\n  base : α\n")
        self.write("CslibFrontier/Child.lean",
                   "structure Pair (α : Type) extends Base α where\n  first : α\n")
        self.assertEqual(self.check("`Pair.toBase`"), {})
        self.assertEqual(list(self.check("`Pair.toNotAThing`")), ["Pair.toNotAThing"])

    def test_hypothesis_shaped_names(self) -> None:
        found = self.check("`hasCollision_of_le`, `hfA`, `h_le`, `hasNothing`, `hFoo`")
        self.assertEqual(list(found), ["hasNothing", "hFoo"])

    def test_generated_names_read_the_head_only_when_needed(self) -> None:
        self.assertEqual(cpn.search_words("Nat.succ_le_of_lt"), {"succ_le_of_lt"})
        self.assertEqual(cpn.head_words("Nat.succ_le_of_lt"), set())
        self.assertEqual(cpn.head_words("Pair.mk"), {"Pair"})
        self.assertEqual(cpn.head_words("foo_iff.mp"), {"foo_iff"})

    def test_python_script_names_resolve(self) -> None:
        self.write(
            "scripts/check_demo.py",
            "DEMO_CONST = 1\n\n"
            "class Proof:\n"
            "    HEADER = 'demo'\n"
            "    removed: bool = False\n"
            "    def note(self):\n"
            "        pass\n\n"
            "def changed_files():\n"
            "    pass\n",
        )
        self.write(
            "scripts/ci/other_tool.py",
            "class Line:\n"
            "    def other_method(self):\n"
            "        pass\n\n"
            "def other_fn():\n"
            "    pass\n\n"
            'LEAN_FIXTURE = """\ndef FakeLeanDecl : Nat := 0\n"""\n',
        )
        valid = [
            "check_demo",
            "scripts.check_demo",
            "check_demo.changed_files",
            "scripts.check_demo.changed_files",
            "changed_files",
            "check_demo.DEMO_CONST",
            "Proof",
            "Proof.HEADER",
            "check_demo.Proof.HEADER",
            "Proof.note",
            "Proof.removed",
            "check_demo.Proof.note",
            "ci.other_tool",
            "ci.other_tool.other_fn",
            "Line.other_method",
        ]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in valid)), {})
        invalid = [
            "check_demo.missing_fn",
            "Proof.Line",
            "Line.HEADER",
            "check_demo.other_fn",
            "Proof.other_method",
            "Proof.changed_files",
            "FakeLeanDecl",
        ]
        self.assertEqual(list(self.check(" ".join(f"`{n}`" for n in invalid))), invalid)

    def test_mutual_blocks_and_multiline_strings_preserve_declarations_and_namespaces(self) -> None:
        self.write(
            "CslibFrontier/Demo/Mutual.lean",
            "namespace Cslib.Demo.Mut\n\n"
            "mutual\n"
            "  /-- First mutually recursive def. -/\n"
            "  def alpha : Nat → Nat\n"
            "    | 0 => 0\n"
            "    | n + 1 => beta n\n\n"
            "  @[simp]\n"
            "  def beta : Nat → Nat\n"
            "    | 0 => 1\n"
            "    | n + 1 => alpha n\n\n"
            "  theorem gamma_eq : alpha 0 = 0 := rfl\n"
            "end\n\n"
            "mutual\n"
            "  def withWhere (n : Nat) : Nat := go n\n"
            "  where\n"
            "    go (k : Nat) : Nat := k\n"
            "  def afterWhere : Nat := 0\n"
            "end\n\n"
            'def fixture : String := "line 1\nend Cslib.Demo.Mut\n"\n'
            "def afterFixture : Nat := 0\n\n"
            "end Cslib.Demo.Mut\n",
        )
        names = [
            "Cslib.Demo.Mut.alpha",
            "Cslib.Demo.Mut.beta",
            "Cslib.Demo.Mut.gamma_eq",
            "Cslib.Demo.Mut.withWhere",
            "Cslib.Demo.Mut.withWhere.go",
            "Cslib.Demo.Mut.afterWhere",
            "Cslib.Demo.Mut.fixture",
            "Cslib.Demo.Mut.afterFixture",
        ]
        self.assertEqual(self.check(" ".join(f"`{n}`" for n in names)), {})

    def test_dotted_namespace_partial_and_full_end(self) -> None:
        self.write(
            "CslibFrontier/Demo/NestedNS.lean",
            "namespace A.B\n"
            "def f : Nat := 0\n"
            "section X.Y\n"
            "def mid : Nat := 1\n"
            "end X.Y\n"
            "end B\n"
            "def g : Nat := 2\n"
            "end A\n"
            "namespace C.D\n"
            "def h : Nat := 3\n"
            "end C.D\n"
            "def top_decl : Nat := 4\n",
        )
        self.assertEqual(
            self.check("`A.B.f` `A.B.mid` `A.g` `C.D.h` `top_decl`"),
            {},
        )
        self.assertEqual(list(self.check("`A.B.g` `C.top_decl`")), ["A.B.g", "C.top_decl"])

    def test_guillemet_sections_and_open_in_mutual_preserve_namespace_stack(self) -> None:
        self.write(
            "CslibFrontier/Demo/GuillemetScope.lean",
            "namespace A.B\n"
            "section «Foo.»\n"
            "def x1 : Nat := 1\n"
            "end «Foo.»\n"
            "section «!.!»\n"
            "def x2 : Nat := 2\n"
            "end «!.!»\n"
            "section Foo'\n"
            "def x3 : Nat := 3\n"
            "end Foo'\n"
            "open Nat in mutual\n"
            "  def m1 : Nat := 4\n"
            "  def m2 : Nat := 5\n"
            "end\n"
            "def y : Nat := 6\n"
            "end A.B\n",
        )
        self.assertEqual(
            self.check("`A.B.x1` `A.B.x2` `A.B.x3` `A.B.m1` `A.B.m2` `A.B.y`"),
            {},
        )
        self.assertEqual(list(self.check("`A.y`")), ["A.y"])

    def test_python_search_matches_ripgrep(self) -> None:
        text = "`Cslib.Demo.Pair.first` `nonceSignOracle` `Color.red`"
        with mock.patch.object(cpn.shutil, "which", return_value=None):
            fallback = self.check(text)
        self.assertEqual(list(fallback), ["nonceSignOracle"])
        self.assertEqual(list(self.check(text)), ["nonceSignOracle"])

    def test_comments_are_not_declarations(self) -> None:
        self.write("CslibFrontier/Demo/Commented.lean",
                   "/- theorem inBlock : True := trivial -/\n-- theorem inLine : True := trivial\n"
                   "/-- doc\ntheorem inDoc : True := trivial -/\n"
                   "theorem real_decl : True := trivial\n")
        self.assertEqual(list(self.check("`inBlock` `inLine` `inDoc` `real_decl`")),
                         ["inBlock", "inLine", "inDoc"])

    def test_comment_delimiters_in_literals_preserve_following_declarations(self) -> None:
        literals = ['"/-"', '"--"', '"-/"', 'r#"/- nested -- -/"#', "'/'", "'-'"]
        for literal in literals:
            with self.subTest(literal=literal):
                decls = cpn.Declarations()
                cpn.parse_source(
                    "namespace Sample\n"
                    f"def marker := {literal}\n"
                    "/- outer /- nested -/ comment -/\n"
                    "def after_marker : Nat := 0\nend Sample\n", decls)
                self.assertTrue(decls.declared("Sample.after_marker"))

    def test_comment_masking_preserves_syntax_keyword_literals(self) -> None:
        decls = cpn.Declarations()
        cpn.parse_source('syntax "demo_keyword" : tactic\n', decls)
        self.assertIn("demo_keyword", decls.keywords)

    def test_enc_structure_names_find_the_command_individually(self) -> None:
        self.write("CslibFrontier/Crypto/VOLE/Encoding.lean", ENCODINGS)
        for name in ENCODING_NAMES:
            with self.subTest(name=name):
                self.assertEqual(self.check(f"`{name}`"), {})
        self.assertEqual(cpn.search_words("Native.encViewFields"),
                         {"encViewFields", "encView"})
        self.assertEqual(list(self.check("`Native.encViewFieldz`")), ["Native.encViewFieldz"])

    def test_enc_structure_ignores_comments_literals_and_ordinary_defs(self) -> None:
        self.write("CslibFrontier/Demo/Encoding.lean", '''\
/- enc_structure commentedEncoder : Pair where -/
def text : String := r#"
enc_structure literalEncoder : Pair where
"#
def ordinaryEncoder : Nat := 0
''')
        names = ["commentedEncoder", "literalEncoder", "literalEncoderFields",
                 "ordinaryEncoderFields"]
        self.assertEqual(list(self.check(" ".join(f"`{name}`" for name in names))), names)

    def test_enc_structure_root_name_ignores_the_current_namespace(self) -> None:
        self.write("CslibFrontier/Demo/Encoding.lean", "namespace Inner\n"
                   "enc_structure _root_.Outer.encPair : Pair where\n"
                   "  first : encUnary\nend Inner\n")
        for name in ["Outer.encPair", "Outer.encPairFields", "Outer.encPair_apply"]:
            self.assertEqual(self.check(f"`{name}`"), {})
        self.assertEqual(list(self.check("`Inner.Outer.encPairFields`")),
                         ["Inner.Outer.encPairFields"])

    def test_enc_structure_field_is_not_a_command(self) -> None:
        self.write("CslibFrontier/Demo/State.lean", "structure ToolState where\n"
                   "  enc_structure : Nat\n  next : Nat\n")
        self.assertEqual(list(self.check("`ToolState.enc_structure` `ToolState.next` "
                                         "`nextFields`")), ["nextFields"])

    def test_enc_structure_multiple_fields_preserve_the_member_context(self) -> None:
        self.write("CslibFrontier/Demo/State.lean", "structure ToolState where\n"
                   "  enc_structure next : Nat\n  tail : Nat\n")
        self.assertEqual(list(self.check("`ToolState.enc_structure` `ToolState.next` "
                                         "`ToolState.tail` `nextFields`")), ["nextFields"])

    def test_enc_structure_continued_field_preserves_following_fields(self) -> None:
        self.write("CslibFrontier/Demo/State.lean", "structure ToolState where\n"
                   "  enc_structure\n    : Nat\n  next : Nat\n")
        self.assertEqual(list(self.check("`ToolState.next` `nextFields`")), ["nextFields"])

    def test_enc_structure_in_a_quoted_body_is_not_a_declaration(self) -> None:
        self.write("CslibFrontier/Demo/Quotation.lean", "def quotedCommand := by\n"
                   "  exact `(command|\n"
                   "    enc_structure phantomEncoder : Share where\n"
                   "      key : encUnary)\n")
        names = ["phantomEncoder", "phantomEncoderFields", "phantomEncoder_apply"]
        self.assertEqual(list(self.check(" ".join(f"`{name}`" for name in names))), names)

    # --- Base revision and CLI ----------------------------------------------------------------

    def _git_env(self) -> dict[str, str]:
        return {
            **os.environ,
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_AUTHOR_NAME": "t",
            "GIT_AUTHOR_EMAIL": "t@t",
            "GIT_COMMITTER_NAME": "t",
            "GIT_COMMITTER_EMAIL": "t@t",
        }

    def git(self, *args: str) -> str:
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True,
                              text=True, env=self._git_env()).stdout.strip()

    def commit(self, *args: str) -> None:
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false",
                 "commit", "-q", *args)

    def test_names_removed_by_the_change_are_recognized(self) -> None:
        self.git("init", "-q")
        self.git("config", "color.ui", "always")
        self.commit("--allow-empty", "-m", "root")
        self.write("CslibFrontier/Demo/Old.lean",
                   "namespace Cslib.Old\ntheorem old_lemma : True := trivial\nend Cslib.Old\n")
        self.git("add", ".")
        self.commit("-m", "base")
        base = self.git("rev-parse", "HEAD")
        (self.root / "CslibFrontier/Demo/Old.lean").unlink()
        found = self.check(
            "Removes `Cslib.Old.old_lemma` and `CslibFrontier.Demo.Old` (`Demo.Old`); "
            "adds `brandNew`.",
            base=base,
        )
        self.assertTrue(found["Cslib.Old.old_lemma"].removed)
        self.assertTrue(found["CslibFrontier.Demo.Old"].removed)
        self.assertTrue(found["Demo.Old"].removed)
        self.assertFalse(found["brandNew"].removed)
        report = cpn.Report(
            ["Cslib.Old.old_lemma", "CslibFrontier.Demo.Old", "Demo.Old", "brandNew"],
            list(found.values()),
            base,
        )
        self.assertEqual([f.token for f in report.unexplained], ["brandNew"])
        # Deleted module name passes `--strict` when compared against `base`.
        body_file = self.root / "pr.md"
        body_file.write_text("Deletes `CslibFrontier.Demo.Old` and `Demo.Old`.", encoding="utf-8")
        with redirect_stdout(io.StringIO()):
            self.assertEqual(
                cpn.main(["--file", str(body_file), "--strict", "--no-core", "--root",
                          str(self.root), "--base", base], root=self.root),
                0,
            )

    def test_enc_structure_replacement_does_not_report_generated_names_removed(self) -> None:
        path = "CslibFrontier/Crypto/VOLE/Encoding.lean"
        self.write(path, "namespace Cslib.Crypto.VOLE\n"
                   "def Native.encShare := 0\ndef Native.encView := 0\n"
                   "abbrev Native.encViewFields := Nat\n"
                   "theorem Native.encShare_apply : True := trivial\n"
                   "theorem Native.encView_apply : True := trivial\n"
                   "def Native.legacyEncoder := 0\nend Cslib.Crypto.VOLE\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.commit("-m", "handwritten encodings")
        base = self.git("rev-parse", "HEAD")
        self.write(path, ENCODINGS)
        names = ENCODING_NAMES + ["Native.legacyEncoder", "Native.encViewFieldz"]
        found = self.check(" ".join(f"`{name}`" for name in names), base=base)
        self.assertEqual(list(found), ["Native.legacyEncoder", "Native.encViewFieldz"])
        self.assertTrue(found["Native.legacyEncoder"].removed)
        self.assertFalse(found["Native.encViewFieldz"].removed)

    def test_cli_event_payload_strict_and_github_summary(self) -> None:
        event = self.root / "event.json"
        event.write_text(json.dumps({"pull_request": {"body": "Adds `nonceSignOracle`."}}),
                         encoding="utf-8")
        summary = self.root / "summary.md"
        out = io.StringIO()
        with mock.patch.dict(cpn.os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                redirect_stdout(out):
            code = cpn.main(["--event", str(event), "--github", "--no-core", "--root",
                             str(self.root), "--base", "HEAD"], root=self.root)
        self.assertEqual(code, 0)
        self.assertIn("::notice title=PR description names::", out.getvalue())
        self.assertIn("`nonceSignOracle`: not found in any source file", summary.read_text())
        with redirect_stdout(io.StringIO()):
            self.assertEqual(cpn.main(["--event", str(event), "--strict", "--no-core", "--root",
                                       str(self.root)], root=self.root), 1)
        clean = self.root / "clean.md"
        clean.write_text("Adds `Cslib.Demo.Pair`.", encoding="utf-8")
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(cpn.main(["--file", str(clean), "--strict", "--no-core", "--root",
                                       str(self.root)], root=self.root), 0)
        self.assertIn("All 1 backticked names", out.getvalue())

    def test_fetch_deps_skips_network_when_local_sources_resolve_all_tokens(self) -> None:
        with mock.patch.object(cpn, "fetch_dependency_sources") as fetch:
            report = cpn.check("Uses `Cslib.Demo.Pair` and `Cslib.Demo.pair_first_eq`.",
                               self.root, core=False, fetch_deps=True)
        self.assertEqual(report.findings, [])
        fetch.assert_not_called()

    def test_fetch_deps_resolves_manifest_packages_and_core_sources_and_skips_bad_entries(self) -> None:
        def make_git_repo(rel: str, files: dict[str, str], tag: str | None = None) -> tuple[str, str]:
            repo = self.root / rel
            repo.mkdir(parents=True)
            for path, content in files.items():
                target = repo / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(content, encoding="utf-8")
            env = self._git_env()
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, env=env)
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "init"],
                           cwd=repo, check=True, env=env)
            rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True,
                                          env=env).strip()
            if tag:
                subprocess.run(
                    ["git", "-c", "tag.gpgSign=false", "-c", "tag.forceSignAnnotated=false",
                     "tag", tag],
                    cwd=repo, check=True, env=env,
                )
            return repo.as_uri(), rev

        pkg_url, pkg_rev = make_git_repo(
            "remotes/extpkg",
            {"ExtPkg/Basic.lean": "namespace ExtPkg\ntheorem ext_bridge : True := trivial\nend ExtPkg\n"},
        )
        sub_url, sub_rev = make_git_repo(
            "remotes/subpkg",
            {"nested/SubPkg/Basic.lean": "namespace SubPkg\ntheorem sub_bridge : True := trivial\nend SubPkg\n",
             "outside/Ignored.lean": "namespace Ignored\ntheorem not_in_subdir : True := trivial\nend Ignored\n"},
        )
        core_url, _ = make_git_repo(
            "remotes/lean4",
            {"src/Init/CoreDemo.lean": "namespace Init\ntheorem core_refl : True := trivial\nend Init\n"},
            tag="v4.99.0-test",
        )
        manifest = {
            "version": "1.3.0",
            "packages": [
                42,
                {"type": "git", "name": "nonsub", "url": pkg_url, "rev": pkg_rev, "subDir": 123},
                {"type": "git", "name": "listsub", "url": pkg_url, "rev": pkg_rev, "subDir": ["nested"]},
                {"type": "git", "name": "extpkg", "url": pkg_url, "rev": pkg_rev, "subDir": None},
                {"type": "git", "name": "extpkg", "url": pkg_url, "rev": pkg_rev, "subDir": "../escape"},
                {"type": "git", "name": "subpkg", "url": sub_url, "rev": sub_rev, "subDir": "nested"},
                {"type": "git", "name": "../escape", "url": pkg_url, "rev": pkg_rev, "subDir": None},
                {"type": "git", "name": "badrev", "url": pkg_url, "rev": "not-a-sha", "subDir": None},
                {"type": "git", "name": "badurl", "url": "-oProxyCommand=evil", "rev": pkg_rev, "subDir": None},
            ],
        }
        (self.root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.99.0-test\n", encoding="utf-8")
        body = ("Combines `Cslib.Demo.Pair`, `ExtPkg.ext_bridge`, `SubPkg.sub_bridge`, "
                "`Init.core_refl`, `Ignored.not_in_subdir`, and `missingSlip`.")
        with mock.patch.object(cpn.shutil, "which", side_effect=lambda cmd: None if cmd == "lean"
                               else shutil_which(cmd)), \
                mock.patch.dict(cpn.os.environ, {"LEAN_CORE_GIT_URL": core_url}):
            without_fetch = cpn.check(body, self.root, core=True, fetch_deps=False)
            with_fetch = cpn.check(body, self.root, core=True, fetch_deps=True)
        self.assertEqual([f.token for f in without_fetch.findings],
                         ["ExtPkg.ext_bridge", "SubPkg.sub_bridge", "Init.core_refl",
                          "Ignored.not_in_subdir", "missingSlip"])
        self.assertEqual([f.token for f in with_fetch.findings],
                         ["Ignored.not_in_subdir", "missingSlip"])

        for malformed in ('{"packages": 123}', '{"packages": null}', '[]', '{not-json'):
            with self.subTest(malformed=malformed):
                (self.root / "lake-manifest.json").write_text(malformed, encoding="utf-8")
                with mock.patch.object(cpn.shutil, "which", side_effect=lambda cmd: None if cmd == "lean"
                                       else shutil_which(cmd)):
                    report = cpn.check("Uses `Cslib.Demo.Pair` and `missingSlip`.",
                                       self.root, core=False, fetch_deps=True)
                self.assertEqual([f.token for f in report.findings], ["missingSlip"])

    def test_indexes_registered_simp_grind_label_attrs_and_aesop_rule_sets(self) -> None:
        (self.root / "CslibFrontier" / "AttrInit.lean").write_text(
            "namespace Cslib.Demo\n"
            "register_simp_attr enc_simps\n"
            "register_grind_attr demo_grind_attr \"docs\"\n"
            "register_label_attr demo_label\n"
            "declare_aesop_rule_sets [OraclePPT, PolyTime] (default := true)\n"
            "declare_aesop_rule_sets [\n"
            "  MultiLineRuleA,\n"
            "  MultiLineRuleB\n"
            "]\n"
            "end Cslib.Demo\n",
            encoding="utf-8",
        )
        body = (
            "Uses `enc_simps`, `Cslib.Demo.enc_simps`, `demo_grind_attr`, `demo_label`, "
            "`OraclePPT`, `PolyTime`, `MultiLineRuleA`, `MultiLineRuleB`, and `missing_attr`."
        )
        report = cpn.check(body, self.root, core=False)
        self.assertEqual([f.token for f in report.findings], ["missing_attr"])


shutil_which = cpn.shutil.which


if __name__ == "__main__":
    unittest.main()
