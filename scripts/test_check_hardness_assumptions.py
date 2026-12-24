"""Unit tests for scripts/check_hardness_assumptions.py, on synthetic inventories and reader
output and, when Lean is available, on a compiled module (`CompiledFixtureTests`) read by
`scripts/SecurityPremises.lean --assumptions`."""

from __future__ import annotations

from collections.abc import Iterable
import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_hardness_assumptions as c  # noqa: E402

DDH = "Cslib.Crypto.DDH"
ADVICE = "Cslib.Crypto.AdvicePRG"
GENERIC = "Cslib.Crypto.Generic"
KEYS = {"BonehShoup2023", "Gentry2009"}

INVENTORY = """# Inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `DDH` | standard | [BonehShoup2023] Definition 10.8 | Any setup law, `fun x => \\|x\\|`. | — |
| `AdvicePRG` | novel | — | Follows from a non-uniform PRG. | — |
| `Generic` | vocabulary | — | A caller's adversary class. | — |

Text between tables.

| Other | Header |
|---|---|
| `Ignored` | row |
"""


def reading(theorems: dict[str, tuple[str, tuple[str, ...]]],
            docs: dict[str, str] | None = None) -> c.Reading:
    """A reader output: the three assumptions with the given docstrings, and theorems as
    `name -> (docstring, assumptions)`."""
    docs = {DDH: "The DDH assumption ([BonehShoup2023], Definition 10.8).",
            ADVICE: "A PRG against advice. It is novel to this library.",
            GENERIC: "Concrete security.", **(docs or {})}
    r = c.Reading()
    r.assumptions = {n: ("CslibFrontier.Crypto.X", 1, d) for n, d in docs.items()}
    r.theorems = {n: ("CslibFrontier.Crypto.X", 2, d, u) for n, (d, u) in theorems.items()}
    return r


def run(text: str, r: c.Reading, results: Iterable[str] = ()) -> c.Problems:
    rows, errors = c.parse_inventory(text)
    return c.check(rows, errors, r, KEYS, results, pathlib.Path("."))


class ParseTests(unittest.TestCase):
    def test_rows_of_inventory_tables_only(self) -> None:
        rows, errors = c.parse_inventory(INVENTORY)
        self.assertEqual(errors, [])
        self.assertEqual([r.name for r in rows], [DDH, ADVICE, GENERIC])
        self.assertEqual([r.status for r in rows], ["standard", "novel", "vocabulary"])
        self.assertEqual(rows[0].line, 5)

    def test_bars_in_code_spans_do_not_split_cells(self) -> None:
        self.assertEqual(c.cells("| `a | b` | c |"), ["`a | b`", "c"])

    def test_malformed_rows(self) -> None:
        header = "\n".join(INVENTORY.splitlines()[2:4])
        _, errors = c.parse_inventory(header + "\n| `X` | standard | s |\n")
        self.assertIn("expected 5 cells", errors[0])
        _, errors = c.parse_inventory(header + "\n| X | standard | s | r | n |\n")
        self.assertIn("one declaration", errors[0])
        _, errors = c.parse_inventory(header + "\n| `X` | assumed | s | r | n |\n")
        self.assertIn("not one of", errors[0])

    def test_full_names_are_kept(self) -> None:
        header = "\n".join(INVENTORY.splitlines()[2:4])
        rows, _ = c.parse_inventory(header + "\n| `Cslib.Other.X` | vocabulary | — | r | — |\n")
        self.assertEqual(rows[0].name, "Cslib.Other.X")

    def test_cited_keys(self) -> None:
        text = "see [BonehShoup2023], [text][Gentry2009], [BonehShoup2023, Sec. 1] and [Unknown]"
        self.assertEqual(c.cited_keys(text, KEYS), ["BonehShoup2023", "Gentry2009"])
        self.assertEqual(c.cited_keys("[Gentry2009; BonehShoup2023, Definition 10.8]", KEYS),
                         ["Gentry2009", "BonehShoup2023"])

    def test_cited_keys_masks_fences_escapes_and_markdown_links(self) -> None:
        fenced_backtick = "```lean\ndef x := [BonehShoup2023]\n```\nReal [Gentry2009]."
        self.assertEqual(c.cited_keys(fenced_backtick, KEYS), ["Gentry2009"])
        fenced_tilde = "~~~\n[BonehShoup2023]\n~~~\n"
        self.assertEqual(c.cited_keys(fenced_tilde, KEYS), [])
        # Empty fenced code blocks, closing fences longer than the opening fence, and line-initial
        # inline triple-backtick spans (CommonMark §4.5 forbids `` ` `` in backtick info strings)
        # must NOT swallow subsequent citations.
        self.assertEqual(c.cited_keys("```\n```\nReal [BonehShoup2023].", KEYS), ["BonehShoup2023"])
        self.assertEqual(c.cited_keys("~~~\n~~~\nReal [BonehShoup2023].", KEYS), ["BonehShoup2023"])
        self.assertEqual(
            c.cited_keys("```\n[Gentry2009]\n````\nReal [BonehShoup2023].", KEYS),
            ["BonehShoup2023"],
        )
        self.assertEqual(
            c.cited_keys("````\n[Gentry2009]\n```\n[BonehShoup2023]\n````\nReal [Gentry2009].", KEYS),
            ["Gentry2009"],
        )
        self.assertEqual(c.cited_keys("```foo```\nReal [BonehShoup2023].", KEYS), ["BonehShoup2023"])
        self.assertEqual(c.cited_keys(r"escaped \[BonehShoup2023\]", KEYS), [])
        # Non-sources.md Markdown links, nested balanced brackets, angle-bracket destinations with
        # spaces, protocol-relative/root-absolute `sources.md` paths, and titles are not citations.
        self.assertEqual(c.cited_keys("[BonehShoup2023](https://example.com/book)", KEYS), [])
        self.assertEqual(c.cited_keys("[BonehShoup2023](CslibFrontier/Foo.lean)", KEYS), [])
        self.assertEqual(
            c.cited_keys("[notes](https://example.com/[BonehShoup2023])", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[notes](<https://example.com/a [BonehShoup2023]>)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[see [BonehShoup2023]](https://example.com)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[see `]` [BonehShoup2023]](https://example.com)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[BonehShoup2023](https://en.wikipedia.org/wiki/Foo_(bar))", KEYS), [],
        )
        self.assertEqual(c.cited_keys("![BonehShoup2023](diagram.png)", KEYS), [])
        self.assertEqual(c.cited_keys("![BonehShoup2023](../sources.md#bs23)", KEYS), [])
        self.assertEqual(
            c.cited_keys("[BonehShoup2023](https://example.com/sources.md#bs23)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[BonehShoup2023](//evil.com/sources.md#bs23)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[BonehShoup2023](/sources.md#bs23)", KEYS), [],
        )
        # Linked relative `sources.md` citations in `assumptions.md` keep their `[Key]` label,
        # while brackets inside targets or titles remain masked.
        for target in ("../sources.md#bs23", "./sources.md#bs23", "sources.md#bs23",
                       "manual/sources.md#bs23"):
            with self.subTest(target=target):
                self.assertEqual(
                    c.cited_keys(f"[BonehShoup2023]({target}) Definition 10.8", KEYS),
                    ["BonehShoup2023"],
                )
        self.assertEqual(
            c.cited_keys("[notes](../sources.md#[BonehShoup2023])", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys('[notes](../sources.md#bs23 "[BonehShoup2023]")', KEYS), [],
        )
        # CommonMark §6.3: links cannot contain other links (inner link deactivates enclosing
        # non-image `[` openers), whereas images may contain links and links may contain images.
        self.assertEqual(
            c.cited_keys("[a [b](https://a.com) [BonehShoup2023] ](https://b.com)", KEYS),
            ["BonehShoup2023"],
        )
        self.assertEqual(
            c.cited_keys("[a [b](../sources.md#x) [BonehShoup2023] ](https://b.com)", KEYS),
            ["BonehShoup2023"],
        )
        self.assertEqual(
            c.cited_keys("![a [b](https://a.com) [BonehShoup2023]](https://b.com)", KEYS), [],
        )
        self.assertEqual(
            c.cited_keys("[a ![img](x.png) [BonehShoup2023]](https://b.com)", KEYS), [],
        )
        # Unclosed `[` in an earlier paragraph must not swallow citations in later paragraphs.
        self.assertEqual(
            c.cited_keys("Unclosed [ in p1.\n\nReal [BonehShoup2023] and x](https://a.com)", KEYS),
            ["BonehShoup2023"],
        )

    def test_cited_keys_linear_time_on_backtick_and_bracket_stress(self) -> None:
        # Guard against exponential/quadratic blowup on pathological backtick, bracket, or
        # deeply nested link/image inputs.
        for payload in (
            "[" + "`" * 250 + "]",
            "[" + "`a`" * 500 + "]",
            "[" * 1000,
            "[a](" * 500,
            "[a](<" * 500,
            "[" * 2000 + "](x)" * 2000,
            "![" * 2000 + "](x)" * 2000,
            "[" * 2000 + "]((" + ")](" * 2000,
            "![" * 2000 + "[a](x)" * 2000,
        ):
            with self.subTest(prefix=payload[:12], length=len(payload)):
                start = time.perf_counter()
                self.assertEqual(c.cited_keys(payload, KEYS), [])
                elapsed = time.perf_counter() - start
                self.assertLess(elapsed, 0.1)

    def test_first_sentence(self) -> None:
        self.assertEqual(c.first_sentence("**The GMW theorem.** A step."), "**The GMW theorem.**")
        self.assertEqual(c.first_sentence("Uses `a.b`  here.\nNext."), "Uses `a.b` here.")
        self.assertEqual(c.first_sentence("No full stop"), "No full stop")


class CheckTests(unittest.TestCase):
    def test_documented_assumptions_pass(self) -> None:
        r = reading({"Cslib.Crypto.elGamal": ("ElGamal is secure.", (DDH,)),
                     "Cslib.Crypto.AdvicePRG.gmw": ("A step towards [BonehShoup2023].", (ADVICE,))})
        problems = run(INVENTORY, r)
        self.assertEqual(problems.errors, [])
        self.assertEqual(problems.gaps, {s: {} for s in c.SECTIONS})

    def test_unregistered_assumption_fails(self) -> None:
        r = reading({"Cslib.Crypto.thm": ("", ("Cslib.Crypto.LWE",))},
                    {"Cslib.Crypto.LWE": "LWE."})
        self.assertIn("not in the assumptions inventory", run(INVENTORY, r).errors[0])

    def test_rows_must_name_assumptions_and_cite_keys(self) -> None:
        text = INVENTORY.replace("`Generic` | vocabulary | — | A caller's adversary class.",
                                 "`Missing` | standard | Boneh–Shoup | —")
        errors = run(text, reading({})).errors
        self.assertTrue(any("`Missing` is not a named assumption" in e for e in errors))
        self.assertTrue(any("cites no key" in e for e in errors))
        text = INVENTORY.replace("Follows from a non-uniform PRG.", "—")
        self.assertTrue(any("needs its relation" in e for e in run(text, reading({})).errors))
        self.assertTrue(any("registered twice" in e for e in run(
            INVENTORY.replace("| `Generic` |", "| `DDH` |"), reading({})).errors))

    def test_docstring_and_locator_gaps(self) -> None:
        text = INVENTORY.replace("Definition 10.8 |", "Definition 10.8 (locator not verified) |")
        r = reading({}, {DDH: "The DDH assumption.", ADVICE: "A PRG against advice."})
        gaps = run(text, r).gaps
        self.assertEqual(set(gaps["docstrings"]), {DDH, ADVICE})
        self.assertEqual(set(gaps["locators"]), {DDH})

    def test_docstrings_may_cite_with_locators_and_several_keys(self) -> None:
        for doc in ("DDH ([BonehShoup2023, Definition 10.8]).",
                    "DDH [Gentry2009; BonehShoup2023]."):
            self.assertEqual(run(INVENTORY, reading({}, {DDH: doc})).gaps["docstrings"], {}, doc)

    def test_upstream_module_docstring_satisfies_standard_citation_only(self) -> None:
        # Upstream CSLib context module: module docstring citation satisfies a `standard` row.
        r = reading({}, {DDH: "The DDH assumption without a per-declaration key."})
        upstream_mod = "Cslib.Crypto.Primitives.DDH.Defs"
        r.assumptions[DDH] = (upstream_mod, 1, "The DDH assumption without a per-declaration key.")
        r.module_docs[upstream_mod] = "Standard DDH definition following [BonehShoup2023]."
        self.assertEqual(run(INVENTORY, r).gaps["docstrings"], {})

        # Wrong key in the upstream module docstring still fails.
        r.module_docs[upstream_mod] = "Only cites [Gentry2009]."
        self.assertIn(DDH, run(INVENTORY, r).gaps["docstrings"])

        # Local `CslibFrontier.*` modules must still cite the key on the declaration itself.
        r_local = reading({}, {DDH: "The DDH assumption without a per-declaration key."})
        r_local.module_docs["CslibFrontier.Crypto.X"] = "Module cites [BonehShoup2023]."
        self.assertIn(DDH, run(INVENTORY, r_local).gaps["docstrings"])

        # Novel assumptions always require the phrasing on the declaration docstring itself.
        r_novel = reading({}, {ADVICE: "A PRG against advice."})
        r_novel.assumptions[ADVICE] = (upstream_mod, 2, "A PRG against advice.")
        r_novel.module_docs[upstream_mod] = "This module is novel to this library."
        self.assertIn(ADVICE, run(INVENTORY, r_novel).gaps["docstrings"])

    def test_locators_are_checked_for_every_status(self) -> None:
        text = (INVENTORY.replace("| novel | — |", "| novel | [Gentry2009] Section 2 "
                                  "(locator not verified) is the closest source. |")
                .replace("| vocabulary | — |", "| vocabulary | [BonehShoup2023] Section 3 "
                         "(locator not verified) |"))
        self.assertEqual(set(run(text, reading({})).gaps["locators"]), {ADVICE, GENERIC})

    def test_unverified_locator_variants_detected_without_false_hits(self) -> None:
        for marker in (
            "(locators not verified)",
            "(locator not yet verified)",
            "(locator unverified)",
            "(locators unverified)",
            "(locator: unverified)",
            "(locator: not verified)",
            "(unverified locator)",
            "(unverified locators)",
            "(status: unverified)",
            "(status: not verified)",
            "(still unverified)",
            "(still not verified)",
            "(unverified)",
            "(Unverified)",
            "(*unverified*)",
            "(**not verified**)",
            "(`unverified`)",
            "(_not yet verified_)",
            "[unverified]",
            "(not verified)",
            "(not yet verified)",
            "(Locator   Not Verified)",
            "; unverified",
            ", not yet verified",
            ". Unverified.",
            "(previously unverified; locator not verified)",
            '("Unverified locator protocol", p. 12) (locator not verified)',
        ):
            with self.subTest(marker=marker):
                sep = "" if marker.startswith(".") else " "
                text = INVENTORY.replace("Definition 10.8 |", f"Definition 10.8{sep}{marker} |")
                rows, errs = c.parse_inventory(text)
                self.assertEqual(errs, [])
                r = reading({})
                probs = c.check(rows, errs, r, KEYS, (), pathlib.Path("."))
                self.assertIn(DDH, probs.gaps["locators"])
                exported = c.json_report("report", rows, r, KEYS, probs,
                                         {s: {} for s in c.SECTIONS})
                by_name = {a["name"]: a for a in exported["assumptions"]}
                self.assertFalse(by_name[DDH]["locator_verified"])
        for verified in (
            "Definition 10.8 (verified at primary source)",
            "Definition 10.8 (reverified in v0.6)",
            "Definition 10.8 (previously unverified; verified in #123)",
            "Definition 10.8 (previously *unverified*; verified in #123)",
            "Definition 10.8 (verified; not verified by automation)",
            "Definition 10.8 (verified; still not verified by automation)",
            "Definition 10.8 (verified, not unverified)",
            'Definition 10.8 ("Unverified key registration")',
            'Section 3 ("Unverified locator protocol", p. 12)',
            "Definition 10.8 (no longer an unverified locator)",
            "Definition 10.8 (was an unverified locator; verified in #123)",
            "Definition 10.8 (was unverified locator; verified in #123)",
            "Definition 10.8 (previously unverified locator; verified in #123)",
            "Definition 10.8 (verified; not an unverified locator)",
            "Definition 10.8 (semi-unverified)",
            "Definition 10.8 (see `Foo.unverified`)",
        ):
            with self.subTest(verified=verified):
                text = INVENTORY.replace("Definition 10.8 |", f"{verified} |")
                rows, errs = c.parse_inventory(text)
                self.assertEqual(errs, [])
                probs = c.check(rows, errs, reading({}), KEYS, (), pathlib.Path("."))
                self.assertEqual(probs.gaps["locators"], {})
                exported = c.json_report("report", rows, reading({}), KEYS, probs,
                                         {s: {} for s in c.SECTIONS})
                by_name = {a["name"]: a for a in exported["assumptions"]}
                self.assertTrue(by_name[DDH]["locator_verified"])

    def test_multiple_novel_assumptions_on_one_theorem_are_aggregated(self) -> None:
        extra = "Cslib.Crypto.ExtraNovel"
        inv = INVENTORY.replace(
            "| `AdvicePRG` | novel | — | Follows from a non-uniform PRG. | — |\n",
            "| `AdvicePRG` | novel | — | Follows from a non-uniform PRG. | — |\n"
            "| `ExtraNovel` | novel | — | Also novel. | — |\n",
        )
        r = reading(
            {"Cslib.Crypto.combo_thm": ("**The Combo Theorem** [BonehShoup2023].", (ADVICE, extra))},
            {extra: "An extra assumption that is novel to this library."},
        )
        probs = run(inv, r)
        self.assertEqual(probs.errors, [])
        gaps = probs.gaps["headlines"]
        msg = gaps["Cslib.Crypto.combo_thm"]
        self.assertIn("`AdvicePRG`", msg)
        self.assertIn("`ExtraNovel`", msg)
        self.assertIn("name does not mention `AdvicePRG`", msg)
        self.assertIn("name does not mention `ExtraNovel`", msg)

    def test_premises_named_like_vocabulary_need_rows(self) -> None:
        keys = "Cslib.Crypto.KeysIndistinguishable"
        r = reading({"Cslib.Crypto.scheme_secure": ("Secure.", (keys, GENERIC))},
                    {keys: "The keys are indistinguishable from ideal ones."})
        errors = run(INVENTORY, r).errors
        self.assertEqual(len(errors), 1)
        self.assertIn("`KeysIndistinguishable`", errors[0])
        self.assertIn("not in the assumptions inventory", errors[0])

    def test_theorems_on_novel_assumptions_name_them_and_are_steps(self) -> None:
        r = reading({"Cslib.Crypto.PseudorandomGenerator.gmw": ("GMW [BonehShoup2023].",
                                                               (ADVICE,)),
                     "Cslib.Crypto.gmw_of_advicePRG": ("GMW [BonehShoup2023].", (ADVICE,)),
                     "Cslib.Crypto.AdvicePRG.helper": ("No citation.", (ADVICE,))})
        gaps = run(INVENTORY, r).gaps["headlines"]
        self.assertIn("name does not mention", gaps["Cslib.Crypto.PseudorandomGenerator.gmw"])
        self.assertIn("does not open as a step", gaps["Cslib.Crypto.gmw_of_advicePRG"])
        self.assertNotIn("Cslib.Crypto.AdvicePRG.helper", gaps)

    def test_the_step_test_reads_the_first_sentence(self) -> None:
        docs = {
            # A later "steps" does not make a headline a step.
            "zk_of_advicePRG": "**The GMW theorem** [BonehShoup2023]: the simulator's steps are "
                               "polynomial.",
            # A named theorem without a bibliography key is still a cited result.
            "zk2_of_advicePRG": "**The GMW theorem**: every NP language has a proof.",
            "zk3_of_advicePRG": "**Soundness-amplified GMW theorem under `AdvicePRG`.** A step.",
            # A bold title names a result even without the word "theorem".
            "zk4_of_advicePRG": "**Soundness-amplified GMW for NP relations.** Every relation.",
            "step_of_advicePRG": "A step towards [BonehShoup2023], Section 20.1, not that result.",
            "helper_of_advicePRG": "Algebraic helper, not a security theorem [BonehShoup2023].",
            "original_of_advicePRG": "An original consequence of `AdvicePRG`.",
        }
        r = reading({f"Cslib.Crypto.{n}": (d, (ADVICE,)) for n, d in docs.items()})
        gaps = run(INVENTORY, r).gaps["headlines"]
        self.assertEqual({n.removeprefix("Cslib.Crypto.") for n in gaps},
                         {"zk_of_advicePRG", "zk2_of_advicePRG", "zk3_of_advicePRG",
                          "zk4_of_advicePRG"})

    def test_results_inventory_never_lists_a_novel_assumption(self) -> None:
        r = reading({"Cslib.Crypto.AdvicePRG.gmw": ("", (ADVICE,)),
                     "Cslib.Crypto.elGamal": ("", (DDH,))})
        results = {"Cslib.Crypto.AdvicePRG.gmw", "Cslib.Crypto.elGamal"}
        errors = run(INVENTORY, r, results).errors
        self.assertEqual(len(errors), 1)
        self.assertIn("results inventory lists `AdvicePRG.gmw`", errors[0])

    def test_exported_result_theorems_enforces_resolved_names(self) -> None:
        manifest = {
            "schema_version": 1,
            "results": [
                {"id": "elgamal", "theorems": ["Cslib.Crypto.elGamal"], "corollaries": []},
                {
                    "id": "gmw",
                    "theorems": ["Cslib.Crypto.AdvicePRG.gmw"],
                    "corollaries": ["Cslib.Crypto.AdvicePRG.cor"],
                },
            ],
        }
        resolved = c.exported_result_theorems(manifest)
        self.assertEqual(
            resolved,
            {"Cslib.Crypto.elGamal", "Cslib.Crypto.AdvicePRG.gmw", "Cslib.Crypto.AdvicePRG.cor"},
        )
        r = reading({"Cslib.Crypto.AdvicePRG.gmw": ("", (ADVICE,)),
                     "Cslib.Crypto.AdvicePRG.cor": ("", (ADVICE,)),
                     "Cslib.Crypto.elGamal": ("", (DDH,))})
        errors = run(INVENTORY, r, resolved).errors
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("results inventory lists `AdvicePRG.gmw`" in e for e in errors))
        self.assertTrue(any("results inventory lists `AdvicePRG.cor`" in e for e in errors))
        for bad in (
            {"schema_version": 1, "results": "bad"},
            {"schema_version": 1, "results": [{"id": "x", "theorems": ["A"], "corollaries": "bad"}]},
            {"schema_version": 1, "results": [{"id": "x", "theorems": ["A"], "corollaries": [""]}]},
            {"schema_version": 1, "results": [{"id": "x", "theorems": ["A"], "corollaries": [1]}]},
        ):
            with self.assertRaises(ValueError):
                c.exported_result_theorems(bad)

    def test_nonvacuity_links(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            (base / "Test.lean").write_text(
                "theorem not_ddh : True := trivial\n"
                "theorem not_ddh' : True := trivial\n"
                "theorem not_ddh! : True := trivial\n"
                "theorem only_primed' : True := trivial\n"
                "theorem double_primed'' : True := trivial\n",
                encoding="utf-8",
            )
            row = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean) `not_ddh`", 1)
            self.assertEqual(c.nonvacuity_errors(row, base), [])
            # Line anchors (`#L...`) strip cleanly before file resolution.
            row_anchor = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean#L2-L4) `not_ddh'`", 1)
            self.assertEqual(c.nonvacuity_errors(row_anchor, base), [])
            # Primed and `!`-suffixed Lean identifiers match exact identifier boundaries.
            row_bang = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean#L3) `Ns.not_ddh!`", 1)
            self.assertEqual(c.nonvacuity_errors(row_bang, base), [])
            # Negative boundary checks: `only_primed` must NOT match `only_primed'`, and
            # `double_primed'` must NOT match `double_primed''`.
            row_unprimed = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean) `only_primed`", 1)
            self.assertIn("not in the linked files", c.nonvacuity_errors(row_unprimed, base)[0])
            row_one_prime = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean) `double_primed'`", 1)
            self.assertIn("not in the linked files", c.nonvacuity_errors(row_one_prime, base)[0])
            row = c.Row(DDH, "standard", "", "", "[Test.lean](Test.lean) `not_cdh`", 1)
            self.assertIn("not in the linked files", c.nonvacuity_errors(row, base)[0])
            row = c.Row(DDH, "standard", "", "", "[Gone.lean](Gone.lean)", 1)
            self.assertIn("does not exist", c.nonvacuity_errors(row, base)[0])
            row_bare_anchor = c.Row(DDH, "standard", "", "", "[Anchor](#L1)", 1)
            self.assertIn("does not exist", c.nonvacuity_errors(row_bare_anchor, base)[0])


class BaselineTests(unittest.TestCase):
    def test_new_stale_and_unjustified_entries(self) -> None:
        problems = c.Problems([], {"docstrings": {DDH: "no citation"}, "locators": {},
                                   "headlines": {}})
        baseline = {"docstrings": {}, "locators": {ADVICE: ""}, "headlines": {}}
        new, stale, unjustified = problems.baseline_differences(baseline)
        self.assertEqual(new, [("docstrings", DDH, "no citation")])
        self.assertEqual(stale, [("locators", ADVICE)])
        self.assertEqual(unjustified, [("locators", ADVICE)])

    def test_text_round_trips_one_entry_per_line(self) -> None:
        baseline = {"docstrings": {DDH: "why", ADVICE: "because"}, "locators": {},
                    "headlines": {"Cslib.Crypto.t": "step"}}
        text = c.baseline_text(baseline)
        self.assertEqual(json.loads(text), baseline)
        self.assertIn(f'  "{ADVICE}": "because",\n', text)


class JsonExportTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name)
        self.inv_file = self.tmp / "assumptions.md"
        self.inv_file.write_text(INVENTORY, encoding="utf-8")
        self.bib_file = self.tmp / "references.bib"
        self.bib_file.write_text(
            "@book{BonehShoup2023, title={T}, year={2023}}\n"
            "@phdthesis{Gentry2009, title={T}, year={2009}}\n",
            encoding="utf-8",
        )
        self.base_file = self.tmp / "baseline.json"
        r = reading({
            "Cslib.Crypto.elGamal": ("ElGamal is secure.", (DDH,)),
            "Cslib.Crypto.AdvicePRG.step": ("A step towards [BonehShoup2023].", (ADVICE,)),
        })
        for patcher in (
            mock.patch.object(c, "INVENTORY", self.inv_file),
            mock.patch.object(c, "BIBLIOGRAPHY", self.bib_file),
            mock.patch.object(c, "scan", return_value=r),
            mock.patch.object(c, "registered_result_theorems", return_value={"Cslib.Crypto.elGamal"}),
        ):
            patcher.start()
            self.addCleanup(patcher.stop)

    def test_json_and_summary_json_export_assumptions_theorems_and_stale_entries(self) -> None:
        self.base_file.write_text(
            c.baseline_text({"docstrings": {}, "locators": {DDH: "resolved gap"}, "headlines": {}}),
            encoding="utf-8",
        )
        json_path = self.tmp / "assumptions.json"
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main([
                "--no-build-check", "--baseline", str(self.base_file),
                "--report", "--json", str(json_path), "--summary-json",
            ])
        self.assertEqual((code, err.getvalue()), (0, ""))
        summary = json.loads(out.getvalue())
        self.assertFalse(summary["ok"])
        self.assertEqual(summary["registered_assumptions"], 3)
        self.assertEqual(summary["status_counts"], {"standard": 1, "novel": 1, "vocabulary": 1})
        self.assertEqual(summary["theorems_with_assumptions"], 2)
        self.assertEqual(summary["stale_baseline_count"], 1)
        self.assertEqual(summary["stale_baseline"][0]["short_name"], "DDH")

        full = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(full["schema_version"], 1)
        by_name = {a["name"]: a for a in full["assumptions"]}
        self.assertEqual(by_name[DDH]["theorems"], ["Cslib.Crypto.elGamal"])
        self.assertEqual(by_name[DDH]["cited_keys"], ["BonehShoup2023"])
        self.assertTrue(by_name[DDH]["locator_verified"])
        thms = {t["name"]: t for t in full["theorems"]}
        self.assertTrue(thms["Cslib.Crypto.elGamal"]["in_results_registry"])
        self.assertFalse(thms["Cslib.Crypto.AdvicePRG.step"]["in_results_registry"])
        self.assertEqual(full["differences"]["stale_baseline"][0]["why"], "resolved gap")

        # In enforce mode, the stale entry still fails with exit code 1 while emitting pure JSON.
        out2, err2 = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out2), contextlib.redirect_stderr(err2):
            code2 = c.main(["--no-build-check", "--baseline", str(self.base_file), "--summary-json"])
        self.assertEqual(code2, 1)
        self.assertFalse(json.loads(out2.getvalue())["ok"])
        self.assertIn("no longer match a gap", err2.getvalue())

    def test_list_json_and_flag_conflicts(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = c.main(["--no-build-check", "--list", "--json", "-"])
        self.assertEqual(code, 0)
        payload = json.loads(out.getvalue())
        self.assertEqual(payload["mode"], "list")
        self.assertEqual(len(payload["assumptions"]), 3)
        with self.assertRaises(SystemExit) as raised:
            with contextlib.redirect_stderr(io.StringIO()):
                c.main(["--json", "-", "--summary-json"])
        self.assertEqual(raised.exception.code, 2)

    def test_precomputed_scan_output_and_results_export_skip_lean_spawns(self) -> None:
        self.base_file.write_text(
            c.baseline_text({"docstrings": {}, "locators": {}, "headlines": {}}),
            encoding="utf-8",
        )
        scan_file = self.tmp / "assumptions.jsonl"
        scan_file.write_text(
            "\n".join([
                json.dumps({"a": DDH, "m": "CslibFrontier.Crypto.X", "l": 1,
                            "doc": "The DDH assumption ([BonehShoup2023], Definition 10.8)."}),
                json.dumps({"a": ADVICE, "m": "CslibFrontier.Crypto.X", "l": 2,
                            "doc": "A PRG against advice. It is novel to this library."}),
                json.dumps({"a": GENERIC, "m": "CslibFrontier.Crypto.X", "l": 3,
                            "doc": "Concrete security."}),
                json.dumps({"t": "Cslib.Crypto.elGamal", "m": "CslibFrontier.Crypto.X", "l": 10,
                            "doc": "ElGamal is secure.", "u": [DDH]}),
                json.dumps({"theorems": 1, "modules": 1, "missing": []}),
            ]) + "\n",
            encoding="utf-8",
        )
        results_file = self.tmp / "results.json"
        results_file.write_text(
            json.dumps({
                "schema_version": 1,
                "results": [{"theorems": ["Cslib.Crypto.elGamal"], "corollaries": []}],
            }),
            encoding="utf-8",
        )
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(c, "scan", side_effect=AssertionError("scan ran")), \
                mock.patch.object(c.subprocess, "run", side_effect=AssertionError("subproc ran")), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main([
                "--no-build-check", "--baseline", str(self.base_file),
                "--scan-output", str(scan_file),
                "--results-export", str(results_file),
            ])
        self.assertEqual((code, err.getvalue()), (0, ""))
        self.assertIn("every named assumption is registered and documented.", out.getvalue())

        # Missing modules in precomputed scan fail closed.
        missing_scan = self.tmp / "missing.jsonl"
        missing_scan.write_text(
            json.dumps({"theorems": 0, "modules": 0, "missing": ["CslibFrontier.Missing"]}) + "\n",
            encoding="utf-8",
        )
        with self.assertRaises(SystemExit) as raised:
            c.load_scan_output(missing_scan)
        self.assertIn("build outputs are missing", str(raised.exception.code))

        # `--check-locator-ratchet` rejects `--scan-output` and `--results-export`.
        for bad_flag in ("--scan-output", "--results-export"):
            with self.subTest(flag=bad_flag), self.assertRaises(SystemExit) as raised:
                with contextlib.redirect_stderr(io.StringIO()):
                    c.main(["--check-locator-ratchet", bad_flag, str(scan_file)])
            self.assertEqual(raised.exception.code, 2)


FIXTURE = """module
public import Init
public section

namespace Cslib.Crypto

def Negligible (f : Nat → Nat) : Prop := ∀ n, f n = 0
def advantage (_A : Nat) (n : Nat) : Nat := n
def Game.Indistinguishable (f : Nat → Nat → Nat) : Prop := ∀ A, Negligible (f A)

/-- A named assumption. -/
def Hard : Prop := ∀ A : Nat, Negligible (advantage A)
/-- A named assumption through another one. -/
def HardToo (k : Nat) : Prop := Hard ∧ k = k
/-- A notion as a structure. -/
structure Secure (k : Nat) : Prop where
  secure : Game.Indistinguishable fun A n => advantage (A + k) n
/-- A library-specific premise named like generic vocabulary. -/
def KeysIndistinguishable (k : Nat) : Prop := Game.Indistinguishable fun A n => advantage A (n + k)
/-- Not a security claim. -/
def Correct (k : Nat) : Prop := k = k

/-- Rests on two named assumptions. -/
theorem fromHard (_h : Hard) (_h' : ∀ k, HardToo k ∧ Secure k) (_c : Correct 0) : True :=
  trivial
theorem fromVocabulary (_h : Negligible id) (_h' : Game.Indistinguishable fun _ n => n) :
    True := trivial
theorem fromKeys (_h : KeysIndistinguishable 0) : True := trivial
theorem fromCorrect (_c : Correct 0) : True := trivial
private theorem privateHard (_h : Hard) : True := trivial

end Cslib.Crypto
"""


@unittest.skipUnless(shutil.which("lake") and (c.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledFixtureTests(unittest.TestCase):
    """What `scripts/SecurityPremises.lean --assumptions` reports for a compiled module."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        source = root / "src/CslibFrontier/Crypto/Fixture.lean"
        olean = root / "build/CslibFrontier/Crypto/Fixture.olean"
        source.parent.mkdir(parents=True)
        olean.parent.mkdir(parents=True)
        source.write_text(FIXTURE)
        subprocess.run(["lake", "env", "lean", f"--root={root / 'src'}", "-o", str(olean),
                        str(source)], cwd=c.ROOT, check=True, capture_output=True)
        out = subprocess.run(c.csp.security_premises_command(c.ROOT, str(root / "build"),
                             "--assumptions"), cwd=c.ROOT,
                             input="CslibFrontier.Crypto.Fixture\n", capture_output=True,
                             text=True, check=True).stdout
        cls.root = root
        cls.reading = c.read(out)

    def test_short_registered_name_under_open_is_resolved_and_enforced(self) -> None:
        """A topic module registering `theorems := [fromHard]` under `open Cslib.Crypto` exports
        the resolved `Cslib.Crypto.fromHard`, which `check` catches on a novel assumption."""
        lean_bin = subprocess.check_output(
            ["lake", "env", "sh", "-c", "command -v lean"], cwd=c.ROOT, text=True).strip()
        lean_env = subprocess.check_output(
            ["lake", "env", "sh", "-c", "printf '%s' \"$LEAN_PATH\""], cwd=c.ROOT, text=True)
        env = {**os.environ, "LEAN_PATH": f"{self.root / 'build'}{os.pathsep}{lean_env}"}
        reg_src = self.root / "src/CslibFrontierResults/Registry.lean"
        reg_olean = self.root / "build/CslibFrontierResults/Registry.olean"
        reg_src.parent.mkdir(parents=True, exist_ok=True)
        reg_olean.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(c.ROOT / "CslibFrontierResults/Registry.lean", reg_src)
        subprocess.run([lean_bin, f"--root={self.root / 'src'}", "-o", str(reg_olean),
                        str(reg_src)], cwd=c.ROOT, env=env, check=True, capture_output=True)
        topic_src = self.root / "src/CslibFrontierResults/Entries/Crypto.lean"
        topic_olean = self.root / "build/CslibFrontierResults/Entries/Crypto.olean"
        topic_src.parent.mkdir(parents=True, exist_ok=True)
        topic_olean.parent.mkdir(parents=True, exist_ok=True)
        entry_text = """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Fixture

open Cslib.Crypto in
register_result "fixture-short-name" where
  title := "Fixture theorem registered by short name"
  topic := "cryptography"
  sources := [{ paper := BonehShoup2023, theorem := "Theorem 1", locator := "p. 1" }]
  theorems := [fromHard]
  scope := "Fixture."
"""
        topic_src.write_text(entry_text, encoding="utf-8")
        self.assertNotIn("Cslib.Crypto.fromHard", entry_text)
        subprocess.run([lean_bin, f"--root={self.root / 'src'}", "-o", str(topic_olean),
                        str(topic_src)], cwd=c.ROOT, env=env, check=True, capture_output=True)
        exporter = self.root / "ExportFixture.lean"
        exporter.write_text("""import CslibFrontierResults.Registry
open Lean CslibFrontierResults
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `CslibFrontierResults.Entries.Crypto }] {} (loadExts := true)
  let records := entries.getState env
  IO.println (Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("results", Json.arr (records.map Entry.json))]).compress
""", encoding="utf-8")
        exported = subprocess.run([lean_bin, "--run", str(exporter)], cwd=c.ROOT, env=env,
                                  text=True, check=True, capture_output=True).stdout
        resolved = c.exported_result_theorems(json.loads(exported))
        self.assertEqual(resolved, {"Cslib.Crypto.fromHard"})
        fixture_inv = """# Inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Hard` | novel | — | Novel test assumption. | — |
| `HardToo` | vocabulary | — | Helper wrapper. | — |
| `Secure` | vocabulary | — | Helper wrapper. | — |
| `KeysIndistinguishable` | vocabulary | — | Helper wrapper. | — |
| `Game.Indistinguishable` | vocabulary | — | Generic vocabulary. | — |
"""
        problems = run(fixture_inv, self.reading, resolved)
        self.assertTrue(
            any("results inventory lists `fromHard`, which rests on the novel assumption `Hard`" in e
                for e in problems.errors),
            problems.errors,
        )

    def test_named_assumptions(self) -> None:
        """No name is excluded: generic `Game.Indistinguishable` and a library-specific
        `KeysIndistinguishable` are reported; `Negligible`, whose definition reaches no security
        atom, and `Correct` are not."""
        names = {n.removeprefix("Cslib.Crypto.") for n in self.reading.assumptions}
        self.assertEqual(names, {"Hard", "HardToo", "Secure", "KeysIndistinguishable",
                                 "Game.Indistinguishable"})
        self.assertEqual(self.reading.assumptions["Cslib.Crypto.Hard"][2], "A named assumption.")

    def test_theorems_and_their_assumptions(self) -> None:
        theorems = {n.removeprefix("Cslib.Crypto."): set(u)
                    for n, (_, _, _, u) in self.reading.theorems.items()}
        self.assertEqual(theorems, {
            "fromHard": {"Cslib.Crypto.Hard", "Cslib.Crypto.HardToo", "Cslib.Crypto.Secure"},
            "fromVocabulary": {"Cslib.Crypto.Game.Indistinguishable"},
            "fromKeys": {"Cslib.Crypto.KeysIndistinguishable"}})
        self.assertEqual(self.reading.summary["theorems"], 4)

    def test_bundle_matches_standalone_modes_byte_for_byte(self) -> None:
        build_dir = str(self.root / "build")
        mod = "CslibFrontier.Crypto.Fixture\n"
        solo_prem = subprocess.run(
            ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir],
            cwd=c.ROOT, input=mod, capture_output=True, text=True, check=True,
        ).stdout
        solo_assump = subprocess.run(
            ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir, "--assumptions"],
            cwd=c.ROOT, input=mod, capture_output=True, text=True, check=True,
        ).stdout
        solo_red = subprocess.run(
            ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir, "--reductions"],
            cwd=c.ROOT, input=mod, capture_output=True, text=True, check=True,
        ).stdout
        with tempfile.TemporaryDirectory() as tmp:
            t = pathlib.Path(tmp)
            p_out, a_out, r_out = t / "p.jsonl", t / "a.jsonl", t / "r.jsonl"
            subprocess.run(
                ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir, "--bundle",
                 str(p_out), str(a_out), str(r_out)],
                cwd=c.ROOT, input=mod, capture_output=True, text=True, check=True,
            )
            self.assertEqual(p_out.read_text(encoding="utf-8"), solo_prem)
            self.assertEqual(a_out.read_text(encoding="utf-8"), solo_assump)
            self.assertEqual(r_out.read_text(encoding="utf-8"), solo_red)
            # Skipping scans with `"-"` writes only the requested outputs.
            a_only = t / "a_only.jsonl"
            subprocess.run(
                ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir, "--bundle",
                 "-", str(a_only), "-"],
                cwd=c.ROOT, input=mod, capture_output=True, text=True, check=True,
            )
            self.assertEqual(a_only.read_text(encoding="utf-8"), solo_assump)

    def test_bundle_preserves_module_counts_missing_order_and_split_validation(self) -> None:
        """Check module counts, missing order and incomplete split output validation."""
        dummy_src = self.root / "src/CslibFrontier/Unrelated/Dummy.lean"
        dummy_olean = self.root / "build/CslibFrontier/Unrelated/Dummy.olean"
        dummy_src.parent.mkdir(parents=True, exist_ok=True)
        dummy_olean.parent.mkdir(parents=True, exist_ok=True)
        dummy_src.write_text(
            "module\npublic import Init\npublic section\ndef dummyVal : Nat := 7\n",
            encoding="utf-8",
        )
        subprocess.run(
            ["lake", "env", "lean", f"--root={self.root / 'src'}", "-o", str(dummy_olean),
             str(dummy_src)],
            cwd=c.ROOT, check=True, capture_output=True,
        )
        build_dir = str(self.root / "build")
        mods_in = (
            "CslibFrontier.Unrelated.MissingFirst\n"
            "CslibFrontier.Unrelated.Dummy\n"
            "CslibFrontier.Crypto.Fixture\n"
            "CslibFrontier.Unrelated.MissingLast\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            t = pathlib.Path(tmp)
            p_out, a_out, r_out = t / "p.jsonl", t / "a.jsonl", t / "r.jsonl"
            subprocess.run(
                ["lake", "env", "lean", "--run", c.csp.TOOL, build_dir, "--bundle",
                 str(p_out), str(a_out), str(r_out)],
                cwd=c.ROOT, input=mods_in, capture_output=True, text=True, check=True,
            )
            for out_path in (p_out, a_out, r_out):
                summary = json.loads(out_path.read_text(encoding="utf-8").splitlines()[-1])
                self.assertEqual(summary["modules"], 2)
                self.assertEqual(
                    summary["missing"],
                    ["CslibFrontier.Unrelated.MissingFirst", "CslibFrontier.Unrelated.MissingLast"],
                )
            # Removing `.olean.private` from an unrelated split module must still fail closed.
            broken_dir = t / "broken_build"
            shutil.copytree(self.root / "build", broken_dir)
            broken_priv = broken_dir / "CslibFrontier/Unrelated/Dummy.olean.private"
            self.assertTrue(broken_priv.exists())
            broken_priv.unlink()
            failed = subprocess.run(
                ["lake", "env", "lean", "--run", c.csp.TOOL, str(broken_dir), "--assumptions"],
                cwd=c.ROOT, input="CslibFrontier.Unrelated.Dummy\nCslibFrontier.Crypto.Fixture\n",
                capture_output=True, text=True,
            )
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("incomplete split module outputs", failed.stderr)

    def test_bundle_matches_each_standalone_scan_on_private_imports(self) -> None:
        """Read private definitions, external atoms and downstream instance registrations."""
        with tempfile.TemporaryDirectory(prefix="bundle-exact-") as tmp:
            t = pathlib.Path(tmp)
            src = t / "src"
            build = t / "build"
            (src / "CslibFrontier/Crypto").mkdir(parents=True)
            (build / "CslibFrontier/Crypto").mkdir(parents=True)

            files = {
                "ExtMod.lean": "module\npublic def extAdvantage : Nat := 0\n",
                "Utility.lean": "module\npublic abbrev Wrap (p : Prop) := p\n",
                "HiddenMod.lean": (
                    "module\n"
                    "private def advantage : Nat := 0\n"
                    "public def HiddenAssumption : Prop := advantage = 0\n"
                ),
                "ExtUserMod.lean": (
                    "module\n"
                    "public import Utility\n"
                    "import ExtMod\n"
                    "public def ExtAssumption : Prop := Wrap (extAdvantage = 0)\n"
                ),
                "PrivCrypto.lean": (
                    "module\n"
                    "private theorem Cslib.Crypto.privThm : True := trivial\n"
                ),
                "CslibFrontier/Crypto/Demo.lean": (
                    "module\n"
                    "public class DemoCls : Prop where\n"
                    "  ok : True\n"
                    "public theorem demoInst : DemoCls := ⟨trivial⟩\n"
                    "public theorem demoPub : True := trivial\n"
                ),
                "DownstreamInst.lean": (
                    "module\n"
                    "public import CslibFrontier.Crypto.Demo\n"
                    "attribute [instance] demoInst\n"
                ),
            }
            lean_bin = subprocess.check_output(
                ["lake", "env", "sh", "-c", "command -v lean"], cwd=c.ROOT, text=True
            ).strip()
            lean_env = subprocess.check_output(
                ["lake", "env", "sh", "-c", 'printf "%s" "$LEAN_PATH"'], cwd=c.ROOT, text=True
            )
            # Prepend `build` ahead of the repository's `.lake/build/lib/lean` so fixture
            # `CslibFrontier.*` modules resolve from `build` instead of being shadowed by the
            # built library directory.
            env = {**os.environ, "LEAN_PATH": f"{build}{os.pathsep}{lean_env}"}
            for rel, body in files.items():
                p = src / rel
                p.write_text(body, encoding="utf-8")
                out_o = (build / rel).with_suffix(".olean")
                compiled = subprocess.run(
                    [lean_bin, f"--root={src}", "-o", str(out_o), str(p)],
                    cwd=c.ROOT, env=env, capture_output=True, text=True,
                )
                self.assertEqual(
                    compiled.returncode, 0,
                    f"failed to compile {rel}:\n{compiled.stdout}{compiled.stderr}",
                )
            # ExtMod is intentionally unlisted on stdin.
            mods_in = "\n".join([
                "HiddenMod",
                "ExtUserMod",
                "PrivCrypto",
                "CslibFrontier.Crypto.Demo",
                "DownstreamInst",
                "Utility",
            ]) + "\n"
            p_out, a_out, r_out = t / "p.jsonl", t / "a.jsonl", t / "r.jsonl"
            scanned = subprocess.run(
                c.csp.security_premises_command(
                    c.ROOT, str(build), "--bundle", str(p_out), str(a_out), str(r_out),
                ),
                cwd=c.ROOT, env=env, input=mods_in, capture_output=True, text=True,
            )
            self.assertEqual(
                scanned.returncode, 0,
                f"SecurityPremises --bundle failed:\n{scanned.stdout}{scanned.stderr}",
            )
            for path, mode in ((p_out, []), (a_out, ["--assumptions"]),
                               (r_out, ["--reductions"])):
                solo = subprocess.run(
                    c.csp.security_premises_command(c.ROOT, str(build), *mode),
                    cwd=c.ROOT, env=env, input=mods_in, capture_output=True, text=True, check=True,
                )
                self.assertEqual(path.read_text(encoding="utf-8"), solo.stdout)
            prem_summary = json.loads(p_out.read_text(encoding="utf-8").splitlines()[-1])
            self.assertEqual(prem_summary["theorems"], 1)  # demoInst skipped via DownstreamInst
            assump_reading = c.read(a_out.read_text(encoding="utf-8"))
            self.assertEqual(set(assump_reading.assumptions), {"HiddenAssumption", "ExtAssumption"})
            self.assertEqual(assump_reading.summary["theorems"], 1)
            red_summary = json.loads(r_out.read_text(encoding="utf-8").splitlines()[-1])
            self.assertEqual(red_summary["theorems"], 2)  # demoPub + Cslib.Crypto.privThm

    def test_upstream_context_module_docs_extracted_for_classic_and_module_oleans(self) -> None:
        """Context modules outside `CslibFrontier.` export `/-! ... -/` module docstrings from
        both classic and `module`-system `.olean` files, while scanned modules do not."""
        classic_src = """/-!
Upstream classic PRG definition following [BonehShoup2023].
-/
namespace Cslib.Crypto
def Negligible (f : Nat → Nat) : Prop := ∀ n, f n = 0
def advantage (_A : Nat) (n : Nat) : Nat := n
/-- Classic upstream assumption without a per-declaration citation. -/
def ClassicHard : Prop := ∀ A : Nat, Negligible (advantage A)
end Cslib.Crypto
"""
        mod_src = """module
public import Init
/-!
Upstream module-system assumption following [Gentry2009].
-/
public section
namespace Cslib.Crypto.Mod
def Negligible (f : Nat → Nat) : Prop := ∀ n, f n = 0
def advantage (_A : Nat) (n : Nat) : Nat := n
/-- Module-system upstream assumption without a per-declaration citation. -/
def ModHard : Prop := ∀ A : Nat, Negligible (advantage A)
end Cslib.Crypto.Mod
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            up_src = root / "up_src"
            up_build = root / "up_build"
            for rel, text in (
                ("Cslib/Crypto/UpstreamClassic.lean", classic_src),
                ("Cslib/Crypto/UpstreamMod.lean", mod_src),
            ):
                src = up_src / rel
                olean = (up_build / rel).with_suffix(".olean")
                src.parent.mkdir(parents=True, exist_ok=True)
                olean.parent.mkdir(parents=True, exist_ok=True)
                src.write_text(text, encoding="utf-8")
                subprocess.run(
                    ["lake", "env", "lean", f"--root={up_src}", "-o", str(olean), str(src)],
                    cwd=c.ROOT, check=True, capture_output=True,
                )
            stdin = (
                f"{up_build}\tCslib.Crypto.UpstreamClassic\n"
                f"{up_build}\tCslib.Crypto.UpstreamMod\n"
                "CslibFrontier.Crypto.Fixture\n"
            )
            out = subprocess.run(
                c.csp.security_premises_command(
                    c.ROOT, str(self.root / "build"), "--assumptions",
                ),
                cwd=c.ROOT, input=stdin, capture_output=True, text=True, check=True,
            ).stdout
            # Request premises too so the bundle merges the separately loaded context.
            bundled = root / "assumptions.jsonl"
            subprocess.run(
                c.csp.security_premises_command(
                    c.ROOT, str(self.root / "build"),
                    "--bundle", str(root / "premises.jsonl"), str(bundled), "-",
                ),
                cwd=c.ROOT, input=stdin, capture_output=True, text=True, check=True,
            )
            self.assertEqual(bundled.read_text(encoding="utf-8"), out)
            r = c.read(out)
            self.assertIn("[BonehShoup2023]", r.module_docs["Cslib.Crypto.UpstreamClassic"])
            self.assertIn("[Gentry2009]", r.module_docs["Cslib.Crypto.UpstreamMod"])
            self.assertNotIn("CslibFrontier.Crypto.Fixture", r.module_docs)
            inv = (
                "# Inventory\n\n"
                "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
                "|---|---|---|---|---|\n"
                "| `ClassicHard` | standard | [BonehShoup2023] Sec. 1 | — | — |\n"
                "| `Mod.ModHard` | standard | [Gentry2009] Sec. 2 | — | — |\n"
            )
            probs = run(inv, r)
            self.assertEqual(probs.gaps["docstrings"], {})


class LocatorRatchetTests(unittest.TestCase):
    """Pure-Python/git tests for `--check-locator-ratchet` (no Lean build outputs needed)."""

    BASELINE_REL = "scripts/hardness_assumptions_baseline.json"
    INVENTORY_REL = "manual/programs-crypto-and-probability/assumptions.md"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="locator-ratchet-test-")
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.base_baseline = {
            "docstrings": {},
            "locators": {
                "Cslib.Crypto.LegacyA": "legacy gap A",
                "Cslib.Crypto.LegacyB": "legacy gap B",
            },
            "headlines": {},
        }
        self.base_inventory = (
            "# Inventory\n\n"
            "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
            "|---|---|---|---|---|\n"
            "| `DDH` | standard | [BonehShoup2023] Definition 10.8 | — | — |\n"
            "| `LegacyA` | standard | [Gentry2009] Sec. 1 (locator not verified) | — | — |\n"
            "| `LegacyB` | standard | [Gentry2009] Sec. 2 (locator not verified) | — | — |\n"
        )
        self.write(self.BASELINE_REL, c.baseline_text(self.base_baseline))
        self.write(self.INVENTORY_REL, self.base_inventory)
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def run_ratchet(self) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(c, "scan", side_effect=AssertionError("must not invoke Lean")), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main([
                "--check-locator-ratchet", "--root", str(self.root), "--base", self.base_sha,
            ])
        return code, out.getvalue(), err.getvalue()

    def test_unchanged_passes(self) -> None:
        code, out, err = self.run_ratchet()
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

    def test_shrinking_legacy_locators_passes(self) -> None:
        shrunk = {
            "docstrings": {},
            "locators": {"Cslib.Crypto.LegacyA": "legacy gap A"},
            "headlines": {},
        }
        self.write(self.BASELINE_REL, c.baseline_text(shrunk))
        self.write(
            self.INVENTORY_REL,
            self.base_inventory.replace("Sec. 2 (locator not verified)", "Sec. 2.1"),
        )
        code, _, err = self.run_ratchet()
        self.assertEqual((code, err), (0, ""))

    def test_net_new_locators_baseline_entry_fails(self) -> None:
        grown = {
            "docstrings": {},
            "locators": {
                **self.base_baseline["locators"],
                "Cslib.Crypto.NewHard": "unverified",
            },
            "headlines": {},
        }
        self.write(self.BASELINE_REL, c.baseline_text(grown))
        code, _, err = self.run_ratchet()
        self.assertEqual(code, 1)
        self.assertIn("NewHard", err)
        self.assertIn("primary source", err)

    def test_net_new_unverified_inventory_row_fails(self) -> None:
        self.write(
            self.INVENTORY_REL,
            self.base_inventory
            + "| `NewAssump` | standard | [BonehShoup2023] Thm 4 (Locator Not Verified) | — | — |\n",
        )
        code, _, err = self.run_ratchet()
        self.assertEqual(code, 1)
        self.assertIn("NewAssump", err)
        self.assertIn("locator not verified", err)

        # Marking a previously verified row as unverified (including plural/variant phrasing) is
        # also blocked.
        for variant in (
            "(locator not verified)",
            "(locators not verified)",
            "(locator unverified)",
            "(locator: unverified)",
            "(locator: not verified)",
            "(status: unverified)",
            "(still unverified)",
            "(*unverified*)",
            "(**not verified**)",
            "(`unverified`)",
            "[unverified]",
            "(unverified locator)",
            "(unverified)",
            "(not yet verified)",
        ):
            with self.subTest(variant=variant):
                self.write(
                    self.INVENTORY_REL,
                    self.base_inventory.replace("Definition 10.8", f"Definition 10.8 {variant}"),
                )
                code2, _, err2 = self.run_ratchet()
                self.assertEqual(code2, 1)
                self.assertIn("DDH", err2)

        # Verified-row provenance notes and quoted titles must NOT falsely trigger the ratchet.
        for verified_note in (
            "Definition 10.8 (previously unverified; verified in #123)",
            "Definition 10.8 (verified; not verified by automation)",
            "Definition 10.8 (verified, not unverified)",
            'Definition 10.8 ("Unverified key registration")',
            'Section 3 ("Unverified locator protocol", p. 12)',
            "Definition 10.8 (no longer an unverified locator)",
            "Definition 10.8 (was an unverified locator; verified in #123)",
            "Definition 10.8 (was unverified locator; verified in #123)",
        ):
            with self.subTest(verified_note=verified_note):
                self.write(
                    self.INVENTORY_REL,
                    self.base_inventory.replace("Definition 10.8", verified_note),
                )
                code3, _, err3 = self.run_ratchet()
                self.assertEqual((code3, err3), (0, ""))

    def test_non_locator_docstrings_entry_passes_ratchet(self) -> None:
        updated = {
            "docstrings": {"Cslib.Crypto.DDH": "upstream docstring"},
            "locators": dict(self.base_baseline["locators"]),
            "headlines": {},
        }
        self.write(self.BASELINE_REL, c.baseline_text(updated))
        code, _, err = self.run_ratchet()
        self.assertEqual((code, err), (0, ""))

    def test_flag_conflicts(self) -> None:
        for extra in (["--report"], ["--list"], ["--update-baseline"],
                      ["--json", "-"], ["--summary-json"]):
            with self.subTest(extra=extra):
                with self.assertRaises(SystemExit) as raised:
                    with contextlib.redirect_stderr(io.StringIO()):
                        c.main(["--check-locator-ratchet", *extra])
                self.assertEqual(raised.exception.code, 2)
        with self.assertRaises(SystemExit) as raised:
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                c.main(["--root", str(self.root), "--report"])
        self.assertEqual(raised.exception.code, 2)
        self.assertIn("--root requires --check-locator-ratchet", err.getvalue())


class CommittedFilesTests(unittest.TestCase):
    """The inventory and the baseline themselves, which every event checks."""

    def test_inventory_parses(self) -> None:
        rows, errors = c.parse_inventory(c.INVENTORY.read_text(encoding="utf-8"))
        self.assertEqual(errors, [])
        keys = c.bibliography_keys(c.BIBLIOGRAPHY.read_text(encoding="utf-8"))
        for row in rows:
            if row.status == "standard":
                self.assertTrue(c.cited_keys(row.source, keys), row.name)
            self.assertEqual(c.nonvacuity_errors(row, c.INVENTORY.parent), [], row.name)

    def test_baseline_is_canonical_and_justified(self) -> None:
        baseline = c.load_baseline(c.BASELINE)
        self.assertEqual(c.BASELINE.read_text(encoding="utf-8"), c.baseline_text(baseline))
        for section, entries in baseline.items():
            for name, why in entries.items():
                self.assertTrue(why.strip(), f"{section}: {name}")

    def test_cited_keys_accepts_sharded_sources_md_links(self) -> None:
        keys = {"Regev2009", "Other2020"}
        self.assertEqual(
            c.cited_keys("See [Regev2009](../sources/crypto.md#regev09) and [Other2020](https://example.invalid).", keys),
            ["Regev2009"],
        )


if __name__ == "__main__":
    unittest.main()
