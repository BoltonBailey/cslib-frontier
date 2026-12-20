"""Unit tests for scripts/check_quality_pass.py."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_quality_pass as cqp  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
POST_CUTOFF = "2026-12-05T12:00:00Z"
PRE_CUTOFF = "2026-12-04T14:54:55Z"  # e.g. #11001, before #10911 mergedAt 14:55:22Z

CLEAN_BODY = """\
Summary of the theorem.

Quality pass:
- Q1 Reuse (Mathlib / CSLib / CslibFrontier): changed — reused `Foo.bar`.
- Q2 Shipped tactics & combinators: checked — used `wram_simp`.
- Q3 Hypotheses, generality & boundary values: checked — verified `n = 0`.
- Q4 Proof structure, symmetry, length & imports: declined — not run.
- Q5 Public surface, callers & faithfulness: n/a — internal refactor.
"""

TAIL_Q2_Q5 = (
    "- Q2 Tactics: checked — used `simp`.\n"
    "- Q3 Hypotheses: checked — verified `n = 0`.\n"
    "- Q4 Proofs: checked — 20 lines.\n"
    "- Q5 Public surface: n/a — internal helper.\n"
)


def _git_env() -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }


def _write_and_commit(
    path: Path,
    write: dict[str, str] | None = None,
    delete: tuple[str, ...] = (),
    *,
    init: bool = False,
) -> str:
    env = _git_env()
    if init:
        subprocess.run(["git", "init", "-q"], cwd=path, check=True, env=env)
    for rel, content in (write or {}).items():
        target = path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    for rel in delete:
        (path / rel).unlink()
    subprocess.run(["git", "add", "-A"], cwd=path, check=True, env=env)
    subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "msg"],
                   cwd=path, check=True, env=env)
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()


class TimestampAndPathTests(unittest.TestCase):
    def test_cutoff_handles_z_offsets_and_boundary(self):
        self.assertFalse(cqp.is_post_cutoff(PRE_CUTOFF))
        self.assertFalse(cqp.is_post_cutoff(cqp.TEMPLATE_CUTOFF))
        self.assertFalse(cqp.is_post_cutoff("2026-12-04T14:55:22+00:00"))
        self.assertFalse(cqp.is_post_cutoff("2026-12-04T09:55:22-05:00"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T14:55:23Z"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T14:55:23+00:00"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T09:55:23-05:00"))
        self.assertTrue(cqp.is_post_cutoff("2026-12-04T14:55:23"))

    def test_library_path_scoping(self):
        self.assertTrue(cqp.is_library_path("CslibFrontier/Init.lean"))
        self.assertTrue(cqp.is_library_path("CslibFrontier/A/B.lean"))
        for non_lib in (
            "CslibFrontier.lean",
            "CslibFrontier/README.md",
            "CslibFrontierTests/Foo.lean",
            "CslibFrontierResults/Foo.lean",
            "scripts/check_quality_pass.py",
            "manual/workflows/contributing.md",
        ):
            self.assertFalse(cqp.is_library_path(non_lib), non_lib)


class RecognizedTemplateTests(unittest.TestCase):
    def test_literal_pr_template_flags_all_placeholders(self):
        # Exercises `def := by` inside Q4's parenthetical prompt.
        template = (REPO / ".github/pull_request_template.md").read_text(encoding="utf-8")
        rep = cqp.check_body(template)
        self.assertFalse(rep.missing_block)
        self.assertFalse(rep.format_advisory)
        self.assertEqual(rep.missing_items, ())
        self.assertEqual(rep.placeholder_items, cqp.ITEMS)
        self.assertEqual(rep.missing_status_items, ())
        self.assertTrue(rep.has_findings)

    def test_recognized_standalone_headers(self):
        headers = (
            "Quality pass:",
            "quality pass:   ",
            "**Quality pass:**",
            "**Quality pass**:",
            "`Quality pass:`",
            "`Quality pass`:",
            "Quality pass",
            "quality pass   ",
            "**Quality pass**",
            "`Quality pass`",
            "## Quality pass",
            "## Quality pass:",
            "### Quality pass:",
            "###### quality pass",
            "## `Quality pass:`",
            "## **Quality pass:**",
            "### **Quality pass**",
            "## Quality pass (Q1–Q5)",
            "## Quality pass (Q1-Q5):",
            "### **Quality pass (Q1–Q5)**",
            "### Quality pass (`Q1`–`Q5`)",
            "## Quality pass ##",
            "Quality pass (Q1–Q5):",
            "**Quality pass (Q1–Q5):**",
            "Quality pass (Q1–Q5)",
        )
        items = "- Q1: checked — reused `Foo`.\n" + TAIL_Q2_Q5
        for hdr in headers:
            rep = cqp.check_body(f"Intro.\n\n{hdr}\n\n{items}")
            self.assertFalse(rep.needs_notice, (hdr, rep))
        # Colonless plain headers also work with no blank line before `- Q1`.
        for hdr in ("Quality pass", "**Quality pass**", "`Quality pass`", "Quality pass (Q1–Q5)"):
            rep = cqp.check_body(f"Intro.\n\n{hdr}\n{items}")
            self.assertFalse(rep.needs_notice, (hdr, rep))

    def test_setext_underline_headers_and_boundaries(self):
        items = "- Q1: checked — reused `Foo`.\n" + TAIL_Q2_Q5
        for hdr in (
            "Quality pass\n---",
            "Quality pass\n===",
            "Quality pass:\n---",
            "**Quality pass**\n---",
            "Quality pass (Q1–Q5)\n--------------------",
            "Quality pass (Q1-Q5)\n===",
        ):
            for sep in ("\n\n", "\n"):
                rep = cqp.check_body(f"Intro.\n\n{hdr}{sep}{items}")
                self.assertFalse(rep.needs_notice, (hdr, sep, rep))

        # Missing and placeholder items are enforced under setext headers.
        missing_q5 = (
            "Quality pass\n---\n\n"
            "- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q4: checked — 20 lines.\n"
        )
        rep_miss = cqp.check_body(missing_q5)
        self.assertFalse(rep_miss.format_advisory)
        self.assertEqual(rep_miss.missing_items, ("Q5",))

        # A trailing setext heading (`Validation\n===`) terminates the block before a later item.
        trailing_setext = (
            "Quality pass\n---\n"
            "- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q4: checked — 20 lines.\n"
            "Validation\n===\n- Q5: n/a — outside block.\n"
        )
        self.assertEqual(cqp.check_body(trailing_setext).missing_items, ("Q5",))

        # Setext heading followed only by prose emits format_advisory.
        prose_setext = "Quality pass\n---\n\nChecked reuse and proof lengths.\n"
        self.assertTrue(cqp.check_body(prose_setext).format_advisory)

        # Negative control: mismatched header wrappers and double colons stay format advisories.
        for bad_hdr in ("## **Quality pass", "## Quality pass::", "**Quality pass:**:"):
            rep = cqp.check_body(f"{bad_hdr}\n\n{items}")
            self.assertTrue(rep.format_advisory, (bad_hdr, rep))

    def test_colonless_plain_header_pr12440_and_boundaries(self):
        # Exact PR #12440 description: column-0 `Quality pass` without a colon followed by Q1–Q5.
        pr12440_body = (
            "This PR proves that the PMAC0 digest reduction has the same decision law against the "
            "guarded lazy tag oracle and a uniform table at the declared width.\n\n"
            "Quality pass\n\n"
            "- Q1 checked. The table equality reuses the fixed-width ideal-game law and "
            "query-sensitive cache congruence.\n"
            "- Q2 checked. The trace proof uses the existing bounded fold and tags only retained "
            "block and position pairs.\n"
            "- Q3 checked. The two-block fixture rejects crossed pairs, and the repeat-query "
            "fixture exercises the equality through an ordinary import.\n"
            "- Q4 changed. The PR now contains the ideal-game layer. The real game and residue "
            "challenger move to the quantitative comparison.\n"
            "- Q5 checked. The exported trace theorem supplies the validity and width used by "
            "the ideal-game law, and the real-game comparison can reuse that same theorem.\n\n"
            "Strict focused Lean passed.\n"
        )
        rep = cqp.check_body(pr12440_body)
        self.assertFalse(rep.needs_notice, rep)
        self.assertFalse(rep.format_advisory)
        self.assertFalse(rep.missing_block)

        # Item-level checks still run under colonless plain headers (missing & placeholder items).
        missing_q5 = (
            "Quality pass\n\n"
            "- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q4: checked — 20 lines.\n"
        )
        rep_miss = cqp.check_body(missing_q5)
        self.assertFalse(rep_miss.format_advisory)
        self.assertEqual(rep_miss.missing_items, ("Q5",))

        placeholder_q1 = "**Quality pass**\n- Q1: TODO\n" + TAIL_Q2_Q5
        rep_ph = cqp.check_body(placeholder_q1)
        self.assertFalse(rep_ph.format_advisory)
        self.assertEqual(rep_ph.placeholder_items, ("Q1",))

        # HTML comment between colonless header and `- Q1` is stripped before lookahead.
        comment_gap = "Quality pass\n<!-- note -->\n- Q1: checked — reused `Foo`.\n" + TAIL_Q2_Q5
        self.assertFalse(cqp.check_body(comment_gap).needs_notice)

        # Trailing colonless `Quality pass` followed by prose does NOT hijack an earlier header.
        trailing_prose = (
            CLEAN_BODY
            + "\nQuality pass\nThis trailing prose mentions quality pass without Q items.\n"
        )
        self.assertFalse(cqp.check_body(trailing_prose).needs_notice)

        # A newer colonless header followed by Q1–Q5 supersedes an earlier placeholder block.
        superseded = (
            "Quality pass:\n- Q1: TODO\n\n"
            "Quality pass\n\n- Q1: checked — fixed.\n" + TAIL_Q2_Q5
        )
        self.assertFalse(cqp.check_body(superseded).needs_notice)

    def test_bullet_markers_labels_and_crlf(self):
        body = (
            "## `Quality pass:`\r\n\r\n"
            "* **Q1 (Reuse and duplication):** checked — reused `Foo`.\r\n"
            "- **Q2** Shipped tactics — changed. Switched to `omega`.\r\n"
            "- `Q3:` Hypotheses: checked — verified `n = 0`.\r\n"
            "- **Q4 Proofs:** declined — not run.\r\n"
            "- q5: n/a — internal refactor.\r\n"
        )
        self.assertFalse(cqp.check_body(body).needs_notice)

    def test_wrapped_answers_indented_headings_and_boundaries(self):
        body = (
            "Quality pass:\n"
            "- Q1 Reuse (Mathlib / CSLib /\n"
            "  CslibFrontier defs): checked —\n"
            "  reused `Foo.bar` across two lemmas.\n"
            "  #### Details\n"
            "\n"
            "  - Indented sub-bullet after blank line.\n"
            "- Q2 Tactics:\n"
            "\tchecked — used `simp`.\n"
            "- Q3 Hypotheses: checked — first line\n"
            "lazy unindented wrap without blank line.\n"
            "- Q4 Proofs: declined — not run.\n"
            "- Q5 Public surface: n/a — helper only.\n"
            "\n"
            "Trailing unindented prose after blank line stops the block.\n"
            "- Q1: TODO\n"
        )
        self.assertFalse(cqp.check_body(body).needs_notice)

        # Duplicate Qk inside one block: last wins.
        dup = "Quality pass:\n- Q1: …\n- Q1: checked — fixed.\n" + TAIL_Q2_Q5
        self.assertFalse(cqp.check_body(dup).needs_notice)
        dup_todo = "Quality pass:\n- Q1: checked — reused `Foo`.\n- Q1: TODO\n" + TAIL_Q2_Q5
        self.assertEqual(cqp.check_body(dup_todo).placeholder_items, ("Q1",))

        # Multiple standalone headers: last (newest) wins.
        multi = "Quality pass:\n- Q1: …\n\n---\n\n" + CLEAN_BODY
        self.assertFalse(cqp.check_body(multi).needs_notice)

        # Thematic break stops block before later Q4.
        hr_stop = (
            "Quality pass:\n"
            "- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q5: n/a — internal helper.\n"
            "- - -\n- Q4: checked — outside block.\n"
        )
        self.assertEqual(cqp.check_body(hr_stop).missing_items, ("Q4",))

    def test_task_list_checkboxes_recognized_on_q_items(self):
        body = (
            "Quality pass:\n"
            "- [x] Q1 Reuse: changed — reused `Foo.bar`.\n"
            "- [X] **Q2** Tactics: checked — used `omega`.\n"
            "- [ ] `Q3` Hypotheses: checked — verified `n = 0`.\n"
            "* [x] Q4 Proofs: declined — not run.\n"
            "- [x] q5 Public surface: n/a — internal helper.\n"
        )
        self.assertFalse(cqp.check_body(body).needs_notice)

        # Colonless plain header also works with task-list Q items.
        colonless = "Quality pass\n\n- [x] Q1: checked — reused `Foo`.\n" + TAIL_Q2_Q5
        self.assertFalse(cqp.check_body(colonless).needs_notice)

        # Placeholders and missing items are still enforced under checkbox bullets.
        ph = "Quality pass:\n- [x] Q1: TODO\n" + TAIL_Q2_Q5
        self.assertEqual(cqp.check_body(ph).placeholder_items, ("Q1",))
        # Negative control: non-checkbox bracket markers remain format advisories.
        bad = "Quality pass:\n- [y] Q1: checked — reused `Foo`.\n"
        self.assertTrue(cqp.check_body(bad).format_advisory)

    def test_fences_and_html_comments(self):
        fenced_only = (
            "Example:\n```markdown\n" + CLEAN_BODY + "```\n"
            "~~~\n" + CLEAN_BODY + "~~~\n"
            "<!--\n" + CLEAN_BODY + "-->\n"
            "```lean\nQuality pass:\n- Q1: unclosed fence\n"
        )
        rep = cqp.check_body(fenced_only)
        self.assertTrue(rep.missing_block)
        self.assertFalse(rep.format_advisory)

        # `<!--` inside a fenced block must not swallow the real block below.
        with_fence_comment = "```html\n<!-- unclosed inside fence\n```\n\n" + CLEAN_BODY
        self.assertFalse(cqp.check_body(with_fence_comment).needs_notice)

        # Inline backtick in info string is not a fence; degenerate comments terminate cleanly.
        self.assertEqual(cqp.strip_fences_and_comments("<!-->"), "<!-->")
        self.assertEqual(cqp.strip_fences_and_comments("<!--->"), "<!--->")
        self.assertEqual(cqp.strip_fences_and_comments("<!---->"), "")
        self.assertEqual(cqp.strip_fences_and_comments("a <!-- unclosed"), "a <!-- unclosed")
        info_bt = "```not`afence\n" + CLEAN_BODY
        self.assertFalse(cqp.check_body(info_bt).needs_notice)

    def test_fence_inside_closed_html_comment(self):
        for fence in ("```", "~~~", "   ```markdown"):
            with self.subTest(fence=fence):
                body = f"<!-- hidden example\n{fence}\n-->\n\n" + CLEAN_BODY
                self.assertFalse(cqp.check_body(body).needs_notice)


class PlaceholderAndStatusTests(unittest.TestCase):
    def test_empty_and_bare_placeholders(self):
        body = (
            "Quality pass:\n"
            "- Q1 Reuse: <!-- replace me -->\n"
            "- Q2 Tactics: TODO\n"
            "- Q3 Hypotheses: <1-2 sentence note>.\n"
            "- Q4 Proof structure, symmetry, length & imports.\n"
            "- Q5:\n"
        )
        self.assertEqual(cqp.check_body(body).placeholder_items, cqp.ITEMS)

        for bad_q1 in (
            "- Q1 Reuse: …",
            "- Q1 Reuse: ...",
            "- Q1 Reuse: TBD",
            "- Q1 Reuse: fill in",
            "- Q1 Reuse: (<note>).",
            "- Q1 Reuse (Mathlib / CSLib)",
            "- **Q1 (Reuse and duplication):** …",
            "- Q1:\n  Reuse: …",
            "- Q1:\n  Reuse: TODO",
            "- Q1\n  Reuse\n  (Mathlib / CSLib): …",
            "- Q1: <status> — <note>",
            "- Q1 Reuse: <changed|checked|declined|n/a> — <1-2 sentence note>",
            "- Q1: **<status>** — (<1-2 sentence note>).",
            "- Q1: `<status>` / `<note>`",
            "- Q1:\n  <status>\n  <note>",
            "- Q1 Reuse: checked — <note1> / <note2>",
        ):
            rep = cqp.check_body(f"Quality pass:\n{bad_q1}\n{TAIL_Q2_Q5}")
            self.assertEqual(rep.placeholder_items, ("Q1",), bad_q1)
            self.assertEqual(rep.missing_status_items, (), bad_q1)

        # Angle-bracket URLs and real prose mentioning `<...>` or comparisons are NOT placeholders.
        url_body = "Quality pass:\n- Q1 Reuse: <https://example.com>\n" + TAIL_Q2_Q5
        rep_url = cqp.check_body(url_body)
        self.assertEqual(rep_url.placeholder_items, ())
        self.assertEqual(rep_url.missing_status_items, ("Q1",))

        for non_ph_q1 in (
            "- Q1 Reuse: checked — replaced `<old>` with `new` in `Foo.lean`.",
            "- Q1 Reuse: checked — verified `a < b` and `b < c`.",
            "- Q1 Reuse: checked — see <https://example.com> for details.",
        ):
            rep = cqp.check_body(f"Quality pass:\n{non_ph_q1}\n{TAIL_Q2_Q5}")
            self.assertFalse(rep.needs_notice, (non_ph_q1, rep))

        # URL combined with `<note>` is not treated as bare placeholder fill.
        url_mix = "Quality pass:\n- Q1 Reuse: <https://example.com> — <note>\n" + TAIL_Q2_Q5
        self.assertEqual(cqp.check_body(url_mix).placeholder_items, ())

    def test_tagged_placeholders(self):
        for bad_q1 in (
            "- Q1 Reuse: checked — TODO",
            "- Q1 Reuse: changed: TBD",
            "- Q1 Reuse: declined — …",
            "- Q1 Reuse: n/a — <note>",
            "- Q1 Reuse: checked — (<1-2 sentence note>).",
            "- Q1 Reuse: checked — <!-- fill in -->",
            "- Q1 Reuse: checked",
            "- Q1 Reuse: checked!",
            "- Q1 Reuse: n/a.",
            "- Q1 Reuse: `checked` — TODO",
            "- **Q1 Reuse:** checked — TODO",
            "- Q1 Reuse: checked/changed",
            "- Q1 Reuse: changed and checked — TODO",
            "- Q1 Reuse: checked —\n  - TODO",
            "- Q1 Reuse:\n  - checked — TBD",
            "- Q1 Reuse: checked — 1. TBD",
            "- Q1 Reuse: checked — - [x] TODO",
            "- Q1 Reuse: clean.",
            "- Q1 Reuse: done",
            "- Q1 Reuse: pass — TODO",
            "- Q1 Reuse: ok",
            "- Q1 Reuse: checked: n/a",
            "- Q1 Reuse: checked: ok",
            "- Q1 Reuse: checked — ok.",
            "- Q1 Reuse: checked: done",
            "- Q1 Reuse: checked: pass",
            "- Q1 Reuse: checked — clean.",
            "- Q1 Reuse: checked — skipped",
            "- Q1 Reuse: checked — TBD later",
            "- Q1 Reuse: checked — TODO check imports",
            "- Q1 Reuse: checked — TODO: fill in",
            "- Q1 Reuse: checked — **TODO**: fill in",
            "- Q1 Reuse: checked — (TBD later)",
            "- Q1 Reuse: `TODO`",
            "- Q1 Reuse: checked — FIXME verify callers",
            "- Q1 Reuse: checked — TBA after CI",
            "- Q1 Reuse: checked — XXX follow up",
        ):
            rep = cqp.check_body(f"Quality pass:\n{bad_q1}\n{TAIL_Q2_Q5}")
            self.assertEqual(rep.placeholder_items, ("Q1",), bad_q1)
            self.assertTrue(rep.has_findings, bad_q1)

    def test_short_valid_explanations_and_status_tags(self):
        for good_q1 in (
            "- Q1 Reuse: declined — not run",
            "- Q1 Reuse: n/a — internal helper",
            "- Q1 Reuse: N/A — non-applicable",
            "- Q1 Reuse: checked — no duplicates.",
            "- Q1 Reuse: checked — 0 unused.",
            "- Q1 Reuse: checked — removed stale TODO comments.",
            "- Q1 Reuse: checked — no FIXME left.",
            "- Q1 Reuse: checked — TODO-free (removed all TODOs in Foo.lean).",
            "- Q1 Reuse: checked — `TODO` comments removed from `Bar.lean`.",
            "- Q1 Reuse: checked — TODO/FIXME markers removed from Foo.lean.",
            "- Q1 Reuse: checked — `tbd` field removed.",
            "- Q1 Reuse: checked — XXX-encoded lemma renamed.",
            "- Q1 Reuse: checked — `todo_helper` reused.",
            "- Q1 Reuse: checked — `checked_todo` handles it.",
            "- Q1 Reuse: checked: n/a — internal refactor.",
            "- Q1 Reuse: checked: pass — verified `n = 0`.",
            "- Q1 Reuse: checked! Reused `Foo`.",
            "- Q1 Reuse: changed/checked — reused `Foo`.",
            "- Q1 Reuse: changed, checked — reused `Foo`.",
            "- Q1 Reuse: changed & checked — reused `Foo`.",
            "- Q1 Reuse: _checked_ — reused `Foo`.",
            "- Q1 Reuse: **changed** — reused `Foo`.",
            "- Q1 Reuse: `checked` — reused `Foo`.",
            "- Q1 Reuse: checked — <https://example.com>",
            "- Q1 Reuse:\n  - checked — reused `Foo`.",
        ):
            rep = cqp.check_body(f"Quality pass:\n{good_q1}\n{TAIL_Q2_Q5}")
            self.assertFalse(rep.needs_notice, (good_q1, rep))

    def test_unlabelled_prose_and_intraword_underscore(self):
        for prose_q1 in (
            "- Q1 reuses existing lemmas.",
            "- Q1 Reuse. The endpoint applies `Foo.bar`.",
            "- Q1 Reuse: Pass — reused `Foo.bar`.",
            "- Q1 Reuse — done. Uses `List.map`.",
            "- Q1 searched Mathlib and CSLib — clean.",
            "- Q1 searched Mathlib and confirmed all imports are\n  clean.",
            "- Q1: (internal refactor only) — n/a.",
            "- Q1 (internal refactor only). n/a.",
            "- Q1 Reuse: `checked_add` handles overflow.",
            "- Q1 Reuse: `checked_todo`",
        ):
            rep = cqp.check_body(f"Quality pass:\n{prose_q1}\n{TAIL_Q2_Q5}")
            self.assertFalse(rep.has_findings, (prose_q1, rep))
            self.assertEqual(rep.missing_status_items, ("Q1",), prose_q1)

    def test_partial_empty_and_absent_blocks(self):
        partial = (
            "Quality pass:\n- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q5: n/a — internal helper.\n\n"
            "## Validation\n- Q4 is in another section.\n"
        )
        self.assertEqual(cqp.check_body(partial).missing_items, ("Q4",))

        for empty_blk in (
            "Quality pass:\n\n## Validation\nBuilt cleanly.\n",
            "Quality pass:\nTODO\n\n## Validation\n",
            "Quality pass:\n  …\n",
        ):
            rep = cqp.check_body(empty_blk)
            self.assertFalse(rep.missing_block, empty_blk)
            self.assertFalse(rep.format_advisory, empty_blk)
            self.assertEqual(rep.missing_items, cqp.ITEMS, empty_blk)

        # Single math symbol `Q1` with no `quality pass` is treated as missing block.
        absent = cqp.check_body("Proves lemma about query count Q1 = 0.\n")
        self.assertTrue(absent.missing_block)
        self.assertFalse(absent.format_advisory)


class FormatAdvisoryTests(unittest.TestCase):
    def test_non_template_layouts_emit_format_advisory(self):
        layouts = (
            "Quality pass: Q1–Q5\n\n- Q1: checked — ok.\n" + TAIL_Q2_Q5,
            "## Quality pass: Q1–Q5\n\n- Q1: checked — ok.\n" + TAIL_Q2_Q5,
            "Quality pass\n\nThis PR checked reuse and proof lengths.\n",
            "**Quality pass**\n\nThis PR checked reuse and proof lengths.\n",
            "Quality pass\n\n- Checked reuse and tactics.\n",
            "Quality pass\n\n- Q1–Q5: checked — all good.\n",
            "Quality pass\n\nQ1 Reuse: checked — ok.\nQ2 Tactics: checked — ok.\n",
            "Quality pass\n\n| Item | Note |\n| Q1 | checked — ok |\n",
            "Quality pass\n\n### Q1 Reuse\nchecked — ok.\n",
            "Quality pass\n",
            "  Quality pass\n\n- Q1: checked — ok.\n" + TAIL_Q2_Q5,
            "Summary of Quality pass\n\n- Q1: checked — ok.\n" + TAIL_Q2_Q5,
            "  Quality pass:\n  - Q1: checked — ok.\n",
            "- **Quality pass:**\n  - **Q1 (Reuse):** checked — ok.\n",
            "Quality pass: Q1–Q5 checked — Q1: ok; Q2: ok; Q3: ok; Q4: ok; Q5: ok.",
            "This PR completed a quality pass prior to opening.",
            "Self-review summary: Q1–Q5 checked against existing lemmas.",
            "| Item | Status |\n| --- | --- |\n| Q1 | checked |\n| Q2 | checked |\n",
            "## Quality pass\n\n| Item | Note |\n| Q1 | checked — ok |\n",
            "## Quality pass\n\n### Q1 Reuse\n\nchecked — reused `Foo`.\n",
            "## Quality pass\n\n### q1 reuse\nchecked — ok.\n",
            "Quality pass:\n1. Q1 Reuse: checked — ok.\n",
            "Quality pass:\nQ1 Reuse: checked — ok.\nQ2 Tactics: checked — ok.\n",
            "Quality pass:\n- Q1–Q5: checked — all good.\n",
        )
        for body in layouts:
            rep = cqp.check_body(body)
            self.assertTrue(rep.format_advisory, (body[:50], rep))
            self.assertFalse(rep.missing_block, (body[:50], rep))
            self.assertFalse(rep.has_findings, (body[:50], rep))
            self.assertTrue(rep.needs_notice, (body[:50], rep))

    def test_format_advisory_message_documents_grammar_and_policy(self):
        rep = cqp.Report(False, True, (), (), ())
        md = cqp.format_markdown(rep)
        notice = cqp.format_notice_line(rep)
        self.assertIn("Format advisory", md)
        self.assertIn("Recognized form:", md)
        self.assertIn("author-review requirement (`policy/review.md`, `#review-cycle`)", md)
        self.assertIn("still applies to every accepted format", md)
        self.assertIn("pull_request.body", md)
        self.assertIn("complete, current `Quality pass:` supplied by the PR author", md)
        self.assertIn("Non-template `Quality pass` layout detected", notice)
        self.assertIn("policy/review.md applies to every accepted format", notice)


class LinearTimeTests(unittest.TestCase):
    def test_adversarial_60kb_inputs_stay_bounded(self):
        payloads = {
            "stars_header": "quality pass" + "*" * 60_000 + "!",
            "tildes_no_nl": "~" * 60_000,
            "tildes_many_lines": "~" * 30_000 + "\n~" * 15_000,
            "backticks_no_nl": "`" * 60_000,
            "unclosed_comments": "<!--" * 15_000,
            "closed_comment": "<!--" * 15_000 + "-->",
            "many_comments": "<!--x-->" * 7_500,
            "dots_in_q1": "Quality pass:\n- Q1 " + "a." * 30_000,
            "dot_stars_in_q1": "Quality pass:\n- Q1 " + ".***" * 15_000,
            "dashes_in_q1": "Quality pass:\n- Q1 " + " -" * 30_000,
            "parens_in_q1": "Quality pass:\n- Q1 " + "(" * 60_000,
            "balanced_parens": "Quality pass:\n- Q1 " + "(a)" * 20_000,
            "checked_slash": "Quality pass:\n- Q1: " + "checked/" * 7_500,
            "checked_colon": "Quality pass:\n- Q1: " + "checked: " * 7_500,
            "dup_q1_lines": "Quality pass:\n" + "- Q1: checked — reused `Foo`.\n" * 3_000,
            "hr_stars": "Quality pass:\n- Q1: checked — reused `Foo`.\n" + "*" * 60_000 + "!",
            "q1_reuse_label": "Quality pass:\n- Q1: " + "Reuse " * 10_000 + "!",
            "degenerate_comments": "<!-->" * 12_000,
            "colonless_blanks": "Quality pass\n" + "\n" * 30_000 + "prose\n",
            "colonless_repeated": "Quality pass\n" * 5_000,
            "multi_angle_mismatch": "Quality pass:\n- Q1: " + "<a> " * 15_000 + "x",
            "unclosed_angles": "Quality pass:\n- Q1: " + "<a" * 30_000,
            "setext_underlines": "Quality pass\n" + "-" * 60_000 + "\n",
            "receipt_long_sig": (
                "cslib-check receipt: head=0123456789ab base=fedcba987654 changed=1\n"
                "- sig_unchanged: PASS (" + " " * 30_000 + "1" * 15_000 + " | axioms: PASS (ok)\n"
                "- proof_lengths: PASS (0 >60L) | lint: PASS (hygiene)\n"
            ),
        }
        for name, text in payloads.items():
            t0 = time.perf_counter()
            cqp.check_body(text)
            elapsed = time.perf_counter() - t0
            self.assertLess(elapsed, 0.5, f"{name} took {elapsed:.3f}s")


class CliTests(unittest.TestCase):
    def _run_event(
        self,
        repo: Path,
        base: str,
        body: str,
        created_at: str,
        extra: list[str] = (),
        summary: Path | None = None,
    ) -> tuple[int, str, str]:
        event_path = repo / "event.json"
        event_path.write_text(
            json.dumps({"pull_request": {"body": body, "created_at": created_at}}),
            encoding="utf-8",
        )
        argv = ["--event", str(event_path), "--base", base, "--root", str(repo), *extra]
        env = {"GITHUB_STEP_SUMMARY": str(summary)} if summary else {}
        buf = io.StringIO()
        with mock.patch.dict(os.environ, env, clear=False), redirect_stdout(buf):
            code = cqp.main(argv)
        event_path.unlink()
        summ = summary.read_text(encoding="utf-8") if summary and summary.exists() else ""
        return code, buf.getvalue(), summ

    def test_pre_cutoff_and_non_library_emit_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _write_and_commit(repo, {"CslibFrontier/A.lean": "def a := 1\n"}, init=True)
            _write_and_commit(repo, {"CslibFrontier/A.lean": "def a := 2\n"})
            summary = repo / "summary.md"
            code, out, summ = self._run_event(
                repo, base, "No block.", PRE_CUTOFF, ["--github", "--strict"], summary
            )
            self.assertEqual((code, out, summ), (0, "", ""))

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _write_and_commit(repo, {"CslibFrontier.lean": "import A\n"}, init=True)
            _write_and_commit(repo, {
                "CslibFrontier.lean": "import A\n-- edit\n",
                "CslibFrontier/README.md": "docs\n",
                "CslibFrontierTests/T.lean": "def t := 1\n",
                "scripts/foo.py": "x = 1\n",
            })
            code, out, summ = self._run_event(
                repo, base, "No block.", POST_CUTOFF, ["--github", "--strict"], repo / "s.md"
            )
            self.assertEqual((code, out, summ), (0, "", ""))

    def test_deleted_library_file_counts_as_library_pr(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _write_and_commit(repo, {"CslibFrontier/Old.lean": "def x := 1\n"}, init=True)
            _write_and_commit(repo, delete=("CslibFrontier/Old.lean",))
            code, out, _ = self._run_event(repo, base, "Removed old.", POST_CUTOFF, ["--strict"])
            self.assertEqual(code, 1)
            self.assertIn("### Quality pass notice (advisory)", out)

    def test_github_notice_summary_caveat_and_strict_exit(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _write_and_commit(repo, {"README.md": "hi\n"}, init=True)
            _write_and_commit(repo, {"CslibFrontier/New.lean": "def x := 1\n"})
            partial = (
                "Quality pass:\n- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
                "- Q3: …\n- Q5: prose without tag.\n"
            )
            code, out, summ = self._run_event(
                repo, base, partial, POST_CUTOFF, ["--github"], repo / "s1.md"
            )
            self.assertEqual(code, 0)
            self.assertIn("::notice title=Quality pass notice::", out)
            self.assertIn("missing Q4", out)
            self.assertIn("empty/placeholder Q3", out)
            self.assertIn("no leading template status tag on Q5", out)
            self.assertIn("pull_request.body", summ)
            self.assertIn("complete, current `Quality pass:` supplied by the PR author", summ)
            self.assertIn("still applies to every accepted format", summ)
            self.assertEqual(self._run_event(repo, base, partial, POST_CUTOFF, ["--strict"])[0], 1)

            # Format advisory and missing status tags both stay exit 0 under --strict.
            adv_code, adv_out, adv_summ = self._run_event(
                repo, base, "Quality pass: Q1–Q5\n- Q1: checked — ok.\n",
                POST_CUTOFF, ["--github", "--strict"], repo / "s2.md",
            )
            self.assertEqual(adv_code, 0)
            self.assertIn("::notice title=Quality pass notice::", adv_out)
            self.assertIn("Format advisory:", adv_summ)

            no_tags = ("Quality pass:\n- Q1: ok note.\n- Q2: ok note.\n- Q3: ok note.\n"
                       "- Q4: ok note.\n- Q5: ok note.\n")
            self.assertEqual(self._run_event(repo, base, no_tags, POST_CUTOFF, ["--strict"])[0], 0)

            clean_code, clean_out, clean_summ = self._run_event(
                repo, base, CLEAN_BODY, POST_CUTOFF, ["--github", "--strict"], repo / "s3.md"
            )
            self.assertEqual(clean_code, 0)
            self.assertNotIn("::notice", clean_out)
            self.assertEqual(clean_summ, "")

    def test_pr_flag_and_error_skip_modes(self):
        payload = json.dumps({
            "createdAt": POST_CUTOFF,
            "body": "No block.",
            "files": [{"path": "CslibFrontier/Foo.lean"}],
        })
        ok = subprocess.CompletedProcess([], 0, stdout=payload, stderr="")
        buf = io.StringIO()
        with mock.patch.object(cqp.subprocess, "run", return_value=ok) as run_mock, redirect_stdout(buf):
            self.assertEqual(cqp.main(["--pr", "11020", "--strict"]), 1)
        self.assertIn("No `Quality pass:`", buf.getvalue())
        self.assertEqual(run_mock.call_count, 1)

        # >100-file PR where the first 100 files are non-library falls back to `gh api --paginate`
        # and finds a library file past index 100.
        trunc_payload = json.dumps({
            "createdAt": POST_CUTOFF,
            "body": "No block.",
            "changedFiles": 105,
            "files": [{"path": f"CslibFrontierTests/T{i}.lean"} for i in range(100)],
        })
        paged_files = "\n".join(
            [f"CslibFrontierTests/T{i}.lean" for i in range(100)]
            + ["CslibFrontier/LateLib.lean"]
        ) + "\n"
        side_effects = [
            subprocess.CompletedProcess([], 0, stdout=trunc_payload, stderr=""),
            subprocess.CompletedProcess([], 0, stdout=paged_files, stderr=""),
        ]
        buf = io.StringIO()
        with mock.patch.object(cqp.subprocess, "run", side_effect=side_effects) as run_mock, \
                redirect_stdout(buf):
            self.assertEqual(cqp.main(["--pr", "12999", "--strict"]), 1)
        self.assertIn("No `Quality pass:`", buf.getvalue())
        self.assertEqual(run_mock.call_count, 2)
        self.assertIn("--paginate", run_mock.call_args_list[1].args[0])

        # Non-library PR with <100 files does NOT trigger a redundant pagination call.
        small_nonlib = json.dumps({
            "createdAt": POST_CUTOFF,
            "body": "No block.",
            "changedFiles": 2,
            "files": [{"path": "scripts/a.py"}, {"path": "scripts/b.py"}],
        })
        with mock.patch.object(
            cqp.subprocess, "run",
            return_value=subprocess.CompletedProcess([], 0, stdout=small_nonlib, stderr=""),
        ) as run_mock, redirect_stdout(io.StringIO()):
            self.assertEqual(cqp.main(["--pr", "13000", "--strict"]), 0)
        self.assertEqual(run_mock.call_count, 1)

        err = subprocess.CalledProcessError(1, ["gh"], stderr="boom")
        buf = io.StringIO()
        with mock.patch.object(cqp.subprocess, "run", side_effect=err), redirect_stdout(buf):
            self.assertEqual(cqp.main(["--pr", "11020"]), 0)
        self.assertIn("skipped", buf.getvalue())

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _write_and_commit(repo, {"README.md": "hi\n"}, init=True)
            code, out, _ = self._run_event(repo, "nonexistent-ref", "No block.", POST_CUTOFF)
            self.assertEqual(code, 0)
            self.assertIn("skipped", out)

            bad = repo / "bad.md"
            bad.write_bytes(b"\xff\xfe")
            buf = io.StringIO()
            with redirect_stdout(buf):
                self.assertEqual(cqp.main(["--file", str(bad)]), 0)
            self.assertIn("skipped", buf.getvalue())
            with self.assertRaises(SystemExit):
                cqp.main(["--file", str(bad), "--strict"])

            good = repo / "good.md"
            good.write_text(CLEAN_BODY, encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                self.assertEqual(cqp.main(["--file", str(good), "--created-at", "not-a-date"]), 0)
            self.assertIn("skipped", buf.getvalue())
            with self.assertRaises(SystemExit):
                cqp.main(["--file", str(good), "--created-at", "not-a-date", "--strict"])

    def test_escape_workflow_command_chars(self):
        self.assertEqual(cqp.escape("100%\r\nok"), "100%25%0D%0Aok")


VALID_RECEIPT = """\
Refactor proof scripts without touching public signatures.

cslib-check receipt: head=0123456789ab base=fedcba987654 changed=2
- sig_unchanged: PASS (strict, 2 module(s), 14 decl(s) unchanged) | axioms: PASS (source scan 2 Lean file(s), TimeM)
- proof_lengths: PASS (120 -> 78 (-42L), 0 >60L) | lint: PASS (hygiene, changed-files, encoding, ratchets, docstrings)
"""


class PrReceiptTests(unittest.TestCase):
    def test_valid_strict_receipt_accepted_alone_and_with_template_placeholders(self):
        rep = cqp.check_body(VALID_RECEIPT, expected_head="0123456789abcdef0123456789abcdef01234567")
        self.assertTrue(rep.pr_receipt)
        self.assertFalse(rep.needs_notice)
        self.assertFalse(rep.has_findings)
        self.assertEqual(rep.receipt_errors, ())

        # Advisory `proof_lengths: WARN` is still accepted on strict refactors.
        warn_pl = VALID_RECEIPT.replace(
            "proof_lengths: PASS (120 -> 78 (-42L), 0 >60L)",
            "proof_lengths: WARN (120 -> 78 (-42L), advisory >60L/split/packing)",
        )
        rep_warn = cqp.check_body(warn_pl, expected_head="0123456789abcdef")
        self.assertTrue(rep_warn.pr_receipt)
        self.assertFalse(rep_warn.needs_notice)

        # Unfilled PR template placeholders + valid strict receipt is accepted cleanly.
        template = (REPO / ".github/pull_request_template.md").read_text(encoding="utf-8")
        rep_tpl = cqp.check_body(template + "\n" + VALID_RECEIPT, expected_head="0123456789ab")
        self.assertTrue(rep_tpl.pr_receipt)
        self.assertFalse(rep_tpl.needs_notice)

        # Standalone ATX heading wrapping receipt header also works.
        atx = VALID_RECEIPT.replace("cslib-check receipt:", "### cslib-check receipt:")
        self.assertTrue(cqp.check_body(atx, expected_head="0123456789ab").pr_receipt)

    def test_complete_quality_pass_with_informational_non_strict_receipt_passes(self):
        info_receipt = (
            "cslib-check receipt: head=0123456789ab base=fedcba987654 changed=2\n"
            "- sig_unchanged: not-run (pass --sig-before-lib-dir) | axioms: PASS (source scan 2 Lean file(s), TimeM)\n"
            "- proof_lengths: PASS (0 >60L) | lint: PASS (hygiene, changed-files, encoding, ratchets)\n"
        )
        rep = cqp.check_body(CLEAN_BODY + "\n" + info_receipt)
        self.assertFalse(rep.needs_notice)
        self.assertFalse(rep.has_findings)
        self.assertFalse(rep.pr_receipt)
        self.assertEqual(rep.receipt_errors, ())

        # No blank line between Q5 and receipt header still keeps Q5 clean.
        rep_tight = cqp.check_body(CLEAN_BODY.rstrip("\n") + "\n" + info_receipt)
        self.assertFalse(rep_tight.needs_notice)

    def test_invalid_receipts_are_strictly_rejected(self):
        cases = {
            "dirty_head": VALID_RECEIPT.replace("head=0123456789ab", "head=0123456789ab-dirty"),
            "short_head": VALID_RECEIPT.replace("head=0123456789ab", "head=012345"),
            "missing_base": VALID_RECEIPT.replace("base=fedcba987654 ", ""),
            "zero_changed": VALID_RECEIPT.replace("changed=2", "changed=0"),
            "sig_not_run": VALID_RECEIPT.replace(
                "PASS (strict, 2 module(s), 14 decl(s) unchanged)",
                "not-run (pass --sig-before-lib-dir or --sig-before-snapshot)",
            ),
            "sig_allow_added": VALID_RECEIPT.replace(
                "(strict, 2 module(s), 14 decl(s) unchanged)",
                "(allow-added-lemmas, 2 module(s), 14 decl(s) unchanged)",
            ),
            "sig_ignore_exposed": VALID_RECEIPT.replace(
                "(strict, 2 module(s), 14 decl(s) unchanged)",
                "(strict, ignore-exposed, 2 module(s), 14 decl(s) unchanged)",
            ),
            "sig_zero_modules": VALID_RECEIPT.replace("2 module(s)", "0 module(s)"),
            "sig_zero_then_one_module": VALID_RECEIPT.replace(
                "2 module(s), 14 decl(s) unchanged", "0 module(s), see 1 module"
            ),
            "sig_unanchored_strict": VALID_RECEIPT.replace(
                "(strict, 2 module(s), 14 decl(s) unchanged)",
                "(custom, 2 module(s), (strict))",
            ),
            "sig_underscore_allow_added": VALID_RECEIPT.replace(
                "14 decl(s) unchanged", "14 decl(s), allow_added"
            ),
            "sig_underscore_ignore_exposed": VALID_RECEIPT.replace(
                "14 decl(s) unchanged", "14 decl(s), ignore_exposed"
            ),
            "sig_underscore_no_build_check": VALID_RECEIPT.replace(
                "14 decl(s) unchanged", "14 decl(s), no_build_check"
            ),
            "sig_added_count": VALID_RECEIPT.replace(
                "14 decl(s) unchanged", "14 decl(s) unchanged, 2 added"
            ),
            "sig_strict_spoof": VALID_RECEIPT.replace("(strict,", "(strict-axioms,"),
            "dup_head_token": VALID_RECEIPT.replace(
                "head=0123456789ab", "head=0123456789ab head=0123456789ab-dirty"
            ),
            "dup_sig_key": VALID_RECEIPT.replace(
                "- sig_unchanged: PASS (strict, 2 module(s), 14 decl(s) unchanged)",
                "- sig_unchanged: FAIL (1 modified) | sig_unchanged: PASS (strict, 2 module(s), 14 decl(s) unchanged)",
            ),
            "axioms_fail": VALID_RECEIPT.replace(
                "axioms: PASS (source scan 2 Lean file(s), TimeM)",
                "axioms: FAIL (1 forbidden construct)",
            ),
            "proof_lengths_fail": VALID_RECEIPT.replace(
                "proof_lengths: PASS (120 -> 78 (-42L), 0 >60L)",
                "proof_lengths: FAIL (proof_lengths.py exited 1)",
            ),
            "lint_warn": VALID_RECEIPT.replace(
                "lint: PASS (hygiene, changed-files, encoding, ratchets, docstrings)",
                "lint: WARN (advisory)",
            ),
            "missing_lint": VALID_RECEIPT.replace(
                " | lint: PASS (hygiene, changed-files, encoding, ratchets, docstrings)", ""
            ),
            "placeholder_detail": VALID_RECEIPT.replace(
                "lint: PASS (hygiene, changed-files, encoding, ratchets, docstrings)",
                "lint: PASS (TODO)",
            ),
        }
        for label, body in cases.items():
            rep = cqp.check_body(body)
            self.assertFalse(rep.pr_receipt, label)
            self.assertTrue(rep.has_findings, label)
            self.assertTrue(rep.receipt_errors, label)
            md = cqp.format_markdown(rep)
            notice = cqp.format_notice_line(rep)
            self.assertIn("cslib-check receipt:", md, label)
            self.assertIn("Invalid `cslib-check receipt:`", notice, label)

        # Head SHA mismatch, whitespace, and short expected_head are rejected.
        for bad_exp in ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "   ", "0"):
            rep_stale = cqp.check_body(VALID_RECEIPT, expected_head=bad_exp)
            self.assertFalse(rep_stale.pr_receipt, bad_exp)
            self.assertTrue(rep_stale.has_findings, bad_exp)
            self.assertTrue(rep_stale.receipt_errors, bad_exp)

        # Fenced receipt is stripped and treated as missing block.
        fenced = f"```text\n{VALID_RECEIPT}\n```\n"
        rep_fenced = cqp.check_body(fenced)
        self.assertTrue(rep_fenced.missing_block)
        self.assertFalse(rep_fenced.pr_receipt)

        # Unfilled template + invalid receipt surfaces both placeholder Q1-Q5 and receipt_errors.
        template = (REPO / ".github/pull_request_template.md").read_text(encoding="utf-8")
        dirty = VALID_RECEIPT.replace("head=0123456789ab", "head=0123456789ab-dirty")
        rep_mix = cqp.check_body(template + "\n" + dirty)
        self.assertFalse(rep_mix.missing_block)
        self.assertTrue(rep_mix.has_findings)
        self.assertTrue(any("dirty" in e for e in rep_mix.receipt_errors))
        md_mix = cqp.format_markdown(rep_mix)
        notice_mix = cqp.format_notice_line(rep_mix)
        self.assertIn("Empty or placeholder items", md_mix)
        self.assertIn("dirty", md_mix)
        self.assertNotIn("no `Quality pass:` (Q1–Q5) block found", notice_mix)
        self.assertIn("empty/placeholder Q1", notice_mix)
        self.assertIn("accompanying `cslib-check receipt:` invalid", notice_mix)

        # Partial Quality pass (missing Q5) + informational receipt preserves Q5 finding cleanly.
        partial_qp = (
            "Quality pass:\n"
            "- Q1: checked — reused `Foo`.\n- Q2: checked — used `simp`.\n"
            "- Q3: checked — verified `n = 0`.\n- Q4: checked — 20 lines.\n\n"
            + VALID_RECEIPT.replace(
                "PASS (strict, 2 module(s), 14 decl(s) unchanged)",
                "not-run (pass --sig-before-lib-dir)",
            )
        )
        rep_part = cqp.check_body(partial_qp)
        self.assertFalse(rep_part.missing_block)
        self.assertEqual(rep_part.missing_items, ("Q5",))
        self.assertIn("Missing items: `Q5`", cqp.format_markdown(rep_part))
        self.assertIn("missing Q5", cqp.format_notice_line(rep_part))
        self.assertNotIn("no `Quality pass:` (Q1–Q5) block found", cqp.format_notice_line(rep_part))

        # Non-template Quality pass + informational receipt remains non-blocking format_advisory.
        non_tpl_with_info = (
            "Quality pass: Q1–Q5 checked manually.\n\n"
            + VALID_RECEIPT.replace(
                "PASS (strict, 2 module(s), 14 decl(s) unchanged)",
                "not-run (pass --sig-before-lib-dir)",
            )
        )
        rep_adv = cqp.check_body(non_tpl_with_info)
        self.assertTrue(rep_adv.format_advisory)
        self.assertFalse(rep_adv.has_findings)
        self.assertFalse(rep_adv.missing_block)

    def test_cli_event_and_pr_verify_receipt_head_sha(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _write_and_commit(repo, {"CslibFrontier/A.lean": "def a := 1\n"}, init=True)
            head = _write_and_commit(repo, {"CslibFrontier/A.lean": "def a := 2\n"})
            receipt = VALID_RECEIPT.replace("head=0123456789ab", f"head={head[:12]}")

            # Matching event head.sha passes under --strict.
            ev = repo / "event.json"
            ev.write_text(
                json.dumps({
                    "pull_request": {
                        "body": receipt,
                        "created_at": POST_CUTOFF,
                        "head": {"sha": head},
                    }
                }),
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cqp.main(["--event", str(ev), "--base", base, "--root", str(repo), "--strict"])
            self.assertEqual(rc, 0, buf.getvalue())
            self.assertIn("valid strict `cslib-check receipt:` accepted", buf.getvalue())

            # Mismatched event head.sha fails under --strict.
            ev.write_text(
                json.dumps({
                    "pull_request": {
                        "body": receipt,
                        "created_at": POST_CUTOFF,
                        "head": {"sha": "deadbeef" * 5},
                    }
                }),
                encoding="utf-8",
            )
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = cqp.main(["--event", str(ev), "--base", base, "--root", str(repo), "--strict"])
            self.assertEqual(rc2, 1)
            self.assertIn("does not match current PR head", buf2.getvalue())

            # `--pr` extracts `headRefOid` automatically.
            pr_payload = json.dumps({
                "createdAt": POST_CUTOFF,
                "body": receipt,
                "headRefOid": head,
                "files": [{"path": "CslibFrontier/A.lean"}],
            })
            ok = subprocess.CompletedProcess([], 0, stdout=pr_payload, stderr="")
            buf3 = io.StringIO()
            with mock.patch.object(cqp.subprocess, "run", return_value=ok), redirect_stdout(buf3):
                rc3 = cqp.main(["--pr", "19999", "--strict"])
            self.assertEqual(rc3, 0, buf3.getvalue())


if __name__ == "__main__":
    unittest.main()
