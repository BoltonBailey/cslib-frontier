# Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Christian Reitwiessner, Samuel Schlesinger
"""Regressions for the results inventory validator, topic taxonomy, and review provenance."""
import contextlib
import copy
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import results_registry as registry  # noqa: E402


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="codex-results-registry-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "CslibFrontier").mkdir()
        (self.root / "CslibFrontier/Example.lean").write_text("/-! [Example2026] -/\n")
        (self.root / "CslibFrontier/Corollary.lean").write_text("/-! corollary mod -/\n")
        (self.root / "references.bib").write_text("@article{Example2026, title={An example}}\n")
        self.entry = {
            "id": "example",
            "title": "A result",
            "topic": "counting classes",
            "module": "CslibFrontier.Example",
            "theorems": ["Cslib.example"],
            "scope": "One bounded model.",
            "source_review": "recorded",
            "sources": [
                {
                    "bib_key": "Example2026",
                    "source_theorem": "Theorem 1",
                    "locator": "Section 2, p. 3",
                }
            ],
        }
        self.constant = {"m": "CslibFrontier.Example", "k": "thm", "e": "axiom"}

    def test_missing_paper_module_and_duplicate(self):
        for change in (
            lambda e: e.update(module="CslibFrontier.Missing"),
            lambda e: e["sources"][0].update(bib_key="Missing2026"),
            lambda e: e.update(module="Complexity../Example"),
        ):
            entry = copy.deepcopy(self.entry)
            change(entry)
            with self.assertRaises(ValueError):
                registry.validate([entry], self.root)
        with self.assertRaisesRegex(ValueError, "duplicate result id"):
            registry.validate([self.entry, self.entry], self.root)
        other = dict(self.entry, id="other")
        with self.assertRaisesRegex(ValueError, "Duplicate theorem"):
            registry.validate([self.entry, other], self.root)

    def test_source_theorem_identifier_must_be_explicit_and_nonblank_if_recorded(self):
        for change in (
            lambda r: r.pop("source_theorem"),
            lambda r: r.update(source_theorem=""),
            lambda r: r.update(source_theorem="  "),
            lambda r: r.update(source_theorem=3),
        ):
            entry = copy.deepcopy(self.entry)
            change(entry["sources"][0])
            with self.assertRaisesRegex(ValueError, "source theorem identifier"):
                registry.validate([entry], self.root)
        entry = copy.deepcopy(self.entry)
        entry["sources"][0]["source_theorem"] = None
        registry.validate([entry], self.root)
        self.assertFalse(registry.enrich_entry(entry)["locators_verified"])
        rendered = registry.markdown([entry], self.root)
        self.assertIn("source theorem not yet identified", rendered)
        self.assertIn("Section 2, p. 3", rendered)
        entry["sources"][0]["source_theorem"] = "Theorem 1"
        entry["sources"][0]["locator"] = None
        self.assertFalse(registry.enrich_entry(entry)["locators_verified"])
        rendered = registry.markdown([entry], self.root)
        self.assertIn("(Theorem 1)", rendered)
        self.assertIn("section/page locator not collected", rendered)
        self.assertNotIn("source theorem not yet identified", rendered)

    def test_original_results_allow_empty_sources_while_cited_results_forbid_them(self):
        cited_empty = dict(self.entry, sources=[])
        with self.assertRaisesRegex(ValueError, "Recorded sources required"):
            registry.validate([cited_empty], self.root)
        bad_flag = dict(self.entry, original="yes")
        with self.assertRaisesRegex(ValueError, "bool"):
            registry.validate([bad_flag], self.root)

        original = dict(self.entry, id="orig-bound", original=True, sources=[])
        registry.validate([original], self.root)
        enriched = registry.enrich_entry(original)
        self.assertTrue(enriched["original"])
        self.assertEqual(enriched["sources"], [])
        self.assertTrue(enriched["locators_verified"])
        md = registry.markdown([enriched], self.root)
        self.assertIn("*(original)*", md)
        self.assertIn("library-original result", md)
        papers_md = registry.markdown([enriched], self.root, papers=True)
        self.assertIn("## Original results (no external source)", papers_md)

    def test_review_provenance_never_upgrades_agent_checks_to_human_reviewed(self):
        # Legacy outside-fleet prose -> external_agent_reviewed, NEVER human_reviewed.
        ext = dict(
            self.entry,
            scope="Bound holds. Outside-fleet source check: https://example.invalid/pr/1#review-2.",
        )
        enriched_ext = registry.enrich_entry(ext)
        self.assertEqual(enriched_ext["review_status"], "external_agent_reviewed")
        self.assertIn("Outside-fleet source check:", enriched_ext["review_note"])
        self.assertNotEqual(enriched_ext["review_status"], "human_reviewed")

        # Legacy general Source check -> agent_reviewed, NEVER human_reviewed.
        agent = dict(
            self.entry,
            scope="Bound holds. Source check: independent agent review (codex-a1b2) on PR #42.",
        )
        enriched_agent = registry.enrich_entry(agent)
        self.assertEqual(enriched_agent["review_status"], "agent_reviewed")

        # Pending/awaiting prose stays `recorded`.
        pending = dict(
            self.entry,
            scope="Bound holds. Awaits outside-fleet source check on the PR.",
        )
        self.assertEqual(registry.enrich_entry(pending)["review_status"], "recorded")

        # Every explicit non-recorded tier requires a nonempty review_note.
        for tier in ("agent_reviewed", "external_agent_reviewed", "human_reviewed"):
            with self.subTest(tier=tier), self.assertRaisesRegex(ValueError, "review_note"):
                registry.validate([dict(self.entry, source_review=tier, review_note="")], self.root)

        # Agent-attributed notes are always rejected on `human_reviewed`.
        for agent_note in (
            "outside-fleet agent review (reviewer-codex) on PR #9",
            "Checked by reviewer-agy at abc123",
            "Verified by reviewer-jetski on PR #12",
            "Checked by gemini_w3 against v1 PDF",
            "codex_20261130 source check",
            "claude-rev-1 checked Theorem 2",
            "agent-reviewed on PR #5",
            "Independent AI review of section 3",
        ):
            with self.subTest(note=agent_note), self.assertRaisesRegex(
                ValueError, "Agent review must not"
            ):
                registry.validate(
                    [dict(self.entry, source_review="human_reviewed", review_note=agent_note)],
                    self.root,
                )

        # Valid explicit agent_reviewed and human_reviewed entries validate cleanly.
        explicit_agent = dict(
            self.entry,
            source_review="agent_reviewed",
            review_note="Non-author agent reviewer-jetski on PR #10 against Example2026 p. 3.",
        )
        registry.validate([explicit_agent], self.root)
        self.assertEqual(registry.enrich_entry(explicit_agent)["review_status"], "agent_reviewed")

        human = dict(
            self.entry,
            source_review="human_reviewed",
            review_note="Jane Doe, 2026-11-30, checked against published PDF p. 3.",
        )
        registry.validate([human], self.root)
        self.assertEqual(registry.enrich_entry(human)["review_status"], "human_reviewed")

    def test_parse_source_registry_ignores_keywords_inside_scope_strings_and_comments(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        (entries_dir / "Spoof.lean").write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Example

-- original := true review := .humanReviewed reviewNote := "comment spoof"
register_result "no-spoof" where
  title := "Plain recorded entry"
  topic := "counting classes"
  sources := [{ paper := Example2026, theorem := "Theorem [1]", locator := "pp. [2, 3]" }]
  theorems := [Cslib.example]
  scope := "Mentions original := true and review := .humanReviewed and reviewNote := \\"fake\\" \
    and corollaries := [Fake.cor] inside prose without setting them."
""",
            encoding="utf-8",
        )
        parsed = registry.parse_source_registry(self.root)
        self.assertEqual(len(parsed), 1)
        got = parsed[0]
        self.assertFalse(got["original"])
        self.assertEqual(got["source_review"], "recorded")
        self.assertEqual(got["review_status"], "recorded")
        self.assertEqual(got["review_note"], "")
        self.assertEqual(got["corollaries"], [])
        self.assertEqual(got["sources"][0]["source_theorem"], "Theorem [1]")
        self.assertEqual(got["sources"][0]["locator"], "pp. [2, 3]")

        # `collect()` skips scanning registry files when `registry_file` is already present.
        present = dict(
            self.entry,
            registry_file="CslibFrontierResults/Entries/Spoof.lean",
            registry_line=5,
        )
        with patch.object(
            registry, "load_lean_registry", return_value={"schema_version": 1, "results": [present]}
        ), patch.object(registry, "resolve_registry_locations") as loc_scan:
            collected = registry.collect(self.root)
        loc_scan.assert_not_called()
        self.assertEqual(collected[0]["registry_line"], 5)

    def test_corollaries_allow_cross_module_public_theorems(self):
        entry = dict(
            self.entry,
            corollaries=["Cslib.example_corollary"],
            corollary_modules={"Cslib.example_corollary": "CslibFrontier.Corollary"},
        )
        registry.validate([entry], self.root)
        cor_const = {"m": "CslibFrontier.Corollary", "k": "thm", "e": "axiom"}
        registry.validate_constants(
            [entry],
            {"Cslib.example": self.constant, "Cslib.example_corollary": cor_const},
        )
        # Reject non-theorem or wrong module on corollary.
        with self.assertRaisesRegex(ValueError, "Corollary is not a public theorem"):
            registry.validate_constants(
                [entry],
                {"Cslib.example": self.constant, "Cslib.example_corollary": dict(cor_const, k="def")},
            )
        with self.assertRaisesRegex(ValueError, "defined in CslibFrontier.Corollary"):
            registry.validate_constants(
                [entry],
                {"Cslib.example": self.constant, "Cslib.example_corollary": dict(cor_const, m="CslibFrontier.Example")},
            )
        # Reject corollary duplicating primary theorem.
        dup = dict(self.entry, corollaries=["Cslib.example"])
        with self.assertRaisesRegex(ValueError, "Duplicate corollary"):
            registry.validate([dup], self.root)

    def test_registry_location_enrichment_and_validation(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        reg_file = entries_dir / "Sample.lean"
        reg_file.write_text(
            '-- header\n\nregister_result "example" where\n  title := "A result"\n',
            encoding="utf-8",
        )
        locations = registry.resolve_registry_locations(self.root)
        self.assertEqual(locations["example"], ("CslibFrontierResults/Entries/Sample.lean", 3))
        enriched = registry.enrich_entry(self.entry, locations)
        self.assertEqual(enriched["registry_file"], "CslibFrontierResults/Entries/Sample.lean")
        self.assertEqual(enriched["registry_line"], 3)
        registry.validate([enriched], self.root)

        with self.assertRaisesRegex(ValueError, "Out-of-range registry_line"):
            registry.validate([dict(enriched, registry_line=99)], self.root)
        with self.assertRaisesRegex(ValueError, "Invalid registry_file"):
            registry.validate([dict(enriched, registry_file="../evil.lean")], self.root)

    def test_compiled_rejects_missing_private_definition_axiom_and_wrong_owner(self):
        registry.validate_constants([self.entry], {"Cslib.example": self.constant})
        variants = [
            {},
            {"Cslib.example": dict(self.constant, e="")},
            {"Cslib.example": dict(self.constant, k="def")},
            {"Cslib.example": dict(self.constant, k="axiom")},
            {"Cslib.example": dict(self.constant, m="CslibFrontier.Other")},
        ]
        for constants in variants:
            with self.subTest(constants=constants), self.assertRaises(ValueError):
                registry.validate_constants([self.entry], constants)

    def test_stale_output_is_rejected_before_metadata_is_read(self):
        with patch.object(
            registry.lean_outputs,
            "run",
            side_effect=subprocess.CalledProcessError(1, ["lake", "build", "--no-build"]),
        ), patch.object(registry.lean_outputs, "load_constants") as load:
            with self.assertRaises(subprocess.CalledProcessError):
                registry.compiled_constants([self.entry])
            load.assert_not_called()

    def test_collect_preserves_legacy_json_keys_and_adds_structured_metadata(self):
        manifest = {"schema_version": 1, "results": [self.entry]}
        with patch.object(registry, "load_lean_registry", return_value=manifest):
            collected = registry.collect(self.root)
        self.assertEqual(len(collected), 1)
        got = collected[0]
        # Every legacy key stays byte-for-byte compatible.
        for key, value in self.entry.items():
            self.assertEqual(got[key], value)
        # New structured metadata keys are populated.
        self.assertEqual(got["canonical_topic"], "counting complexity")
        self.assertEqual(got["area"], "complexity")
        self.assertFalse(got["original"])
        self.assertEqual(got["review_status"], "recorded")
        self.assertEqual(got["review_note"], "")
        self.assertEqual(got["corollaries"], [])
        self.assertIsNone(got["registry_file"])
        self.assertIsNone(got["registry_line"])
        self.assertTrue(got["locators_verified"])

        for change in (
            lambda m: m.update(schema_version=2),
            lambda m: m.update(results={}),
            lambda m: m["results"][0].update(source_review="module-citations"),
        ):
            broken = copy.deepcopy(manifest)
            change(broken)
            with self.subTest(manifest=broken), patch.object(
                registry, "load_lean_registry", return_value=broken
            ), self.assertRaises(ValueError):
                registry.collect(self.root)

    def test_topic_taxonomy_merges_fallbacks_and_cli_flags(self):
        # Every canonical topic and registered alias maps into a known non-uncategorized area.
        for canonical, (area, aliases) in registry.CANONICAL_TOPICS.items():
            self.assertIn(area, registry.AREA_ORDER)
            self.assertNotEqual(area, "uncategorized")
            self.assertEqual(registry.resolve_topic(canonical), (canonical, area, True))
            for alias in aliases:
                self.assertEqual(registry.resolve_topic(alias), (canonical, area, True))

        # Synonym merges consolidate related freeform spellings.
        self.assertEqual(
            registry.resolve_topic("algorithmic mechanism design"),
            ("mechanism design", "game theory and economics", True),
        )
        self.assertEqual(
            registry.resolve_topic("counting classes"),
            ("counting complexity", "complexity", True),
        )
        self.assertEqual(
            registry.resolve_topic("extremal combinatorics"),
            ("combinatorics", "combinatorics, probability and analysis", True),
        )

        # Unmapped freeform topics degrade gracefully to `uncategorized` rather than breaking
        # unrelated PRs that introduce a new topic; `--warn-unmapped-topics` and `--strict-topics`
        # remain explicit opt-in CLI checks.
        self.assertEqual(
            registry.resolve_topic("exotic hypercomputation"),
            ("exotic hypercomputation", "uncategorized", False),
        )
        unmapped_entry = dict(self.entry, id="custom", topic="exotic hypercomputation")
        registry.validate([unmapped_entry], self.root)
        enriched_unmapped = registry.enrich_entry(unmapped_entry)
        self.assertEqual(enriched_unmapped["canonical_topic"], "exotic hypercomputation")
        self.assertEqual(enriched_unmapped["area"], "uncategorized")

        report = registry.topics_report([self.entry, unmapped_entry])
        self.assertIn("counting complexity", report)
        self.assertIn("`counting classes` (1)", report)
        self.assertIn("`exotic hypercomputation`", report)

        # `--warn-unmapped-topics` warns on stderr and succeeds; `--strict-topics` exits 1.
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(
            registry, "collect", return_value=[enriched_unmapped]
        ), contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            rc = registry.main(["--topics", "--warn-unmapped-topics"])
        self.assertEqual(rc, 0)
        self.assertIn("warning: unmapped topic 'exotic hypercomputation'", stderr.getvalue())

        strict_err = io.StringIO()
        with patch.object(
            registry, "collect", return_value=[enriched_unmapped]
        ), contextlib.redirect_stderr(strict_err), self.assertRaises(SystemExit) as cm:
            registry.main(["--strict-topics"])
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("unmapped topic", strict_err.getvalue())

        strict_ok = io.StringIO()
        with patch.object(
            registry, "collect", return_value=[registry.enrich_entry(self.entry)]
        ), contextlib.redirect_stdout(strict_ok):
            self.assertEqual(registry.main(["--strict-topics"]), 0)

    def test_lean_export_checks_freshness_then_runs_exporter_in_requested_root(self):
        manifest = {"schema_version": 1, "results": [self.entry]}
        with patch.object(
            registry.subprocess,
            "run",
            side_effect=[
                subprocess.CompletedProcess([], 0, "", ""),
                subprocess.CompletedProcess([], 0, json.dumps(manifest), ""),
            ],
        ) as run:
            self.assertEqual(registry.load_lean_registry(self.root), manifest)
        self.assertEqual(
            [call.args[0] for call in run.call_args_list],
            [
                ["lake", "build", "--no-build", "CslibFrontierResults"],
                ["lake", "env", "lean", "--run", "scripts/ExportResults.lean"],
            ],
        )
        for call in run.call_args_list:
            self.assertEqual(
                call.kwargs, dict(cwd=self.root, text=True, check=True, capture_output=True)
            )

    def test_lean_export_refuses_stale_outputs_and_failed_export(self):
        failure = subprocess.CalledProcessError(1, ["lake"], stderr="stale output")
        for outcomes, expected_calls in (
            ([failure], 1),
            ([subprocess.CompletedProcess([], 0), failure], 2),
        ):
            with self.subTest(expected_calls=expected_calls), patch.object(
                registry.subprocess, "run", side_effect=outcomes
            ) as run:
                with self.assertRaises(subprocess.CalledProcessError):
                    registry.load_lean_registry(self.root)
                self.assertEqual(run.call_count, expected_calls)

    def test_lean_export_rejects_invalid_json(self):
        with patch.object(
            registry.subprocess,
            "run",
            side_effect=[
                subprocess.CompletedProcess([], 0),
                subprocess.CompletedProcess([], 0, "Lean error"),
            ],
        ):
            with self.assertRaisesRegex(ValueError, "valid JSON"):
                registry.load_lean_registry(self.root)

    def test_indexes_resolve_declaration_and_bibliography_targets(self):
        text = registry.markdown([self.entry], self.root)
        self.assertIn("CslibFrontier/Example.html#Cslib.example", text)
        self.assertIn("references.bib#L1", text)
        self.assertIn("Theorem 1", text)
        self.assertIn("Section 2, p. 3", text)
        self.assertIn("not newly source-verified", text)
        papers = registry.markdown([self.entry], self.root, papers=True)
        self.assertIn("## [Example2026]", papers)


if __name__ == "__main__":
    unittest.main()
