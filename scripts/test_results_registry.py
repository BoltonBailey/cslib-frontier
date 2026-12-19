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

    def test_results_export_and_no_build_check_skip_redundant_lake_and_lean_runs(self):
        manifest = {"schema_version": 1, "results": [self.entry]}
        export_file = self.root / "results_export.json"
        export_file.write_text(json.dumps(manifest), encoding="utf-8")

        # Precomputed `--results-export` skips both `lake build --no-build` and `ExportResults.lean`.
        with patch.object(
            registry.subprocess, "run", side_effect=AssertionError("subprocess should not run")
        ):
            self.assertEqual(
                registry.load_lean_registry(self.root, results_export=export_file), manifest
            )
            collected = registry.collect(self.root, check_build=False, results_export=export_file)
            self.assertEqual(len(collected), 1)
            self.assertEqual(collected[0]["id"], "example")

        # `compiled_constants(..., check_build=False)` skips `lake build --no-build *modules`.
        with patch.object(
            registry.lean_outputs, "run", side_effect=AssertionError("lake --no-build should not run")
        ), patch.object(
            registry.lean_outputs, "load_constants", return_value=({"Cslib.example": self.constant}, [])
        ) as load:
            consts = registry.compiled_constants([self.entry], check_build=False)
        self.assertEqual(consts, {"Cslib.example": self.constant})
        load.assert_called_once()

        # `--from-source` rejects `--results-export`.
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as cm:
            registry.main(["--from-source", "--results-export", str(export_file)])
        self.assertEqual(cm.exception.code, 2)

    def test_reviewed_entries_require_verified_locators_with_legacy_allowlist(self):
        note = "Non-author agent reviewer-jetski on PR #10 against Example2026 p. 3."

        # Explicit non-recorded review tiers reject `unverified` (`None`) theorem or locator.
        for tier, rev_note in (
            ("agent_reviewed", note),
            ("external_agent_reviewed", note),
            ("human_reviewed", "Jane Doe, 2026-12-07, checked against published PDF p. 3."),
        ):
            for field in ("source_theorem", "locator"):
                entry = copy.deepcopy(self.entry)
                entry["source_review"] = tier
                entry["review_note"] = rev_note
                entry["sources"][0][field] = None
                with self.subTest(tier=tier, field=field), self.assertRaisesRegex(
                    ValueError, "unverified source theorem/locator.*Example2026"
                ):
                    registry.validate([entry], self.root)

        # Inline `unverified` / `not verified` caveats inside `locator` or `source_theorem` fail.
        for field, bad_val in (
            ("locator", "MIT manuscript, Sec. 2.2.1, p. 4 (STOC pagination unverified)"),
            ("locator", "Section 3 (journal pagination not verified)"),
            ("source_theorem", "Theorem 1 (numbering unverified)"),
        ):
            entry = copy.deepcopy(self.entry)
            entry["source_review"] = "agent_reviewed"
            entry["review_note"] = note
            entry["sources"][0][field] = bad_val
            with self.subTest(field=field, bad_val=bad_val), self.assertRaisesRegex(
                ValueError, "pagination unverified"
            ):
                registry.validate([entry], self.root)

        # Legacy `Outside-fleet source check:` prose in `scope` also triggers the ratchet
        # on both raw and enriched entries.
        inferred_bad = copy.deepcopy(self.entry)
        inferred_bad["scope"] = "Bound holds. Outside-fleet source check: https://example.invalid/pr/1."
        inferred_bad["sources"][0]["locator"] = None
        for label, candidate in (
            ("raw", inferred_bad),
            ("enriched", registry.enrich_entry(inferred_bad)),
        ):
            with self.subTest(form=label), self.assertRaisesRegex(
                ValueError, "external_agent_reviewed.*Example2026"
            ):
                registry.validate([candidate], self.root)

        # Reviewed entry with verified `sources` and paywalled/historical caveats only in
        # `scope` / `review_note` passes cleanly.
        clean_reviewed = copy.deepcopy(self.entry)
        clean_reviewed["source_review"] = "agent_reviewed"
        clean_reviewed["review_note"] = (
            note + " Historical credit (Paywalled1971) and journal pagination unverified."
        )
        clean_reviewed["scope"] = (
            "One bounded model; Paywalled1971 historical credit unverified."
        )
        registry.validate([clean_reviewed], self.root)

        # Original reviewed entry with empty `sources` passes cleanly.
        orig_reviewed = dict(
            self.entry,
            id="orig-reviewed",
            original=True,
            sources=[],
            source_review="agent_reviewed",
            review_note=note,
        )
        registry.validate([orig_reviewed], self.root)

        # `.recorded` entries (including pending check prose) may still carry unverified sources.
        for scope in (
            "One bounded model.",
            "One bounded model. Awaits outside-fleet source check on the PR.",
        ):
            for patch_src in (
                lambda r: r.update(source_theorem=None, locator=None),
                lambda r: r.update(locator="Preprint p. 2 (STOC pagination unverified)"),
            ):
                rec = copy.deepcopy(self.entry)
                rec["scope"] = scope
                patch_src(rec["sources"][0])
                registry.validate([rec], self.root)

        # Legacy allowlisted IDs still pass when unverified AND pass without editing the
        # allowlist once their locators are fixed.
        legacy_id = sorted(registry.LEGACY_UNVERIFIED_REVIEWED_IDS)[0]
        legacy_unverified = copy.deepcopy(self.entry)
        legacy_unverified["id"] = legacy_id
        legacy_unverified["source_review"] = "agent_reviewed"
        legacy_unverified["review_note"] = note
        legacy_unverified["sources"][0]["source_theorem"] = None
        legacy_unverified["sources"][0]["locator"] = None
        registry.validate([legacy_unverified], self.root)

        legacy_fixed = copy.deepcopy(self.entry)
        legacy_fixed["id"] = legacy_id
        legacy_fixed["source_review"] = "agent_reviewed"
        legacy_fixed["review_note"] = note
        registry.validate([legacy_fixed], self.root)

    def test_collect_from_source_validates_locators_and_cli_flags(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        reg_file = entries_dir / "SourceCheck.lean"
        reg_file.write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Example
import CslibFrontier.Corollary

register_result "recorded-unverified" where
  title := "Recorded entry"
  topic := "counting classes"
  sources := [{ paper := Example2026, theorem := unverified, locator := unverified }]
  theorems := [Cslib.example]
  scope := "Recorded only."

register_result "reviewed-verified" where
  title := "Verified entry"
  topic := "counting classes"
  sources := [
    -- { paper := Example2026, theorem := unverified, locator := unverified },
    { paper := Example2026, theorem := "Theorem 1", locator := "Section 2, p. 3" }
  ]
  theorems := [Cslib.example]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10 (journal pagination unverified)."
  scope := "Verified against Example2026; historical credit unverified."
""",
            encoding="utf-8",
        )
        entries = registry.collect_from_source(self.root)
        self.assertEqual(len(entries), 2)
        self.assertTrue(entries[1]["locators_verified"])

        stdout = io.StringIO()
        with patch.object(registry, "ROOT", self.root), contextlib.redirect_stdout(stdout):
            self.assertEqual(registry.main(["--from-source"]), 0)
        self.assertIn("2 result groups", stdout.getvalue())

        # Adding an unverified reviewed entry fails both `collect_from_source` and CLI.
        for bad_locator in ("unverified", '"Preprint p. 4 (STOC pagination unverified)"'):
            reg_file.write_text(
                f"""import CslibFrontierResults.Registry
import CslibFrontier.Example

register_result "bad-reviewed" where
  title := "Bad reviewed entry"
  topic := "counting classes"
  sources := [{{ paper := Example2026, theorem := "Theorem 1", locator := {bad_locator} }}]
  theorems := [Cslib.example]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10."
  scope := "Claims review despite unverified locator."
""",
                encoding="utf-8",
            )
            with self.subTest(bad_locator=bad_locator):
                with self.assertRaisesRegex(ValueError, "bad-reviewed"):
                    registry.collect_from_source(self.root)
                err = io.StringIO()
                with patch.object(registry, "ROOT", self.root), contextlib.redirect_stderr(
                    err
                ), self.assertRaises(SystemExit) as cm:
                    registry.main(["--from-source"])
                self.assertEqual(cm.exception.code, 1)
                self.assertIn("bad-reviewed", err.getvalue())

        # Strict source parsing fails closed on an unparseable `register_result` block.
        reg_file.write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Example

register_result "malformed-entry" where
  title := "Missing theorems and scope"
  topic := "counting classes"
""",
            encoding="utf-8",
        )
        self.assertEqual(registry.parse_source_registry(self.root), [])
        with self.assertRaisesRegex(ValueError, "Could not parse register_result"):
            registry.collect_from_source(self.root)

        # Incompatible flags with `--from-source` fail with argparse error (exit 2).
        for bad_flag in ("--compiled", "--markdown", "--papers"):
            err = io.StringIO()
            with self.subTest(flag=bad_flag), contextlib.redirect_stderr(err), self.assertRaises(
                SystemExit
            ) as cm:
                registry.main(["--from-source", bad_flag])
            self.assertEqual(cm.exception.code, 2)

    def test_live_registry_passes_source_validation(self):
        # Runs in `source-checks` without Lean so new unverified reviewed entries fail fast
        # before `lean-checks` runs `results_registry.py --compiled`.
        entries = registry.collect_from_source(registry.ROOT)
        self.assertGreater(len(entries), 0)

    def test_indexes_resolve_declaration_and_bibliography_targets(self):
        text = registry.markdown([self.entry], self.root)
        self.assertIn("CslibFrontier/Example.html#Cslib.example", text)
        self.assertIn("references.bib#L1", text)
        self.assertIn("Theorem 1", text)
        self.assertIn("Section 2, p. 3", text)
        self.assertIn("not newly source-verified", text)
        papers = registry.markdown([self.entry], self.root, papers=True)
        self.assertIn("## [Example2026]", papers)

    def test_parse_source_registry_extracts_sources_regardless_of_field_order(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        reg_file = entries_dir / "FieldOrder.lean"
        # An `original := true` entry with an unverified background source between `sources` and
        # `theorems` must never silently drop `sources` and pass as `locators_verified=True`.
        cases = [
            (
                "original-between-sources-and-theorems",
                """  sources := [{ paper := Example2026, theorem := unverified, locator := unverified }]
  original := true
  theorems := [Cslib.example]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10."
  scope := "Original result with unverified background citation."
""",
            ),
            (
                "review-between-sources-and-theorems",
                """  sources := [{ paper := Example2026, theorem := "Theorem 1", locator := unverified }]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10."
  theorems := [Cslib.example]
  scope := "Review fields between sources and theorems."
""",
            ),
            (
                "sources-after-theorems-and-scope",
                """  theorems := [Cslib.example]
  scope := "Sources placed last."
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10."
  sources := [{ paper := Example2026, theorem := unverified, locator := "p. 3" }]
""",
            ),
        ]
        for slug, body in cases:
            reg_file.write_text(
                f"""import CslibFrontierResults.Registry
import CslibFrontier.Example

register_result "{slug}" where
  title := "Reordered fields"
  topic := "counting classes"
{body}""",
                encoding="utf-8",
            )
            with self.subTest(slug=slug):
                parsed = registry.parse_source_registry(self.root)
                self.assertEqual(len(parsed), 1)
                self.assertEqual(len(parsed[0]["sources"]), 1)
                self.assertEqual(parsed[0]["sources"][0]["bib_key"], "Example2026")
                self.assertFalse(parsed[0]["locators_verified"])
                with self.assertRaisesRegex(ValueError, f"unverified.*{slug}|{slug}.*unverified"):
                    registry.collect_from_source(self.root)

        # Comments and unbalanced brackets inside strings do not disrupt bracket matching.
        reg_file.write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Example

register_result "bracket-strings-and-comments" where
  title := "Brackets inside strings and comments"
  topic := "counting classes"
  sources := [
    -- comment with stray ] and [ brackets
    { paper := Example2026, theorem := "Theorem [1]", locator := "half-open [0, 1)" }
  ]
  original := false
  theorems := [Cslib.example]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-jetski on PR #10."
  scope := "Verified entry with brackets in string literals and comments."
""",
            encoding="utf-8",
        )
        entries = registry.collect_from_source(self.root)
        self.assertEqual(len(entries), 1)
        self.assertTrue(entries[0]["locators_verified"])
        self.assertEqual(entries[0]["sources"][0]["locator"], "half-open [0, 1)")

        # Malformed or duplicate `sources :=` fields fail closed rather than becoming `[]`.
        for label, bad_sources in (
            ("unclosed-bracket", "  sources := [{ paper := Example2026, theorem := unverified, locator := unverified }\n"),
            ("non-bracket", "  sources := unverified\n"),
            ("duplicate-sources", "  sources := []\n  sources := [{ paper := Example2026, theorem := unverified, locator := unverified }]\n"),
        ):
            reg_file.write_text(
                f"""import CslibFrontierResults.Registry
import CslibFrontier.Example

register_result "bad-{label}" where
  title := "Malformed sources"
  topic := "counting classes"
  original := true
{bad_sources}  theorems := [Cslib.example]
  scope := "Malformed sources test."
""",
                encoding="utf-8",
            )
            with self.subTest(malformed=label):
                self.assertEqual(registry.parse_source_registry(self.root), [])
                with self.assertRaisesRegex(ValueError, "Could not parse register_result"):
                    registry.collect_from_source(self.root)

    def test_resolve_registry_locations_ignores_comments_and_strings(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        (entries_dir / "Commented.lean").write_text(
            """/-!
register_result "example" where
  title := "Docstring example"
-/
/-
  /- nested block comment -/
register_result "example" where
  title := "Commented-out draft"
register_result "phantom-comment" where
  title := "Never declared"
-/
-- register_result "example" where

register_result "other" where
  title := "Other"
  topic := "counting classes"
  sources := [{ paper := Example2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.example]
  scope := "Mentions:
register_result \\"example\\" where
register_result \\"phantom-string\\" where"

register_result "example" where
  title := "Real entry"
  topic := "counting classes"
  sources := [{ paper := Example2026, theorem := "Thm 2", locator := "p. 2" }]
  theorems := [Cslib.example]
  scope := "Real entry."
""",
            encoding="utf-8",
        )
        locations = registry.resolve_registry_locations(self.root)
        self.assertEqual(locations["other"], ("CslibFrontierResults/Entries/Commented.lean", 14))
        self.assertEqual(locations["example"], ("CslibFrontierResults/Entries/Commented.lean", 23))
        self.assertNotIn("phantom-comment", locations)
        self.assertNotIn("phantom-string", locations)

    def test_parse_source_registry_supports_module_system_import_modifiers(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        reg_file = entries_dir / "Imports.lean"
        for header in (
            "private import CslibFrontier.Example",
            "meta import CslibFrontier.Example",
            "public import CslibFrontier.Example",
            "public meta import CslibFrontier.Example",
            "private meta import CslibFrontier.Example",
            "public import all CslibFrontier.Example",
            "public import CslibFrontier.Example\nmeta import CslibFrontier.Example",
        ):
            reg_file.write_text(
                f"""module
import CslibFrontierResults.Registry
-- private import CslibFrontier.Corollary
{header}

register_result "mod-imports" where
  title := "Module imports"
  topic := "counting classes"
  sources := [{{ paper := Example2026, theorem := "Theorem 1", locator := "p. 1" }}]
  theorems := [Cslib.example]
  scope := "Tests module-system import modifiers."
""",
                encoding="utf-8",
            )
            with self.subTest(header=header):
                entries = registry.collect_from_source(self.root)
                self.assertEqual(len(entries), 1)
                self.assertEqual(entries[0]["module"], "CslibFrontier.Example")
                self.assertEqual(entries[0]["candidate_modules"], ["CslibFrontier.Example"])

    def test_bibliography_links_exact_line_numbers(self):
        (self.root / "references.bib").write_text(
            "@article{First2020,\n  title={First}\n}\n\n"
            "@inproceedings{Second2021,\n  title={Second}\n}\n"
            "@book{Third2022, title={Third}}\n",
            encoding="utf-8",
        )
        links = registry.bibliography_links(self.root)
        self.assertEqual(
            links,
            {
                "First2020": registry.REPOSITORY + "references.bib#L1",
                "Second2021": registry.REPOSITORY + "references.bib#L5",
                "Third2022": registry.REPOSITORY + "references.bib#L8",
            },
        )

    def test_raw_strings_char_literals_primes_and_indented_commands(self):
        entries_dir = self.root / "CslibFrontierResults/Entries"
        entries_dir.mkdir(parents=True)
        reg_file = entries_dir / "RawAndChar.lean"
        reg_file.write_text(
            '''import CslibFrontierResults.Registry
import CslibFrontier.Example

def dummy := r#"a " b
register_result "fake-raw" where
  title := "Fake"
"#

def q : Char := '"'

register_result "real-raw-scope" where
  title := "Real with raw scope"
  topic := "counting classes"
  sources := [{ paper := Example2026, theorem := r#"Theorem "1""#, locator := r#"p. 3"# }]
  theorems := [Cslib.example]
  scope := r#"has a single " quote inside"#

def x'sources := 0

namespace Nested
  register_result "indented-entry" where
    title := "Indented inside namespace"
    topic := "counting classes"
    sources := [{ paper := Example2026, theorem := "Theorem 2", locator := "p. 4" }]
    theorems := [Cslib.example]
    scope := "Inside namespace."
end Nested
''',
            encoding="utf-8",
        )
        locations = registry.resolve_registry_locations(self.root)
        self.assertNotIn("fake-raw", locations)
        self.assertEqual(
            locations["real-raw-scope"], ("CslibFrontierResults/Entries/RawAndChar.lean", 11)
        )
        self.assertEqual(
            locations["indented-entry"], ("CslibFrontierResults/Entries/RawAndChar.lean", 21)
        )

        entries = registry.collect_from_source(self.root)
        self.assertEqual([e["id"] for e in entries], ["real-raw-scope", "indented-entry"])
        self.assertEqual(entries[0]["scope"], 'has a single " quote inside')
        self.assertEqual(entries[0]["sources"][0]["source_theorem"], 'Theorem "1"')
        self.assertEqual(entries[0]["sources"][0]["locator"], "p. 3")
        self.assertTrue(entries[0]["locators_verified"])
        self.assertTrue(entries[1]["locators_verified"])

        # An indented reviewed entry with an unverified locator must still be rejected.
        reg_file.write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Example

namespace Nested
  register_result "indented-unverified" where
    title := "Indented unverified"
    topic := "counting classes"
    sources := [{ paper := Example2026, theorem := unverified, locator := unverified }]
    theorems := [Cslib.example]
    review := .agentReviewed
    reviewNote := "Non-author agent reviewer-jetski on PR #10."
    scope := "Must fail closed even when indented."
end Nested
""",
            encoding="utf-8",
        )
        with self.assertRaisesRegex(ValueError, "indented-unverified"):
            registry.collect_from_source(self.root)


if __name__ == "__main__":
    unittest.main()
