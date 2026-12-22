# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/audit_packet.py` (pure Python, no Lean installation required)."""
import contextlib
import inspect
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_packet as ap  # noqa: E402


class AuditPacketFixtureTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="cslib-audit-packet-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

        # Synthetic bibliography (one 2026 preprint, one classic textbook).
        (self.root / "references.bib").write_text(
            """@misc{Alice2026,
  author = {Alice Example},
  title = {Sharp Bounds on Widget Schemes},
  year = {2026},
  eprint = {2603.12345v2},
  archivePrefix = {arXiv},
  doi = {10.1000/widget.2026}
}

@book{Goldreich2007Draft,
  author = {Oded Goldreich},
  title = {Computational Complexity},
  year = {2007},
  url = {https://example.invalid/goldreich}
}
""",
            encoding="utf-8",
        )

        # `manual/sources.md` provenance note.
        (self.root / "manual/programs-crypto-and-probability").mkdir(parents=True)
        (self.root / "manual/sources.md").write_text(
            """# Primary sources

<a id="alice2026"></a>
## alice2026

Alice Example. *Sharp Bounds on Widget Schemes*, arXiv:2603.12345v2, 2026.
Checked against the arXiv v2 PDF (SHA-256 `0123456789abcdef0123456789abcdef`): Theorem 4.2 on p. 11.
""",
            encoding="utf-8",
        )

        # Assumptions inventory with one novel and one unverified-locator assumption.
        (self.root / "CslibFrontierTests/Crypto").mkdir(parents=True)
        (self.root / "CslibFrontierTests/Crypto/WidgetTest.lean").write_text(
            """import CslibFrontier.Crypto.Widget

theorem not_widgetHard_trivial : ¬ Cslib.Crypto.WidgetHard 0 := by trivial
theorem check_widget_secure : True := by
  have _ := @Cslib.Crypto.widget_secure
  trivial
""",
            encoding="utf-8",
        )
        (self.root / "manual/programs-crypto-and-probability/assumptions.md").write_text(
            """# Assumptions inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `WidgetHard` | standard | [Alice2026] Definition 3.1 (locator not verified) | Uniform strict PPT adversaries. | [WidgetTest.lean](../../CslibFrontierTests/Crypto/WidgetTest.lean) `not_widgetHard_trivial` |
""",
            encoding="utf-8",
        )

        # Textbook audit table.
        (self.root / "results").mkdir()
        (self.root / "results/goldreich-2007.md").write_text(
            """| Item | Draft | Status |
|---|---|---|
| 4.2, Widget theorem | p. 11 | **Covered.** Proved by `Cslib.Crypto.widget_secure` on `WidgetInput`. |
""",
            encoding="utf-8",
        )

        # Baselines.
        (self.root / "scripts").mkdir()
        (self.root / "scripts/security_premises_baseline.json").write_text(
            json.dumps(
                {
                    "Cslib.Crypto.widget_secure": {
                        "module": "CslibFrontier/Crypto/Widget.lean",
                        "premises": ["hAux"],
                    }
                }
            ),
            encoding="utf-8",
        )
        (self.root / "scripts/reduction_witnesses_baseline.json").write_text(
            json.dumps(
                {
                    "Cslib.Crypto.widgetReduction": {
                        "module": "CslibFrontier/Crypto/Widget.lean",
                        "kind": "gap",
                    }
                }
            ),
            encoding="utf-8",
        )
        (self.root / "scripts/projection_chains_baseline.json").write_text(
            json.dumps({"CslibFrontier/Crypto/Widget.lean": ["Widget.a:.1.2", "Widget.b:.2.1"]}),
            encoding="utf-8",
        )
        (self.root / "scripts/hardness_assumptions_baseline.json").write_text(
            json.dumps({"docstrings": {}, "locators": {}, "headlines": {}}),
            encoding="utf-8",
        )

        # Library modules: base model (depth 2) -> scheme/assumption (depth 1) -> theorem (depth 0)
        # plus a downstream importer to exercise reach computation.
        (self.root / "CslibFrontier/Crypto").mkdir(parents=True)
        (self.root / "CslibFrontier/Crypto/Base.lean").write_text(
            """namespace Cslib.Crypto

/-- Underlying parameter record at depth 2. -/
structure WidgetSeed where
  bits : List Bool

/-- Canonical framing of `WidgetSeed`. -/
enc_structure encWidgetSeed : WidgetSeed where
  bits : encBits

end Cslib.Crypto
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Widget.lean").write_text(
            """public import CslibFrontier.Crypto.Base

namespace Cslib.Crypto

variable (κ : ℕ)

/-- Input record for the widget experiment. -/
structure WidgetInput where
  seed : WidgetSeed
  tag : Bool

/-- Hardness of breaking a widget family. -/
def WidgetHard (n : ℕ) : Prop := n > 0

/-- Admitted adversary predicate. -/
def WidgetAdversary (A : WidgetInput → Bool) : Prop := ∀ x, A x = A x

/-- **Widget security** ([Alice2026, Theorem 4.2]). -/
theorem widget_secure (A : WidgetInput → Bool) (hHard : WidgetHard κ) :
    WidgetAdversary A → ∃ x : WidgetInput, A x = A x := by
  intro _
  exact ⟨⟨⟨[]⟩, false⟩, rfl⟩

end Cslib.Crypto
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Client.lean").write_text(
            """import CslibFrontier.Crypto.Widget

namespace Cslib.Crypto

/-- Downstream corollary in a separate module. -/
theorem widget_client_cor : Cslib.Crypto.WidgetHard 1 := by decide

end Cslib.Crypto
""",
            encoding="utf-8",
        )

        # Registry entries (one high-risk cited result, one original result).
        (self.root / "CslibFrontierResults/Entries").mkdir(parents=True)
        (self.root / "CslibFrontierResults/Entries/Widget.lean").write_text(
            """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Widget
import CslibFrontier.Crypto.Client

register_result "widget-security" where
  title := "Widget scheme security under WidgetHard"
  topic := "cryptography"
  sources := [
    { paper := Alice2026, theorem := "Theorem 4.2", locator := unverified }
  ]
  theorems := [Cslib.Crypto.widget_secure]
  corollaries := [Cslib.Crypto.widget_client_cor]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent checked Alice2026 at https://example.invalid/pr/7#pullrequestreview-9."
  scope := "Uniform adversaries on WidgetInput."

register_result "widget-original-note" where
  title := "Positive parameter witness for WidgetHard"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [Cslib.Crypto.widget_client_cor]
  scope := "Original concrete non-vacuity observation."
""",
            encoding="utf-8",
        )

    def test_full_packet_extracts_sources_statement_recursive_defs_and_risk_flags(self):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = ap.main(["--id", "widget-security", "--depth", "2", "--from-source", "--json"], root=self.root)
        self.assertEqual(rc, 0)
        pkt = json.loads(buf.getvalue())

        # 1. Header & honest review status (outside-fleet agent check != human review).
        self.assertEqual(pkt["id"], "widget-security")
        self.assertEqual(pkt["area"], "cryptography")
        self.assertEqual(pkt["review"]["status"], "external_agent_reviewed")
        self.assertEqual(pkt["review"]["human_reviews"], 0)
        self.assertFalse(pkt["review"]["human_verified"])
        self.assertIn("0/1 human-reviewed", pkt["review"]["label"])
        self.assertEqual(pkt["location"]["registry_file"], "CslibFrontierResults/Entries/Widget.lean")
        self.assertEqual(pkt["location"]["registry_line"], 5)
        self.assertEqual(pkt["location"]["downstream_reach"], 1)

        # 2. Source claim: BibTeX + DOI/arXiv + SHA-256 note + textbook audit row.
        self.assertEqual(len(pkt["sources"]), 1)
        src = pkt["sources"][0]
        self.assertEqual(src["bib_key"], "Alice2026")
        self.assertEqual(src["source_theorem"], "Theorem 4.2")
        self.assertIsNone(src["locator"])
        self.assertTrue(src["frontier_preprint"])
        self.assertEqual(src["links"]["doi"], "https://doi.org/10.1000/widget.2026")
        self.assertEqual(src["links"]["arxiv"], "https://arxiv.org/abs/2603.12345v2")
        self.assertIsNotNone(src["sources_md"])
        self.assertIn("SHA-256", src["edition_note"])
        self.assertEqual(len(pkt["textbook_audits"]), 1)
        self.assertEqual(pkt["textbook_audits"][0]["item"], "4.2, Widget theorem")

        # 3. Lean statement, active section variable `κ`, hypotheses, and conclusion.
        thm = pkt["theorems"][0]
        self.assertEqual(thm["name"], "Cslib.Crypto.widget_secure")
        self.assertIn("Theorem 4.2", thm["docstring"])
        self.assertEqual(thm["active_section_variables"], ["(κ : ℕ)"])
        hyp_binders = [h["binder"] for h in thm["hypotheses"]]
        self.assertIn("(κ : ℕ)", hyp_binders)
        self.assertIn("(hHard : WidgetHard κ)", hyp_binders)
        self.assertIn("WidgetAdversary A", hyp_binders)
        self.assertIn("∃ x : WidgetInput", thm["conclusion"])

        # 4. Recursive opened definitions: depth 1 (`WidgetInput`, `WidgetHard`, `WidgetAdversary`)
        # and depth 2 (`WidgetSeed` from imported `Base.lean`).
        opened_by_name = {d["name"]: d["depth"] for d in pkt["opened_definitions"]}
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetInput"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetHard"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetAdversary"], 1)
        self.assertEqual(opened_by_name["Cslib.Crypto.WidgetSeed"], 2)

        # Depth 1 omits depth-2 definitions.
        buf_d1 = io.StringIO()
        with contextlib.redirect_stdout(buf_d1):
            ap.main(["--id", "widget-security", "--depth", "1", "--from-source", "--json"], root=self.root)
        names_d1 = {d["name"] for d in json.loads(buf_d1.getvalue())["opened_definitions"]}
        self.assertIn("Cslib.Crypto.WidgetInput", names_d1)
        self.assertNotIn("Cslib.Crypto.WidgetSeed", names_d1)

        # 5. Assurance: assumption match, security-premise hit, reduction gap, projection chain, test witness.
        assure = pkt["assurance"]
        self.assertEqual([a["name"] for a in assure["assumptions"]], ["Cslib.Crypto.WidgetHard"])
        codes = {f["code"] for f in assure["risk_flags"]}
        self.assertTrue(
            {
                "no_human_review",
                "unverified_assumption_locator",
                "security_premise_baseline",
                "reduction_witness_gap",
                "unverified_locator",
                "frontier_preprint",
                "projection_chains",
            }.issubset(codes),
            codes,
        )
        self.assertEqual(
            assure["test_witnesses"][0]["file"], "CslibFrontierTests/Crypto/WidgetTest.lean"
        )

        # 6. Markdown rendering includes checklist and six-point questions.
        md_buf = io.StringIO()
        with contextlib.redirect_stdout(md_buf):
            ap.main(["--theorem", "widget_secure", "--from-source"], root=self.root)
        md = md_buf.getvalue()
        self.assertIn("## 1. Source Claim & Provenance", md)
        self.assertIn("## 2. Lean Statement & Hypothesis Classification", md)
        self.assertIn("## 3. Opened Library Definitions", md)
        self.assertIn("## 4. Assurance, Assumptions & Risk Flags", md)
        self.assertIn("## 5. Verification Checklist", md)
        self.assertIn("Six-point mathematical check", md)
        self.assertIn("0/1 human-reviewed", md)

    def test_corollary_does_not_seed_an_unresolved_primary(self):
        entries, mode = ap.load_registry_entries(self.root, prefer_source=True)
        entry = next(e for e in entries if e["id"] == "widget-security")
        entry["theorems"] = ["Missing"]
        entry["corollaries"].append("MissingCor")
        entry["corollary_modules"] = {"MissingCor": "CslibFrontier.Crypto.Client"}
        pkt = ap.build_packet(entry, ap.AssuranceContext(self.root), {}, registry_mode=mode)

        self.assertEqual(pkt["opened_definitions"], [])
        self.assertEqual(pkt["meaning_hash"]["tracked_dep_count"], 0)
        self.assertEqual(pkt["theorems"][0]["signature"],
                         "-- (declaration `Missing` not resolved by source scanner; pass --compiled)")
        resolved, missing = pkt["corollaries"]
        self.assertEqual(resolved["conclusion"], "Cslib.Crypto.WidgetHard 1")
        self.assertNotIn("declared_as", resolved)
        self.assertEqual(missing["file"], "CslibFrontier/Crypto/Client.lean")
        self.assertEqual(missing["signature"], "-- (corollary `MissingCor` not resolved by source scanner)")

    def test_module_lookup_original_packet_and_priority_queue(self):
        # Module lookup works with relative path or dotted module name.
        mod_buf = io.StringIO()
        with contextlib.redirect_stdout(mod_buf):
            rc = ap.main(
                ["--module", "CslibFrontier/Crypto/Widget.lean", "--from-source", "--json"],
                root=self.root,
            )
        self.assertEqual(rc, 0)
        self.assertEqual(len(json.loads(mod_buf.getvalue())["packets"]), 1)

        # Original result packet renders clean provenance notice.
        orig_buf = io.StringIO()
        with contextlib.redirect_stdout(orig_buf):
            ap.main(["--id", "widget-original-note", "--from-source"], root=self.root)
        self.assertIn("Independent formulation", orig_buf.getvalue())
        self.assertNotIn("Pinned source inspected", orig_buf.getvalue())
        packet = json.loads(mod_buf.getvalue())["packets"][0]
        self.assertIn("Pinned source inspected", ap.render_packet_markdown(packet))
        background = ap.render_packet_markdown(dict(packet, original=True))
        self.assertIn("Background theorem", background)
        self.assertNotIn("Claimed source theorem", background)
        self.assertNotIn("Pinned source inspected", background)

        # Priority queue ranks the high-risk, downstream-imported 2026 result #1.
        q_buf = io.StringIO()
        with contextlib.redirect_stdout(q_buf):
            rc = ap.main(["--queue", "--top", "5", "--from-source", "--json"], root=self.root)
        self.assertEqual(rc, 0)
        q_data = json.loads(q_buf.getvalue())
        self.assertEqual(q_data["human_reviewed"], 0)
        queue = ap.render_queue_markdown(q_data["queue"], 2, 0)
        self.assertIn("Independent formulation", queue)
        self.assertNotIn("awaiting human source verification", queue)
        self.assertNotIn("citation recorded", orig_buf.getvalue())
        self.assertEqual(q_data["queue"][0]["id"], "widget-security")
        self.assertGreater(
            q_data["queue"][0]["priority_score"], q_data["queue"][1]["priority_score"]
        )

    def test_error_handling_for_unknown_selectors(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as cm:
            ap.main(["--id", "nonexistent-slug", "--from-source"], root=self.root)
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("Unknown result id", err.getvalue())

    def test_arrow_splitter_respects_binders_iff_morphism_arrows_and_big_operators(self):
        unsplit_cases = [
            "¬ ∃ L : (E ⊗[ℂ] E) ⊗[ℂ] A →ₗ[ℂ] (E ⊗[ℂ] E) ⊗[ℂ] A, ∀ ψ : E, ‖ψ‖ = 1 → ∃ aψ : A, P L ψ aψ",
            "∃ g : List Bool → List Bool, Computable g ∧ ∀ x, g x = x",
            "∃! x : ℕ → ℕ, P x → Q x",
            "∃ᶠ n in Filter.atTop, P n → Q n",
            "∀ᶠ n in Filter.atTop, P n → Q n",
            "P ↔ Q → R",
            "A → B ↔ C",
            "A <-> B -> C",
            "f = fun x : ℕ → ℕ => x",
            "let g : ℕ → ℕ := id; P g → Q g",
            "have h : P → Q := h0; R h",
            "∑' h : Fin n → α, w h ≤ 1",
            "𝔼 x : ι → Bool, f x = 0",
        ]
        for expr in unsplit_cases:
            with self.subTest(expr=expr):
                self.assertEqual(ap._split_top_level_arrows(expr), [expr])

        # Morphism arrows in a genuine premise stay intact while the outer `→` splits cleanly.
        for morph in ("→ₗ[ℂ]", "→ₛₗ[σ]", "→ₗᵢ[ℂ]", "→+*", "→*", "→+", "→ₐ[K]", "→L[ℝ]", "→₀"):
            expr = f"Nonempty (A {morph} B) → P → Q"
            with self.subTest(morph=morph):
                self.assertEqual(
                    ap._split_top_level_arrows(expr),
                    [f"Nonempty (A {morph} B)", "P", "Q"],
                )

        # Genuine premise before a right-extending conclusion or parenthesized iff still splits.
        self.assertEqual(
            ap._split_top_level_arrows("0 < ε → ∃ f : A →ₗ[ℝ] B, P f ↔ Q f"),
            ["0 < ε", "∃ f : A →ₗ[ℝ] B, P f ↔ Q f"],
        )
        self.assertEqual(
            ap._split_top_level_arrows("H → (P ↔ Q)"),
            ["H", "(P ↔ Q)"],
        )

    def test_section_variables_capture_dot_calls_transitive_types_and_respect_omit(self):
        (self.root / "CslibFrontier/Social.lean").write_text(
            """namespace Cslib.Social

variable {A : Type*}
variable {V : Type*} (F : Rule V A)
variable {F}

theorem dictatorial [Finite V] (hP : F.IsPareto) : F.IsDict := by trivial

section Metric
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [UnusedClass V]

omit [DecidableEq ι] in
/-- Docstring between `omit ... in` and declaration. -/
theorem embed (p : Fin n → Space ι) : ∃ f : Space ι →ₗ[ℝ] Space (Fin k), True := by trivial
end Metric

end Cslib.Social
""",
            encoding="utf-8",
        )
        pm = ap.parse_lean_module("CslibFrontier.Social", self.root)
        self.assertIsNotNone(pm)
        d1 = pm.by_full["Cslib.Social.dictatorial"]
        _, _, vars1 = ap.extract_hypotheses(d1)
        # Captures dot-applied `(F : Rule V A)` and transitive `{A : Type*}`, `{V : Type*}`,
        # ignoring bare `variable {F}` restatement.
        self.assertEqual(vars1, ["{A : Type*}", "{V : Type*}", "(F : Rule V A)"])

        d2 = pm.by_full["Cslib.Social.embed"]
        hyps2, conc2, vars2 = ap.extract_hypotheses(d2)
        # Keeps `{ι : Type*}` and `[Fintype ι]`, drops omitted `[DecidableEq ι]` and unrelated `[UnusedClass V]`.
        self.assertEqual(vars2, ["{ι : Type*}", "[Fintype ι]"])
        self.assertTrue(all(h["kind"] != "arrow_premise" for h in hyps2))
        self.assertEqual(conc2, "∃ f : Space ι →ₗ[ℝ] Space (Fin k), True")

    def test_ambiguous_assumption_stems_and_masked_matching(self):
        (self.root / "manual/programs-crypto-and-probability/assumptions.md").write_text(
            """# Assumptions inventory

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Protocols.ROMSignature.EUFCMA` | standard | [Alice2026] Def 1 | — | — |
| `MACScheme.EUFCMA` | standard | [Alice2026] Def 2 | — | — |
| `SignatureScheme.EUFCMA` | standard | [Alice2026] Def 3 | — | — |
| `PrimeOrderGroupFamily.DDH` | standard | [Alice2026] Def 4 | — | — |
| `CyclicGroupFamily.DDH` | standard | [Alice2026] Def 5 | — | — |
| `SecretNovel` | novel | — | Novel test assumption. | — |
""",
            encoding="utf-8",
        )
        (self.root / "CslibFrontier/Crypto/Sig.lean").write_text(
            """namespace Cslib.Crypto
/-- Comment mentions MACScheme.EUFCMA and SecretNovel, which are NOT used in code! -/
theorem sig_euf (F : PrimeOrderGroupFamily) (h : F.DDH setup) :
    ROMSignature.EUFCMA enc scheme := by trivial
end Cslib.Crypto
""",
            encoding="utf-8",
        )
        ctx = ap.AssuranceContext(self.root)
        self.assertIn("EUFCMA", ctx.ambiguous_stems)
        self.assertIn("DDH", ctx.ambiguous_stems)
        code = (self.root / "CslibFrontier/Crypto/Sig.lean").read_text(encoding="utf-8")
        matched = [a["name"] for a in ctx.match_assumptions("CslibFrontier.Crypto.Sig", code, set())]
        self.assertEqual(
            matched,
            [
                "Cslib.Crypto.Protocols.ROMSignature.EUFCMA",
                "Cslib.Crypto.PrimeOrderGroupFamily.DDH",
            ],
        )
        # Queue ranker also uses masked token matching: does NOT flag `SecretNovel` from comment.
        q = ap.rank_audit_queue(
            [
                {
                    "id": "sig-euf",
                    "title": "Sig",
                    "area": "cryptography",
                    "canonical_topic": "cryptography",
                    "topic": "cryptography",
                    "module": "CslibFrontier.Crypto.Sig",
                    "theorems": ["Cslib.Crypto.sig_euf"],
                    "sources": [{"bib_key": "Alice2026", "source_theorem": "T1", "locator": "p.1"}],
                    "review_status": "recorded",
                    "locators_verified": True,
                }
            ],
            ctx,
            top=5,
        )
        self.assertFalse(any("novel" in r for r in q[0]["reasons"]), q[0]["reasons"])

    def test_url_source_lookup_preprint_years_multi_import_resolution_and_open_names(self):
        # Add URL-matched source entry, 2025 paper, and undated entry with 2026 access note.
        with (self.root / "references.bib").open("a", encoding="utf-8") as fh:
            fh.write(
                """
@misc{BonehShoup2023,
  author = {Dan Boneh and Victor Shoup},
  title = {Applied Cryptography},
  year = {2023},
  url = {https://crypto.example.org/book_0_6.pdf}
}
@misc{Sergeev2025Depth,
  author = {I. S. Sergeev},
  title = {Prefix depth},
  year = {2025},
  eprint = {2501.00001},
  archivePrefix = {arXiv}
}
@misc{UndatedClassic,
  author = {C. Classic},
  title = {Old notes},
  note = {Accessed 2026-11-01}
}
"""
            )
        with (self.root / "manual/sources.md").open("a", encoding="utf-8") as fh:
            fh.write(
                """
<a id="bs23"></a>
## bs23

Dan Boneh and Victor Shoup. https://crypto.example.org/book_0_6.pdf . Checked Theorem 15.1.
"""
            )
        ctx = ap.AssuranceContext(self.root)
        sn = ctx.sources.lookup("BonehShoup2023", ctx.bib["BonehShoup2023"])
        self.assertIsNotNone(sn)
        self.assertEqual(sn.heading, "bs23")
        self.assertEqual(ctx.bib["Sergeev2025Depth"].year, 2025)
        self.assertFalse(ctx.bib["Sergeev2025Depth"].is_frontier_preprint())
        self.assertIsNone(ctx.bib["UndatedClassic"].year)
        self.assertFalse(ctx.bib["UndatedClassic"].is_frontier_preprint())

        # Multi-import resolution maps each entry to its true owner and leaves missing empty
        # (never falling back to `candidate_modules[0]`).
        cands = ["CslibFrontier.Crypto.Base", "CslibFrontier.Crypto.Client", "CslibFrontier.Crypto.Widget"]
        self.assertEqual(
            ctx.resolve_entry_module(
                {"module": "", "candidate_modules": cands, "theorems": ["Crypto.widget_client_cor"]}
            ),
            "CslibFrontier.Crypto.Client",
        )
        self.assertEqual(
            ctx.resolve_entry_module(
                {"module": "", "candidate_modules": cands, "theorems": ["Nonexistent.thm"]}
            ),
            "",
        )
        # Dotted short name under `open Cslib in` resolves to full `Cslib.Crypto.widget_client_cor`.
        pkt = ap.build_packet(
            {
                "id": "open-short",
                "title": "Short dotted name",
                "area": "cryptography",
                "canonical_topic": "cryptography",
                "topic": "cryptography",
                "module": "",
                "candidate_modules": cands,
                "theorems": ["Crypto.widget_client_cor"],
                "corollaries": [],
                "sources": [],
                "original": True,
                "source_review": "recorded",
                "review_status": "recorded",
                "review_note": "",
                "registry_file": None,
                "registry_line": None,
                "scope": "Test.",
                "locators_verified": True,
            },
            ctx,
            {},
            depth=1,
            registry_mode="source_fallback",
        )
        self.assertEqual(pkt["theorems"][0]["name"], "Cslib.Crypto.widget_client_cor")
        self.assertEqual(pkt["location"]["module"], "CslibFrontier.Crypto.Client")

    def test_real_repository_packet_smoke(self):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = ap.main(
                ["--id", "goldreich-fglss-constant-factor-hardness", "--depth", "1", "--from-source", "--json"],
                root=ap.ROOT,
            )
        self.assertEqual(rc, 0)
        pkt = json.loads(buf.getvalue())
        self.assertEqual(pkt["id"], "goldreich-fglss-constant-factor-hardness")
        self.assertEqual(pkt["area"], "complexity")
        self.assertEqual(pkt["review"]["status"], "external_agent_reviewed")
        self.assertFalse(pkt["review"]["human_verified"])
        self.assertEqual(pkt["location"]["registry_file"], "CslibFrontierResults/Entries/FGLSS.lean")
        self.assertEqual(len(pkt["theorems"]), 2)
        self.assertTrue(all(t["start_line"] is not None for t in pkt["theorems"]))
        self.assertGreaterEqual(len(pkt["sources"]), 2)


class MeaningHashStalenessTests(unittest.TestCase):
    """Fixture-only tests for layout-preserving meaning hashes and commit-based staleness."""

    @staticmethod
    def _git(root: Path, *args: str) -> str:
        env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_CONFIG_NOSYSTEM": "1",
        }
        proc = subprocess.run(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", *args],
            cwd=root,
            env=env,
            text=True,
            capture_output=True,
            check=True,
        )
        return proc.stdout.strip()

    def _init_git_repo(self, root: Path) -> None:
        self._git(root, "init", "-q")
        self._git(root, "add", "-A")
        self._git(root, "commit", "-q", "-m", "initial")

    def test_layout_preserving_normalization_distinguishes_nested_do_indent(self):
        # Exact regression from review: moving `x := 2` two spaces left changes `shape`
        # from `0` to `2` in Lean 4.
        shape_zero = """def shape : Nat := Id.run do
  let mut x := 0
  if true then
    if false then
      x := 1
      x := 2
  pure x
"""
        shape_two = """def shape : Nat := Id.run do
  let mut x := 0
  if true then
    if false then
      x := 1
    x := 2
  pure x
"""
        norm_zero = ap.normalize_lean_meaning(shape_zero)
        norm_two = ap.normalize_lean_meaning(shape_two)
        self.assertNotEqual(norm_zero, norm_two)

        sig = "theorem shape_ok : shape = 0 := by rfl"
        h_zero = ap.compute_meaning_hash(sig, [], {"shape": shape_zero})
        h_two = ap.compute_meaning_hash(sig, [], {"shape": shape_two})
        self.assertNotEqual(h_zero["meaning_hash"], h_two["meaning_hash"])
        self.assertNotEqual(h_zero["deps"]["shape"], h_two["deps"]["shape"])

    def test_normalization_ignores_comments_docstrings_trailing_ws_and_proofs(self):
        base_def = """def helper (n : Nat) : Nat :=
  let y := n + 1
  y
"""
        decorated_def = """/-- Docstring with /- nested comment -/ inside. -/
def helper /- inline comment -/ (n : Nat) : Nat :=   -- trailing comment
  -- pure comment line

  let y := n + 1   \t
  /-! module-style doc comment -/
  y
"""
        indented_def = "    " + "\n    ".join(base_def.splitlines())
        self.assertEqual(
            ap.normalize_lean_meaning(base_def),
            ap.normalize_lean_meaning(decorated_def),
        )
        self.assertEqual(
            ap.normalize_lean_meaning(base_def),
            ap.normalize_lean_meaning(indented_def),
        )
        # Inline block comments of different lengths produce identical output.
        self.assertEqual(
            ap.normalize_lean_meaning("def f /- short -/ (x : Nat) : Nat := x"),
            ap.normalize_lean_meaning("def f /- much longer comment -/ (x : Nat) : Nat := x"),
        )

        # Proof body edits on theorems do not change the meaning hash, whereas code edits do.
        h1 = ap.compute_meaning_hash(
            "theorem foo (n : Nat) : helper n > 0 := by omega",
            ["(k : Nat)"],
            {"helper": base_def},
        )
        h2 = ap.compute_meaning_hash(
            "theorem foo (n : Nat) : helper n > 0 := by\n  simp [helper]\n  omega",
            ["(k : Nat) -- comment"],
            {"helper": decorated_def},
        )
        self.assertEqual(h1["meaning_hash"], h2["meaning_hash"])

        h3 = ap.compute_meaning_hash(
            "theorem foo (n : Nat) : helper n > 1 := by omega",
            ["(k : Nat)"],
            {"helper": base_def},
        )
        self.assertNotEqual(h1["meaning_hash"], h3["meaning_hash"])

        # String literal contents (including comment markers and spacing) are preserved.
        self.assertNotEqual(
            ap.normalize_lean_meaning('def s : String := "a -- b"'),
            ap.normalize_lean_meaning('def s : String := "a --  b"'),
        )
        self.assertIn("-- b", ap.normalize_lean_meaning('def s : String := "a -- b"'))

    def test_four_hop_transitive_nphard_closure_and_mutation_marks_stale(self):
        with tempfile.TemporaryDirectory(prefix="cslib-nphard-4hop-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Chain").mkdir(parents=True)
            (root / "CslibFrontier/Chain/Reduction.lean").write_text(
                """namespace Cslib.Complexity

def PromiseProblem.NPHard (P : Nat → Prop) : Prop :=
  ∀ n : Nat, P n → n > 0

end Cslib.Complexity
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Chain/M3.lean").write_text(
                "public import CslibFrontier.Chain.Reduction\n", encoding="utf-8"
            )
            (root / "CslibFrontier/Chain/M2.lean").write_text(
                "public import CslibFrontier.Chain.M3\n", encoding="utf-8"
            )
            (root / "CslibFrontier/Chain/M1.lean").write_text(
                "public import CslibFrontier.Chain.M2\n", encoding="utf-8"
            )
            (root / "CslibFrontier/Chain/Headline.lean").write_text(
                """public import CslibFrontier.Chain.M1

namespace Cslib.Complexity

def GapWidget (n : Nat) : Prop := n > 0

theorem gapWidget_npHard : PromiseProblem.NPHard GapWidget := by
  intro n h
  exact h

end Cslib.Complexity
""",
                encoding="utf-8",
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            (root / "CslibFrontierResults/Entries/Chain.lean").write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Chain.Headline

register_result "chain-nphard" where
  title := "Four-hop NPHard headline"
  topic := "hardness of approximation"
  sources := [{ paper := Test2026, theorem := "Theorem 1", locator := "p. 1" }]
  theorems := [Cslib.Complexity.gapWidget_npHard]
  review := .agentReviewed
  reviewNote := "Non-author agent checked Theorem 1."
  scope := "Synthetic 4-hop import chain."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)

            # Before mutation: PromiseProblem.NPHard is in tracked deps, 0 untracked -> fresh.
            mh_buf = io.StringIO()
            with contextlib.redirect_stdout(mh_buf):
                rc = ap.main(["--meaning-hash", "--id", "chain-nphard", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 0)
            mh = json.loads(mh_buf.getvalue())
            self.assertIn("Cslib.Complexity.PromiseProblem.NPHard", mh["deps"])
            self.assertEqual(mh["untracked_deps"], [])

            chk_buf = io.StringIO()
            with contextlib.redirect_stdout(chk_buf):
                rc = ap.main(["--check-stale", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 0)
            rep = json.loads(chk_buf.getvalue())
            self.assertEqual(rep["counts"]["fresh"], 1)
            self.assertEqual(rep["counts"]["stale"], 0)

            # Mutate `PromiseProblem.NPHard` 4 import hops away to `True` -> MUST be stale.
            (root / "CslibFrontier/Chain/Reduction.lean").write_text(
                """namespace Cslib.Complexity

def PromiseProblem.NPHard (P : Nat → Prop) : Prop := True

end Cslib.Complexity
""",
                encoding="utf-8",
            )
            stale_buf = io.StringIO()
            with contextlib.redirect_stdout(stale_buf):
                rc = ap.main(
                    ["--check-stale", "--fail-on-stale", "--from-source", "--json"], root=root
                )
            self.assertEqual(rc, 1)
            rep2 = json.loads(stale_buf.getvalue())
            self.assertEqual(rep2["counts"]["stale"], 1)
            self.assertEqual(rep2["counts"]["fresh"], 0)
            self.assertIn(
                "Cslib.Complexity.PromiseProblem.NPHard",
                rep2["stale"][0]["changed_components"],
            )

    def test_cslib_package_resolution_and_honest_unchanged_partial_reporting(self):
        with tempfile.TemporaryDirectory(prefix="cslib-untracked-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Crypto").mkdir(parents=True)
            (root / "CslibFrontier/Crypto/NegTest.lean").write_text(
                """public import Cslib.Crypto.Negligible

namespace Cslib.Crypto

theorem neg_demo (f : Nat → Nat) : Negligible f := by trivial

end Cslib.Crypto
""",
                encoding="utf-8",
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            (root / "CslibFrontierResults/Entries/NegTest.lean").write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.NegTest

register_result "neg-demo" where
  title := "Negligible demo"
  topic := "cryptography"
  sources := [{ paper := Test2026, theorem := "Theorem 1", locator := "p. 1" }]
  theorems := [Cslib.Crypto.neg_demo]
  review := .agentReviewed
  reviewNote := "Agent check."
  scope := "Uses upstream Cslib.Crypto.Negligible."
""",
                encoding="utf-8",
            )
            (root / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "cslib", "rev": "a" * 40}]}),
                encoding="utf-8",
            )
            self._init_git_repo(root)

            # Without `.lake/packages/cslib`: `Negligible` is untracked -> MUST NOT report fresh!
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = ap.main(["--check-stale", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 0)
            rep = json.loads(buf.getvalue())
            self.assertEqual(rep["counts"]["fresh"], 0)
            self.assertEqual(rep["counts"]["unchanged_partial"], 1)
            self.assertIn("Negligible", rep["unchanged_partial"][0]["untracked_deps"])

            txt_buf = io.StringIO()
            with contextlib.redirect_stdout(txt_buf):
                ap.main(["--check-stale", "--id", "neg-demo", "--from-source"], root=root)
            txt = txt_buf.getvalue()
            self.assertIn("unchanged (1 untracked: Negligible)", txt)

            # With `.lake/packages/cslib` present: `Negligible` resolves -> fresh (0 untracked),
            # and mutating it triggers stale!
            cslib_file = root / ".lake/packages/cslib/Cslib/Crypto/Negligible.lean"
            cslib_file.parent.mkdir(parents=True)
            cslib_file.write_text(
                """namespace Cslib.Crypto

def Negligible (f : Nat → Nat) : Prop := ∀ n : Nat, f n = 0

end Cslib.Crypto
""",
                encoding="utf-8",
            )
            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                ap.main(["--check-stale", "--from-source", "--json"], root=root)
            rep2 = json.loads(buf2.getvalue())
            self.assertEqual(rep2["counts"]["fresh"], 1)
            self.assertEqual(rep2["counts"]["unchanged_partial"], 0)
            self.assertEqual(rep2["fresh"][0]["untracked_deps"], [])

            # Snapshot with cslib present, then mutate `Negligible` -> stale!
            snap = root / "external_hashes.json"
            with contextlib.redirect_stdout(io.StringIO()):
                ap.main(["--write-hashes", str(snap), "--from-source"], root=root)
            cslib_file.write_text(
                """namespace Cslib.Crypto

def Negligible (f : Nat → Nat) : Prop := True

end Cslib.Crypto
""",
                encoding="utf-8",
            )
            buf3 = io.StringIO()
            with contextlib.redirect_stdout(buf3):
                rc = ap.main(
                    ["--check-stale", "--hashes-file", str(snap), "--fail-on-stale", "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 1)
            rep3 = json.loads(buf3.getvalue())
            self.assertEqual(rep3["counts"]["stale"], 1)
            self.assertIn("Cslib.Crypto.Negligible", rep3["stale"][0]["changed_components"])

            # Removing cslib again falls back cleanly without crashing.
            shutil.rmtree(root / ".lake")

    def test_commit_based_staleness_modes_and_queue_ranking_preservation(self):
        with tempfile.TemporaryDirectory(prefix="cslib-git-stale-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Alice2026,\n  author = {Alice},\n  title = {A},\n  year = {2026},\n"
                "  eprint = {2603.00001v1},\n  archivePrefix = {arXiv}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo").mkdir(parents=True)
            (root / "CslibFrontier/Demo/High.lean").write_text(
                """namespace Cslib.Demo

def HighPred (n : Nat) : Prop := n > 0

theorem high_thm (n : Nat) : HighPred n → n > 0 := by
  intro h
  exact h

end Cslib.Demo
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo/Low.lean").write_text(
                """namespace Cslib.Demo

def LowPred (n : Nat) : Prop := n > 0

theorem low_thm (n : Nat) : LowPred n → n > 0 := by
  intro h
  exact h

end Cslib.Demo
""",
                encoding="utf-8",
            )
            # Downstream importer gives `High` strictly higher queue priority than `Low`.
            (root / "CslibFrontier/Demo/User.lean").write_text(
                "import CslibFrontier.Demo.High\n", encoding="utf-8"
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            reg_path = root / "CslibFrontierResults/Entries/Demo.lean"
            reg_path.write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Demo.High
import CslibFrontier.Demo.Low

register_result "demo-high" where
  title := "High-priority headline"
  topic := "complexity"
  sources := [{ paper := Alice2026, theorem := unverified, locator := unverified }]
  theorems := [Cslib.Demo.high_thm]
  scope := "High reach, unverified preprint, recorded tier."

register_result "demo-low" where
  title := "Low-priority audited headline"
  topic := "complexity"
  sources := [{ paper := Alice2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.Demo.low_thm]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet check: https://example.invalid/pull/1#pullrequestreview-5947915507"
  scope := "Audited entry."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)
            c1 = self._git(root, "rev-parse", "HEAD")

            # Commit 2: comment-only & proof-only edit on `Low.lean` -> still fresh!
            (root / "CslibFrontier/Demo/Low.lean").write_text(
                """namespace Cslib.Demo

/-- Clarified docstring. -/
def LowPred (n : Nat) : Prop := n > 0  -- inline note

theorem low_thm (n : Nat) : LowPred n → n > 0 := by
  exact id

end Cslib.Demo
""",
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "comment and proof refactor")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = ap.main(["--check-stale", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 0)
            rep = json.loads(buf.getvalue())
            # `demo-high` (`recorded`) MUST be `unaudited`; `demo-low` MUST be `fresh` via registry_blame.
            self.assertEqual([r["id"] for r in rep["unaudited"]], ["demo-high"])
            self.assertEqual([r["id"] for r in rep["fresh"]], ["demo-low"])
            self.assertEqual(rep["fresh"][0]["baseline_source"], "registry_blame")
            self.assertEqual(rep["fresh"][0]["baseline_commit"], c1)

            # Commit 3: semantic edit to `LowPred` -> `demo-low` becomes stale!
            (root / "CslibFrontier/Demo/Low.lean").write_text(
                """namespace Cslib.Demo

def LowPred (n : Nat) : Prop := n > 1

theorem low_thm (n : Nat) : LowPred n → n > 0 := by
  intro h
  omega

end Cslib.Demo
""",
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "change LowPred semantics")
            c3 = self._git(root, "rev-parse", "HEAD")

            buf_stale = io.StringIO()
            with contextlib.redirect_stdout(buf_stale):
                rc = ap.main(["--check-stale", "--fail-on-stale", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 1)
            rep_stale = json.loads(buf_stale.getvalue())
            self.assertEqual([r["id"] for r in rep_stale["stale"]], ["demo-low"])
            self.assertIn("Cslib.Demo.LowPred", rep_stale["stale"][0]["changed_components"])

            # `--since <c1>` checks BOTH entries (including `recorded`) against `c1`.
            buf_since = io.StringIO()
            with contextlib.redirect_stdout(buf_since):
                rc = ap.main(
                    ["--check-stale", "--since", c1, "--from-source", "--json"], root=root
                )
            self.assertEqual(rc, 0)
            rep_since = json.loads(buf_since.getvalue())
            self.assertEqual([r["id"] for r in rep_since["fresh"]], ["demo-high"])
            self.assertEqual([r["id"] for r in rep_since["stale"]], ["demo-low"])

            # `--queue` ranking MUST NOT be distorted by staleness (`demo-high` stays #1!).
            q_plain_buf = io.StringIO()
            with contextlib.redirect_stdout(q_plain_buf):
                ap.main(["--queue", "--from-source", "--json"], root=root)
            q_plain = json.loads(q_plain_buf.getvalue())["queue"]

            q_stale_buf = io.StringIO()
            with contextlib.redirect_stdout(q_stale_buf):
                ap.main(["--queue", "--since", c1, "--from-source", "--json"], root=root)
            q_with_stale = json.loads(q_stale_buf.getvalue())["queue"]

            self.assertEqual([r["id"] for r in q_plain], ["demo-high", "demo-low"])
            self.assertEqual([r["id"] for r in q_with_stale], [r["id"] for r in q_plain])
            self.assertEqual(
                [r["priority_score"] for r in q_with_stale],
                [r["priority_score"] for r in q_plain],
            )
            self.assertEqual(q_with_stale[1]["staleness"]["status"], "stale")

            q_md_buf = io.StringIO()
            with contextlib.redirect_stdout(q_md_buf):
                ap.main(["--queue", "--since", c1, "--from-source"], root=root)
            self.assertIn("| Staleness |", q_md_buf.getvalue())

            # Commit 4: record explicit audit commit SHA `c3` in `reviewNote` -> picks `review_note`
            # and clears staleness.
            reg_path.write_text(
                reg_path.read_text(encoding="utf-8").replace(
                    "pullrequestreview-5947915507",
                    f"re-audited at commit {c3[:12]}",
                ),
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "record re-audit commit")

            buf_re = io.StringIO()
            with contextlib.redirect_stdout(buf_re):
                rc = ap.main(["--check-stale", "--from-source", "--json"], root=root)
            self.assertEqual(rc, 0)
            rep_re = json.loads(buf_re.getvalue())
            self.assertEqual([r["id"] for r in rep_re["fresh"]], ["demo-low"])
            self.assertEqual(rep_re["fresh"][0]["baseline_source"], "review_note")
            self.assertEqual(rep_re["fresh"][0]["baseline_commit"], c3)

            # `--write-hashes` + `--hashes-file` external snapshot round-trip.
            snap = root / "snap.json"
            with contextlib.redirect_stdout(io.StringIO()):
                ap.main(["--write-hashes", str(snap), "--from-source"], root=root)
            buf_snap = io.StringIO()
            with contextlib.redirect_stdout(buf_snap):
                rc = ap.main(
                    ["--check-stale", "--hashes-file", str(snap), "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf_snap.getvalue())["counts"]["fresh"], 2)

    def test_dot_projection_overloaded_methods_typed_untyped_ambiguous_and_field_isolation(self):
        """Finding #1 & #2: `Machine.run`/`Machine.size`, untyped/ambiguous dots, and no false `Widget.tag`."""
        with tempfile.TemporaryDirectory(prefix="cslib-dot-proj-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo").mkdir(parents=True)
            (root / "CslibFrontier/Demo/Unrelated.lean").write_text(
                """namespace Cslib.Unrelated

structure Widget where
  x : Nat

def Widget.tag (w : Widget) : Nat := w.x

end Cslib.Unrelated
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo/AmbigA.lean").write_text(
                """namespace Cslib.AmbigA

structure Runner where
  k : Nat

def Runner.run (r : Runner) : Nat := r.k

end Cslib.AmbigA
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo/AmbigB.lean").write_text(
                """namespace Cslib.AmbigB

structure Runner where
  k : Nat

def Runner.run (r : Runner) : Nat := r.k + 1

end Cslib.AmbigB
""",
                encoding="utf-8",
            )
            machine_path = root / "CslibFrontier/Demo/Machine.lean"
            machine_path.write_text(
                """public import CslibFrontier.Demo.Unrelated
public import CslibFrontier.Demo.AmbigA
public import CslibFrontier.Demo.AmbigB

namespace Cslib.Demo

structure Machine where
  offset : Nat

def Machine.run (m : Machine) (x : Nat) : Nat := x + m.offset

def Machine.size (m : Machine) : Nat := m.offset

theorem machine_ok (m : Machine) : m.run 0 = m.size := by
  simp [Machine.run, Machine.size]

theorem untyped_run (P : (Machine → Nat) → Prop) : P (fun m => m.run 0) := by
  sorry

structure Packet where
  tag : Nat

theorem pkt_ok (p : Packet) : p.tag = p.tag := rfl

structure Pair where
  leftVal : Nat
  rightVal : Nat

theorem pair_ok (p : Pair) : p.tag = p.tag := rfl

-- Same-module dot-owner disambiguation (`Comm.Solves` vs `Comm.Protocol.Solves`).
def Solves (f : Nat → Nat) : Prop := ∀ n : Nat, f n = 0

inductive Protocol where
  | leaf (n : Nat)

def Protocol.run (p : Protocol) (n : Nat) : Nat :=
  match p with
  | leaf k => k + n

def Protocol.depth (p : Protocol) : Nat :=
  match p with
  | leaf k => k

def Protocol.Solves (p : Protocol) : Prop :=
  Demo.Solves p.run

def ecomplexity : Prop :=
  ∀ p : {p : Protocol // p.Solves}, p.val.depth = p.val.depth

theorem protocol_ok : ecomplexity := by
  intro p
  rfl

-- Ambiguous same-owner `Runner.run` imported from both `AmbigA` and `AmbigB`.
theorem ambig_run (r : Runner) : r.run = r.run := rfl

end Cslib.Demo
""",
                encoding="utf-8",
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            (root / "CslibFrontierResults/Entries/DotProj.lean").write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Demo.Machine

register_result "machine-ok" where
  title := "Machine run and size"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.Demo.machine_ok]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Typed Machine.run and Machine.size."

register_result "untyped-run" where
  title := "Untyped receiver run"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 2", locator := "p. 2" }]
  theorems := [Cslib.Demo.untyped_run]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Untyped lambda binder calls .run."

register_result "pkt-ok" where
  title := "Packet field projection"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 3", locator := "p. 3" }]
  theorems := [Cslib.Demo.pkt_ok]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Packet.tag must not hash Unrelated.Widget.tag."

register_result "pair-ok" where
  title := "Pair missing field projection"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 4", locator := "p. 4" }]
  theorems := [Cslib.Demo.pair_ok]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Pair.tag must not hash Unrelated.Widget.tag and must be untracked."

register_result "protocol-ok" where
  title := "Same-module Protocol.Solves"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 5", locator := "p. 5" }]
  theorems := [Cslib.Demo.protocol_ok]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Protocol.Solves must resolve despite same-module Demo.Solves."

register_result "ambig-run" where
  title := "Ambiguous Runner.run"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 6", locator := "p. 6" }]
  theorems := [Cslib.Demo.ambig_run]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Ambiguous Runner.run must be untracked."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)

            def run_mh(slug: str) -> dict:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = ap.main(["--meaning-hash", "--id", slug, "--from-source", "--json"], root=root)
                self.assertEqual(rc, 0)
                return json.loads(buf.getvalue())

            # (a) Typed `(m : Machine)`: both `Machine.run` and `Machine.size` are tracked!
            mh_machine = run_mh("machine-ok")
            self.assertIn("Cslib.Demo.Machine", mh_machine["deps"])
            self.assertIn("Cslib.Demo.Machine.run", mh_machine["deps"])
            self.assertIn("Cslib.Demo.Machine.size", mh_machine["deps"])
            self.assertEqual(mh_machine["untracked_deps"], [])

            # Untyped receiver `fun m => m.run 0`: `.run` is in `untracked_deps`, NEVER fresh!
            buf_untyped = io.StringIO()
            with contextlib.redirect_stdout(buf_untyped):
                ap.main(["--check-stale", "--id", "untyped-run", "--from-source", "--json"], root=root)
            rep_untyped = json.loads(buf_untyped.getvalue())
            self.assertEqual(rep_untyped["counts"]["fresh"], 0)
            self.assertEqual(rep_untyped["counts"]["unchanged_partial"], 1)
            self.assertIn(".run", rep_untyped["unchanged_partial"][0]["untracked_deps"])

            # Ambiguous `Runner.run` across two imported modules: `Runner.run` in `untracked_deps`!
            buf_amb = io.StringIO()
            with contextlib.redirect_stdout(buf_amb):
                ap.main(["--check-stale", "--id", "ambig-run", "--from-source", "--json"], root=root)
            rep_amb = json.loads(buf_amb.getvalue())
            self.assertEqual(rep_amb["counts"]["fresh"], 0)
            self.assertEqual(rep_amb["counts"]["unchanged_partial"], 1)
            self.assertIn("Runner.run", rep_amb["unchanged_partial"][0]["untracked_deps"])

            # (b) `p.tag` on `(p : Packet)` and `(p : Pair)` NEVER falsely hashes `Widget.tag`!
            mh_pkt = run_mh("pkt-ok")
            self.assertIn("Cslib.Demo.Packet", mh_pkt["deps"])
            self.assertNotIn("Cslib.Unrelated.Widget.tag", mh_pkt["deps"])
            self.assertNotIn("Cslib.Unrelated.Widget", mh_pkt["deps"])
            self.assertEqual(mh_pkt["untracked_deps"], [])

            mh_pair = run_mh("pair-ok")
            self.assertIn("Cslib.Demo.Pair", mh_pair["deps"])
            self.assertNotIn("Cslib.Unrelated.Widget.tag", mh_pair["deps"])
            self.assertNotIn("Cslib.Unrelated.Widget", mh_pair["deps"])
            self.assertIn("Pair.tag", mh_pair["untracked_deps"])

            # Same-module dot-owner enforcement: `Protocol.Solves` resolves cleanly (no tie)!
            mh_proto = run_mh("protocol-ok")
            self.assertIn("Cslib.Demo.Protocol.Solves", mh_proto["deps"])
            self.assertIn("Cslib.Demo.Protocol.depth", mh_proto["deps"])
            self.assertIn("Cslib.Demo.Protocol.run", mh_proto["deps"])
            self.assertIn("Cslib.Demo.Solves", mh_proto["deps"])

            # Mutating `Machine.run` MUST mark `machine-ok` stale!
            orig_src = machine_path.read_text(encoding="utf-8")
            machine_path.write_text(
                orig_src.replace(
                    "def Machine.run (m : Machine) (x : Nat) : Nat := x + m.offset",
                    "def Machine.run (m : Machine) (x : Nat) : Nat := 0",
                ),
                encoding="utf-8",
            )
            buf_run_stale = io.StringIO()
            with contextlib.redirect_stdout(buf_run_stale):
                rc = ap.main(
                    ["--check-stale", "--id", "machine-ok", "--fail-on-stale", "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 1)
            rep_run = json.loads(buf_run_stale.getvalue())
            self.assertEqual(rep_run["counts"]["stale"], 1)
            self.assertIn("Cslib.Demo.Machine.run", rep_run["stale"][0]["changed_components"])

            # Mutating `Machine.size` MUST ALSO mark `machine-ok` stale!
            machine_path.write_text(
                orig_src.replace(
                    "def Machine.size (m : Machine) : Nat := m.offset",
                    "def Machine.size (m : Machine) : Nat := 0",
                ),
                encoding="utf-8",
            )
            buf_size_stale = io.StringIO()
            with contextlib.redirect_stdout(buf_size_stale):
                rc = ap.main(
                    ["--check-stale", "--id", "machine-ok", "--fail-on-stale", "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 1)
            rep_size = json.loads(buf_size_stale.getvalue())
            self.assertEqual(rep_size["counts"]["stale"], 1)
            self.assertIn("Cslib.Demo.Machine.size", rep_size["stale"][0]["changed_components"])

    def test_multiline_imports_module_comment_and_primed_decl_names(self):
        """Finding #2: multi-line imports, `module -- comment`, and primed declaration names."""
        src = """/- header comment -/
module  -- shake: keep-downstream, shake: keep-all
-- upstream: candidate

public import Cslib.Init
public import
  CslibFrontier.Logics.RealArithmetic.Basic
import
  CslibFrontier.Foundations.Data.Nat.Power

namespace Demo
def foo' (n : Nat) : Nat := n + 1
def GWSplit.W' (n : Nat) : Nat := foo' n
def poly'.{u} (α : Type u) : Type u := α
end Demo
"""
        self.assertEqual(
            ap._extract_module_imports(src),
            (
                "Cslib.Init",
                "CslibFrontier.Logics.RealArithmetic.Basic",
                "CslibFrontier.Foundations.Data.Nat.Power",
            ),
        )

        # Primed declaration names MUST keep their prime (not truncated to `foo`/`W`/`poly`).
        shorts = ap._fast_decl_short_names(src)
        self.assertIn("foo'", shorts)
        self.assertIn("W'", shorts)
        self.assertIn("poly'", shorts)
        self.assertNotIn("foo", shorts)
        self.assertNotIn("W", shorts)
        self.assertNotIn("poly", shorts)

        pm = ap.parse_lean_source("CslibFrontier.Demo", "CslibFrontier/Demo.lean", src)
        self.assertIn("Demo.foo'", pm.by_full)
        self.assertIn("Demo.GWSplit.W'", pm.by_full)
        self.assertIn("Demo.poly'", pm.by_full)
        self.assertIn("foo'", pm.by_short)
        self.assertNotIn("foo", pm.by_short)

    def test_strip_theorem_proof_body_handles_let_and_abs_continuation(self):
        """Finding #3: top-level `let ... :=` and line-leading `|x|` must not truncate theorem statements."""
        let_a = """theorem foo (n : Nat) :
    let k := n + 1
    k > n := by
  omega
"""
        let_b = """theorem foo (n : Nat) :
    let k := n + 1
    True := by
  trivial
"""
        self.assertNotEqual(
            ap._strip_theorem_proof_body(let_a),
            ap._strip_theorem_proof_body(let_b),
        )
        ha = ap.compute_meaning_hash(let_a, [], {})
        hb = ap.compute_meaning_hash(let_b, [], {})
        self.assertNotEqual(ha["meaning_hash"], hb["meaning_hash"])
        self.assertNotEqual(ha["sig_hash"], hb["sig_hash"])

        abs_a = """theorem bar (x : Int) :
    |x| >= 0 := by
  omega
"""
        abs_b = """theorem bar (x : Int) :
    |x| = 999 := by
  sorry
"""
        self.assertNotEqual(
            ap._strip_theorem_proof_body(abs_a),
            ap._strip_theorem_proof_body(abs_b),
        )
        habs_a = ap.compute_meaning_hash(abs_a, [], {})
        habs_b = ap.compute_meaning_hash(abs_b, [], {})
        self.assertNotEqual(habs_a["meaning_hash"], habs_b["meaning_hash"])

        # End-to-end through `compute_entry_meaning_hash` (ensuring `raw_text` is used, not
        # pre-truncated `d.signature`, and definitions after `let ... :=` are opened).
        with tempfile.TemporaryDirectory(prefix="cslib-let-sig-") as tmp:
            root = Path(tmp)
            (root / "CslibFrontier/Demo").mkdir(parents=True)
            mod_path = root / "CslibFrontier/Demo/LetSig.lean"
            mod_path.write_text(
                """namespace Cslib.Demo

def AfterLetPred (k : Nat) : Prop := k > 0

theorem let_thm (n : Nat) :
    let k := n + 1
    AfterLetPred k := by
  omega

theorem abs_thm (x : Int) :
    |x| >= 0 := by
  omega

end Cslib.Demo
""",
                encoding="utf-8",
            )
            entry_let = {
                "id": "let-thm",
                "module": "CslibFrontier.Demo.LetSig",
                "theorems": ["Cslib.Demo.let_thm"],
            }
            entry_abs = {
                "id": "abs-thm",
                "module": "CslibFrontier.Demo.LetSig",
                "theorems": ["Cslib.Demo.abs_thm"],
            }
            r_let_1 = ap.compute_entry_meaning_hash(entry_let, None, {}, root)
            r_abs_1 = ap.compute_entry_meaning_hash(entry_abs, None, {}, root)
            self.assertIn("Cslib.Demo.AfterLetPred", r_let_1["deps"])

            # Mutate the conclusions AFTER `let k := ...` and AFTER `|x|` -> hashes MUST change!
            mod_path.write_text(
                """namespace Cslib.Demo

def AfterLetPred (k : Nat) : Prop := k > 0

theorem let_thm (n : Nat) :
    let k := n + 1
    True := by
  trivial

theorem abs_thm (x : Int) :
    |x| = 999 := by
  sorry

end Cslib.Demo
""",
                encoding="utf-8",
            )
            r_let_2 = ap.compute_entry_meaning_hash(entry_let, None, {}, root)
            r_abs_2 = ap.compute_entry_meaning_hash(entry_abs, None, {}, root)
            self.assertNotEqual(r_let_1["meaning_hash"], r_let_2["meaning_hash"])
            self.assertNotEqual(r_abs_1["meaning_hash"], r_abs_2["meaning_hash"])

    def test_numeric_audit_commit_abbreviations(self):
        with tempfile.TemporaryDirectory(prefix="cslib-numeric-audit-sha-") as tmp, mock.patch.dict(
            os.environ,
            {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.invalid",
                "GIT_AUTHOR_DATE": "2020-01-01T00:00:00Z",
                "GIT_COMMITTER_DATE": "2020-01-01T00:00:00Z",
            },
        ):
            root = Path(tmp)
            self._git(root, "init", "-q", "--object-format=sha1")
            tree = self._git(root, "write-tree")
            older = self._git(root, "commit-tree", tree, "-m", "initial")
            # These fixed messages produce two commits starting with 7857339 and a
            # side commit starting with 0680895.
            reviewed = self._git(root, "commit-tree", tree, "-p", older, "-m", "review fixture 20371")
            side = self._git(root, "commit-tree", tree, "-p", older, "-m", "review fixture 9")
            self._git(root, "update-ref", "HEAD", reviewed)
            self._git(root, "branch", "1234567890", reviewed)
            prefix = reviewed[:7]
            self.assertTrue(prefix.isdigit())
            self.assertTrue(side[:7].isdigit())

            for suffix, expected in (
                (f"re-audited at commit {prefix}", reviewed),
                (f"re-audited at commit `{prefix}`", reviewed),
                (f"re-audited at {reviewed[:10]}", reviewed),
                (f"re-audited at {prefix}", older),
                (f"see issue #{prefix}", older),
                (f"review `{prefix}`", older),
                (f"pull/1#pullrequestreview-{prefix}", older),
                (f"re-audited at commit {side[:7]}", older),
                ("re-audited at commit 1234567890", older),
            ):
                with self.subTest(suffix=suffix), ap._GitObjectStore(root) as gs:
                    entry = {"review_note": f"Originally checked at {older[:10]}; {suffix}."}
                    self.assertEqual(
                        ap._find_audit_commit(entry, root, gs), (expected, "review_note", None)
                    )

            other = self._git(root, "commit-tree", tree, "-p", older, "-m", "review fixture 94881")
            self.assertTrue(other.startswith(prefix))
            with ap._GitObjectStore(root) as gs:
                entry = {"review_note": f"Originally checked at {older[:10]}; re-audited at commit {prefix}."}
                self.assertEqual(ap._find_audit_commit(entry, root, gs), (older, "review_note", None))

    def test_audit_commit_ancestry_multi_sha_missing_cslib_pin_and_nextline_review_note(self):
        """Finding #4: reject non-ancestor SHAs, pick newest SHA, guard missing cslib pin, next-line reviewNote."""
        with tempfile.TemporaryDirectory(prefix="cslib-commit-bugs-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo").mkdir(parents=True)
            (root / "CslibFrontier/Demo/Mod.lean").write_text(
                """public import Cslib.Crypto.Negligible

namespace Cslib.Demo

def Pred (n : Nat) : Prop := n > 0

theorem pred_ok (n : Nat) : Pred n → n > 0 := fun h => h

theorem neg_ok (f : Nat → Nat) : Negligible f := by trivial

end Cslib.Demo
""",
                encoding="utf-8",
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            reg_path = root / "CslibFrontierResults/Entries/Demo.lean"
            reg_path.write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Demo.Mod

register_result "pred-ok" where
  title := "Pred ok"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.Demo.pred_ok]
  review := .agentReviewed
  reviewNote :=
    "Initial check."
  scope := "Base entry."

register_result "neg-ok" where
  title := "Neg ok"
  topic := "cryptography"
  sources := [{ paper := Test2026, theorem := "Thm 2", locator := "p. 2" }]
  theorems := [Cslib.Demo.neg_ok]
  review := .agentReviewed
  reviewNote := "Uses Cslib."
  scope := "Missing historical cslib pin test."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)
            c1 = self._git(root, "rev-parse", "HEAD")

            # Create an UNMERGED side branch commit `c_unmerged` (not an ancestor of main!).
            default_branch = self._git(root, "rev-parse", "--abbrev-ref", "HEAD")
            self._git(root, "checkout", "-q", "-b", "unmerged-pr")
            (root / "CslibFrontier/Demo/Side.lean").write_text("def side : Nat := 1\n", encoding="utf-8")
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "unmerged PR commit")
            c_unmerged = self._git(root, "rev-parse", "HEAD")
            self._git(root, "checkout", "-q", default_branch)

            # Commit 2 on main: update ONLY the next-line string of `reviewNote` to mention `c_unmerged`.
            reg_path.write_text(
                reg_path.read_text(encoding="utf-8").replace(
                    '    "Initial check."',
                    f'    "Checked on PR branch at {c_unmerged}."',
                ),
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "update next-line reviewNote with unmerged SHA")
            c2 = self._git(root, "rev-parse", "HEAD")

            # 1. Next-line `reviewNote := \n "..."` MUST include the string line in `_registry_review_lines`,
            #    AND `_find_audit_commit` MUST reject non-ancestor `c_unmerged` and fall back to
            #    `registry_blame` at `c2` (NOT `c1`!).
            entries, _ = ap.load_registry_entries(root, prefer_source=True)
            pred_entry = next(e for e in entries if e["id"] == "pred-ok")
            rev_lines = ap._registry_review_lines(root, pred_entry)
            reg_text_lines = reg_path.read_text(encoding="utf-8").splitlines()
            self.assertTrue(
                any(c_unmerged in reg_text_lines[ln - 1] for ln in rev_lines),
                f"next-line reviewNote string missing from {rev_lines}",
            )
            with ap._GitObjectStore(root) as gs:
                sha, src, err = ap._find_audit_commit(pred_entry, root, gs)
            self.assertIsNone(err)
            self.assertEqual(src, "registry_blame")
            self.assertEqual(sha, c2)

            # 2. Multi-SHA `reviewNote`: MUST select the newest ancestor SHA (`c2`), even when listed second!
            reg_path.write_text(
                reg_path.read_text(encoding="utf-8").replace(
                    f'    "Checked on PR branch at {c_unmerged}."',
                    f'    "Originally checked at {c1}; re-audited at {c2} (branch {c_unmerged})."',
                ),
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            self._git(root, "commit", "-q", "-m", "mention both c1 and c2 in reviewNote")
            entries, _ = ap.load_registry_entries(root, prefer_source=True)
            pred_entry = next(e for e in entries if e["id"] == "pred-ok")
            with ap._GitObjectStore(root) as gs:
                sha2, src2, err2 = ap._find_audit_commit(pred_entry, root, gs)
            self.assertIsNone(err2)
            self.assertEqual(src2, "review_note")
            self.assertEqual(sha2, c2)

            # 3. Missing historical `cslib` pin (`rev_pin is None`) MUST NEVER alias live `.lake/packages/cslib`!
            cslib_file = root / ".lake/packages/cslib/Cslib/Crypto/Negligible.lean"
            cslib_file.parent.mkdir(parents=True)
            cslib_file.write_text(
                "namespace Cslib.Crypto\ndef Negligible (f : Nat → Nat) : Prop := True\nend Cslib.Crypto\n",
                encoding="utf-8",
            )
            # First test when BOTH `c1` and HEAD lack `lake-manifest.json` (`rev_pin is None`, `head_pin is None`).
            with ap._GitObjectStore(root) as gs:
                sc_unpinned = ap.SourceCache(root, rev=c1, git_store=gs)
                self.assertIsNone(sc_unpinned.get_raw("Cslib.Crypto.Negligible"))
            # Next add `lake-manifest.json` at HEAD (`head_pin` non-None, `c1` still `rev_pin is None`):
            # must neither crash nor alias live `cslib_disk`!
            (root / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "cslib", "rev": "b" * 40}]}),
                encoding="utf-8",
            )
            self._git(root, "add", "lake-manifest.json")
            self._git(root, "commit", "-q", "-m", "add lake-manifest cslib pin")
            with ap._GitObjectStore(root) as gs:
                sc_old = ap.SourceCache(root, rev=c1, git_store=gs)
                self.assertIsNone(sc_old.get_raw("Cslib.Crypto.Negligible"))
            buf_pin = io.StringIO()
            with contextlib.redirect_stdout(buf_pin):
                rc = ap.main(
                    ["--check-stale", "--id", "neg-ok", "--since", c1, "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 0)
            rep_pin = json.loads(buf_pin.getvalue())
            self.assertEqual(rep_pin["counts"]["fresh"], 0)
            self.assertIn("Negligible", rep_pin["stale"][0]["untracked_deps"])

    def test_cli_baseline_flag_rejection_rank_signature_and_multiline_string_normalization(self):
        """Finding #5: reject `--since`/`--hashes-file` with `--meaning-hash`/`--write-hashes`,
        remove unused `staleness_by_id` param, and preserve blank lines / trailing spaces in multi-line strings."""
        # 1. `rank_audit_queue` must not have unused `staleness_by_id` parameter.
        self.assertNotIn("staleness_by_id", inspect.signature(ap.rank_audit_queue).parameters)

        # 2. Reject `--since` / `--hashes-file` with `--meaning-hash` / `--write-hashes`.
        with tempfile.TemporaryDirectory(prefix="cslib-cli-reject-") as tmp:
            root = Path(tmp)
            snap = root / "hashes.json"
            for bad_argv in (
                ["--meaning-hash", "--since", "HEAD"],
                ["--meaning-hash", "--hashes-file", str(snap)],
                ["--write-hashes", str(snap), "--since", "HEAD"],
                ["--write-hashes", str(snap), "--hashes-file", str(snap)],
            ):
                err_buf = io.StringIO()
                with contextlib.redirect_stderr(err_buf):
                    with self.assertRaises(SystemExit) as ctx:
                        ap.main(bad_argv, root=root)
                self.assertNotEqual(ctx.exception.code, 0)
                self.assertIn("cannot be combined", err_buf.getvalue())

        # 3. `normalize_lean_meaning` must preserve blank lines, trailing spaces, and leading spaces
        #    INSIDE multi-line string literals while still normalizing outside them.
        s_blank = 'def msg : String := "a\n\nb"'
        s_noblank = 'def msg : String := "a\nb"'
        s_trail = 'def msg : String := "a  \n\nb"'
        s_trail_comment = 'def msg : String := "a  \n\nb"   -- trailing comment'
        self.assertNotEqual(ap.normalize_lean_meaning(s_blank), ap.normalize_lean_meaning(s_noblank))
        self.assertNotEqual(ap.normalize_lean_meaning(s_blank), ap.normalize_lean_meaning(s_trail))
        self.assertEqual(ap.normalize_lean_meaning(s_trail), ap.normalize_lean_meaning(s_trail_comment))
        self.assertEqual(ap.normalize_lean_meaning(s_trail), 'def msg : String := "a  \n\nb"')

        # Dedenting code indentation MUST NOT strip leading spaces inside a multi-line string literal.
        s_indented_lit = '  def msg : String := "first\n    second"'
        self.assertEqual(
            ap.normalize_lean_meaning(s_indented_lit),
            'def msg : String := "first\n    second"',
        )

    def test_tiered_cross_module_theorem_and_decl_resolution(self):
        """r3 Finding #1: tiered cross-module resolution in theorem lookup and Pass 1 decl lookup."""
        with tempfile.TemporaryDirectory(prefix="cslib-tiered-res-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo").mkdir(parents=True)

            # 1. Pass 1 cross-module exact/namespace-prefixed vs earlier-module suffix,
            #    and cross-module suffix ambiguity.
            (root / "CslibFrontier/Demo/Wrong.lean").write_text(
                """namespace Cslib.Wrong

def Foo.bar (n : Nat) : Nat := n + 100

end Cslib.Wrong
""",
                encoding="utf-8",
            )
            right_path = root / "CslibFrontier/Demo/Right.lean"
            right_path.write_text(
                """namespace Cslib.Right

def Foo.bar (n : Nat) : Nat := n + 1

end Cslib.Right
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo/Main.lean").write_text(
                """public import CslibFrontier.Demo.Wrong
public import CslibFrontier.Demo.Right

namespace Cslib.Right

theorem right_thm (n : Nat) : Foo.bar n = n + 1 := rfl

end Cslib.Right

namespace Cslib.Other

theorem ambig_suffix_thm (n : Nat) : Foo.bar n = Foo.bar n := rfl

end Cslib.Other
""",
                encoding="utf-8",
            )

            # 2. Theorem resolution: earlier `History.Equivalent.objSubhistory` in `LinBasic`
            #    vs exact `IsLinearizable.objSubhistory` in `LinLocality` behind barrel `LinBarrel`.
            (root / "CslibFrontier/Demo/LinBasic.lean").write_text(
                """namespace Cslib.Distributed.ConcurrentObjects

theorem History.Equivalent.objSubhistory : True := trivial

end Cslib.Distributed.ConcurrentObjects
""",
                encoding="utf-8",
            )
            loc_path = root / "CslibFrontier/Demo/LinLocality.lean"
            loc_path.write_text(
                """public import CslibFrontier.Demo.LinBasic

namespace Cslib.Distributed.ConcurrentObjects

def IsLinearizable (n : Nat) : Prop := n > 0

theorem IsLinearizable.objSubhistory (n : Nat) (h : IsLinearizable n) : n > 0 := h

end Cslib.Distributed.ConcurrentObjects
""",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo/LinBarrel.lean").write_text(
                """public import CslibFrontier.Demo.LinBasic
public import CslibFrontier.Demo.LinLocality
""",
                encoding="utf-8",
            )

            # 3. Theorem resolution: earlier `OtherGame.isPureNash_iff` vs `LoadBalancingGame.isPureNash_iff`
            #    in the same module (never match bare `decl.name` in Tier 3).
            lb_path = root / "CslibFrontier/Demo/LoadBal.lean"
            lb_path.write_text(
                """namespace Cslib.GameTheory

namespace OtherGame
theorem isPureNash_iff (n : Nat) : n = n := rfl
end OtherGame

namespace LoadBalancingGame
def Balanced (n : Nat) : Prop := n > 0
theorem isPureNash_iff (n : Nat) : Balanced n ↔ n > 0 := Iff.rfl
end LoadBalancingGame

end Cslib.GameTheory
""",
                encoding="utf-8",
            )

            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            (root / "CslibFrontierResults/Entries/Tiered.lean").write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Demo.Main
import CslibFrontier.Demo.LinBarrel
import CslibFrontier.Demo.LoadBal

register_result "pass1-right" where
  title := "Exact namespace beats earlier-module suffix"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.Right.right_thm]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Foo.bar must resolve to Cslib.Right.Foo.bar, not Cslib.Wrong.Foo.bar."

register_result "pass1-ambig" where
  title := "Cross-module suffix ambiguity"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 2", locator := "p. 2" }]
  theorems := [Cslib.Other.ambig_suffix_thm]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Unopened Foo.bar matching both Wrong and Right must be untracked."

register_result "lin-locality" where
  title := "Barrel exact theorem beats earlier short match"
  topic := "distributed computing"
  sources := [{ paper := Test2026, theorem := "Thm 3", locator := "p. 3" }]
  theorems := [Cslib.Distributed.ConcurrentObjects.IsLinearizable.objSubhistory]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Must resolve IsLinearizable.objSubhistory, not History.Equivalent.objSubhistory."

register_result "lb-pure-nash" where
  title := "Qualified suffix beats earlier unqualified decl.name"
  topic := "game theory"
  sources := [{ paper := Test2026, theorem := "Thm 4", locator := "p. 4" }]
  theorems := [LoadBalancingGame.isPureNash_iff]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Must resolve LoadBalancingGame.isPureNash_iff, not OtherGame.isPureNash_iff."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)

            def run_mh(slug: str) -> dict:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = ap.main(["--meaning-hash", "--id", slug, "--from-source", "--json"], root=root)
                self.assertEqual(rc, 0)
                return json.loads(buf.getvalue())

            # (a) Cross-module exact-vs-suffix: `Cslib.Right.Foo.bar` wins over earlier `Cslib.Wrong.Foo.bar`.
            mh_right = run_mh("pass1-right")
            self.assertIn("Cslib.Right.Foo.bar", mh_right["deps"])
            self.assertNotIn("Cslib.Wrong.Foo.bar", mh_right["deps"])
            self.assertEqual(mh_right["untracked_deps"], [])

            # Mutating `Cslib.Right.Foo.bar` MUST mark `pass1-right` stale!
            orig_right = right_path.read_text(encoding="utf-8")
            right_path.write_text(
                orig_right.replace("n + 1", "n + 2"),
                encoding="utf-8",
            )
            buf_r = io.StringIO()
            with contextlib.redirect_stdout(buf_r):
                rc = ap.main(
                    ["--check-stale", "--id", "pass1-right", "--fail-on-stale", "--from-source", "--json"],
                    root=root,
                )
            self.assertEqual(rc, 1)
            self.assertIn("Cslib.Right.Foo.bar", json.loads(buf_r.getvalue())["stale"][0]["changed_components"])
            right_path.write_text(orig_right, encoding="utf-8")

            # (b) Cross-module suffix ambiguity reported in `untracked_deps` (never false `fresh`).
            buf_amb = io.StringIO()
            with contextlib.redirect_stdout(buf_amb):
                ap.main(["--check-stale", "--id", "pass1-ambig", "--from-source", "--json"], root=root)
            rep_amb = json.loads(buf_amb.getvalue())
            self.assertEqual(rep_amb["counts"]["fresh"], 0)
            self.assertEqual(rep_amb["counts"]["unchanged_partial"], 1)
            self.assertIn("Foo.bar", rep_amb["unchanged_partial"][0]["untracked_deps"])

            # (c1) Barrel theorem resolution: `IsLinearizable.objSubhistory` beats `History.Equivalent.objSubhistory`.
            mh_lin1 = run_mh("lin-locality")
            self.assertEqual(
                mh_lin1["theorems"],
                ["Cslib.Distributed.ConcurrentObjects.IsLinearizable.objSubhistory"],
            )
            self.assertIn("Cslib.Distributed.ConcurrentObjects.IsLinearizable", mh_lin1["deps"])
            orig_loc = loc_path.read_text(encoding="utf-8")
            loc_path.write_text(
                orig_loc.replace(
                    "theorem IsLinearizable.objSubhistory (n : Nat) (h : IsLinearizable n) : n > 0 := h",
                    "theorem IsLinearizable.objSubhistory : True := trivial",
                ),
                encoding="utf-8",
            )
            mh_lin2 = run_mh("lin-locality")
            self.assertNotEqual(mh_lin1["meaning_hash"], mh_lin2["meaning_hash"])
            loc_path.write_text(orig_loc, encoding="utf-8")

            # (c2) Same-module suffix theorem resolution: `LoadBalancingGame.isPureNash_iff` beats `OtherGame.isPureNash_iff`.
            mh_lb1 = run_mh("lb-pure-nash")
            self.assertEqual(mh_lb1["theorems"], ["Cslib.GameTheory.LoadBalancingGame.isPureNash_iff"])
            self.assertIn("Cslib.GameTheory.LoadBalancingGame.Balanced", mh_lb1["deps"])
            orig_lb = lb_path.read_text(encoding="utf-8")
            lb_path.write_text(
                orig_lb.replace(
                    "theorem isPureNash_iff (n : Nat) : Balanced n ↔ n > 0 := Iff.rfl",
                    "theorem isPureNash_iff : True := trivial",
                ),
                encoding="utf-8",
            )
            mh_lb2 = run_mh("lb-pure-nash")
            self.assertNotEqual(mh_lb1["meaning_hash"], mh_lb2["meaning_hash"])

    def test_filtered_bigop_pattern_lambdas_anon_dots_primitives_and_blame_ancestry(self):
        """r3 Finding #2 + non-blocking cleanups: `∑ x with Pred`, `fun (Ctor x) =>`, `|>.run`/`·.run`,
        non-`Init` primitives removal (`Unique`/`Zero`/`One`), and blame ancestry under clock skew."""
        for name in ("Unique", "Zero", "One"):
            self.assertNotIn(name, ap._LEAN_MEANING_PRIMITIVES)

        with tempfile.TemporaryDirectory(prefix="cslib-false-fresh-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Test2026,\n  author = {T},\n  title = {T},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Demo").mkdir(parents=True)
            mod_path = root / "CslibFrontier/Demo/Adv.lean"
            mod_path.write_text(
                """namespace Cslib.Adv

def MyPred (x : Nat) : Prop := x > 0

def One (x : Nat) : Prop := x = 1

structure Other where
  run : Nat
  length : Nat

def OtherRun.run (x : Nat) : Nat := x + 1

inductive MySum where
  | MyCtor (x : Nat)

theorem sum_with_pred : (∑ x with MyPred x, x) = 0 := by sorry

theorem fun_paren_ctor (f : MySum → Nat) : f = (fun (MyCtor x) => x) := by sorry

theorem fun_bar_ctor (f : MySum → Nat) : f = (fun | MyCtor x => x) := by sorry

theorem pipe_run (h : Other) (x : Nat) : (x |>.run) = h.run := by sorry

theorem cdot_run (h : Other) (f : (Nat → Nat) → Nat) : f (·.run) = h.run := by sorry

theorem paren_dot_run (h : Other) (f : (Nat → Nat) → Nat) : f (.run) = h.run := by sorry

theorem string_dot_len (h : Other) : "abc".length = h.length := by sorry

theorem uses_one (x : Nat) : One x := by sorry

end Cslib.Adv
""",
                encoding="utf-8",
            )
            (root / "CslibFrontierResults/Entries").mkdir(parents=True)
            reg_path = root / "CslibFrontierResults/Entries/Adv.lean"
            reg_path.write_text(
                """import CslibFrontierResults.Registry
import CslibFrontier.Demo.Adv

register_result "sum-with-pred" where
  title := "Filtered sum predicate"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 1", locator := "p. 1" }]
  theorems := [Cslib.Adv.sum_with_pred]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "MyPred must be tracked, never treated as a bound variable."

register_result "fun-paren-ctor" where
  title := "Parenthesized constructor pattern lambda"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 2", locator := "p. 2" }]
  theorems := [Cslib.Adv.fun_paren_ctor]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "MyCtor must not be dropped as a bound variable."

register_result "fun-bar-ctor" where
  title := "Pipe constructor pattern lambda"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 3", locator := "p. 3" }]
  theorems := [Cslib.Adv.fun_bar_ctor]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "MyCtor in `fun | MyCtor x =>` must not be dropped as a bound variable."

register_result "pipe-run" where
  title := "Pipeline anonymous dot"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 4", locator := "p. 4" }]
  theorems := [Cslib.Adv.pipe_run]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "x |>.run must stay in untracked_deps despite unrelated Other.run."

register_result "cdot-run" where
  title := "Section dot"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 5", locator := "p. 5" }]
  theorems := [Cslib.Adv.cdot_run]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "·.run must stay in untracked_deps despite unrelated Other.run."

register_result "paren-dot-run" where
  title := "Parenthesized dot"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 6", locator := "p. 6" }]
  theorems := [Cslib.Adv.paren_dot_run]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "(.run) must stay in untracked_deps despite unrelated Other.run."

register_result "string-dot-len" where
  title := "String literal dot"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 7", locator := "p. 7" }]
  theorems := [Cslib.Adv.string_dot_len]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "String literal .length must stay in untracked_deps despite Other.length."

register_result "uses-one" where
  title := "User-defined One"
  topic := "complexity"
  sources := [{ paper := Test2026, theorem := "Thm 8", locator := "p. 8" }]
  theorems := [Cslib.Adv.uses_one]
  review := .agentReviewed
  reviewNote := "Checked."
  scope := "Local def One must be resolved, not dropped as an Init primitive."
""",
                encoding="utf-8",
            )
            self._init_git_repo(root)

            def check_stale(slug: str) -> dict:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    ap.main(["--check-stale", "--id", slug, "--from-source", "--json"], root=root)
                return json.loads(buf.getvalue())

            # `∑ x with MyPred x`: `MyPred` MUST be tracked in `deps` (and mutating it marks stale!).
            mh_buf = io.StringIO()
            with contextlib.redirect_stdout(mh_buf):
                ap.main(["--meaning-hash", "--id", "sum-with-pred", "--from-source", "--json"], root=root)
            mh_sum = json.loads(mh_buf.getvalue())
            self.assertIn("Cslib.Adv.MyPred", mh_sum["deps"])

            # Local `def One` is resolved in `deps` (not dropped as a primitive).
            mh_one_buf = io.StringIO()
            with contextlib.redirect_stdout(mh_one_buf):
                ap.main(["--meaning-hash", "--id", "uses-one", "--from-source", "--json"], root=root)
            mh_one = json.loads(mh_one_buf.getvalue())
            self.assertIn("Cslib.Adv.One", mh_one["deps"])
            self.assertEqual(mh_one["untracked_deps"], [])

            # `fun (MyCtor x) =>` and `fun | MyCtor x =>`: `MyCtor` NEVER dropped (must be untracked, not fresh!).
            for slug in ("fun-paren-ctor", "fun-bar-ctor"):
                rep = check_stale(slug)
                self.assertEqual(rep["counts"]["fresh"], 0, slug)
                self.assertEqual(rep["counts"]["unchanged_partial"], 1, slug)
                self.assertIn("MyCtor", rep["unchanged_partial"][0]["untracked_deps"], slug)

            # `x |>.run`, `·.run`, `(.run)`, `"abc".length`: NEVER silently dropped via `Other`!
            for slug, expected_tok in (
                ("pipe-run", ".run"),
                ("cdot-run", ".run"),
                ("paren-dot-run", ".run"),
                ("string-dot-len", ".length"),
            ):
                rep = check_stale(slug)
                self.assertEqual(rep["counts"]["fresh"], 0, slug)
                self.assertEqual(rep["counts"]["unchanged_partial"], 1, slug)
                self.assertIn(expected_tok, rep["unchanged_partial"][0]["untracked_deps"], slug)

            # Mutating `MyPred` MUST mark `sum-with-pred` stale!
            orig_adv = mod_path.read_text(encoding="utf-8")
            mod_path.write_text(orig_adv.replace("x > 0", "True"), encoding="utf-8")
            rep_pred_stale = check_stale("sum-with-pred")
            self.assertEqual(rep_pred_stale["counts"]["stale"], 1)
            self.assertIn("Cslib.Adv.MyPred", rep_pred_stale["stale"][0]["changed_components"])
            mod_path.write_text(orig_adv, encoding="utf-8")

            # Blame ancestry under committer-clock skew: a descendant commit touching `reviewNote`
            # with an EARLIER committer timestamp MUST still beat the earlier parent commit!
            reg_path.write_text(
                reg_path.read_text(encoding="utf-8").replace(
                    '  reviewNote := "Checked."\n  scope := "Local def One',
                    '  reviewNote := "Re-checked."\n  scope := "Local def One',
                ),
                encoding="utf-8",
            )
            self._git(root, "add", "-A")
            skew_env = {
                **os.environ,
                "GIT_CONFIG_GLOBAL": "/dev/null",
                "GIT_CONFIG_NOSYSTEM": "1",
                "GIT_COMMITTER_DATE": "2020-01-01T00:00:00Z",
                "GIT_AUTHOR_DATE": "2020-01-01T00:00:00Z",
            }
            subprocess.run(
                ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-q", "-m", "skewed"],
                cwd=root,
                env=skew_env,
                check=True,
                capture_output=True,
            )
            c_skew = self._git(root, "rev-parse", "HEAD")
            entries, _ = ap.load_registry_entries(root, prefer_source=True)
            one_entry = next(e for e in entries if e["id"] == "uses-one")
            with ap._GitObjectStore(root) as gs:
                chosen_sha, chosen_src, chosen_err = ap._find_audit_commit(one_entry, root, gs)
            self.assertIsNone(chosen_err)
            self.assertEqual(chosen_src, "registry_blame")
            self.assertEqual(chosen_sha, c_skew)

    def test_sources_index_reads_sharded_manual_sources(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cslib-sources-shard-") as tmp:
            root = Path(tmp)
            (root / "manual" / "sources").mkdir(parents=True)
            (root / "manual" / "sources.md").write_text(
                '<a id="main2025"></a>\n## main2025\nMain entry. Key `Main2025`.\n',
                encoding="utf-8",
            )
            (root / "manual" / "sources" / "crypto.md").write_text(
                '<a id="shard2026"></a>\n## shard2026\nSharded entry checked firsthand. Key `Shard2026`.\n',
                encoding="utf-8",
            )
            idx = ap.SourcesIndex(root)
            note = idx.lookup("Shard2026", None)
            self.assertIsNotNone(note)
            assert note is not None
            self.assertEqual(note.source_file, "manual/sources/crypto.md")
            self.assertEqual(note.start_line, 2)
            self.assertIn("`manual/sources/crypto.md`", ap.assess_edition_pinning(None, note))

    def test_parse_bibtex_loads_sharded_bib_files_with_comments(self) -> None:
        with tempfile.TemporaryDirectory(prefix="cslib-bib-shard-") as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@misc{Main2025,\n  title = {Main},\n  year = {2025}\n}\n% trailing comment\n",
                encoding="utf-8",
            )
            (root / "bib").mkdir()
            (root / "bib/extra.bib").write_text(
                "@article{Shard2026,\n  author = {Ada},\n  title = {Sharded},\n  year = {2026}\n}\n",
                encoding="utf-8",
            )
            entries = ap.parse_bibtex(root)
            self.assertEqual(entries["Main2025"].source_file, "references.bib")
            self.assertEqual(entries["Main2025"].end_line, 4)
            self.assertNotIn("trailing comment", entries["Main2025"].raw)
            self.assertEqual(entries["Shard2026"].source_file, "bib/extra.bib")
            self.assertEqual(entries["Shard2026"].fields["title"], "Sharded")


if __name__ == "__main__":
    unittest.main()
