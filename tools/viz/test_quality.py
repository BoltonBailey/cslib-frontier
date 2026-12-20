# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for the 6-metric Quality Observatory (`tools/viz/quality.py`)."""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import quality  # noqa: E402
import site_data as sd  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args],
        text=True,
        stderr=subprocess.DEVNULL,
    ).strip()


def _init_repo(tmp: Path) -> Path:
    _git(tmp, "init", "-b", "main")
    _git(tmp, "config", "user.name", "Test User")
    _git(tmp, "config", "user.email", "test@example.com")
    return tmp


def _commit(
    repo: Path,
    msg: str,
    commit_date: str = "2026-12-19T12:00:00Z",
    author_date: str | None = None,
) -> str:
    _git(repo, "add", "-A")
    env = {
        "GIT_AUTHOR_DATE": author_date or commit_date,
        "GIT_COMMITTER_DATE": commit_date,
        "PATH": subprocess.os.environ.get("PATH", ""),
        "HOME": str(repo),
    }
    subprocess.check_call(
        ["git", "-C", str(repo), "commit", "-m", msg],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        env=env,
    )
    return _git(repo, "rev-parse", "HEAD")


class ScanLeanSourceTests(unittest.TestCase):
    def test_masks_comments_strings_and_separates_grind_attrs_from_calls(self):
        src = """/-
erw unfold by_cases grind scoped grind grind_pattern
import CslibFrontier.Fake.CommentImport
-/
module
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Bits
import CslibFrontier.Probability.PMF

-- erw unfold by_cases grind
/-- Docstring mentioning erw and unfold and grind. -/
@[simp, scoped grind =]
theorem foo (x : Nat) : x = x := by
  by_cases h : x = 0
  · erw [h]
    rfl
  · unfold id
    grind

scoped grind_pattern foo => id x

lemma bar : String := by
  exact "erw unfold by_cases grind"
"""
        rec = quality.scan_lean_source("CslibFrontier/Crypto/Demo.lean", src)
        self.assertEqual(rec["area"], "Crypto")
        self.assertEqual(rec["module"], "CslibFrontier.Crypto.Demo")
        self.assertEqual(
            rec["imports"],
            ["CslibFrontier.Foundations.Data.Bits", "CslibFrontier.Probability.PMF"],
        )
        self.assertEqual(rec["proof_count"], 2)
        self.assertEqual(rec["proof_lines"], 7)
        self.assertTrue(rec["uses_grind"])
        # Only the tactic `grind` counts as a call; `@[simp, scoped grind =]` counts in grind_attrs.
        self.assertEqual(rec["grind_calls"], 1)
        self.assertEqual(rec["grind_attrs"], 1)
        self.assertEqual(rec["scoped_grind"], 1)
        self.assertEqual(rec["grind_patterns"], 1)
        self.assertEqual(rec["erw"], 1)
        self.assertEqual(rec["unfold"], 1)
        self.assertEqual(rec["by_cases"], 1)

    def test_detects_long_proofs_and_strict_gt_2000_monolith_cap(self):
        body = "\n".join(["  have h := rfl"] * 105) + "\n  trivial\n"
        src = f"module\npublic import CslibFrontier.Init\ntheorem big : True := by\n{body}"
        rec = quality.scan_lean_source("CslibFrontier/Logics/Big.lean", src)
        self.assertEqual(rec["over_60"], 1)
        self.assertEqual(rec["over_100"], 1)
        self.assertEqual(rec["over_200"], 0)
        self.assertEqual(len(rec["long_rows"]), 1)
        self.assertEqual(rec["long_rows"][0]["name"], "big")
        self.assertEqual(rec["long_rows"][0]["lines"], 106)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "CslibFrontier" / "Logics"
            d.mkdir(parents=True)
            # Exactly 2,000 lines is permitted by check_hygiene.py (--max-lines 2000 enforces > 2000).
            (d / "Exact2000.lean").write_text("\n".join(["-- pad"] * 2000) + "\n")
            (d / "Over2000.lean").write_text("\n".join(["-- pad"] * 2001) + "\n")
            obs = quality.build_quality_observatory(root, ref=None, max_workers=1)
            self.assertEqual(obs["monoliths"]["ge_1500_count"], 2)
            self.assertEqual(obs["monoliths"]["gt_2000_count"], 1)
            self.assertEqual(obs["areas"][0]["ge_1500"], 2)
            self.assertEqual(obs["areas"][0]["gt_2000"], 1)


class TopologyTests(unittest.TestCase):
    def test_diamond_fan_in_reach_and_excludes_init_from_leaves(self):
        # Include CslibFrontier.Init to verify it is excluded from topology counts & leaves.
        def mk(mod, imps):
            parts = mod.split(".")
            area = parts[1] if len(parts) >= 3 and parts[1] in quality.AREA_SET else quality.OTHER_AREA
            return {
                "module": mod,
                "path": mod.replace(".", "/") + ".lean",
                "area": area,
                "imports": imps,
                "lines": 100,
                "code": 80,
            }

        recs = [
            mk("CslibFrontier.Init", []),
            mk("CslibFrontier.Foundations.A", []),
            mk("CslibFrontier.Foundations.B", ["CslibFrontier.Foundations.A"]),
            mk("CslibFrontier.Foundations.C", ["CslibFrontier.Foundations.A"]),
            mk("CslibFrontier.Algorithms.D", ["CslibFrontier.Foundations.B", "CslibFrontier.Foundations.C"]),
            mk("CslibFrontier.Algorithms.E", ["CslibFrontier.Algorithms.D"]),
            mk("CslibFrontier.Privacy.F", []),
        ]
        topo = quality.compute_topology(recs)
        self.assertTrue(topo["excluded_init"])
        self.assertEqual(topo["total_modules"], 6)
        self.assertEqual(topo["zero_importer_count"], 2)  # E and F only (not Init!)
        self.assertEqual(topo["leaf_count"], 5)  # B, C, D, E, F
        self.assertEqual(topo["max_fan_in"], 2)
        top0 = topo["top_hubs"][0]
        self.assertEqual(top0["module"], "CslibFrontier.Foundations.A")
        self.assertEqual(top0["fan_in"], 2)
        self.assertEqual(top0["reach"], 4)  # {B, C, D, E}


class AllowlistAndToolingTests(unittest.TestCase):
    def test_counts_allowlists_nested_baselines_and_reviewed_security_premises(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "scripts").mkdir()
            (root / "tools").mkdir()
            (root / "scripts/heartbeat_allowlist.txt").write_text("# comment\n\nFoo.lean\n")
            (root / "scripts/rec_depth_allowlist.txt").write_text("# empty\n")
            (root / "scripts/tidy_allowlist.txt").write_text("A.lean\nB.lean\n")
            # Nested baseline schemas:
            (root / "scripts/dead_code_baseline.json").write_text(
                json.dumps({"A.lean": ["f1", "f2"], "B.lean": ["f3"]})
            )
            (root / "scripts/projection_chains_baseline.json").write_text(
                json.dumps({"C.lean": [{"decl": "d1"}, {"decl": "d2"}]})
            )
            (root / "scripts/encoding_readability_baseline.json").write_text(
                json.dumps({"D.lean": {"encProd": 2, "encList": 1}})
            )
            (root / "scripts/tidy_surface_baseline.json").write_text(
                json.dumps({"E.lean": 3, "F.lean": 2})
            )
            (root / "scripts/hardness_assumptions_baseline.json").write_text(
                json.dumps({"docstrings": ["a"], "locators": [], "headlines": []})
            )
            (root / "scripts/reduction_witnesses_baseline.json").write_text(
                json.dumps({
                    "r1": {"kind": "via_certified_program"},
                    "r2": {"kind": "exempt"},
                    "r3": {"kind": "gap"},
                })
            )
            # 1 reviewed allowed premise (0 gaps) + 1 #5293 gap + 1 empty-why gap = 3 entries, 2 gaps
            (root / "scripts/security_premises_baseline.json").write_text(
                json.dumps({
                    "s_ok": {"module": "M.lean", "premises": ["h"], "why": "Allowed by rule (c)."},
                    "s_5293": {"module": "M.lean", "premises": ["h"], "why": "Tracked gap #5293."},
                    "s_empty": {"module": "M.lean", "premises": ["h"], "why": ""},
                })
            )
            (root / "scripts/check_foo.py").write_text("print(1)\nprint(2)\n")
            (root / "scripts/test_check_foo.py").write_text("assert True\n")
            (root / "scripts/run.sh").write_text("#!/bin/sh\necho ok\n")
            (root / "tools/helper.py").write_text("# tool\n")

            res = quality.compute_allowlists_and_tooling(root, ref=None)
            self.assertEqual(res["allowlist_total"], 3)
            by_key = {b["key"]: b for b in res["baselines"]}
            self.assertEqual(by_key["dead_code"]["entries"], 3)
            self.assertEqual(by_key["projection_chains"]["entries"], 2)
            self.assertEqual(by_key["encoding_readability"]["entries"], 2)
            self.assertEqual(by_key["tidy_surface"]["entries"], 5)
            self.assertEqual(by_key["hardness_assumptions"]["entries"], 1)
            self.assertEqual(by_key["reduction_witnesses"]["entries"], 3)
            self.assertEqual(by_key["reduction_witnesses"]["gaps"], 1)
            self.assertEqual(by_key["security_premises"]["entries"], 3)
            self.assertEqual(by_key["security_premises"]["gaps"], 2)
            # Total gaps: 3 + 2 + 2 + 5 + 1 + 1 + 2 = 16
            self.assertEqual(res["baseline_gaps_total"], 16)
            self.assertEqual(res["scripts"]["python_files"], 2)
            self.assertEqual(res["scripts"]["python_non_test"], 1)
            self.assertEqual(res["scripts"]["python_tests"], 1)
            self.assertEqual(res["scripts"]["shell_files"], 1)
            self.assertEqual(res["tools"]["total_files"], 1)


class CampaignLedgerAndObservatoryTests(unittest.TestCase):
    def test_campaign_ledger_separates_linked_vs_repo_refactors_uses_ct_and_merge_diffs(self):
        with tempfile.TemporaryDirectory() as td:
            repo = _init_repo(Path(td))
            lib = repo / "CslibFrontier" / "Logics"
            lib.mkdir(parents=True)
            (repo / "CslibFrontier" / "Init.lean").write_text("module\n")
            (repo / "scripts").mkdir()
            (repo / "scripts/heartbeat_allowlist.txt").write_text("# empty\n")

            # Baseline commit: 10-line proof in Demo.lean + 8-line proof in MergeTarget.lean
            long_body = "\n".join(["  have h := rfl"] * 9) + "\n  trivial\n"
            (lib / "Demo.lean").write_text(
                f"module\npublic import CslibFrontier.Init\ntheorem t : True := by\n{long_body}"
            )
            m_body = "\n".join(["  have h := rfl"] * 7) + "\n  trivial\n"
            (lib / "MergeTarget.lean").write_text(
                f"module\npublic import CslibFrontier.Init\ntheorem m : True := by\n{m_body}"
            )
            base_sha = _commit(repo, "feat(Logics): initial baseline", "2026-12-19T10:00:00Z")

            # Unlinked refactor commit with EARLIER author date (Dec 10) vs committer date (Dec 19)
            (lib / "Demo.lean").write_text(
                "module\npublic import CslibFrontier.Init\ntheorem t : True := by\n  have h := rfl\n  trivial\n"
            )
            _commit(
                repo,
                "refactor(Logics): shrink Demo (#101)",
                commit_date="2026-12-19T14:00:00Z",
                author_date="2026-12-10T08:00:00Z",
            )

            # Non-refactor-titled commit referencing #18835: must NOT leak into top_saves / refactor_net_saved
            (lib / "Demo.lean").write_text(
                "module\npublic import CslibFrontier.Init\ntheorem t : True := by\n  grind\n"
            )
            _commit(
                repo,
                "perf(Logics): one-line Demo (#18835) (#102)",
                commit_date="2026-12-20T01:00:00Z",
            )

            # First-parent merge commit compressing MergeTarget from 8 -> 2 proof lines (-6)
            _git(repo, "checkout", "-b", "side")
            (lib / "MergeTarget.lean").write_text(
                "module\npublic import CslibFrontier.Init\ntheorem m : True := by\n  have h := rfl\n  trivial\n"
            )
            _commit(repo, "wip: side compress", "2026-12-20T02:00:00Z")
            _git(repo, "checkout", "main")
            env = {
                "GIT_AUTHOR_DATE": "2026-12-20T03:00:00Z",
                "GIT_COMMITTER_DATE": "2026-12-20T03:00:00Z",
                "PATH": subprocess.os.environ.get("PATH", ""),
                "HOME": str(repo),
            }
            subprocess.check_call(
                ["git", "-C", str(repo), "merge", "--no-ff", "side", "-m", "refactor(Logics): merge compress (#18835) (#103)"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=env,
            )

            camp = quality.compute_campaign_18835(
                repo, ref="HEAD", current_proof_lines=3,
                baseline_sha=base_sha, baseline_proof_lines=18, max_workers=1,
            )
            self.assertTrue(camp["available"])
            # Refactor commits: #101 (-8) + merge #103 (-6) = -14 across 2 refactor commits.
            self.assertEqual(camp["refactor_commits"], 2)
            self.assertEqual(camp["refactor_net_saved"], 14)
            # #101 date uses committer date (%ct = 2026-12-19), NOT author date (2026-12-10).
            self.assertEqual(camp["series"]["dates"], ["2026-12-19", "2026-12-20"])
            # top_saves includes only refactor commits (#101 and #103), NOT perf #102.
            self.assertEqual([r["pr"] for r in camp["top_saves"]], [101, 103])
            # Campaign-tagged commits: #102 (-1) + #103 (-6) = -7 across 2 linked commits.
            self.assertEqual(camp["campaign_tagged_commits"], 2)
            self.assertEqual(camp["campaign_tagged_saved"], 7)
            self.assertEqual([r["pr"] for r in camp["campaign_saves"]], [103, 102])

            obs = quality.build_quality_observatory(repo, ref="HEAD", max_workers=1)
            # Init.lean is excluded from topology counts!
            self.assertEqual(obs["totals"]["modules"], 3)
            self.assertEqual(obs["topology"]["total_modules"], 2)
            self.assertTrue(obs["topology"]["excluded_init"])

            sidx = sd.search_index(
                {"prs": False, "agents": False},
                {"fields": ["name", "area", "subarea", "code", "theorems"], "rows": [], "total": 3},
                {"results": []},
                [],
                [],
                quality_payload=obs,
            )
            self.assertIn("viz/quality.html", {item["url"] for item in sidx})

    def test_quality_js_assets_links_and_campaign_attribution(self):
        js_path = HERE / "site" / "quality.js"
        self.assertTrue(js_path.exists())
        text = js_path.read_text(encoding="utf-8")
        pages_text = (HERE / "pages.py").read_text(encoding="utf-8")
        viz_js = (HERE / "site" / "viz.js").read_text(encoding="utf-8")
        index_js = (HERE / "site" / "index.js").read_text(encoding="utf-8")

        self.assertIn('V.header("Quality")', text)
        self.assertIn('["quality.html", "Quality"]', viz_js)
        # Regression check: modLink strips CslibFrontier. to match modules.js `byName` keys.
        self.assertIn('.replace(/^CslibFrontier\\./, "")', text)
        # Regression check: checkpoints credit campaign_tagged_saved (not unlinked refactor_net_saved).
        self.assertIn("const linkedSaved = CAMP.campaign_tagged_saved || 0;", text)
        # Regression check: index.js formats deltas via signed(...) rather than hardcoded minus.
        self.assertIn("signed(-campSaved, human)", index_js)
        self.assertIn("signed(-refSaved, human)", index_js)

        for dom_id in re.findall(r'getElementById\("([^"]+)"\)', text):
            self.assertTrue(
                f'id="{dom_id}"' in pages_text or f'id="{dom_id}"' in text,
                f"Missing DOM id #{dom_id}",
            )
        ret_block = viz_js[viz_js.rfind("return {"):]
        m = re.search(r"const \{([^}]+)\} = V;", text)
        self.assertIsNotNone(m)
        props = [p.strip() for p in m.group(1).split(",")]
        props.extend(re.findall(r"\bV\.([A-Za-z_][A-Za-z0-9_]*)", text))
        for prop in set(props):
            self.assertRegex(ret_block, rf"\b{re.escape(prop)}\b", f"V.{prop} not exported")


if __name__ == "__main__":
    unittest.main()
