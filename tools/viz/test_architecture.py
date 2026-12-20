#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and synthetic git-repository tests for tools/viz/architecture.py and architecture.js."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import architecture as arch  # noqa: E402
import history as h  # noqa: E402
try:
    import pages  # noqa: E402
    import style  # noqa: E402
    _HAS_PAGES = True
except ModuleNotFoundError:
    pages = None  # type: ignore[assignment]
    style = None  # type: ignore[assignment]
    _HAS_PAGES = False


def _git_env(ts: str) -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test User",
        "GIT_AUTHOR_EMAIL": "test@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Test User",
        "GIT_COMMITTER_EMAIL": "test@users.noreply.github.com",
        "GIT_AUTHOR_DATE": ts,
        "GIT_COMMITTER_DATE": ts,
    }


def _make_synthetic_repo(tmp: Path) -> Path:
    repo = tmp / "repo"
    repo.mkdir()

    def git(ts: str, *args: str) -> None:
        subprocess.run(
            ["git", "-C", str(repo), "-c", "commit.gpgsign=false", *args],
            check=True,
            capture_output=True,
            text=True,
            env=_git_env(ts),
        )

    def write(rel: str, text: str) -> None:
        p = repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    git("2026-12-10T12:00:00Z", "init", "-b", "main")
    # Day 1: Init + Foundations base + Probability module + Foundations upward leak + exact 2000L
    # boundary file + 2001L over-cap monolith + diamond downstream DAG.
    write("CslibFrontier/Init.lean", "module\npublic section\ndef initMarker : Nat := 0\nend\n")
    write(
        "CslibFrontier/Foundations/Core.lean",
        "module\npublic import CslibFrontier.Init\npublic section\n"
        "theorem core_ok : True := trivial\nend\n",
    )
    write(
        "CslibFrontier/Probability/Dist.lean",
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Foundations.Core\n"
        "public section\ntheorem dist_ok : True := trivial\nend\n",
    )
    # Upward leak from Foundations into Probability (on exact line 4).
    write(
        "CslibFrontier/Foundations/Leaky.lean",
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Foundations.Core\n"
        "import CslibFrontier.Probability.Dist\n"
        "public section\ntheorem leaky_ok : True := trivial\nend\n",
    )
    # Exact 2,000-line file (near-cap >= 1500, NOT over-cap > 2000!).
    exact_2000 = (
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Foundations.Core\n"
        "public section\n"
        + ("-- pad\n" * 1994)
        + "theorem at_cap : True := trivial\nend\n"
    )
    assert len(exact_2000.splitlines()) == 2000
    write("CslibFrontier/Algorithms/AtCap.lean", exact_2000)

    # 2,005-line file (strictly over-cap > 2000!).
    over_2000 = (
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Foundations.Core\n"
        "public import CslibFrontier.Probability.Dist\n"
        "public section\n"
        + ("-- pad\n" * 1998)
        + "theorem over_cap : True := trivial\nend\n"
    )
    assert len(over_2000.splitlines()) == 2005
    write("CslibFrontier/Crypto/OverCap.lean", over_2000)

    write(
        "CslibFrontier/Computability/Top.lean",
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Algorithms.AtCap\n"
        "public import CslibFrontier.Crypto.OverCap\n"
        "public section\ntheorem top_ok : True := trivial\nend\n",
    )
    git("2026-12-10T12:00:00Z", "add", "-A")
    git("2026-12-10T12:00:00Z", "commit", "-m", "feat: seed synthetic architecture")

    # Day 2: shrink OverCap below 2,000 lines (burn-down transition: 1 -> 0 over-cap!).
    write(
        "CslibFrontier/Crypto/OverCap.lean",
        "module\npublic import CslibFrontier.Init\n"
        "public import CslibFrontier.Foundations.Core\n"
        "public import CslibFrontier.Probability.Dist\n"
        "public section\n"
        + ("-- pad\n" * 1600)
        + "theorem over_cap : True := trivial\nend\n",
    )
    git("2026-12-11T15:00:00Z", "add", "-A")
    git("2026-12-11T15:00:00Z", "commit", "-m", "refactor(Crypto): shrink OverCap (#18835)")
    return repo


class ArchitectureTests(unittest.TestCase):
    def test_topology_init_exclusion_upward_leaks_and_monolith_burndown(self) -> None:
        with tempfile.TemporaryDirectory(prefix="viz-arch-test-") as td:
            tmp = Path(td)
            repo = _make_synthetic_repo(tmp)
            H = h.History(repo, cache=tmp / "blobs.jsonl.gz")
            data = arch.build_architecture(H)

            s = data["summary"]
            # 6 library modules excluding CslibFrontier.Init (7 total - 1 Init = 6).
            self.assertEqual(s["total_modules"], 6)
            all_shorts = {r["short"] for r in data["top_hubs"]}
            self.assertNotIn("Init", all_shorts)
            self.assertTrue(all(not m.startswith("CslibFrontier.") for m in all_shorts))

            # Foundations.Core is transitively imported by all 5 other modules.
            hub_by_short = {r["short"]: r for r in data["top_hubs"]}
            self.assertEqual(hub_by_short["Foundations.Core"]["reach"], 5)
            self.assertEqual(hub_by_short["Foundations.Core"]["fan_in"], 4)
            self.assertEqual(hub_by_short["Foundations.Core"]["cross_area_in"], 3)

            # Exact upward leak detection with 1-based line number matching check_foundations_layering.
            self.assertEqual(s["upward_leak_count"], 1)
            self.assertEqual(s["upward_leak_files"], 1)
            leak = data["upward_leaks"][0]
            self.assertEqual(leak["src"], "Foundations.Leaky")
            self.assertEqual(leak["dst"], "Probability.Dist")
            self.assertEqual(leak["dst_area"], "Probability")
            self.assertEqual(leak["line"], 4)

            # Area edge pair Foundations -> Probability flagged as upward leak.
            pair_map = {(e["from"], e["to"]): e for e in data["area_edges"]}
            self.assertTrue(pair_map[("Foundations", "Probability")]["is_upward_leak"])
            self.assertFalse(pair_map[("Probability", "Foundations")]["is_upward_leak"])

            # Strict > 2000 boundary: Day 1 has 1 over-cap (2005L) and 2 near-cap (2000L + 2005L);
            # Day 2 shrinks OverCap to 1607L so 0 over-cap and 2 near-cap!
            self.assertEqual(s["monoliths_gt_2000"], 0)
            self.assertEqual(s["monoliths_ge_1500"], 2)
            self.assertEqual(len(data["burndown"]), 2)
            self.assertEqual(data["burndown"][0]["gt_2000"], 1)
            self.assertEqual(data["burndown"][0]["ge_1500"], 2)
            self.assertEqual(data["burndown"][1]["gt_2000"], 0)
            self.assertEqual(data["burndown"][1]["ge_1500"], 2)

            # Shallow/synthetic repo without 913c03fc6f marks campaign unavailable cleanly.
            self.assertFalse(data["campaign"]["available"])

    @unittest.skipUnless(_HAS_PAGES, "pages.build requires Pillow/matplotlib (viz venv)")
    def test_pages_build_module_link_keys_and_search_index_wiring(self) -> None:
        with tempfile.TemporaryDirectory(prefix="viz-arch-pages-") as td:
            tmp = Path(td)
            repo = _make_synthetic_repo(tmp)
            out = tmp / "site"
            H = h.History(repo, cache=tmp / "blobs.jsonl.gz")
            style.setup(style.LIGHT)
            written = pages.build(out, H, None, [], ["Growth"], "https://github.com/o/r")
            self.assertIn(out / "architecture.html", written)

            def extract(fn: str) -> dict:
                m = re.search(
                    r'<script id="data" type="application/json">(.*?)</script>',
                    (out / fn).read_text(encoding="utf-8"),
                    re.S,
                )
                self.assertIsNotNone(m, fn)
                return json.loads(m.group(1))

            mods_p = extract("modules.html")["modules"]
            name_col = mods_p["fields"].index("name")
            valid_mod_keys = {r[name_col] for r in mods_p["rows"]}

            arch_p = extract("architecture.html")["architecture"]
            # Every module key linked by architecture.html MUST resolve in site_data.modules().
            for bucket in ("top_hubs", "top_fan_out", "top_cross_bridges", "monoliths"):
                for row in arch_p[bucket]:
                    self.assertIn(row["short"], valid_mod_keys, f"{bucket}: {row['short']}")
            for leak in arch_p["upward_leaks"]:
                self.assertIn(leak["src"], valid_mod_keys)
                self.assertIn(leak["dst"], valid_mod_keys)
            for edge in arch_p["area_edges"]:
                for t in edge["top_targets"]:
                    self.assertIn(t["short"], valid_mod_keys)
                for src in edge["top_sources"]:
                    self.assertIn(src["short"], valid_mod_keys)

            # Search index includes architecture.html.
            sidx = json.loads((out / "search-index.json").read_text(encoding="utf-8"))
            self.assertTrue(any(it.get("url") == "viz/architecture.html" for it in sidx))

            # Briefing headline carries architecture tile fields (without unused keys).
            idx_h = extract("index.html")["headline"]
            self.assertEqual(idx_h["arch_upward_leaks"], 1)
            self.assertEqual(idx_h["arch_monoliths_gt_2000"], 0)
            self.assertGreater(idx_h["arch_area_pairs"], 0)
            self.assertNotIn("arch_cross_area_edges", idx_h)

            # Single-pass H.daily() burndown matches standalone build_architecture(H).
            standalone = arch.build_architecture(H)
            self.assertEqual(arch_p["burndown"], standalone["burndown"])

    def test_standalone_cli_json_and_summary(self) -> None:
        with tempfile.TemporaryDirectory(prefix="viz-arch-cli-") as td:
            tmp = Path(td)
            repo = _make_synthetic_repo(tmp)
            out_json = tmp / "arch.json"
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(HERE / "architecture.py"),
                    "--repo", str(repo),
                    "--ref", "HEAD",
                    "--cache", str(tmp / "blobs.jsonl.gz"),
                    "--json", str(out_json),
                    "--summary",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Architecture Snapshot", proc.stdout)
            self.assertIn("Upward leaks:", proc.stdout)
            payload = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(payload["summary"]["total_modules"], 6)
            self.assertEqual(payload["summary"]["upward_leak_count"], 1)

    def test_architecture_js_dom_ids_and_viz_exports(self) -> None:
        js_text = (HERE / "site" / "architecture.js").read_text(encoding="utf-8")
        viz_js = (HERE / "site" / "viz.js").read_text(encoding="utf-8")
        pages_src = (HERE / "pages.py").read_text(encoding="utf-8")
        m_body = re.search(r'_BODIES\["architecture"\].*?"""(.*?)"""', pages_src, re.S)
        self.assertIsNotNone(m_body)
        body_html = m_body.group(1)

        # Every static container ID queried by architecture.js exists in _BODIES["architecture"].
        body_ids = set(re.findall(r'\bid="([^"]+)"', body_html))
        for dom_id in (
            "arch-tiles", "arch-dag-section", "arch-dag-controls", "arch-dag-wrap",
            "arch-bridge-panel", "arch-burndown-section", "arch-burndown-body",
            "arch-explorer-section", "arch-tabs", "arch-area", "arch-q",
            "arch-count", "arch-table",
        ):
            self.assertIn(dom_id, body_ids, f"missing DOM id #{dom_id} in pages._BODIES")

        # Every destructured export from `V` exists in viz.js's final returned export object.
        m_ret = re.search(r"return\s*\{([^}]+)\};\s*\}\)\(\);\s*$", viz_js, re.S)
        self.assertIsNotNone(m_ret)
        viz_exports = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", m_ret.group(1)))
        m_dest = re.search(r"const\s*\{([^}]+)\}\s*=\s*V;", js_text, re.S)
        self.assertIsNotNone(m_dest)
        used = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", m_dest.group(1)))
        self.assertTrue(used.issubset(viz_exports), f"missing V exports: {used - viz_exports}")

        # Zero unescaped CslibFrontier. prefix passed to modules.html#m=.
        self.assertIn('replace(/^CslibFrontier\\./, "")', js_text)
        # Interactive regression contracts: matrix filters, hash reset, raw search input, repoUrl guard.
        self.assertIn('state.view = "graph";', js_text)
        self.assertIn("const activeEdges = filteredEdges();", js_text)
        self.assertIn("qInput.oninput = () => { state.q = qInput.value;", js_text)
        self.assertNotIn("qInput.oninput = () => { state.q = qInput.value.trim()", js_text)
        self.assertIn("meta.repoUrl\n                  ? `<a href=\"${esc(pr(c.pr))}\"", js_text)

    def test_batch_cat_files_large_batch_no_pipe_deadlock(self) -> None:
        """Regression test: >2,000 blobs (>80 KB stdin) must never deadlock OS pipes."""
        with tempfile.TemporaryDirectory(prefix="viz-arch-pipe-") as td:
            repo = Path(td) / "repo"
            repo.mkdir()
            env = _git_env("2026-12-19T00:00:00Z")
            subprocess.run(
                ["git", "-C", str(repo), "init", "-b", "main"],
                check=True, capture_output=True, text=True, env=env,
            )
            # Bulk-create 2,100 distinct blobs (~86 KB of 40-char SHAs) via git fast-import.
            n_blobs = 2100
            stream_parts: list[bytes] = []
            expected: dict[int, bytes] = {}
            for i in range(n_blobs):
                payload = f"-- blob {i:04d} " + ("x" * 100) + "\n"
                raw = payload.encode("utf-8")
                expected[i] = raw
                stream_parts.append(f"blob\nmark :{i + 1}\ndata {len(raw)}\n".encode("utf-8") + raw + b"\n")
            stream_parts.append(
                b"commit refs/heads/main\n"
                b"committer Test User <test@users.noreply.github.com> 1797638400 +0000\n"
                b"data 4\nseed\n"
            )
            for i in range(n_blobs):
                stream_parts.append(f"M 100644 :{i + 1} f{i:04d}.lean\n".encode("utf-8"))
            fi = subprocess.run(
                ["git", "-C", str(repo), "fast-import", "--quiet"],
                input=b"".join(stream_parts),
                capture_output=True,
                check=True,
                timeout=30,
            )
            self.assertEqual(fi.returncode, 0)
            ls = subprocess.run(
                ["git", "-C", str(repo), "ls-tree", "HEAD"],
                capture_output=True, text=True, check=True,
            )
            specs: list[str] = []
            sha_to_idx: dict[str, int] = {}
            for line in ls.stdout.splitlines():
                meta_part, _, name = line.partition("\t")
                sha = meta_part.split()[2]
                idx = int(name[1:5])
                specs.append(sha)
                sha_to_idx[sha] = idx
            self.assertEqual(len(specs), n_blobs)
            self.assertGreater(len("\n".join(specs)) + 1, 65536)

            got = arch._batch_cat_files(repo, specs)
            self.assertEqual(len(got), n_blobs)
            for sha, idx in sha_to_idx.items():
                self.assertEqual(got[sha], expected[idx])

    def test_duplicate_upward_leak_dedup_and_other_area_edge_consistency(self) -> None:
        with tempfile.TemporaryDirectory(prefix="viz-arch-edge-") as td:
            tmp = Path(td)
            repo = _make_synthetic_repo(tmp)
            env = _git_env("2026-12-12T12:00:00Z")

            def git(*args: str) -> None:
                subprocess.run(
                    ["git", "-C", str(repo), "-c", "commit.gpgsign=false", *args],
                    check=True, capture_output=True, text=True, env=env,
                )

            # Add duplicate downstream import in Foundations/Leaky.lean and an Other-area module
            # importing Foundations.Core.
            (repo / "CslibFrontier/Foundations/Leaky.lean").write_text(
                "module\npublic import CslibFrontier.Init\n"
                "public import CslibFrontier.Foundations.Core\n"
                "import CslibFrontier.Probability.Dist\n"
                "import CslibFrontier.Probability.Dist\n"
                "public section\ntheorem leaky_ok : True := trivial\nend\n",
                encoding="utf-8",
            )
            other_p = repo / "CslibFrontier/Systems/Demo.lean"
            other_p.parent.mkdir(parents=True, exist_ok=True)
            other_p.write_text(
                "module\npublic import CslibFrontier.Init\n"
                "public import CslibFrontier.Foundations.Core\n"
                "public section\ntheorem sys_ok : True := trivial\nend\n",
                encoding="utf-8",
            )
            git("add", "-A")
            git("commit", "-m", "feat: add duplicate leak and Other-area importer")

            H = h.History(repo, cache=tmp / "blobs.jsonl.gz")
            data = arch.build_architecture(H)
            # Duplicate import in Leaky.lean is deduplicated to 1 upward leak.
            self.assertEqual(data["summary"]["upward_leak_count"], 1)
            self.assertEqual(len(data["upward_leaks"]), 1)
            # Cross-area summary, area nodes, and area_edges stay 100% consistent with Other present.
            edge_sum = sum(e["count"] for e in data["area_edges"])
            out_sum = sum(a["out_cross_edges"] for a in data["areas"])
            in_sum = sum(a["in_cross_edges"] for a in data["areas"])
            self.assertEqual(data["summary"]["cross_area_edges"], edge_sum)
            self.assertEqual(out_sum, edge_sum)
            self.assertEqual(in_sum, edge_sum)

    def test_campaign_progress_separates_linked_and_repo_refactors_and_uses_committer_date(self) -> None:
        with tempfile.TemporaryDirectory(prefix="viz-arch-camp-") as td:
            tmp = Path(td)
            repo = tmp / "repo"
            repo.mkdir()

            def git(author_ts: str, commit_ts: str, *args: str) -> str:
                env = {
                    **os.environ,
                    "GIT_AUTHOR_NAME": "Test User",
                    "GIT_AUTHOR_EMAIL": "test@users.noreply.github.com",
                    "GIT_COMMITTER_NAME": "Test User",
                    "GIT_COMMITTER_EMAIL": "test@users.noreply.github.com",
                    "GIT_AUTHOR_DATE": author_ts,
                    "GIT_COMMITTER_DATE": commit_ts,
                }
                return subprocess.run(
                    ["git", "-C", str(repo), "-c", "commit.gpgsign=false", *args],
                    check=True,
                    capture_output=True,
                    text=True,
                    env=env,
                ).stdout

            def write(rel: str, text: str) -> None:
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")

            git("2026-12-19T00:00:00Z", "2026-12-19T00:00:00Z", "init", "-b", "main")
            write(
                "CslibFrontier/Algorithms/Demo.lean",
                "module\npublic section\n"
                "theorem long_one : True := by\n"
                "  have h1 : True := trivial\n"
                "  have h2 : True := trivial\n"
                "  have h3 : True := trivial\n"
                "  have h4 : True := trivial\n"
                "  exact h4\n"
                "theorem long_two : True := by\n"
                "  have h1 : True := trivial\n"
                "  have h2 : True := trivial\n"
                "  have h3 : True := trivial\n"
                "  exact h3\n"
                "end\n",
            )
            git("2026-12-19T00:00:00Z", "2026-12-19T00:00:00Z", "add", "-A")
            git("2026-12-19T00:00:00Z", "2026-12-19T00:00:00Z", "commit", "-m", "feat: baseline")
            base_sha = git("2026-12-19T00:00:00Z", "2026-12-19T00:00:00Z", "rev-parse", "HEAD").strip()

            # Commit 1: body-linked #18890 refactor (authored earlier on Dec 15, merged Dec 20!).
            write(
                "CslibFrontier/Algorithms/Demo.lean",
                "module\npublic section\n"
                "theorem long_one : True := trivial\n"
                "theorem long_two : True := by\n"
                "  have h1 : True := trivial\n"
                "  have h2 : True := trivial\n"
                "  have h3 : True := trivial\n"
                "  exact h3\n"
                "end\n",
            )
            git("2026-12-15T10:00:00Z", "2026-12-20T01:00:00Z", "add", "-A")
            git(
                "2026-12-15T10:00:00Z",
                "2026-12-20T01:00:00Z",
                "commit",
                "-m",
                "refactor(Algorithms): simplify long_one (#19001)",
                "-m",
                "Part of #18890 structural parsimony.",
            )

            # Commit 2: unlinked repo-wide refactor.
            write(
                "CslibFrontier/Algorithms/Demo.lean",
                "module\npublic section\n"
                "theorem long_one : True := trivial\n"
                "theorem long_two : True := trivial\n"
                "end\n",
            )
            git("2026-12-20T02:00:00Z", "2026-12-20T02:00:00Z", "add", "-A")
            git(
                "2026-12-20T02:00:00Z",
                "2026-12-20T02:00:00Z",
                "commit",
                "-m",
                "refactor(Algorithms): simplify long_two (#19002)",
            )
            head_sha = git("2026-12-20T02:00:00Z", "2026-12-20T02:00:00Z", "rev-parse", "HEAD").strip()

            with mock.patch.object(arch, "CAMPAIGN_BASELINE", base_sha):
                camp = arch._campaign_progress(repo, head_sha)
            self.assertTrue(camp["available"])
            # Linked credits only commit 1 (5 -> 1 = 4 proof lines saved), NOT commit 2!
            self.assertEqual(camp["linked"]["commits"], 1)
            self.assertEqual(camp["linked"]["proof_saved"], 4)
            # Repo refactor credits both commits (4 + 3 = 7 proof lines saved).
            self.assertEqual(camp["repo_refactor"]["commits"], 2)
            self.assertEqual(camp["repo_refactor"]["proof_saved"], 7)
            # Commit 1 recorded on committer date 2026-12-20, not author date 2026-12-15.
            self.assertEqual([c["date"] for c in camp["linked_commits"]], ["2026-12-20"])


if __name__ == "__main__":
    unittest.main()
