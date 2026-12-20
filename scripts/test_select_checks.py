"""Regressions for scheduling expensive CI on the exact validation diff."""

from contextlib import chdir
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts.ci import select_checks


class SelectionTests(unittest.TestCase):
    def test_event_and_paths(self):
        classify = select_checks.classify
        for path in ("policy/review.md", "results/arora-barak.md", "ROADMAP.md",
                     "CslibFrontier/Crypto/AGENTS.md",
                     "CslibFrontier/Crypto/Protocols/UC/AGENTS.md"):
            self.assertEqual(classify("pull_request", [path]), (False, False, False))
            self.assertEqual(classify("merge_group", [path]), (True, False, False))
        for path in ("CslibFrontier/Algorithms/Example.lean", "CslibFrontierTests/A.lean",
                     "CslibFrontierTests/KiCad/NetlistSubckt.lean",
                     "CslibFrontierResults/Entries/FGLSS.lean", "CslibFrontierResults.lean",
                     "CslibFrontier.lean", "references.bib",
                     "manual/programs-crypto-and-probability/assumptions.md",
                     "manual/workflows/contributing.md", "manual/AGENT_OPERATORS.md"):
            self.assertEqual(classify("pull_request", ["README.md", path]), (True, False, False))
            self.assertEqual(classify("merge_group", ["README.md", path]), (True, False, False))
        self.assertEqual(classify("pull_request", ["manual/README.md", "tools/cache-origin/main.go"]),
                         (True, True, True))
        self.assertEqual(classify("pull_request", ["CslibFrontierResults/Registry.lean"]),
                         (True, False, True))
        for tool in ("Cdcl", "LratCheck", "SqlEval", "PBGraph", "VeriPBElab"):
            for event in ("pull_request", "merge_group"):
                self.assertEqual(classify(event, [f"scripts/{tool}.lean"]), (True, True, True))
        for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "tools/cache-origin/main.go", "scripts/test_cache_dashboard_frontend.cjs",
                     "scripts/check_hygiene.py", "scripts/check_timem.py",
                     "manual/data/build_latex.py", "manual/data/notes.md",
                     "manual/workflows/data/models-excerpts.json",
                     "guide/Guide/Example.lean", ".github/workflows/lean_action_ci.yml",
                     "policy/nested/unknown.md",
                     "CslibFrontier/AGENTS.md",
                     "CslibFrontier/Crypto/notes.md",
                     "CslibFrontier/../AGENTS.md"):
            self.assertEqual(classify("pull_request", ["README.md", path]), (True, True, True))
            self.assertEqual(classify("merge_group", ["README.md", path]), (True, True, True))
        for path in ("CslibFrontier/Crypto/AGENTS.md",
                     "CslibFrontier/Crypto/Protocols/UC/AGENTS.md"):
            self.assertTrue(select_checks.is_subtree_agents_md(path))
        for path in ("AGENTS.md", "policy/AGENTS.md", "roadmap/x/AGENTS.md",
                     "CslibFrontier/AGENTS.md", "CslibFrontier/bad-dir/AGENTS.md",
                     "CslibFrontier/Crypto/notes.md", "CslibFrontier/../AGENTS.md"):
            self.assertFalse(select_checks.is_subtree_agents_md(path))
        for event in ("push", "workflow_dispatch", "other"):
            self.assertEqual(classify(event, ["README.md"]), (True, True, True))
        self.assertEqual(classify("pull_request", []), (True, True, True))

    def test_web_only_paths(self):
        classify = select_checks.classify
        web_paths = (
            "tools/class_inclusions/zoo.js",
            "tools/class_inclusions/.gitignore",
            "tools/maps/build.py",
            "tools/maps/site/maps.js",
            "tools/playground/site/sat.js",
            "tools/playground/test_engines.cjs",
            "tools/stats/dashboard.js",
            "tools/stats/install-tokei.sh",
            "tools/viz/build.py",
            "tools/viz/site/atlas.js",
            "docbuild/404.html",
            "scripts/site_pages.py",
            "scripts/site_search.py",
            "scripts/site_shell.py",
            "scripts/site_workflows.py",
            "scripts/test_site_shell.py",
            "scripts/check_site_browser.py",
            "scripts/test_check_site_browser.py",
            "scripts/check_docs.py",
            "scripts/test_check_docs.py",
            ".github/workflows/class_inclusions.yml",
            ".github/workflows/maps.yml",
            ".github/workflows/playground.yml",
            ".github/workflows/viz.yml",
            ".github/workflows/stats.yml",
            ".github/workflows/docs.yml",
            ".github/workflows/site-smoke.yml",
        )
        for path in web_paths:
            with self.subTest(path=path):
                self.assertTrue(select_checks.web_only_path(path))
                self.assertEqual(classify("pull_request", [path]), (False, False, False))
                self.assertEqual(classify("merge_group", [path]), (True, False, False))
        # Mixed prose + web stays lean-skipped on pull_request and runs lean on merge_group.
        mixed = ["README.md", "policy/review.md", "tools/viz/site/atlas.js", "scripts/site_shell.py"]
        self.assertEqual(classify("pull_request", mixed), (False, False, False))
        self.assertEqual(classify("merge_group", mixed), (True, False, False))
        # Mixed web + Lean library module runs Lean while still skipping origin and tooling.
        self.assertEqual(
            classify("pull_request", ["tools/maps/build.py", "CslibFrontier/Algorithms/Example.lean"]),
            (True, False, False),
        )
        self.assertEqual(
            classify("merge_group", ["scripts/site_shell.py", "CslibFrontier/Algorithms/Example.lean"]),
            (True, False, False),
        )
        # Non-PR/merge_group events still fail closed for web-only paths.
        for event in ("push", "workflow_dispatch", "other"):
            self.assertEqual(classify(event, ["scripts/site_shell.py"]), (True, True, True))
        # Lean files, cache-origin, traversal, docbuild pins, and other workflows stay fail-closed.
        rejected = (
            "tools/viz/LeanDecls.lean",
            "tools/viz/LeanDecls.LEAN",
            "tools/viz/site/Extra.lean",
            "tools/class_inclusions/Extra.lean",
            "tools/cache-origin/main.go",
            "tools/cache-origin/dashboard/app.js",
            "tools/other/build.py",
            "tools/viz_extra/build.py",
            "tools/viz",
            "tools/viz/",
            "tools/viz//build.py",
            "tools/viz/.",
            "tools/viz/./build.py",
            "tools/viz/..",
            "tools/viz/../cache-origin/main.go",
            "tools/viz/site/../build.py",
            "tools/viz/a..b.js",
            "tools/viz/build.py\n",
            "tools/viz/has space.js",
            "docbuild/lakefile.toml",
            "docbuild/lake-manifest.json",
            "docbuild/lean-toolchain",
            "docbuild/docs/references.bib",
            "docbuild/index.html",
            "scripts/site_shell.py.bak",
            "scripts/ci/select_checks.py",
            "scripts/guide.sh",
            ".github/workflows/guide.yml",
            ".github/workflows/manual.yml",
            ".github/workflows/lean_action_ci.yml",
            ".github/workflows/site-smoke.yaml",
            ".github/workflows/docs.yml\n",
        )
        for path in rejected:
            with self.subTest(rejected=path):
                self.assertFalse(select_checks.web_only_path(path))
                self.assertEqual(
                    classify("pull_request", ["tools/viz/build.py", path]), (True, True, True)
                )
                self.assertEqual(
                    classify("merge_group", ["tools/viz/build.py", path]), (True, True, True)
                )

    def test_tracked_web_tool_files_match_unless_lean(self):
        repo = Path(__file__).resolve().parents[1]
        out = subprocess.check_output(
            ["git", "-C", str(repo), "ls-files", "-z", "--",
             "tools/class_inclusions", "tools/maps", "tools/playground",
             "tools/stats", "tools/viz", "tools/cache-origin"],
        )
        paths = [os.fsdecode(p) for p in out.split(b"\0") if p]
        self.assertIn("tools/viz/LeanDecls.lean", paths)
        for rel in paths:
            expected = not rel.startswith("tools/cache-origin/") and not rel.lower().endswith(".lean")
            self.assertEqual(select_checks.web_only_path(rel), expected, rel)

    def test_main_writes_all_outputs_and_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp, "github_output")
            event_file = Path(tmp, "event.json")
            event_file.write_text(json.dumps({"pull_request": {"head": {"sha": "deadbeef"}}}))
            with patch.dict(os.environ, {
                "GITHUB_EVENT_NAME": "pull_request",
                "GITHUB_EVENT_PATH": str(event_file),
                "GITHUB_SHA": "deadbeef",
                "GITHUB_OUTPUT": str(out),
                "FORCE_FULL_CI": "1",
            }, clear=False):
                select_checks.main()
            self.assertEqual(out.read_text(), "lean=true\norigin=true\ntooling=true\n")
            out.write_text("")
            with patch.dict(os.environ, {
                "GITHUB_EVENT_NAME": "pull_request",
                "GITHUB_EVENT_PATH": str(Path(tmp, "missing.json")),
                "GITHUB_SHA": "deadbeef",
                "GITHUB_OUTPUT": str(out),
                "FORCE_FULL_CI": "",
            }, clear=False):
                select_checks.main()
            self.assertEqual(out.read_text(), "lean=true\norigin=true\ntooling=true\n")

    def test_merge_parent_comparison_includes_deleted_and_renamed_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(["git", "-C", tmp, *args], text=True,
                                               stderr=subprocess.DEVNULL).strip()
            git("init", "-b", "main")
            git("config", "user.name", "CI fixture")
            git("config", "user.email", "ci@example.invalid")
            source = Path(tmp, "tool.py")
            source.write_text("tool\n")
            git("add", ".")
            git("commit", "-m", "base")
            base = git("rev-parse", "HEAD")
            git("switch", "-c", "topic")
            git("mv", "tool.py", "README.md")
            git("commit", "-m", "rename")
            head = git("rev-parse", "HEAD")
            git("switch", "main")
            git("merge", "--no-ff", "topic", "-m", "test merge")
            merge = git("rev-parse", "HEAD")
            payload = {"pull_request": {"head": {"sha": head}, "base": {"sha": head}}}
            with chdir(tmp):
                self.assertCountEqual(select_checks.event_paths("pull_request", payload, merge),
                                      ["README.md", "tool.py"])
                payload["pull_request"]["head"]["sha"] = base
                with self.assertRaises(ValueError):
                    select_checks.event_paths("pull_request", payload, merge)
                group = {"merge_group": {"head_sha": merge, "base_sha": base}}
                self.assertCountEqual(select_checks.event_paths("merge_group", group, merge),
                                      ["README.md", "tool.py"])
                group["merge_group"]["head_sha"] = head
                with self.assertRaises(ValueError):
                    select_checks.event_paths("merge_group", group, merge)

    def test_sharded_bib_paths(self):
        self.assertTrue(select_checks.is_bib_path("references.bib"))
        self.assertTrue(select_checks.is_bib_path("bib/crypto.bib"))
        for bad in ("bib/sub/crypto.bib", "bib/.hidden.bib", "bib/.bib", "bib/readme.md", "other.bib"):
            self.assertFalse(select_checks.is_bib_path(bad), bad)
        self.assertEqual(
            select_checks.classify("pull_request", ["bib/crypto.bib"]),
            (True, False, False),
        )
