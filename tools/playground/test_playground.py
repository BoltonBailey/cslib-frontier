# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `tools/playground/build.py`, link checks, bundle size, and search index."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))

import build as pg  # noqa: E402


class PlaygroundBuildTests(unittest.TestCase):
    def test_build_bundle_and_budget(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "playground"
            stats = pg.build(out, repo=REPO)
            self.assertLess(stats["bytes"], pg.MAX_TOTAL_BYTES)
            self.assertGreaterEqual(stats["modules_checked"], 14)
            self.assertGreaterEqual(stats["guides_checked"], 4)

            expected = set(pg.ASSET_FILES) | {"index.html", "search-index.json"}
            actual = {p.name for p in out.iterdir() if p.is_file()}
            self.assertEqual(actual, expected)

            # Check honest mirror disclosure, theme sync, and all 5 tabs in rendered HTML.
            index_html = (out / "index.html").read_text(encoding="utf-8")
            self.assertIn("differential-tested JavaScript mirror", index_html)
            self.assertIn("live.lean-lang.org", index_html)
            self.assertIn('id="theme-toggle"', index_html)
            self.assertIn('href="../api.html"', index_html)
            css = (out / "playground.css").read_text(encoding="utf-8")
            self.assertIn('html[data-csf-surface="subsite"] header.top { display: none; }', css)
            for lab_id in ("sql", "reductions", "sat", "streaming", "matching"):
                self.assertIn(f'data-lab="{lab_id}"', index_html)

            # Embedded JSON must escape `<` and parse cleanly.
            m = re.search(
                r'<script id="playground-meta" type="application/json">([^<]*)</script>',
                index_html,
            )
            self.assertIsNotNone(m)
            meta = json.loads(m.group(1))
            self.assertEqual(meta["apiRoot"], "../")
            self.assertEqual(meta["guideRoot"], "../guide/")

    def test_search_index_schema_and_deep_links(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "playground"
            pg.build(out, repo=REPO)
            entries = json.loads((out / "search-index.json").read_text(encoding="utf-8"))
            self.assertIsInstance(entries, list)
            self.assertGreaterEqual(len(entries), 6)

            seen_urls: set[str] = set()
            for item in entries:
                self.assertEqual(
                    set(item.keys()),
                    {"title", "kind", "subtitle", "url", "keywords"},
                )
                self.assertTrue(item["title"])
                self.assertEqual(item["kind"], "playground")
                self.assertTrue(item["subtitle"])
                url = item["url"]
                self.assertTrue(
                    url == "playground/index.html" or url.startswith("playground/index.html#lab="),
                    f"Unexpected non-root-relative playground URL: {url}",
                )
                self.assertNotIn(url, seen_urls)
                seen_urls.add(url)
                self.assertIsInstance(item["keywords"], list)
                self.assertGreater(len(item["keywords"]), 0)

            for lab_id in ("sql", "reductions", "sat", "streaming", "matching"):
                self.assertIn(f"playground/index.html#lab={lab_id}", seen_urls)

            # Every preset URL in search-index.json must name a real preset ID in that lab's JS.
            for url in seen_urls:
                m = re.match(r"^playground/index\.html#lab=([a-z]+)&preset=([a-z0-9-]+)$", url)
                if m:
                    lab_id, preset_id = m.group(1), m.group(2)
                    src = (pg.ASSETS / f"{lab_id}.js").read_text(encoding="utf-8")
                    self.assertIn(f'id: "{preset_id}"', src)

    def test_link_validator_rejects_broken_module_decl_and_guide(self) -> None:
        with self.assertRaises(FileNotFoundError):
            pg.validate_repo_links(
                REPO,
                {"bad.js": 'apiLink("CslibFrontier/Languages/SQL/NoSuchMod", "foo", "foo")'},
            )
        with self.assertRaises(ValueError):
            pg.validate_repo_links(
                REPO,
                {"bad.js": 'apiLink("CslibFrontier/Languages/SQL/Truth", "Cslib.SQL.Truth.noSuchLemma99", "x")'},
            )
        with self.assertRaises(FileNotFoundError):
            pg.validate_repo_links(
                REPO,
                {
                    "bad.js": (
                        'apiLink("CslibFrontier/Languages/SQL/Truth", "Cslib.SQL.Truth", "Truth");'
                        'guideLink("Nonexistent-Chapter/", "Bad")'
                    )
                },
            )

    def test_viz_theme_sync_and_no_external_dependencies(self) -> None:
        shell_js = (pg.ASSETS / "playground.js").read_text(encoding="utf-8")
        self.assertIn('localStorage.getItem("viz-theme")', shell_js)
        self.assertIn('localStorage.setItem("viz-theme"', shell_js)
        self.assertIn('localStorage.setItem("theme"', shell_js)
        self.assertIn('new Event("themechange")', shell_js)

        # Ensure no CDN/external stylesheet or script URLs appear anywhere in CSS/JS assets.
        for name in pg.ASSET_FILES:
            text = (pg.ASSETS / name).read_text(encoding="utf-8")
            urls = re.findall(r"https?://[^\s\"'`<>)]+", text)
            for url in urls:
                self.assertTrue(
                    url.startswith("https://live.lean-lang.org/")
                    or url.startswith("https://www.cslib.io/cslib-frontier/")
                    or url.startswith("https://github.com/cslib-community/cslib-frontier"),
                    f"Unexpected external URL in {name}: {url}",
                )

    def test_cli_entrypoint(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            rc = pg.main(["--output", str(out), "--repo", str(REPO)])
            self.assertEqual(rc, 0)
            self.assertTrue((out / "index.html").is_file())
            self.assertTrue((out / "search-index.json").is_file())

    def test_node_engines_when_available(self) -> None:
        node = shutil.which("node")
        if node is None:
            self.skipTest("node is not on PATH")
        for name in pg.ASSET_FILES:
            if name.endswith(".js"):
                subprocess.run([node, "--check", str(pg.ASSETS / name)], check=True)
        subprocess.run([node, "--check", str(HERE / "test_engines.cjs")], check=True)
        subprocess.run([node, str(HERE / "test_engines.cjs")], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    unittest.main()
