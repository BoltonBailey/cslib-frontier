#!/usr/bin/env python3
# Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Christian Reitwiessner
"""Check a packed API page in headless Chromium.

`check_docs.pack_api_pages` moves a module page's declarations into a compressed payload that
`docbuild/api-content.js` expands in the browser. These tests build such a page with the real
compaction and packing code and stub doc-gen4 scripts, serve it over HTTP, and check that the
declarations, the rebuilt sidebar, fragment links and scroll restoration work. They are skipped
when Playwright is not installed.
"""

from __future__ import annotations

import contextlib
import functools
import http.server
import importlib.util
import io
import sys
import tempfile
import threading
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_docs  # noqa: E402

ROOT = "./../../"
# Layout can settle by a few pixels after a restore, depending on the fonts. A lost position is
# off by hundreds of pixels.
POSITION_TOLERANCE = 40
DECLARATIONS = [f"My.thm{i}" for i in range(40)]
# doc-gen4 calls these after the page is parsed; record what they find.
JUMP_SRC = (
    'document.addEventListener("DOMContentLoaded", () => {\n'
    '  window.jumpSrcSaw = document.querySelectorAll("main .decl").length;\n'
    "});\n"
)
INSTANCES = 'window.instancesSaw = document.querySelectorAll("main .decl").length;\n'


def declaration(name: str) -> str:
    link = f'<a class="break_within" href="{ROOT}CslibFrontier/A/Mod.html#{name}">'
    return (
        f'<div class="decl" id="{name}"><div class="theorem">'
        '<div class="gh_link"><a href="https://github.com/x/y/blob/abc/CslibFrontier/A/Mod.lean#L1-L9">'
        'source</a></div>'
        f'<div class="decl_header"><span class="decl_kind">theorem</span> <span class="decl_name"> '
        f'{link}<span class="name">{name}</span></a> </span>'
        '<span class="decl_args"> :</span><div class="decl_type">True</div></div>'
        f'<p>{"A statement about the formalization. " * 40}</p></div></div>'
    )


def build_site(docs: Path) -> Path:
    nav_items = "".join(
        f'<div class="nav_link"><a class="break_within" href="{ROOT}CslibFrontier/A/Mod.html#{name}">'
        f'<span class="name">{name}</span></a></div>'
        for name in DECLARATIONS
    )
    nav = (
        '<nav class="internal_nav"><p><a href="#top">return to top</a></p>'
        '<p class="gh_nav_link"><a href="https://github.com/x/y/blob/abc/CslibFrontier/A/Mod.lean">'
        f"source</a></p>{nav_items}</nav>"
    )
    body = '<div class="mod_doc"><p>Module introduction.</p></div>' + "".join(
        map(declaration, DECLARATIONS)
    )
    page = docs / "CslibFrontier/A/Mod.html"
    page.parent.mkdir(parents=True)
    page.write_text(
        '<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8"><title>Mod</title>'
        f'<link rel="stylesheet" href="{ROOT}style.css">'
        f'<script type="module" src="{ROOT}jump-src.js"></script>'
        f'<script type="module" src="{ROOT}instances.js"></script></head>'
        f"<body>{nav}<main>{body}</main></body></html>",
        encoding="utf-8",
    )
    (docs / "Other.html").write_text("<!DOCTYPE html><title>Other</title><p>Other page</p>")
    # As in doc-gen4's style sheet, the sidebar is a fixed column beside the declarations.
    (docs / "style.css").write_text(
        ".internal_nav{position:fixed;top:0;left:0;width:200px;height:100vh;overflow:auto}"
        "main{margin-left:220px}"
    )
    (docs / "jump-src.js").write_text(JUMP_SRC)
    (docs / "instances.js").write_text(INSTANCES)
    with contextlib.redirect_stdout(io.StringIO()):
        check_docs.compact_docgen_site(docs)
        check_docs.pack_api_pages(docs)
    return page


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format, *args):  # noqa: A002
        pass


@unittest.skipUnless(
    importlib.util.find_spec("playwright"), "Playwright is not installed"
)
class PackedApiPageBrowserTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from playwright.sync_api import sync_playwright

        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        docs = Path(temporary.name)
        page = build_site(docs)
        assert check_docs.PACKED_API_MAIN_START in page.read_text(), "the fixture was not packed"

        handler = functools.partial(QuietHandler, directory=str(docs))
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        cls.base = f"http://127.0.0.1:{server.server_address[1]}/"

        playwright = sync_playwright().start()
        cls.addClassCleanup(playwright.stop)
        cls.browser = playwright.chromium.launch()
        cls.addClassCleanup(cls.browser.close)

    def setUp(self):
        context = self.browser.new_context(viewport={"width": 800, "height": 600})
        self.addCleanup(context.close)
        self.page = context.new_page()
        self.errors = []
        self.page.on("pageerror", lambda error: self.errors.append(str(error)))
        self.url = self.base + "CslibFrontier/A/Mod.html"

    def open(self, url):
        self.page.goto(url)
        self.page.wait_for_function("document.querySelectorAll('main .decl').length > 0")
        # The scripts that wait for the declarations run in the same task as the insertion.
        self.page.wait_for_function("window.jumpSrcSaw !== undefined")

    def scroll_to(self, y):
        self.page.evaluate(f"scrollTo(0, {y})")
        # The page records the position once the reader stops scrolling.
        self.page.wait_for_timeout(400)

    def scroll_y(self):
        return self.page.evaluate("scrollY")

    def test_declarations_sidebar_and_scripts(self):
        self.open(self.url)
        self.assertEqual(self.page.locator("main .decl").count(), len(DECLARATIONS))
        self.assertEqual(self.page.locator(".internal_nav .nl a").count(), len(DECLARATIONS))
        self.assertEqual(self.page.locator("#docgen-packed-main").count(), 0)
        self.assertEqual(self.page.evaluate("window.jumpSrcSaw"), len(DECLARATIONS))
        self.assertEqual(self.page.evaluate("window.instancesSaw"), len(DECLARATIONS))
        self.assertEqual(self.errors, [])

    def test_fragment_scrolls_to_its_declaration(self):
        self.open(self.url + "#My.thm30")
        top = self.page.evaluate("document.getElementById('My.thm30').getBoundingClientRect().top")
        self.assertGreater(self.scroll_y(), 0)
        self.assertLess(abs(top), 2)

    def test_reload_and_back_restore_the_scroll_position(self):
        self.open(self.url)
        self.scroll_to(3000)
        self.page.reload()
        self.page.wait_for_function("window.jumpSrcSaw !== undefined")
        self.assertAlmostEqual(self.scroll_y(), 3000, delta=POSITION_TOLERANCE)

        self.scroll_to(2000)
        self.page.goto(self.base + "Other.html")
        self.page.go_back()
        self.page.wait_for_function("window.jumpSrcSaw !== undefined")
        self.assertAlmostEqual(self.scroll_y(), 2000, delta=POSITION_TOLERANCE)

    def test_reload_right_after_scrolling_keeps_the_latest_position(self):
        self.open(self.url)
        self.scroll_to(2500)
        # Reload before the page records the new position while scrolling.
        self.page.evaluate("scrollTo(0, 3500)")
        self.page.reload()
        self.page.wait_for_function("window.jumpSrcSaw !== undefined")
        self.assertAlmostEqual(self.scroll_y(), 3500, delta=POSITION_TOLERANCE)

    def test_reload_with_a_fragment_keeps_the_reader_position(self):
        self.open(self.url + "#My.thm5")
        self.scroll_to(4000)
        self.page.reload()
        self.page.wait_for_function("window.jumpSrcSaw !== undefined")
        self.assertAlmostEqual(self.scroll_y(), 4000, delta=POSITION_TOLERANCE)


if __name__ == "__main__":
    unittest.main()
