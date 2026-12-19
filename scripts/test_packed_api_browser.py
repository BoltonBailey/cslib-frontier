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
import json
import sys
import tempfile
import threading
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_docs  # noqa: E402
import site_shell  # noqa: E402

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
    (docs / "site-cite.js").write_text(site_shell.SITE_CITE_JS, encoding="utf-8")
    (docs / "site-meta.json").write_text(
        json.dumps({
            "title": "cslib-frontier",
            "author": "The cslib-frontier contributors",
            "siteUrl": check_docs.API_DOCS_URL,
            "repoUrl": site_shell.DEFAULT_REPO_URL,
            "sha": "0123456789abcdef0123456789abcdef01234567",
            "buildDate": "2026-12-19",
        }),
        encoding="utf-8",
    )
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

    def test_page_and_declaration_citation_on_packed_page(self):
        self.open(self.url)
        self.assertEqual(self.page.locator(".internal_nav [data-csf-open-cite]").count(), 1)
        self.assertEqual(self.page.locator(".decl[id] [data-csf-cite-decl]").count(), len(DECLARATIONS))

        # 1. Page citation works on a packed module page and loads site-cite.js + site-meta.json.
        self.page.locator(".internal_nav [data-csf-open-cite]").click()
        self.page.wait_for_function(
            'document.querySelector(".csf-cite-code")?.textContent?.includes("Commit 0123456789ab")'
        )
        page_bib = self.page.locator(".csf-cite-code").text_content() or ""
        self.assertIn(f"url          = {{{check_docs.API_DOCS_URL}CslibFrontier/A/Mod.html}}", page_bib)
        self.assertIn("source: \\url{https://github.com/x/y/blob/abc/CslibFrontier/A/Mod.lean}", page_bib)
        self.page.locator(".csf-cite-close").click()

        # 2. Per-declaration citation uses the hydrated source anchor after declarations load.
        self.page.locator('[data-csf-cite-decl="My.thm12"]').click()
        self.page.locator(".csf-cite-backdrop").wait_for(state="visible")
        decl_bib = self.page.locator(".csf-cite-code").text_content() or ""
        self.assertIn(
            f"url          = {{{check_docs.API_DOCS_URL}CslibFrontier/A/Mod.html#My.thm12}}",
            decl_bib,
        )
        self.assertIn(
            "source: \\url{https://github.com/x/y/blob/abc/CslibFrontier/A/Mod.lean#L1-L9}",
            decl_bib,
        )
        self.page.locator(".csf-cite-close").click()

        # 3. Navigating via a hydrated sidebar declaration anchor lets page cite target that declaration.
        self.page.locator('.internal_nav .nl a[href="#My.thm30"]').click()
        self.page.wait_for_function('location.hash === "#My.thm30"')
        self.page.locator(".internal_nav [data-csf-open-cite]").click()
        self.page.locator(".csf-cite-backdrop").wait_for(state="visible")
        nav_bib = self.page.locator(".csf-cite-code").text_content() or ""
        self.assertIn(
            f"url          = {{{check_docs.API_DOCS_URL}CslibFrontier/A/Mod.html#My.thm30}}",
            nav_bib,
        )
        self.assertIn(
            "source: \\url{https://github.com/x/y/blob/abc/CslibFrontier/A/Mod.lean#L1-L9}",
            nav_bib,
        )
        self.page.locator(".csf-cite-close").click()
        self.assertEqual(self.errors, [])

    def test_bibtex_escaping_and_citekey_distinctness(self):
        self.open(self.url)
        self.page.locator(".internal_nav [data-csf-open-cite]").click()
        self.page.wait_for_function("Boolean(window.__csfCite)")
        self.page.locator(".csf-cite-close").click()

        escaped = self.page.evaluate(
            """() => {
              const e = window.__csfCite.escapeBibTeX;
              return {
                fourierL: e("fourierCoeff\\u2097"),
                innerL: e("inner\\u2097_nondegenerate"),
                sigmaKP: e("\\u03a3\\u2096\\u1d56"),
                blocks22: e("permanent_toBlocks\\u2082\\u2082_rootedMul"),
                blk12: e("blk\\u2081\\u2082"),
                sup12: e("x\\u00b9\\u00b2"),
                altSubSupSub: e("x\\u2081\\u00b9\\u2082"),
                vpBar: e("VP\\u0304"),
                existsR: e("\\u2203\\u211d"),
              };
            }"""
        )
        self.assertEqual(escaped["fourierL"], "fourierCoeff$_l$")
        self.assertEqual(escaped["innerL"], r"inner$_l$\_nondegenerate")
        self.assertEqual(escaped["sigmaKP"], r"$\Sigma_k^p$")
        self.assertEqual(escaped["blocks22"], r"permanent\_toBlocks$_{22}$\_rootedMul")
        self.assertEqual(escaped["blk12"], "blk$_{12}$")
        self.assertEqual(escaped["sup12"], "x$^{12}$")
        self.assertEqual(escaped["altSubSupSub"], "x$_1^1{}_2$")
        self.assertEqual(escaped["vpBar"], r"V\={P}")
        self.assertEqual(escaped["existsR"], r"$\exists \mathbb{R}$")

        key_groups = self.page.evaluate(
            """() => {
              const k = (s) => window.__csfCite.makeKey("cslib_frontier", s);
              return {
                ph: [k("class_\\u03a3\\u2082\\u1d56"), k("class_\\u03a0\\u2082\\u1d56"), k("class_\\u0394\\u2082\\u1d56")],
                parity: [k("class_P"), k("class_\\u2295P")],
                vp: [k("class_VP"), k("class_VP\\u0304")],
                so: [k("class_SO"), k("class_SO\\u2203")],
                analytical: [k("class_\\u03a3\\u2082\\u00b9"), k("class_\\u03a0\\u2082\\u00b9")],
                relPH: k("class_\\u03a3\\u2082\\u1d56_vs_\\u03a0\\u2082\\u1d56"),
                relParity: k("class_P_vs_\\u2295P"),
              };
            }"""
        )
        for group_name in ("ph", "parity", "vp", "so", "analytical"):
            keys = key_groups[group_name]
            self.assertEqual(len(set(keys)), len(keys), (group_name, keys))
        self.assertEqual(key_groups["relPH"], "cslib_frontier_class_sigma_2p_vs_pi_2p")
        self.assertEqual(key_groups["relParity"], "cslib_frontier_class_p_vs_parity_p")
        self.assertEqual(self.errors, [])


if __name__ == "__main__":
    unittest.main()
