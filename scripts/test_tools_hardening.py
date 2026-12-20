# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Adversarial unit tests for tools/{maps,viz,stats} and .github/actions/install-lean hardening."""

from __future__ import annotations

import contextlib
import datetime as dt
import gc
import hashlib
import http.client
import importlib.util
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import types
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

REPO = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO / "tools"
MAPS_DIR = TOOLS_DIR / "maps"
VIZ_DIR = TOOLS_DIR / "viz"
STATS_DIR = TOOLS_DIR / "stats"
PLAYGROUND_DIR = TOOLS_DIR / "playground"
INSTALL_LEAN_DIR = REPO / ".github" / "actions" / "install-lean"

# Load pure-stdlib modules from tools/, tools/maps, tools/viz, and tools/stats cleanly.
for _d in (str(REPO / "scripts"), str(TOOLS_DIR), str(MAPS_DIR), str(VIZ_DIR)):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import _md_links  # noqa: E402
import agent_activity  # noqa: E402
import algorithms as maps_algorithms  # noqa: E402
import audits as viz_audits  # noqa: E402
import bib_loader  # noqa: E402
import blueprints as maps_blueprints  # noqa: E402
import common as maps_common  # noqa: E402
import crypto as maps_crypto  # noqa: E402
import github_prs  # noqa: E402
import history as viz_history  # noqa: E402
import lean_census  # noqa: E402
import reductions as maps_reductions  # noqa: E402
import repo_meta  # noqa: E402


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


stats_build = _load_module("stats_build", STATS_DIR / "build.py")
playground_build = _load_module("playground_build", PLAYGROUND_DIR / "build.py")
check_site_browser = _load_module("check_site_browser_test", REPO / "scripts" / "check_site_browser.py")


def _measure_ms(fn, arg, repeats: int = 3) -> float:
    gc.collect()
    best = float("inf")
    for _ in range(repeats):
        t0 = time.process_time()
        fn(arg)
        dt_ms = (time.process_time() - t0) * 1000.0
        if dt_ms < best:
            best = dt_ms
    return best


# Generous CI-safe ceiling (fixed scanners run in <5 ms at 16K; old O(n^2) took 150-6000 ms).
MAX_16K_MS = 150.0


class MapsHardeningTests(unittest.TestCase):
    def test_reductions_thm_headers_linear_and_accurate(self):
        src = (
            "@[simp]\n"
            "public theorem ThreeSAT_npComplete : NPComplete enc ThreeSAT := by\n"
            "  trivial\n"
            "@[inline] noncomputable def helper (x : Nat) : Nat where\n"
            "  foo := x\n"
        )
        got = list(maps_reductions._iter_thm_headers(src))
        self.assertEqual([(g[3], g[4]) for g in got], [("theorem", "ThreeSAT_npComplete"), ("def", "helper")])
        self.assertIn("NPComplete enc ThreeSAT", got[0][6])

        for payload_fn in (
            lambda n: "@[a]\n" * (n // 5),
            lambda n: "theorem f : " * (n // 12),
        ):
            t16 = _measure_ms(lambda s: list(maps_reductions._iter_thm_headers(s)), payload_fn(16384))
            self.assertLess(t16, MAX_16K_MS)

    def test_common_bibtex_parser_nested_braces_quotes_and_redos(self):
        bib = r'''
@comment{ignored}
@article{EscQuote2026,
  author = "Doe, Jane and Smith, John",
  title = "Ends with escaped backslash \\",
  year = "2026",
  note = "Has \"inner\" quote and trailing \\",
  url = "https://example.org/p",
}
@misc{Nested2025,
  author = {Alice {Van Der} Berg},
  title = {HMAC-SHA-224, {HMAC-SHA-256}, and {SHA-512}},
  year = 2025,
}
'''
        parsed = maps_common.parse_bibliography_text(bib)
        self.assertNotIn("ignored", parsed)
        self.assertEqual(parsed["EscQuote2026"]["year"], "2026")
        self.assertEqual(parsed["EscQuote2026"]["title"], r"Ends with escaped backslash \\")
        self.assertEqual(parsed["EscQuote2026"]["note"], r'Has \"inner\" quote and trailing \\')
        self.assertEqual(parsed["EscQuote2026"]["url"], "https://example.org/p")
        self.assertEqual(parsed["Nested2025"]["title"], "HMAC-SHA-224, HMAC-SHA-256, and SHA-512")
        self.assertEqual(parsed["Nested2025"]["year"], "2025")

        # Unclosed quotes/braces terminate cleanly.
        self.assertEqual(bib_loader.parse_bib_fields('title = "unclosed'), {"title": "unclosed"})
        self.assertEqual(bib_loader.parse_bib_fields('title = "trailing\\'), {"title": "trailing\\"})
        self.assertEqual(bib_loader.parse_bib_fields("title = {unclosed {nested"), {"title": "unclosed {nested"})

        # Adversarial ReDoS payloads stay linear and fast.
        self.assertLess(_measure_ms(maps_common.parse_bibliography_text, "@misc{k,\n" * 2000), MAX_16K_MS)
        self.assertLess(_measure_ms(bib_loader.parse_bib_fields, "  a = {x\n" * 2000), MAX_16K_MS)
        self.assertLess(_measure_ms(lambda s: list(maps_common._DECL_LINE_RE.finditer(s)), "@[a]\n" * 3500), MAX_16K_MS)
        self.assertLess(_measure_ms(lambda s: maps_common.extract_citations(s, {}), "[A" + "1" * 16384 + "!"), MAX_16K_MS)
        self.assertLess(_measure_ms(maps_common.parse_module_header, "/-!\n" * 4096), MAX_16K_MS)

    def test_common_citations_and_md_links(self):
        self.assertEqual(
            maps_common.extract_citations("See [AroraBarak09] and [Key:2026a] and [bad99].", {}),
            ["AroraBarak09", "Key:2026a"],
        )
        self.assertEqual(
            maps_common.strip_md_links("See [Foo](https://a) and [Bar](b) and [unclosed"),
            "See Foo and Bar and [unclosed",
        )
        self.assertLess(_measure_ms(maps_common.strip_md_links, "[a" * 8192), MAX_16K_MS)
        self.assertLess(_measure_ms(maps_common.strip_md_links, "[a](" * 4096), MAX_16K_MS)

    def test_common_line_index_namespaces_linear_and_accurate(self):
        src = (
            "namespace Cslib.Crypto\n"
            "section Outer\n"
            "noncomputable section\n"
            "namespace Sub\n"
            "def inside := 1\n"
            "end Sub\n"
            "def mid := 2\n"
            "end\n"
            "end Outer\n"
            "def top := 3\n"
            "end Cslib.Crypto\n"
            "def root := 4\n"
        )
        lidx = maps_common.LineIndex(src, track_namespaces=True)
        self.assertEqual(lidx.namespace_at(src.index("def inside")), "Cslib.Crypto.Sub")
        self.assertEqual(lidx.namespace_at(src.index("def mid")), "Cslib.Crypto")
        self.assertEqual(lidx.namespace_at(src.index("def top")), "Cslib.Crypto")
        self.assertEqual(lidx.namespace_at(src.index("def root")), "")

        # Repeated deeply nested namespaces and `noncomputable section` lines stay O(n).
        self.assertLess(
            _measure_ms(lambda s: maps_common.LineIndex(s, track_namespaces=True), "namespace A\n" * 1600),
            MAX_16K_MS,
        )
        self.assertLess(
            _measure_ms(lambda s: maps_common.LineIndex(s, track_namespaces=True), "noncomputable section\n" * 1000),
            MAX_16K_MS,
        )
        dotted_end = ("namespace A\n" * 1000) + "end " + ".".join(["A"] * 1000) + "\ndef after := 0\n"
        self.assertLess(
            _measure_ms(lambda s: maps_common.LineIndex(s, track_namespaces=True), dotted_end),
            MAX_16K_MS,
        )
        self.assertEqual(
            maps_common.LineIndex(dotted_end, track_namespaces=True).namespace_at(dotted_end.index("def after")),
            "",
        )

    def test_blueprints_lean_links_accuracy_and_linear_time(self):
        note = (
            "Proved in [`Foo.lean`](../CslibFrontier/Crypto/Foo.lean#L10) and "
            "[test](../CslibFrontierTests/Crypto/FooTest.lean); ignore [other](https://x) "
            "and [bad](../CslibFrontier/.lean)."
        )
        self.assertEqual(
            maps_blueprints._find_lean_links(note),
            [
                ("`Foo.lean`", "CslibFrontier/Crypto/Foo.lean"),
                ("test", "CslibFrontierTests/Crypto/FooTest.lean"),
            ],
        )
        self.assertLess(_measure_ms(maps_blueprints._find_lean_links, "[a" * 8192), MAX_16K_MS)
        self.assertLess(
            _measure_ms(maps_blueprints._find_lean_links, "[a](../CslibFrontier/" * 800 + ")"),
            MAX_16K_MS,
        )

    def test_crypto_scanners_linear_time(self):
        src = "@[simp] public theorem Foo_indCPA (h : DDH) : INDCPA := by\n  trivial\n"
        thms = maps_crypto._iter_crypto_theorems(src)
        self.assertEqual(len(thms), 1)
        self.assertEqual(thms[0][2], "Foo_indCPA")
        self.assertIn("DDH", thms[0][3])
        self.assertLess(_measure_ms(maps_crypto._strip_md, "[a" * 8192), MAX_16K_MS)
        self.assertLess(_measure_ms(maps_crypto._iter_crypto_theorems, "theorem f : a\n" * 1200), MAX_16K_MS)
        self.assertLess(_measure_ms(maps_crypto._iter_crypto_theorems, "@[a]\n" * 3500), MAX_16K_MS)

    def test_algorithms_pub_thm_scanner_linear_time_and_classification(self):
        src = (
            "/-!\nThe\ntheorem is about docstrings.\n-/\n"
            "@[simp [a, b[0]]] public theorem real_thm : True := trivial\n"
            "@[simp [«a[b»], «c]d», «e\"f», «g/-h»] public theorem guil_thm : True := trivial\n"
            "private theorem hidden_thm : True := trivial\n"
        )
        self.assertEqual(list(maps_algorithms._iter_public_theorems(src)), [("real_thm", 5), ("guil_thm", 6)])
        self.assertEqual(
            maps_algorithms._classify_model("DataStructure/CountMin", "Computability.WordRAM"),
            "Streaming Sketch",
        )
        self.assertEqual(
            maps_algorithms._classify_model("DataStructure/FusionTree/WordRAM", ""),
            "Certified Word RAM",
        )
        self.assertEqual(maps_algorithms.CLI_TOOLS["Languages/SQL"]["exe"], "sql_eval")
        for payload in (
            "@[a]\n" * 3500,
            "@[a [b]]\n" * 2000,
            "@[" * 8192,
            "@[«a]\n" * 3000,
            "/- " * 5500,
            "theorem f : " * 1400,
        ):
            self.assertLess(
                _measure_ms(lambda s: list(maps_algorithms._iter_public_theorems(s)), payload),
                MAX_16K_MS,
            )


class VizParsersHardeningTests(unittest.TestCase):
    def test_audits_md_link_and_routine_inline_hardening(self):
        self.assertEqual(viz_audits._strip_md_links("a [b](c) d [e"), "a b d [e")
        self.assertEqual(viz_audits._strip_trailing_list_sep("foo; "), "foo")
        self.assertEqual(viz_audits._strip_trailing_list_sep("foo and"), "foo")
        self.assertEqual(viz_audits._strip_trailing_list_sep("band"), "band")
        self.assertEqual(
            viz_audits._strip_trailing_routine_boilerplate("Drill work. Also routine:"),
            "Drill work",
        )
        self.assertEqual(
            viz_audits._strip_trailing_routine_boilerplate("Drill. Open research prompts (ch 4):"),
            "Drill",
        )
        rows = viz_audits._parse_routine_inline(
            "book", "§1(a), §2(b) (basic drill; see Theorem 2.1). Also routine:", 2, 10, "results/b.md"
        )
        self.assertEqual([r.id for r in rows], ["Ex. 2 §1(a)", "Ex. 2 §2(b)"])
        self.assertEqual(rows[0].rationale, "basic drill; see Theorem 2.1")
        ch_rows = viz_audits._parse_routine_inline(
            "book", "2.1(1), 2.2(a) (chapter drill)", 2, 11, "results/b.md"
        )
        self.assertEqual([r.id for r in ch_rows], ["Ex. 2.1(1)", "Ex. 2.2(a)"])

        self.assertLess(_measure_ms(viz_audits._strip_md_links, "[a" * 8192), MAX_16K_MS)
        self.assertLess(
            _measure_ms(lambda s: viz_audits._parse_routine_inline("b", s, 1, 1, "x"), "§1 a" + " " * 16384 + "x"),
            MAX_16K_MS,
        )
        self.assertLess(
            _measure_ms(lambda s: viz_audits._parse_routine_inline("b", s, 1, 1, "x"), "§1(" * 4096),
            MAX_16K_MS,
        )
        self.assertLess(
            _measure_ms(lambda s: viz_audits._parse_routine_inline("b", s, 1, 1, "x"), "1.1(" * 4096),
            MAX_16K_MS,
        )
        self.assertLess(
            _measure_ms(viz_audits._strip_trailing_routine_boilerplate, "Open research prompts" + " " * 16384 + "::"),
            MAX_16K_MS,
        )

    def test_repo_meta_bib_backslash_parity_and_linear_scanners(self):
        body = (
            'title = "Ends with escaped backslash \\\\",\n'
            'year = "2026",\n'
            'note = "Quote \\"inside\\" and backslash \\\\",\n'
            'author = "Triple \\\\\\" still inside",\n'
        )
        parsed = bib_loader.parse_bib_fields(body)
        self.assertEqual(parsed["title"], r"Ends with escaped backslash \\")
        self.assertEqual(parsed["year"], "2026")
        self.assertEqual(parsed["note"], r'Quote \"inside\" and backslash \\')
        self.assertEqual(parsed["author"], r'Triple \\\" still inside')

        self.assertEqual(
            repo_meta._split_bibtex_authors("{National Institute of Standards and Technology} and Alice Smith"),
            ["{National Institute of Standards and Technology}", "Alice Smith"],
        )
        self.assertEqual(repo_meta._strip_md_links("see [a](b) and [c](d e)"), "see a and [c](d e)")
        self.assertEqual(repo_meta._search_md_link("x [bad](a b) [ok](../CslibFrontierTests/T.lean)"), ("ok", "../CslibFrontierTests/T.lean"))
        self.assertEqual(repo_meta._find_bracket_keys("[BonehShoup2023] [NoDigits]"), ["BonehShoup2023"])

        self.assertLess(_measure_ms(repo_meta._split_bibtex_authors, "a" + " " * 16384 + "b"), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta._split_bibtex_authors, "a " * 8192), MAX_16K_MS)
        self.assertLess(_measure_ms(bib_loader.parse_bib_fields, "a = {b},\n" * 2000), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta._strip_md_links, "[a" * 8192), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta._strip_md_links, "[a](x" * 3200 + " )"), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta._find_bracket_keys, "[A" + "1" * 16384 + "!"), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta.clean_tex, r"\url{" * 3200), MAX_16K_MS)
        self.assertLess(_measure_ms(repo_meta.registry.mask_comments_and_strings, "/-" * 4000 + "-/" * 4000), MAX_16K_MS)
        self.assertLess(
            _measure_ms(lambda s: repo_meta._extract_signature_at([s], 0), "x" * 16384 + " theorem f : True := trivial"),
            MAX_16K_MS,
        )


class GraphQLAndHttpHardeningTests(unittest.TestCase):
    def test_github_prs_pagination_guards_missing_and_repeated_cursors(self):
        for bad_pages in (
            [{"repository": {"pullRequests": {"pageInfo": {"hasNextPage": True, "endCursor": None}, "nodes": []}}}],
            [{"repository": {"pullRequests": {"pageInfo": {"hasNextPage": True, "endCursor": ""}, "nodes": []}}}],
            [
                {"repository": {"pullRequests": {"pageInfo": {"hasNextPage": True, "endCursor": "c1"}, "nodes": []}}},
                {"repository": {"pullRequests": {"pageInfo": {"hasNextPage": True, "endCursor": "c1"}, "nodes": []}}},
            ],
        ):
            with self.subTest(bad_pages=bad_pages), \
                 mock.patch.object(github_prs, "graphql", side_effect=bad_pages):
                with self.assertRaisesRegex(RuntimeError, "endCursor"):
                    list(github_prs._pages(github_prs.QUERY, "o/r", "tok"))

    def test_github_prs_update_handles_none_nodes_without_typeerror_or_early_stop(self):
        pr = lambda n, c, u: {"number": n, "createdAt": c, "updatedAt": u}
        previous = [pr(1, "2026-11-01T00:00:00Z", "2026-11-02T00:00:00Z")]
        pages = [
            # Page 1 has a None node alongside a fresh PR — must not break early before page 2!
            [pr(3, "2026-11-03T00:00:00Z", "2026-11-03T01:00:00Z"), None],
            [
                pr(2, "2026-11-02T00:00:00Z", "2026-11-02T00:10:00Z"),
                pr(0, "2026-10-01T00:00:00Z", "2026-10-01T00:00:00Z"),
            ],
        ]
        with mock.patch.object(github_prs, "_pages", return_value=iter(pages)):
            out = github_prs.update(previous, tok="secret")
        self.assertEqual([p["number"] for p in out], [1, 2, 3])

    def test_github_prs_load_previous_retries_transient_and_returns_empty_on_404(self):
        err404 = urllib.error.HTTPError("https://example.invalid/prs.json", 404, "Not Found", {}, None)
        with mock.patch.object(github_prs.urllib.request, "urlopen", side_effect=err404) as opener, \
             mock.patch.object(github_prs.time, "sleep") as sleeper:
            self.assertEqual(github_prs.load_previous("https://example.invalid/prs.json"), [])
        self.assertTrue(err404.closed)
        self.assertEqual(opener.call_count, 1)
        sleeper.assert_not_called()

        class FakeResp(io.BytesIO):
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False

        err503 = urllib.error.HTTPError("https://example.invalid/prs.json", 503, "Unavailable", {}, None)
        with mock.patch.object(
            github_prs.urllib.request,
            "urlopen",
            side_effect=[err503, http.client.RemoteDisconnected("drop"), FakeResp(b'[{"number": 7}]')],
        ) as opener, mock.patch.object(github_prs.time, "sleep") as sleeper, \
             contextlib.redirect_stderr(io.StringIO()):
            out = github_prs.load_previous("https://example.invalid/prs.json")
        self.assertEqual(out, [{"number": 7}])
        self.assertTrue(err503.closed)
        self.assertEqual(opener.call_count, 3)
        self.assertEqual(sleeper.call_count, 2)

        # Persistent failure raises after bounded attempts (6); HTTP 401 fails fast without retrying.
        with mock.patch.object(
            github_prs.urllib.request, "urlopen", side_effect=urllib.error.URLError("down")
        ) as opener, mock.patch.object(github_prs.time, "sleep") as sleeper, \
             contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(urllib.error.URLError):
                github_prs.load_previous("https://example.invalid/prs.json")
        self.assertEqual(opener.call_count, 6)
        self.assertEqual(sleeper.call_count, 5)

        err401 = urllib.error.HTTPError("https://example.invalid/prs.json", 401, "Unauthorized", {}, None)
        self.addCleanup(err401.close)
        with mock.patch.object(github_prs.urllib.request, "urlopen", side_effect=err401) as opener, \
             mock.patch.object(github_prs.time, "sleep") as sleeper:
            with self.assertRaises(urllib.error.HTTPError):
                github_prs.load_previous("https://example.invalid/prs.json")
        self.assertFalse(err401.closed)
        self.assertEqual(opener.call_count, 1)
        sleeper.assert_not_called()

    def test_agent_activity_reviews_handles_none_pr_and_cursor_loops(self):
        # Null pullRequest node (e.g. deleted/transferred PR) is skipped without TypeError.
        good_review = {"submittedAt": "2026-11-28T00:00:00Z", "url": "u"}
        page_with_null = {
            "repository": {
                "p0": None,
                "p1": {"reviews": None},
                "p2": {"reviews": {"pageInfo": {"hasPreviousPage": False, "startCursor": None}, "nodes": [None, good_review]}},
            }
        }
        with mock.patch.object(agent_activity.github_prs, "graphql", return_value=page_with_null):
            self.assertEqual(list(agent_activity._reviews("o/r", [1, 2, 3], "tok")), [good_review])

        # Missing or repeated startCursor with hasPreviousPage=True raises RuntimeError.
        for bad_pages in (
            [{"repository": {"p0": {"reviews": {"pageInfo": {"hasPreviousPage": True, "startCursor": None}, "nodes": []}}}}],
            [
                {"repository": {"p0": {"reviews": {"pageInfo": {"hasPreviousPage": True, "startCursor": "c1"}, "nodes": []}}}},
                {"repository": {"p0": {"reviews": {"pageInfo": {"hasPreviousPage": True, "startCursor": "c1"}, "nodes": []}}}},
            ],
        ):
            with self.subTest(bad_pages=bad_pages), \
                 mock.patch.object(agent_activity.github_prs, "graphql", side_effect=bad_pages):
                with self.assertRaisesRegex(RuntimeError, "startCursor"):
                    list(agent_activity._reviews("o/r", [1], "tok"))

        # Cyclic REST Link header pagination raises RuntimeError instead of looping forever.
        loop_url = "https://api.github.com/repos/o/r/issues?page=1"
        with mock.patch.object(
            agent_activity.github_prs,
            "retry",
            return_value=([], f'<{loop_url}>; rel="next"'),
        ):
            with self.assertRaisesRegex(RuntimeError, "repeated"):
                list(agent_activity._records(loop_url, "tok"))


class HistoryCensusAndStatsHardeningTests(unittest.TestCase):
    def test_history_scan_blob_ignores_comment_imports_and_reads_past_20kb(self):
        big_padding = b"-- " + (b"x" * 90 + b"\n") * 260  # > 24 KB of comments
        src = (
            b"/-!\n"
            b"import Fake.InModuleDoc\n"
            b"/- nested\nimport Fake.InNestedDoc\n-/\n"
            b"-/\n"
            b"-- import Fake.InLineComment\n"
            b"/- open\n"
            b"import Fake.BeforeClose -/ def x := 1\n"
            + big_padding
            + b"public import CslibFrontier.Real.After20KB -- trailing\n"
        )
        self.assertGreater(len(src), 20_000)
        info = viz_history.scan_blob(src)
        self.assertEqual(info.imports, ("CslibFrontier.Real.After20KB",))

        # `--/` inside a block comment closes the block comment (never eaten as a `--` line comment).
        self.assertEqual(viz_history.scan_blob(b"/- comment --/ def x := 1\n").code, 1)
        self.assertEqual(viz_history.scan_blob(b"/- /- nested -/ still comment -/ def y := 2\n").code, 1)

        # Inline / nested block-comment dense lines and repeated modifiers stay O(n).
        for payload in (
            b"/- " * 5500,
            b"/- x -/ " * 2048,
            b"/- " * 3200 + b"-/" * 3200,
            b"private\n" * 6000,
            b"public " * 4096,
        ):
            self.assertLess(_measure_ms(viz_history.scan_blob, payload), MAX_16K_MS)

        # Module-system `public`/`meta`/`local` declarations are counted accurately.
        mod_src = (
            b"public theorem t1 : True := trivial\n"
            b"@[simp]\npublic noncomputable def d1 : Nat := 0\n"
            b"public meta def d2 : Nat := 1\n"
            b"local instance : Inhabited Nat := \xe2\x9f\xa80\xe2\x9f\xa9\n"
        )
        self.assertEqual(
            viz_history.scan_blob(mod_src).decls,
            {"theorem": 1, "def": 2, "instance": 1},
        )

    def test_history_blob_cache_missing_sha_and_atomic_save(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            repo = root / "repo"
            repo.mkdir()
            subprocess.check_call(["git", "-C", str(repo), "init", "-q"])
            subprocess.check_call(["git", "-C", str(repo), "config", "user.email", "t@example.invalid"])
            subprocess.check_call(["git", "-C", str(repo), "config", "user.name", "T"])
            (repo / "A.lean").write_text("import CslibFrontier.Init\ndef x := 1\n")
            subprocess.check_call(["git", "-C", str(repo), "add", "."])
            subprocess.check_call(["git", "-C", str(repo), "commit", "-qm", "init"])
            real_sha = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", "HEAD:A.lean"], text=True
            ).strip()

            cache_path = root / "cache" / "blobs.jsonl.gz"
            cache = viz_history.BlobCache(cache_path)
            # Missing SHA raises RuntimeError instead of IndexError and does not corrupt cache.
            with self.assertRaises(RuntimeError):
                cache.fill(repo, {"0" * 40})
            self.assertFalse(cache_path.exists())

            # Real SHA succeeds and saves atomically with no leftover temp files.
            cache.fill(repo, {real_sha})
            self.assertIn(real_sha, cache.data)
            self.assertTrue(cache_path.exists())
            self.assertEqual([p.name for p in cache_path.parent.iterdir()], ["blobs.jsonl.gz"])

            # Non-zero git cat-file exit status raises RuntimeError.
            class FakeProc:
                def __init__(self):
                    self.stdin = io.BytesIO()
                    self.stdout = io.BytesIO(f"{'a'*40} blob 0\n\n".encode())
                    self._rc = 128

                def wait(self):
                    return self._rc

                def poll(self):
                    return self._rc

                def kill(self):
                    pass

            cache2 = viz_history.BlobCache(root / "cache" / "blobs2.jsonl.gz")
            with mock.patch.object(viz_history.subprocess, "Popen", return_value=FakeProc()):
                with self.assertRaisesRegex(RuntimeError, "exited with status 128"):
                    cache2.fill(repo, {"a" * 40})
            self.assertFalse((root / "cache" / "blobs2.jsonl.gz").exists())

            # Failed atomic replace cleans up temporary file.
            with mock.patch.object(viz_history.os, "replace", side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    cache.save()
            self.assertEqual([p.name for p in cache_path.parent.iterdir()], ["blobs.jsonl.gz"])

    def test_lean_census_atomic_compile_empty_stdout_and_retries(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            fake_here = root / "viz"
            fake_here.mkdir()
            (fake_here / "LeanDecls.lean").write_text("def main : IO Unit := pure ()\n")

            def fake_run_ok(cmd, **kwargs):
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout=str(root / "toolchain") + "\n", stderr="")
                if "-c" in cmd:
                    Path(cmd[cmd.index("-c") + 1]).write_text("/* c */")
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                if "-o" in cmd:
                    out = Path(cmd[cmd.index("-o") + 1])
                    out.write_text("#!/bin/sh\n")
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                raise AssertionError(f"unexpected cmd: {cmd}")

            with mock.patch.object(lean_census, "HERE", fake_here), \
                 mock.patch.object(lean_census.subprocess, "run", side_effect=fake_run_ok):
                exe = lean_census.compile_census(root)
            self.assertTrue(exe.exists())
            # No leftover temp dirs or `.c` files remain beside the published executable.
            self.assertEqual(list(exe.parent.iterdir()), [exe])

            # If leanc fails, no partial executable or temp directory is left behind.
            exe.unlink()

            def fake_run_fail_leanc(cmd, **kwargs):
                if "-o" in cmd:
                    Path(cmd[cmd.index("-o") + 1]).write_text("partial")
                    raise subprocess.CalledProcessError(1, cmd)
                return fake_run_ok(cmd, **kwargs)

            with mock.patch.object(lean_census, "HERE", fake_here), \
                 mock.patch.object(lean_census.subprocess, "run", side_effect=fake_run_fail_leanc):
                with self.assertRaises(subprocess.CalledProcessError):
                    lean_census.compile_census(root)
            self.assertEqual(list(exe.parent.iterdir()), [])

            # Empty stdout and invalid JSON raise SystemExit cleanly instead of IndexError.
            for bad_stdout, pattern in (("", "no output"), ("not-json\n", "invalid JSON")):
                with self.subTest(bad_stdout=bad_stdout), \
                     mock.patch.object(lean_census, "compile_census", return_value=root / "fake_exe"), \
                     mock.patch.object(
                         lean_census.subprocess,
                         "run",
                         return_value=subprocess.CompletedProcess([], 0, stdout=bad_stdout, stderr=""),
                     ):
                    with self.assertRaisesRegex(SystemExit, pattern):
                        lean_census.run(root, root, ["CslibFrontier.Init"], [])

        # load_previous retries transient HTTP failures and returns [] on 404.
        class FakeResp(io.BytesIO):
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False

        err502 = urllib.error.HTTPError("https://example.invalid/h.json", 502, "Bad Gateway", {}, None)
        with mock.patch.object(
            lean_census.urllib.request,
            "urlopen",
            side_effect=[err502, FakeResp(b'{"entries": [{"sha": "abc"}]}')],
        ), mock.patch.object(github_prs.time, "sleep"), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(lean_census.load_previous("https://example.invalid/h.json"), [{"sha": "abc"}])
        self.assertTrue(err502.closed)

        err404 = urllib.error.HTTPError("https://example.invalid/h.json", 404, "Not Found", {}, None)
        with mock.patch.object(lean_census.urllib.request, "urlopen", side_effect=err404), \
             mock.patch.object(github_prs.time, "sleep") as sleeper:
            self.assertEqual(lean_census.load_previous("https://example.invalid/h.json"), [])
        self.assertTrue(err404.closed)
        sleeper.assert_not_called()

    def test_stats_build_empty_commits_option_injection_and_atomic_write(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            repo = root / "repo"
            repo.mkdir()
            subprocess.check_call(["git", "-C", str(repo), "init", "-q"])
            subprocess.check_call(["git", "-C", str(repo), "config", "user.email", "t@example.invalid"])
            subprocess.check_call(["git", "-C", str(repo), "config", "user.name", "T"])
            (repo / "A.lean").write_text("def x := 1\n")
            subprocess.check_call(["git", "-C", str(repo), "add", "."])
            subprocess.check_call(["git", "-C", str(repo), "commit", "-qm", "init"])

            # Empty rev-list returns [] cleanly instead of raising ValueError.
            with mock.patch.object(stats_build, "git", return_value=b""):
                self.assertEqual(stats_build.daily_snapshots(repo, "HEAD", dt.date(2026, 1, 1)), [])

            # Option-like ref (`--all`) is rejected by `--end-of-options`, not interpreted as a git flag.
            orig_check_output = stats_build.subprocess.check_output
            with mock.patch.object(
                stats_build.subprocess,
                "check_output",
                side_effect=lambda cmd, **kw: orig_check_output(cmd, stderr=subprocess.DEVNULL, **kw),
            ):
                with self.assertRaises(subprocess.CalledProcessError):
                    stats_build.daily_snapshots(repo, "--all", dt.date(2026, 12, 31))

            # Verify daily_snapshots passes `--end-of-options` before `ref`.
            with mock.patch.object(stats_build, "git", return_value=b"") as git_spy:
                stats_build.daily_snapshots(repo, "HEAD", dt.date(2026, 12, 31))
            self.assertEqual(
                git_spy.call_args.args,
                (repo, "rev-list", "--first-parent", "--reverse", "--timestamp", "--end-of-options", "HEAD", "--"),
            )

            # Verify count_snapshot passes `--` before `sha` to `git archive`.
            archive_cmds: list[list[str]] = []
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as tf:
                info = tarfile.TarInfo("A.lean")
                payload = b"def x := 1\n"
                info.size = len(payload)
                tf.addfile(info, io.BytesIO(payload))
            tar_bytes = buf.getvalue()

            class FakeArchiveProc:
                def __init__(self, cmd, stdout=None):
                    archive_cmds.append(cmd)
                    self.stdout = io.BytesIO(tar_bytes)
                    self._rc = 0

                def wait(self):
                    return self._rc

                def poll(self):
                    return self._rc

                def kill(self):
                    pass

            with mock.patch.object(stats_build.subprocess, "Popen", side_effect=FakeArchiveProc), \
                 mock.patch.object(stats_build.subprocess, "check_output", return_value=b'{"Lean": {"reports": []}}'):
                stats_build.count_snapshot(repo, "deadbeef", "tokei", [{"id": "other", "fallback": True}])
            self.assertEqual(archive_cmds, [["git", "-C", str(repo), "archive", "--", "deadbeef"]])

            # Atomic write replaces cleanly and removes temp file on failure.
            target = root / "cache" / "item.json"
            stats_build._write_atomic(target, '{"ok": true}\n')
            self.assertEqual(target.read_text(), '{"ok": true}\n')
            self.assertEqual([p.name for p in target.parent.iterdir()], ["item.json"])
            with mock.patch.object(stats_build.os, "replace", side_effect=OSError("fail")):
                with self.assertRaises(OSError):
                    stats_build._write_atomic(target, "new")
            self.assertEqual(target.read_text(), '{"ok": true}\n')
            self.assertEqual([p.name for p in target.parent.iterdir()], ["item.json"])

            # viz_history.read_commits passes --end-of-options and rejects option-like refs.
            with self.assertRaises(subprocess.CalledProcessError):
                viz_history.read_commits(repo, "--all")
            hist = viz_history.History(repo, ref="HEAD", cache=root / "viz_blobs.jsonl.gz")
            self.assertEqual(hist.ref, "HEAD")

            # stats_build.daily_snapshots clamps epoch-0 timestamps and scales linearly.
            base_ts = int(dt.datetime(2025, 12, 1, tzinfo=dt.timezone.utc).timestamp())
            raw_1970 = f"0 {'0' * 40}\n{base_ts} {'1' * 40}\n".encode()
            with mock.patch.object(stats_build, "git", return_value=raw_1970):
                rows_1970 = stats_build.daily_snapshots(repo, "HEAD", dt.date(2025, 12, 5))
            self.assertEqual(len(rows_1970), 5)
            big_lines = "\n".join(f"{base_ts + i * 300} {i:040x}" for i in range(16384)).encode()
            with mock.patch.object(stats_build, "git", return_value=big_lines):
                t_16k = _measure_ms(
                    lambda d: stats_build.daily_snapshots(repo, "HEAD", d),
                    dt.date(2026, 12, 8),
                )
            self.assertLess(t_16k, MAX_16K_MS)


class InstallLeanHardeningTests(unittest.TestCase):
    def test_action_yml_has_continue_on_error_and_partial_elan_cleanup(self):
        action_text = (INSTALL_LEAN_DIR / "action.yml").read_text(encoding="utf-8")
        self.assertIn("continue-on-error: true", action_text)
        self.assertIn("steps.restore.outcome != 'success' || steps.restore.outputs.cache-hit != 'true'", action_text)
        self.assertIn('rm -rf -- "${ELAN_HOME:-$HOME/.elan}"', action_text)

    def test_install_sh_pins_elan_release_and_verifies_sha256(self):
        script_text = (INSTALL_LEAN_DIR / "install.sh").read_text(encoding="utf-8")
        self.assertNotIn("raw.githubusercontent.com/leanprover/elan/master", script_text)
        self.assertNotIn("/releases/latest/", script_text)
        self.assertIn('elan_version="v4.5.0"', script_text)
        self.assertIn("sha256sum -c -", script_text)

        # Run unmodified install.sh against a mocked curl serving a tampered archive:
        # checksum verification must reject it and NEVER execute elan-init.
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            mock_bin = root / "bin"
            mock_bin.mkdir()
            # macOS lacks GNU timeout. Keep the fixture's deadline while testing real checksums.
            if shutil.which("timeout") is None:
                timeout = mock_bin / "timeout"
                timeout.write_text(
                    "#!/usr/bin/env python3\n"
                    "import subprocess, sys\n"
                    "assert sys.argv[1] == '--kill-after=10'\n"
                    "sys.exit(subprocess.call(sys.argv[3:], timeout=int(sys.argv[2])))\n"
                )
                timeout.chmod(0o755)
            marker = root / "ran_installer"
            tampered_tar = root / "tampered.tar.gz"
            init_script = root / "elan-init"
            init_script.write_text(f"#!/bin/sh\necho pwned > {marker}\n")
            init_script.chmod(0o755)
            with tarfile.open(tampered_tar, "w:gz") as tf:
                tf.add(init_script, arcname="elan-init")

            fake_curl = mock_bin / "curl"
            fake_curl.write_text(
                "#!/usr/bin/env bash\n"
                "out=''\n"
                "while (($#)); do\n"
                "  if [[ \"$1\" == '-o' ]]; then out=\"$2\"; shift 2; else shift; fi\n"
                "done\n"
                f"cp {tampered_tar!s} \"$out\"\n"
            )
            fake_curl.chmod(0o755)

            tc_file = root / "lean-toolchain"
            tc_file.write_text("leanprover/lean4:v4.30.0\n")
            elan_home = root / "elan_home"
            env = {
                **os.environ,
                "PATH": f"{mock_bin}:{os.environ.get('PATH', '')}",
                "ELAN_HOME": str(elan_home),
                "LEAN_INSTALL_ATTEMPTS": "2",
                "LEAN_INSTALL_DELAY": "0",
                "LEAN_INSTALL_TIMEOUT": "30",
                "LC_ALL": "C",
            }
            res = subprocess.run(
                ["bash", str(INSTALL_LEAN_DIR / "install.sh"), str(tc_file)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("elan.tar.gz: FAILED", res.stdout + res.stderr)
            self.assertFalse(marker.exists(), "tampered elan-init must never execute")

            # Now verify happy-path extraction and invocation when checksum matches, using a
            # patched copy whose pinned SHA equals our mock archive's SHA-256.
            happy_init = root / "happy-elan-init"
            happy_init.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "mkdir -p \"$ELAN_HOME/bin\"\n"
                "cat > \"$ELAN_HOME/bin/elan\" <<'EOF'\n"
                "#!/usr/bin/env bash\n"
                "if [[ \"$1\" == 'toolchain' && \"$2\" == 'list' ]]; then echo 'leanprover/lean4:v4.30.0'; exit 0; fi\n"
                "if [[ \"$1\" == 'run' ]]; then echo 'Lean (version 4.30.0)'; exit 0; fi\n"
                "exit 0\n"
                "EOF\n"
                "chmod +x \"$ELAN_HOME/bin/elan\"\n"
            )
            happy_init.chmod(0o755)
            good_tar = root / "good.tar.gz"
            with tarfile.open(good_tar, "w:gz") as tf:
                tf.add(happy_init, arcname="elan-init")
            good_sha = hashlib.sha256(good_tar.read_bytes()).hexdigest()
            fake_curl.write_text(
                "#!/usr/bin/env bash\n"
                "out=''\n"
                "while (($#)); do\n"
                "  if [[ \"$1\" == '-o' ]]; then out=\"$2\"; shift 2; else shift; fi\n"
                "done\n"
                f"cp {good_tar!s} \"$out\"\n"
            )
            fake_curl.chmod(0o755)
            patched = root / "install_patched.sh"
            patched_src = script_text
            for old_sha in (
                "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4",
                "bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695",
                "bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e",
                "168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6",
            ):
                patched_src = patched_src.replace(old_sha, good_sha)
            patched.write_text(patched_src)
            patched.chmod(stat.S_IRWXU)
            ok = subprocess.run(
                ["bash", str(patched), str(tc_file)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn("Lean (version 4.30.0)", ok.stdout)

            # Empty toolchain file fails cleanly even when elan is already installed.
            empty_tc = root / "empty-toolchain"
            empty_tc.write_text("   \n")
            empty_res = subprocess.run(
                ["bash", str(INSTALL_LEAN_DIR / "install.sh"), str(empty_tc)],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(empty_res.returncode, 0)
            self.assertIn("empty", empty_res.stderr)


class SharedMdLinksAndTimeoutTests(unittest.TestCase):
    def test_shared_md_links_semantics_and_caller_parity(self):
        sample = (
            "Prefix [ok](https://example.org/a) [ws](a b) [empty]() [](u) "
            "[nested](x [inner](y)) [a](b)[c](d) [unclosed"
        )
        # allow_ws=True (maps/common.py and viz/audits.py)
        links_ws = list(_md_links.iter_md_links(sample, allow_ws=True))
        self.assertEqual(
            [(lbl, tgt) for _, _, lbl, tgt in links_ws],
            [
                ("ok", "https://example.org/a"),
                ("ws", "a b"),
                ("nested", "x [inner](y"),
                ("a", "b"),
                ("c", "d"),
            ],
        )
        self.assertEqual(
            list(maps_common.iter_md_links(sample)),
            links_ws,
        )
        stripped_ws = _md_links.strip_md_links(sample, allow_ws=True)
        self.assertEqual(maps_common.strip_md_links(sample), stripped_ws)
        self.assertEqual(viz_audits._strip_md_links(sample), stripped_ws)
        self.assertEqual(
            stripped_ws,
            "Prefix ok ws [empty]() [](u) nested) ac [unclosed",
        )
        self.assertEqual(
            _md_links.search_md_link("no link here [ws](a b) [ok](c)", allow_ws=True),
            ("ws", "a b"),
        )

        # allow_ws=False (viz/repo_meta.py)
        links_nows = list(_md_links.iter_md_links(sample, allow_ws=False))
        self.assertEqual(
            [(lbl, tgt) for _, _, lbl, tgt in links_nows],
            [
                ("ok", "https://example.org/a"),
                ("inner", "y"),
                ("a", "b"),
                ("c", "d"),
            ],
        )
        stripped_nows = _md_links.strip_md_links(sample, allow_ws=False)
        self.assertEqual(repo_meta._strip_md_links(sample), stripped_nows)
        self.assertEqual(
            stripped_nows,
            "Prefix ok [ws](a b) [empty]() [](u) [nested](x inner) ac [unclosed",
        )
        self.assertEqual(
            repo_meta._search_md_link("x [ws](a b) [ok](../CslibFrontierTests/T.lean)"),
            ("ok", "../CslibFrontierTests/T.lean"),
        )
        self.assertIsNone(_md_links.search_md_link("[ws](a b)", allow_ws=False))
        self.assertEqual(_md_links.strip_md_links("no brackets here"), "no brackets here")

    def test_shared_md_links_linear_scaling_adversarial(self):
        payloads = (
            lambda n: "[" * n,
            lambda n: "[a](" * (n // 4),
            lambda n: "[a](b" * (n // 5),
            lambda n: "[a](b" * (n // 5) + " )",
            lambda n: "[[a](b(c))](" * (n // 12),
        )
        for allow_ws in (True, False):
            for idx, make_payload in enumerate(payloads):
                with self.subTest(allow_ws=allow_ws, payload=idx):
                    t16 = _measure_ms(
                        lambda s, aw=allow_ws: _md_links.strip_md_links(s, allow_ws=aw),
                        make_payload(16384),
                        repeats=5,
                    )
                    t64 = _measure_ms(
                        lambda s, aw=allow_ws: _md_links.strip_md_links(s, allow_ws=aw),
                        make_payload(65536),
                        repeats=5,
                    )
                    self.assertLess(t16, MAX_16K_MS)
                    self.assertLess(t64, MAX_16K_MS * 4)
                    self.assertLess(t64 / max(t16, 0.5), 9.0)

    def test_tools_subpackages_import_shared_md_links_in_isolation(self):
        # Verify direct invocation with ONLY the subpackage dir on sys.path resolves `tools/_md_links.py`.
        for subdir, mod_name, check_expr in (
            (MAPS_DIR, "common", "assert common.strip_md_links('[a](b c)') == 'a'"),
            (VIZ_DIR, "audits", "assert audits._strip_md_links('[a](b c)') == 'a'"),
            (VIZ_DIR, "repo_meta", "assert repo_meta._strip_md_links('[a](b c)') == '[a](b c)'"),
        ):
            with self.subTest(subdir=subdir.name, module=mod_name):
                code = (
                    f"import sys; sys.path.insert(0, {str(subdir)!r}); "
                    f"import {mod_name}; {check_expr}"
                )
                proc = subprocess.run(
                    [sys.executable, "-B", "-I", "-c", code],
                    cwd=tempfile.gettempdir(),
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_subprocess_timeouts_and_narrowed_exceptions(self):
        timeout_err = subprocess.TimeoutExpired(["git"], 30)
        with mock.patch.object(maps_common.subprocess, "check_output", side_effect=timeout_err) as co:
            meta = maps_common.repo_meta(REPO)
        self.assertEqual(meta["sha"], "main")
        self.assertEqual(meta["time"], 0)
        self.assertEqual(co.call_args.kwargs.get("timeout"), 30)

        with mock.patch.object(playground_build.subprocess, "check_output", side_effect=timeout_err) as co:
            sha, ts = playground_build.git_head_info(REPO)
        self.assertEqual((sha, ts), ("main", 0))
        self.assertEqual(co.call_args.kwargs.get("timeout"), 30)
        with mock.patch.object(playground_build.subprocess, "check_output", side_effect=RuntimeError("bug")):
            with self.assertRaises(RuntimeError):
                playground_build.git_head_info(REPO)

        # `check_site_browser.build_fixture` passes `timeout=300` to every subprocess call.
        seen_timeouts: list[object] = []

        def fake_run(cmd, **kwargs):
            seen_timeouts.append(kwargs.get("timeout"))
            return subprocess.CompletedProcess(cmd, 0)

        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "out"
            with mock.patch.object(check_site_browser.subprocess, "run", side_effect=fake_run):
                check_site_browser.build_fixture(out_dir, REPO)
        self.assertTrue(seen_timeouts)
        self.assertTrue(all(t == 300 for t in seen_timeouts))

        # `audit_with_playwright` catches Playwright timeout on networkidle, but propagates non-timeout errors.
        class FakePlaywrightTimeout(Exception):
            pass

        class FakePage:
            def __init__(self, exc):
                self._exc = exc
                self.closed = False

            def add_init_script(self, _s):
                pass

            def on(self, _ev, _cb):
                pass

            def goto(self, _url, **_kw):
                pass

            def wait_for_load_state(self, _state, **_kw):
                raise self._exc

            def evaluate(self, expr):
                if "requestAnimationFrame" in expr:
                    return None
                return {"errors": [], "selectors": {}}

            def close(self):
                self.closed = True

        class FakeContext:
            def __init__(self, page):
                self._page = page

            def route(self, _pat, _fn):
                pass

            def new_page(self):
                return self._page

            def close(self):
                pass

        class FakeBrowser:
            def __init__(self, page):
                self._page = page

            def new_context(self, **_kw):
                return FakeContext(self._page)

            def close(self):
                pass

        def make_fake_pw(page):
            class FakeCM:
                def __enter__(self):
                    return types.SimpleNamespace(
                        chromium=types.SimpleNamespace(launch=lambda **_kw: FakeBrowser(page))
                    )

                def __exit__(self, *args):
                    return False

            return types.SimpleNamespace(
                TimeoutError=FakePlaywrightTimeout,
                sync_playwright=lambda: FakeCM(),
            )

        spec = check_site_browser.PageSpec(rel_path="index.html")
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            (site / "index.html").write_text("<html></html>", encoding="utf-8")
            p_ok = FakePage(FakePlaywrightTimeout("slow networkidle"))
            with mock.patch.dict(sys.modules, {"playwright.sync_api": make_fake_pw(p_ok)}), \
                 mock.patch.object(check_site_browser, "evaluate_snapshot", return_value=[]):
                self.assertEqual(
                    check_site_browser.audit_with_playwright(site, [spec], [(800, 600)]), []
                )
            self.assertTrue(p_ok.closed)

            p_bad = FakePage(RuntimeError("browser crashed"))
            with mock.patch.dict(sys.modules, {"playwright.sync_api": make_fake_pw(p_bad)}):
                with self.assertRaisesRegex(RuntimeError, "browser crashed"):
                    check_site_browser.audit_with_playwright(site, [spec], [(800, 600)])
            self.assertTrue(p_bad.closed)


if __name__ == "__main__":
    unittest.main()
