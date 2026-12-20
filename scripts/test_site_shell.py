# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and full-site assembly tests for `scripts/site_shell.py` (no Lean build)."""
from __future__ import annotations

from contextlib import closing, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_docs
import site_shell
import site_workflows


def load_class_inclusions_builder():
    spec = importlib.util.spec_from_file_location(
        "class_inclusions_build", REPO_ROOT / "tools/class_inclusions/build.py",
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class SiteShellTests(unittest.TestCase):
    """Focused checks for the homepage, shared nav, search index, workflows and full assembly."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.docs = self.root / "docbuild/.lake/build/doc"
        self.docs.mkdir(parents=True)

    def write(self, path: Path, text: str = "") -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def seed_minimal_repo_and_docs(self, *, include_maps: bool = True, include_playground: bool = True):
        sha = "7c6e4e4f6b551cf61d54bfb2d9222c161e7fe30e"
        # Minimal Lean modules matching check_docs.py's required flagship names + class inclusions
        modules = (
            "CslibFrontier",
            "CslibFrontier.Current",
            "CslibFrontier.Languages.SQL.JoinSize",
            "CslibFrontier.Crypto.DH",
            "CslibFrontier.Complexity.Classes",
        )
        for mod in modules:
            self.write(self.root / (mod.replace(".", "/") + ".lean"), "-- stub\n")
            self.write(
                self.docs.parent / "doc-data" / f"declaration-data-{mod}.bmp", "{}",
            )
        with closing(sqlite3.connect(self.docs.parent / "api-docs.db")) as db, db:
            db.execute("CREATE TABLE modules (name TEXT PRIMARY KEY, source_url TEXT)")
            db.executemany("INSERT INTO modules (name) VALUES (?)", [(m,) for m in modules])

        self.write(self.root / "references.bib", "@book{AroraBarak09,\n}\n@article{Dinur2007,\n}\n")
        self.write(self.docs / "references.bib", "@book{AroraBarak09,\n}\n@article{Dinur2007,\n}\n")
        self.write(self.docs / "style.css", ":root { --header-height: 3em; }\n")
        self.write(self.docs / "favicon.svg", "<svg/>")
        for shell_name in (
            "index.html",
            "search.html",
            "references.html",
            "tactics.html",
            "foundational_types.html",
        ):
            title = "Index" if shell_name == "index.html" else shell_name
            self.write(
                self.docs / shell_name,
                f'<html lang="en"><head><title>{title}</title>'
                '<link rel="stylesheet" href="./style.css"/>'
                '<script>const SITE_ROOT="./";</script></head>'
                '<body><input id="nav_toggle" type="checkbox"/><header><h1>Documentation</h1></header>'
                '<main><a id="top"></a></main>'
                '<nav class="nav"><iframe src="./navbar.html" class="navframe"></iframe></nav></body></html>',
            )
        self.write(self.docs / "search.js", "")
        self.write(self.docs / "declaration-data.js", "")
        self.write(self.docs / "expand-nav.js", "")
        self.write(self.docs / "find/index.html", "<html><head></head><body></body></html>")
        self.write(
            self.docs / "navbar.html",
            '<html lang="en"><head><base target="_parent"/></head><body>'
            '<h3>General documentation</h3>'
            '<div class="nav_link"><a href="./">index</a></div>'
            '<div class="nav_link"><a href="./references.html">references</a></div>'
            '<div class="nav_link"><a href="./Init/Prelude.html">Prelude</a></div>'
            '</body></html>',
        )

        # External dependency page (pruned during check_docs.trim_output)
        self.write(self.docs / "Init/Prelude.html", '<div id="Nat"></div>')
        self.write(
            self.docs / "CslibFrontier.html",
            '<html lang="en"><head><script>const SITE_ROOT="./";</script></head>'
            '<body><a href="./Init/Prelude.html#Nat">Nat</a></body></html>',
        )
        self.write(
            self.docs / "CslibFrontier/Current.html",
            '<html lang="en"><head><script>const SITE_ROOT=".././";</script></head><body>'
            '<div class="decl" id="Cslib.Complexity.CookLevin.SAT_npComplete">'
            '<div class="theorem"><div class="decl_header">'
            '<span class="fn"><a href=".././CslibFrontier/Current.html#Cslib.Complexity.CookLevin.SAT_npComplete">self</a></span>'
            '</div></div></div>'
            '<div id="Cslib.Complexity.NP_eq_PCP_log"></div>'
            '<div id="Cslib.Crypto.OneWay.exists_pseudorandomFunction"></div>'
            '</body></html>',
        )
        self.write(
            self.docs / "CslibFrontier/Languages/SQL/JoinSize.html",
            '<html lang="en"><head><script>const SITE_ROOT="../../.././";</script></head><body>'
            '<div id="Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap"></div>'
            '</body></html>',
        )
        self.write(
            self.docs / "CslibFrontier/Crypto/DH.html",
            '<html lang="en"><head><script>const SITE_ROOT="../.././";</script></head><body>'
            '<div id="Cslib.Crypto.PrimeOrderGroupFamily.DDH"></div>'
            '</body></html>',
        )
        extra_class_thms = (
            "P_subset_NP",
            "EXP_not_subset_P",
            "NC_subset_AC",
            "NC_mono",
            "AC_subset_NC_succ",
            "NC_subset_PPoly",
            "AC_subset_PPoly",
        )
        self.write(
            self.docs / "CslibFrontier/Complexity/Classes.html",
            '<html lang="en"><head><script>const SITE_ROOT="../.././";</script></head><body>'
            + "".join(f'<div id="Cslib.Complexity.{t}"></div>' for t in extra_class_thms)
            + "</body></html>",
        )

        declarations = {
            "Cslib.Complexity.CookLevin.SAT_npComplete": {
                "kind": "theorem",
                "docLink": "./CslibFrontier/Current.html#Cslib.Complexity.CookLevin.SAT_npComplete",
            },
            "Cslib.Complexity.NP_eq_PCP_log": {
                "kind": "theorem",
                "docLink": "./CslibFrontier/Current.html#Cslib.Complexity.NP_eq_PCP_log",
            },
            "Cslib.Crypto.OneWay.exists_pseudorandomFunction": {
                "kind": "theorem",
                "docLink": "./CslibFrontier/Current.html#Cslib.Crypto.OneWay.exists_pseudorandomFunction",
            },
            "Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap": {
                "kind": "theorem",
                "docLink": "./CslibFrontier/Languages/SQL/JoinSize.html#Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap",
            },
            "Cslib.Crypto.PrimeOrderGroupFamily.DDH": {
                "kind": "def",
                "docLink": "./CslibFrontier/Crypto/DH.html#Cslib.Crypto.PrimeOrderGroupFamily.DDH",
            },
            "Nat": {
                "kind": "inductive",
                "docLink": "./Init/Prelude.html#Nat",
            },
        }
        for t in extra_class_thms:
            declarations[f"Cslib.Complexity.{t}"] = {
                "kind": "theorem",
                "docLink": f"./CslibFrontier/Complexity/Classes.html#Cslib.Complexity.{t}",
            }
        self.write(
            self.docs / "declarations/declaration-data.bmp",
            json.dumps({
                "modules": {**{m: {} for m in modules}, "Init.Prelude": {}},
                "declarations": declarations,
                "instances": {},
                "instancesFor": {},
            }),
        )

        # Maintained manual workflow sources
        self.write(
            self.root / "manual/workflows/index.md",
            "# Using the manual\n\n"
            "Start with [Get started](getting-started.md#build-step) or check "
            "[commands](../COMMANDS.md) and [assumptions](../programs-crypto-and-probability/assumptions.md).\n",
        )
        self.write(
            self.root / "manual/workflows/getting-started.md",
            "# Get oriented and build\n\n"
            "See [SQL join sizes](../../CslibFrontier/Languages/SQL/JoinSize.lean), "
            "[pinned line](../../CslibFrontier/Current.lean#L1), and [policy][pol].\n\n"
            "## Build step\n\n"
            "<!-- worked-example -->\n"
            "**Worked example: First check**\n\n"
            "```bash\nlake build\n<!-- worked-example -->\n```\n"
            "<!-- /worked-example -->\n\n"
            "> [!NOTE] Keep worktrees isolated.\n\n"
            "[pol]: ../../AGENTS.md#what-matters-most\n",
        )
        self.write(
            self.root / "manual/COMMANDS.md",
            "# Commands and vocabulary\n\n"
            "| Situation | Command |\n|---|---|\n"
            "| Pipe in code | `rg 'a|b'` |\n",
        )
        self.write(
            self.root / "manual/BUILD.md",
            "# Build the documentation\n\n"
            "Browse the [guide](https://www.cslib.io/cslib-frontier/guide/), "
            "[codebase views](https://www.cslib.io/cslib-frontier/viz/), "
            "[class inclusions](https://www.cslib.io/cslib-frontier/class-inclusions/), and "
            "[stats](https://www.cslib.io/cslib-frontier/stats/).\n",
        )
        self.write(
            self.root / "manual/programs-crypto-and-probability/assumptions.md",
            "# Assumptions inventory\n\n"
            "## Group-based assumptions\n\n"
            "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
            "|---|---|---|---|---|\n"
            "| `PrimeOrderGroupFamily.DDH` | standard | [BonehShoup2023] Def. 10.8 | Any setup law. | — |\n"
            "| `UnindexedCustomHard` | novel | — | Novel test assumption. | — |\n",
        )
        self.write(self.root / "AGENTS.md", "# Project Instructions\n")

        # Built Verso guide (with <base href> tags and links to sibling sub-sites!)
        guide_src = self.root / "guide/.lake/build/site/html-multi"
        self.write(
            guide_src / "index.html",
            '<!DOCTYPE html><html><head><base href="./"/>'
            "<title>A Guide to cslib-frontier</title></head><body>"
            "<header><h1>guide</h1></header><main>"
            '<a href="SQL-Query-Semantics/#sql-query-semantics">SQL</a>'
            f'<a href="{check_docs.API_DOCS_URL}viz/">Views</a>'
            f'<a href="{check_docs.API_DOCS_URL}class-inclusions/">Classes</a>'
            f'<a href="{check_docs.API_DOCS_URL}workflows/">Workflows</a>'
            f'<a href="{check_docs.API_DOCS_URL}api.html#top">API</a>'
            f'<a href="{check_docs.API_DOCS_URL}CslibFrontier/Languages/SQL/JoinSize.html'
            '#Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap">thm</a>'
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat">Nat</a>'
            "</main></body></html>",
        )
        self.write(
            guide_src / "SQL-Query-Semantics/index.html",
            '<!DOCTYPE html><html><head><base href="./../"/>'
            "<title>SQL Query Semantics — A Guide to cslib-frontier</title></head><body>"
            '<header><h1>guide</h1></header><main id="sql-query-semantics">'
            '<a href="SQL-Query-Semantics/Evaluation/">Eval</a>'
            "</main></body></html>",
        )
        self.write(
            guide_src / "SQL-Query-Semantics/Evaluation/index.html",
            '<!DOCTYPE html><html><head><base href="./../../"/>'
            "<title>Evaluation — A Guide to cslib-frontier</title></head><body>"
            "<header><h1>guide</h1></header><main>"
            '<a href="SQL-Query-Semantics/#sql-query-semantics">Back</a>'
            "</main></body></html>",
        )
        self.write(guide_src / "find/index.html", "<html><head></head><body></body></html>")

        # Built viz & stats outputs
        viz_src = self.root / "tools/viz/_site"
        self.write(viz_src / "viz.css", ":root { --plane: #f9f9f7; }\n")
        viz_meta = {"sha": sha, "time": 1795921600, "repoUrl": site_shell.DEFAULT_REPO_URL}
        self.write(
            viz_src / "index.html",
            '<!doctype html><html lang="en"><head><title>views</title>'
            '<link rel="stylesheet" href="viz.css"></head><body><main>'
            '<a href="results.html">Results</a><a href="textbooks.html">Books</a>'
            '<a href="modules.html">Modules</a></main>'
            f'<script id="data" type="application/json">{json.dumps({"meta": viz_meta, "headline": {"theorems": 142000, "definitions": 56000}, "daily": {"dates": ["2026-11-29"], "rows": {"modules": [11200], "lib_code": [2420000]}}})}</script>'
            "</body></html>",
        )
        results_payload = {
            "meta": viz_meta,
            "results": {
                "results": [
                    {
                        "id": "cook-levin",
                        "title": "Cook–Levin: SAT is NP-complete",
                        "topic": "NP-completeness",
                        "module": "Current",
                        "sources": [["AroraBarak09", "Theorem 2.10", "p. 46"]],
                        "theorems": [["Cslib.Complexity.CookLevin.SAT_npComplete", "CslibFrontier.Current"]],
                    },
                    {
                        "id": "stale-unbuilt",
                        "title": "Result with missing theorem anchor",
                        "topic": "complexity",
                        "module": "Missing",
                        "sources": [],
                        "theorems": [["Cslib.Missing.thm", "CslibFrontier.Missing"]],
                    },
                ]
            },
        }
        self.write(
            viz_src / "results.html",
            '<!doctype html><html lang="en"><head><title>Results</title>'
            '<link rel="stylesheet" href="viz.css"></head><body><main></main>'
            f'<script id="data" type="application/json">{json.dumps(results_payload)}</script>'
            "</body></html>",
        )
        textbooks_payload = {
            "meta": viz_meta,
            "textbooks": {
                "books": [{
                    "key": "arora-barak",
                    "title": "Arora–Barak (2007 draft)",
                    "path": "results/arora-barak-2007.md",
                    "rows": [
                        ["2.10", 2, "Cook–Levin theorem", "Covered", "Covered", 12,
                         ["SAT_npComplete"], ["cook-levin"]],
                    ],
                }]
            },
        }
        self.write(
            viz_src / "textbooks.html",
            '<!doctype html><html lang="en"><head><title>Textbooks</title>'
            '<link rel="stylesheet" href="viz.css"></head><body><main></main>'
            f'<script id="data" type="application/json">{json.dumps(textbooks_payload)}</script>'
            "</body></html>",
        )
        self.write(
            viz_src / "modules.html",
            '<!doctype html><html lang="en"><head><title>Modules</title>'
            '<link rel="stylesheet" href="viz.css"></head><body><main></main></body></html>',
        )
        standards_payload = {
            "meta": viz_meta,
            "standards": {
                "schema_version": 1,
                "counts": {
                    "total": 3,
                    "formalized": 2,
                    "foundations_only": 1,
                    "by_body": {"ietf-cfrg": 1, "nist": 1, "c2sp": 1},
                    "by_badge": {"Test Vectors": 1, "Security Proof": 2, "Asymptotic PPT": 1, "Foundations only": 1},
                    "formalized_by_badge": {"Test Vectors": 1, "Security Proof": 2, "Asymptotic PPT": 1},
                },
                "standards": [
                    {
                        "id": "ietf-cfrg-rfc-9497",
                        "body": "ietf-cfrg",
                        "body_label": "IETF / IRTF-CFRG",
                        "spec_id": "RFC 9497",
                        "title": "RFC 9497 — OPRF, VOPRF & POPRF",
                        "primitive": "OPRF / VOPRF / POPRF",
                        "modules": ["Crypto.DH"],
                        "badges": ["Test Vectors", "Security Proof", "Asymptotic PPT"],
                        "foundations_only": False,
                        "assumptions_text": "GapCDH",
                    },
                    {
                        "id": "nist-fips-203",
                        "body": "nist",
                        "body_label": "NIST",
                        "spec_id": "NIST FIPS 203",
                        "title": "NIST FIPS 203 — ML-KEM",
                        "primitive": "KEM",
                        "modules": ["Crypto.DH"],
                        "badges": ["Security Proof"],
                        "foundations_only": False,
                        "assumptions_text": "DecisionModuleLWEWith",
                    },
                    {
                        "id": "c2sp-org-age",
                        "body": "c2sp",
                        "body_label": "C2SP",
                        "spec_id": "c2sp.org/age",
                        "title": "c2sp.org/age — File Encryption Foundations",
                        "primitive": "File Encryption Foundations",
                        "modules": ["Crypto.DH"],
                        "badges": ["Foundations only", "Concrete Witnesses"],
                        "foundations_only": True,
                        "assumptions_text": "SecretGuessHard",
                    },
                ],
            },
        }
        self.write(
            viz_src / "standards.html",
            '<!doctype html><html lang="en"><head><title>Standards</title>'
            '<link rel="stylesheet" href="viz.css"></head><body><main></main>'
            f'<script id="data" type="application/json">{json.dumps(standards_payload)}</script>'
            "</body></html>",
        )
        self.write(
            viz_src / "search-index.json",
            json.dumps([
                {
                    "title": "Cryptographic Standards Explorer",
                    "kind": "Page",
                    "subtitle": "2 standards across IETF / IRTF-CFRG, NIST",
                    "url": "viz/standards.html",
                    "keywords": "standards rfc fips",
                },
                {
                    "title": "RFC 9497 — OPRF, VOPRF & POPRF",
                    "kind": "standard",
                    "subtitle": "IETF / IRTF-CFRG · OPRF / VOPRF / POPRF",
                    "url": "viz/standards.html#s=ietf-cfrg-rfc-9497",
                    "keywords": "RFC 9497 OPRF GapCDH",
                },
            ]),
        )

        stats_src = self.root / "tools/stats/_site"
        self.write(stats_src / "style.css", "")
        self.write(
            stats_src / "data.json",
            '{"schema":1,"snapshots":[{"date":"2026-11-29","categories":{"library":{"code":2438132,"files":11196}}}]}',
        )
        self.write(stats_src / "data.csv", "date,code\n")
        self.write(
            stats_src / "index.html",
            '<!doctype html><html lang="en"><head><title>Stats</title>'
            '<link rel="stylesheet" href="style.css"></head><body>'
            '<a href="../">API</a><a href="data.json">JSON</a><a href="data.csv">CSV</a>'
            "</body></html>",
        )

        if include_maps:
            self.write(
                self.docs / "maps/index.html",
                '<!doctype html><html lang="en"><head><title>CS Domain Maps</title></head>'
                '<body><main><a href="reductions.html">Reductions</a></main></body></html>',
            )
            self.write(
                self.docs / "maps/reductions.html",
                '<!doctype html><html lang="en"><head><title>Karp Reductions</title></head>'
                '<body><main><a href="sub/index.html">Sub</a></main></body></html>',
            )
            self.write(
                self.docs / "maps/sub/index.html",
                '<!doctype html><html lang="en"><head><title>Deep Map</title></head>'
                "<body><main></main></body></html>",
            )
            self.write(
                self.docs / "maps/search-index.json",
                json.dumps([
                    {
                        "title": "SAT → 3-SAT",
                        "kind": "Map",
                        "subtitle": "Polynomial-time reduction",
                        "url": "/maps/reductions.html#sat-3sat",
                        "keywords": "karp np",
                    },
                    {
                        "title": "Rejected external",
                        "kind": "Map",
                        "subtitle": "ignored",
                        "url": "https://example.com/evil",
                        "keywords": "",
                    },
                    {
                        "title": "Rejected traversal",
                        "kind": "Map",
                        "subtitle": "ignored",
                        "url": "/../secret.html",
                        "keywords": "",
                    },
                    {
                        "title": "Missing target",
                        "kind": "Map",
                        "subtitle": "ignored",
                        "url": "/maps/nonexistent.html",
                        "keywords": "",
                    },
                ]),
            )

        if include_playground:
            self.write(
                self.docs / "playground/index.html",
                '<!doctype html><html lang="en"><head><title>Playgrounds</title></head>'
                '<body><main><a href="sql.html">SQL</a></main></body></html>',
            )
            self.write(
                self.docs / "playground/sql.html",
                '<!doctype html><html lang="en"><head><title>3-Valued Bag SQL</title></head>'
                "<body><main></main></body></html>",
            )
            self.write(
                self.docs / "playground/search-index.json",
                json.dumps([{
                    "title": "SQL NULL & Join Sandbox",
                    "kind": "Playground",
                    "subtitle": "Interactive evaluator",
                    "url": "/playground/sql.html",
                    "keywords": "sql bag join",
                }]),
            )
        return sha

    def assemble_site(self, sha: str):
        ci_builder = load_class_inclusions_builder()
        with patch.object(check_docs, "ROOT", self.root), \
                patch.object(
                    check_docs, "fetch_published_external_index",
                    return_value={
                        "modules": {"Init.Prelude": {}},
                        "declarations": {"Nat": {"docLink": "./Init/Prelude.html#Nat"}},
                    },
                ), \
                redirect_stdout(io.StringIO()):
            # 1. Trim and compact doc-gen4 HTML before assembling sibling sub-sites.
            check_docs.trim_output()
            # 2. Assemble guide, stats, viz, class-inclusions, 404.html, and site shell.
            shutil.copytree(self.root / "guide/.lake/build/site/html-multi", self.docs / "guide")
            shutil.copytree(self.root / "tools/stats/_site", self.docs / "stats")
            shutil.copytree(self.root / "tools/viz/_site", self.docs / "viz")
            index_data = json.loads((self.docs / "declarations/declaration-data.bmp").read_text())
            self.write(self.docs / "class-inclusions/index.html", ci_builder.render(index_data))
            self.write(self.docs / "class-inclusions/zoo.js", "")
            shutil.copyfile(REPO_ROOT / "docbuild/404.html", self.docs / "404.html")
            summary = site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
            # 3. Run the full post-assembly verification (matching docs.yml: check_docs.py --guide).
            check_docs.check_output()
            check_docs.check_guide_links()
        return summary

    def test_workflow_fences_preserve_shorter_markers_and_strip_only_list_indent(self):
        rewriter = site_workflows.WorkflowLinkRewriter(
            repo=self.root, docs=self.docs, sha="1234567", repo_url=site_shell.DEFAULT_REPO_URL, workflow_map={},
        )
        result = site_workflows.render_markdown_document(
            "~~~lean\n1 < 2\n~~~\n- Item\n  ````lean\n  1 < 2\n  ```\n  ````\n",
            source_md=self.root / "index.md", rewriter=rewriter,
        )
        self.assertEqual(result, ("", (
            '<pre><code class="language-lean">1 &lt; 2</code></pre>\n<ul><li>Item\n'
            '<pre><code class="language-lean">1 &lt; 2\n```</code></pre></li></ul>'
        ), []))

    def test_full_site_assembly_compaction_search_workflows_and_idempotence(self):
        sha = self.seed_minimal_repo_and_docs(include_maps=True, include_playground=True)
        summary = self.assemble_site(sha)

        # Homepage replaces index.html; stock API index is preserved at api.html.
        home = (self.docs / "index.html").read_text()
        api = (self.docs / "api.html").read_text()
        self.assertIn('data-site-shell="home"', home)
        self.assertIn("142,000", home)
        self.assertIn("11,200", home)
        self.assertIn("Verified Playgrounds", home)
        self.assertIn("Interactive CS Maps", home)
        self.assertIn("Crypto Standards", home)
        self.assertIn("Explore Results, Books &amp; Standards", home)
        self.assertIn('href="./viz/standards.html"', home)
        self.assertIn("Cryptographic standards", home)
        self.assertIn('<span class="csf-metric-val">2</span><span class="csf-metric-lbl">Cryptographic standards</span><span class="csf-metric-sub">1 test vectors · 2 security proofs · 1 foundations-only</span>', home)
        self.assertIn("Cook–Levin: SAT is NP-complete", home)
        self.assertIn("CslibFrontier/Current.html#Cslib.Complexity.CookLevin.SAT_npComplete", home)
        self.assertIn("API Reference · cslib-frontier", api)
        self.assertNotIn('data-site-shell="home"', api)

        # Shared topbar computes exact relative prefixes across depths and Verso <base href>.
        self.assertIn('data-csf-root="./"', home)
        self.assertIn('data-csf-root="./"', api)
        self.assertIn('data-csf-root="../"', (self.docs / "viz/results.html").read_text())
        self.assertIn('data-csf-root="../"', (self.docs / "viz/standards.html").read_text())
        self.assertEqual(site_shell.active_nav_key("viz/standards.html"), "standards")
        self.assertIn('data-csf-root="../"', (self.docs / "class-inclusions/index.html").read_text())
        self.assertIn('data-csf-root="../"', (self.docs / "stats/index.html").read_text())
        self.assertIn('data-csf-root="../"', (self.docs / "workflows/index.html").read_text())
        self.assertIn('data-csf-root="../../"', (self.docs / "maps/sub/index.html").read_text())
        # Deep Verso pages set <base href="./../../"/> pointing to guide/, so site root is ../!
        deep_guide = (self.docs / "guide/SQL-Query-Semantics/Evaluation/index.html").read_text()
        self.assertIn('data-csf-root="../"', deep_guide)
        self.assertIn('data-csf-surface="verso"', deep_guide)
        self.assertNotIn("csf-topbar", (self.docs / "guide/find/index.html").read_text())
        self.assertNotIn("csf-topbar", (self.docs / "404.html").read_text())

        # navbar.html exposes home, API index, guide, results, classes, maps, playgrounds, workflows.
        navbar = (self.docs / "navbar.html").read_text()
        for expected_href in (
            './"',
            './api.html"',
            './guide/"',
            './viz/results.html"',
            './viz/standards.html"',
            './class-inclusions/"',
            './maps/"',
            './playground/"',
            './workflows/"',
        ):
            self.assertIn(f'href="{expected_href}', navbar)

        # Workflows render tables, callouts, code blocks, sibling links, API module links & GitHub blobs.
        gs_html = (self.docs / "workflows/getting-started.html").read_text()
        self.assertIn('href="../CslibFrontier/Languages/SQL/JoinSize.html"', gs_html)
        self.assertIn(f"/blob/{sha}/CslibFrontier/Current.lean#L1", gs_html)
        self.assertIn(f"/blob/{sha}/AGENTS.md#what-matters-most", gs_html)
        self.assertIn('<aside class="csf-callout">', gs_html)
        self.assertIn("&lt;!-- worked-example --&gt;", gs_html)
        cmd_html = (self.docs / "workflows/commands.html").read_text()
        self.assertIn("<code>rg &#x27;a|b&#x27;</code>", cmd_html)
        assump_html = (self.docs / "workflows/assumptions.html").read_text()
        self.assertIn(
            'href="../CslibFrontier/Crypto/DH.html#Cslib.Crypto.PrimeOrderGroupFamily.DDH"',
            assump_html,
        )

        # Unified search index covers all sources and rejects unsafe/missing entries.
        search_entries = json.loads((self.docs / "site-search.json").read_text())
        self.assertEqual(len(search_entries), summary["search_entries"])
        by_title = {row["title"]: row for row in search_entries}
        self.assertEqual(by_title["cslib-frontier Home"]["kind"], "Page")
        self.assertEqual(by_title["cslib-frontier Home"]["url"], "")
        self.assertIn('<link rel="icon" href="../favicon.svg">', gs_html)
        self.assertEqual(by_title["Cook–Levin: SAT is NP-complete"]["kind"], "Result")
        self.assertEqual(by_title["RFC 9497 — OPRF, VOPRF & POPRF"]["kind"], "Result")
        self.assertEqual(
            by_title["RFC 9497 — OPRF, VOPRF & POPRF"]["url"],
            "viz/standards.html#s=ietf-cfrg-rfc-9497",
        )
        self.assertEqual(by_title["NIST FIPS 203 — KEM"]["kind"], "Result")
        self.assertEqual(
            by_title["NIST FIPS 203 — KEM"]["url"],
            "viz/standards.html#s=nist-fips-203",
        )
        # No duplicate entry for RFC 9497 (from both viz/search-index.json and viz/standards.html)
        self.assertEqual(
            sum(1 for row in search_entries if row["url"] == "viz/standards.html#s=ietf-cfrg-rfc-9497"),
            1,
        )
        # No duplicate page entry for viz/standards.html
        self.assertNotIn("Cryptographic Standards Explorer", by_title)
        self.assertEqual(by_title["SQL Query Semantics"]["kind"], "Guide")
        self.assertEqual(by_title["NP"]["kind"], "Class")
        self.assertEqual(
            by_title["P ⊆ NP"]["url"],
            "CslibFrontier/Complexity/Classes.html#Cslib.Complexity.P_subset_NP",
        )
        self.assertEqual(
            by_title["PrimeOrderGroupFamily.DDH"]["url"],
            "CslibFrontier/Crypto/DH.html#Cslib.Crypto.PrimeOrderGroupFamily.DDH",
        )
        self.assertEqual(
            by_title["UnindexedCustomHard"]["url"],
            "workflows/assumptions.html#assumption-unindexedcustomhard",
        )
        self.assertEqual(by_title["SAT → 3-SAT"]["url"], "maps/reductions.html#sat-3sat")
        self.assertEqual(by_title["SQL NULL & Join Sandbox"]["url"], "playground/sql.html")
        self.assertFalse(any(row["kind"] == "Textbook" for row in search_entries))
        tb_entries = json.loads((self.docs / "site-search-textbooks.json").read_text())
        self.assertEqual(len(tb_entries), summary["textbook_search_entries"])
        self.assertTrue(tb_entries and all(row["kind"] == "Textbook" for row in tb_entries))
        self.assertIn("2.10", " ".join(row["title"] for row in tb_entries))
        for bad in ("Rejected external", "Rejected traversal", "Missing target"):
            self.assertNotIn(bad, by_title)
        for row in (*search_entries, *tb_entries):
            self.assertFalse(row["url"].startswith("/"), row)
            self.assertTrue(site_shell.doc_exists(self.docs, row["url"]), row)

        # Repeated site_shell execution is byte-for-byte idempotent.
        before = {
            p.relative_to(self.docs).as_posix(): p.read_bytes()
            for p in sorted(self.docs.rglob("*")) if p.is_file()
        }
        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
        after = {
            p.relative_to(self.docs).as_posix(): p.read_bytes()
            for p in sorted(self.docs.rglob("*")) if p.is_file()
        }
        self.assertEqual(before, after)

    def test_optional_subsites_graceful_fallback_and_dynamic_activation(self):
        sha = self.seed_minimal_repo_and_docs(include_maps=False, include_playground=False)
        shutil.copytree(self.root / "tools/stats/_site", self.docs / "stats")
        self.write(self.docs / "index.html", "<html><head><title>Index</title></head><body></body></html>")
        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
        home_without = (self.docs / "index.html").read_text()
        self.assertNotIn('href="maps/"', home_without)
        self.assertNotIn('href="playground/"', home_without)
        # Fallback metrics populate from declaration-data.bmp, stats/data.json and references.bib.
        self.assertIn("Kernel-checked theorems", home_without)
        self.assertIn("2.44M lines of Lean code", home_without)
        self.assertIn("Cited sources", home_without)

        # Adding maps/ and playground/ later updates nav links cleanly on re-run.
        self.write(self.docs / "maps/index.html", "<html><head><title>Maps</title></head><body></body></html>")
        self.write(self.docs / "playground/index.html", "<html><head><title>Play</title></head><body></body></html>")
        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
        home_with = (self.docs / "index.html").read_text()
        self.assertIn('href="./maps/"', home_with)
        self.assertIn('href="./playground/"', home_with)
        api_with = (self.docs / "api.html").read_text()
        self.assertEqual(api_with.count('id="csf-topbar"'), 1)
        self.assertIn('href="./maps/"', api_with)
        self.assertIn('href="./playground/"', api_with)

    def test_repository_maintained_workflows_render_with_valid_links_and_anchors(self):
        self.write(self.docs / "index.html", "<html><head><title>Index</title></head><body></body></html>")
        self.write(self.docs / "search.html", "<html><head><title>Search</title></head><body></body></html>")
        for sub in ("guide", "viz", "stats", "class-inclusions"):
            self.write(self.docs / sub / "index.html", "<html><head></head><body></body></html>")
        self.write(self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE, json.dumps({
            "source": "published", "pages": [], "anchors": {},
        }))
        summary = site_shell.build_site_shell(
            self.docs, repo=REPO_ROOT, sha="7c6e4e4f6b551cf61d54bfb2d9222c161e7fe30e",
        )
        self.assertEqual(summary["workflow_pages"], len(site_shell.WORKFLOW_SPECS))
        self.assertTrue((self.docs / "workflows/probabilistic-workflows.html").is_file())
        # Intra-workflow links to probabilistic-workflows.md resolve locally under /workflows/.
        self.assertIn(
            'href="probabilistic-workflows.html"',
            (self.docs / "workflows/index.html").read_text(encoding="utf-8"),
        )
        check_docs.check_internal_links(self.docs)

        # Every local anchor between rendered workflow pages resolves.
        wf_dir = self.docs / "workflows"
        anchor_map = {
            p.name: set(re.findall(r'id="([^"]*)"', p.read_text(encoding="utf-8")))
            for p in wf_dir.glob("*.html")
        }
        for page in sorted(wf_dir.glob("*.html")):
            markup = check_docs.strip_non_markup(page.read_text(encoding="utf-8"))
            for href in re.findall(r'<a[^>]+href="([^"]*)"', markup):
                if href.startswith("#"):
                    self.assertIn(href[1:], anchor_map[page.name], f"{page.name}: {href}")
                elif not href.startswith(("http://", "https://", "../", "./", "/")) and "#" in href:
                    target_name, _, frag = href.partition("#")
                    self.assertIn(target_name, anchor_map, f"{page.name}: {href}")
                    self.assertIn(frag, anchor_map[target_name], f"{page.name}: {href}")

    def test_sibling_pr_contracts_url_schemes_verso_dark_mode_and_flagship_precision(self):
        sha = "7c6e4e4f6b551cf61d54bfb2d9222c161e7fe30e"
        self.write(self.docs / "index.html", "<html><head><title>Index</title></head><body></body></html>")
        self.write(self.docs / "search.html", "<html><head><title>Search</title></head><body></body></html>")
        # class-inclusions with data-* attributes on <th scope="row"> plus search-index.json (#9578)
        self.write(
            self.docs / "class-inclusions/index.html",
            '<!doctype html><html lang="en"><head><title>Classes</title></head><body>'
            '<table><tbody>'
            '<tr><th scope="row" data-cls="P" data-fam="uniform">P</th></tr>'
            '<tr><th scope="row" data-cls="NP" data-fam="uniform">NP</th></tr>'
            '<tr><th scope="row" data-cls="P^#P" data-fam="counting">P^#P</th></tr>'
            "</tbody></table></body></html>",
        )
        self.write(
            self.docs / "class-inclusions/search-index.json",
            json.dumps([
                {
                    "title": "NP (NP)",
                    "kind": "complexity-class",
                    "subtitle": "Nondeterministic polynomial time",
                    "url": "/class-inclusions/index.html#tab=uniform&cls=NP",
                    "keywords": ["uniform", "karp"],
                },
                {
                    "title": "P^#P (PWithSharpPOracle)",
                    "kind": "complexity-class",
                    "subtitle": "Polynomial time with a #P oracle",
                    "url": "/class-inclusions/index.html#tab=counting&cls=PWithSharpPOracle",
                    "keywords": ["counting"],
                },
                {
                    "title": "Σ₂ᵖ (Sigma2P)",
                    "kind": "complexity-class",
                    "subtitle": "Second level of PH",
                    "url": "/class-inclusions/index.html#tab=ph&cls=Sigma2P",
                    "keywords": ["ph"],
                },
                {
                    "title": "P ⊊ EXP",
                    "kind": "separation",
                    "subtitle": "Time hierarchy theorem",
                    "url": "/class-inclusions/#sep=P-EXP",
                    "keywords": ["hierarchy"],
                },
            ]),
        )
        # playground search-index.json with list keywords and lowercase kind (#9574)
        self.write(
            self.docs / "playground/index.html",
            '<!doctype html><html lang="en"><head><title>Playgrounds</title></head><body></body></html>',
        )
        self.write(
            self.docs / "playground/search-index.json",
            json.dumps([{
                "title": "CDCL + LRAT Checker",
                "kind": "playground",
                "subtitle": "Clause learning sandbox",
                "url": "/playground/#cdcl",
                "keywords": ["playground", "sat", "lrat"],
            }]),
        )
        # maps search-index.json with all domain-specific lowercase kinds (#9578)
        self.write(
            self.docs / "maps/index.html",
            '<!doctype html><html lang="en"><head><title>Maps</title></head><body></body></html>',
        )
        domain_kinds = (
            ("3-SAT", "problem", "Map"),
            ("encCNF", "encoding", "Map"),
            ("ElGamal", "crypto-scheme", "Map"),
            ("DecisionLWE", "crypto-assumption", "Assumption"),
            ("Hopcroft–Karp", "algorithm", "Map"),
            ("Word RAM", "model", "Map"),
            ("PCP Blueprint", "blueprint", "Map"),
            ("Exercise 4.2 Fix", "errata", "Map"),
        )
        self.write(
            self.docs / "maps/search-index.json",
            json.dumps([
                {
                    "title": title,
                    "kind": raw_kind,
                    "subtitle": f"Entry for {raw_kind}",
                    "url": f"/maps/#{raw_kind}",
                    "keywords": ["domain", raw_kind + "-tag"],
                }
                for title, raw_kind, _ in domain_kinds
            ]),
        )
        # Workflow scheme allowlist (http/https/mailto allowed; javascript/data/file/// stripped)
        self.write(
            self.root / "manual/workflows/index.md",
            "# Scheme check\n\n"
            "Keep [web](https://example.org/doc), [plain](http://example.org/), and "
            "[mail](mailto:maintainers@example.org). "
            "Drop [js](javascript:alert(1)), [data](data:text/html,hi), "
            "[file](file:///etc/passwd), and [proto](//evil.example/p).\n",
        )

        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)

        # All 4 classes (P, NP, P^#P from <th scope="row">, Σ₂ᵖ from JSON) counted once without
        # double-counting `"NP (NP)"` or `"P^#P (PWithSharpPOracle)"`.
        home = (self.docs / "index.html").read_text(encoding="utf-8")
        self.assertIn('<span class="csf-metric-val">4</span><span class="csf-metric-lbl">Complexity classes mapped</span>', home)

        entries = json.loads((self.docs / "site-search.json").read_text(encoding="utf-8"))
        by_title: dict[str, list[dict[str, str]]] = {}
        for row in entries:
            by_title.setdefault(row["title"], []).append(row)
            self.assertNotIn("['", row["keywords"], row)

        # `"NP (NP)"` and `"P^#P (PWithSharpPOracle)"` keep their deep-linked JSON entries and
        # suppress redundant bare `"NP"` / `"P^#P"` rows, while un-indexed `"P"` still falls back.
        self.assertNotIn("NP", by_title)
        self.assertNotIn("P^#P", by_title)
        self.assertEqual(len(by_title["NP (NP)"]), 1)
        self.assertEqual(by_title["NP (NP)"][0]["kind"], "Class")
        self.assertEqual(by_title["NP (NP)"][0]["url"], "class-inclusions/index.html#tab=uniform&cls=NP")
        self.assertIn("uniform karp complexity-class complexity class", by_title["NP (NP)"][0]["keywords"])
        self.assertEqual(by_title["P^#P (PWithSharpPOracle)"][0]["kind"], "Class")
        self.assertEqual(by_title["P"][0]["kind"], "Class")
        self.assertEqual(by_title["Σ₂ᵖ (Sigma2P)"][0]["kind"], "Class")
        self.assertEqual(by_title["P ⊊ EXP"][0]["kind"], "Class")
        self.assertIn("separation", by_title["P ⊊ EXP"][0]["keywords"])

        pg = by_title["CDCL + LRAT Checker"][0]
        self.assertEqual(pg["kind"], "Playground")
        self.assertEqual(pg["keywords"], "playground sat lrat")

        for title, raw_kind, expected_kind in domain_kinds:
            hit = by_title[title][0]
            self.assertEqual(hit["kind"], expected_kind, title)
            self.assertIn(raw_kind, hit["keywords"], title)
            self.assertIn(f"domain {raw_kind}-tag", hit["keywords"], title)

        # Workflow scheme filtering
        wf_html = (self.docs / "workflows/index.html").read_text(encoding="utf-8")
        self.assertIn('href="https://example.org/doc"', wf_html)
        self.assertIn('href="http://example.org/"', wf_html)
        self.assertIn('href="mailto:maintainers@example.org"', wf_html)
        for forbidden in ("javascript:", "data:", "file://", "//evil.example"):
            self.assertNotIn(forbidden, wf_html)

        # CSS covers Verso dark mode (explicit + prefers-color-scheme), subsite/viz sticky offsets,
        # and docgen h5/h6/a/li fragment offsets; JS handles offline search index failures.
        css = (self.docs / "site-shell.css").read_text(encoding="utf-8")
        for needle in (
            'html[data-csf-surface="verso"]:not([data-theme="light"])',
            'html[data-csf-surface="verso"][data-theme="dark"]',
            "--verso-text-color: var(--csf-ink);",
            "--verso-code-color: var(--csf-ink);",
            "--verso-toc-background-color: var(--csf-surface);",
            "--verso-tooltip-bg-color: var(--csf-raised);",
            "--verso-tactic-state-bg-color: var(--csf-raised);",
            "main a:not(.hl.lean a)",
            "#toc .split-toc label.toggle-split-toc::before",
            'html[data-csf-surface="subsite"] header.top',
            "@media (min-width: 901px)",
            "@media (min-width: 921px)",
            'html[data-csf-surface="docgen"] :is(a[id], li[id])',
        ):
            self.assertIn(needle, css)
        js = (self.docs / "site-shell.js").read_text(encoding="utf-8")
        self.assertIn('indexState = "error"', js)
        self.assertIn("Search index unavailable", js)

        # Flagship card precision matches registered statements and citations.
        by_id = {f["result_id"]: f for f in site_shell.FLAGSHIP_SPECS if f["result_id"]}
        self.assertIn("odd prime p", by_id["constant-depth-mod-p"]["title"])
        self.assertEqual(by_id["constant-depth-mod-p"]["source"], "Razborov1987 · Smolensky1987")
        self.assertEqual(
            by_id["abstract-dpll-learning-correctness"]["title"],
            "Final states of abstract DPLL with learning decide satisfiability",
        )

    def test_docs_and_class_inclusions_workflows_order_and_optional_subsites(self):
        docs_yml = (REPO_ROOT / ".github/workflows/docs.yml").read_text(encoding="utf-8")
        ci_yml = (REPO_ROOT / ".github/workflows/class_inclusions.yml").read_text(encoding="utf-8")

        # Verify assembly pipeline order in docs.yml.
        ordered_markers = [
            "- name: Build the guide",
            "run: python3 scripts/check_docs.py --trim-only",
            "- name: Add the guide to the site",
            "- name: Add source history dashboard to the site",
            "- name: Add codebase visualizations to the site",
            "- name: Add class inclusion tables to the site",
            "- name: Add optional interactive maps and playgrounds",
            "- name: Add the not-found page",
            "- name: Assemble site landing page, navigation, search and workflows",
            "run: python3 scripts/check_docs.py --guide",
            "- name: Save Guide dependency builds",
            "- name: Check published size",
            "- name: Sync site to external object storage",
        ]
        positions = [docs_yml.index(marker) for marker in ordered_markers]
        self.assertEqual(positions, sorted(positions))
        self.assertNotIn("--trim --guide", docs_yml)
        self.assertIn("vars.DOCS_DEPLOY_TARGET == 's3'", docs_yml)
        self.assertIn("vars.DOCS_PAGES_DISABLE != 'true'", docs_yml)
        self.assertIn("aws \"${endpoint_args[@]}\" s3 sync", docs_yml)
        self.assertIn("--results-json", docs_yml)

        # Verify class_inclusions.yml triggers and test commands.
        for expected in (
            "tools/class_inclusions/**",
            "scripts/check_docs.py",
            ".github/workflows/docs.yml",
            "unittest discover -s tools/class_inclusions",
        ):
            self.assertIn(expected, ci_yml)

    def test_search_dedup_textbook_anchors_list_daily_rows_and_shell_polish(self):
        sha = "7c6e4e4f6b551cf61d54bfb2d9222c161e7fe30e"
        self.write(self.docs / "index.html", "<html><head><title>Index</title></head><body></body></html>")
        self.write(self.docs / "search.html", "<html><head><title>Search</title></head><body></body></html>")
        self.write(
            self.docs / "viz/index.html",
            '<!doctype html><html><head><title>Viz</title></head><body>'
            '<script id="data" type="application/json">'
            + json.dumps({
                "meta": {"sha": sha, "time": 1795921600, "repoUrl": site_shell.DEFAULT_REPO_URL},
                "headline": {"theorems": 150000, "definitions": 60000},
                "daily": {"rows": [{"modules": 11606, "lib_code": 2657798}]},
            })
            + "</script></body></html>",
        )
        self.write(
            self.docs / "viz/results.html",
            '<!doctype html><html><head><title>Results</title></head><body>'
            '<script id="data" type="application/json">'
            + json.dumps({"results": {"results": [{"id": "r1", "title": "Main", "theorems": []}]}})
            + "</script></body></html>",
        )
        tb_rows = [
            [f"1.{i}", 1, f"Item {i}", "Covered", "Covered", i, [], []]
            for i in range(1000)
        ] + [
            ["2.1", 2, "Open item", "Not located", "Not located", 1001, [], []],
            ["2.2", 2, "Skip drill", "Not reusable", "Not reusable", 1002, [], []],
        ]
        self.write(
            self.docs / "viz/textbooks.html",
            '<!doctype html><html><head><title>Books</title></head><body>'
            '<script id="data" type="application/json">'
            + json.dumps({"textbooks": {"books": [{"key": "arora-barak", "title": "Arora–Barak (2007)", "rows": tb_rows}]}})
            + "</script></body></html>",
        )
        self.write(
            self.docs / "viz/search-index.json",
            json.dumps([
                {"title": "Observatory Briefing", "kind": "Page", "subtitle": "dup", "url": "viz/index.html"},
                {"title": "Registered Results Explorer", "kind": "Page", "subtitle": "dup", "url": "viz/results.html"},
                {"title": "Codebase Chart Gallery", "kind": "Page", "subtitle": "keep", "url": "viz/index.html#charts"},
            ]),
        )
        self.write(self.docs / "maps/index.html", "<html><head><title>Maps</title></head><body></body></html>")
        self.write(self.docs / "maps/crypto.html", "<html><head><title>Crypto</title></head><body></body></html>")
        self.write(
            self.docs / "maps/search-index.json",
            json.dumps([
                {
                    "title": "PrimeOrderGroupFamily.DDH",
                    "kind": "crypto-assumption",
                    "subtitle": "standard",
                    "url": "maps/crypto.html#mode=assumptions&id=PrimeOrderGroupFamily.DDH",
                },
            ]),
        )
        self.write(
            self.root / "manual/programs-crypto-and-probability/assumptions.md",
            "# Assumptions\n\n## Group\n\n| Assumption | Status | Source |\n|---|---|---|\n"
            "| `PrimeOrderGroupFamily.DDH` | standard | [BS23] |\n"
            "| `OnlyInManual` | novel | — |\n",
        )
        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)

        home = (self.docs / "index.html").read_text(encoding="utf-8")
        self.assertIn("11,606", home)
        self.assertIn("2.66M lines of Lean code", home)
        self.assertIn("1,000/1,001 formalizable textbook items covered", home)
        self.assertIn("Explore Results &amp; Books", home)
        self.assertNotIn("IETF/CFRG, NIST, and C2SP cryptographic standards", home)

        entries = json.loads((self.docs / "site-search.json").read_text(encoding="utf-8"))
        titles = [r["title"] for r in entries]
        self.assertIn("cslib-frontier Home", titles)
        self.assertNotIn("Observatory Briefing", titles)
        self.assertNotIn("Registered Results Explorer", titles)
        self.assertIn("Codebase Chart Gallery", titles)
        ddh_rows = [r for r in entries if r["kind"] == "Assumption" and r["title"] == "PrimeOrderGroupFamily.DDH"]
        self.assertEqual(len(ddh_rows), 1)
        self.assertEqual(ddh_rows[0]["url"], "maps/crypto.html#mode=assumptions&id=PrimeOrderGroupFamily.DDH")
        self.assertTrue(any(r["kind"] == "Assumption" and r["title"] == "OnlyInManual" for r in entries))
        self.assertFalse(any(r["kind"] == "Textbook" for r in entries))
        tb_entries = json.loads((self.docs / "site-search-textbooks.json").read_text(encoding="utf-8"))
        self.assertTrue(tb_entries and all(r["kind"] == "Textbook" for r in tb_entries))
        tb_open = next(r for r in tb_entries if "2.1: Open item" in r["title"])
        self.assertEqual(tb_open["url"], "viz/textbooks.html#book=arora-barak&q=2.1")

        css = (self.docs / "site-shell.css").read_text(encoding="utf-8")
        self.assertIn("white-space: nowrap;\n  flex: none;", css)
        self.assertNotIn('html[data-csf-surface="stats"][data-theme="light"]', css)
        js = (self.docs / "site-shell.js").read_text(encoding="utf-8")
        self.assertIn("MutationObserver", js)
        self.assertIn("ev.stopPropagation();", js)
        self.assertIn('indexState !== "ready"', js)
        self.assertIn("site-search-textbooks.json", js)
        self.assertIn("Searching textbook audit…", js)
        self.assertIn('textbooksState !== "loading"', js)
        self.assertIn("activeIdx = kept >= 0 ? kept : 0;", js)
        self.assertIn("localStorage.setItem('theme',t)", home)

        # Rebuilding with no textbook entries removes the stale site-search-textbooks.json split.
        (self.docs / "viz/textbooks.html").unlink()
        rebuild = site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
        self.assertEqual(rebuild["textbook_search_entries"], 0)
        self.assertFalse((self.docs / "site-search-textbooks.json").exists())

    def test_citation_metadata_topbar_button_and_bibtex_exporter(self):
        sha = "7c6e4e4f6b551cf61d54bfb2d9222c161e7fe30e"
        self.write(
            self.root / "CITATION.cff",
            (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8"),
        )
        self.write(self.docs / "index.html", "<html><head><title>Index</title></head><body></body></html>")
        self.write(self.docs / "search.html", "<html><head><title>Search</title></head><body></body></html>")
        self.write(
            self.docs / "viz/index.html",
            '<!doctype html><html><head><title>Viz</title></head><body>'
            '<script id="data" type="application/json">'
            + json.dumps({
                "meta": {"sha": sha, "time": 1795921600, "repoUrl": site_shell.DEFAULT_REPO_URL},
                "headline": {"theorems": 100, "definitions": 50},
            })
            + "</script></body></html>",
        )
        self.write(self.docs / "guide/SQL/index.html", "<html><head><title>SQL</title></head><body><main><h1>SQL Query Semantics</h1></main></body></html>")

        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)

        meta = json.loads((self.docs / "site-meta.json").read_text(encoding="utf-8"))
        self.assertEqual(meta["title"], "cslib-frontier")
        self.assertEqual(meta["author"], "The cslib-frontier contributors")
        self.assertEqual(meta["siteUrl"], "https://www.cslib.io/cslib-frontier/")
        self.assertEqual(meta["repoUrl"], "https://github.com/cslib-community/cslib-frontier")
        self.assertEqual(meta["sha"], sha)
        self.assertRegex(meta["buildDate"], r"^\d{4}-\d{2}-\d{2}$")

        home = (self.docs / "index.html").read_text(encoding="utf-8")
        self.assertIn("data-csf-open-cite", home)
        self.assertIn(f'data-csf-sha="{sha}"', home)
        self.assertIn(f'data-csf-date="{meta["buildDate"]}"', home)
        self.assertIn(f'/blob/{sha}/CITATION.cff">CITATION.cff</a>', home)

        guide = (self.docs / "guide/SQL/index.html").read_text(encoding="utf-8")
        self.assertIn("data-csf-open-cite", guide)
        self.assertIn(f'data-csf-sha="{sha}"', guide)

        css = (self.docs / "site-shell.css").read_text(encoding="utf-8")
        self.assertIn(".csf-cite-btn", css)
        self.assertIn(".csf-cite-label", css)

        shell_js = (self.docs / "site-shell.js").read_text(encoding="utf-8")
        self.assertIn("site-cite.js", shell_js)
        self.assertIn("data-csf-open-cite", shell_js)

        cite_js = (self.docs / "site-cite.js").read_text(encoding="utf-8")
        self.assertIn("window.__csfCite =", cite_js)
        self.assertIn("application/x-bibtex;charset=utf-8", cite_js)
        self.assertIn("author       = {{", cite_js)
        self.assertIn('"_": "\\\\_"', cite_js)
        self.assertIn(r'"\u2286": "\\subseteq "', cite_js)
        self.assertIn("window.__csfCiteContext", cite_js)

        # Re-running build_site_shell is byte-for-byte idempotent.
        before = {
            p.relative_to(self.docs).as_posix(): p.read_bytes()
            for p in sorted(self.docs.rglob("*")) if p.is_file()
        }
        site_shell.build_site_shell(self.docs, repo=self.root, sha=sha)
        after = {
            p.relative_to(self.docs).as_posix(): p.read_bytes()
            for p in sorted(self.docs.rglob("*")) if p.is_file()
        }
        self.assertEqual(after, before)

    def test_site_cite_js_bibtex_escaping_and_key_distinctness(self):
        node = shutil.which("node")
        gjs = shutil.which("gjs")
        if not node and not gjs:
            self.skipTest("neither node nor gjs is installed")

        zoo_classes = sorted(load_class_inclusions_builder().CLASS_META.keys())
        harness = (
            "const window = {};\n"
            "const document = { addEventListener() {} };\n"
            + site_shell.SITE_CITE_JS
            + "\nconst { escapeBibTeX, makeKey, buildBibTeX } = window.__csfCite;\n"
            "function eq(actual, expected, label) {\n"
            "  if (actual !== expected) {\n"
            "    throw new Error(label + ': expected ' + JSON.stringify(expected) + ', got ' + JSON.stringify(actual));\n"
            "  }\n"
            "}\n"
            'eq(escapeBibTeX("fourierCoeff\\u2097"), "fourierCoeff$_l$", "subscript l");\n'
            'eq(escapeBibTeX("inner\\u2097_nondegenerate"), "inner$_l$\\\\_nondegenerate", "subscript l + underscore");\n'
            'eq(escapeBibTeX("\\u03a3\\u2096\\u1d56"), "$\\\\Sigma_k^p$", "Sigma_k^p");\n'
            'eq(escapeBibTeX("permanent_toBlocks\\u2082\\u2082_rootedMul"), "permanent\\\\_toBlocks$_{22}$\\\\_rootedMul", "multi-digit sub");\n'
            'eq(escapeBibTeX("blk\\u2081\\u2082"), "blk$_{12}$", "blk12");\n'
            'eq(escapeBibTeX("x\\u2084\\u2089"), "x$_{49}$", "x49");\n'
            'eq(escapeBibTeX("x\\u00b9\\u00b2"), "x$^{12}$", "multi-digit sup");\n'
            'eq(escapeBibTeX("x\\u2081\\u00b9\\u2082"), "x$_1^1{}_2$", "alternating sub sup sub");\n'
            'eq(escapeBibTeX("VP\\u0304"), "V\\\\={P}", "VP bar");\n'
            'eq(escapeBibTeX("\\u2203\\u211d"), "$\\\\exists \\\\mathbb{R}$", "exists R");\n'
            'eq(escapeBibTeX("\\u03a3\\u2082\\u1d56 \\u2286 \\u03a0\\u2082\\u1d56"), "$\\\\Sigma_2^p$ $\\\\subseteq$ $\\\\Pi_2^p$", "relation");\n'
            'eq(makeKey("cslib_frontier", "class_\\u03a3\\u2082\\u1d56"), "cslib_frontier_class_sigma_2p", "Sigma2p key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u03a0\\u2082\\u1d56"), "cslib_frontier_class_pi_2p", "Pi2p key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u0394\\u2082\\u1d56"), "cslib_frontier_class_delta_2p", "Delta2p key");\n'
            'eq(makeKey("cslib_frontier", "class_P"), "cslib_frontier_class_p", "P key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u2295P"), "cslib_frontier_class_parity_p", "ParityP key");\n'
            'eq(makeKey("cslib_frontier", "class_VP"), "cslib_frontier_class_vp", "VP key");\n'
            'eq(makeKey("cslib_frontier", "class_VP\\u0304"), "cslib_frontier_class_vp_bar", "VP bar key");\n'
            'eq(makeKey("cslib_frontier", "class_SO"), "cslib_frontier_class_so", "SO key");\n'
            'eq(makeKey("cslib_frontier", "class_SO\\u2203"), "cslib_frontier_class_so_exists", "SO exists key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u03a3\\u2082\\u00b9"), "cslib_frontier_class_sigma_21", "Sigma21 key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u03a0\\u2082\\u00b9"), "cslib_frontier_class_pi_21", "Pi21 key");\n'
            'eq(makeKey("cslib_frontier", "class_\\u03a3\\u2082\\u1d56_vs_\\u03a0\\u2082\\u1d56"), "cslib_frontier_class_sigma_2p_vs_pi_2p", "relation key");\n'
            'eq(makeKey("cslib_frontier", "class_P_vs_\\u2295P"), "cslib_frontier_class_p_vs_parity_p", "P vs ParityP key");\n'
            'if (makeKey("cslib_frontier", "fourierCoeff\\u2097") === makeKey("cslib_frontier", "fourierCoeff\\u2096")) {\n'
            '  throw new Error("fourierCoeff_l collided with fourierCoeff_k");\n'
            "}\n"
            f"const zooClasses = {json.dumps(zoo_classes)};\n"
            "const seen = new Map();\n"
            "for (const cls of zooClasses) {\n"
            '  const k = makeKey("cslib_frontier", "class_" + cls);\n'
            '  if (seen.has(k)) throw new Error("zoo citekey collision: " + cls + " vs " + seen.get(k) + " -> " + k);\n'
            "  seen.set(k, cls);\n"
            "}\n"
            'const bib = buildBibTeX({ key: makeKey("cslib_frontier", "permanent_toBlocks\\u2082\\u2082_rootedMul"), title: "permanent_toBlocks\\u2082\\u2082_rootedMul (cslib-frontier)", url: "https://www.cslib.io/cslib-frontier/" }, {});\n'
            'if (!bib.includes("permanent\\\\_toBlocks$_{22}$\\\\_rootedMul")) throw new Error("bad bib: " + bib);\n'
        )
        with tempfile.NamedTemporaryFile("w", suffix=".js", encoding="utf-8", delete=True) as tf:
            tf.write(harness)
            tf.flush()
            if node:
                proc = subprocess.run([node, tf.name], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
            if gjs:
                proc = subprocess.run([gjs, tf.name], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)

    def test_load_bibliography_keys_includes_repo_shards_with_docs_bib(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            docs, repo = Path(tmp) / "docs", Path(tmp) / "repo"
            docs.mkdir()
            (repo / "bib").mkdir(parents=True)
            (docs / "references.bib").write_text("@book{DocsKey2020,\n}\n", encoding="utf-8")
            (repo / "bib" / "shard.bib").write_text("@article{ShardKey2026,\n}\n", encoding="utf-8")
            self.assertEqual(
                site_shell.load_bibliography_keys(docs, repo),
                {"DocsKey2020", "ShardKey2026"},
            )


if __name__ == "__main__":
    unittest.main()
