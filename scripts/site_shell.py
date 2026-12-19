#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Assemble the cslib-frontier landing page, shared navigation, search index and workflow pages.

Usage:
  python3 scripts/site_shell.py [--docs DIR] [--repo DIR] [--sha COMMIT]

Runs on an assembled documentation directory (after `doc-gen4`, `guide/`, `viz/`, `stats/`,
`class-inclusions/`, and optional `maps/` or `playground/` outputs are in place). Standard library
only (Python 3.11+), zero external runtime dependencies, and idempotent across repeated runs.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import html
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
from urllib.parse import quote, unquote, urlsplit

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from check_docs import API_DOCS_URL, effective_page_dir


ROOT = SCRIPTS_DIR.parent
DEFAULT_DOCS = ROOT / "docbuild/.lake/build/doc"
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
UPSTREAM_CSLIB_URL = "https://github.com/leanprover/cslib"
NAMESPACE_URL = "https://namespace.so/github-actions/?utm_source=oss&utm_campaign=cslib"
NAMESPACE_BADGE_URL = "https://namespace.so/oss/badge.svg"
NEW_IDEA_URL = (
    f"{DEFAULT_REPO_URL}/issues/new"
    "?body=I%27d+like+to+see+...%0A%0AA+source+or+example+is+..."
)

SHELL_HEAD_START = "<!-- csf-shell-head -->"
SHELL_HEAD_END = "<!-- /csf-shell-head -->"
SHELL_BAR_START = "<!-- csf-shell-bar -->"
SHELL_BAR_END = "<!-- /csf-shell-bar -->"
NAVBAR_SITE_START = "<!-- csf-navbar-site -->"
NAVBAR_SITE_END = "<!-- /csf-navbar-site -->"

SHELL_HEAD_BLOCK_RE = re.compile(
    re.escape(SHELL_HEAD_START) + r".*?" + re.escape(SHELL_HEAD_END),
    re.DOTALL,
)
SHELL_BAR_BLOCK_RE = re.compile(
    re.escape(SHELL_BAR_START) + r".*?" + re.escape(SHELL_BAR_END),
    re.DOTALL,
)
NAVBAR_SITE_BLOCK_RE = re.compile(
    re.escape(NAVBAR_SITE_START) + r".*?" + re.escape(NAVBAR_SITE_END),
    re.DOTALL,
)
DATA_JSON_RE = re.compile(
    r'<script\s+id="data"\s+type="application/json">(.*?)</script>',
    re.DOTALL,
)
ID_ATTR_RE = re.compile(r'id="([^"]*)"')
TITLE_RE = re.compile(r"<title>(.*?)</title>", re.IGNORECASE | re.DOTALL)
BIB_ENTRY_RE = re.compile(r"^\s*@\w+\s*\{\s*([^,\s]+)\s*,", re.MULTILINE)
FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
REF_DEF_RE = re.compile(r"^ {0,3}\[([^\]]+)\]:\s*<?([^\s>]+)>?\s*$")
HEADING_RE = re.compile(r"^ {0,3}(#{1,6})\s+(.+?)\s*#*\s*$")
HR_RE = re.compile(r"^(?: {0,3}[-*_][ \t]*){3,}$")
TABLE_SEP_RE = re.compile(r"^\s*\|?(?:\s*:?-{3,}:?\s*\|)+\s*:?-{3,}:?\s*\|?\s*$")
LIST_ITEM_RE = re.compile(r"^( *)([-+*]|[0-9]{1,9}[.)])[ \t]+(.*)$")
ALERT_RE = re.compile(r"^\[!(NOTE|TIP|IMPORTANT|WARNING|CAUTION)\]\s*(.*)$", re.IGNORECASE)
CODE_SPAN_RE = re.compile(r"(`+)(.+?)\1", re.DOTALL)
HTML_ANCHOR_RE = re.compile(r'<a\s+id=["\']([^"\']+)["\']\s*>\s*</a>', re.IGNORECASE)
REF_LINK_RE = re.compile(r"\[([^\[\]]+)\]\[([^\[\]\n]*)\]")

DOCGEN_SHELL_PAGES = (
    "api.html",
    "search.html",
    "foundational_types.html",
    "tactics.html",
    "references.html",
)

# (output filename under workflows/, repo-relative source path, short nav title, group)
WORKFLOW_SPECS: tuple[tuple[str, str, str, str], ...] = (
    ("index.html", "manual/workflows/index.md", "Overview & reading route", "Start here"),
    ("getting-started.html", "manual/workflows/getting-started.md", "Get oriented and build", "Workflows"),
    ("choosing-models.html", "manual/workflows/choosing-models.md", "Choose a model", "Workflows"),
    ("deterministic-workflows.html", "manual/workflows/deterministic-workflows.md", "Deterministic bounds", "Workflows"),
    (
        "probabilistic-workflows.html",
        "manual/workflows/probabilistic-workflows.md",
        "Randomized & oracle programs",
        "Workflows",
    ),
    ("finding-results.html", "manual/workflows/finding-results.md", "Find and apply a result", "Workflows"),
    ("troubleshooting.html", "manual/workflows/troubleshooting.md", "Troubleshooting", "Workflows"),
    ("contributing.html", "manual/workflows/contributing.md", "Contribute and review", "Workflows"),
    ("agent-operations.html", "manual/workflows/agent-operations.md", "Agent operations", "Workflows"),
    ("manual.html", "manual/README.md", "Operator's Manual map", "Reference & registries"),
    ("commands.html", "manual/COMMANDS.md", "Commands and vocabulary", "Reference & registries"),
    ("build.html", "manual/BUILD.md", "Build and site surfaces", "Reference & registries"),
    (
        "assumptions.html",
        "manual/programs-crypto-and-probability/assumptions.md",
        "Assumptions inventory",
        "Reference & registries",
    ),
)

# Curated cross-area flagship results. Each entry resolves via the compiled results inventory
# (`result_id`) and/or the trimmed `doc-gen4` declaration index (`decl`), and is emitted only when
# its target file and anchor exist in the assembled site.
FLAGSHIP_SPECS: tuple[dict[str, str], ...] = (
    {
        "result_id": "cook-levin",
        "decl": "Cslib.Complexity.CookLevin.SAT_npComplete",
        "title": "Cook–Levin: SAT is NP-complete",
        "area": "Complexity",
        "source": "AroraBarak09",
    },
    {
        "result_id": "pcp",
        "decl": "Cslib.Complexity.NP_eq_PCP_log",
        "title": "The PCP theorem (NP = PCP[O(log n), O(1)])",
        "area": "Complexity",
        "source": "Dinur2007",
    },
    {
        "result_id": "shamir",
        "decl": "Cslib.Complexity.IP_eq_PSPACE",
        "title": "Shamir's theorem: IP = PSPACE",
        "area": "Interactive proofs",
        "source": "Shamir1992",
    },
    {
        "result_id": "toda",
        "decl": "Cslib.Complexity.PH_subset_PWithSharpPOracle",
        "title": "Toda's theorem: PH ⊆ P^#P",
        "area": "Counting classes",
        "source": "Toda1991",
    },
    {
        "result_id": "immerman-vardi",
        "decl": "Cslib.Logic.FO.Ordered.lfpDefinable_iff_encodedLanguage_mem_P",
        "title": "Immerman–Vardi: FO(LFP) captures P on ordered structures",
        "area": "Descriptive complexity",
        "source": "Immerman1986",
    },
    {
        "result_id": "constant-depth-mod-p",
        "decl": "Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_computes_parity",
        "title": "Razborov–Smolensky: parity resists shallow MOD p circuits (odd prime p)",
        "area": "Circuit complexity",
        "source": "Razborov1987 · Smolensky1987",
    },
    {
        "result_id": "cryptography-prf",
        "decl": "Cslib.Crypto.OneWay.exists_pseudorandomFunction",
        "title": "One-way functions yield adaptively secure pseudorandom functions",
        "area": "Cryptography",
        "source": "HILL1999 · GGM1986",
    },
    {
        "result_id": "odonnell-kkl-theorem",
        "decl": "Cslib.BitString.exists_expect_sub_expect_sq_mul_log_card_div_le_influence",
        "title": "Kahn–Kalai–Linial theorem on Boolean influences",
        "area": "Boolean analysis",
        "source": "ODonnell2014",
    },
    {
        "result_id": "nash-existence",
        "decl": "Cslib.GameTheory.CostGame.exists_isMixedNash",
        "title": "Nash's theorem: mixed equilibrium existence for finite games",
        "area": "Game theory",
        "source": "Nash1951",
    },
    {
        "result_id": "abstract-dpll-learning-correctness",
        "decl": "Cslib.Algorithms.Lean.CDCL.final_of_reachable",
        "title": "Final states of abstract DPLL with learning decide satisfiability",
        "area": "SAT algorithms",
        "source": "NieuwenhuisOliverasTinelli2006",
    },
    {
        "result_id": "",
        "decl": "Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap",
        "title": "SQL equijoin row counts match streaming join size under NULL semantics",
        "area": "Languages & SQL",
        "source": "Cslib.SQL",
    },
)

GUIDE_CHAPTER_ORDER: tuple[tuple[str, str], ...] = (
    ("First-Steps", "First Steps"),
    ("SQL-Query-Semantics", "SQL Query Semantics"),
    ("NP-Completeness", "NP-Completeness"),
    ("Unweighted-Graph-Matching", "Graph Matching"),
    ("Streaming-and-Sketching", "Streaming & Sketching"),
    ("First-Order-Logic-with-Operators", "FO Logic & Operators"),
)


# ---------------------------------------------------------------------------
# Shared CSS and client script (matching tools/viz/site/viz.css tokens)
# ---------------------------------------------------------------------------

SITE_SHELL_CSS = """/* cslib-frontier shared site shell, search palette, homepage and workflows.
   Colour tokens match tools/viz/site/viz.css; namespaced with --csf-* to avoid collisions. */
:root {
  --csf-bar-h: 36px;
  --csf-plane: #f9f9f7;
  --csf-surface: #fcfcfb;
  --csf-raised: #ffffff;
  --csf-ink: #0b0b0b;
  --csf-ink2: #52514e;
  --csf-muted: #898781;
  --csf-line: #e1e0d9;
  --csf-axis: #c3c2b7;
  --csf-hover: rgba(11, 11, 11, 0.055);
  --csf-link: #256abf;
  --csf-focus: #2a78d6;
  --csf-code-bg: #f1f0ea;
  --csf-s1: #2a78d6;
  --csf-s2: #eb6834;
  --csf-s3: #1baf7a;
  --csf-s4: #eda100;
  --csf-s5: #e87ba4;
  --csf-s6: #008300;
  --csf-s7: #6250d6;
  --csf-s8: #e34948;
  --csf-shadow: 0 2px 6px rgba(11, 11, 11, 0.07), 0 12px 32px rgba(11, 11, 11, 0.12);
  --csf-font: system-ui, -apple-system, "Segoe UI", sans-serif;
  --csf-mono: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --csf-plane: #0d0d0d;
    --csf-surface: #1a1a19;
    --csf-raised: #222221;
    --csf-ink: #f0efec;
    --csf-ink2: #c3c2b7;
    --csf-muted: #898781;
    --csf-line: #2c2c2a;
    --csf-axis: #383835;
    --csf-hover: rgba(255, 255, 255, 0.07);
    --csf-link: #86b6ef;
    --csf-focus: #3987e5;
    --csf-code-bg: #232321;
    --csf-s1: #3987e5;
    --csf-s2: #d95926;
    --csf-s3: #199e70;
    --csf-s4: #c98500;
    --csf-s5: #d55181;
    --csf-s6: #0ca30c;
    --csf-s7: #9085e9;
    --csf-s8: #e66767;
    --csf-shadow: 0 2px 8px rgba(0, 0, 0, 0.45), 0 14px 36px rgba(0, 0, 0, 0.55);
  }
}
:root[data-theme="dark"] {
  --csf-plane: #0d0d0d;
  --csf-surface: #1a1a19;
  --csf-raised: #222221;
  --csf-ink: #f0efec;
  --csf-ink2: #c3c2b7;
  --csf-muted: #898781;
  --csf-line: #2c2c2a;
  --csf-axis: #383835;
  --csf-hover: rgba(255, 255, 255, 0.07);
  --csf-link: #86b6ef;
  --csf-focus: #3987e5;
  --csf-code-bg: #232321;
  --csf-s1: #3987e5;
  --csf-s2: #d95926;
  --csf-s3: #199e70;
  --csf-s4: #c98500;
  --csf-s5: #d55181;
  --csf-s6: #0ca30c;
  --csf-s7: #9085e9;
  --csf-s8: #e66767;
  --csf-shadow: 0 2px 8px rgba(0, 0, 0, 0.45), 0 14px 36px rgba(0, 0, 0, 0.55);
}

/* ---- Global top bar -------------------------------------------------------------------- */
.csf-topbar {
  position: fixed;
  top: 0;
  left: 0;
  right: 0;
  height: var(--csf-bar-h);
  z-index: 900;
  background: var(--csf-surface);
  color: var(--csf-ink);
  border-bottom: 1px solid var(--csf-line);
  font: 13px/1.2 var(--csf-font);
  box-sizing: border-box;
}
.csf-topbar *, .csf-topbar *::before, .csf-topbar *::after { box-sizing: border-box; }
.csf-topbar-inner {
  max-width: 1280px;
  height: 100%;
  margin: 0 auto;
  padding: 0 12px;
  display: flex;
  align-items: center;
  gap: 8px;
}
.csf-brand {
  font-weight: 680;
  font-size: 13.5px;
  letter-spacing: -0.01em;
  color: var(--csf-ink) !important;
  text-decoration: none !important;
  white-space: nowrap;
  padding: 4px 6px;
  border-radius: 5px;
  display: inline-flex;
  align-items: center;
  gap: 6px;
}
.csf-brand::before {
  content: "";
  width: 7px;
  height: 7px;
  border-radius: 2px;
  background: var(--csf-s1);
  flex: none;
}
.csf-brand:hover, .csf-brand[aria-current="page"] { background: var(--csf-hover); }
.csf-links {
  display: flex;
  align-items: center;
  gap: 2px;
  flex: 1;
  min-width: 0;
  overflow-x: auto;
  scrollbar-width: none;
}
.csf-links::-webkit-scrollbar { display: none; }
.csf-links a {
  color: var(--csf-ink2) !important;
  text-decoration: none !important;
  padding: 5px 8px;
  border-radius: 5px;
  white-space: nowrap;
  font-weight: 450;
}
.csf-links a:hover {
  background: var(--csf-hover);
  color: var(--csf-ink) !important;
}
.csf-links a[aria-current="page"] {
  color: var(--csf-ink) !important;
  background: var(--csf-hover);
  font-weight: 620;
}
.csf-actions {
  display: flex;
  align-items: center;
  gap: 6px;
  flex: none;
}
.csf-search-btn, .csf-theme-btn {
  appearance: none;
  border: 1px solid var(--csf-line);
  background: var(--csf-plane);
  color: var(--csf-ink2);
  border-radius: 6px;
  height: 25px;
  padding: 0 8px;
  font: 12.5px/1 var(--csf-font);
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 6px;
  white-space: nowrap;
}
.csf-search-btn:hover, .csf-theme-btn:hover {
  color: var(--csf-ink);
  border-color: var(--csf-axis);
}
.csf-search-btn kbd {
  font: 11px/1 var(--csf-mono);
  color: var(--csf-muted);
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 3px;
  padding: 1px 4px;
}
@media (max-width: 640px) {
  .csf-search-label, .csf-search-btn kbd { display: none; }
}
.csf-topbar a:focus-visible, .csf-topbar button:focus-visible,
.csf-modal button:focus-visible, .csf-modal a:focus-visible, .csf-modal input:focus-visible {
  outline: 2px solid var(--csf-focus);
  outline-offset: 2px;
}

/* ---- Surface-specific header offsets (prevent overlap across sub-sites) ----------------- */
html[data-csf-surface="home"] body,
html[data-csf-surface="workflows"] body {
  padding-top: var(--csf-bar-h);
}
html[data-csf-surface="viz"] body {
  padding-top: var(--csf-bar-h);
}
html[data-csf-surface="viz"] header.top {
  top: var(--csf-bar-h);
}
@media (min-width: 901px) {
  html[data-csf-surface="viz"] .detail {
    top: calc(72px + var(--csf-bar-h));
    max-height: calc(100vh - 90px - var(--csf-bar-h));
  }
}
html[data-csf-surface="docgen"] body > header {
  top: var(--csf-bar-h);
}
html[data-csf-surface="docgen"] body > main,
html[data-csf-surface="docgen"] body > nav {
  margin-top: calc(var(--header-height, 3em) + var(--csf-bar-h) + 1em);
}
html[data-csf-surface="docgen"] body > nav {
  height: calc(100vh - var(--header-height, 3em) - var(--csf-bar-h) - 1em);
}
html[data-csf-surface="docgen"] :is(.decl, h1[id], h2[id], h3[id], h4[id], h5[id], h6[id]) {
  scroll-margin-top: calc(var(--header-height, 3em) + var(--csf-bar-h) + 1em);
}
html[data-csf-surface="docgen"] :is(a[id], li[id]) {
  scroll-margin-top: calc(var(--header-height, 3em) + var(--csf-bar-h));
}
html[data-csf-surface="docgen"] .grid-scroll {
  max-height: calc(100vh - var(--header-height, 3em) - var(--csf-bar-h) - 2em);
}
html[data-csf-surface="verso"] {
  color-scheme: light;
}
html[data-csf-surface="verso"] body {
  background: var(--verso-background-color, #ffffff);
  color: var(--verso-text-color, #000000);
}
html[data-csf-surface="verso"] body > header {
  top: var(--csf-bar-h) !important;
}
html[data-csf-surface="verso"] .with-toc {
  margin-top: calc(var(--verso-header-height, 3rem) + var(--csf-bar-h)) !important;
}
html[data-csf-surface="verso"] .with-toc #toc,
html[data-csf-surface="verso"] .toc-resize-handle {
  top: calc(var(--verso-header-height, 3rem) + var(--csf-bar-h)) !important;
  height: calc(100dvh - var(--verso-header-height, 3rem) - var(--csf-bar-h)) !important;
}
html[data-csf-surface="verso"] #toggle-toc-click {
  top: calc(var(--csf-bar-h) + (var(--verso-header-height, 3rem) - var(--verso-burger-height, 1.25rem) - 1rem) / 2) !important;
}
html[data-csf-surface="verso"] main [id] {
  scroll-margin-top: calc(var(--verso-header-height, 3rem) + var(--csf-bar-h) + 1rem) !important;
}
@media (prefers-color-scheme: dark) {
  html[data-csf-surface="verso"]:not([data-theme="light"]) {
    color-scheme: dark;
    --verso-background-color: var(--csf-plane);
    --verso-surface-color: var(--csf-surface);
    --verso-border-color: var(--csf-line);
    --verso-muted-color: var(--csf-ink2);
    --verso-link-color: var(--csf-link);
    --verso-text-color: var(--csf-ink);
    --verso-code-color: var(--csf-ink);
    --verso-structure-color: var(--csf-ink);
    --verso-selected-color: #1f3552;
    --selected-color: var(--verso-selected-color);
    --verso-toc-background-color: var(--csf-surface);
    --verso-toc-text-color: var(--csf-ink2);
    --verso-toc-border-color: var(--csf-line);
    --verso-toc-resize-handle-color: var(--csf-axis);
    --verso-code-hover-bg-color: rgba(255, 255, 255, 0.11);
    --verso-code-info-hover-bg-color: rgba(57, 135, 229, 0.32);
    --verso-info-indicator-color: #6ea8fe;
    --verso-tooltip-info-border-color: #6ea8fe;
    --verso-code-warning-hover-bg-color: rgba(250, 178, 25, 0.28);
    --verso-warning-indicator-color: #fab219;
    --verso-tooltip-warning-border-color: #fab219;
    --verso-code-error-hover-bg-color: rgba(230, 103, 103, 0.28);
    --verso-error-indicator-color: #ff6b6b;
    --verso-message-error-color: #ff8787;
    --verso-tooltip-error-border-color: #ff6b6b;
    --verso-tooltip-color: var(--csf-ink);
    --verso-tooltip-bg-color: var(--csf-raised);
    --verso-tooltip-border-color: var(--csf-axis);
    --verso-tooltip-separator-color: var(--csf-line);
    --verso-tactic-state-color: var(--csf-ink);
    --verso-tactic-state-bg-color: var(--csf-raised);
    --verso-tactic-state-border-color: var(--csf-axis);
    --verso-tactic-toggle-color: #55544f;
    --verso-tactic-toggle-checked-color: #898781;
    --verso-burger-toc-hidden-color: var(--csf-ink);
    --verso-burger-toc-hidden-shadow-color: var(--csf-surface);
    --verso-burger-toc-visible-color: var(--csf-ink);
    --verso-burger-toc-visible-shadow-color: var(--csf-surface);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) body > header {
    background: var(--csf-surface);
    box-shadow: 0 1px 0 var(--csf-line);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) :is(.header-title, .toc-title, .prev-next-buttons > *) {
    color: var(--csf-ink);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) #toc a {
    color: var(--csf-ink2);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) #toc a:hover {
    color: var(--csf-ink);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) #toc .split-toc label.toggle-split-toc::before {
    background-color: var(--csf-ink2);
  }
  html[data-csf-surface="verso"]:not([data-theme="light"]) main a:not(.hl.lean a) {
    color: var(--csf-link);
  }
}
html[data-csf-surface="verso"][data-theme="dark"] {
  color-scheme: dark;
  --verso-background-color: var(--csf-plane);
  --verso-surface-color: var(--csf-surface);
  --verso-border-color: var(--csf-line);
  --verso-muted-color: var(--csf-ink2);
  --verso-link-color: var(--csf-link);
  --verso-text-color: var(--csf-ink);
  --verso-code-color: var(--csf-ink);
  --verso-structure-color: var(--csf-ink);
  --verso-selected-color: #1f3552;
  --selected-color: var(--verso-selected-color);
  --verso-toc-background-color: var(--csf-surface);
  --verso-toc-text-color: var(--csf-ink2);
  --verso-toc-border-color: var(--csf-line);
  --verso-toc-resize-handle-color: var(--csf-axis);
  --verso-code-hover-bg-color: rgba(255, 255, 255, 0.11);
  --verso-code-info-hover-bg-color: rgba(57, 135, 229, 0.32);
  --verso-info-indicator-color: #6ea8fe;
  --verso-tooltip-info-border-color: #6ea8fe;
  --verso-code-warning-hover-bg-color: rgba(250, 178, 25, 0.28);
  --verso-warning-indicator-color: #fab219;
  --verso-tooltip-warning-border-color: #fab219;
  --verso-code-error-hover-bg-color: rgba(230, 103, 103, 0.28);
  --verso-error-indicator-color: #ff6b6b;
  --verso-message-error-color: #ff8787;
  --verso-tooltip-error-border-color: #ff6b6b;
  --verso-tooltip-color: var(--csf-ink);
  --verso-tooltip-bg-color: var(--csf-raised);
  --verso-tooltip-border-color: var(--csf-axis);
  --verso-tooltip-separator-color: var(--csf-line);
  --verso-tactic-state-color: var(--csf-ink);
  --verso-tactic-state-bg-color: var(--csf-raised);
  --verso-tactic-state-border-color: var(--csf-axis);
  --verso-tactic-toggle-color: #55544f;
  --verso-tactic-toggle-checked-color: #898781;
  --verso-burger-toc-hidden-color: var(--csf-ink);
  --verso-burger-toc-hidden-shadow-color: var(--csf-surface);
  --verso-burger-toc-visible-color: var(--csf-ink);
  --verso-burger-toc-visible-shadow-color: var(--csf-surface);
}
html[data-csf-surface="verso"][data-theme="dark"] body > header {
  background: var(--csf-surface);
  box-shadow: 0 1px 0 var(--csf-line);
}
html[data-csf-surface="verso"][data-theme="dark"] :is(.header-title, .toc-title, .prev-next-buttons > *) {
  color: var(--csf-ink);
}
html[data-csf-surface="verso"][data-theme="dark"] #toc a {
  color: var(--csf-ink2);
}
html[data-csf-surface="verso"][data-theme="dark"] #toc a:hover {
  color: var(--csf-ink);
}
html[data-csf-surface="verso"][data-theme="dark"] #toc .split-toc label.toggle-split-toc::before {
  background-color: var(--csf-ink2);
}
html[data-csf-surface="verso"][data-theme="dark"] main a:not(.hl.lean a) {
  color: var(--csf-link);
}
html[data-csf-surface="subsite"] body {
  padding-top: var(--csf-bar-h);
}
html[data-csf-surface="subsite"] header.top {
  top: var(--csf-bar-h);
}
@media (min-width: 921px) {
  html[data-csf-surface="subsite"] .detail {
    top: calc(72px + var(--csf-bar-h));
    max-height: calc(100vh - 90px - var(--csf-bar-h));
  }
}
html[data-csf-surface="stats"] body {
  padding-top: var(--csf-bar-h);
}

/* ---- Cmd/Ctrl-K unified search palette -------------------------------------------------- */
.csf-backdrop {
  position: fixed;
  inset: 0;
  z-index: 1200;
  background: rgba(0, 0, 0, 0.42);
  display: flex;
  align-items: flex-start;
  justify-content: center;
  padding: 8vh 14px 20px;
  font: 14px/1.45 var(--csf-font);
  color: var(--csf-ink);
}
.csf-backdrop[hidden] { display: none !important; }
.csf-modal {
  width: min(680px, 100%);
  max-height: 80vh;
  background: var(--csf-raised);
  color: var(--csf-ink);
  border: 1px solid var(--csf-line);
  border-radius: 12px;
  box-shadow: var(--csf-shadow);
  display: flex;
  flex-direction: column;
  overflow: hidden;
  box-sizing: border-box;
}
.csf-modal *, .csf-modal *::before, .csf-modal *::after { box-sizing: border-box; }
.csf-modal-head {
  display: flex;
  align-items: center;
  gap: 8px;
  padding: 10px 12px;
  border-bottom: 1px solid var(--csf-line);
}
.csf-modal-input {
  flex: 1;
  min-width: 0;
  border: 0;
  background: transparent;
  color: var(--csf-ink);
  font: 15px/1.4 var(--csf-font);
  padding: 4px 2px;
}
.csf-modal-input:focus { outline: none; }
.csf-modal-close {
  border: 1px solid var(--csf-line);
  background: var(--csf-surface);
  color: var(--csf-ink2);
  border-radius: 5px;
  padding: 3px 7px;
  font: 11.5px/1.2 var(--csf-mono);
  cursor: pointer;
}
.csf-modal-filters {
  display: flex;
  gap: 5px;
  flex-wrap: wrap;
  padding: 7px 12px;
  border-bottom: 1px solid var(--csf-line);
  background: var(--csf-surface);
}
.csf-filter-chip {
  border: 1px solid var(--csf-line);
  background: transparent;
  color: var(--csf-ink2);
  border-radius: 999px;
  padding: 2px 9px;
  font: 12px/1.35 var(--csf-font);
  cursor: pointer;
}
.csf-filter-chip[aria-pressed="true"] {
  background: var(--csf-hover);
  color: var(--csf-ink);
  border-color: var(--csf-axis);
  font-weight: 600;
}
.csf-modal-list {
  overflow-y: auto;
  padding: 6px;
  margin: 0;
  list-style: none;
  flex: 1;
}
.csf-hit {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 10px;
  padding: 8px 10px;
  border-radius: 7px;
  color: var(--csf-ink) !important;
  text-decoration: none !important;
}
.csf-hit:hover, .csf-hit[data-active="true"] {
  background: var(--csf-hover);
}
.csf-hit-main { min-width: 0; flex: 1; }
.csf-hit-title {
  font-weight: 560;
  color: var(--csf-ink);
  overflow-wrap: anywhere;
}
.csf-hit-sub {
  font-size: 12.5px;
  color: var(--csf-ink2);
  margin-top: 1px;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.csf-hit-kind {
  font-size: 11px;
  font-weight: 560;
  color: var(--csf-ink2);
  border: 1px solid var(--csf-line);
  background: var(--csf-surface);
  border-radius: 999px;
  padding: 1px 7px;
  white-space: nowrap;
  flex: none;
}
.csf-modal-empty {
  padding: 18px 12px;
  color: var(--csf-muted);
  text-align: center;
  font-size: 13.5px;
}
.csf-modal-foot {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  padding: 8px 12px;
  border-top: 1px solid var(--csf-line);
  background: var(--csf-surface);
  font-size: 12.5px;
  color: var(--csf-muted);
}
.csf-api-handoff {
  color: var(--csf-link) !important;
  text-decoration: none !important;
  font-weight: 550;
}
.csf-api-handoff:hover { text-decoration: underline !important; }

/* ---- Homepage & workflow shared base --------------------------------------------------- */
html[data-csf-surface="home"],
html[data-csf-surface="workflows"] {
  color-scheme: light;
  -webkit-text-size-adjust: 100%;
}
@media (prefers-color-scheme: dark) {
  html[data-csf-surface="home"]:not([data-theme="light"]),
  html[data-csf-surface="workflows"]:not([data-theme="light"]) {
    color-scheme: dark;
  }
}
html[data-csf-surface="home"][data-theme="dark"],
html[data-csf-surface="workflows"][data-theme="dark"] {
  color-scheme: dark;
}
html[data-csf-surface="home"] body,
html[data-csf-surface="workflows"] body {
  margin: 0;
  background: var(--csf-plane);
  color: var(--csf-ink);
  font: 15.5px/1.55 var(--csf-font);
}
html[data-csf-surface="home"] a,
html[data-csf-surface="workflows"] a {
  color: var(--csf-link);
  text-decoration: none;
}
html[data-csf-surface="home"] a:hover,
html[data-csf-surface="workflows"] a:hover {
  text-decoration: underline;
}
html[data-csf-surface="home"] code,
html[data-csf-surface="workflows"] code {
  font: 13px/1.4 var(--csf-mono);
  background: var(--csf-code-bg);
  padding: 1px 5px;
  border-radius: 4px;
}

/* ---- Project homepage ------------------------------------------------------------------ */
.csf-home {
  max-width: 1220px;
  margin: 0 auto;
  padding: 36px 18px 64px;
}
.csf-hero {
  max-width: 860px;
  margin-bottom: 28px;
}
.csf-eyebrow {
  font-size: 12.5px;
  font-weight: 620;
  letter-spacing: 0.04em;
  text-transform: uppercase;
  color: var(--csf-ink2);
  margin: 0 0 8px;
}
.csf-hero h1 {
  font-size: clamp(28px, 4.2vw, 42px);
  line-height: 1.12;
  letter-spacing: -0.02em;
  margin: 0 0 12px;
  font-weight: 700;
}
.csf-lead {
  font-size: 17px;
  line-height: 1.55;
  color: var(--csf-ink2);
  margin: 0 0 18px;
  max-width: 72ch;
}
.csf-hero-search {
  display: flex;
  flex-wrap: wrap;
  gap: 10px;
  align-items: center;
  margin-bottom: 14px;
}
.csf-hero-search-btn {
  flex: 1;
  min-width: min(100%, 290px);
  max-width: 520px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  padding: 10px 14px;
  border: 1px solid var(--csf-axis);
  border-radius: 9px;
  background: var(--csf-surface);
  color: var(--csf-ink2);
  font: 14.5px/1.3 var(--csf-font);
  cursor: pointer;
  text-align: left;
}
.csf-hero-search-btn:hover {
  border-color: var(--csf-focus);
  color: var(--csf-ink);
}
.csf-hero-search-btn span {
  min-width: 0;
}
.csf-hero-search-btn kbd {
  font: 12px/1 var(--csf-mono);
  padding: 3px 6px;
  border: 1px solid var(--csf-line);
  border-radius: 4px;
  background: var(--csf-plane);
  color: var(--csf-muted);
  white-space: nowrap;
  flex: none;
}
.csf-cta-row {
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
}
.csf-btn {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 7px 13px;
  border-radius: 7px;
  border: 1px solid var(--csf-line);
  background: var(--csf-surface);
  color: var(--csf-ink) !important;
  font-size: 14px;
  font-weight: 560;
  text-decoration: none !important;
}
.csf-btn:hover {
  background: var(--csf-hover);
  border-color: var(--csf-axis);
}
.csf-btn-primary {
  background: var(--csf-s1);
  border-color: var(--csf-s1);
  color: #ffffff !important;
}
.csf-btn-primary:hover {
  filter: brightness(1.06);
  background: var(--csf-s1);
}

.csf-metrics {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(165px, 1fr));
  gap: 10px;
  margin: 22px 0 8px;
}
.csf-metric {
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 9px;
  padding: 12px 14px;
  display: flex;
  flex-direction: column;
  gap: 2px;
  color: var(--csf-ink) !important;
  text-decoration: none !important;
}
a.csf-metric:hover {
  border-color: var(--csf-axis);
  background: var(--csf-raised);
}
.csf-metric-val {
  font-size: 24px;
  font-weight: 680;
  line-height: 1.15;
  font-variant-numeric: tabular-nums;
}
.csf-metric-lbl {
  font-size: 13px;
  color: var(--csf-ink2);
}
.csf-metric-sub {
  font-size: 11.5px;
  color: var(--csf-muted);
}
.csf-note {
  font-size: 12.5px;
  color: var(--csf-muted);
  margin: 6px 0 0;
  max-width: 92ch;
}

.csf-sec-head {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 12px;
  flex-wrap: wrap;
  margin: 38px 0 12px;
}
.csf-sec-head h2 {
  font-size: 20px;
  letter-spacing: -0.01em;
  margin: 0;
}
.csf-sec-sub {
  font-size: 13.5px;
  color: var(--csf-ink2);
  margin: 0;
}

.csf-tracks {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(310px, 1fr));
  gap: 13px;
}
.csf-card {
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 10px;
  padding: 16px 17px;
  display: flex;
  flex-direction: column;
  gap: 8px;
}
.csf-card-head {
  display: flex;
  align-items: center;
  gap: 8px;
}
.csf-swatch {
  width: 9px;
  height: 9px;
  border-radius: 2.5px;
  flex: none;
}
.csf-card h3 {
  font-size: 16px;
  margin: 0;
  line-height: 1.25;
}
.csf-card h3 a { color: var(--csf-ink); }
.csf-card h3 a:hover { color: var(--csf-link); text-decoration: none; }
.csf-card p {
  font-size: 14px;
  color: var(--csf-ink2);
  margin: 0;
  flex: 1;
}
.csf-pill-links {
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  margin-top: 2px;
}
.csf-pill-links a {
  font-size: 12.5px;
  padding: 3px 9px;
  border-radius: 999px;
  border: 1px solid var(--csf-line);
  background: var(--csf-plane);
  color: var(--csf-ink) !important;
  text-decoration: none !important;
  white-space: nowrap;
}
.csf-pill-links a:hover {
  border-color: var(--csf-axis);
  background: var(--csf-hover);
}

.csf-flagships {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(290px, 1fr));
  gap: 11px;
}
.csf-flag {
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 9px;
  padding: 13px 15px;
  display: flex;
  flex-direction: column;
  gap: 5px;
}
.csf-flag-meta {
  display: flex;
  justify-content: space-between;
  gap: 8px;
  font-size: 11.5px;
  color: var(--csf-muted);
}
.csf-flag-area {
  font-weight: 600;
  color: var(--csf-ink2);
}
.csf-flag-title {
  font-size: 14.5px;
  font-weight: 610;
  line-height: 1.32;
  color: var(--csf-ink);
}
.csf-flag-links {
  display: flex;
  flex-wrap: wrap;
  gap: 6px 12px;
  align-items: center;
  margin-top: auto;
  padding-top: 4px;
  font-size: 12.5px;
}
.csf-flag-links code {
  font-size: 12px;
  overflow-wrap: anywhere;
}

.csf-involve {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
  gap: 13px;
}
.csf-footer {
  max-width: 1220px;
  margin: 0 auto;
  padding: 18px 18px 44px;
  border-top: 1px solid var(--csf-line);
  color: var(--csf-muted);
  font-size: 12.5px;
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 8px 20px;
}
.csf-footer-badge { display: inline-flex; }
.csf-footer-badge img { display: block; height: 20px; width: auto; }

/* ---- Web-rendered maintained workflow pages -------------------------------------------- */
.csf-wf-layout {
  max-width: 1240px;
  margin: 0 auto;
  padding: 24px 16px 64px;
  display: grid;
  grid-template-columns: 235px minmax(0, 1fr);
  gap: 28px;
  align-items: start;
}
@media (max-width: 860px) {
  .csf-wf-layout { grid-template-columns: minmax(0, 1fr); gap: 16px; }
}
.csf-wf-side {
  position: sticky;
  top: calc(var(--csf-bar-h) + 16px);
  max-height: calc(100vh - var(--csf-bar-h) - 32px);
  overflow-y: auto;
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 10px;
  padding: 12px;
  font-size: 13.5px;
}
@media (max-width: 860px) {
  .csf-wf-side { position: static; max-height: none; }
}
.csf-wf-group {
  font-size: 11px;
  font-weight: 650;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--csf-muted);
  margin: 12px 6px 4px;
}
.csf-wf-group:first-child { margin-top: 2px; }
.csf-wf-side a {
  display: block;
  padding: 5px 8px;
  border-radius: 6px;
  color: var(--csf-ink2);
  text-decoration: none;
  line-height: 1.32;
}
.csf-wf-side a:hover { background: var(--csf-hover); color: var(--csf-ink); }
.csf-wf-side a[aria-current="page"] {
  background: var(--csf-hover);
  color: var(--csf-ink);
  font-weight: 620;
}
.csf-wf-article {
  min-width: 0;
  background: var(--csf-surface);
  border: 1px solid var(--csf-line);
  border-radius: 10px;
  padding: 26px 30px 34px;
}
@media (max-width: 640px) {
  .csf-wf-article { padding: 18px 15px 24px; }
}
.csf-wf-article [id] {
  scroll-margin-top: calc(var(--csf-bar-h) + 16px);
}
.csf-wf-meta {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  gap: 8px;
  font-size: 12.5px;
  color: var(--csf-muted);
  padding-bottom: 12px;
  margin-bottom: 16px;
  border-bottom: 1px solid var(--csf-line);
}
.csf-wf-toc {
  background: var(--csf-plane);
  border: 1px solid var(--csf-line);
  border-radius: 8px;
  padding: 9px 13px;
  margin: 0 0 18px;
  font-size: 13px;
}
.csf-wf-toc summary {
  cursor: pointer;
  font-weight: 600;
  color: var(--csf-ink2);
}
.csf-wf-toc ul {
  margin: 7px 0 2px;
  padding-left: 18px;
  columns: 2 220px;
  column-gap: 20px;
}
.csf-wf-toc li { break-inside: avoid; margin: 2px 0; }
.csf-wf-article h1 { font-size: 28px; line-height: 1.2; margin: 0 0 12px; letter-spacing: -0.015em; }
.csf-wf-article h2 { font-size: 20px; margin: 30px 0 10px; padding-top: 8px; border-top: 1px solid var(--csf-line); }
.csf-wf-article h3 { font-size: 16.5px; margin: 22px 0 8px; }
.csf-wf-article h4 { font-size: 15px; margin: 18px 0 6px; }
.csf-wf-article p, .csf-wf-article li { max-width: 82ch; }
.csf-wf-article li { margin: 4px 0; }
.csf-hanchor {
  color: var(--csf-muted) !important;
  font-weight: 400;
  margin-left: 6px;
  opacity: 0;
  text-decoration: none !important;
}
.csf-wf-article :is(h2, h3, h4):hover .csf-hanchor,
.csf-hanchor:focus { opacity: 1; }
.csf-wf-article pre {
  background: var(--csf-code-bg);
  border: 1px solid var(--csf-line);
  border-radius: 8px;
  padding: 12px 14px;
  overflow-x: auto;
  margin: 12px 0;
}
.csf-wf-article pre code {
  background: transparent;
  padding: 0;
  font-size: 13px;
  line-height: 1.48;
}
.csf-table-wrap {
  overflow-x: auto;
  margin: 14px 0;
  border: 1px solid var(--csf-line);
  border-radius: 8px;
}
.csf-wf-article table {
  width: 100%;
  border-collapse: collapse;
  font-size: 13.5px;
}
.csf-wf-article th, .csf-wf-article td {
  padding: 8px 10px;
  border-bottom: 1px solid var(--csf-line);
  text-align: left;
  vertical-align: top;
}
.csf-wf-article tr:last-child td { border-bottom: 0; }
.csf-wf-article th {
  background: var(--csf-plane);
  color: var(--csf-ink2);
  font-weight: 620;
  font-size: 12.5px;
}
.csf-callout, .csf-wf-article blockquote {
  background: var(--csf-plane);
  border: 1px solid var(--csf-line);
  border-left: 3.5px solid var(--csf-s1);
  border-radius: 8px;
  padding: 12px 16px;
  margin: 16px 0;
}
.csf-callout-warn { border-left-color: var(--csf-s4); }
.csf-callout-caution { border-left-color: var(--csf-s8); }
.csf-callout-tip { border-left-color: var(--csf-s3); }
.csf-callout-label {
  font-size: 12px;
  font-weight: 650;
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--csf-ink2);
  margin: 0 0 6px;
}
.csf-wf-cards {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(240px, 1fr));
  gap: 10px;
  margin: 16px 0 8px;
}
.csf-wf-card {
  display: block;
  background: var(--csf-plane);
  border: 1px solid var(--csf-line);
  border-radius: 8px;
  padding: 11px 13px;
  text-decoration: none !important;
  color: var(--csf-ink) !important;
}
.csf-wf-card:hover { border-color: var(--csf-axis); background: var(--csf-hover); }
.csf-wf-card b { display: block; font-size: 14px; margin-bottom: 2px; }
.csf-wf-card span { display: block; font-size: 12px; color: var(--csf-muted); }
"""

SITE_SHELL_JS = """// cslib-frontier shared navigation, theme synchronization and Cmd/Ctrl-K search palette.
(function () {
  "use strict";
  const docEl = document.documentElement;
  const bar = document.getElementById("csf-topbar");
  const root = (bar && bar.getAttribute("data-csf-root")) || docEl.getAttribute("data-csf-root") || "./";

  function readSavedTheme() {
    try {
      const vt = localStorage.getItem("viz-theme");
      if (vt === "light" || vt === "dark") return vt;
      const dt = localStorage.getItem("theme");
      if (dt === "light" || dt === "dark") return dt;
    } catch (_) {}
    return null;
  }

  function effectiveDark() {
    const cur = docEl.getAttribute("data-theme");
    if (cur === "dark") return true;
    if (cur === "light") return false;
    return !!(window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches);
  }

  function persistTheme(theme) {
    if (theme !== "light" && theme !== "dark") return;
    try {
      if (localStorage.getItem("viz-theme") !== theme) localStorage.setItem("viz-theme", theme);
      if (localStorage.getItem("theme") !== theme) localStorage.setItem("theme", theme);
    } catch (_) {}
  }

  function syncNavFrame(theme) {
    const frame = document.querySelector("iframe.navframe");
    if (!frame) return;
    try {
      const fdoc = frame.contentDocument;
      if (!fdoc || !fdoc.documentElement) return;
      if (theme === "light" || theme === "dark") {
        if (fdoc.documentElement.getAttribute("data-theme") !== theme) {
          fdoc.documentElement.setAttribute("data-theme", theme);
        }
      } else if (theme === "system" && fdoc.documentElement.hasAttribute("data-theme")) {
        fdoc.documentElement.removeAttribute("data-theme");
      }
      const radio = fdoc.querySelector('#color-theme-switcher input[value="' + theme + '"]');
      if (radio && !radio.checked) radio.checked = true;
    } catch (_) {}
  }

  let themeObserver = null;

  function setDocTheme(theme) {
    if (theme === "light" || theme === "dark") {
      if (docEl.getAttribute("data-theme") !== theme) {
        docEl.setAttribute("data-theme", theme);
        if (themeObserver && typeof themeObserver.takeRecords === "function") {
          themeObserver.takeRecords();
        }
      }
    } else if (docEl.hasAttribute("data-theme")) {
      docEl.removeAttribute("data-theme");
      if (themeObserver && typeof themeObserver.takeRecords === "function") {
        themeObserver.takeRecords();
      }
    }
  }

  function applyTheme(theme, persist) {
    if (theme === "light" || theme === "dark") {
      setDocTheme(theme);
      if (persist) persistTheme(theme);
      syncNavFrame(theme);
      if (persist) {
        document.dispatchEvent(new Event("themechange"));
      }
    }
    updateThemeLabel();
  }

  function updateThemeLabel() {
    const btn = document.querySelector("[data-csf-toggle-theme]");
    if (!btn) return;
    const dark = effectiveDark();
    btn.setAttribute("aria-label", dark ? "Switch to light theme" : "Switch to dark theme");
    btn.setAttribute("title", dark ? "Switch to light theme" : "Switch to dark theme");
    btn.textContent = dark ? "☀" : "◐";
  }

  const saved = readSavedTheme();
  if (saved) {
    persistTheme(saved);
    applyTheme(saved, false);
  } else {
    updateThemeLabel();
  }

  document.addEventListener("click", (ev) => {
    const t = ev.target && ev.target.closest && ev.target.closest("[data-csf-toggle-theme]");
    if (t) {
      ev.preventDefault();
      applyTheme(effectiveDark() ? "light" : "dark", true);
      return;
    }
    const s = ev.target && ev.target.closest && ev.target.closest("[data-csf-open-search]");
    if (s) {
      ev.preventDefault();
      openPalette();
    }
  });

  document.addEventListener("themechange", () => {
    const cur = docEl.getAttribute("data-theme");
    if (cur === "light" || cur === "dark") {
      persistTheme(cur);
      syncNavFrame(cur);
    }
    updateThemeLabel();
  });

  if (typeof MutationObserver === "function") {
    themeObserver = new MutationObserver(() => {
      const cur = docEl.getAttribute("data-theme");
      if (cur !== "light" && cur !== "dark") {
        updateThemeLabel();
        return;
      }
      try {
        if (docEl.getAttribute("data-csf-surface") === "docgen" && localStorage.getItem("theme") === "system") {
          if (localStorage.getItem("viz-theme") !== null) localStorage.removeItem("viz-theme");
        } else {
          persistTheme(cur);
        }
      } catch (_) {}
      updateThemeLabel();
    });
    themeObserver.observe(docEl, { attributes: true, attributeFilter: ["data-theme"] });
  }

  window.addEventListener("storage", (ev) => {
    if (ev.key !== "viz-theme" && ev.key !== "theme") return;
    let live = null;
    try {
      live = localStorage.getItem(ev.key);
    } catch (_) {
      return;
    }
    // Drop stale queued events so rapid cross-tab toggles cannot revert or oscillate.
    if (ev.newValue !== live) return;
    if (live === "light" || live === "dark") {
      applyTheme(live, false);
    } else if (ev.key === "theme" && live === "system") {
      setDocTheme(null);
      syncNavFrame("system");
      updateThemeLabel();
    } else if (live === null) {
      const fallback = readSavedTheme();
      if (fallback) applyTheme(fallback, false);
      else {
        setDocTheme(null);
        syncNavFrame("system");
        updateThemeLabel();
      }
    }
  });

  const isMac = /Mac|iPhone|iPad|iPod/i.test(navigator.platform || "");
  if (!isMac) {
    document.querySelectorAll("[data-csf-kbd]").forEach((el) => { el.textContent = "Ctrl K"; });
  }

  // ---- Lazy Cmd/Ctrl-K unified search palette -------------------------------------------
  let indexPromise = null;
  let indexState = "idle";
  let textbooksPromise = null;
  let textbooksState = "idle";
  let backdrop = null;
  let inputEl = null;
  let listEl = null;
  let filtersEl = null;
  let handoffEl = null;
  let lastFocused = null;
  let coreItems = [];
  let textbookItems = [];
  let allItems = [];
  let shownItems = [];
  let activeIdx = 0;
  let activeKind = "";

  function resolveUrl(rel) {
    const clean = String(rel || "").replace(/^\\/+/, "");
    return root + clean;
  }

  function esc(s) {
    return String(s || "").replace(/[&<>"']/g, (c) => (
      { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]
    ));
  }

  function normalizeItem(it) {
    return {
      title: String(it.title || ""),
      kind: String(it.kind || "Page"),
      subtitle: String(it.subtitle || ""),
      url: String(it.url || ""),
      hay: (
        String(it.title || "") + " " +
        String(it.subtitle || "") + " " +
        String(it.keywords || "") + " " +
        String(it.kind || "")
      ).toLowerCase(),
      titleLow: String(it.title || "").toLowerCase(),
    };
  }

  function loadIndex() {
    if (!indexPromise) {
      indexState = "loading";
      const url = new URL(resolveUrl("site-search.json"), document.baseURI);
      indexPromise = fetch(url.toString())
        .then((r) => {
          if (!r.ok) throw new Error("HTTP " + r.status);
          return r.json();
        })
        .then((items) => {
          if (!Array.isArray(items)) throw new Error("Invalid search index");
          coreItems = items.map(normalizeItem);
          allItems = textbookItems.length ? coreItems.concat(textbookItems) : coreItems;
          indexState = "ready";
          renderFilters();
          return allItems;
        })
        .catch(() => {
          coreItems = [];
          allItems = textbookItems.slice();
          indexState = "error";
          indexPromise = null;
          return allItems;
        });
    }
    return indexPromise;
  }

  function loadTextbooks() {
    if (!textbooksPromise) {
      textbooksState = "loading";
      const url = new URL(resolveUrl("site-search-textbooks.json"), document.baseURI);
      textbooksPromise = fetch(url.toString())
        .then((r) => (r.ok ? r.json() : []))
        .then((items) => {
          if (Array.isArray(items) && items.length) {
            textbookItems = items.map(normalizeItem);
            allItems = coreItems.concat(textbookItems);
          }
          textbooksState = "done";
          if (textbookItems.length) renderFilters();
          if (backdrop && !backdrop.hidden) {
            renderHits(activeIdx > 0 ? shownItems[activeIdx] : null);
          }
          return textbookItems;
        })
        .catch(() => {
          textbooksState = "done";
          if (backdrop && !backdrop.hidden) {
            renderHits(activeIdx > 0 ? shownItems[activeIdx] : null);
          }
          return textbookItems;
        });
    }
    return textbooksPromise;
  }

  function scoreItem(it, tokens, full) {
    for (let i = 0; i < tokens.length; i++) {
      if (!it.hay.includes(tokens[i])) return -1;
    }
    let score = 10;
    if (it.titleLow === full) score += 120;
    else if (it.titleLow.startsWith(full)) score += 70;
    else if (it.titleLow.includes(full)) score += 35;
    for (let i = 0; i < tokens.length; i++) {
      if (it.titleLow.includes(tokens[i])) score += 12;
    }
    if (it.kind === "Page" || it.kind === "Guide" || it.kind === "Workflow") score += 4;
    return score;
  }

  function ensureModal() {
    if (backdrop) return;
    backdrop = document.createElement("div");
    backdrop.className = "csf-backdrop";
    backdrop.hidden = true;
    backdrop.innerHTML =
      '<div class="csf-modal" role="dialog" aria-modal="true" aria-label="Search cslib-frontier">' +
        '<div class="csf-modal-head">' +
          '<input class="csf-modal-input" type="search" autocomplete="off" spellcheck="false" ' +
            'placeholder="Search results, guides, complexity classes, assumptions, workflows…" />' +
          '<button type="button" class="csf-modal-close" aria-label="Close search">Esc</button>' +
        '</div>' +
        '<div class="csf-modal-filters" role="group" aria-label="Filter by category"></div>' +
        '<div class="csf-modal-list" role="listbox"></div>' +
        '<div class="csf-modal-foot">' +
          '<a class="csf-api-handoff" href="' + esc(resolveUrl("search.html")) + '">Search all API declarations →</a>' +
          '<span>↑↓ select · ↵ open · ⇧↵ API search</span>' +
        '</div>' +
      '</div>';
    document.body.appendChild(backdrop);
    inputEl = backdrop.querySelector(".csf-modal-input");
    listEl = backdrop.querySelector(".csf-modal-list");
    filtersEl = backdrop.querySelector(".csf-modal-filters");
    handoffEl = backdrop.querySelector(".csf-api-handoff");
    backdrop.querySelector(".csf-modal-close").addEventListener("click", closePalette);
    backdrop.addEventListener("click", (ev) => { if (ev.target === backdrop) closePalette(); });
    inputEl.addEventListener("input", () => {
      activeIdx = 0;
      if (inputEl.value.trim()) loadTextbooks();
      renderHits();
    });
    inputEl.addEventListener("keydown", (ev) => {
      if (ev.key === "ArrowDown") {
        ev.preventDefault();
        if (shownItems.length) { activeIdx = (activeIdx + 1) % shownItems.length; updateActive(); }
      } else if (ev.key === "ArrowUp") {
        ev.preventDefault();
        if (shownItems.length) { activeIdx = (activeIdx - 1 + shownItems.length) % shownItems.length; updateActive(); }
      } else if (ev.key === "Enter") {
        ev.preventDefault();
        const q = inputEl.value.trim();
        if (
          ev.shiftKey ||
          ((indexState === "error" || (indexState === "ready" && textbooksState !== "loading")) && !shownItems.length && q)
        ) {
          window.location.href = handoffEl.href;
        } else if (shownItems[activeIdx]) {
          window.location.href = new URL(resolveUrl(shownItems[activeIdx].url), document.baseURI).href;
          closePalette();
        }
      }
    });
  }

  function renderFilters() {
    if (!filtersEl) return;
    const order = ["", "Result", "Guide", "Class", "Assumption", "Textbook", "Map", "Playground", "Workflow", "Page"];
    const present = new Set(allItems.map((it) => it.kind));
    const known = new Set(order);
    const extras = [...present].filter((k) => k && !known.has(k)).sort();
    const kinds = order.filter((k) => k === "" || present.has(k)).concat(extras);
    filtersEl.innerHTML = kinds.map((k) => (
      '<button type="button" class="csf-filter-chip" data-kind="' + esc(k) + '" aria-pressed="' +
      (activeKind === k ? "true" : "false") + '">' + esc(k || "All") + '</button>'
    )).join("");
    filtersEl.querySelectorAll("button").forEach((btn) => {
      btn.addEventListener("click", () => {
        activeKind = btn.getAttribute("data-kind") || "";
        activeIdx = 0;
        renderFilters();
        renderHits();
        inputEl.focus();
      });
    });
  }

  function updateHandoff(q) {
    if (!handoffEl) return;
    if (q) {
      handoffEl.href = resolveUrl("search.html?q=" + encodeURIComponent(q));
      handoffEl.textContent = 'Search all API declarations for "' + q.slice(0, 42) + '" →';
    } else {
      handoffEl.href = resolveUrl("search.html");
      handoffEl.textContent = "Search all API declarations →";
    }
  }

  function renderHits(preserveItem) {
    const raw = (inputEl ? inputEl.value : "").trim();
    const full = raw.toLowerCase();
    const tokens = full ? full.split(/\\s+/).filter(Boolean) : [];
    updateHandoff(raw);
    const pool = activeKind ? allItems.filter((it) => it.kind === activeKind) : allItems;
    if (!tokens.length) {
      const defaults = activeKind ? pool : pool.filter((it) => (
        it.kind === "Page" || it.kind === "Guide" || it.kind === "Workflow" || it.kind === "Map" || it.kind === "Playground"
      ));
      shownItems = (defaults.length ? defaults : pool).slice(0, 24);
    } else {
      const scored = [];
      for (let i = 0; i < pool.length; i++) {
        const sc = scoreItem(pool[i], tokens, full);
        if (sc >= 0) scored.push([sc, i]);
      }
      scored.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
      shownItems = scored.slice(0, 40).map((pair) => pool[pair[1]]);
    }
    if (preserveItem) {
      const kept = shownItems.indexOf(preserveItem);
      activeIdx = kept >= 0 ? kept : 0;
    }
    if (activeIdx >= shownItems.length) activeIdx = 0;
    if (!shownItems.length) {
      const fallbackHref = esc(handoffEl ? handoffEl.href : resolveUrl("search.html"));
      const msg = indexState === "error"
        ? 'Search index unavailable — open <a class="csf-api-handoff" href="' + fallbackHref + '">API declaration search →</a>'
        : indexState !== "ready"
          ? "Loading search index…"
          : raw && textbooksState === "loading"
            ? "Searching textbook audit…"
            : raw
              ? "No curated match — press Enter to search the full API declaration index."
              : 'No entries in this view — open <a class="csf-api-handoff" href="' + fallbackHref + '">API declaration search →</a>';
      listEl.innerHTML = '<div class="csf-modal-empty">' + msg + "</div>";
      return;
    }
    listEl.innerHTML = shownItems.map((it, idx) => (
      '<a class="csf-hit" role="option" href="' + esc(resolveUrl(it.url)) + '" data-idx="' + idx + '"' +
      (idx === activeIdx ? ' data-active="true" aria-selected="true"' : ' aria-selected="false"') + '>' +
        '<div class="csf-hit-main">' +
          '<div class="csf-hit-title">' + esc(it.title) + '</div>' +
          (it.subtitle ? '<div class="csf-hit-sub">' + esc(it.subtitle) + '</div>' : '') +
        '</div>' +
        '<span class="csf-hit-kind">' + esc(it.kind) + '</span>' +
      '</a>'
    )).join("");
    listEl.querySelectorAll(".csf-hit").forEach((a) => {
      a.addEventListener("mouseenter", () => { activeIdx = +a.getAttribute("data-idx"); updateActive(); });
      a.addEventListener("click", () => closePalette());
    });
  }

  function updateActive() {
    if (!listEl) return;
    listEl.querySelectorAll(".csf-hit").forEach((a, idx) => {
      const on = idx === activeIdx;
      if (on) {
        a.setAttribute("data-active", "true");
        a.setAttribute("aria-selected", "true");
        a.scrollIntoView({ block: "nearest" });
      } else {
        a.removeAttribute("data-active");
        a.setAttribute("aria-selected", "false");
      }
    });
  }

  function openPalette() {
    ensureModal();
    lastFocused = document.activeElement;
    backdrop.hidden = false;
    inputEl.focus();
    inputEl.select();
    if (inputEl.value.trim()) loadTextbooks();
    renderHits();
    loadIndex().then(() => {
      if (backdrop && !backdrop.hidden) renderHits(activeIdx > 0 ? shownItems[activeIdx] : null);
    });
  }

  function closePalette() {
    if (!backdrop || backdrop.hidden) return;
    backdrop.hidden = true;
    if (lastFocused && lastFocused.focus) {
      try { lastFocused.focus(); } catch (_) {}
    }
  }

  document.addEventListener("keydown", (ev) => {
    if ((ev.metaKey || ev.ctrlKey) && !ev.altKey && ev.key.toLowerCase() === "k") {
      ev.preventDefault();
      if (backdrop && !backdrop.hidden) closePalette();
      else openPalette();
    } else if (ev.key === "Escape" && backdrop && !backdrop.hidden) {
      ev.preventDefault();
      ev.stopPropagation();
      ev.stopImmediatePropagation();
      closePalette();
    }
  }, true);
})();
"""


# ---------------------------------------------------------------------------
# Path and HTML helpers
# ---------------------------------------------------------------------------

def esc(text: object) -> str:
    return html.escape(str(text), quote=True)


def fmt_int(value: int) -> str:
    return f"{int(value):,}"


def fmt_compact(value: int) -> str:
    if value >= 1_000_000:
        return f"{value / 1_000_000:.2f}".rstrip("0").rstrip(".") + "M"
    if value >= 10_000:
        return f"{round(value / 1_000)}K"
    return f"{value:,}"


def slugify_heading(raw_heading: str, counts: dict[str, int]) -> str:
    """GitHub-style Markdown heading slug matching `scripts/check_operator_manual.py`."""
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", raw_heading)
    cleaned = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", r"\1", cleaned)
    cleaned = cleaned.replace("`", "")
    cleaned = re.sub(r"<[^>]+>", "", html.unescape(cleaned)).lower()
    slug = re.sub(r"[^\w\-\s]", "", cleaned).strip().replace(" ", "-")
    slug = slug or "section"
    number = counts.get(slug, 0)
    counts[slug] = number + 1
    return slug if number == 0 else f"{slug}-{number}"


def root_prefix_for_page(rel_page: str, text: str) -> str:
    """Relative URL prefix ending in `/` that points from `rel_page` to the site root."""
    eff_dir = effective_page_dir(rel_page, text)
    if not eff_dir:
        return "./"
    depth = len([part for part in eff_dir.split("/") if part and part != "."])
    return "../" * depth if depth else "./"


def doc_exists(docs: Path, rel_url: str) -> bool:
    """Whether root-relative `rel_url` (optional query/hash) resolves to a file in `docs`."""
    path_part = rel_url.split("#", 1)[0].split("?", 1)[0].lstrip("/")
    norm = posixpath.normpath(path_part) if path_part else "index.html"
    if norm in ("", "."):
        norm = "index.html"
    if norm == ".." or norm.startswith("../"):
        return False
    docs_root = docs.resolve()
    target = docs_root / norm
    if target.is_dir():
        target = target / "index.html"
    try:
        resolved = target.resolve()
    except OSError:
        return False
    return resolved.is_relative_to(docs_root) and resolved.is_file()


def page_has_anchor(page: Path, anchor: str, cache: dict[Path, set[str]]) -> bool:
    ids = cache.get(page)
    if ids is None:
        ids = {html.unescape(m) for m in ID_ATTR_RE.findall(page.read_text(encoding="utf-8"))}
        cache[page] = ids
    return anchor in ids


def normalize_search_url(raw_url: str) -> str | None:
    """Normalize a root-relative URL for `site-search.json`, rejecting external/escaping paths."""
    cleaned = raw_url.strip()
    if not cleaned:
        return None
    split = urlsplit(cleaned)
    if split.scheme or split.netloc:
        return None
    rel_path = split.path.lstrip("/")
    if rel_path.startswith("./"):
        rel_path = rel_path[2:]
    if rel_path:
        trailing_slash = rel_path.endswith("/")
        norm = posixpath.normpath(rel_path)
        if norm == ".." or norm.startswith("../"):
            return None
        rel_path = "" if norm == "." else (norm + "/" if trailing_slash else norm)
    q = f"?{split.query}" if split.query else ""
    f = f"#{split.fragment}" if split.fragment else ""
    return f"{rel_path}{q}{f}"


def git_head_sha(repo: Path) -> str:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=repo, check=True, capture_output=True, text=True,
        )
        sha = proc.stdout.strip()
        if re.fullmatch(r"[0-9a-f]{7,40}", sha):
            return sha
    except (OSError, subprocess.SubprocessError):
        pass
    return "main"


def extract_embedded_json(page: Path) -> dict | None:
    if not page.is_file():
        return None
    match = DATA_JSON_RE.search(page.read_text(encoding="utf-8"))
    if match is None:
        return None
    try:
        data = json.loads(match.group(1))
    except json.JSONDecodeError:
        return None
    return data if isinstance(data, dict) else None


def clean_html_text(fragment: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


# ---------------------------------------------------------------------------
# Artifact loaders (graceful when any sub-site or registry file is absent)
# ---------------------------------------------------------------------------

def load_declaration_index(docs: Path) -> tuple[dict[str, str], dict[str, int]]:
    """Return `(decl_name -> root-relative URL, counts)` from trimmed `declaration-data.bmp`."""
    bmp = docs / "declarations/declaration-data.bmp"
    counts = {"modules": 0, "frontier_modules": 0, "declarations": 0, "theorems": 0, "definitions": 0}
    if not bmp.is_file():
        return {}, counts
    try:
        raw = json.loads(bmp.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return {}, counts
    modules = raw.get("modules", {})
    counts["modules"] = len(modules)
    counts["frontier_modules"] = sum(
        1 for m in modules if m == "CslibFrontier" or m.startswith("CslibFrontier.")
    )
    decl_links: dict[str, str] = {}
    def_kinds = {"def", "abbrev", "structure", "inductive", "class", "opaque"}
    for name, info in raw.get("declarations", {}).items():
        if not isinstance(info, dict):
            continue
        counts["declarations"] += 1
        kind = info.get("kind", "")
        if kind == "theorem":
            counts["theorems"] += 1
        elif kind in def_kinds:
            counts["definitions"] += 1
        doc_link = info.get("docLink", "")
        if doc_link.startswith("./"):
            decl_links[name] = doc_link[2:]
        elif doc_link and not doc_link.startswith(("http://", "https://", "/")):
            decl_links[name] = doc_link
    return decl_links, counts


def load_bibliography_keys(docs: Path, repo: Path) -> set[str]:
    for candidate in (docs / "references.bib", repo / "references.bib"):
        if candidate.is_file():
            return set(BIB_ENTRY_RE.findall(candidate.read_text(encoding="utf-8")))
    return set()


def parse_assumptions_inventory(
    repo: Path, docs: Path, decl_links: dict[str, str], anchor_cache: dict[Path, set[str]],
) -> list[dict[str, str]]:
    """Parse `manual/programs-crypto-and-probability/assumptions.md` tables."""
    path = repo / "manual/programs-crypto-and-probability/assumptions.md"
    if not path.is_file():
        return []
    entries: list[dict[str, str]] = []
    current_section = "Assumptions"
    in_table = False
    for line in path.read_text(encoding="utf-8").splitlines():
        hm = HEADING_RE.match(line)
        if hm:
            if len(hm.group(1)) == 2:
                current_section = hm.group(2).strip()
            in_table = False
            continue
        stripped = line.strip()
        if not stripped.startswith("|"):
            in_table = False
            continue
        cells = split_table_row(stripped)
        if len(cells) < 3:
            continue
        if cells[0].strip() == "Assumption" and cells[1].strip() == "Status":
            in_table = True
            continue
        if TABLE_SEP_RE.match(stripped):
            continue
        if not in_table:
            continue
        raw_name = cells[0].strip().strip("`")
        status = cells[1].strip().strip("`")
        source = strip_markdown_inline(cells[2].strip())
        if not raw_name:
            continue
        full_name = raw_name if raw_name.startswith("Cslib.") else f"Cslib.Crypto.{raw_name}"
        decl_url = resolve_verified_decl_url(docs, decl_links, anchor_cache, full_name, raw_name)
        row_id = "assumption-" + re.sub(r"[^a-z0-9]+", "-", raw_name.lower()).strip("-")
        entries.append({
            "name": raw_name,
            "full_name": full_name,
            "status": status,
            "source": source if source != "—" else "",
            "section": current_section,
            "row_id": row_id,
            "decl_url": decl_url or "",
        })
    return entries


def resolve_verified_decl_url(
    docs: Path,
    decl_links: dict[str, str],
    anchor_cache: dict[Path, set[str]],
    *candidates: str,
) -> str | None:
    """Resolve the first candidate declaration whose API page and anchor exist in `docs`."""
    for cand in candidates:
        if not cand:
            continue
        link = decl_links.get(cand)
        if not link:
            continue
        path_part, _, frag = link.partition("#")
        page = docs / unquote(path_part)
        if not page.is_file():
            continue
        anchor = unquote(frag) if frag else ""
        if anchor and not page_has_anchor(page, anchor, anchor_cache):
            continue
        return link
    return None


def base_class_label(title: str) -> str:
    """Strip an optional trailing `' (decl)'` suffix from a complexity-class search title."""
    cleaned = " ".join(title.split())
    if cleaned.endswith(")") and " (" in cleaned:
        return cleaned.rsplit(" (", 1)[0].strip()
    return cleaned


def parse_class_inclusions(docs: Path) -> dict[str, object]:
    """Extract complexity class names and theorem links from `class-inclusions/`."""
    page = docs / "class-inclusions/index.html"
    idx_file = docs / "class-inclusions/search-index.json"
    classes: list[str] = []
    seen: set[str] = set()
    theorems: list[tuple[str, str, str]] = []
    if page.is_file():
        text = page.read_text(encoding="utf-8")
        # Small tabs list classes as grid row headers; large tabs only in the inspector's dropdown.
        selects = "".join(re.findall(
            r'<select class="zoo-insp-select"[^>]*>(.*?)</select>', text, re.DOTALL))
        labels = [m.group(1) for m in re.finditer(
            r'<th scope="row"(?:\s[^>]*)?>(.*?)</th>', text, re.DOTALL)]
        labels += re.findall(r'<option value="[^"]+">(.*?)</option>', selects, re.DOTALL)
        for raw_label in labels:
            label = clean_html_text(raw_label)
            if label and label not in seen:
                seen.add(label)
                classes.append(label)
        for match in re.finditer(
            r'<tr(?:\s[^>]*)?><td(?:\s[^>]*)?>([^<]+)</td>'
            r'<td(?:\s[^>]*)?><a\b[^>]*?\bhref="([^"]+)"[^>]*><code>([^<]+)</code></a></td></tr>',
            text,
        ):
            stmt = html.unescape(match.group(1)).strip()
            raw_href = html.unescape(match.group(2)).strip()
            decl = html.unescape(match.group(3)).strip()
            path_part, has_hash, frag = raw_href.partition("#")
            norm = posixpath.normpath(posixpath.join("class-inclusions", unquote(path_part)))
            if not norm.startswith("../") and doc_exists(docs, norm):
                url = f"{norm}#{frag}" if has_hash and frag else norm
                theorems.append((stmt, decl, url))
    if idx_file.is_file():
        try:
            raw_rows = json.loads(idx_file.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            raw_rows = []
        if isinstance(raw_rows, list):
            for row in raw_rows:
                if not isinstance(row, dict):
                    continue
                rkind = str(row.get("kind", "")).strip().lower()
                base = base_class_label(str(row.get("title", "")))
                if rkind in ("class", "complexity-class") and base and base not in seen:
                    seen.add(base)
                    classes.append(base)
    return {"classes": classes, "theorems": theorems}


def discover_guide_entries(docs: Path) -> tuple[list[tuple[str, str]], list[dict[str, str]]]:
    """Return `(top_chapters, search_items)` discovered from `docs/guide/`."""
    guide_dir = docs / "guide"
    if not (guide_dir / "index.html").is_file():
        return [], []
    chapters: list[tuple[str, str]] = []
    seen_slugs: set[str] = set()
    for slug, short_label in GUIDE_CHAPTER_ORDER:
        if (guide_dir / slug / "index.html").is_file():
            chapters.append((f"guide/{slug}/", short_label))
            seen_slugs.add(slug)
    for child in sorted(guide_dir.iterdir()):
        if (
            child.is_dir()
            and child.name not in seen_slugs
            and not child.name.startswith("-")
            and child.name != "find"
            and (child / "index.html").is_file()
        ):
            title = extract_page_title(child / "index.html") or child.name.replace("-", " ")
            title = re.sub(r"\s*[—–-]\s*A Guide to cslib-frontier.*$", "", title).strip()
            chapters.append((f"guide/{child.name}/", title))

    search_items: list[dict[str, str]] = []
    for html_page in sorted(guide_dir.rglob("*.html")):
        rel = html_page.relative_to(docs).as_posix()
        parts = rel.split("/")
        if any(p.startswith("-") or p == "find" for p in parts[1:]):
            continue
        text = html_page.read_text(encoding="utf-8")
        title = extract_page_title(html_page, text)
        if not title:
            continue
        clean_title = re.sub(r"\s*[—–-]\s*A Guide to cslib-frontier.*$", "", title).strip()
        url = rel[:-len("index.html")] if rel.endswith("/index.html") else rel
        depth = len(parts) - 2  # guide/index.html -> 0, guide/Chap/index.html -> 1
        subtitle = "Checked Lean guide" if depth <= 0 else (
            "Guide chapter" if depth == 1 else f"Guide · {parts[1].replace('-', ' ')}"
        )
        search_items.append({
            "title": clean_title or title,
            "kind": "Guide",
            "subtitle": subtitle,
            "url": url,
            "keywords": " ".join(p.replace("-", " ") for p in parts[1:-1]),
        })
    return chapters, search_items


def extract_page_title(page: Path, text: str | None = None) -> str:
    content = text if text is not None else page.read_text(encoding="utf-8")
    match = TITLE_RE.search(content)
    if match:
        return clean_html_text(match.group(1))
    h1 = re.search(r"<h1\b[^>]*>(.*?)</h1>", content, re.IGNORECASE | re.DOTALL)
    return clean_html_text(h1.group(1)) if h1 else ""


def discover_subsite_pages(docs: Path, subsite: str) -> list[tuple[str, str]]:
    """Return `[(url, label)]` for sibling pages inside `maps/` or `playground/`."""
    sub_dir = docs / subsite
    if not sub_dir.is_dir():
        return []
    found: list[tuple[str, str]] = []
    for page in sorted(sub_dir.glob("*.html")):
        if page.name == "index.html":
            continue
        title = extract_page_title(page) or page.stem.replace("-", " ").title()
        title = re.sub(r"\s*[·—–-]\s*cslib-frontier.*$", "", title).strip()
        found.append((f"{subsite}/{page.name}", title))
    for child in sorted(sub_dir.iterdir()):
        if child.is_dir() and not child.name.startswith(("-", "_")) and (child / "index.html").is_file():
            title = extract_page_title(child / "index.html") or child.name.replace("-", " ").title()
            title = re.sub(r"\s*[·—–-]\s*cslib-frontier.*$", "", title).strip()
            found.append((f"{subsite}/{child.name}/", title))
    return found


# ---------------------------------------------------------------------------
# Pure-stdlib Markdown renderer for maintained procedure docs -> /workflows/
# ---------------------------------------------------------------------------

def split_table_row(line: str) -> list[str]:
    """Split a Markdown pipe table row while keeping `|` inside code spans intact."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith(r"\|"):
        s = s[:-1]
    cells: list[str] = []
    buf: list[str] = []
    i = 0
    tick_len = 0
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s) and tick_len == 0:
            if s[i + 1] == "|":
                buf.append("|")
                i += 2
                continue
            buf.append(s[i:i + 2])
            i += 2
            continue
        if ch == "`":
            j = i
            while j < len(s) and s[j] == "`":
                j += 1
            run = j - i
            if tick_len == 0:
                tick_len = run
            elif run == tick_len:
                tick_len = 0
            buf.append(s[i:j])
            i = j
            continue
        if ch == "|" and tick_len == 0:
            cells.append("".join(buf).strip())
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1
    cells.append("".join(buf).strip())
    return cells


def parse_table_alignments(sep_line: str) -> list[str]:
    aligns: list[str] = []
    for cell in split_table_row(sep_line):
        c = cell.strip()
        if c.startswith(":") and c.endswith(":"):
            aligns.append("center")
        elif c.endswith(":"):
            aligns.append("right")
        else:
            aligns.append("")
    return aligns


def strip_markdown_inline(text: str) -> str:
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    cleaned = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", r"\1", cleaned)
    cleaned = cleaned.replace("`", "").replace("**", "")
    return " ".join(cleaned.split())


def scan_inline_links(text: str, render_cb) -> str:
    """Replace Markdown `[label](url)` links (handling balanced parentheses in URLs)."""
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        lb = text.find("[", i)
        if lb == -1:
            out.append(text[i:])
            break
        out.append(text[i:lb])
        # Find matching `]` without nested unescaped `[`.
        depth = 1
        j = lb + 1
        while j < n and depth > 0:
            if text[j] == "[":
                depth += 1
            elif text[j] == "]":
                depth -= 1
            j += 1
        if depth != 0 or j >= n or text[j] != "(":
            out.append("[")
            i = lb + 1
            continue
        label = text[lb + 1:j - 1]
        k = j + 1
        while k < n and text[k] in " \t\n":
            k += 1
        if k < n and text[k] == "<":
            gt = text.find(">", k + 1)
            if gt == -1:
                out.append("[")
                i = lb + 1
                continue
            url = text[k + 1:gt].strip()
            end = text.find(")", gt + 1)
            if end == -1:
                out.append("[")
                i = lb + 1
                continue
            out.append(render_cb(label, url))
            i = end + 1
            continue
        pdepth = 1
        url_start = k
        while k < n and pdepth > 0:
            ch = text[k]
            if ch in " \t\n" and pdepth == 1:
                break
            if ch == "(":
                pdepth += 1
            elif ch == ")":
                pdepth -= 1
                if pdepth == 0:
                    break
            k += 1
        url = text[url_start:k]
        # Skip optional link title until closing `)`.
        while k < n and pdepth > 0:
            if text[k] == ")":
                pdepth -= 1
                if pdepth == 0:
                    break
            k += 1
        if pdepth != 0 or not url:
            out.append("[")
            i = lb + 1
            continue
        out.append(render_cb(label, url))
        i = k + 1
    return "".join(out)


class WorkflowLinkRewriter:
    """Rewrites relative manual links into sibling `/workflows/` pages, API docs or GitHub URLs."""

    def __init__(
        self,
        *,
        repo: Path,
        docs: Path,
        sha: str,
        repo_url: str,
        workflow_map: dict[Path, str],
    ):
        self.repo = repo.resolve()
        self.docs = docs.resolve()
        self.sha = sha
        self.repo_url = repo_url.rstrip("/")
        self.workflow_map = workflow_map

    def rewrite(self, source_md: Path, raw_url: str) -> str | None:
        unescaped = html.unescape(raw_url.strip())
        if not unescaped:
            return None
        if unescaped.startswith("#"):
            return unescaped
        if unescaped.startswith(API_DOCS_URL):
            suffix = unescaped[len(API_DOCS_URL):]
            if not suffix or suffix.startswith("#"):
                return "../" + suffix
            if doc_exists(self.docs, suffix):
                return "../" + suffix.lstrip("/")
            return None
        split = urlsplit(unescaped)
        if split.scheme or split.netloc:
            scheme = split.scheme.lower()
            if scheme in ("http", "https") and split.netloc:
                return unescaped
            if scheme == "mailto" and not split.netloc:
                return unescaped
            return None
        rel_path = unquote(split.path)
        frag = f"#{split.fragment}" if split.fragment else ""
        if not rel_path:
            return frag or None
        target = (source_md.parent / rel_path).resolve()
        try:
            repo_rel = target.relative_to(self.repo).as_posix()
        except ValueError:
            return None
        if target in self.workflow_map:
            return f"{self.workflow_map[target]}{frag}"
        if (
            (repo_rel == "CslibFrontier.lean" or repo_rel.startswith("CslibFrontier/"))
            and repo_rel.endswith(".lean")
            and not split.fragment
        ):
            api_rel = repo_rel[:-len(".lean")] + ".html"
            if (self.docs / api_rel).is_file():
                return f"../{api_rel}"
        kind = "tree" if target.is_dir() else "blob"
        quoted_rel = "/".join(quote(p) for p in repo_rel.split("/"))
        return f"{self.repo_url}/{kind}/{quote(self.sha)}/{quoted_rel}{frag}"


def render_inline(
    raw: str,
    *,
    source_md: Path,
    ref_defs: dict[str, str],
    rewriter: WorkflowLinkRewriter,
) -> str:
    """Render inline Markdown to safe HTML, protecting code spans and explicit `<a id>` anchors."""
    tokens: list[str] = []

    def stash(rendered_html: str) -> str:
        idx = len(tokens)
        tokens.append(rendered_html)
        return f"\x00T{idx}\x00"

    def restore(s: str) -> str:
        return re.sub(r"\x00T(\d+)\x00", lambda m: tokens[int(m.group(1))], s)

    work = HTML_ANCHOR_RE.sub(lambda m: stash(f'<a id="{esc(m.group(1))}"></a>'), raw)
    code_plain: dict[str, str] = {}

    def replace_code(m: re.Match[str]) -> str:
        body = m.group(2)
        if len(body) >= 2 and body.startswith(" ") and body.endswith(" ") and body.strip():
            body = body[1:-1]
        ph = stash(f"<code>{esc(body)}</code>")
        code_plain[ph] = body
        return ph

    work = CODE_SPAN_RE.sub(replace_code, work)

    def format_label(label_text: str) -> str:
        escaped = esc(label_text)
        escaped = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", escaped)
        escaped = re.sub(r"(?<!\w)\*([^\s*](?:.*?[^\s*])?)\*(?!\w)", r"<em>\1</em>", escaped)
        return restore(escaped)

    def build_link(label: str, url: str) -> str:
        href = rewriter.rewrite(source_md, url)
        inner = format_label(label)
        if href is None:
            return stash(inner)
        return stash(f'<a href="{esc(href)}">{inner}</a>')

    work = scan_inline_links(work, build_link)

    def replace_ref_link(m: re.Match[str]) -> str:
        label = m.group(1)
        raw_key = m.group(2) or label
        for ph, plain in code_plain.items():
            raw_key = raw_key.replace(ph, f"`{plain}`")
        key = " ".join(raw_key.split()).casefold()
        url = ref_defs.get(key)
        if url is None:
            return m.group(0)
        return build_link(label, url)

    work = REF_LINK_RE.sub(replace_ref_link, work)
    escaped = esc(work)
    escaped = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", escaped, flags=re.DOTALL)
    escaped = re.sub(
        r"(?<![\w*])\*([^\s*](?:[^*]*?[^\s*])?)\*(?![\w*])",
        r"<em>\1</em>",
        escaped,
    )
    return restore(escaped)


def render_markdown_document(
    md_text: str,
    *,
    source_md: Path,
    rewriter: WorkflowLinkRewriter,
    assumption_lookup: dict[str, dict[str, str]] | None = None,
) -> tuple[str, str, list[tuple[str, str]]]:
    """Render Markdown `md_text` into `(title, body_html, [(h2_slug, h2_title)])`."""
    lines = md_text.splitlines()
    ref_defs: dict[str, str] = {}
    fence: str | None = None
    for line in lines:
        fm = FENCE_RE.match(line)
        if fence is not None:
            if fm and fm.group(1)[0] == fence[0] and len(fm.group(1)) >= len(fence):
                fence = None
            continue
        if fm:
            fence = fm.group(1)
            continue
        rm = REF_DEF_RE.match(line)
        if rm:
            ref_defs[" ".join(rm.group(1).split()).casefold()] = rm.group(2)

    heading_counts: dict[str, int] = {}
    toc: list[tuple[str, str]] = []
    doc_title = ""

    def inline(s: str) -> str:
        return render_inline(s, source_md=source_md, ref_defs=ref_defs, rewriter=rewriter)

    def render_blocks(block_lines: list[str], *, allow_h1: bool = True) -> str:
        nonlocal doc_title
        out: list[str] = []
        i = 0
        n = len(block_lines)
        while i < n:
            line = block_lines[i]
            stripped = line.strip()
            if not stripped or REF_DEF_RE.match(line):
                i += 1
                continue
            if stripped == "<!-- worked-example -->":
                i += 1
                inner: list[str] = []
                while i < n and block_lines[i].strip() != "<!-- /worked-example -->":
                    inner.append(block_lines[i])
                    i += 1
                if i < n:
                    i += 1
                out.append(
                    '<aside class="csf-callout">'
                    f"{render_blocks(inner, allow_h1=False)}</aside>"
                )
                continue
            if stripped.startswith("<!--") and stripped.endswith("-->"):
                i += 1
                continue
            fm = FENCE_RE.match(line)
            if fm:
                marker = fm.group(1)
                lang = fm.group(2).strip().split()[0] if fm.group(2).strip() else ""
                i += 1
                code_lines: list[str] = []
                while i < n:
                    cm = FENCE_RE.match(block_lines[i])
                    if cm and cm.group(1)[0] == marker[0] and len(cm.group(1)) >= len(marker):
                        i += 1
                        break
                    code_lines.append(block_lines[i])
                    i += 1
                cls = f' class="language-{esc(lang)}"' if lang else ""
                out.append(f"<pre><code{cls}>{esc(chr(10).join(code_lines))}</code></pre>")
                continue
            hm = HEADING_RE.match(line)
            if hm:
                level = len(hm.group(1))
                raw_h = hm.group(2).strip()
                slug = slugify_heading(raw_h, heading_counts)
                rendered_h = inline(raw_h)
                plain_h = clean_html_text(rendered_h)
                if level == 1 and allow_h1 and not doc_title:
                    doc_title = plain_h
                    out.append(f'<h1 id="{esc(slug)}">{rendered_h}</h1>')
                else:
                    if level == 2 and allow_h1:
                        toc.append((slug, plain_h))
                    anchor = (
                        f'<a class="csf-hanchor" href="#{esc(slug)}" '
                        f'aria-label="Permalink to {esc(plain_h)}">#</a>'
                        if level in (2, 3, 4) else ""
                    )
                    out.append(f'<h{level} id="{esc(slug)}">{rendered_h}{anchor}</h{level}>')
                i += 1
                continue
            if HR_RE.match(line):
                out.append("<hr/>")
                i += 1
                continue
            if stripped.startswith(">"):
                q_lines: list[str] = []
                while i < n and block_lines[i].strip().startswith(">"):
                    q_lines.append(re.sub(r"^\s*>\s?", "", block_lines[i]))
                    i += 1
                am = ALERT_RE.match(q_lines[0].strip()) if q_lines else None
                if am:
                    kind = am.group(1).upper()
                    rest_first = am.group(2).strip()
                    body_q = ([rest_first] if rest_first else []) + q_lines[1:]
                    extra = (
                        " csf-callout-caution" if kind == "CAUTION"
                        else " csf-callout-warn" if kind == "WARNING"
                        else " csf-callout-tip" if kind == "TIP"
                        else ""
                    )
                    out.append(
                        f'<aside class="csf-callout{extra}">'
                        f'<p class="csf-callout-label">{esc(kind.title())}</p>'
                        f"{render_blocks(body_q, allow_h1=False)}</aside>"
                    )
                else:
                    out.append(f"<blockquote>{render_blocks(q_lines, allow_h1=False)}</blockquote>")
                continue
            if (
                stripped.startswith("|")
                and i + 1 < n
                and TABLE_SEP_RE.match(block_lines[i + 1])
            ):
                headers = split_table_row(block_lines[i])
                aligns = parse_table_alignments(block_lines[i + 1])
                i += 2
                rows_html: list[str] = []
                is_assumption_tbl = (
                    assumption_lookup is not None
                    and len(headers) >= 2
                    and headers[0].strip() == "Assumption"
                    and headers[1].strip() == "Status"
                )
                while i < n and block_lines[i].strip().startswith("|"):
                    cells = split_table_row(block_lines[i])
                    row_attr = ""
                    tds: list[str] = []
                    for idx, h_cell in enumerate(headers):
                        val = cells[idx] if idx < len(cells) else ""
                        align = aligns[idx] if idx < len(aligns) else ""
                        style = f' style="text-align:{align}"' if align else ""
                        if is_assumption_tbl and idx == 0:
                            key = val.strip().strip("`")
                            ainfo = assumption_lookup.get(key) if assumption_lookup else None
                            if ainfo:
                                row_attr = f' id="{esc(ainfo["row_id"])}"'
                                if ainfo["decl_url"]:
                                    cell_html = (
                                        f'<a href="../{esc(ainfo["decl_url"])}">'
                                        f"<code>{esc(key)}</code></a>"
                                    )
                                    tds.append(f"<td{style}>{cell_html}</td>")
                                    continue
                        tds.append(f"<td{style}>{inline(val)}</td>")
                    rows_html.append(f"<tr{row_attr}>{''.join(tds)}</tr>")
                    i += 1
                ths = "".join(
                    f'<th scope="col"'
                    f'{f" style=\"text-align:{aligns[idx]}\"" if idx < len(aligns) and aligns[idx] else ""}>'
                    f"{inline(h)}</th>"
                    for idx, h in enumerate(headers)
                )
                out.append(
                    '<div class="csf-table-wrap"><table>'
                    f"<thead><tr>{ths}</tr></thead>"
                    f"<tbody>{''.join(rows_html)}</tbody></table></div>"
                )
                continue
            lm = LIST_ITEM_RE.match(line)
            if lm:
                html_list, i = render_list(block_lines, i)
                out.append(html_list)
                continue
            # Paragraph
            para: list[str] = [line]
            i += 1
            while i < n:
                nxt = block_lines[i]
                ns = nxt.strip()
                if (
                    not ns
                    or REF_DEF_RE.match(nxt)
                    or ns.startswith("<!--")
                    or FENCE_RE.match(nxt)
                    or HEADING_RE.match(nxt)
                    or HR_RE.match(nxt)
                    or ns.startswith(">")
                    or LIST_ITEM_RE.match(nxt)
                    or (ns.startswith("|") and i + 1 < n and TABLE_SEP_RE.match(block_lines[i + 1]))
                ):
                    break
                para.append(nxt)
                i += 1
            out.append(f"<p>{inline(chr(10).join(para))}</p>")
        return "\n".join(out)

    def render_list(block_lines: list[str], start: int) -> tuple[str, int]:
        first = LIST_ITEM_RE.match(block_lines[start])
        assert first is not None
        base_indent = len(first.group(1))
        ordered = first.group(2)[0].isdigit()
        tag = "ol" if ordered else "ul"
        start_attr = ""
        if ordered:
            first_num = int(re.match(r"\d+", first.group(2))[0])
            if first_num != 1:
                start_attr = f' start="{first_num}"'
        items_html: list[str] = []
        i = start
        n = len(block_lines)
        while i < n:
            m = LIST_ITEM_RE.match(block_lines[i])
            if not m or len(m.group(1)) != base_indent:
                break
            if (m.group(2)[0].isdigit()) != ordered:
                break
            item_text = [m.group(3)]
            sub_chunks: list[str] = []
            i += 1
            while i < n:
                cur = block_lines[i]
                cs = cur.strip()
                if not cs:
                    # Stay inside list only if the next non-blank line is another same-level
                    # item or indented continuation.
                    k = i + 1
                    while k < n and not block_lines[k].strip():
                        k += 1
                    if k >= n:
                        i = k
                        break
                    nxt = block_lines[k]
                    nm = LIST_ITEM_RE.match(nxt)
                    nxt_indent = len(nxt) - len(nxt.lstrip(" "))
                    if nm and len(nm.group(1)) == base_indent:
                        i = k
                        break
                    if nxt_indent > base_indent:
                        i = k
                        continue
                    i = k
                    break
                if REF_DEF_RE.match(cur):
                    i += 1
                    continue
                nm = LIST_ITEM_RE.match(cur)
                if nm:
                    ind = len(nm.group(1))
                    if ind <= base_indent:
                        break
                    sub_html, i = render_list(block_lines, i)
                    sub_chunks.append(sub_html)
                    continue
                cur_indent = len(cur) - len(cur.lstrip(" "))
                fm = FENCE_RE.match(cur)
                if fm and cur_indent > base_indent:
                    marker = fm.group(1)
                    lang = fm.group(2).strip().split()[0] if fm.group(2).strip() else ""
                    i += 1
                    clines: list[str] = []
                    while i < n:
                        cm = FENCE_RE.match(block_lines[i])
                        if cm and cm.group(1)[0] == marker[0] and len(cm.group(1)) >= len(marker):
                            i += 1
                            break
                        clines.append(block_lines[i][min(cur_indent, len(block_lines[i])):])
                        i += 1
                    cls = f' class="language-{esc(lang)}"' if lang else ""
                    sub_chunks.append(f"<pre><code{cls}>{esc(chr(10).join(clines))}</code></pre>")
                    continue
                if cur_indent > base_indent or not (
                    HEADING_RE.match(cur) or HR_RE.match(cur) or cs.startswith(("|", ">", "<!--"))
                ):
                    item_text.append(cur.strip())
                    i += 1
                    continue
                break
            body = inline(" ".join(t for t in item_text if t))
            if sub_chunks:
                body = body + "\n" + "\n".join(sub_chunks)
            items_html.append(f"<li>{body}</li>")
        return f"<{tag}{start_attr}>{''.join(items_html)}</{tag}>", i

    rendered = render_blocks(lines, allow_h1=True)
    return doc_title, rendered, toc


def build_workflows(
    *,
    docs: Path,
    repo: Path,
    sha: str,
    repo_url: str,
    assumptions: list[dict[str, str]],
) -> list[dict[str, str]]:
    """Render maintained procedure docs to `docs/workflows/` and return search index entries."""
    available: list[tuple[str, Path, str, str, str]] = []
    workflow_map: dict[Path, str] = {}
    for out_name, rel_src, nav_label, group in WORKFLOW_SPECS:
        src = (repo / rel_src).resolve()
        if src.is_file():
            available.append((out_name, src, rel_src, nav_label, group))
            workflow_map[src] = out_name
    if not available:
        return []

    wf_dir = docs / "workflows"
    wf_dir.mkdir(parents=True, exist_ok=True)
    rewriter = WorkflowLinkRewriter(
        repo=repo, docs=docs, sha=sha, repo_url=repo_url, workflow_map=workflow_map,
    )
    assumption_lookup = {a["name"]: a for a in assumptions}
    search_items: list[dict[str, str]] = []

    def sidebar_html(current_out: str) -> str:
        chunks: list[str] = []
        last_group = None
        for out_name, _, _, nav_label, group in available:
            if group != last_group:
                chunks.append(f'<div class="csf-wf-group">{esc(group)}</div>')
                last_group = group
            cur = ' aria-current="page"' if out_name == current_out else ""
            chunks.append(f'<a href="{esc(out_name)}"{cur}>{esc(nav_label)}</a>')
        return "\n".join(chunks)

    directory_cards = ""
    if len(available) > 1:
        cards = [
            f'<a class="csf-wf-card" href="{esc(out_name)}">'
            f"<b>{esc(nav_label)}</b><span><code>{esc(rel_src)}</code></span></a>"
            for out_name, _, rel_src, nav_label, _ in available
            if out_name != "index.html"
        ]
        directory_cards = (
            '<h2 id="published-pages">Maintained pages published here</h2>\n'
            f'<div class="csf-wf-cards">{"".join(cards)}</div>'
        )

    favicon_link = '<link rel="icon" href="../favicon.svg">\n' if (docs / "favicon.svg").is_file() else ""
    short_sha = sha[:12]
    for out_name, src, rel_src, nav_label, group in available:
        raw_md = src.read_text(encoding="utf-8")
        title, body_html, toc = render_markdown_document(
            raw_md,
            source_md=src,
            rewriter=rewriter,
            assumption_lookup=(assumption_lookup if out_name == "assumptions.html" else None),
        )
        page_title = title or nav_label
        toc_html = ""
        if len(toc) >= 3:
            items = "".join(f'<li><a href="#{esc(slug)}">{esc(lbl)}</a></li>' for slug, lbl in toc)
            toc_html = (
                '<details class="csf-wf-toc"><summary>On this page</summary>'
                f"<ul>{items}</ul></details>\n"
            )
        extra_tail = f"\n{directory_cards}" if out_name == "index.html" else ""
        src_url = f"{repo_url}/blob/{quote(sha)}/{rel_src}"
        page_html = (
            "<!doctype html>\n"
            '<html lang="en" data-csf-surface="workflows"><head>\n'
            '<meta charset="utf-8">\n'
            '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f"<title>{esc(page_title)} · cslib-frontier workflows</title>\n"
            f"{favicon_link}"
            "</head><body>\n"
            '<div class="csf-wf-layout">\n'
            f'<aside class="csf-wf-side" aria-label="Workflow pages">\n{sidebar_html(out_name)}\n</aside>\n'
            '<article class="csf-wf-article">\n'
            '<div class="csf-wf-meta">'
            f"<span>Maintained procedure · <code>{esc(rel_src)}</code></span>"
            f'<a href="{esc(src_url)}">Markdown source at <code>{esc(short_sha)}</code></a>'
            "</div>\n"
            f"{toc_html}{body_html}{extra_tail}\n"
            "</article>\n"
            "</div>\n"
            "</body></html>\n"
        )
        (wf_dir / out_name).write_text(page_html, encoding="utf-8")
        page_url = "workflows/" if out_name == "index.html" else f"workflows/{out_name}"
        search_items.append({
            "title": page_title,
            "kind": "Workflow",
            "subtitle": f"{group} · {rel_src}",
            "url": page_url,
            "keywords": f"{nav_label} {rel_src} manual workflow",
        })
        for slug, sec_title in toc:
            search_items.append({
                "title": sec_title,
                "kind": "Workflow",
                "subtitle": page_title,
                "url": f"{page_url}#{slug}",
                "keywords": f"{nav_label} {rel_src}",
            })
    return search_items


# ---------------------------------------------------------------------------
# Navigation bar and shell injection
# ---------------------------------------------------------------------------

def site_nav_items(docs: Path) -> list[tuple[str, str, str]]:
    """Return `[(key, label, root_relative_url)]` for every available site section."""
    candidates = [
        ("guide", "Guide", "guide/"),
        ("results", "Results", "viz/results.html"),
        ("textbooks", "Textbooks", "viz/textbooks.html"),
        ("standards", "Standards", "viz/standards.html"),
        ("crypto-graph", "Crypto Graph", "viz/crypto-graph.html"),
        ("classes", "Classes", "class-inclusions/"),
        ("maps", "Maps", "maps/"),
        ("playground", "Playgrounds", "playground/"),
        ("api", "API", "api.html"),
        ("workflows", "Workflows", "workflows/"),
    ]
    items = [(k, lbl, url) for k, lbl, url in candidates if doc_exists(docs, url)]
    if doc_exists(docs, "viz/"):
        items.append(("observatory", "Observatory", "viz/"))
    elif doc_exists(docs, "stats/"):
        items.append(("observatory", "Stats", "stats/"))
    return items


def active_nav_key(rel_page: str) -> str:
    if rel_page == "index.html":
        return "home"
    if rel_page.startswith("guide/"):
        return "guide"
    if rel_page == "viz/results.html":
        return "results"
    if rel_page == "viz/textbooks.html":
        return "textbooks"
    if rel_page == "viz/standards.html":
        return "standards"
    if rel_page == "viz/crypto-graph.html":
        return "crypto-graph"
    if rel_page.startswith("class-inclusions/"):
        return "classes"
    if rel_page.startswith("maps/"):
        return "maps"
    if rel_page.startswith("playground/"):
        return "playground"
    if rel_page.startswith("workflows/"):
        return "workflows"
    if rel_page.startswith(("viz/", "stats/")):
        return "observatory"
    return "api"


def detect_surface(rel_page: str, text: str) -> str:
    if 'data-site-shell="home"' in text:
        return "home"
    if rel_page.startswith("workflows/"):
        return "workflows"
    if rel_page.startswith("guide/"):
        return "verso"
    if rel_page.startswith("stats/"):
        return "stats"
    if rel_page in DOCGEN_SHELL_PAGES or 'id="nav_toggle"' in text:
        return "docgen"
    if rel_page.startswith("viz/") or 'href="viz.css"' in text or 'href="../viz/viz.css"' in text:
        return "viz"
    return "subsite"


def render_topbar(root: str, nav_items: list[tuple[str, str, str]], active: str) -> str:
    home_cur = ' aria-current="page"' if active == "home" else ""
    links = "".join(
        f'<a href="{esc(root + url)}"'
        f'{" aria-current=\"page\"" if key == active else ""}>{esc(label)}</a>'
        for key, label, url in nav_items
    )
    return (
        f"{SHELL_BAR_START}"
        f'<div id="csf-topbar" class="csf-topbar" role="navigation" '
        f'aria-label="cslib-frontier site" data-csf-root="{esc(root)}">'
        '<div class="csf-topbar-inner">'
        f'<a class="csf-brand" href="{esc(root)}"{home_cur}>cslib-frontier</a>'
        f'<div class="csf-links">{links}</div>'
        '<div class="csf-actions">'
        '<button type="button" class="csf-search-btn" data-csf-open-search '
        'aria-label="Search site (Command or Control K)">'
        '<span aria-hidden="true">⌕</span><span class="csf-search-label">Search</span>'
        '<kbd data-csf-kbd>⌘K</kbd></button>'
        '<button type="button" class="csf-theme-btn" data-csf-toggle-theme '
        'aria-label="Switch light or dark theme">◐</button>'
        "</div></div></div>"
        f"{SHELL_BAR_END}"
    )


def render_head_injection(root: str) -> str:
    theme_boot = (
        "(function(){try{var t=localStorage.getItem('viz-theme')||localStorage.getItem('theme');"
        "if(t==='light'||t==='dark'){document.documentElement.setAttribute('data-theme',t);"
        "if(localStorage.getItem('theme')!==t)localStorage.setItem('theme',t);}"
        "}catch(_){}})();"
    )
    return (
        f"{SHELL_HEAD_START}"
        f"<script>{theme_boot}</script>"
        f'<link rel="stylesheet" href="{esc(root)}site-shell.css"/>'
        f'<script defer src="{esc(root)}site-shell.js"></script>'
        f"{SHELL_HEAD_END}"
    )


def inject_shell_into_page(
    page: Path, docs: Path, nav_items: list[tuple[str, str, str]],
) -> bool:
    """Inject (or idempotently refresh) the global top bar and shell assets in `page`."""
    rel_page = page.relative_to(docs).as_posix()
    original = page.read_text(encoding="utf-8")
    cleaned = SHELL_HEAD_BLOCK_RE.sub("", original)
    cleaned = SHELL_BAR_BLOCK_RE.sub("", cleaned)

    head_close = re.search(r"</head>", cleaned, re.IGNORECASE)
    body_open = re.search(r"<body\b[^>]*>", cleaned, re.IGNORECASE)
    if head_close is None or body_open is None:
        return False

    surface = detect_surface(rel_page, cleaned)
    root = root_prefix_for_page(rel_page, cleaned)
    active = active_nav_key(rel_page)

    # Set data-csf-surface on <html> without disturbing other attributes.
    def set_html_surface(m: re.Match[str]) -> str:
        tag = re.sub(r'\s+data-csf-surface="[^"]*"', "", m.group(0))
        return tag[:-1] + f' data-csf-surface="{esc(surface)}">'

    updated = re.sub(r"<html\b[^>]*>", set_html_surface, cleaned, count=1, flags=re.IGNORECASE)
    head_block = render_head_injection(root)
    bar_block = render_topbar(root, nav_items, active)
    updated = re.sub(r"</head>", lambda _: head_block + "</head>", updated, count=1, flags=re.IGNORECASE)
    updated = re.sub(
        r"<body\b[^>]*>",
        lambda m: m.group(0) + bar_block,
        updated,
        count=1,
        flags=re.IGNORECASE,
    )
    if updated != original:
        page.write_text(updated, encoding="utf-8")
        return True
    return False


def update_docgen_navbar(docs: Path, nav_items: list[tuple[str, str, str]]) -> None:
    """Keep `navbar.html`'s sidebar synchronized with `api.html` and sibling site sections."""
    navbar = docs / "navbar.html"
    if not navbar.is_file():
        return
    original = navbar.read_text(encoding="utf-8")
    cleaned = NAVBAR_SITE_BLOCK_RE.sub("", original)
    links = ['<div class="nav_link"><a href="./">home</a></div>']
    for key, label, url in nav_items:
        if key == "api":
            links.append('<div class="nav_link"><a href="./api.html">API index</a></div>')
        else:
            links.append(
                f'<div class="nav_link"><a href="./{esc(url)}">{esc(label.lower())}</a></div>'
            )
    block = f"{NAVBAR_SITE_START}{''.join(links)}{NAVBAR_SITE_END}"
    index_link = '<div class="nav_link"><a href="./">index</a></div>'
    if index_link in cleaned:
        updated = cleaned.replace(index_link, block, 1)
    elif "<h3>General documentation</h3>" in cleaned:
        updated = cleaned.replace(
            "<h3>General documentation</h3>",
            f"<h3>General documentation</h3>{block}",
            1,
        )
    else:
        updated = block + cleaned
    if updated != original:
        navbar.write_text(updated, encoding="utf-8")


def preserve_api_index(docs: Path) -> None:
    """Move stock `doc-gen4` `index.html` to `api.html` once (idempotent on re-runs)."""
    index_page = docs / "index.html"
    api_page = docs / "api.html"
    if not index_page.is_file():
        return
    text = index_page.read_text(encoding="utf-8")
    if 'data-site-shell="home"' in text:
        return
    updated = re.sub(
        r"<title>\s*Index\s*</title>",
        "<title>API Reference · cslib-frontier</title>",
        text,
        count=1,
    )
    api_page.write_text(updated, encoding="utf-8")


DROPIN_KIND_MAP: dict[str, str] = {
    "result": "Result",
    "results": "Result",
    "theorem": "Result",
    "standard": "Result",
    "standards": "Result",
    "guide": "Guide",
    "chapter": "Guide",
    "tutorial": "Guide",
    "class": "Class",
    "classes": "Class",
    "complexity-class": "Class",
    "separation": "Class",
    "inclusion": "Class",
    "assumption": "Assumption",
    "assumptions": "Assumption",
    "crypto-assumption": "Assumption",
    "hardness-assumption": "Assumption",
    "textbook": "Textbook",
    "textbooks": "Textbook",
    "book": "Textbook",
    "audit": "Textbook",
    "map": "Map",
    "maps": "Map",
    "problem": "Map",
    "reduction": "Map",
    "encoding": "Map",
    "crypto-scheme": "Map",
    "algorithm": "Map",
    "data-structure": "Map",
    "model": "Map",
    "blueprint": "Map",
    "errata": "Map",
    "playground": "Playground",
    "playgrounds": "Playground",
    "sandbox": "Playground",
    "demo": "Playground",
    "workflow": "Workflow",
    "workflows": "Workflow",
    "manual": "Workflow",
    "procedure": "Workflow",
    "page": "Page",
    "pages": "Page",
    "observatory": "Page",
    "stats": "Page",
}


def normalize_dropin_kind(raw_kind: object, default_kind: str) -> tuple[str, str]:
    """Map sub-site `search-index.json` `kind` values to canonical palette categories.

    Returns `(canonical_kind, extra_keywords)` so domain-specific labels such as `"errata"`,
    `"crypto-scheme"`, `"encoding"`, or `"separation"` remain searchable by keyword while still
    surfacing under standard filter chips.
    """
    raw = " ".join(str(raw_kind or "").split())
    if not raw:
        return default_kind, ""
    low = raw.lower()
    canonical = DROPIN_KIND_MAP.get(low, default_kind)
    if low == canonical.lower():
        return canonical, ""
    spaced = low.replace("-", " ").replace("_", " ")
    extra = f"{low} {spaced}" if spaced != low else low
    return canonical, extra


def coerce_keywords(raw_keywords: object) -> str:
    """Flatten string or sequence `keywords` fields from `search-index.json` files."""
    if raw_keywords is None:
        return ""
    if isinstance(raw_keywords, (list, tuple, set)):
        return " ".join(str(item) for item in raw_keywords if item is not None)
    return str(raw_keywords)

def build_search_index(
    *,
    docs: Path,
    nav_items: list[tuple[str, str, str]],
    viz_results_data: dict | None,
    viz_textbooks_data: dict | None,
    viz_standards_data: dict | None = None,
    class_info: dict[str, object],
    assumptions: list[dict[str, str]],
    guide_items: list[dict[str, str]],
    workflow_items: list[dict[str, str]],
    decl_links: dict[str, str],
    anchor_cache: dict[Path, set[str]],
) -> list[dict[str, str]]:
    """Build the compact root-relative search index written to `site-search.json`."""
    items: list[dict[str, str]] = []
    seen: set[tuple[str, str, str]] = set()
    seen_page_urls: set[str] = set()

    def canonical_page_url(norm_url: str) -> str:
        before_hash, has_hash, frag = norm_url.partition("#")
        path_part, has_q, query = before_hash.partition("?")
        if path_part == "index.html":
            path_part = ""
        elif path_part.endswith("/index.html"):
            path_part = path_part[:-len("index.html")]
        q = f"?{query}" if has_q and query else ""
        f = f"#{frag}" if has_hash and frag else ""
        return f"{path_part}{q}{f}"

    def add(title: str, kind: str, subtitle: str, url: str, keywords: str = "") -> None:
        norm_url = normalize_search_url(url)
        clean_title = " ".join(title.split())
        if not clean_title or norm_url is None:
            return
        if not doc_exists(docs, norm_url):
            return
        if kind == "Page":
            canon_url = canonical_page_url(norm_url)
            if canon_url in seen_page_urls:
                return
            seen_page_urls.add(canon_url)
        key = (kind, clean_title, norm_url)
        if key in seen:
            return
        seen.add(key)
        entry = {
            "title": clean_title,
            "kind": kind,
            "subtitle": " ".join(subtitle.split())[:180],
            "url": norm_url,
            "keywords": " ".join(keywords.split())[:220],
        }
        items.append(entry)

    # 1. Core site pages
    add("cslib-frontier Home", "Page", "Project landing page, tracks and flagship results", "./")
    for _, label, url in nav_items:
        add(label, "Page", f"cslib-frontier · {url or 'home'}", url)
    for extra_title, extra_sub, extra_url in (
        ("API Declaration Search", "Search every CslibFrontier and Cslib declaration", "search.html"),
        ("Tactics Reference", "Custom tactics documented by doc-gen4", "tactics.html"),
        ("Foundational Types", "Foundational Lean types overview", "foundational_types.html"),
        ("Bibliography", "Cited textbooks and papers (references.bib)", "references.html"),
        ("Modules Explorer", "Dependency counts and declarations per module", "viz/modules.html"),
        ("Library Areas", "Growth and structure across research areas", "viz/areas.html"),
        ("Pull Requests", "Pull request history and activity view", "viz/prs.html"),
        ("Worker Activity", "Disclosed contributor and agent activity", "viz/agents.html"),
        ("Source History Dashboard", "Daily Tokei line-count series and CSV/JSON exports", "stats/"),
    ):
        add(extra_title, "Page", extra_sub, extra_url)

    # 2. Checked guide chapters & sections
    for gi in guide_items:
        add(gi["title"], "Guide", gi["subtitle"], gi["url"], gi.get("keywords", ""))

    # 3. Maintained workflow pages & sections
    for wi in workflow_items:
        add(wi["title"], "Workflow", wi["subtitle"], wi["url"], wi.get("keywords", ""))

    # 4. Drop-in `<subsite>/search-index.json` files (used by `/maps/`, `/playground/`, etc.)
    dropin_class_titles: set[str] = set()
    dropin_assumption_titles: set[str] = set()
    dropin_standard_urls: set[str] = set()
    for idx_file in sorted(docs.glob("*/search-index.json")):
        try:
            raw_list = json.loads(idx_file.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            continue
        if not isinstance(raw_list, list):
            continue
        sub = idx_file.parent.name
        default_kind = (
            "Map" if sub == "maps"
            else "Playground" if sub == "playground"
            else "Class" if sub == "class-inclusions"
            else "Guide" if sub == "guide"
            else "Result" if sub == "viz"
            else "Page"
        )
        for row in raw_list:
            if not isinstance(row, dict):
                continue
            canonical_kind, extra_kw = normalize_dropin_kind(row.get("kind"), default_kind)
            kw_str = coerce_keywords(row.get("keywords"))
            combined_kw = f"{kw_str} {extra_kw}".strip() if extra_kw else kw_str
            row_title = " ".join(str(row.get("title", "")).split())
            before_len = len(items)
            add(
                row_title,
                canonical_kind,
                str(row.get("subtitle", "")),
                str(row.get("url", "")),
                combined_kw,
            )
            if len(items) > before_len:
                if canonical_kind == "Class":
                    dropin_class_titles.add(row_title)
                    dropin_class_titles.add(base_class_label(row_title))
                elif canonical_kind == "Assumption":
                    dropin_assumption_titles.add(row_title)
                added_url = items[-1]["url"]
                if added_url.startswith("viz/standards.html#"):
                    dropin_standard_urls.add(added_url)

    # 5. Sibling pages in `maps/` and `playground/` (fallback when no search-index.json entry)
    for sub, kind in (("maps", "Map"), ("playground", "Playground")):
        for url, label in discover_subsite_pages(docs, sub):
            add(label, kind, f"Interactive {kind.lower()}", url, sub)

    # 6. Complexity classes & proved class-relation theorems
    classes: list[str] = class_info.get("classes", [])  # type: ignore[assignment]
    for cls_name in classes:
        if cls_name in dropin_class_titles:
            continue
        add(
            cls_name,
            "Class",
            "Complexity class · inclusion and separation grid",
            "class-inclusions/",
            f"complexity class {cls_name} subset separation",
        )
    class_theorems: list[tuple[str, str, str]] = class_info.get("theorems", [])  # type: ignore[assignment]
    for stmt, decl, url in class_theorems:
        add(stmt, "Class", decl, url, f"complexity inclusion separation {decl}")

    # 7. Cryptographic hardness & security assumptions
    has_assumptions_page = doc_exists(docs, "workflows/assumptions.html")
    for a in assumptions:
        if a["name"] in dropin_assumption_titles or a["full_name"] in dropin_assumption_titles:
            continue
        target = a["decl_url"] or (
            f"workflows/assumptions.html#{a['row_id']}" if has_assumptions_page else ""
        )
        if not target:
            continue
        sub_parts = [a["status"], a["section"]]
        if a["source"]:
            sub_parts.append(a["source"][:90])
        add(
            a["name"],
            "Assumption",
            " · ".join(p for p in sub_parts if p),
            target,
            f"crypto assumption {a['full_name']} {a['status']}",
        )

    # 8. Registered cited results
    has_viz_results = doc_exists(docs, "viz/results.html")
    if viz_results_data:
        r_rows = viz_results_data.get("results", {}).get("results", [])
        if isinstance(r_rows, list):
            for r in r_rows:
                if not isinstance(r, dict):
                    continue
                rid = str(r.get("id", ""))
                title = str(r.get("title", ""))
                topic = str(r.get("topic", ""))
                sources = r.get("sources") or []
                src_label = ""
                bib_keys: list[str] = []
                for s in sources:
                    if isinstance(s, list) and s:
                        bib = str(s[0] or "")
                        thm = str(s[1] or "") if len(s) > 1 else ""
                        if bib:
                            bib_keys.append(bib)
                        if not src_label:
                            src_label = f"{bib} {thm}".strip()
                thms = r.get("theorems") or []
                thm_names = [str(t[0]) for t in thms if isinstance(t, list) and t and t[0]]
                target_url = f"viz/results.html#r={quote(rid)}" if (has_viz_results and rid) else ""
                if not target_url and thm_names:
                    target_url = resolve_verified_decl_url(
                        docs, decl_links, anchor_cache, *thm_names
                    ) or ""
                if not target_url:
                    continue
                subtitle = " · ".join(p for p in (topic, src_label) if p)
                short_thms = " ".join(n.rsplit(".", 1)[-1] for n in thm_names[:4])
                add(
                    title,
                    "Result",
                    subtitle,
                    target_url,
                    f"{rid} {' '.join(bib_keys)} {short_thms}",
                )

    # 8b. Formalized cryptographic standards (`viz/standards.html`)
    if viz_standards_data and doc_exists(docs, "viz/standards.html"):
        std_rows = viz_standards_data.get("standards", {}).get("standards", [])
        if isinstance(std_rows, list):
            for s in std_rows:
                if not isinstance(s, dict):
                    continue
                sid = str(s.get("id", "")).strip()
                spec_id = str(s.get("spec_id", "")).strip() or sid
                prim = str(s.get("primitive", "")).strip()
                body_lbl = str(s.get("body_label", "") or s.get("body", "")).strip()
                badges = [str(b) for b in (s.get("badges") or []) if b]
                mods = [str(m).rsplit(".", 1)[-1] for m in (s.get("modules") or [])[:5] if m]
                decls = [
                    str(d[0]) for d in (s.get("decls") or [])[:4]
                    if isinstance(d, list) and d and d[0]
                ]
                if not sid:
                    continue
                std_url = f"viz/standards.html#s={quote(sid, safe='')}"
                if std_url in dropin_standard_urls:
                    continue
                title = f"{spec_id} — {prim}" if prim else spec_id
                sub_parts = [body_lbl, prim]
                if badges:
                    sub_parts.append(", ".join(badges[:4]))
                add(
                    title,
                    "Result",
                    " · ".join(p for p in sub_parts if p),
                    std_url,
                    f"standard {s.get('body', '')} {spec_id} {s.get('title', '')} "
                    f"{' '.join(mods)} {' '.join(decls)} {s.get('assumptions_text', '')}",
                )

    # 9. Textbook audit entries
    if viz_textbooks_data and doc_exists(docs, "viz/textbooks.html"):
        books = viz_textbooks_data.get("textbooks", {}).get("books", [])
        if isinstance(books, list):
            for book in books:
                if not isinstance(book, dict):
                    continue
                bkey = str(book.get("key", "")).strip()
                btitle = str(book.get("title", "Textbook"))
                rows = book.get("rows") or []
                for row in rows:
                    if not isinstance(row, list) or len(row) < 8:
                        continue
                    item_id, _ch, row_title, _cls, status, _line, thms, rids = row[:8]
                    label = f"{btitle.split('(')[0].strip()} {item_id}"
                    if row_title:
                        label = f"{label}: {row_title}"
                    if isinstance(rids, list) and rids and has_viz_results:
                        url = f"viz/results.html#r={quote(str(rids[0]), safe='')}"
                    elif bkey:
                        item_str = str(item_id or "").strip()
                        url = (
                            f"viz/textbooks.html#book={quote(bkey, safe='')}&q={quote(item_str, safe='')}"
                            if item_str else f"viz/textbooks.html#book={quote(bkey, safe='')}"
                        )
                    else:
                        url = "viz/textbooks.html"
                    kw_thms = " ".join(str(t) for t in (thms or [])[:3])
                    add(label, "Textbook", f"{status} · {btitle}", url, kw_thms)

    return items


# ---------------------------------------------------------------------------
# Project landing page (`/index.html`)
# ---------------------------------------------------------------------------

def resolve_flagship_cards(
    *,
    docs: Path,
    decl_links: dict[str, str],
    anchor_cache: dict[Path, set[str]],
    viz_results_data: dict | None,
) -> list[dict[str, str]]:
    """Build flagship result cards whose declaration/result links are verified to resolve."""
    results_by_id: dict[str, dict] = {}
    if viz_results_data:
        for r in viz_results_data.get("results", {}).get("results", []):
            if isinstance(r, dict) and r.get("id"):
                results_by_id[str(r["id"])] = r
    has_results_page = doc_exists(docs, "viz/results.html")
    cards: list[dict[str, str]] = []
    for spec in FLAGSHIP_SPECS:
        rid = spec["result_id"]
        reg = results_by_id.get(rid) if rid else None
        cand_decls: list[str] = []
        if spec["decl"]:
            cand_decls.append(spec["decl"])
        if reg:
            for pair in reg.get("theorems") or []:
                if isinstance(pair, list) and pair and pair[0] and str(pair[0]) not in cand_decls:
                    cand_decls.append(str(pair[0]))
        decl_url = ""
        chosen_decl = ""
        for d in cand_decls:
            resolved = resolve_verified_decl_url(docs, decl_links, anchor_cache, d)
            if resolved:
                decl_url = resolved
                chosen_decl = d
                break
        result_url = f"viz/results.html#r={quote(rid)}" if (reg and has_results_page) else ""
        if not decl_url and not result_url:
            continue
        short_decl = chosen_decl.removeprefix("Cslib.") if chosen_decl else ""
        cards.append({
            "title": str(reg["title"]) if (reg and reg.get("title") and not spec["title"]) else spec["title"],
            "area": spec["area"],
            "source": spec["source"],
            "decl": short_decl,
            "decl_url": decl_url,
            "result_url": result_url,
        })
    return cards


def collect_site_metrics(
    *,
    docs: Path,
    decl_counts: dict[str, int],
    viz_index_data: dict | None,
    viz_results_data: dict | None,
    viz_textbooks_data: dict | None,
    viz_standards_data: dict | None = None,
    class_info: dict[str, object],
    assumptions: list[dict[str, str]],
    bib_keys: set[str],
    fallback_sha: str,
) -> dict[str, object]:
    """Assemble live library statistics with graceful fallbacks across available artifacts."""
    sha = fallback_sha
    repo_url = DEFAULT_REPO_URL
    build_date = ""
    theorems = decl_counts["theorems"]
    definitions = decl_counts["definitions"]
    modules = decl_counts["frontier_modules"] or decl_counts["modules"]
    lib_code = 0

    if viz_index_data:
        meta = viz_index_data.get("meta") or {}
        if isinstance(meta.get("sha"), str) and meta["sha"]:
            sha = meta["sha"]
        if isinstance(meta.get("repoUrl"), str) and meta["repoUrl"]:
            repo_url = meta["repoUrl"]
        if isinstance(meta.get("time"), (int, float)) and meta["time"] > 0:
            build_date = datetime.fromtimestamp(meta["time"], tz=timezone.utc).strftime("%Y-%m-%d UTC")
        headline = viz_index_data.get("headline") or {}
        if isinstance(headline.get("theorems"), int) and headline["theorems"] > 0:
            theorems = headline["theorems"]
        if isinstance(headline.get("definitions"), int) and headline["definitions"] > 0:
            definitions = headline["definitions"]
        daily = viz_index_data.get("daily") or {}
        rows = daily.get("rows")
        if isinstance(rows, dict):
            mod_series = rows.get("modules")
            if isinstance(mod_series, list) and mod_series and isinstance(mod_series[-1], int):
                modules = max(modules, mod_series[-1])
            loc_series = rows.get("lib_code")
            if isinstance(loc_series, list) and loc_series and isinstance(loc_series[-1], int):
                lib_code = loc_series[-1]
        elif isinstance(rows, list) and rows and isinstance(rows[-1], dict):
            last_row = rows[-1]
            if isinstance(last_row.get("modules"), int):
                modules = max(modules, last_row["modules"])
            if isinstance(last_row.get("lib_code"), int):
                lib_code = last_row["lib_code"]

    if not lib_code and (docs / "stats/data.json").is_file():
        try:
            sdata = json.loads((docs / "stats/data.json").read_text(encoding="utf-8"))
            snaps = sdata.get("snapshots") or []
            if isinstance(snaps, list) and snaps and isinstance(snaps[-1], dict):
                lib_cat = (snaps[-1].get("categories") or {}).get("library") or {}
                if isinstance(lib_cat, dict):
                    lib_code = int(lib_cat.get("code") or 0)
                    if not modules and isinstance(lib_cat.get("files"), int):
                        modules = lib_cat["files"]
        except (ValueError, TypeError, json.JSONDecodeError):
            pass

    results_count = 0
    if viz_results_data:
        rlist = viz_results_data.get("results", {}).get("results")
        if isinstance(rlist, list):
            results_count = len(rlist)

    audited_total = 0
    audited_formalizable = 0
    audited_covered = 0
    if viz_textbooks_data:
        for book in viz_textbooks_data.get("textbooks", {}).get("books") or []:
            if isinstance(book, dict) and isinstance(book.get("rows"), list):
                for r in book["rows"]:
                    audited_total += 1
                    cls_val = str(r[3]) if isinstance(r, list) and len(r) > 3 else ""
                    if cls_val != "Not reusable":
                        audited_formalizable += 1
                    if cls_val.startswith("Covered"):
                        audited_covered += 1

    standards_count = 0
    standards_foundations = 0
    standards_test_vectors = 0
    standards_security_proofs = 0
    if viz_standards_data:
        sp = viz_standards_data.get("standards") or {}
        if isinstance(sp, dict):
            slist = sp.get("standards")
            if isinstance(slist, list):
                for s in slist:
                    if not isinstance(s, dict):
                        continue
                    bs = s.get("badges") or []
                    is_foundations = bool(s.get("foundations_only")) or ("Foundations only" in bs)
                    if is_foundations:
                        standards_foundations += 1
                        continue
                    standards_count += 1
                    if "Test Vectors" in bs:
                        standards_test_vectors += 1
                    if "Security Proof" in bs:
                        standards_security_proofs += 1

    std_assumptions = sum(1 for a in assumptions if a["status"] == "standard")
    return {
        "sha": sha,
        "repo_url": repo_url,
        "build_date": build_date,
        "modules": modules,
        "theorems": theorems,
        "definitions": definitions,
        "lib_code": lib_code,
        "results_count": results_count,
        "audited_total": audited_total,
        "audited_formalizable": audited_formalizable,
        "audited_covered": audited_covered,
        "standards_count": standards_count,
        "standards_foundations": standards_foundations,
        "standards_test_vectors": standards_test_vectors,
        "standards_security_proofs": standards_security_proofs,
        "class_count": len(class_info.get("classes", [])),  # type: ignore[arg-type]
        "class_theorems": len(class_info.get("theorems", [])),  # type: ignore[arg-type]
        "assumptions_count": len(assumptions),
        "std_assumptions": std_assumptions,
        "bib_count": len(bib_keys),
    }


def render_homepage(
    *,
    docs: Path,
    metrics: dict[str, object],
    guide_chapters: list[tuple[str, str]],
    flagships: list[dict[str, str]],
) -> str:
    """Render the unified project landing page written to `docs/index.html`."""

    def pill_row(pairs: list[tuple[str, str]]) -> str:
        live = [
            f'<a href="{esc(url)}">{esc(lbl)}</a>'
            for url, lbl in pairs if doc_exists(docs, url)
        ]
        return f'<div class="csf-pill-links">{"".join(live)}</div>' if live else ""

    def card(swatch: str, title: str, primary_url: str, desc: str, links: list[tuple[str, str]]) -> str:
        heading = (
            f'<a href="{esc(primary_url)}">{esc(title)}</a>'
            if primary_url and doc_exists(docs, primary_url)
            else esc(title)
        )
        return (
            '<section class="csf-card">'
            f'<div class="csf-card-head"><span class="csf-swatch" style="background:var({swatch})"></span>'
            f"<h3>{heading}</h3></div>"
            f"<p>{desc}</p>"
            f"{pill_row(links)}"
            "</section>"
        )

    # Hero primary actions
    ctas: list[str] = []
    if doc_exists(docs, "guide/"):
        ctas.append('<a class="csf-btn csf-btn-primary" href="guide/">Read the Guide</a>')
    if doc_exists(docs, "viz/results.html"):
        ctas.append('<a class="csf-btn" href="viz/results.html">Explore Results</a>')
    if doc_exists(docs, "viz/standards.html"):
        ctas.append('<a class="csf-btn" href="viz/standards.html">Crypto Standards</a>')
    if doc_exists(docs, "class-inclusions/"):
        ctas.append('<a class="csf-btn" href="class-inclusions/">Complexity Classes</a>')
    if doc_exists(docs, "maps/"):
        ctas.append('<a class="csf-btn" href="maps/">Domain Maps</a>')
    if doc_exists(docs, "playground/"):
        ctas.append('<a class="csf-btn" href="playground/">Playgrounds</a>')
    if doc_exists(docs, "search.html"):
        ctas.append('<a class="csf-btn" href="search.html">API Search</a>')
    if doc_exists(docs, "workflows/"):
        ctas.append('<a class="csf-btn" href="workflows/">Contributor Workflows</a>')

    # Live metric tiles
    metric_tiles: list[str] = []

    def add_metric(val: str, lbl: str, sub: str, url: str) -> None:
        if url and doc_exists(docs, url):
            metric_tiles.append(
                f'<a class="csf-metric" href="{esc(url)}">'
                f'<span class="csf-metric-val">{esc(val)}</span>'
                f'<span class="csf-metric-lbl">{esc(lbl)}</span>'
                f'<span class="csf-metric-sub">{esc(sub)}</span></a>'
            )
        else:
            metric_tiles.append(
                '<div class="csf-metric">'
                f'<span class="csf-metric-val">{esc(val)}</span>'
                f'<span class="csf-metric-lbl">{esc(lbl)}</span>'
                f'<span class="csf-metric-sub">{esc(sub)}</span></div>'
            )

    if int(metrics["modules"]):  # type: ignore[arg-type]
        sub = (
            f"{fmt_compact(int(metrics['lib_code']))} lines of Lean code"  # type: ignore[arg-type]
            if int(metrics["lib_code"]) else "Compiled Lean modules"  # type: ignore[arg-type]
        )
        add_metric(
            fmt_int(int(metrics["modules"])),  # type: ignore[arg-type]
            "Library modules",
            sub,
            "viz/modules.html" if doc_exists(docs, "viz/modules.html") else "api.html",
        )
    if int(metrics["theorems"]):  # type: ignore[arg-type]
        defs = int(metrics["definitions"])  # type: ignore[arg-type]
        add_metric(
            fmt_int(int(metrics["theorems"])),  # type: ignore[arg-type]
            "Kernel-checked theorems",
            f"+ {fmt_int(defs)} definitions" if defs else "Searchable in the API index",
            "search.html",
        )
    if int(metrics["results_count"]):  # type: ignore[arg-type]
        aud_form = int(metrics.get("audited_formalizable") or 0)  # type: ignore[arg-type]
        aud_tot = int(metrics["audited_total"])  # type: ignore[arg-type]
        aud_cov = int(metrics["audited_covered"])  # type: ignore[arg-type]
        if aud_form:
            sub = f"{fmt_int(aud_cov)}/{fmt_int(aud_form)} formalizable textbook items covered"
        elif aud_tot:
            sub = f"{fmt_int(aud_cov)}/{fmt_int(aud_tot)} textbook audit items covered"
        else:
            sub = "Linked to sources and dependency cones"
        add_metric(
            fmt_int(int(metrics["results_count"])),  # type: ignore[arg-type]
            "Registered cited results",
            sub,
            "viz/results.html",
        )
    if int(metrics.get("standards_count") or 0):  # type: ignore[arg-type]
        stv = int(metrics.get("standards_test_vectors") or 0)  # type: ignore[arg-type]
        ssp = int(metrics.get("standards_security_proofs") or 0)  # type: ignore[arg-type]
        sfo = int(metrics.get("standards_foundations") or 0)  # type: ignore[arg-type]
        std_sub = f"{stv} test vectors · {ssp} security proofs"
        if sfo:
            std_sub += f" · {sfo} foundations-only"
        add_metric(
            fmt_int(int(metrics["standards_count"])),  # type: ignore[arg-type]
            "Cryptographic standards",
            std_sub,
            "viz/standards.html",
        )
    if int(metrics["class_count"]):  # type: ignore[arg-type]
        ct = int(metrics["class_theorems"])  # type: ignore[arg-type]
        add_metric(
            fmt_int(int(metrics["class_count"])),  # type: ignore[arg-type]
            "Complexity classes mapped",
            f"{ct} inclusion/separation theorems linked" if ct else "Uniform and circuit classes",
            "class-inclusions/",
        )
    if int(metrics["assumptions_count"]):  # type: ignore[arg-type]
        std = int(metrics["std_assumptions"])  # type: ignore[arg-type]
        add_metric(
            fmt_int(int(metrics["assumptions_count"])),  # type: ignore[arg-type]
            "Tracked crypto assumptions",
            f"{std} standard · audited by CI",
            "workflows/assumptions.html",
        )
    if int(metrics["bib_count"]):  # type: ignore[arg-type]
        add_metric(
            fmt_int(int(metrics["bib_count"])),  # type: ignore[arg-type]
            "Cited sources",
            "Textbooks, papers and specifications",
            "references.html",
        )

    # Visitor tracks
    track_cards: list[str] = []
    if doc_exists(docs, "guide/"):
        guide_links = guide_chapters[:6] or [("guide/", "Browse chapters")]
        track_cards.append(card(
            "--csf-s1",
            "Learn in the Guide",
            "guide/",
            "Walk through checked tutorials whose Lean examples are elaborated against the "
            "library on every build — from a hands-on SQL join-size proof under three-valued "
            "<code>NULL</code> semantics to Karp reductions, graph matching, streaming sketches, "
            "and fixed-point logic.",
            guide_links,
        ))
    if (
        doc_exists(docs, "viz/results.html")
        or doc_exists(docs, "viz/textbooks.html")
        or doc_exists(docs, "viz/standards.html")
    ):
        has_standards = doc_exists(docs, "viz/standards.html")
        track_cards.append(card(
            "--csf-s2",
            "Explore Results, Books & Standards" if has_standards else "Explore Results & Books",
            (
                "viz/results.html" if doc_exists(docs, "viz/results.html")
                else "viz/standards.html" if has_standards
                else "viz/textbooks.html"
            ),
            "Inspect registered theorems alongside their source citations, explicit scope notes, "
            "and transitive declaration cones, or track chapter-by-chapter formalization status "
            + (
                "across textbooks and browse IETF/CFRG, NIST, and C2SP cryptographic standards."
                if has_standards
                else "across textbooks."
            ),
            [
                ("viz/results.html", "Registered results"),
                ("viz/textbooks.html", "Textbook coverage"),
                ("viz/standards.html", "Crypto standards"),
                ("references.html", "Bibliography"),
            ],
        ))
    if doc_exists(docs, "class-inclusions/") or doc_exists(docs, "maps/"):
        map_links: list[tuple[str, str]] = [("class-inclusions/", "Class inclusion tables")]
        if doc_exists(docs, "maps/"):
            map_links.append(("maps/", "All domain maps"))
            map_links.extend(discover_subsite_pages(docs, "maps")[:4])
        track_cards.append(card(
            "--csf-s3",
            "Interactive CS Maps",
            "maps/" if doc_exists(docs, "maps/") else "class-inclusions/",
            "See how uniform and circuit complexity classes relate — distinguishing directly "
            "proved theorems, chained consequences, unformalized literature facts, and open "
            "questions — rebuilt directly from the compiled declaration index.",
            map_links,
        ))
    if doc_exists(docs, "playground/"):
        pg_links = [("playground/", "All playgrounds"), *discover_subsite_pages(docs, "playground")[:4]]
        track_cards.append(card(
            "--csf-s5",
            "Verified Playgrounds",
            "playground/",
            "Experiment with algorithms, query evaluators, reductions, and proof checkers right "
            "in the browser on interactive sandboxes cross-checked against Lean definitions.",
            pg_links,
        ))
    if doc_exists(docs, "api.html") or doc_exists(docs, "search.html"):
        track_cards.append(card(
            "--csf-s7",
            "API Reference & Search",
            "api.html" if doc_exists(docs, "api.html") else "search.html",
            "Browse every module in <code>CslibFrontier</code> and pinned <code>Cslib</code>, "
            "inspect exact encodings and type signatures, jump to source lines, and search "
            "declarations by name and kind.",
            [
                ("search.html", "Declaration search"),
                ("api.html", "API index"),
                ("CslibFrontier.html", "CslibFrontier root"),
                ("tactics.html", "Tactics"),
                ("foundational_types.html", "Foundational types"),
            ],
        ))
    if doc_exists(docs, "workflows/"):
        track_cards.append(card(
            "--csf-s4",
            "Contributor Workflows",
            "workflows/",
            "Read the maintained development procedures on the web: setting up a checkout, "
            "choosing encodings and cost models, proving efficiency bounds, auditing crypto "
            "assumptions, troubleshooting, and reviewing changes.",
            [
                ("workflows/getting-started.html", "Get started"),
                ("workflows/choosing-models.html", "Choose a model"),
                ("workflows/deterministic-workflows.html", "Deterministic bounds"),
                ("workflows/probabilistic-workflows.html", "Probabilistic programs"),
                ("workflows/assumptions.html", "Crypto assumptions"),
                ("workflows/commands.html", "Commands"),
            ],
        ))
    if doc_exists(docs, "viz/") or doc_exists(docs, "stats/"):
        track_cards.append(card(
            "--csf-s6",
            "Observatory",
            "viz/" if doc_exists(docs, "viz/") else "stats/",
            "Follow nightly repository briefings, dependency graphs, area growth curves, pull "
            "request history, disclosed worker activity, and daily Tokei line-count exports.",
            [
                ("viz/", "Nightly briefing"),
                ("viz/crypto-graph.html", "Crypto graph"),
                ("viz/modules.html", "Modules"),
                ("viz/areas.html", "Areas"),
                ("viz/prs.html", "Pull requests"),
                ("viz/agents.html", "Worker activity"),
                ("stats/", "Source history (CSV/JSON)"),
            ],
        ))

    # Flagship results strip
    flagship_section = ""
    if flagships:
        fcards: list[str] = []
        for f in flagships:
            links_parts: list[str] = []
            if f["decl_url"]:
                links_parts.append(
                    f'<a href="{esc(f["decl_url"])}"><code>{esc(f["decl"])}</code></a>'
                )
            if f["result_url"]:
                links_parts.append(f'<a href="{esc(f["result_url"])}">Scope &amp; cone</a>')
            fcards.append(
                '<article class="csf-flag">'
                '<div class="csf-flag-meta">'
                f'<span class="csf-flag-area">{esc(f["area"])}</span>'
                f'<span>{esc(f["source"])}</span>'
                "</div>"
                f'<div class="csf-flag-title">{esc(f["title"])}</div>'
                f'<div class="csf-flag-links">{"".join(links_parts)}</div>'
                "</article>"
            )
        all_results_link = (
            '<a class="csf-sec-sub" href="viz/results.html">Browse all registered results →</a>'
            if doc_exists(docs, "viz/results.html") else ""
        )
        flagship_section = (
            '<div class="csf-sec-head">'
            "<h2>Selected formalized results</h2>"
            f"{all_results_link}"
            "</div>\n"
            f'<div class="csf-flagships">{"".join(fcards)}</div>\n'
        )

    repo_url = str(metrics["repo_url"])
    sha = str(metrics["sha"])
    short_sha = sha[:12]
    build_date = str(metrics["build_date"])
    commit_link = (
        f'<a href="{esc(repo_url)}/commit/{esc(quote(sha))}"><code>{esc(short_sha)}</code></a>'
        if re.fullmatch(r"[0-9a-f]{7,40}", sha)
        else f"<code>{esc(short_sha)}</code>"
    )
    when_note = f" on {esc(build_date)}" if build_date else ""

    metrics_section = ""
    if metric_tiles:
        metrics_section = (
            f'<div class="csf-metrics">{"".join(metric_tiles)}</div>\n'
            '<p class="csf-note">Counts are extracted from the compiled Lean artifacts and '
            "checked registries of this build; open each declaration or registered result for its "
            "exact computational model, encoding, and hypotheses.</p>\n"
        )

    involve_agent_links = pill_row([
        ("workflows/getting-started.html", "Get started"),
        ("workflows/contributing.html", "Contribute & review"),
        ("workflows/agent-operations.html", "Agent operations"),
    ])

    return (
        "<!doctype html>\n"
        '<html lang="en" data-site-shell="home" data-csf-surface="home"><head>\n'
        '<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        "<title>cslib-frontier · Computer science formalized in Lean 4</title>\n"
        '<meta name="description" content="Machine-checked computer science in Lean 4 — '
        "algorithms, data structures, complexity, cryptography, logic, languages, learning "
        'and game theory, building on CSLib.">\n'
        + ('<link rel="icon" href="favicon.svg">\n' if (docs / "favicon.svg").is_file() else "")
        + "</head><body>\n"
        '<main class="csf-home">\n'
        '<section class="csf-hero">\n'
        '<p class="csf-eyebrow">Lean 4 formalization library · building on CSLib</p>\n'
        "<h1>Computer science, checked step by step in Lean.</h1>\n"
        '<p class="csf-lead"><strong>cslib-frontier</strong> develops machine-checked definitions, '
        "algorithms, reductions, complexity separations, cryptographic security proofs, and "
        "semantics in Lean 4 for upstreaming to "
        f'<a href="{esc(UPSTREAM_CSLIB_URL)}">CSLib</a>. '
        "Every tutorial, table, and explorer below is generated directly from the compiled library.</p>\n"
        '<div class="csf-hero-search">'
        '<button type="button" class="csf-hero-search-btn" data-csf-open-search>'
        "<span>⌕ Search results, guides, classes, crypto assumptions, workflows…</span>"
        "<kbd data-csf-kbd>⌘K</kbd></button>"
        "</div>\n"
        f'<div class="csf-cta-row">{"".join(ctas)}</div>\n'
        "</section>\n"
        f"{metrics_section}"
        '<div class="csf-sec-head">'
        "<h2>Explore the site</h2>"
        '<p class="csf-sec-sub">Choose a path by what you want to learn, look up, or build.</p>'
        "</div>\n"
        f'<div class="csf-tracks">{"".join(track_cards)}</div>\n'
        f"{flagship_section}"
        '<div class="csf-sec-head">'
        "<h2>Get involved</h2>"
        f'<a class="csf-sec-sub" href="{esc(repo_url)}">View repository on GitHub →</a>'
        "</div>\n"
        '<div class="csf-involve">'
        '<section class="csf-card">'
        '<div class="csf-card-head"><span class="csf-swatch" style="background:var(--csf-s2)"></span>'
        "<h3>Share an idea</h3></div>"
        "<p>What theorem, algorithm, or reduction do you wish you could look up here? Describe it "
        "in your own words — a textbook page, a paper citation, or a concrete example helps "
        "contributors formalize the faithful statement in Lean.</p>"
        f'<div class="csf-pill-links"><a href="{esc(NEW_IDEA_URL)}">Suggest an idea</a>'
        f'<a href="{esc(repo_url)}/issues">Browse open issues</a></div>'
        "</section>"
        '<section class="csf-card">'
        '<div class="csf-card-head"><span class="csf-swatch" style="background:var(--csf-s1)"></span>'
        "<h3>Bring an AI coding agent</h3></div>"
        "<p>Pick an open issue, ask your agent what is already proved and how its encodings work, "
        "verify every hypothesis against the cited source, check the proof in Lean, and disclose "
        "how the agent helped when opening a pull request for review.</p>"
        f"{involve_agent_links}"
        "</section>"
        "</div>\n"
        "</main>\n"
        '<footer class="csf-footer">'
        f"<span>Built from commit {commit_link}{when_note} · Apache 2.0 license.</span>"
        f'<a class="csf-footer-badge" href="{esc(NAMESPACE_URL)}">'
        f'<img src="{esc(NAMESPACE_BADGE_URL)}" alt="CI powered by Namespace" height="20"></a>'
        f'<span><a href="{esc(repo_url)}">cslib-community/cslib-frontier</a> · '
        f'<a href="{esc(UPSTREAM_CSLIB_URL)}">leanprover/cslib</a></span>'
        "</footer>\n"
        "</body></html>\n"
    )


# ---------------------------------------------------------------------------
# Top-level site shell orchestrator
# ---------------------------------------------------------------------------

def collect_shell_target_pages(docs: Path) -> list[Path]:
    """Return all HTML pages that receive the shared global top navigation bar."""
    targets: list[Path] = []
    index_page = docs / "index.html"
    if index_page.is_file():
        targets.append(index_page)
    for name in DOCGEN_SHELL_PAGES:
        p = docs / name
        if p.is_file():
            targets.append(p)
    guide_dir = docs / "guide"
    if guide_dir.is_dir():
        for p in sorted(guide_dir.rglob("*.html")):
            parts = p.relative_to(guide_dir).parts
            if any(part.startswith("-") or part == "find" for part in parts):
                continue
            targets.append(p)
    for sub in ("viz", "class-inclusions", "stats", "workflows", "maps", "playground"):
        sub_dir = docs / sub
        if not sub_dir.is_dir():
            continue
        for p in sorted(sub_dir.rglob("*.html")):
            parts = p.relative_to(sub_dir).parts
            if any(part.startswith(".") for part in parts):
                continue
            targets.append(p)
    return targets


def build_site_shell(
    docs: Path,
    *,
    repo: Path = ROOT,
    sha: str | None = None,
) -> dict[str, int]:
    """Generate the landing page, workflows, search index and shared nav across `docs`."""
    docs = docs.resolve()
    repo = repo.resolve()
    if not docs.is_dir():
        raise ValueError(f"Missing documentation directory: {docs}")

    anchor_cache: dict[Path, set[str]] = {}
    preserve_api_index(docs)

    # Write shared static shell assets first so link checks see them immediately.
    (docs / "site-shell.css").write_text(SITE_SHELL_CSS, encoding="utf-8")
    (docs / "site-shell.js").write_text(SITE_SHELL_JS, encoding="utf-8")

    decl_links, decl_counts = load_declaration_index(docs)
    bib_keys = load_bibliography_keys(docs, repo)
    viz_index_data = extract_embedded_json(docs / "viz/index.html")
    viz_results_data = extract_embedded_json(docs / "viz/results.html")
    viz_textbooks_data = extract_embedded_json(docs / "viz/textbooks.html")
    viz_standards_data = extract_embedded_json(docs / "viz/standards.html")
    class_info = parse_class_inclusions(docs)
    assumptions = parse_assumptions_inventory(repo, docs, decl_links, anchor_cache)
    guide_chapters, guide_items = discover_guide_entries(docs)

    fallback_sha = sha or git_head_sha(repo)
    metrics = collect_site_metrics(
        docs=docs,
        decl_counts=decl_counts,
        viz_index_data=viz_index_data,
        viz_results_data=viz_results_data,
        viz_textbooks_data=viz_textbooks_data,
        viz_standards_data=viz_standards_data,
        class_info=class_info,
        assumptions=assumptions,
        bib_keys=bib_keys,
        fallback_sha=fallback_sha,
    )

    workflow_items = build_workflows(
        docs=docs,
        repo=repo,
        sha=str(metrics["sha"]),
        repo_url=str(metrics["repo_url"]),
        assumptions=assumptions,
    )

    flagships = resolve_flagship_cards(
        docs=docs,
        decl_links=decl_links,
        anchor_cache=anchor_cache,
        viz_results_data=viz_results_data,
    )
    homepage_html = render_homepage(
        docs=docs,
        metrics=metrics,
        guide_chapters=guide_chapters,
        flagships=flagships,
    )
    (docs / "index.html").write_text(homepage_html, encoding="utf-8")

    nav_items = site_nav_items(docs)
    update_docgen_navbar(docs, nav_items)

    search_items = build_search_index(
        docs=docs,
        nav_items=nav_items,
        viz_results_data=viz_results_data,
        viz_textbooks_data=viz_textbooks_data,
        viz_standards_data=viz_standards_data,
        class_info=class_info,
        assumptions=assumptions,
        guide_items=guide_items,
        workflow_items=workflow_items,
        decl_links=decl_links,
        anchor_cache=anchor_cache,
    )
    core_search_items = [row for row in search_items if row.get("kind") != "Textbook"]
    textbook_search_items = [row for row in search_items if row.get("kind") == "Textbook"]
    (docs / "site-search.json").write_text(
        json.dumps(core_search_items, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    textbooks_index_path = docs / "site-search-textbooks.json"
    if textbook_search_items:
        textbooks_index_path.write_text(
            json.dumps(textbook_search_items, ensure_ascii=False, separators=(",", ":")),
            encoding="utf-8",
        )
    elif textbooks_index_path.is_file() or textbooks_index_path.is_symlink():
        textbooks_index_path.unlink()

    targets = collect_shell_target_pages(docs)
    injected = sum(1 for page in targets if inject_shell_into_page(page, docs, nav_items))
    return {
        "pages_with_shell": len(targets),
        "pages_updated": injected,
        "workflow_pages": len(list((docs / "workflows").glob("*.html"))) if (docs / "workflows").is_dir() else 0,
        "search_entries": len(core_search_items),
        "textbook_search_entries": len(textbook_search_items),
        "flagship_cards": len(flagships),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--docs", type=Path, default=DEFAULT_DOCS,
        help="assembled documentation root (default: docbuild/.lake/build/doc)",
    )
    parser.add_argument(
        "--repo", type=Path, default=ROOT,
        help="repository root containing manual/ and references.bib",
    )
    parser.add_argument("--sha", help="override source commit SHA for GitHub links")
    args = parser.parse_args(argv)
    try:
        summary = build_site_shell(args.docs, repo=args.repo, sha=args.sha)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Site shell build failed: {error}\n")
    print(
        f"Assembled site shell across {summary['pages_with_shell']} pages "
        f"({summary['workflow_pages']} workflow pages, "
        f"{summary['search_entries']} search entries, "
        f"{summary['flagship_cards']} flagship results)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
