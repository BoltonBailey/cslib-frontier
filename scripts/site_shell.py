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
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from check_docs import API_DOCS_URL, effective_page_dir
from site_pages import discover_subsite_pages, doc_exists, esc, guide_pages, resolve_verified_decl_url
from site_search import (
    build_search_index, discover_guide_entries, parse_class_inclusions, write_search_indexes,
)
from site_workflows import WORKFLOW_SPECS, build_workflows, parse_assumptions_inventory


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
BIB_ENTRY_RE = re.compile(r"^\s*@\w+\s*\{\s*([^,\s]+)\s*,", re.MULTILINE)

DOCGEN_SHELL_PAGES = (
    "api.html",
    "search.html",
    "foundational_types.html",
    "tactics.html",
    "references.html",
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
.csf-search-btn, .csf-cite-btn, .csf-theme-btn {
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
.csf-search-btn:hover, .csf-cite-btn:hover, .csf-theme-btn:hover {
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
  .csf-search-label, .csf-cite-label, .csf-search-btn kbd { display: none; }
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

  let citeLoader = null;

  function openCiteModal(triggerEl) {
    closePalette();
    const opts = {
      root,
      sha: (bar && bar.getAttribute("data-csf-sha")) || "",
      buildDate: (bar && bar.getAttribute("data-csf-date")) || "",
      triggerEl: triggerEl || document.activeElement,
    };
    if (window.__csfCite && typeof window.__csfCite.open === "function") {
      window.__csfCite.open(opts);
      return;
    }
    if (!citeLoader) {
      citeLoader = new Promise((resolve, reject) => {
        const sc = document.createElement("script");
        sc.src = new URL(resolveUrl("site-cite.js"), document.baseURI).href;
        sc.onload = () => resolve();
        sc.onerror = () => {
          citeLoader = null;
          reject(new Error("site-cite.js unavailable"));
        };
        (document.head || document.documentElement).appendChild(sc);
      });
    }
    citeLoader.then(() => {
      if (window.__csfCite && typeof window.__csfCite.open === "function") {
        window.__csfCite.open(opts);
      }
    }).catch(() => {});
  }

  document.addEventListener("click", (ev) => {
    const t = ev.target && ev.target.closest && ev.target.closest("[data-csf-toggle-theme]");
    if (t) {
      ev.preventDefault();
      applyTheme(effectiveDark() ? "light" : "dark", true);
      return;
    }
    const c = ev.target && ev.target.closest && ev.target.closest("[data-csf-open-cite]");
    if (c) {
      ev.preventDefault();
      openCiteModal(c);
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
    if (window.__csfCite && typeof window.__csfCite.close === "function") {
      window.__csfCite.close();
    }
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


SITE_CITE_JS = r"""// cslib-frontier client-side BibTeX citation generator and modal (lazy-loaded on demand).
(function () {
  "use strict";
  if (window.__csfCite) return;

  const DEFAULT_META = {
    title: "cslib-frontier",
    author: "The cslib-frontier contributors",
    siteUrl: "https://www.cslib.io/cslib-frontier/",
    repoUrl: "https://github.com/cslib-community/cslib-frontier",
    sha: "",
    buildDate: "",
  };

  const TEXT_MAP = {
    "\\": "\\textbackslash{}",
    "{": "\\{",
    "}": "\\}",
    "&": "\\&",
    "%": "\\%",
    "$": "\\$",
    "#": "\\#",
    "_": "\\_",
    "^": "\\^{}",
    "~": "\\~{}",
    "\u2013": "--",
    "\u2014": "---",
    "\u2018": "`",
    "\u2019": "'",
    "\u201c": "``",
    "\u201d": "''",
    "\u00b7": "--",
  };

  const SUB_MAP = {
    "\u2080": "0",
    "\u2081": "1",
    "\u2082": "2",
    "\u2083": "3",
    "\u2084": "4",
    "\u2085": "5",
    "\u2086": "6",
    "\u2087": "7",
    "\u2088": "8",
    "\u2089": "9",
    "\u208a": "+",
    "\u208b": "-",
    "\u1d62": "i",
    "\u2096": "k",
    "\u2097": "l",
    "\u2098": "m",
    "\u2099": "n",
    "\u1d65": "v",
  };

  const SUP_MAP = {
    "\u2070": "0",
    "\u00b9": "1",
    "\u00b2": "2",
    "\u00b3": "3",
    "\u2074": "4",
    "\u2075": "5",
    "\u2076": "6",
    "\u2077": "7",
    "\u2078": "8",
    "\u2079": "9",
    "\u207a": "+",
    "\u207b": "-",
    "\u2071": "i",
    "\u1d4f": "k",
    "\u207f": "n",
    "\u1d56": "p",
  };

  const MATH_MAP = {
    "\u2286": "\\subseteq ",
    "\u228a": "\\subsetneq ",
    "\u2282": "\\subset ",
    "\u2260": "\\neq ",
    "\u2264": "\\leq ",
    "\u2265": "\\geq ",
    "\u2229": "\\cap ",
    "\u222a": "\\cup ",
    "\u2192": "\\to ",
    "\u2295": "\\oplus ",
    "\u00d7": "\\times ",
    "\u00ac": "\\neg ",
    "\u2200": "\\forall ",
    "\u2203": "\\exists ",
    "\u211d": "\\mathbb{R}",
    "\u2124": "\\mathbb{Z}",
    "\u2113": "\\ell ",
    "\u03a3": "\\Sigma",
    "\u03a0": "\\Pi",
    "\u0394": "\\Delta",
    "\u0393": "\\Gamma",
    "\u0398": "\\Theta",
    "\u039b": "\\Lambda",
    "\u03a9": "\\Omega",
    "\u03b1": "\\alpha",
    "\u03b2": "\\beta",
    "\u03b3": "\\gamma",
    "\u03b4": "\\delta",
    "\u03b5": "\\varepsilon",
    "\u03b6": "\\zeta",
    "\u03b7": "\\eta",
    "\u03b8": "\\theta",
    "\u03b9": "\\iota",
    "\u03ba": "\\kappa",
    "\u03bb": "\\lambda",
    "\u03bc": "\\mu",
    "\u03c0": "\\pi",
    "\u03c1": "\\rho",
    "\u03c3": "\\sigma",
    "\u03c4": "\\tau",
    "\u03c6": "\\varphi",
    "\u03d5": "\\phi",
    "\u03c7": "\\chi",
    "\u03c8": "\\psi",
    "\u03c9": "\\omega",
  };

  const KEY_TRANSLITERATE = {
    "\u03a3": "_sigma_",
    "\u03a0": "_pi_",
    "\u0394": "_delta_",
    "\u0393": "_gamma_",
    "\u0398": "_theta_",
    "\u039b": "_lambda_",
    "\u03a9": "_omega_",
    "\u03b1": "_alpha_",
    "\u03b2": "_beta_",
    "\u03b3": "_gamma_",
    "\u03b4": "_delta_",
    "\u03b5": "_epsilon_",
    "\u03b6": "_zeta_",
    "\u03b7": "_eta_",
    "\u03b8": "_theta_",
    "\u03b9": "_iota_",
    "\u03ba": "_kappa_",
    "\u03bb": "_lambda_",
    "\u03bc": "_mu_",
    "\u03c0": "_pi_",
    "\u03c1": "_rho_",
    "\u03c3": "_sigma_",
    "\u03c4": "_tau_",
    "\u03c6": "_phi_",
    "\u03d5": "_phi_",
    "\u03c7": "_chi_",
    "\u03c8": "_psi_",
    "\u03c9": "_omega_",
    "\u2295": "_parity_",
    "\u2203": "_exists_",
    "\u2200": "_forall_",
    "\u00ac": "_not_",
    "\u2286": "_subseteq_",
    "\u228a": "_ssubset_",
    "\u2282": "_subset_",
    "\u2260": "_neq_",
    "\u2264": "_le_",
    "\u2265": "_ge_",
    "\u2229": "_cap_",
    "\u222a": "_cup_",
    "\u2192": "_to_",
    "\u22a5": "_bot_",
    "\u211d": "_r_",
    "#": "_sharp_",
    "=": "_eq_",
  };

  const CITE_STYLE_CSS = `
.csf-cite-backdrop {
  position: fixed;
  inset: 0;
  z-index: 1250;
  background: rgba(0, 0, 0, 0.46);
  display: flex;
  align-items: flex-start;
  justify-content: center;
  padding: 8vh 14px 20px;
  font: 14px/1.45 var(--csf-font, system-ui, -apple-system, "Segoe UI", sans-serif);
  color: var(--csf-ink, var(--text-color, #111111));
}
.csf-cite-backdrop[hidden] { display: none !important; }
.csf-cite-modal {
  width: min(680px, 100%);
  max-height: 82vh;
  background: var(--csf-raised, var(--body-bg, #ffffff));
  color: var(--csf-ink, var(--text-color, #111111));
  border: 1px solid var(--csf-line, rgba(128, 128, 128, 0.35));
  border-radius: 12px;
  box-shadow: var(--csf-shadow, 0 8px 32px rgba(0, 0, 0, 0.28));
  display: flex;
  flex-direction: column;
  overflow: hidden;
  box-sizing: border-box;
}
.csf-cite-modal *, .csf-cite-modal *::before, .csf-cite-modal *::after { box-sizing: border-box; }
.csf-cite-head {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  padding: 11px 14px;
  border-bottom: 1px solid var(--csf-line, rgba(128, 128, 128, 0.28));
}
.csf-cite-title {
  margin: 0;
  font-size: 15px;
  font-weight: 640;
  color: var(--csf-ink, var(--text-color, #111111));
}
.csf-cite-close {
  border: 1px solid var(--csf-line, rgba(128, 128, 128, 0.35));
  background: var(--csf-surface, var(--header-bg, #f6f6f4));
  color: var(--csf-ink2, var(--text-color, #444444));
  border-radius: 5px;
  padding: 3px 8px;
  font: 11.5px/1.2 var(--csf-mono, ui-monospace, SFMono-Regular, Menlo, Consolas, monospace);
  cursor: pointer;
}
.csf-cite-scopes {
  display: flex;
  gap: 6px;
  flex-wrap: wrap;
  padding: 8px 14px;
  border-bottom: 1px solid var(--csf-line, rgba(128, 128, 128, 0.25));
  background: var(--csf-surface, var(--header-bg, #f6f6f4));
}
.csf-cite-scopes[hidden] { display: none !important; }
.csf-cite-scope-btn {
  border: 1px solid var(--csf-line, rgba(128, 128, 128, 0.35));
  background: transparent;
  color: var(--csf-ink2, var(--text-color, #444444));
  border-radius: 999px;
  padding: 3px 10px;
  font: 12.5px/1.35 var(--csf-font, system-ui, -apple-system, sans-serif);
  cursor: pointer;
}
.csf-cite-scope-btn[aria-pressed="true"] {
  background: var(--csf-hover, rgba(128, 128, 128, 0.14));
  color: var(--csf-ink, var(--text-color, #111111));
  border-color: var(--csf-axis, rgba(128, 128, 128, 0.55));
  font-weight: 620;
}
.csf-cite-body {
  padding: 12px 14px;
  overflow-y: auto;
  flex: 1;
}
.csf-cite-note {
  margin: 0 0 8px;
  font-size: 12.5px;
  color: var(--csf-ink2, var(--text-color, #52514e));
}
.csf-cite-note[hidden] { display: none !important; }
.csf-cite-pre {
  margin: 0;
  padding: 11px 12px;
  border-radius: 8px;
  border: 1px solid var(--csf-line, rgba(128, 128, 128, 0.28));
  background: var(--csf-code-bg, var(--code-bg, #f3f3f3));
  color: var(--csf-ink, var(--text-color, #111111));
  font: 12.5px/1.5 var(--csf-mono, ui-monospace, SFMono-Regular, Menlo, Consolas, monospace);
  overflow-x: auto;
  white-space: pre;
  user-select: all;
}
.csf-cite-actions {
  display: flex;
  align-items: center;
  gap: 8px;
  flex-wrap: wrap;
  margin-top: 10px;
}
.csf-cite-act {
  appearance: none;
  border: 1px solid var(--csf-line, rgba(128, 128, 128, 0.35));
  background: var(--csf-surface, var(--header-bg, #f6f6f4));
  color: var(--csf-ink, var(--text-color, #111111));
  border-radius: 6px;
  padding: 5px 11px;
  font: 13px/1.3 var(--csf-font, system-ui, -apple-system, sans-serif);
  font-weight: 560;
  cursor: pointer;
}
.csf-cite-act-primary {
  background: var(--csf-link, var(--link-color, #256abf));
  border-color: var(--csf-link, var(--link-color, #256abf));
  color: #ffffff;
}
.csf-cite-act:hover { filter: brightness(0.96); }
.csf-cite-status {
  font-size: 12.5px;
  color: var(--csf-ink2, var(--text-color, #52514e));
}
.csf-cite-foot {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  flex-wrap: wrap;
  padding: 9px 14px;
  border-top: 1px solid var(--csf-line, rgba(128, 128, 128, 0.25));
  background: var(--csf-surface, var(--header-bg, #f6f6f4));
  font-size: 12px;
  color: var(--csf-muted, var(--text-color, #666666));
}
.csf-cite-foot a {
  color: var(--csf-link, var(--link-color, #256abf));
  text-decoration: none;
  font-weight: 550;
  white-space: nowrap;
}
.csf-cite-foot a:hover { text-decoration: underline; }
.csf-cite-modal button:focus-visible, .csf-cite-modal a:focus-visible {
  outline: 2px solid var(--csf-focus, #2a78d6);
  outline-offset: 2px;
}
`;

  function escapeBibTeX(raw) {
    const text = String(raw || "").replace(/\s+/g, " ").trim();
    let out = "";
    let inMath = false;
    let subBuf = "";
    let supBuf = "";
    let atomHasSub = false;
    let atomHasSup = false;

    const flushSub = () => {
      if (!subBuf) return;
      out = out.replace(/ +$/, "");
      if (atomHasSub) {
        out += "{}";
        atomHasSup = false;
      }
      out += subBuf.length === 1 ? "_" + subBuf : "_{" + subBuf + "}";
      subBuf = "";
      atomHasSub = true;
    };

    const flushSup = () => {
      if (!supBuf) return;
      out = out.replace(/ +$/, "");
      if (atomHasSup) {
        out += "{}";
        atomHasSub = false;
      }
      out += supBuf.length === 1 ? "^" + supBuf : "^{" + supBuf + "}";
      supBuf = "";
      atomHasSup = true;
    };

    const closeMath = () => {
      flushSub();
      flushSup();
      if (inMath) {
        out = out.replace(/ +$/, "") + "$";
        inMath = false;
        atomHasSub = false;
        atomHasSup = false;
      }
    };

    for (const ch of text) {
      if (Object.prototype.hasOwnProperty.call(SUB_MAP, ch)) {
        if (!inMath) { out += "$"; inMath = true; }
        flushSup();
        subBuf += SUB_MAP[ch];
      } else if (Object.prototype.hasOwnProperty.call(SUP_MAP, ch)) {
        if (!inMath) { out += "$"; inMath = true; }
        flushSub();
        supBuf += SUP_MAP[ch];
      } else if (Object.prototype.hasOwnProperty.call(MATH_MAP, ch)) {
        if (!inMath) { out += "$"; inMath = true; }
        flushSub();
        flushSup();
        out += MATH_MAP[ch];
        atomHasSub = false;
        atomHasSup = false;
      } else if (ch === "\u0304" && !inMath && out.length > 0 && /[A-Za-z]$/.test(out)) {
        out = out.slice(0, -1) + "\\={" + out.slice(-1) + "}";
      } else {
        closeMath();
        out += Object.prototype.hasOwnProperty.call(TEXT_MAP, ch) ? TEXT_MAP[ch] : ch;
      }
    }
    closeMath();
    return out;
  }

  function sanitizeBibUrl(raw) {
    return String(raw || "")
      .trim()
      .replace(/\s+/g, "%20")
      .replace(/\{/g, "%7B")
      .replace(/\}/g, "%7D")
      .replace(/\\/g, "%5C");
  }

  function makeKey(prefix, suffix) {
    const transliterate = (s) => {
      let out = "";
      for (const ch of String(s || "")) {
        out += Object.prototype.hasOwnProperty.call(KEY_TRANSLITERATE, ch)
          ? KEY_TRANSLITERATE[ch]
          : ch;
      }
      return out;
    };
    const clean = (s) =>
      transliterate(s)
        .normalize("NFKD")
        .replace(/\u0304/g, "_bar_")
        .replace(/[\u0300-\u036f]/g, "")
        .replace(/[^A-Za-z0-9]+/g, "_")
        .replace(/^_+|_+$/g, "")
        .toLowerCase();
    const p = clean(prefix) || "cslib_frontier";
    const trimmed = String(suffix || "").replace(/^cslib(?:frontier)?\./i, "");
    const s = clean(trimmed).slice(0, 48).replace(/_+$/g, "");
    return s ? p + "_" + s : p;
  }

  function todayIso() {
    return new Date().toISOString().slice(0, 10);
  }

  function extractGhSha() {
    const a = document.querySelector(".gh_nav_link a[href]");
    if (!a) return "";
    const m = String(a.getAttribute("href") || "").match(
      /github\.com\/[^/]+\/[^/]+\/blob\/([0-9a-f]{7,40})\//i
    );
    return m ? m[1] : "";
  }

  function cleanPageTitle(raw, siteTitle) {
    let t = String(raw || "").replace(/\s+/g, " ").trim();
    const escTitle = String(siteTitle || "cslib-frontier").replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    t = t.replace(new RegExp("\\s*(?:[\u00b7\u2014\u2013|\\-])\\s*" + escTitle + "\\s*$", "i"), "");
    t = t.replace(new RegExp("^" + escTitle + "\\s*(?:[\u00b7\u2014\u2013|\\-])\\s*", "i"), "");
    return t.trim();
  }

  function canonicalUrl(root, siteUrl, hashOverride) {
    const baseHref = String(siteUrl || DEFAULT_META.siteUrl).replace(/\/+$/, "") + "/";
    let cur;
    try {
      cur = new URL(window.location.href);
    } catch (_) {
      return baseHref;
    }
    if (hashOverride !== undefined) {
      cur.hash = hashOverride
        ? (String(hashOverride).startsWith("#") ? String(hashOverride) : "#" + String(hashOverride))
        : "";
    }
    const isLocal =
      cur.protocol === "file:" ||
      cur.hostname === "" ||
      cur.hostname === "localhost" ||
      cur.hostname === "127.0.0.1" ||
      cur.hostname === "[::1]";
    let out = cur.href;
    if (isLocal) {
      try {
        const rootUrl = new URL(root || "./", document.baseURI);
        const rootBase = rootUrl.origin + rootUrl.pathname.replace(/\/?$/, "/");
        const curFull = cur.origin + cur.pathname;
        let rel = "";
        if (curFull.startsWith(rootBase)) {
          rel = curFull.slice(rootBase.length);
        } else if (curFull + "/" === rootBase) {
          rel = "";
        } else {
          rel = cur.pathname.replace(/^\/+/, "");
        }
        if (rel === "index.html") rel = "";
        out = baseHref + rel + cur.search + cur.hash;
      } catch (_) {
        out = baseHref + cur.search + cur.hash;
      }
    } else if (out === baseHref + "index.html") {
      out = baseHref;
    }
    return out;
  }

  function buildBibTeX(entry, meta) {
    const m = Object.assign({}, DEFAULT_META, meta || {});
    const today = todayIso();
    const buildDate = /^\d{4}-\d{2}-\d{2}$/.test(String(m.buildDate || "")) ? String(m.buildDate) : "";
    const year = buildDate ? buildDate.slice(0, 4) : today.slice(0, 4);
    const sha = /^[0-9a-f]{7,40}$/i.test(String(m.sha || "")) ? String(m.sha) : "";
    const shortSha = sha ? sha.slice(0, 12) : "";
    const url = sanitizeBibUrl(entry.url || m.siteUrl);
    const noteParts = [];
    if (shortSha) {
      noteParts.push("Commit " + shortSha + (buildDate ? " (built " + buildDate + ")" : ""));
    } else if (buildDate) {
      noteParts.push("Built " + buildDate);
    }
    noteParts.push("accessed " + today);
    let note = escapeBibTeX(noteParts.join(", "));
    if (entry.sourceUrl) {
      note += "; source: \\url{" + sanitizeBibUrl(entry.sourceUrl) + "}";
    } else if (entry.scope === "library" && m.repoUrl) {
      note += "; repository: \\url{" + sanitizeBibUrl(m.repoUrl) + "}";
    }
    const key = entry.key || makeKey("cslib_frontier", "");
    return [
      "@misc{" + key + ",",
      "  author       = {{" + escapeBibTeX(entry.author || m.author) + "}},",
      "  title        = {{" + escapeBibTeX(entry.title || m.title) + "}},",
      "  howpublished = {\\url{" + url + "}},",
      "  url          = {" + url + "},",
      "  year         = {" + year + "},",
      "  urldate      = {" + today + "},",
      "  note         = {" + note + "}",
      "}",
    ].join("\n");
  }

  function detectEntries(meta, opts) {
    const root = (opts && opts.root) || "./";
    const siteTitle = meta.title || DEFAULT_META.title;
    const isHome = document.documentElement.getAttribute("data-site-shell") === "home";
    const entries = [];

    let custom = null;
    if (typeof window.__csfCiteContext === "function") {
      try {
        custom = window.__csfCiteContext();
      } catch (_) {
        custom = null;
      }
    }

    const modHeaderEl = document.querySelector("header .header_filename");
    const modName = modHeaderEl ? modHeaderEl.textContent.replace(/\s+/g, "").trim() : "";
    const ghNavA = document.querySelector(".gh_nav_link a[href]");
    const modSourceUrl = ghNavA ? ghNavA.href : "";

    let declId = (opts && opts.declId) || "";
    let declSourceUrl = (opts && opts.declSourceUrl) || "";
    if (!declId && !custom && window.location.hash && window.location.hash.length > 1) {
      const rawHash = window.location.hash.slice(1);
      let hashId = rawHash;
      try { hashId = decodeURIComponent(rawHash); } catch (_) {}
      const el = document.getElementById(hashId) || document.getElementById(rawHash);
      if (el && el.classList && el.classList.contains("decl")) {
        declId = el.id || hashId;
        const link = el.querySelector(".gh_link a[href]");
        if (link) declSourceUrl = link.href;
      }
    }

    if (declId) {
      entries.push({
        scope: "decl",
        label: "This declaration",
        key: makeKey("cslib_frontier", declId),
        title: declId + (modName ? " (" + modName + ", " + siteTitle + ")" : " (" + siteTitle + ")"),
        url: canonicalUrl(root, meta.siteUrl, declId),
        sourceUrl: declSourceUrl || modSourceUrl,
        disclaimer: "",
      });
    }

    if (custom && custom.title) {
      const pageUrl = custom.url
        ? String(custom.url)
        : canonicalUrl(root, meta.siteUrl, custom.hash);
      const t = cleanPageTitle(custom.title, siteTitle) || String(custom.title);
      entries.push({
        scope: "page",
        label: custom.label || "This entry",
        key: makeKey("cslib_frontier", custom.keySuffix || t),
        title: t + " (" + siteTitle + ")",
        url: pageUrl,
        sourceUrl: custom.sourceUrl || "",
        disclaimer: custom.disclaimer || "",
      });
    } else if (!isHome) {
      let pageTitle = "";
      let keyHint = "";
      let hashOverride = undefined;
      if (modName) {
        pageTitle = modName;
        keyHint = modName;
        hashOverride = "";
      } else {
        const h1 = document.querySelector("main h1");
        pageTitle = cleanPageTitle(
          (h1 && h1.textContent) || document.title || window.location.pathname,
          siteTitle
        );
        keyHint = pageTitle || window.location.pathname.replace(/\/index\.html$/, "").split("/").filter(Boolean).slice(-2).join("_");
      }
      if (pageTitle) {
        entries.push({
          scope: "page",
          label: modName ? "This module" : "This page",
          key: makeKey("cslib_frontier", keyHint),
          title: pageTitle + " (" + siteTitle + ")",
          url: canonicalUrl(root, meta.siteUrl, hashOverride),
          sourceUrl: modSourceUrl,
          disclaimer: "",
        });
      }
    }

    entries.push({
      scope: "library",
      label: "Whole library",
      key: makeKey("cslib_frontier", ""),
      title: siteTitle,
      url: String(meta.siteUrl || DEFAULT_META.siteUrl).replace(/\/+$/, "") + "/",
      sourceUrl: "",
      disclaimer: "",
    });

    return entries;
  }

  let metaCache = null;
  let metaPromise = null;

  function resolveMeta(opts) {
    const bar = document.getElementById("csf-topbar");
    const syncSha =
      (opts && opts.sha) ||
      (bar && bar.getAttribute("data-csf-sha")) ||
      extractGhSha() ||
      "";
    const syncDate =
      (opts && opts.buildDate) ||
      (bar && bar.getAttribute("data-csf-date")) ||
      "";
    return Object.assign(
      {},
      DEFAULT_META,
      metaCache || {},
      syncSha && !(metaCache && metaCache.sha) ? { sha: syncSha } : {},
      syncDate && !(metaCache && metaCache.buildDate) ? { buildDate: syncDate } : {}
    );
  }

  function loadSiteMeta(root) {
    if (metaCache) return Promise.resolve(metaCache);
    if (!metaPromise) {
      let url = "";
      try {
        url = new URL("site-meta.json", new URL(root || "./", document.baseURI)).href;
      } catch (_) {
        return Promise.resolve(null);
      }
      if (url.startsWith("file:")) return Promise.resolve(null);
      metaPromise = fetch(url)
        .then((r) => (r.ok ? r.json() : null))
        .then((data) => {
          if (data && typeof data === "object") metaCache = data;
          return metaCache;
        })
        .catch(() => null);
    }
    return metaPromise;
  }

  let backdrop = null;
  let scopesEl = null;
  let noteEl = null;
  let codeEl = null;
  let statusEl = null;
  let cffLinkEl = null;
  let closeBtnEl = null;
  let copyBtnEl = null;
  let dlBtnEl = null;
  let lastFocused = null;
  let curOpts = null;
  let curEntries = [];
  let activeScope = "";
  let curBibtex = "";
  let curKey = "cslib_frontier";

  function ensureStyle() {
    if (document.getElementById("csf-cite-style")) return;
    const st = document.createElement("style");
    st.id = "csf-cite-style";
    st.textContent = CITE_STYLE_CSS;
    (document.head || document.documentElement).appendChild(st);
  }

  function ensureModal() {
    ensureStyle();
    if (backdrop) return;
    backdrop = document.createElement("div");
    backdrop.className = "csf-cite-backdrop";
    backdrop.hidden = true;
    backdrop.innerHTML =
      '<div class="csf-cite-modal" role="dialog" aria-modal="true" aria-labelledby="csf-cite-heading">' +
        '<div class="csf-cite-head">' +
          '<h2 id="csf-cite-heading" class="csf-cite-title">Cite in BibTeX</h2>' +
          '<button type="button" class="csf-cite-close" aria-label="Close citation dialog">Esc</button>' +
        '</div>' +
        '<div class="csf-cite-scopes" role="group" aria-label="Citation scope" hidden></div>' +
        '<div class="csf-cite-body">' +
          '<p class="csf-cite-note" hidden></p>' +
          '<pre class="csf-cite-pre"><code class="csf-cite-code"></code></pre>' +
          '<div class="csf-cite-actions">' +
            '<button type="button" class="csf-cite-act csf-cite-act-primary" data-csf-cite-copy>Copy BibTeX</button>' +
            '<button type="button" class="csf-cite-act" data-csf-cite-download>Download .bib</button>' +
            '<span class="csf-cite-status" role="status" aria-live="polite"></span>' +
          '</div>' +
        '</div>' +
        '<div class="csf-cite-foot">' +
          '<span>Check file <code>Authors:</code> headers &amp; <code>NOTICE</code> for module-level credit.</span>' +
          '<a class="csf-cite-cff" href="' + DEFAULT_META.repoUrl + '/blob/main/CITATION.cff" target="_blank" rel="noopener">CITATION.cff ↗</a>' +
        '</div>' +
      '</div>';
    document.body.appendChild(backdrop);
    scopesEl = backdrop.querySelector(".csf-cite-scopes");
    noteEl = backdrop.querySelector(".csf-cite-note");
    codeEl = backdrop.querySelector(".csf-cite-code");
    statusEl = backdrop.querySelector(".csf-cite-status");
    cffLinkEl = backdrop.querySelector(".csf-cite-cff");
    closeBtnEl = backdrop.querySelector(".csf-cite-close");
    copyBtnEl = backdrop.querySelector("[data-csf-cite-copy]");
    dlBtnEl = backdrop.querySelector("[data-csf-cite-download]");

    closeBtnEl.addEventListener("click", close);
    backdrop.addEventListener("click", (ev) => {
      if (ev.target === backdrop) close();
    });
    copyBtnEl.addEventListener("click", copyCurrent);
    dlBtnEl.addEventListener("click", downloadCurrent);
  }

  function renderModal() {
    if (!backdrop) return;
    const meta = resolveMeta(curOpts);
    curEntries = detectEntries(meta, curOpts);
    if (!curEntries.some((e) => e.scope === activeScope)) {
      activeScope = curEntries[0].scope;
    }
    const chosen = curEntries.find((e) => e.scope === activeScope) || curEntries[0];
    curKey = chosen.key;
    curBibtex = buildBibTeX(chosen, meta);

    if (curEntries.length > 1) {
      scopesEl.hidden = false;
      scopesEl.innerHTML = "";
      curEntries.forEach((entry) => {
        const b = document.createElement("button");
        b.type = "button";
        b.className = "csf-cite-scope-btn";
        b.setAttribute("data-scope", entry.scope);
        b.setAttribute("aria-pressed", entry.scope === chosen.scope ? "true" : "false");
        b.textContent = entry.label;
        b.addEventListener("click", () => {
          activeScope = entry.scope;
          statusEl.textContent = "";
          renderModal();
        });
        scopesEl.appendChild(b);
      });
    } else {
      scopesEl.hidden = true;
      scopesEl.innerHTML = "";
    }

    if (chosen.disclaimer) {
      noteEl.hidden = false;
      noteEl.textContent = chosen.disclaimer;
    } else {
      noteEl.hidden = true;
      noteEl.textContent = "";
    }

    codeEl.textContent = curBibtex;
    const shaRef = /^[0-9a-f]{7,40}$/i.test(String(meta.sha || "")) ? meta.sha : "main";
    const rawRepo = String(meta.repoUrl || "").trim();
    const repoBase = (/^https?:\/\//i.test(rawRepo) ? rawRepo : DEFAULT_META.repoUrl).replace(/\/+$/, "");
    cffLinkEl.href = repoBase + "/blob/" + shaRef + "/CITATION.cff";
  }

  function copyCurrent() {
    const finish = (ok) => {
      statusEl.textContent = ok ? "Copied BibTeX to clipboard." : "Copy failed — select and copy manually.";
    };
    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
      navigator.clipboard.writeText(curBibtex).then(() => finish(true), () => fallbackCopy(finish));
    } else {
      fallbackCopy(finish);
    }
  }

  function fallbackCopy(finish) {
    try {
      const ta = document.createElement("textarea");
      ta.value = curBibtex;
      ta.setAttribute("readonly", "");
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      const ok = document.execCommand("copy");
      ta.remove();
      finish(!!ok);
    } catch (_) {
      finish(false);
    }
  }

  function downloadCurrent() {
    const filename = (curKey || "cslib_frontier") + ".bib";
    try {
      const blob = new Blob([curBibtex + "\n"], { type: "application/x-bibtex;charset=utf-8" });
      const href = URL.createObjectURL(blob);
      const a = document.createElement("a");
      a.href = href;
      a.download = filename;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(href), 1000);
      statusEl.textContent = "Downloaded " + filename + ".";
    } catch (_) {
      statusEl.textContent = "Download unavailable — use Copy BibTeX.";
    }
  }

  function open(opts) {
    ensureModal();
    curOpts = opts || {};
    activeScope = "";
    lastFocused = (curOpts && curOpts.triggerEl) || document.activeElement;
    statusEl.textContent = "";
    renderModal();
    backdrop.hidden = false;
    copyBtnEl.focus();
    loadSiteMeta(curOpts.root || "./").then((loaded) => {
      if (loaded && backdrop && !backdrop.hidden) renderModal();
    });
  }

  function close() {
    if (!backdrop || backdrop.hidden) return;
    backdrop.hidden = true;
    if (lastFocused && typeof lastFocused.focus === "function") {
      try { lastFocused.focus(); } catch (_) {}
    }
  }

  document.addEventListener("keydown", (ev) => {
    if (ev.key === "Escape" && backdrop && !backdrop.hidden) {
      ev.preventDefault();
      ev.stopPropagation();
      ev.stopImmediatePropagation();
      close();
    }
  }, true);

  window.__csfCite = { open, close, buildBibTeX, escapeBibTeX, makeKey, sanitizeBibUrl };
})();
"""


# ---------------------------------------------------------------------------
# Path and HTML helpers
# ---------------------------------------------------------------------------

def fmt_int(value: int) -> str:
    return f"{int(value):,}"


def fmt_compact(value: int) -> str:
    if value >= 1_000_000:
        return f"{value / 1_000_000:.2f}".rstrip("0").rstrip(".") + "M"
    if value >= 10_000:
        return f"{round(value / 1_000)}K"
    return f"{value:,}"


def root_prefix_for_page(rel_page: str, text: str) -> str:
    """Relative URL prefix ending in `/` that points from `rel_page` to the site root."""
    eff_dir = effective_page_dir(rel_page, text)
    if not eff_dir:
        return "./"
    depth = len([part for part in eff_dir.split("/") if part and part != "."])
    return "../" * depth if depth else "./"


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


def render_topbar(
    root: str,
    nav_items: list[tuple[str, str, str]],
    active: str,
    *,
    sha: str = "",
    build_date: str = "",
) -> str:
    home_cur = ' aria-current="page"' if active == "home" else ""
    links = "".join(
        f'<a href="{esc(root + url)}"'
        f'{" aria-current=\"page\"" if key == active else ""}>{esc(label)}</a>'
        for key, label, url in nav_items
    )
    sha_attr = f' data-csf-sha="{esc(sha)}"' if sha else ""
    date_attr = f' data-csf-date="{esc(build_date)}"' if build_date else ""
    return (
        f"{SHELL_BAR_START}"
        f'<div id="csf-topbar" class="csf-topbar" role="navigation" '
        f'aria-label="cslib-frontier site" data-csf-root="{esc(root)}"{sha_attr}{date_attr}>'
        '<div class="csf-topbar-inner">'
        f'<a class="csf-brand" href="{esc(root)}"{home_cur}>cslib-frontier</a>'
        f'<div class="csf-links">{links}</div>'
        '<div class="csf-actions">'
        '<button type="button" class="csf-search-btn" data-csf-open-search '
        'aria-label="Search site (Command or Control K)">'
        '<span aria-hidden="true">⌕</span><span class="csf-search-label">Search</span>'
        '<kbd data-csf-kbd>⌘K</kbd></button>'
        '<button type="button" class="csf-cite-btn" data-csf-open-cite '
        'aria-label="Cite this page (BibTeX)" title="Cite this page (BibTeX)">'
        '<span aria-hidden="true">❝</span><span class="csf-cite-label">Cite</span></button>'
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
    page: Path,
    docs: Path,
    nav_items: list[tuple[str, str, str]],
    *,
    sha: str = "",
    build_date: str = "",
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
    bar_block = render_topbar(root, nav_items, active, sha=sha, build_date=build_date)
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
    for url, label in (
        ("viz/results.html", "Explore Results"),
        ("viz/standards.html", "Crypto Standards"),
        ("class-inclusions/", "Complexity Classes"),
        ("maps/", "Domain Maps"),
        ("playground/", "Playgrounds"),
        ("search.html", "API Search"),
        ("workflows/", "Contributor Workflows"),
    ):
        if doc_exists(docs, url):
            ctas.append(f'<a class="csf-btn" href="{url}">{label}</a>')

    # Live metric tiles
    metric_tiles: list[str] = []

    def add_metric(val: str, lbl: str, sub: str, url: str) -> None:
        contents = (
            f'<span class="csf-metric-val">{esc(val)}</span>'
            f'<span class="csf-metric-lbl">{esc(lbl)}</span>'
            f'<span class="csf-metric-sub">{esc(sub)}</span>'
        )
        if url and doc_exists(docs, url):
            metric_tiles.append(f'<a class="csf-metric" href="{esc(url)}">{contents}</a>')
        else:
            metric_tiles.append(f'<div class="csf-metric">{contents}</div>')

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

    cff_ref = quote(sha) if re.fullmatch(r"[0-9a-f]{7,40}", sha) else "main"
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
        f"<span>Built from commit {commit_link}{when_note} · Apache 2.0 license · "
        f'<a href="{esc(repo_url)}/blob/{esc(cff_ref)}/CITATION.cff">CITATION.cff</a>.</span>'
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
    targets = [docs / name for name in ("index.html", *DOCGEN_SHELL_PAGES) if (docs / name).is_file()]
    targets.extend(guide_pages(docs))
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


def load_citation_meta(repo: Path) -> dict[str, str]:
    """Read title, collective author, site URL and repository URL from `CITATION.cff` if present."""
    meta = {
        "title": "cslib-frontier",
        "author": "The cslib-frontier contributors",
        "siteUrl": API_DOCS_URL,
        "repoUrl": DEFAULT_REPO_URL,
    }
    cff_path = repo / "CITATION.cff"
    if not cff_path.is_file():
        return meta
    in_authors = False
    for raw_line in cff_path.read_text(encoding="utf-8", errors="replace").splitlines():
        if not raw_line.strip() or raw_line.lstrip().startswith("#"):
            continue
        if not raw_line[0].isspace():
            in_authors = raw_line.startswith("authors:")
            m = re.match(r"^(title|url|repository-code):\s*(.+?)\s*$", raw_line)
            if m:
                val = m.group(2).strip().strip("'\"")
                if m.group(1) == "title" and val:
                    meta["title"] = val
                elif m.group(1) == "url" and val:
                    meta["siteUrl"] = val.rstrip("/") + "/"
                elif m.group(1) == "repository-code" and val:
                    meta["repoUrl"] = val.rstrip("/")
        elif in_authors:
            m = re.match(r"^\s*-\s+name:\s*(.+?)\s*$", raw_line)
            if m:
                val = m.group(1).strip().strip("'\"")
                if val:
                    meta["author"] = val
                    in_authors = False
    return meta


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
    (docs / "site-cite.js").write_text(SITE_CITE_JS, encoding="utf-8")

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

    cite_meta = load_citation_meta(repo)
    raw_sha = str(metrics["sha"])
    clean_sha = raw_sha if re.fullmatch(r"[0-9a-f]{7,40}", raw_sha) else ""
    raw_date = str(metrics["build_date"]).split()[0] if metrics["build_date"] else ""
    clean_date = raw_date if re.fullmatch(r"\d{4}-\d{2}-\d{2}", raw_date) else ""
    site_meta_payload = {
        "title": cite_meta["title"],
        "author": cite_meta["author"],
        "siteUrl": cite_meta["siteUrl"],
        "repoUrl": str(metrics["repo_url"]) or cite_meta["repoUrl"],
        "sha": clean_sha,
        "buildDate": clean_date,
    }
    (docs / "site-meta.json").write_text(
        json.dumps(site_meta_payload, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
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
    search_count, textbook_count = write_search_indexes(docs, search_items)

    targets = collect_shell_target_pages(docs)
    injected = sum(
        1
        for page in targets
        if inject_shell_into_page(
            page, docs, nav_items, sha=clean_sha, build_date=clean_date,
        )
    )
    return {
        "pages_with_shell": len(targets),
        "pages_updated": injected,
        "workflow_pages": len(list((docs / "workflows").glob("*.html"))) if (docs / "workflows").is_dir() else 0,
        "search_entries": search_count,
        "textbook_search_entries": textbook_count,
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
