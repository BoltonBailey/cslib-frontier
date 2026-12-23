#!/usr/bin/env python3
"""Check documentation pins, module/search coverage and the guide's links (Python 3.11+)."""

import argparse
import base64
from contextlib import closing
import gzip
import html
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import sqlite3
import subprocess
import tempfile
import tomllib
from urllib.parse import quote, unquote, urlsplit
import urllib.request

if __package__:
    from .github_actions import escape_github as _escape_github
else:
    from github_actions import escape_github as _escape_github


ROOT = Path(__file__).resolve().parents[1]
LOCAL_DOC_ROOTS = ("CslibFrontier", "Cslib")
EPHEMERAL_DOC_BARREL_PAGES = frozenset({"CslibFrontierDoc.html"})
SUBSITE_ROOTS = frozenset({
    "class-inclusions",
    "guide",
    "maps",
    "playground",
    "stats",
    "viz",
    "workflows",
})
NON_EXTERNAL_ROOTS = frozenset({
    *LOCAL_DOC_ROOTS,
    *SUBSITE_ROOTS,
    "declarations",
    "find",
    "src",
})
SHELL_DOC_PAGES = frozenset({
    "404.html",
    "api.html",
    "foundational_types.html",
    "index.html",
    "navbar.html",
    "references.html",
    "search.html",
    "tactics.html",
})
SITE_SHELL_ASSETS = frozenset({
    "site-search-textbooks.json",
    "site-search.json",
    "site-shell.css",
    "site-shell.js",
})
DOCGEN_COMPACT_SHELL_PAGES = frozenset({
    "api.html",
    "foundational_types.html",
    "index.html",
    "references.html",
    "search.html",
    "tactics.html",
})
LOCAL_DECLARATION_PREFIXES = (
    "./CslibFrontier/",
    "./Cslib/",
    "./Cslib.html",
)
# Where the guide and trimmed API docs link declarations.
API_DOCS_URL = "https://www.cslib.io/cslib-frontier/"
API_DOCS_PATH = urlsplit(API_DOCS_URL).path  # "/cslib-frontier/"
MATHLIB_DOCS_URL = "https://leanprover-community.github.io/mathlib4_docs/"
DECLARATION_INDEX = "declarations/declaration-data.bmp"
PUBLISHED_INDEX_URL = MATHLIB_DOCS_URL + DECLARATION_INDEX
EXTERNAL_TARGETS_FILE = "external-doc-targets.json"
MAX_REPORTED_LINKS = 200
# A few broken links mean that Mathlib changed. More than this points to a fault in our own tooling.
MAX_EXTERNAL_WARNINGS = 100
KERNEL_RECURSOR_ANCHORS = frozenset({
    ("Init/Prelude.html", "Eq.rec"),
    ("Init/Prelude.html", "Eq.ndrec"),
})
# Kernel- and compiler-generated inductive/structure auxiliary declarations that `doc-gen4`
# links to in elaborated terms but omits from its generated HTML declaration index.
GENERATED_RECURSOR_SUFFIXES = frozenset({
    "rec",
    "recOn",
    "casesOn",
    "brecOn",
    "binductionOn",
    "below",
    "ibelow",
    "ndrec",
    "ndrecOn",
    "noConfusion",
    "noConfusionType",
})
# The guide's examples also link the injectivity lemma generated for each constructor. `inj` is left
# out because libraries write lemmas with that name by hand, so a missing one is a real broken link.
GUIDE_GENERATED_SUFFIXES = GENERATED_RECURSOR_SUFFIXES | {"injEq"}
INLINE_FORM_ACTION_VALUE_RE = re.compile(
    r'\bform\.action\s*=\s*(?:"([^"]*)"|\'([^\']*)\')(?![ \t]*\+)',
    re.IGNORECASE,
)
ASSET_SRC_TAGS = frozenset({"script", "img", "iframe", "source", "video", "audio"})
# Consume other quoted attributes as a whole so their text cannot look like a URL attribute.
REL_URL_ATTR_RE = re.compile(
    r"""(?<=\s)(href|src)=(?:"([^"]*)"|([^\s"'\x60<>=]+))(?=[\s/>])|"[^"]*"|'[^']*'"""
)
UNQUOTED_ATTR_VALUE_RE = re.compile(r"""[^\s"'\x60<>=&]+""")
NON_MARKUP_RE = re.compile(
    r'<!--.*?-->|<(script|style)\b[^>]*>.*?</\1>',
    re.IGNORECASE | re.DOTALL,
)
EMPTY_INSTANCES_FOR_RE = re.compile(
    r'<details id="instances-for-list-([^"]*)" class="instances-for-list">'
    r'<summary>Instances [Ff]or</summary><ul class="instances-for-enum"></ul></details>'
)
ES6_POLYFILL_SCRIPT_RE = re.compile(
    r'<script defer="true" src="https://cdnjs\.cloudflare\.com/polyfill/v3/polyfill\.min\.js\?features=es6"></script>'
)
MATHJAX_SCRIPT_RE = re.compile(
    r'<script defer="true" src="(?:[^"]*/)?mathjax-config\.js"></script>'
    r'|<script defer="true" src="https://cdn\.jsdelivr\.net/npm/mathjax@3/es5/tex-mml-chtml\.js"></script>'
)
SITE_ROOT_SCRIPT_RE = re.compile(r'const SITE_ROOT="((?:\.\./)+)\./";')
SEARCH_ACTION_RE = re.compile(r"form\.action='((?:\.\./|\./)+)search\.html';")
SPAN_TOKEN_RE = re.compile(
    r'<!--.*?-->|<(?:script|style)\b[^>]*>.*?</(?:script|style)>'
    r'|(<span(?:\s[^>]*)?>)|(</span>)',
    re.IGNORECASE | re.DOTALL,
)
COMPACT_SPAN_OPENERS = {
    '<span class="fn">': "x-f",
    '<span class="name">': "x-n",
    '<span class="decl_args">': "x-a",
    '<span class="impl_arg">': "x-i",
}
COMPACT_CLASS_RE = re.compile(
    r'class="(break_within|header_filename break_within|decl_header|decl_kind|decl_name|decl_type|nav_link)"'
)
COMPACT_CLASS_MAP = {
    "break_within": "class=bw",
    "header_filename break_within": 'class="header_filename bw"',
    "decl_header": "class=dh",
    "decl_kind": "class=dk",
    "decl_name": "class=dn",
    "decl_type": "class=dt",
    "nav_link": "class=nl",
}
COMPACT_CSS_MARKER = "/* cslib-frontier:compact-docgen inline elements */"
COMPACT_CSS_BLOCK = (
    f"\n{COMPACT_CSS_MARKER}\n"
    "x-f,x-n,x-a,x-i{text-decoration:none}\n"
    "x-f{display:inline-block;text-indent:-1ex;padding-left:1ex;white-space:pre-wrap;"
    "vertical-align:top;--fn:1;transition:background-color 100ms ease-in-out}\n"
    "x-f x-f{--fn:2}x-f x-f x-f{--fn:3}x-f x-f x-f x-f{--fn:4}"
    "x-f x-f x-f x-f x-f{--fn:5}x-f x-f x-f x-f x-f x-f{--fn:6}"
    "x-f x-f x-f x-f x-f x-f x-f{--fn:7}x-f x-f x-f x-f x-f x-f x-f x-f{--fn:8}\n"
    ".def x-f:hover,.instance x-f:hover{background-color:hsla(var(--def-color-hsl-angle),61%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--def-color-hsl-angle),61%,calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));"
    "border-radius:5px}\n"
    ".theorem x-f:hover{background-color:hsla(var(--theorem-color-hsl-angle),62%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--theorem-color-hsl-angle),62%,calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));"
    "border-radius:5px}\n"
    ".axiom x-f:hover,.opaque x-f:hover{background-color:hsla(var(--axiom-and-constant-color-hsl-angle),"
    "94%,calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--axiom-and-constant-color-hsl-angle),94%,"
    "calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));border-radius:5px}\n"
    ".structure x-f:hover,.inductive x-f:hover,.class x-f:hover{background-color:"
    "hsla(var(--structure-and-inductive-color-hsl-angle),98%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--structure-and-inductive-color-hsl-angle),98%,"
    "calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));border-radius:5px}\n"
    "x-a,.dt .decl_parent{font-weight:normal}\n"
    "x-i{color:var(--text-color);white-space:normal;font-style:italic;"
    "transition:opacity 300ms ease-in}\n"
    ":is(.decl_header,.dh,.constructor,.structure_field_info):not(:hover) x-i{"
    "opacity:30%;transition:opacity 1000ms ease-out}\n"
    ".dk,.dn{font-weight:bold}\n"
    '.dn{overflow-wrap:break-word}.dn::after{content:"\\A";white-space:pre}\n'
    ".decl.sorried .dn{text-decoration:underline wavy #cca733}\n"
    ".bw{word-break:break-all}:is(.break_within,.bw) :is(.name,x-n){word-break:normal}\n"
    ".dh{text-indent:-8ex;padding-left:8ex;font-size:92%;font-family:'JuliaMono',monospace}\n"
    ".dt{margin-top:2px;margin-left:4ex}\n"
    ".nl{overflow-wrap:break-word}.internal_nav .nl{text-indent:-2ex;padding-left:2ex}\n"
    ".csf-docgen-cite-nav{margin:0.4em 0 0.7em}\n"
    ".csf-docgen-cite-btn{appearance:none;border:1px solid currentColor;border-radius:5px;"
    "background:transparent;color:var(--link-color);font:inherit;font-size:88%;padding:2px 8px;"
    "cursor:pointer;line-height:1.35}\n"
    ".csf-docgen-cite-btn:hover{background:var(--code-bg)}\n"
    ".csf-docgen-cite-hdr{display:none;margin-right:0.6em;white-space:nowrap}\n"
    "body:not(:has(.internal_nav)) .csf-docgen-cite-hdr{display:inline-block}\n"
    "@media screen and (max-width:1000px){.csf-docgen-cite-hdr{display:inline-block}}\n"
    ".csf-decl-cite{appearance:none;border:0;background:transparent;color:var(--link-color);"
    "font:inherit;padding:0;margin-left:0.65em;cursor:pointer}\n"
    ".csf-decl-cite:hover{text-decoration:underline}\n"
)
DECLARATION_NAV = '<nav class="internal_nav">'
DECLARATION_NAME_LINK = r'<a class=bw href=(?:"#[^"]+"|#[^\s>]+)>(?:[^<]|<x-n>[^<]*</x-n>)*</a>'
DECLARATION_NAV_ITEM_RE = re.compile(r'<div class=nl>(' + DECLARATION_NAME_LINK + r')</div>')
DECLARATION_HEADING_RE = re.compile(r'<span class=dn> (' + DECLARATION_NAME_LINK + r') </span>')
COMPACT_JS_MARKER = "// cslib-frontier:compact-docgen links"
COMPACT_JS_BLOCK = (
    f"\n{COMPACT_JS_MARKER}\n"
    ";(() => {\n"
    '  const gh = document.querySelector(".gh_nav_link a")?.getAttribute("href");\n'
    "  if (gh) {\n"
    '    for (const a of document.querySelectorAll(".gh_link a[data-l]")) {\n'
    '      a.href = gh + "#" + a.dataset.l;\n'
    "    }\n"
    "  }\n"
    '  for (const a of document.querySelectorAll("a[data-m]")) {\n'
    f'    a.href = "{MATHLIB_DOCS_URL}" + a.dataset.m;\n'
    "  }\n"
    '  const declNav = document.querySelector(".internal_nav[data-decl-nav]");\n'
    "  if (declNav) {\n"
    '    for (const link of document.querySelectorAll("main .dn > a.bw")) {\n'
    '      const item = document.createElement("div");\n'
    '      item.className = "nl";\n'
    "      item.append(link.cloneNode(true));\n"
    "      declNav.append(item);\n"
    "    }\n"
    "  }\n"
    '  if (document.getElementById("csf-topbar")) return;\n'
    "  const docRoot = (() => {\n"
    '    try { if (typeof SITE_ROOT === "string" && SITE_ROOT) return SITE_ROOT; } catch (_) {}\n'
    '    const sc = document.querySelector(\'script[src*="jump-src.js"]\');\n'
    '    if (sc && sc.src) return new URL("./", sc.src).href;\n'
    '    return "./";\n'
    "  })();\n"
    '  const nav = document.querySelector(".internal_nav");\n'
    '  if (nav && !nav.querySelector("[data-csf-open-cite]")) {\n'
    '    const p = document.createElement("p");\n'
    '    p.className = "csf-docgen-cite-nav";\n'
    '    const btn = document.createElement("button");\n'
    '    btn.type = "button";\n'
    '    btn.className = "csf-docgen-cite-btn";\n'
    '    btn.setAttribute("data-csf-open-cite", "");\n'
    '    btn.textContent = "Cite page (.bib)";\n'
    "    p.appendChild(btn);\n"
    '    const ghNav = nav.querySelector(".gh_nav_link");\n'
    "    if (ghNav && ghNav.parentNode === nav) ghNav.after(p);\n"
    "    else nav.prepend(p);\n"
    "  }\n"
    '  const hdr = document.querySelector("body > header");\n'
    '  if (hdr && !hdr.querySelector("[data-csf-open-cite]")) {\n'
    '    const btn = document.createElement("button");\n'
    '    btn.type = "button";\n'
    '    btn.className = "csf-docgen-cite-btn csf-docgen-cite-hdr";\n'
    '    btn.setAttribute("data-csf-open-cite", "");\n'
    '    btn.setAttribute("aria-label", "Cite this page (BibTeX)");\n'
    '    btn.title = "Cite this page (BibTeX)";\n'
    '    btn.textContent = "Cite";\n'
    '    const form = hdr.querySelector("#search_form");\n'
    "    if (form && form.parentNode === hdr) hdr.insertBefore(btn, form);\n"
    "    else hdr.appendChild(btn);\n"
    "  }\n"
    '  for (const decl of document.querySelectorAll(".decl[id]")) {\n'
    '    const linkBox = decl.querySelector(".gh_link");\n'
    '    if (!linkBox || linkBox.querySelector("[data-csf-cite-decl]")) continue;\n'
    '    const btn = document.createElement("button");\n'
    '    btn.type = "button";\n'
    '    btn.className = "csf-decl-cite";\n'
    '    btn.setAttribute("data-csf-cite-decl", decl.id);\n'
    '    btn.setAttribute("aria-label", "Cite " + decl.id + " (BibTeX)");\n'
    '    btn.title = "Cite this declaration (BibTeX)";\n'
    '    btn.textContent = "cite";\n'
    "    linkBox.appendChild(btn);\n"
    "  }\n"
    "  let citeLoader = null;\n"
    "  const openCite = (opts) => {\n"
    '    if (window.__csfCite && typeof window.__csfCite.open === "function") {\n'
    "      window.__csfCite.open(opts);\n"
    "      return;\n"
    "    }\n"
    "    if (!citeLoader) {\n"
    "      citeLoader = new Promise((resolve, reject) => {\n"
    '        const sc = document.createElement("script");\n'
    '        sc.src = new URL("site-cite.js", new URL(docRoot, document.baseURI)).href;\n'
    "        sc.onload = () => resolve();\n"
    '        sc.onerror = () => { citeLoader = null; reject(new Error("site-cite.js unavailable")); };\n'
    "        (document.head || document.documentElement).appendChild(sc);\n"
    "      });\n"
    "    }\n"
    "    citeLoader.then(() => {\n"
    '      if (window.__csfCite && typeof window.__csfCite.open === "function") {\n'
    "        window.__csfCite.open(opts);\n"
    "      }\n"
    "    }).catch(() => {});\n"
    "  };\n"
    '  document.addEventListener("click", (ev) => {\n'
    '    if (document.getElementById("csf-topbar")) return;\n'
    '    const declBtn = ev.target && ev.target.closest && ev.target.closest("[data-csf-cite-decl]");\n'
    "    if (declBtn) {\n"
    "      ev.preventDefault();\n"
    '      const declId = declBtn.getAttribute("data-csf-cite-decl") || "";\n'
    '      const srcA = declBtn.closest(".gh_link")?.querySelector("a[href]");\n'
    "      openCite({ root: docRoot, declId, declSourceUrl: srcA ? srcA.href : \"\", triggerEl: declBtn });\n"
    "      return;\n"
    "    }\n"
    '    const pageBtn = ev.target && ev.target.closest && ev.target.closest("[data-csf-open-cite]");\n'
    "    if (pageBtn) {\n"
    "      ev.preventDefault();\n"
    "      openCite({ root: docRoot, triggerEl: pageBtn });\n"
    "    }\n"
    "  });\n"
    "})();\n"
)
API_CONTENT_LOADER = Path(__file__).resolve().parents[1] / "docbuild/api-content.js"
PACKED_API_MAIN_START = (
    '<div id="docgen-packed-main"><p role="status">Viewing these declarations requires JavaScript.</p>'
    '<script type="application/octet-stream">'
)
PACKED_API_MAIN_END = "</script></div>"
API_CONTENT_SCRIPT = "api-content.js"
# doc-gen4 marks a declaration that uses `sorry` with a second class.
FIRST_API_DECL_RE = re.compile(r'<div class="decl(?: sorried)?" id=')
PACKED_API_SCRIPT_RE = re.compile(
    r'(<script\b[^>]*?\ssrc="(?:[^"]*/)?)'
    r'(jump-src|instances|mathjax-config)\.js(?:\?compact-v2)?(")',
)
JUMP_SRC_SCRIPT_RE = re.compile(
    r'<script\b(?=[^>]*\btype=(?:"module"|module)(?=[\s/>]))'
    r'(?=[^>]*\bsrc=(?:"(?:[^"]*/)?jump-src\.js(?:\?compact-v2)?"'
    r'|(?:[^\s"\'`<>=]*/)?jump-src\.js(?:\?compact-v2)?)(?=[\s/>]))[^>]*>',
    re.IGNORECASE,
)
GH_LINK_OPEN_RE = re.compile(
    r'^<div\b[^>]*\bclass=(?:"gh_link"|gh_link)(?=[\s/>])',
    re.IGNORECASE,
)
GH_NAV_LINK_RE = re.compile(
    r'<p\s+class=(?:"gh_nav_link"|gh_nav_link)><a\s+href=(?:"([^"]*)"|([^\s>]+))>[^<]*</a></p>',
    re.IGNORECASE,
)
DEP_BROKEN_LINK_RE = re.compile(
    r'<code><a href="([^"]+)">([^<]*\.lean)</a></code>'
    r'|<a href="([^"]+)">(<code>[^<]+</code>)</a>'
    r'|<a href="([^"]*(?:lean-manual://|\.lean|/fderiv\.html)[^"]*)">([^<]*)</a>'
)
NAV_LINK_RE = re.compile(
    r'<div class="nav_link"><a href="\./([^"]+)">[^<]*</a></div>'
    r'|\s*\(<a href="\./([^"]+)">file</a>\)'
)
EMPTY_NAV_SECT_RE = re.compile(
    r'<details class="nav_sect"[^>]*><summary>[^<]*</summary></details>'
)
# Advisory PR-review-status chatter check for `-- upstream: candidate` module docstrings.
GIT_TIMEOUT_SECONDS = 60.0
UPSTREAM_MARKER_LINE_RE = re.compile(r"--[ \t]+upstream:[ \t]*(\S+)")
PR_CHATTER_RE = re.compile(
    r"\b(?:"
    r"(?P<local>"
    r"this\s+(?-i:PR)"
    r"|opened\s+in\s+(?-i:PR)"
    r"|merge\s+queue"
    r"|passed\s+(?-i:CI)"
    r"|agent\s+review"
    r"|review\s+note"
    r"|when\s+this\s+was\s+written"
    r")"
    r"|(?P<ctx>"
    r"follow-?up\s+(?-i:PR)"
    r"|separate\s+(?-i:PR)"
    r"|pending\s+(?-i:PR)"
    r"|(?:in|under|pending)\s+review"
    r"|(?:after|once|when)\s+#\d+\s+(?:lands?|merges?|has\s+merged|is\s+merged)"
    r")"
    r")\b",
    re.IGNORECASE,
)
_UPSTREAM_PR_QUALIFIER_RE = re.compile(
    r"(?:"
    r"\b(?:cslib(?:'s)?|mathlib4?|lean4?|epsiloneridani|complexitylib|"
    r"leanprover/cslib|leanprover-community/mathlib4|cslib-community/epsiloneridani)"
    r"(?:\s+(?:upstream|open|merged))?"
    r"(?:\s+PR|\s+pull\s+request)?"
    r"(?:\s*#\d+)?"
    r"[\s,(:]*(?:is\s+|was\s+|currently\s+)?"
    r")\Z",
    re.IGNORECASE,
)
_DOC_SPECIAL_RE = re.compile(r'--|/-|"')
_BLOCK_COMMENT_TOKEN_RE = re.compile(r"/-|-/")
_STRING_END_RE = re.compile(r'[\\"]')


def require(condition, message):
    if not condition:
        raise ValueError(message)


LOCKED_KEYS = ("type", "url", "rev", "subDir")


def check_project_self(project, label, generator_name, toolchain=None):
    """Check that a documentation project's manifest and generator tag match its own toolchain."""
    project_toolchain = (ROOT / project / "lean-toolchain").read_text().strip()
    if toolchain is not None:
        require(project_toolchain == toolchain,
                f"{label} toolchain differs from the library")
    lockfile = f"{project}/lake-manifest.json"
    manifest = json.loads((ROOT / lockfile).read_text())
    packages = {p["name"].strip("«»"): p for p in manifest["packages"]}
    config = tomllib.loads((ROOT / project / "lakefile.toml").read_text())
    generator = next(p for p in config["require"] if p["name"] == generator_name)
    require(generator["rev"] == project_toolchain.rsplit(":", 1)[-1],
            f"{generator_name} tag must match the Lean version")
    require(packages[generator_name]["inputRev"] == generator["rev"],
            f"{label} lockfile has a stale {generator_name} tag")
    return project_toolchain, packages


def check_project(project, label, generator_name, root_packages, toolchain):
    """Check a documentation project that shares the library's toolchain and package checkouts."""
    lockfile = f"{project}/lake-manifest.json"
    manifest = json.loads((ROOT / lockfile).read_text())
    packages = {p["name"].strip("«»"): p for p in manifest["packages"]}
    for package in root_packages:
        locked = packages.get(package["name"])
        require(locked is not None,
                f"{label} lockfile omits {package['name']}; copy its entry from "
                f"lake-manifest.json into {lockfile}")
        for key in LOCKED_KEYS:
            require(package.get(key) == locked.get(key),
                    f"{label} lockfile differs for {package['name']}: {key} is "
                    f"{json.dumps(locked.get(key))} in {lockfile} but "
                    f"{json.dumps(package.get(key))} in lake-manifest.json; update {lockfile} "
                    f"to match the root pin")
    _, checked = check_project_self(project, label, generator_name, toolchain=toolchain)
    return checked


def check_config(*, allow_toolchain_lag=False):
    root_manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    lagging = []
    project_packages = {}
    project_toolchains = {}
    for project, label, generator_name in (
        ("docbuild", "Documentation", "doc-gen4"),
        ("guide", "Guide", "verso"),
    ):
        project_toolchain = (ROOT / project / "lean-toolchain").read_text().strip()
        if allow_toolchain_lag and project_toolchain != toolchain:
            project_toolchain, packages = check_project_self(project, label, generator_name)
            lagging.append((project, generator_name, project_toolchain))
        else:
            packages = check_project(project, label, generator_name,
                                     root_manifest["packages"], toolchain)
        project_packages[project] = packages
        project_toolchains[project] = project_toolchain
    # Both projects check out their packages into the library's .lake/packages, so whenever they
    # target the same toolchain their shared packages must agree.
    if project_toolchains["docbuild"] == project_toolchains["guide"]:
        docs_packages = project_packages["docbuild"]
        guide_packages = project_packages["guide"]
        for name in sorted(docs_packages.keys() & guide_packages.keys()):
            for key in LOCKED_KEYS:
                require(docs_packages[name].get(key) == guide_packages[name].get(key),
                        f"Guide and documentation lockfiles differ for {name}: {key}")
    bibliography = ROOT / "docbuild/docs/references.bib"
    require(not bibliography.exists() and not bibliography.is_symlink(),
            "docbuild/docs/references.bib makes every bibliography change rebuild all documentation "
            "data; scripts/build_api_docs.sh passes the bibliography instead")
    check_citation_cff(ROOT)
    # scripts/check_hygiene.py checks the bibliography's keys.
    return lagging


CFF_REQUIRED_KEYS = (
    "cff-version",
    "title",
    "message",
    "type",
    "authors",
    "repository-code",
    "url",
    "license",
    "references",
)
CFF_EXPECTED_SCALARS = {
    "cff-version": "1.2.0",
    "type": "software",
    "repository-code": "https://github.com/cslib-community/cslib-frontier",
    "url": "https://www.cslib.io/cslib-frontier/",
    "license": "Apache-2.0",
}
CFF_UPSTREAM_CSLIB_REPO = "https://github.com/leanprover/cslib"


def check_citation_cff(root=None):
    """Validate the root `CITATION.cff` file against CFF 1.2.0 expectations (stdlib-safe)."""
    base = ROOT if root is None else Path(root)
    cff_path = base / "CITATION.cff"
    require(cff_path.is_file(), "Missing CITATION.cff at repository root")
    text = cff_path.read_text(encoding="utf-8")
    require(bool(text.strip()), "CITATION.cff is empty")
    for lineno, line in enumerate(text.splitlines(), 1):
        require(not line.startswith("\t"),
                f"CITATION.cff line {lineno} uses tab indentation (disallowed in YAML)")

    top_scalars = {}
    top_blocks = {}
    current_key = None
    for line in text.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if not line[0].isspace():
            match = re.match(r"^([a-z][a-z0-9-]*):(?:\s*(.*))?$", line)
            require(match is not None, f"CITATION.cff has malformed top-level line: {line!r}")
            current_key = match.group(1)
            val = (match.group(2) or "").strip()
            if (len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"')):
                val = val[1:-1]
            top_scalars[current_key] = val
            top_blocks[current_key] = []
        elif current_key is not None:
            top_blocks[current_key].append(line)

    def has_nonempty_scalar(key):
        val = top_scalars.get(key, "")
        if val and not re.fullmatch(r"[|>](?:[+-]\d*|\d+[+-]?)?", val):
            return True
        return any(l.strip() for l in top_blocks.get(key, ()))

    for key in CFF_REQUIRED_KEYS:
        require(key in top_scalars, f"CITATION.cff is missing required key: {key}")
    require(has_nonempty_scalar("title"), "CITATION.cff title must be non-empty")
    require(has_nonempty_scalar("message"), "CITATION.cff message must be non-empty")
    for key, expected in CFF_EXPECTED_SCALARS.items():
        require(
            top_scalars.get(key) == expected,
            f"CITATION.cff {key} must be {expected!r} (got {top_scalars.get(key)!r})",
        )
    require(
        any(re.match(r"^\s*-\s+(?:name|family-names):\s+\S", l) for l in top_blocks["authors"]),
        "CITATION.cff authors must list at least one author with name or family-names",
    )
    require(
        any(CFF_UPSTREAM_CSLIB_REPO in l for l in top_blocks["references"]),
        f"CITATION.cff references must cite upstream CSLib ({CFF_UPSTREAM_CSLIB_REPO})",
    )

    try:
        import yaml  # type: ignore[import-not-found]
    except ImportError:
        return
    try:
        parsed = yaml.safe_load(text)
    except Exception as exc:  # pragma: no cover - defensive YAML syntax guard
        raise ValueError(f"CITATION.cff failed YAML parsing: {exc}") from exc
    require(isinstance(parsed, dict), "CITATION.cff must parse to a YAML mapping")
    for key in ("title", "message"):
        val = parsed.get(key)
        require(
            isinstance(val, str) and bool(val.strip()),
            f"CITATION.cff {key} must parse to a non-empty string",
        )
    for key, expected in CFF_EXPECTED_SCALARS.items():
        require(
            str(parsed.get(key, "")) == expected,
            f"CITATION.cff {key} must parse to {expected!r}",
        )
    authors = parsed.get("authors")
    require(isinstance(authors, list) and len(authors) >= 1,
            "CITATION.cff authors must be a non-empty list")
    for idx, author in enumerate(authors):
        require(
            isinstance(author, dict)
            and (
                (isinstance(author.get("name"), str) and bool(author["name"].strip()))
                or (isinstance(author.get("family-names"), str) and bool(author["family-names"].strip()))
            ),
            f"CITATION.cff authors[{idx}] must be an object with non-empty name or family-names",
        )
    refs = parsed.get("references")
    require(isinstance(refs, list) and len(refs) >= 1,
            "CITATION.cff references must be a non-empty list")
    has_cslib = False
    for idx, ref in enumerate(refs):
        require(isinstance(ref, dict), f"CITATION.cff references[{idx}] must be an object")
        for req in ("type", "title", "authors"):
            require(bool(ref.get(req)), f"CITATION.cff references[{idx}] is missing {req}")
        if ref.get("repository-code") == CFF_UPSTREAM_CSLIB_REPO:
            has_cslib = True
    require(has_cslib, f"CITATION.cff references must include {CFF_UPSTREAM_CSLIB_REPO}")


def local_modules(names):
    return {name for name in names if name == "CslibFrontier" or name.startswith("CslibFrontier.")}


def expected_local_modules():
    root_barrel = ROOT / "CslibFrontier.lean"
    sources = sorted((ROOT / "CslibFrontier").rglob("*.lean"))
    if root_barrel.is_file():
        sources = [root_barrel, *sources]
    return {".".join(source.relative_to(ROOT).with_suffix("").parts) for source in sources}


def remove_cache_artifacts(build):
    for path in build.glob("api-docs.db*"):
        if path.is_file() or path.is_symlink():
            path.unlink()
    data_dir = build / "doc-data"
    if data_dir.is_symlink() or data_dir.is_file():
        data_dir.unlink()
    elif data_dir.is_dir():
        shutil.rmtree(data_dir)


def marker_module_name(data_dir, path):
    rel = ".".join(path.relative_to(data_dir).parts)
    for suffix in (".doc.hash", ".doc.trace", ".doc"):
        if rel.endswith(suffix):
            return rel[:-len(suffix)]
    return None


def prune_doc_data(data_dir, expected):
    if not data_dir.is_dir():
        return
    for path in sorted(data_dir.rglob("*"), reverse=True):
        if not path.is_file() and not path.is_symlink():
            continue
        module = marker_module_name(data_dir, path)
        if module is None or (module in local_modules((module,)) and module not in expected):
            path.unlink()
            remove_empty_parents(path, data_dir)


def checkpoint_wal(db):
    row = db.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()
    if row is not None and row[0] != 0:
        raise sqlite3.OperationalError(f"WAL checkpoint remained busy: {row}")


def prepare_cache(discard_corrupt=False):
    build = ROOT / "docbuild/.lake/build"
    data_dir = build / "doc-data"
    database = build / "api-docs.db"
    expected = expected_local_modules()
    prune_doc_data(data_dir, expected)
    if not database.is_file():
        return
    try:
        with closing(sqlite3.connect(database)) as db:
            has_modules = db.execute(
                "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'modules'"
            ).fetchone()
            require(has_modules is not None,
                    "Documentation database is missing table: modules")
            quick = db.execute("PRAGMA quick_check").fetchone()
            require(quick is not None and quick[0] == "ok",
                    f"Documentation database integrity check failed: {quick}")
            existing = [row[0] for row in db.execute("SELECT name FROM modules")]
            obsolete = sorted(local_modules(existing) - expected)
            if obsolete:
                db.execute("PRAGMA foreign_keys = ON")
                fk_enabled = db.execute("PRAGMA foreign_keys").fetchone()
                require(fk_enabled is not None and fk_enabled[0] == 1,
                        "Failed to enable SQLite foreign keys for cache pruning")
                with db:
                    db.executemany(
                        "DELETE FROM modules WHERE name = ?",
                        [(module,) for module in obsolete],
                    )
            checkpoint_wal(db)
    except (OSError, ValueError, sqlite3.DatabaseError) as error:
        if not discard_corrupt:
            raise
        print(f"Discarding unusable documentation cache ({error}); rebuilding from scratch.")
        remove_cache_artifacts(build)


def checkpoint_cache():
    database = ROOT / "docbuild/.lake/build/api-docs.db"
    require(database.is_file(), "Missing documentation database: api-docs.db")
    with closing(sqlite3.connect(database)) as db:
        checkpoint_wal(db)


class _HTMLPageScanner(HTMLParser):
    """Single-pass HTML attribute collector handling quoted `>` (e.g. SICI DOIs in `title`)."""

    # Treat raw/RCDATA elements uniformly across Python 3.11–3.13 so tags inside them are ignored.
    CDATA_CONTENT_ELEMENTS = (
        "script", "style", "textarea", "title", "xmp", "iframe", "noembed", "noframes",
    )

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.anchors = set()
        self.hrefs = []
        self.srcs = []
        self.actions = []
        self.inline_actions = []
        self.base_href = None
        self._in_head = True

    def handle_starttag(self, tag, attrs):
        if tag == "body":
            self._in_head = False
        for key, value in attrs:
            if value is None:
                continue
            if (key == "id" and tag not in ("script", "style")) or (tag == "a" and key == "name"):
                self.anchors.add(value)
            elif key == "href":
                if tag == "base":
                    if self._in_head and self.base_href is None:
                        self.base_href = value
                else:
                    self.hrefs.append(value)
            elif key == "data-m" and tag == "a":
                self.hrefs.append(MATHLIB_DOCS_URL + value)
            elif key == "src" and tag in ASSET_SRC_TAGS:
                self.srcs.append(value)
            elif key == "action" and tag == "form":
                self.actions.append(value)
            elif key.startswith("on") and "form.action" in value:
                for match in INLINE_FORM_ACTION_VALUE_RE.finditer(value):
                    self.inline_actions.append(
                        match.group(1) if match.group(1) is not None else match.group(2)
                    )

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if tag == "head":
            self._in_head = False


def _scan_html_page(text):
    scanner = _HTMLPageScanner()
    scanner.feed(text)
    scanner.close()
    return scanner


def _resolve_base_dir(rel_page, base_href):
    page_dir = posixpath.dirname(rel_page)
    if base_href is None:
        return page_dir
    split = urlsplit(base_href)
    if split.scheme or split.netloc or not split.path:
        return page_dir
    raw_base = unquote(split.path)
    if raw_base.startswith("/"):
        return page_dir
    joined = posixpath.join(page_dir, raw_base) if page_dir else raw_base
    if raw_base.endswith("/"):
        norm = posixpath.normpath(joined)
    else:
        norm = posixpath.normpath(posixpath.dirname(joined))
    return "" if norm == "." else norm


def strip_non_markup(text):
    return NON_MARKUP_RE.sub("", text)


def effective_page_dir(rel_page, markup):
    """Return the directory against which browsers resolve relative links on `rel_page`."""
    head_end = markup.lower().find("</head>")
    head = markup[:head_end] if head_end != -1 else markup[:4096]
    if "<base" not in head.lower():
        return posixpath.dirname(rel_page)
    return _resolve_base_dir(rel_page, _scan_html_page(head).base_href)


def resolve_relative_href(rel_page, href, base_dir=None):
    if not href:
        return None
    split = urlsplit(html.unescape(href))
    if split.scheme or split.netloc or not split.path:
        return None
    page_dir = posixpath.dirname(rel_page) if base_dir is None else base_dir
    raw_path = unquote(split.path)
    joined = posixpath.join(page_dir, raw_path) if page_dir else raw_path
    return posixpath.normpath(joined)


def is_subsite_relpath(rel_page):
    return "/" in rel_page and rel_page.split("/", 1)[0] in SUBSITE_ROOTS


def resolve_doc_target(docs, norm_path):
    if not norm_path or norm_path == ".." or norm_path.startswith(("/", "../")):
        return None
    docs_root = docs.resolve()
    target = docs_root / ("index.html" if norm_path == "." else norm_path)
    if target.is_dir():
        target = target / "index.html"
    resolved = target.resolve()
    if not resolved.is_relative_to(docs_root):
        return None
    return resolved


def is_published_doc_file(docs, norm_path):
    target = resolve_doc_target(docs, norm_path)
    return target is not None and target.is_file()


def split_href_target(raw_target):
    before_hash, has_hash, fragment = raw_target.partition("#")
    path_part, has_query, query = before_hash.partition("?")
    return (
        path_part,
        (query if has_query else None),
        (fragment if has_hash and fragment else None),
    )


def normalize_doc_relpath(rel_path):
    if not rel_path:
        return None
    norm = posixpath.normpath(rel_path)
    if not norm or norm in (".", "..") or norm.startswith(("/", "../")):
        return None
    return norm


def is_external_doc_relpath(norm):
    if (
        not norm
        or norm in SHELL_DOC_PAGES
        or norm in SITE_SHELL_ASSETS
        or not norm.endswith(".html")
    ):
        return False
    top = norm.split("/", 1)[0]
    if "/" not in norm:
        top = top[:-len(".html")]
    return top not in NON_EXTERNAL_ROOTS


def is_local_doc_module_relpath(norm):
    if not norm or not norm.endswith(".html"):
        return False
    top = norm.split("/", 1)[0]
    if "/" not in norm:
        top = top[:-len(".html")]
    return top in LOCAL_DOC_ROOTS


def page_anchors(page_path, cache=None):
    if cache is not None and page_path in cache:
        return cache[page_path]
    anchors = _scan_html_page(read_api_page(page_path)).anchors
    if cache is not None:
        cache[page_path] = anchors
    return anchors


def collect_guide_external_pages():
    guide_dir = ROOT / "guide/.lake/build/site/html-multi"
    if not guide_dir.is_dir():
        return set()
    pages = set()
    for base_url in (MATHLIB_DOCS_URL, API_DOCS_URL):
        pattern = re.compile(r'href="' + re.escape(base_url) + r'([^"]*)"')
        for html_page in sorted(guide_dir.rglob("*.html")):
            for target in pattern.findall(html_page.read_text()):
                path_part, _, _ = split_href_target(html.unescape(target))
                norm = normalize_doc_relpath(unquote(path_part))
                if is_external_doc_relpath(norm):
                    pages.add(norm)
    return pages


def fetch_published_external_index():
    request = urllib.request.Request(
        PUBLISHED_INDEX_URL,
        headers={"Accept-Encoding": "gzip"},
    )
    with urllib.request.urlopen(request, timeout=30) as response:
        raw = response.read()
        if response.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
    return json.loads(raw)


def parse_published_external_index(index_data):
    pages = {
        module.replace(".", "/") + ".html"
        for module in index_data.get("modules", {})
        if module.split(".", 1)[0] not in LOCAL_DOC_ROOTS
    }
    anchors = {page: set() for page in pages}
    declarations = {}
    for name, info in index_data.get("declarations", {}).items():
        doc_link = info.get("docLink", "")
        if not doc_link or doc_link.startswith(LOCAL_DECLARATION_PREFIXES):
            continue
        split = urlsplit(doc_link)
        norm = normalize_doc_relpath(unquote(split.path))
        if norm not in pages:
            continue
        frag = unquote(split.fragment) if split.fragment else ""
        if frag:
            anchors[norm].add(frag)
            declarations.setdefault(name, (norm, frag))
            declarations.setdefault(frag, (norm, frag))
    return {
        "pages": pages,
        "anchors": anchors,
        "declarations": declarations,
    }


def load_external_targets(docs):
    manifest_path = docs.parent / EXTERNAL_TARGETS_FILE
    if manifest_path.is_file():
        raw = json.loads(manifest_path.read_text())
        if raw.get("source") == "published":
            pages = set(raw.get("pages", ()))
            anchors = {rel: set(items) for rel, items in raw.get("anchors", {}).items()}
            declarations = {
                name: tuple(target)
                for name, target in raw.get("declarations", {}).items()
                if isinstance(target, list) and len(target) == 2
            }
            for rel, items in sorted(anchors.items()):
                for item in sorted(items):
                    declarations.setdefault(item, (rel, item))
            return {
                "pages": pages,
                "anchors": anchors,
                "declarations": declarations,
            }
    published_index = fetch_published_external_index()
    if published_index is None:
        return {"pages": set(), "anchors": {}, "declarations": {}}
    return parse_published_external_index(published_index)


def rewrite_external_dependency_links(docs, index, external_pages):
    """Point links to dependency pages at the published Mathlib documentation.

    The published site follows Mathlib `master`, so it can lack a page of the pinned Mathlib
    (#9847). Such a page is kept when something links to it, with its own links rewritten in
    turn. Returns the kept pages.
    """
    manifest_path = docs.parent / EXTERNAL_TARGETS_FILE
    has_published_manifest = False
    legacy_local_pages = set()
    legacy_local_anchors = {}
    if manifest_path.is_file():
        raw_manifest = json.loads(manifest_path.read_text())
        if raw_manifest.get("source") == "published":
            has_published_manifest = True
        else:
            legacy_local_pages = set(raw_manifest.get("pages", ()))
            legacy_local_anchors = {
                rel: set(items) for rel, items in raw_manifest.get("anchors", {}).items()
            }

    published_targets = load_external_targets(docs)
    valid_local_pages = set(legacy_local_pages)
    for module in index.get("modules", {}):
        if module.split(".", 1)[0] in LOCAL_DOC_ROOTS:
            continue
        rel = module.replace(".", "/") + ".html"
        if (docs / rel).is_file() or (docs.parent / "doc-data" / f"declaration-data-{module}.bmp").is_file():
            valid_local_pages.add(rel)

    anchor_cache = {}
    local_anchors_by_page = {
        rel: set(legacy_local_anchors.get(rel, ())) for rel in valid_local_pages
    }
    for info in index.get("declarations", {}).values():
        doc_link = info.get("docLink", "")
        if not doc_link or doc_link.startswith(LOCAL_DECLARATION_PREFIXES):
            continue
        split = urlsplit(doc_link)
        norm = normalize_doc_relpath(unquote(split.path))
        if norm in local_anchors_by_page and split.fragment:
            local_anchors_by_page[norm].add(unquote(split.fragment))

    preload_pages = set(valid_local_pages) if len(valid_local_pages) <= 200 else set()
    preload_pages |= (collect_guide_external_pages() & valid_local_pages)
    for rel in sorted(preload_pages):
        if (docs / rel).is_file():
            local_anchors_by_page[rel].update(page_anchors(docs / rel, anchor_cache))

    def recursor_parent_fragment(norm, fragment):
        """Link omitted generated recursors/eliminators to their indexed inductive/structure parent."""
        if not fragment:
            return fragment
        anchor = unquote(fragment)
        if anchor in local_anchors_by_page.get(norm, ()):
            return fragment
        parent, _, suffix = anchor.rpartition(".")
        info = index.get("declarations", {}).get(parent, {})
        if (
            suffix not in GENERATED_RECURSOR_SUFFIXES
            or info.get("kind") not in ("inductive", "structure")
        ):
            return fragment
        parent_link = urlsplit(info.get("docLink", ""))
        if (
            normalize_doc_relpath(unquote(parent_link.path)) == norm
            and unquote(parent_link.fragment) == parent
            and parent in local_anchors_by_page.get(norm, ())
        ):
            return parent_link.fragment
        return fragment

    def is_published_target(norm, fragment):
        anchor = unquote(fragment) if fragment else None
        return (
            is_external_doc_relpath(norm)
            and norm in published_targets["pages"]
            and (
                not fragment
                or anchor in published_targets["anchors"].get(norm, ())
                or (norm, anchor) in KERNEL_RECURSOR_ANCHORS
            )
        )

    kept_pages = set()
    pending_kept_pages = []

    def rewrite_page(page):
        rel_page = page.relative_to(docs).as_posix()
        text = page.read_text()
        if 'data-site-shell="home"' in text:
            return

        def keep_local_target(norm, query, fragment):
            """Link to our own copy of a dependency page that the published site lacks."""
            if norm in EPHEMERAL_DOC_BARREL_PAGES:
                return None
            if norm not in kept_pages:
                if norm not in external_pages or not (docs / norm).is_file():
                    return None
                kept_pages.add(norm)
                pending_kept_pages.append(norm)
            relative = posixpath.relpath(norm, posixpath.dirname(rel_page) or ".")
            query_suffix = f"?{query}" if query is not None else ""
            frag_suffix = f"#{fragment}" if fragment else ""
            local = f"{quote(relative)}{query_suffix}{frag_suffix}"
            return f'href="{html.escape(local, quote=True)}"'

        def resolve_published_target(norm, query, fragment, display_path):
            anchor = unquote(fragment) if fragment else None
            if fragment:
                if (norm, anchor) in KERNEL_RECURSOR_ANCHORS:
                    require(norm in published_targets["pages"],
                            f"Broken dependency link in {rel_page}: {display_path}")
                    target_norm, target_fragment = norm, fragment
                elif (
                    norm in published_targets["pages"]
                    and anchor in published_targets["anchors"].get(norm, ())
                ):
                    target_norm, target_fragment = norm, fragment
                elif anchor in published_targets["declarations"]:
                    target_norm, target_fragment = published_targets["declarations"][anchor]
                elif norm in published_targets["pages"]:
                    target_norm, target_fragment = norm, None
                else:
                    kept = keep_local_target(norm, query, fragment)
                    require(kept is not None,
                            f"Broken dependency link in {rel_page}: {display_path}")
                    return kept
            elif norm in published_targets["pages"]:
                target_norm, target_fragment = norm, None
            else:
                kept = keep_local_target(norm, query, None)
                require(kept is not None,
                        f"Broken dependency link in {rel_page}: {display_path}")
                return kept
            query_suffix = f"?{query}" if query is not None else ""
            frag_suffix = f"#{target_fragment}" if target_fragment else ""
            rewritten = f"{MATHLIB_DOCS_URL}{target_norm}{query_suffix}{frag_suffix}"
            return f'href="{html.escape(rewritten, quote=True)}"'

        def replace_href(match):
            if match.group(1) != "href":
                return match.group(0)
            raw_href = match.group(2) if match.group(2) is not None else match.group(3)
            unescaped = html.unescape(raw_href)
            if unescaped.startswith(MATHLIB_DOCS_URL):
                target = unescaped[len(MATHLIB_DOCS_URL):]
                path_part, query, fragment = split_href_target(target)
                rel_target = unquote(path_part)
                norm = normalize_doc_relpath(rel_target)
                require(norm is not None and is_external_doc_relpath(norm),
                        f"Broken dependency link in {rel_page}: {rel_target}")
                if not is_published_target(norm, fragment):
                    require(norm in valid_local_pages,
                            f"Broken dependency link in {rel_page}: {rel_target}")
                    if (docs / norm).is_file():
                        local_anchors_by_page[norm].update(page_anchors(docs / norm, anchor_cache))
                    fragment = recursor_parent_fragment(norm, fragment)
                    anchor = unquote(fragment) if fragment else None
                    if fragment and (norm, anchor) not in KERNEL_RECURSOR_ANCHORS:
                        require(anchor in local_anchors_by_page[norm],
                                f"Broken dependency anchor in {rel_page}: {norm}#{anchor}")
                return resolve_published_target(norm, query, fragment, rel_target)

            if unescaped.startswith(API_DOCS_URL):
                target = unescaped[len(API_DOCS_URL):]
                path_part, query, fragment = split_href_target(target)
                rel_target = unquote(path_part)
                norm = normalize_doc_relpath(rel_target)
                if norm is None or not (
                    norm in external_pages
                    or (not is_published_doc_file(docs, norm) and is_external_doc_relpath(norm))
                ):
                    return match.group(0)
            else:
                path_part, query, fragment = split_href_target(unescaped)
                norm = resolve_relative_href(rel_page, path_part)
                if norm is None or not (
                    norm in external_pages
                    or (not is_published_doc_file(docs, norm) and is_external_doc_relpath(norm))
                ):
                    return match.group(0)

            if norm in valid_local_pages:
                if (docs / norm).is_file():
                    local_anchors_by_page[norm].update(page_anchors(docs / norm, anchor_cache))
                fragment = recursor_parent_fragment(norm, fragment)
                if fragment:
                    anchor = unquote(fragment)
                    if (norm, anchor) not in KERNEL_RECURSOR_ANCHORS:
                        require(anchor in local_anchors_by_page[norm],
                                f"Broken dependency anchor in {rel_page}: {norm}#{anchor}")
            else:
                require(is_published_target(norm, fragment),
                        f"Broken dependency link in {rel_page}: {norm}")
            return resolve_published_target(norm, query, fragment, norm)

        def rewrite_tag(match):
            tag = match.group(1)
            if tag is None or "href=" not in tag:
                return match.group(0)
            return REL_URL_ATTR_RE.sub(replace_href, tag)

        updated = TAG_OR_SKIP_RE.sub(rewrite_tag, text)
        if updated != text:
            page.write_text(updated)

    for page in sorted(docs.rglob("*.html")):
        if not page.is_file():
            continue
        rel_page = page.relative_to(docs).as_posix()
        if (
            rel_page in ("navbar.html", "404.html")
            or rel_page in external_pages
            or is_subsite_relpath(rel_page)
        ):
            continue
        rewrite_page(page)
    while pending_kept_pages:
        page = docs / pending_kept_pages.pop()
        sanitize_dependency_code_links(docs, index.get("modules", ()), pages=(page,))
        rewrite_page(page)

    if not has_published_manifest:
        manifest_path.write_text(json.dumps({
            "source": "published",
            "pages": sorted(published_targets["pages"]),
            "anchors": {
                rel: sorted(anchors)
                for rel, anchors in sorted(published_targets["anchors"].items())
                if anchors
            },
            "declarations": {
                name: list(target)
                for name, target in sorted(published_targets["declarations"].items())
            },
        }, ensure_ascii=False, separators=(",", ":")))
    return kept_pages


def rewrite_guide_dependency_links(guide_dir, external_targets):
    """Follow declarations that the published Mathlib documentation has moved to another page.

    The guide links each dependency declaration to its module in the pinned Mathlib. The published
    documentation follows Mathlib `master`, which can move the declaration to another module. A
    link whose anchor that page lacks is pointed at the declaration's published page. A generated
    declaration such as `Option.some.injEq` has no entry of its own, so its link goes to the
    published type or constructor it was generated from. Returns the number of rewritten links.
    """
    declarations = external_targets["declarations"]
    pattern = re.compile(r'href="' + re.escape(MATHLIB_DOCS_URL) + r'([^"]*)"')
    rewritten = 0

    def replace(match):
        nonlocal rewritten
        path_part, query, fragment = split_href_target(html.unescape(match.group(1)))
        norm = normalize_doc_relpath(unquote(path_part))
        anchor = unquote(fragment) if fragment else None
        if (
            not anchor
            or not is_external_doc_relpath(norm)
            or (norm, anchor) in KERNEL_RECURSOR_ANCHORS
            or anchor in external_targets["anchors"].get(norm, ())
        ):
            return match.group(0)
        name = anchor
        if name not in declarations:
            parent, _, suffix = anchor.rpartition(".")
            if suffix not in GUIDE_GENERATED_SUFFIXES or parent not in declarations:
                return match.group(0)
            name = parent
        target_norm, target_fragment = declarations[name]
        rewritten += 1
        query_suffix = f"?{query}" if query is not None else ""
        target = f"{MATHLIB_DOCS_URL}{target_norm}{query_suffix}#{target_fragment}"
        return f'href="{html.escape(target, quote=True)}"'

    for page in sorted(guide_dir.rglob("*.html")):
        text = page.read_text()
        updated = pattern.sub(replace, text)
        if updated != text:
            page.write_text(updated)
    return rewritten


def remove_empty_parents(path, stop):
    parent = path.parent
    while parent != stop and parent.exists():
        try:
            parent.rmdir()
        except OSError:
            break
        parent = parent.parent


def trim_navbar(navbar_path, pruned_pages):
    if not navbar_path.is_file() or not pruned_pages:
        return
    text = navbar_path.read_text()
    text = NAV_LINK_RE.sub(
        lambda m: "" if (m.group(1) or m.group(2)) in pruned_pages else m.group(0),
        text,
    )
    while EMPTY_NAV_SECT_RE.search(text):
        text = EMPTY_NAV_SECT_RE.sub("", text)
    navbar_path.write_text(text)


def sanitize_dependency_code_links(docs, modules=(), pruned_pages=(), pages=None):
    if not docs.is_dir():
        return
    page_to_module = {module.replace(".", "/") + ".html": module for module in modules}
    for page in (sorted(docs.rglob("*.html")) if pages is None else pages):
        if not page.is_file():
            continue
        rel_page = page.relative_to(docs).as_posix()
        if (
            rel_page in ("navbar.html", "404.html")
            or rel_page in EPHEMERAL_DOC_BARREL_PAGES
            or rel_page.startswith("CslibFrontier/")
            or rel_page in pruned_pages
            or is_subsite_relpath(rel_page)
        ):
            continue
        text = page.read_text()
        if 'data-site-shell="home"' in text:
            continue
        if (
            ".lean" not in text
            and "><code>" not in text
            and "lean-manual://" not in text
            and "/fderiv.html" not in text
        ):
            continue

        def replace_link(match):
            href = match.group(1) or match.group(3) or match.group(5)
            label = (
                f"<code>{match.group(2)}</code>"
                if match.group(2) is not None
                else (match.group(4) or match.group(6))
            )
            norm = resolve_relative_href(rel_page, href)
            if norm and norm not in page_to_module and not is_published_doc_file(docs, norm):
                return label
            return match.group(0)

        updated = DEP_BROKEN_LINK_RE.sub(replace_link, text)
        if updated != text:
            page.write_text(updated)


def is_docgen_compactable_page(rel_page, text):
    if 'data-site-shell="home"' in text:
        return False
    if rel_page in DOCGEN_COMPACT_SHELL_PAGES:
        return "const SITE_ROOT=" in text
    top = rel_page.split("/", 1)[0]
    if "/" not in rel_page and top.endswith(".html"):
        top = top[:-len(".html")]
    return top in LOCAL_DOC_ROOTS and rel_page.endswith(".html")


def ensure_compact_css(docs):
    style_path = docs / "style.css"
    if not style_path.is_file():
        return False
    css = style_path.read_text()
    if not css.endswith(COMPACT_CSS_BLOCK):
        upstream = css.partition(COMPACT_CSS_MARKER)[0].rstrip("\n")
        style_path.write_text(upstream + COMPACT_CSS_BLOCK)
    return True


def ensure_compact_js(docs):
    js_path = docs / "jump-src.js"
    if not js_path.is_file():
        return False
    js = js_path.read_text()
    if not js.endswith(COMPACT_JS_BLOCK):
        upstream = js.partition(COMPACT_JS_MARKER)[0].rstrip("\n")
        js_path.write_text(upstream + COMPACT_JS_BLOCK)
    return True


def _format_compact_attr(name, val, next_char):
    # Keep a self-closing slash separate from an unquoted attribute value.
    if next_char != "/" and UNQUOTED_ATTR_VALUE_RE.fullmatch(val):
        return f"{name}={val}"
    return f'{name}="{val}"'


def shorten_relative_attr(rel_page, attr, raw_val, page_dir=None):
    if not raw_val or raw_val.startswith(("https://", "http://", "#", "?", "/")):
        return None
    unescaped = html.unescape(raw_val) if "&" in raw_val else raw_val
    if "://" in unescaped or unescaped.startswith(("#", "?", "/")):
        return None
    split = urlsplit(unescaped)
    if split.scheme or split.netloc or not split.path or split.path.startswith("/"):
        return None
    path_part, query, fragment = split_href_target(unescaped)
    if page_dir is None:
        page_dir = posixpath.dirname(rel_page)
    raw_path = unquote(path_part) if "%" in path_part else path_part
    norm = posixpath.normpath(posixpath.join(page_dir, raw_path) if page_dir else raw_path)
    if not norm or norm == ".." or norm.startswith(("/", "../")):
        return None
    if (
        attr == "href"
        and norm == rel_page
        and fragment
        and query is None
        and not path_part.endswith("/")
    ):
        candidate = html.escape(f"#{fragment}", quote=True)
        return candidate if len(candidate) < len(raw_val) else None
    if norm == ".":
        rel = "./" if not page_dir else posixpath.relpath(".", page_dir) + "/"
    else:
        raw_rel = posixpath.relpath(norm, page_dir or ".")
        rel = "/".join(
            seg if seg in (".", "..") else quote(seg, safe=":@!$&'()*+,;=-._~")
            for seg in raw_rel.split("/")
        )
        if path_part.endswith("/") and not rel.endswith("/"):
            rel += "/"
        # RFC 3986 §4.2: a relative-path reference's first segment must not contain `:`.
        if ":" in rel.split("/", 1)[0]:
            rel = f"./{rel}"
    q_suffix = f"?{query}" if query is not None else ""
    f_suffix = f"#{fragment}" if fragment else ""
    candidate = html.escape(f"{rel}{q_suffix}{f_suffix}", quote=True)
    return candidate if len(candidate) < len(raw_val) else None


TAG_OR_SKIP_RE = re.compile(
    r'<!-- csf-shell-(?:head|bar) -->.*?<!-- /csf-shell-(?:head|bar) -->'
    r'|<!--.*?-->|<(?:script|style)\b[^>]*>.*?</(?:script|style)>'
    r"""|(</?[a-zA-Z](?:[^>"']|"[^"]*"|'[^']*')*>)""",
    re.IGNORECASE | re.DOTALL,
)


def compact_docgen_spans(text):
    if '<span class="' not in text:
        return text
    stack = []
    out = []
    pos = 0
    changed = False
    for match in SPAN_TOKEN_RE.finditer(text):
        open_tag, close_tag = match.group(1), match.group(2)
        if open_tag is not None:
            replacement = COMPACT_SPAN_OPENERS.get(open_tag)
            if replacement is not None:
                out.append(text[pos:match.start()])
                out.append(f"<{replacement}>")
                pos = match.end()
                stack.append(f"</{replacement}>")
                changed = True
            else:
                stack.append(None)
        elif close_tag is not None:
            if not stack:
                return text
            closer = stack.pop()
            if closer is not None:
                out.append(text[pos:match.start()])
                out.append(closer)
                pos = match.end()
    if stack or not changed:
        return text
    out.append(text[pos:])
    return "".join(out)


def deduplicate_declaration_nav(text):
    """Reuse the declaration heading links when they exactly match the sidebar entries."""
    before, nav_open, rest = text.partition(DECLARATION_NAV)
    if not nav_open:
        return text
    nav_body, nav_close, after = rest.partition("</nav>")
    _, main_open, main_and_after = after.partition("<main>")
    if not nav_close or not main_open:
        return text
    main = main_and_after.partition("</main>")[0]
    entries = list(DECLARATION_NAV_ITEM_RE.finditer(nav_body))
    headings = DECLARATION_HEADING_RE.findall(main)
    if not entries or len(headings) != main.count("<span class=dn>"):
        return text
    if headings != [entry[1] for entry in entries]:
        return text
    # Leave the imports and any custom sidebar content in their original positions.
    start = entries[0].start()
    if "".join(entry[0] for entry in entries) != nav_body[start:]:
        return text
    return before + '<nav class="internal_nav" data-decl-nav>' + nav_body[:start] + nav_close + after


def compact_docgen_page(rel_page, text, *, alias_classes=False, hydrate_links=False,
                        instances_for=None):
    """Apply link-preserving HTML compaction to a generated doc-gen4 page."""
    # A packed page was compacted before packing. Its declarations, and the math in them, are not
    # visible in its markup, so compacting it again could drop scripts they need.
    if PACKED_API_MAIN_START in text:
        return text
    updated = text
    if instances_for is not None and "instances-for-list-" in updated:
        updated = EMPTY_INSTANCES_FOR_RE.sub(
            lambda m: m.group(0) if instances_for.get(html.unescape(m.group(1))) else "",
            updated,
        )
    if "polyfill.min.js?features=es6" in updated:
        updated = ES6_POLYFILL_SCRIPT_RE.sub("", updated)
    if "mathjax-config.js" in updated:
        body_markup = strip_non_markup(updated)
        if not any(delim in body_markup for delim in ("$", r"\(", r"\[", r"\begin{")):
            updated = MATHJAX_SCRIPT_RE.sub("", updated)
    if "SITE_ROOT=" in updated:
        updated = SITE_ROOT_SCRIPT_RE.sub(r'const SITE_ROOT="\1";', updated)
    if "search.html';" in updated:
        def shorten_action(match):
            raw_prefix = match.group(1)
            parts = [part for part in raw_prefix.split("/") if part and part != "."]
            short = "".join(f"{part}/" for part in parts) or "./"
            return f"form.action='{short}search.html';"
        updated = SEARCH_ACTION_RE.sub(shorten_action, updated)
    updated = updated.replace('&#32;<button id="search_button"', ' <button id="search_button"')

    page_dir = posixpath.dirname(rel_page)
    shorten_urls = effective_page_dir(rel_page, strip_non_markup(updated)) == page_dir
    can_hydrate = hydrate_links and JUMP_SRC_SCRIPT_RE.search(updated) is not None
    gh_prefix = None
    if can_hydrate:
        nav_match = GH_NAV_LINK_RE.search(updated)
        if nav_match is not None:
            raw_gh = nav_match.group(1) if nav_match.group(1) is not None else nav_match.group(2)
            if raw_gh:
                gh_prefix = (html.unescape(raw_gh) if "&" in raw_gh else raw_gh) + "#"
    after_gh_link = False

    def rewrite_tag(match):
        nonlocal after_gh_link
        tag = match.group(1)
        if tag is None:
            return match.group(0)
        in_gh_link = after_gh_link
        if tag.startswith("</"):
            after_gh_link = False
            return tag
        after_gh_link = bool(can_hydrate and GH_LINK_OPEN_RE.match(tag))
        if (shorten_urls or can_hydrate) and ("href=" in tag or "src=" in tag):
            is_anchor = tag[:2].lower() == "<a" and len(tag) > 2 and tag[2].isspace()

            def repl_attr(attr_match):
                attr, quoted_val, unquoted_val = attr_match.group(1, 2, 3)
                if attr is None:
                    return attr_match.group(0)
                val = quoted_val if quoted_val is not None else unquoted_val
                if val is None:
                    return attr_match.group(0)
                next_ch = tag[attr_match.end()]
                if can_hydrate and is_anchor and attr.lower() == "href":
                    unesc = html.unescape(val) if "&" in val else val
                    if gh_prefix is not None and in_gh_link and unesc.startswith(gh_prefix):
                        frag = html.escape(unesc[len(gh_prefix):], quote=True)
                        return _format_compact_attr("data-l", frag, next_ch)
                    if unesc.startswith(MATHLIB_DOCS_URL):
                        suffix = html.escape(unesc[len(MATHLIB_DOCS_URL):], quote=True)
                        return _format_compact_attr("data-m", suffix, next_ch)
                if not shorten_urls or quoted_val is None:
                    return attr_match.group(0)
                short = shorten_relative_attr(rel_page, attr, quoted_val, page_dir=page_dir)
                out_val = short if short is not None else quoted_val
                return _format_compact_attr(attr, out_val, next_ch)
            tag = REL_URL_ATTR_RE.sub(repl_attr, tag)
        if alias_classes and 'class="' in tag:
            tag = COMPACT_CLASS_RE.sub(lambda m: COMPACT_CLASS_MAP[m.group(1)], tag)
        return tag

    updated = TAG_OR_SKIP_RE.sub(rewrite_tag, updated)
    if alias_classes:
        updated = compact_docgen_spans(updated)
    if can_hydrate:
        before_hydrating = updated
        updated = deduplicate_declaration_nav(updated)
        if updated != before_hydrating:
            # Pages with browser-rendered markup need the corresponding script after a deploy.
            updated = JUMP_SRC_SCRIPT_RE.sub(
                lambda m: re.sub(r"jump-src\.js(?:\?compact-v2)?", "jump-src.js?compact-v2",
                                 m[0], count=1),
                updated,
            )
    return updated


def require_unpacked_api_docs(docs):
    """Trimming and compaction work on generated pages, before `pack_api_pages` packs them."""
    require(not (docs / API_CONTENT_SCRIPT).is_file(),
            "The API documentation is already packed. Regenerate it before trimming or compacting.")


def compact_docgen_site(docs, instances_for=None):
    """Compact generated local doc-gen4 HTML pages in place; return (before, after, pages)."""
    if not docs.is_dir():
        return (0, 0, 0)
    require_unpacked_api_docs(docs)
    alias_classes = ensure_compact_css(docs)
    hydrate_links = ensure_compact_js(docs)
    bytes_before = 0
    bytes_after = 0
    compacted_pages = 0
    candidates = []
    for name in sorted(DOCGEN_COMPACT_SHELL_PAGES):
        path = docs / name
        if path.is_file():
            candidates.append(path)
    for root_name in LOCAL_DOC_ROOTS:
        root_page = docs / f"{root_name}.html"
        if root_page.is_file():
            candidates.append(root_page)
        root_dir = docs / root_name
        if root_dir.is_dir():
            candidates.extend(sorted(p for p in root_dir.rglob("*.html") if p.is_file()))
    for page in candidates:
        rel_page = page.relative_to(docs).as_posix()
        text = page.read_text()
        if not is_docgen_compactable_page(rel_page, text):
            continue
        raw_len = len(text.encode("utf-8"))
        updated = compact_docgen_page(
            rel_page, text, alias_classes=alias_classes,
            hydrate_links=hydrate_links, instances_for=instances_for,
        )
        bytes_before += raw_len
        if updated != text:
            page.write_text(updated)
            bytes_after += len(updated.encode("utf-8"))
            compacted_pages += 1
        else:
            bytes_after += raw_len
    return (bytes_before, bytes_after, compacted_pages)


def trim_output():
    docs = ROOT / "docbuild/.lake/build/doc"
    require_unpacked_api_docs(docs)
    index_path = docs / DECLARATION_INDEX
    require(index_path.is_file(), f"Missing documentation output: {DECLARATION_INDEX}")
    index = read_declaration_index(index_path)
    modules = index["modules"]
    kept_modules = {
        module for module in modules
        if module.split(".", 1)[0] in LOCAL_DOC_ROOTS
    }
    pruned_modules = set(modules) - kept_modules
    pruned_pages = {module.replace(".", "/") + ".html" for module in pruned_modules}

    sanitize_dependency_code_links(docs, modules, pruned_pages)
    kept_pages = rewrite_external_dependency_links(docs, index, pruned_pages)
    if kept_pages:
        print(f"Kept {len(kept_pages)} dependency pages that the published Mathlib "
              f"documentation lacks: {', '.join(sorted(kept_pages))}")

    guide_dir = ROOT / "guide/.lake/build/site/html-multi"
    if guide_dir.is_dir():
        moved = rewrite_guide_dependency_links(guide_dir, load_external_targets(docs))
        if moved:
            print(f"Pointed {moved} guide links at moved Mathlib declarations.")

    for rel_page in sorted(pruned_pages - kept_pages):
        page = docs / rel_page
        if page.is_file():
            page.unlink()
            remove_empty_parents(page, docs)

    trim_navbar(docs / "navbar.html", pruned_pages)

    kept_declarations = {
        name: info for name, info in index.get("declarations", {}).items()
        if info.get("docLink", "").startswith(LOCAL_DECLARATION_PREFIXES)
    }
    kept_instances = {
        name: [inst for inst in items if inst in kept_declarations]
        for name, items in index.get("instances", {}).items()
    }
    kept_instances = {name: items for name, items in kept_instances.items() if items}
    kept_instances_for = {
        name: [inst for inst in items if inst in kept_declarations]
        for name, items in index.get("instancesFor", {}).items()
    }
    kept_instances_for = {name: items for name, items in kept_instances_for.items() if items}
    kept_modules_dict = {
        module: {
            **info,
            **({"importedBy": [imp for imp in info["importedBy"] if imp in kept_modules]}
               if "importedBy" in info else {}),
        }
        for module, info in modules.items()
        if module in kept_modules
    }
    trimmed_index = {
        **index,
        "declarations": kept_declarations,
        "modules": kept_modules_dict,
    }
    if "instances" in index:
        trimmed_index["instances"] = kept_instances
    if "instancesFor" in index:
        trimmed_index["instancesFor"] = kept_instances_for
    index_path.write_text(json.dumps(trimmed_index, ensure_ascii=False, separators=(",", ":")))
    before, after, count = compact_docgen_site(
        docs, instances_for=(kept_instances_for if "instancesFor" in index else None),
    )
    if count and before > after:
        saved = before - after
        pct = 100.0 * saved / before
        print(f"Compacted {count} API HTML pages: saved {saved:,} bytes ({pct:.1f}%).")


def verify_external_doc_target(raw_target, external_targets, *,
                               context_page=None, is_guide=False):
    path_part, _, fragment = split_href_target(raw_target)
    rel_path = unquote(path_part)
    norm = normalize_doc_relpath(rel_path)
    if not norm or not is_external_doc_relpath(norm) or norm not in external_targets["pages"]:
        if is_guide:
            raise ValueError(f"Guide links to a missing documentation page: {path_part}")
        raise ValueError(f"Broken external dependency link in {context_page}: {rel_path}")
    if fragment:
        anchor = unquote(fragment)
        if (norm, anchor) in KERNEL_RECURSOR_ANCHORS:
            return
        if anchor not in external_targets["anchors"].get(norm, ()):
            if is_guide:
                raise ValueError(f"Guide links to a missing documentation anchor: {raw_target}")
            raise ValueError(
                f"Broken external dependency anchor in {context_page}: {norm}#{anchor}"
            )


def collect_broken_link(broken, check, *args, **kwargs):
    """Run one link check and record its message in `broken`, so that one run finds every bad link."""
    try:
        check(*args, **kwargs)
    except ValueError as error:
        broken.setdefault(str(error))


def fail_on_broken_links(broken):
    if broken:
        shown = list(broken)[:MAX_REPORTED_LINKS]
        if len(broken) > len(shown):
            shown.append(f"... and {len(broken) - len(shown)} more")
        raise ValueError("\n".join(shown))


def resolve_site_target(rel_page, unescaped, base_dir, site_path_root, *, allow_fragment_only=False):
    """Return `(norm, display, fragment)` for a local site reference, or `None` to skip."""
    if not unescaped:
        return None
    if unescaped.startswith(API_DOCS_URL):
        path_part, _, fragment = split_href_target(unescaped[len(API_DOCS_URL):])
        rel_target = unquote(path_part) or "index.html"
        return (normalize_doc_relpath(rel_target), rel_target, fragment)
    if (
        unescaped == site_path_root
        or unescaped.startswith((API_DOCS_PATH, f"{site_path_root}#", f"{site_path_root}?"))
    ):
        suffix = (
            unescaped[len(API_DOCS_PATH):]
            if unescaped.startswith(API_DOCS_PATH)
            else unescaped[len(site_path_root):]
        )
        path_part, _, fragment = split_href_target(suffix)
        rel_target = unquote(path_part) or "index.html"
        return (normalize_doc_relpath(rel_target), rel_target, fragment)
    split = urlsplit(unescaped)
    if split.scheme or split.netloc:
        return None
    _, _, fragment = split_href_target(unescaped)
    if not split.path:
        return (rel_page, rel_page, fragment) if (allow_fragment_only and fragment) else None
    norm = resolve_relative_href(rel_page, unescaped, base_dir=base_dir)
    if norm is None:
        return None
    return (norm, norm, fragment)


def check_internal_links(docs):
    """Fail on every broken link within the site, and warn about broken links to Mathlib's site.

    The published Mathlib documentation follows `master`, so a link there can break without a
    change here. That must not stop the rest of the site from being published, unless so many are
    broken (`MAX_EXTERNAL_WARNINGS`) that our own tooling is the likely cause.
    """
    docs_root = docs.resolve()
    pages = sorted(page for page in docs.rglob("*.html") if page.is_file())
    checked_targets = {}
    anchor_cache = {}
    external_targets = load_external_targets(docs)
    site_path_root = API_DOCS_PATH.rstrip("/")
    broken = {}
    broken_external = {}

    def lookup_target(norm):
        if norm not in checked_targets:
            target = resolve_doc_target(docs, norm)
            checked_targets[norm] = target if (target is not None and target.is_file()) else None
        return checked_targets[norm]

    for page in pages:
        rel_page = page.relative_to(docs).as_posix()
        page_resolved = page.resolve()
        scanned = _scan_html_page(read_api_page(page))
        anchor_cache[page_resolved] = scanned.anchors
        base_dir = _resolve_base_dir(rel_page, scanned.base_href)

        def check_target(value, label, *, check_fragment=False):
            cleaned = value.strip()
            resolved = resolve_site_target(
                rel_page, cleaned, base_dir, site_path_root,
                allow_fragment_only=check_fragment,
            )
            if resolved is None:
                return
            norm, display, fragment = resolved
            if norm is None:
                raise ValueError(f"Broken internal {label} in {rel_page}: {display}")
            target = lookup_target(norm)
            require(target is not None, f"Broken internal {label} in {rel_page}: {norm}")
            if not check_fragment or not fragment or target.suffix.lower() != ".html":
                return
            anchor = unquote(fragment)
            if (
                "=" in fragment
                or "=" in anchor
                or (anchor.isascii() and anchor.lower() == "top")
            ):
                return
            anchors = page_anchors(target, anchor_cache)
            if anchor not in anchors and fragment not in anchors:
                target_rel = target.relative_to(docs_root).as_posix()
                parent, _, suffix = anchor.rpartition(".")
                if not (
                    is_local_doc_module_relpath(rel_page)
                    and is_local_doc_module_relpath(target_rel)
                    and suffix in GENERATED_RECURSOR_SUFFIXES
                    and parent in anchors
                ):
                    raise ValueError(f"Broken internal anchor in {rel_page}: {norm}#{anchor}")

        for href in scanned.hrefs:
            cleaned = href.strip()
            if cleaned.startswith(MATHLIB_DOCS_URL):
                collect_broken_link(
                    broken_external, verify_external_doc_target,
                    cleaned[len(MATHLIB_DOCS_URL):],
                    external_targets, context_page=rel_page,
                )
                continue
            collect_broken_link(broken, check_target, href, "link", check_fragment=True)

        for action in scanned.actions:
            collect_broken_link(broken, check_target, action, "form action")
        for action in scanned.inline_actions:
            collect_broken_link(broken, check_target, action, "form action")
        for src in scanned.srcs:
            collect_broken_link(broken, check_target, src, "asset")

    if len(broken_external) > MAX_EXTERNAL_WARNINGS:
        broken.update(broken_external)
    elif broken_external:
        print(f"::warning title=Broken links to Mathlib documentation::{len(broken_external)} "
              "broken links do not block publishing; the log lists them.")
        print("\n".join(broken_external))
    fail_on_broken_links(broken)


def check_module_inventory(names, expected, label):
    actual = local_modules(names)
    obsolete = sorted(actual - expected)
    missing = sorted(expected - actual)
    require(not obsolete, f"Obsolete modules in {label}: {', '.join(obsolete)}")
    require(not missing, f"Missing modules in {label}: {', '.join(missing)}")


def check_intermediate_modules(build, expected):
    # Pinned doc-gen4's htmlOutputIndex/headerDataOutput merge these files on
    # incremental builds, even when the assembled index currently looks clean.
    prefix = "declaration-data-"
    names = (path.name[len(prefix):-len(".bmp")]
             for path in (build / "doc-data").glob(f"{prefix}*.bmp") if path.is_file())
    check_module_inventory(names, expected, "per-module declaration data")
    # DocGen4/DB/Schema.lean defines modules(name PRIMARY KEY, source_url).
    # Even mode=ro can create WAL/SHM files. Inspect a private snapshot of completed
    # output, including committed WAL rows; immutable=1 on the main file loses those.
    database = build / "api-docs.db"
    require(database.is_file(), "Missing documentation database: api-docs.db")
    with tempfile.TemporaryDirectory(prefix="check-docs-") as temporary:
        snapshot = Path(temporary) / database.name
        shutil.copyfile(database, snapshot)
        wal = database.with_name(database.name + "-wal")
        if wal.is_file():
            shutil.copyfile(wal, snapshot.with_name(snapshot.name + "-wal"))
        with closing(sqlite3.connect(snapshot.as_uri() + "?mode=ro", uri=True)) as db:
            names = (row[0] for row in db.execute("SELECT name FROM modules"))
            check_module_inventory(names, expected, "documentation database")


def pack_api_main(text):
    """Keep the module introduction and shell visible and gzip the declaration markup."""
    before, main_open, body = text.partition("<main>")
    main, main_close, after = body.partition("</main>")
    first_decl = FIRST_API_DECL_RE.search(main)
    if not (main_open and main_close and first_decl):
        return text
    if not any(match[2] == "jump-src" for match in PACKED_API_SCRIPT_RE.finditer(before)):
        return text
    intro, declarations = main[:first_decl.start()], main[first_decl.start():]
    # Inserting parsed markup must not change the execution of scripts authored in a docstring.
    if re.search(r"<script\b", declarations, re.IGNORECASE):
        return text
    payload = base64.b64encode(gzip.compress(declarations.encode("utf-8"), compresslevel=6, mtime=0))
    head = PACKED_API_SCRIPT_RE.sub(r"\1packed-\2.js\3", before)
    packed = (head + main_open + intro + PACKED_API_MAIN_START + payload.decode("ascii")
              + PACKED_API_MAIN_END + main_close + after)
    return packed if len(packed.encode("utf-8")) < len(text.encode("utf-8")) else text


def read_api_page(path):
    """Read the HTML the browser sees, including declaration anchors in a packed page."""
    text = path.read_text(encoding="utf-8")
    before, marker, payload = text.partition(PACKED_API_MAIN_START)
    if not marker:
        return text
    encoded, marker, after = payload.partition(PACKED_API_MAIN_END)
    require(marker, f"Missing end of packed declarations in {path}")
    return before + gzip.decompress(base64.b64decode(encoded, validate=True)).decode("utf-8") + after


def pack_api_pages(docs):
    """Pack generated local module pages and provide the scripts that need their rendered DOM."""
    jump_src = (docs / "jump-src.js").read_text(encoding="utf-8")
    trigger = 'document.addEventListener("DOMContentLoaded", '
    require(jump_src.count(trigger) == 1, "The pinned doc-gen4 source-jump handler changed.")
    # The import finishes once the declarations are present. The microtask lets the existing
    # doc-gen4 compaction code restore source hrefs before the source-jump handler reads them.
    wait_for_content = 'import "./api-content.js";\n'
    assets = {
        API_CONTENT_SCRIPT: API_CONTENT_LOADER.read_text(encoding="utf-8"),
        "packed-jump-src.js": wait_for_content + jump_src.replace(trigger, "queueMicrotask(", 1),
        "packed-instances.js": wait_for_content + (docs / "instances.js").read_text(encoding="utf-8"),
    }
    mathjax_config = docs / "mathjax-config.js"
    if mathjax_config.is_file():
        assets["packed-mathjax-config.js"] = mathjax_config.read_text(encoding="utf-8") + """
MathJax.startup = {
  ...MathJax.startup,
  pageReady: async () => {
    await import("./api-content.js");
    return MathJax.startup.defaultPageReady();
  },
};
"""
    for name, script in assets.items():
        (docs / name).write_text(script, encoding="utf-8")
    saved = count = 0
    for root in LOCAL_DOC_ROOTS:
        for page in [docs / f"{root}.html", *(docs / root).rglob("*.html")]:
            if not page.is_file():
                continue
            original = page.read_text(encoding="utf-8")
            packed = pack_api_main(original)
            if packed != original:
                page.write_text(packed, encoding="utf-8")
                saved += len(original.encode("utf-8")) - len(packed.encode("utf-8"))
                count += 1
    print(f"Packed declarations on {count:,} API pages: saved {saved:,} bytes.")


def read_declaration_index(path):
    with path.open("rb") as source:
        if source.peek(2).startswith(b"\x1f\x8b"):
            with gzip.GzipFile(fileobj=source) as expanded:
                return json.load(expanded)
        return json.load(source)


def pack_declaration_index(docs):
    """Pack the validated index for publishing and adapt the pinned doc-gen4 browser loader."""
    path = docs / DECLARATION_INDEX
    loader_path = docs / "declaration-data.js"
    loader = loader_path.read_text()
    original = "const data = await dataListRes.json();"
    replacement = """if (!dataListRes.ok) {
        throw new Error(`Could not load the declaration index: ${dataListRes.status}`);
      }
      const payload = await dataListRes.blob();
      const magic = new Uint8Array(await payload.slice(0, 2).arrayBuffer());
      // An HTTP server may already have decoded the gzip response.
      const body = magic[0] === 0x1f && magic[1] === 0x8b
        ? payload.stream().pipeThrough(new DecompressionStream("gzip"))
        : payload.stream();
      const data = await new Response(body).json();"""
    require(loader.count(original) == 1 or replacement in loader,
            "The pinned doc-gen4 declaration index loader changed.")
    if original in loader:
        loader_path.write_text(loader.replace(original, replacement))
    with path.open("rb") as source:
        if source.peek(2).startswith(b"\x1f\x8b"):
            return
        with tempfile.TemporaryDirectory(dir=path.parent) as temp_dir:
            packed = Path(temp_dir) / path.name
            with packed.open("wb") as target, gzip.GzipFile(
                fileobj=target, filename="", mode="wb", compresslevel=6, mtime=0,
            ) as compressed:
                shutil.copyfileobj(source, compressed)
            saved = path.stat().st_size - packed.stat().st_size
            packed.replace(path)
            print(f"Compressed declaration index: saved {saved:,} bytes.")


def check_output():
    docs = ROOT / "docbuild/.lake/build/doc"
    for name in ("index.html", "search.html", "search.js", "declaration-data.js",
                 "references.html", "references.bib", "find/index.html"):
        require((docs / name).is_file(), f"Missing documentation output: {name}")
    # doc-gen4 uses a .bmp extension for its search index.
    index = read_declaration_index(docs / DECLARATION_INDEX)
    expected_modules = expected_local_modules()
    sources = [ROOT / (module.replace(".", "/") + ".lean") for module in sorted(expected_modules)]
    # Reused doc-gen4 caches can retain removed modules. Dependency docs are allowed.
    stale_modules = sorted(local_modules(index["modules"]) - expected_modules)
    require(not stale_modules,
            f"Obsolete modules in search index: {', '.join(stale_modules)}")
    local_pages = {
        ".".join(page.relative_to(docs).with_suffix("").parts)
        for page in (docs / "CslibFrontier").rglob("*.html") if page.is_file()
    }
    stale_pages = sorted(local_pages - expected_modules)
    require(not stale_pages, f"Obsolete module pages: {', '.join(stale_pages)}")
    for source in sources:
        module = ".".join(source.relative_to(ROOT).with_suffix("").parts)
        require(module in index["modules"], f"Missing module in search index: {module}")
        page = docs / source.relative_to(ROOT).with_suffix(".html")
        require(page.is_file(), f"Missing module page: {module}")
    check_intermediate_modules(docs.parent, expected_modules)
    for name in ("Cslib.Complexity.CookLevin.SAT_npComplete",
                 "Cslib.Complexity.NP_eq_PCP_log",
                 "Cslib.Crypto.OneWay.exists_pseudorandomFunction"):
        require(name in index["declarations"], f"Missing theorem in search index: {name}")
        link = urlsplit(index["declarations"][name]["docLink"])
        page = docs / unquote(link.path)
        anchor = html.escape(unquote(link.fragment), quote=True)
        require(f'id="{anchor}"' in read_api_page(page), f"Missing theorem anchor: {name}")
    check_internal_links(docs)
    print(f"Documentation covers {len(sources)} modules and representative theorem search entries.")


def collect_guide_links(base_url):
    pages = sorted((ROOT / "guide/.lake/build/site/html-multi").rglob("*.html"))
    require(pages, "Missing guide output")
    return sorted({
        href.strip()[len(base_url):]
        for page in pages
        for href in _scan_html_page(page.read_text()).hrefs
        if href.strip().startswith(base_url)
    })


def check_guide_mathlib_links():
    """Check the built guide's links into the published Mathlib documentation.

    The Guide workflow runs this on pull requests that render the guide, where it needs no API
    documentation. The nightly build only warns about these links (`check_internal_links`).
    """
    targets = load_external_targets(ROOT / "docbuild/.lake/build/doc")
    rewrite_guide_dependency_links(ROOT / "guide/.lake/build/site/html-multi", targets)
    links = collect_guide_links(MATHLIB_DOCS_URL)
    broken = {}
    for target in links:
        collect_broken_link(broken, verify_external_doc_target, target, targets, is_guide=True)
    fail_on_broken_links(broken)
    print(f"The guide's {len(links)} links into the Mathlib documentation resolve.")


def check_guide_links():
    """Check the guide's links into this library's API documentation."""
    docs = ROOT / "docbuild/.lake/build/doc"
    anchors = {}
    broken = {}

    def check_target(target):
        path, _, fragment = split_href_target(target)
        rel_path = unquote(path) or "index.html"
        norm = normalize_doc_relpath(rel_path)
        file = resolve_doc_target(docs, norm) if norm is not None else None
        require(file is not None and file.is_file(),
                f"Guide links to a missing documentation page: {path}")
        if fragment:
            require(unquote(fragment) in page_anchors(file, anchors),
                    f"Guide links to a missing documentation anchor: {target}")

    links = collect_guide_links(API_DOCS_URL)
    for target in links:
        collect_broken_link(broken, check_target, target)
    fail_on_broken_links(broken)
    print(f"The guide's {len(links)} links into the API documentation resolve.")


def _scan_candidate_header(text):
    """Single-pass O(n) header scan returning `(upstream_status, (doc, start) | None, closed)`."""
    n = len(text)
    i = 0
    upstream_status = None
    while i < n:
        match = _DOC_SPECIAL_RE.search(text, i)
        if not match:
            return (upstream_status, None, False)
        j = match.start()
        tok = match.group(0)
        if tok == "--":
            nl = text.find("\n", j)
            end = n if nl < 0 else nl
            if upstream_status is None and (j == 0 or text[j - 1] == "\n"):
                m_up = UPSTREAM_MARKER_LINE_RE.match(text, j, end)
                if m_up:
                    upstream_status = m_up.group(1)
                    if upstream_status != "candidate":
                        return (upstream_status, None, nl >= 0)
            i = end + 1 if nl >= 0 else n
        elif tok == '"':
            k = j + 1
            while k < n:
                sm = _STRING_END_RE.search(text, k)
                if not sm:
                    return (upstream_status, None, False)
                if sm.group(0) == "\\":
                    k = sm.end() + 1
                else:
                    k = sm.end()
                    break
            i = k
        else:
            # Block comment (`/- ... -/` or `/-! ... -/`).
            is_mod_doc = j + 2 < n and text[j + 2] == "!"
            depth = 1
            k = j + (3 if is_mod_doc else 2)
            while k < n and depth > 0:
                bm = _BLOCK_COMMENT_TOKEN_RE.search(text, k)
                if not bm:
                    k = n
                    break
                depth += 1 if bm.group(0) == "/-" else -1
                k = bm.end()
            if is_mod_doc:
                if upstream_status != "candidate":
                    return (upstream_status, None, depth == 0)
                return (upstream_status, (text[j:k], j), depth == 0)
            i = k
    return (upstream_status, None, False)


def extract_candidate_module_docstring(text):
    """Return `(docstring, start_offset)` for the first `/-! ... -/` of a `-- upstream: candidate`
    module, or `None` if the module is not marked `-- upstream: candidate` or lacks one.

    Single-pass O(n) scanner over comments/strings so unclosed or repeated `/-!` stays linear.
    """
    _, doc_info, _ = _scan_candidate_header(text)
    return doc_info


def _read_candidate_header_prefix(path):
    """Read just enough of `path` to cover `-- upstream:` and the first closed `/-! ... -/`."""
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        head = fh.read(4096)
        if not head:
            return ""
        status, doc_info, closed = _scan_candidate_header(head)
        if closed and ((status is not None and status != "candidate") or doc_info is not None):
            return head
        return head + fh.read()


def find_pr_chatter_in_text(text, path):
    """Return advisory PR-review-status chatter hits in a `-- upstream: candidate` module docstring."""
    extracted = extract_candidate_module_docstring(text)
    if extracted is None:
        return []
    doc, doc_start = extracted
    lines = None
    hits = []
    seen_lines = set()
    line_no = text.count("\n", 0, doc_start) + 1
    line_pos = 0
    for match in PR_CHATTER_RE.finditer(doc):
        if match.group("local") is None:
            prefix = doc[max(0, match.start() - 80):match.start()]
            if _UPSTREAM_PR_QUALIFIER_RE.search(prefix):
                continue
        line_no += doc.count("\n", line_pos, match.start())
        line_pos = match.start()
        if line_no in seen_lines:
            continue
        seen_lines.add(line_no)
        if lines is None:
            lines = text.splitlines()
        snippet = lines[line_no - 1].strip() if 1 <= line_no <= len(lines) else ""
        hits.append({
            "file": str(path),
            "line": line_no,
            "match": " ".join(match.group(0).split()),
            "snippet": snippet,
        })
    return hits


def pr_chatter_changes(old, new):
    """PR-status chatter hits newly introduced in `new` relative to `old` (by `(match, snippet)`)."""
    hits = []
    for path in sorted(new):
        new_hits = find_pr_chatter_in_text(new[path], path)
        if not new_hits:
            continue
        old_counts = {}
        if path in old:
            for item in find_pr_chatter_in_text(old[path], path):
                key = (item["match"].lower(), item["snippet"])
                old_counts[key] = old_counts.get(key, 0) + 1
        for item in new_hits:
            key = (item["match"].lower(), item["snippet"])
            if old_counts.get(key, 0) > 0:
                old_counts[key] -= 1
                continue
            hits.append(item)
    hits.sort(key=lambda item: (item["file"], item["line"]))
    return hits


def _normalize_pr_chatter_paths(raw_paths, root=None):
    base_root = (ROOT if root is None else root).resolve()
    filters = []
    for raw in raw_paths:
        candidate = Path(raw)
        if candidate.is_absolute():
            rel = candidate.resolve().relative_to(base_root)
        else:
            rel = Path(os.path.normpath(raw))
        posix = rel.as_posix().rstrip("/")
        if posix == "." or posix.startswith("..") or not (
            posix == "CslibFrontier" or posix.startswith("CslibFrontier/")
        ):
            raise ValueError(f"path must lie under CslibFrontier/: {raw}")
        if posix not in filters:
            filters.append(posix)
    return filters


def scan_pr_chatter(root=None, paths=()):
    """Scan `-- upstream: candidate` module docstrings under `CslibFrontier/` for PR chatter."""
    base_root = ROOT if root is None else root
    filters = _normalize_pr_chatter_paths(paths, root=base_root)
    selected = set()
    if filters:
        for rel in filters:
            target = base_root / rel
            if target.is_file():
                if target.suffix == ".lean":
                    selected.add(target)
            elif target.is_dir():
                selected.update(target.rglob("*.lean"))
            else:
                raise ValueError(f"path not found: {rel}")
    else:
        lib_dir = base_root / "CslibFrontier"
        if lib_dir.is_dir():
            selected.update(lib_dir.rglob("*.lean"))
    hits = []
    for file_path in sorted(selected):
        rel = file_path.relative_to(base_root).as_posix()
        text = _read_candidate_header_prefix(file_path)
        hits.extend(find_pr_chatter_in_text(text, rel))
    hits.sort(key=lambda item: (item["file"], item["line"]))
    return hits


def _pr_chatter_git_sources(base_ref, head_ref, filters, root=None):
    base_root = ROOT if root is None else root

    def git(*args):
        return subprocess.run(
            ["git", *args],
            cwd=base_root,
            capture_output=True,
            text=True,
            check=True,
            timeout=GIT_TIMEOUT_SECONDS,
        ).stdout

    def resolve_commit(ref):
        return git("rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}").strip()

    resolved_base = resolve_commit(base_ref)
    resolved_target = resolve_commit(head_ref or "HEAD")
    mb = subprocess.run(
        ["git", "merge-base", resolved_base, resolved_target],
        cwd=base_root, capture_output=True, text=True, timeout=GIT_TIMEOUT_SECONDS,
    )
    base = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else resolved_base
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base]
    if head_ref:
        head_commit = resolved_target
        diff_args.append(head_commit)
    else:
        head_commit = None
    diff_args += ["--", "CslibFrontier/"]
    changed = git(*diff_args).split("\0")
    files = [
        (status, path)
        for status, path in zip(changed[0::2], changed[1::2])
        if path.endswith(".lean") and (
            not filters or any(path == f or path.startswith(f + "/") for f in filters)
        )
    ]
    old = {path: git("show", f"{base}:{path}") for status, path in files if status != "A"}
    if head_commit:
        new = {path: git("show", f"{head_commit}:{path}") for status, path in files if status != "D"}
    else:
        new = {
            path: (base_root / path).read_text(encoding="utf-8", errors="replace")
            for status, path in files if status != "D"
        }
    return old, new


def report_pr_chatter(*, base=None, ref=None, paths=(), github=False, root=None):
    """Print an advisory report of PR-status chatter in `-- upstream: candidate` module docstrings."""
    base_root = ROOT if root is None else root
    filters = _normalize_pr_chatter_paths(paths, root=base_root)
    if base:
        old, new = _pr_chatter_git_sources(base, ref, filters, root=base_root)
        hits = pr_chatter_changes(old, new)
    else:
        hits = scan_pr_chatter(root=base_root, paths=filters)

    lines = [
        "### Module docstring PR-chatter notice (advisory)\n\n"
        f"{len(hits)} `-- upstream: candidate` module docstring hit(s) referencing PR review/merge "
        "status; keep upstream-candidate docstrings timeless (policy/taste.md).\n"
    ]
    for item in hits:
        lines.append(
            f'- `{item["file"]}:{item["line"]}` (`{item["match"]}`): {item["snippet"]}'
        )
    report = "\n".join(lines) + "\n"
    print(report, end="")
    if github and hits and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)
    if github:
        for item in hits:
            msg = (
                f"`{item['file']}:{item['line']}` module docstring mentions PR/review status "
                f"(`{item['match']}`). Keep `-- upstream: candidate` docstrings free of transient "
                "PR-review chatter (policy/taste.md)."
            )
            print(
                f"::notice file={_escape_github(item['file'], prop=True)},line={item['line']},"
                f"title={_escape_github('Module docstring PR-status chatter', prop=True)}::"
                f"{_escape_github(msg)}"
            )
    return hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config-only", action="store_true",
                        help="check pins before invoking Lake; do not require built documentation")
    parser.add_argument(
        "--allow-toolchain-lag", action="store_true",
        help="with --config-only, emit a warning instead of failing when docbuild/guide "
             "lean-toolchain lags the root lean-toolchain (for bump/next while release-day tags "
             "are pending)",
    )
    parser.add_argument("--prepare-cache", action="store_true",
                        help="prune non-marker files and obsolete local modules before doc build")
    parser.add_argument("--discard-corrupt", action="store_true",
                        help="with --prepare-cache, discard corrupt cached DB/markers instead of failing")
    parser.add_argument("--checkpoint-cache", action="store_true",
                        help="truncate-checkpoint api-docs.db WAL before caching")
    parser.add_argument("--trim", action="store_true",
                        help="externalize dependency pages, compact HTML and trim declaration data before checking")
    parser.add_argument("--trim-only", action="store_true",
                        help="externalize dependency pages, compact HTML and trim declaration data without checking")
    parser.add_argument("--pack-api-pages", action="store_true",
                        help="pack API declaration HTML before checking the assembled site")
    parser.add_argument("--pack-search-index", action="store_true",
                        help="gzip the validated index for publishing after checking the assembled site")
    parser.add_argument("--guide", action="store_true",
                        help="also check the built guide's links into the built documentation")
    parser.add_argument("--guide-mathlib-links", action="store_true",
                        help="check only the built guide's links into the published Mathlib "
                             "documentation; needs no built API documentation")
    parser.add_argument("--pr-chatter", action="store_true",
                        help="advisory check for PR-review-status chatter in `-- upstream: candidate` module docstrings (always exits 0)")
    parser.add_argument("--base",
                        help="with --pr-chatter, report only newly introduced chatter since this Git revision")
    parser.add_argument("--ref",
                        help="with --pr-chatter --base, inspect this committed revision instead of the working tree")
    parser.add_argument("--path", action="append", default=[],
                        help="with --pr-chatter, restrict scan to a file or directory under CslibFrontier/ (repeatable)")
    parser.add_argument("--github", action="store_true",
                        help="with --pr-chatter, write the job summary and ::notice annotations")
    args = parser.parse_args()
    if not args.pr_chatter and (args.base or args.ref or args.path or args.github):
        parser.error("--base, --ref, --path, and --github require --pr-chatter")
    if args.ref and not args.base:
        parser.error("--ref requires --base")
    if args.allow_toolchain_lag and not args.config_only:
        parser.error("--allow-toolchain-lag requires --config-only")
    if args.trim_only and (args.pack_api_pages or args.pack_search_index):
        parser.error("--pack-api-pages and --pack-search-index pack the checked site; "
                     "they cannot be combined with --trim-only")
    try:
        if args.pr_chatter:
            report_pr_chatter(
                base=args.base, ref=args.ref, paths=args.path, github=args.github,
            )
            return
        if args.allow_toolchain_lag:
            lagging = check_config(allow_toolchain_lag=True)
        else:
            check_config()
            lagging = []
        if args.config_only:
            if lagging:
                root_tc = (ROOT / "lean-toolchain").read_text().strip()
                details = ", ".join(f"{proj} ({gen} at {tc})" for proj, gen, tc in lagging)
                msg = (
                    f"Root lean-toolchain is {root_tc}, while {details} still lag "
                    "(pending upstream generator tags)."
                )
                print(f"::warning title=Documentation pins lagging::{_escape_github(msg)}")
            else:
                print("Documentation configuration is consistent.")
        elif args.prepare_cache:
            prepare_cache(discard_corrupt=args.discard_corrupt)
        elif args.checkpoint_cache:
            checkpoint_cache()
        elif args.trim_only:
            trim_output()
        elif args.guide_mathlib_links:
            check_guide_mathlib_links()
        else:
            if args.trim:
                trim_output()
            if args.pack_api_pages:
                pack_api_pages(ROOT / "docbuild/.lake/build/doc")
            check_output()
            if args.guide:
                check_guide_links()
            if args.pack_search_index:
                pack_declaration_index(ROOT / "docbuild/.lake/build/doc")
    except (
        OSError,
        ValueError,
        KeyError,
        StopIteration,
        sqlite3.Error,
        subprocess.CalledProcessError,
        subprocess.TimeoutExpired,
    ) as error:
        parser.exit(1, f"Documentation check failed: {error}\n")


if __name__ == "__main__":
    main()
