#!/usr/bin/env python3
"""Check documentation pins, module/search coverage and the guide's links (Python 3.11+)."""

import argparse
from contextlib import closing
import gzip
import html
import json
from pathlib import Path
import posixpath
import re
import shutil
import sqlite3
import tempfile
import tomllib
from urllib.parse import quote, unquote, urlsplit
import urllib.request


ROOT = Path(__file__).resolve().parents[1]
LOCAL_DOC_ROOTS = ("CslibFrontier", "Cslib")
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
    "./CslibFrontier.html",
    "./Cslib/",
    "./Cslib.html",
)
# Where the guide and trimmed API docs link declarations.
API_DOCS_URL = "https://www.cslib.io/cslib-frontier/"
API_DOCS_PATH = urlsplit(API_DOCS_URL).path  # "/cslib-frontier/"
MATHLIB_DOCS_URL = "https://leanprover-community.github.io/mathlib4_docs/"
PUBLISHED_INDEX_URL = f"{MATHLIB_DOCS_URL}declarations/declaration-data.bmp"
EXTERNAL_TARGETS_FILE = "external-doc-targets.json"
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
HREF_RE = re.compile(r'href="([^"]*)"')
TAG_HREF_RE = re.compile(r'<(?!base\b)[a-zA-Z][^>]*?\bhref="([^"]*)"', re.IGNORECASE)
REL_URL_ATTR_RE = re.compile(r'\b(href|src)="([^"]*)"')
BASE_HREF_RE = re.compile(r'<base\b[^>]*?\bhref="([^"]*)"', re.IGNORECASE)
NON_MARKUP_RE = re.compile(
    r'<!--.*?-->|<(script|style)\b[^>]*>.*?</\1>',
    re.IGNORECASE | re.DOTALL,
)
ID_ATTR_RE = re.compile(r'id="([^"]*)"')
EMPTY_INSTANCES_FOR_RE = re.compile(
    r'<details id="instances-for-list-([^"]*)" class="instances-for-list">'
    r'<summary>Instances [Ff]or</summary><ul class="instances-for-enum"></ul></details>'
)
ES6_POLYFILL_SCRIPT_RE = re.compile(
    r'<script defer="true" src="https://cdnjs\.cloudflare\.com/polyfill/v3/polyfill\.min\.js\?features=es6"></script>'
)
MATHJAX_SCRIPT_RE = re.compile(
    r'<script defer="true" src="[^"]*mathjax-config\.js"></script>'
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
    '<span class="fn">': '<u class=f>',
    '<span class="name">': '<u class=n>',
    '<span class="decl_args">': '<u class=a>',
    '<span class="impl_arg">': '<u class=i>',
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
COMPACT_CSS_MARKER = "/* cslib-frontier:compact-docgen */"
COMPACT_CSS_BLOCK = (
    f"\n{COMPACT_CSS_MARKER}\n"
    "u.f,u.n,u.a,u.i{text-decoration:none}\n"
    "u.f{display:inline-block;text-indent:-1ex;padding-left:1ex;white-space:pre-wrap;"
    "vertical-align:top;--fn:1;transition:background-color 100ms ease-in-out}\n"
    "u.f u.f{--fn:2}u.f u.f u.f{--fn:3}u.f u.f u.f u.f{--fn:4}"
    "u.f u.f u.f u.f u.f{--fn:5}u.f u.f u.f u.f u.f u.f{--fn:6}"
    "u.f u.f u.f u.f u.f u.f u.f{--fn:7}u.f u.f u.f u.f u.f u.f u.f u.f{--fn:8}\n"
    ".def u.f:hover,.instance u.f:hover{background-color:hsla(var(--def-color-hsl-angle),61%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--def-color-hsl-angle),61%,calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));"
    "border-radius:5px}\n"
    ".theorem u.f:hover{background-color:hsla(var(--theorem-color-hsl-angle),62%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--theorem-color-hsl-angle),62%,calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));"
    "border-radius:5px}\n"
    ".axiom u.f:hover,.opaque u.f:hover{background-color:hsla(var(--axiom-and-constant-color-hsl-angle),"
    "94%,calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--axiom-and-constant-color-hsl-angle),94%,"
    "calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));border-radius:5px}\n"
    ".structure u.f:hover,.inductive u.f:hover,.class u.f:hover{background-color:"
    "hsla(var(--structure-and-inductive-color-hsl-angle),98%,"
    "calc(var(--starting-percentage) - 5%*var(--fn)));box-shadow:0 0 0 1px "
    "hsla(var(--structure-and-inductive-color-hsl-angle),98%,"
    "calc(var(--starting-percentage) - 5%*(var(--fn) + 1)));border-radius:5px}\n"
    "u.a,.dt .decl_parent{font-weight:normal}\n"
    "u.i{color:var(--text-color);white-space:normal;font-style:italic;"
    "transition:opacity 300ms ease-in}\n"
    ":is(.decl_header,.dh,.constructor,.structure_field_info):not(:hover) u.i{"
    "opacity:30%;transition:opacity 1000ms ease-out}\n"
    ".dk,.dn{font-weight:bold}\n"
    '.dn{overflow-wrap:break-word}.dn::after{content:"\\A";white-space:pre}\n'
    ".decl.sorried .dn{text-decoration:underline wavy #cca733}\n"
    ".bw{word-break:break-all}:is(.break_within,.bw) :is(.name,u.n){word-break:normal}\n"
    ".dh{text-indent:-8ex;padding-left:8ex;font-size:92%;font-family:'JuliaMono',monospace}\n"
    ".dt{margin-top:2px;margin-left:4ex}\n"
    ".nl{overflow-wrap:break-word}.internal_nav .nl{text-indent:-2ex;padding-left:2ex}\n"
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


def require(condition, message):
    if not condition:
        raise ValueError(message)


LOCKED_KEYS = ("type", "url", "rev", "subDir")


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
    require((ROOT / project / "lean-toolchain").read_text().strip() == toolchain,
            f"{label} toolchain differs from the library")
    config = tomllib.loads((ROOT / project / "lakefile.toml").read_text())
    generator = next(p for p in config["require"] if p["name"] == generator_name)
    require(generator["rev"] == toolchain.rsplit(":", 1)[-1],
            f"{generator_name} tag must match the Lean version")
    require(packages[generator_name]["inputRev"] == generator["rev"],
            f"{label} lockfile has a stale {generator_name} tag")
    return packages


def check_config():
    root_manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    docs_packages = check_project("docbuild", "Documentation", "doc-gen4",
                                  root_manifest["packages"], toolchain)
    guide_packages = check_project("guide", "Guide", "verso", root_manifest["packages"], toolchain)
    # Both projects check out their packages into the library's .lake/packages.
    for name in sorted(docs_packages.keys() & guide_packages.keys()):
        for key in LOCKED_KEYS:
            require(docs_packages[name].get(key) == guide_packages[name].get(key),
                    f"Guide and documentation lockfiles differ for {name}: {key}")
    require((ROOT / "docbuild/docs/references.bib").read_bytes()
            == (ROOT / "references.bib").read_bytes(),
            "Documentation bibliography differs from references.bib")
    # scripts/check_hygiene.py checks the bibliography's keys.


def local_modules(names):
    return {name for name in names if name == "CslibFrontier" or name.startswith("CslibFrontier.")}


def expected_local_modules():
    sources = [ROOT / "CslibFrontier.lean", *sorted((ROOT / "CslibFrontier").rglob("*.lean"))]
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


def strip_non_markup(text):
    return NON_MARKUP_RE.sub("", text)


def effective_page_dir(rel_page, markup):
    """Return the directory against which browsers resolve relative links on `rel_page`."""
    page_dir = posixpath.dirname(rel_page)
    head_end = markup.lower().find("</head>")
    head = markup[:head_end] if head_end != -1 else markup[:4096]
    base_match = BASE_HREF_RE.search(head)
    if base_match is None:
        return page_dir
    split = urlsplit(html.unescape(base_match.group(1)))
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


def page_anchors(page_path, cache=None):
    if cache is not None and page_path in cache:
        return cache[page_path]
    anchors = {html.unescape(i) for i in ID_ATTR_RE.findall(page_path.read_text())}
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
        text = page.read_text()
        if 'data-site-shell="home"' in text:
            continue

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
                    raise ValueError(f"Broken dependency link in {rel_page}: {display_path}")
            else:
                require(norm in published_targets["pages"],
                        f"Broken dependency link in {rel_page}: {display_path}")
                target_norm, target_fragment = norm, None
            query_suffix = f"?{query}" if query is not None else ""
            frag_suffix = f"#{target_fragment}" if target_fragment else ""
            rewritten = f"{MATHLIB_DOCS_URL}{target_norm}{query_suffix}{frag_suffix}"
            return f'href="{html.escape(rewritten, quote=True)}"'

        def replace_href(match):
            raw_href = match.group(1)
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

        updated = HREF_RE.sub(replace_href, text)
        if updated != text:
            page.write_text(updated)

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


def sanitize_dependency_code_links(docs, modules=(), pruned_pages=()):
    if not docs.is_dir():
        return
    page_to_module = {module.replace(".", "/") + ".html": module for module in modules}
    for page in sorted(docs.rglob("*.html")):
        if not page.is_file():
            continue
        rel_page = page.relative_to(docs).as_posix()
        if (
            rel_page in ("CslibFrontier.html", "navbar.html", "404.html")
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
    if COMPACT_CSS_MARKER not in css:
        style_path.write_text(css.rstrip("\n") + COMPACT_CSS_BLOCK)
    return True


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
    r'|<!--.*?-->|<(?:script|style)\b[^>]*>.*?</(?:script|style)>|(<[a-zA-Z][^>]*>)',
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
                out.append(replacement)
                pos = match.end()
                stack.append("</u>")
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


def compact_docgen_page(rel_page, text, *, alias_classes=False, instances_for=None):
    """Apply lossless, link-preserving HTML compaction to a generated doc-gen4 page."""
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

    def rewrite_tag(match):
        tag = match.group(1)
        if tag is None:
            return match.group(0)
        if shorten_urls and ('href="' in tag or 'src="' in tag):
            def repl_attr(attr_match):
                attr, val = attr_match.group(1), attr_match.group(2)
                short = shorten_relative_attr(rel_page, attr, val, page_dir=page_dir)
                return f'{attr}="{short}"' if short is not None else attr_match.group(0)
            tag = REL_URL_ATTR_RE.sub(repl_attr, tag)
        if alias_classes and 'class="' in tag:
            tag = COMPACT_CLASS_RE.sub(lambda m: COMPACT_CLASS_MAP[m.group(1)], tag)
        return tag

    updated = TAG_OR_SKIP_RE.sub(rewrite_tag, updated)
    if alias_classes:
        updated = compact_docgen_spans(updated)
    return updated


def compact_docgen_site(docs, instances_for=None):
    """Compact generated local doc-gen4 HTML pages in place; return (before, after, pages)."""
    if not docs.is_dir():
        return (0, 0, 0)
    alias_classes = ensure_compact_css(docs)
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
            rel_page, text, alias_classes=alias_classes, instances_for=instances_for,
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
    index_path = docs / "declarations/declaration-data.bmp"
    require(index_path.is_file(), "Missing documentation output: declarations/declaration-data.bmp")
    index = json.loads(index_path.read_text())
    modules = index["modules"]
    kept_modules = {
        module for module in modules
        if module.split(".", 1)[0] in LOCAL_DOC_ROOTS
    }
    pruned_modules = set(modules) - kept_modules
    pruned_pages = {module.replace(".", "/") + ".html" for module in pruned_modules}

    sanitize_dependency_code_links(docs, modules, pruned_pages)
    rewrite_external_dependency_links(docs, index, pruned_pages)

    for rel_page in sorted(pruned_pages):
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


def check_internal_links(docs):
    pages = sorted(page for page in docs.rglob("*.html") if page.is_file())
    checked_targets = {}
    external_targets = load_external_targets(docs)
    site_path_root = API_DOCS_PATH.rstrip("/")
    for page in pages:
        rel_page = page.relative_to(docs).as_posix()
        markup = strip_non_markup(page.read_text())
        base_dir = effective_page_dir(rel_page, markup)
        for raw in TAG_HREF_RE.findall(markup):
            unescaped = html.unescape(raw)
            if unescaped.startswith(MATHLIB_DOCS_URL):
                verify_external_doc_target(
                    unescaped[len(MATHLIB_DOCS_URL):],
                    external_targets, context_page=rel_page,
                )
                continue
            if unescaped.startswith(API_DOCS_URL):
                path_part, _, _ = split_href_target(unescaped[len(API_DOCS_URL):])
                rel_target = unquote(path_part) or "index.html"
                norm = normalize_doc_relpath(rel_target)
            elif unescaped == site_path_root or unescaped.startswith(API_DOCS_PATH):
                suffix = unescaped[len(API_DOCS_PATH):] if unescaped.startswith(API_DOCS_PATH) else ""
                path_part, _, _ = split_href_target(suffix)
                rel_target = unquote(path_part) or "index.html"
                norm = normalize_doc_relpath(rel_target)
            else:
                norm = resolve_relative_href(rel_page, unescaped, base_dir=base_dir)
                if norm is None:
                    continue
                rel_target = norm
            if norm is None:
                raise ValueError(f"Broken internal link in {rel_page}: {rel_target}")
            exists = checked_targets.get(norm)
            if exists is None:
                exists = is_published_doc_file(docs, norm)
                checked_targets[norm] = exists
            require(exists, f"Broken internal link in {rel_page}: {norm}")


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


def check_output():
    docs = ROOT / "docbuild/.lake/build/doc"
    for name in ("index.html", "search.html", "search.js", "declaration-data.js",
                 "references.html", "references.bib", "find/index.html"):
        require((docs / name).is_file(), f"Missing documentation output: {name}")
    # doc-gen4 uses a .bmp extension for its JSON search index.
    index = json.loads((docs / "declarations/declaration-data.bmp").read_text())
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
        require(f'id="{anchor}"' in page.read_text(), f"Missing theorem anchor: {name}")
    check_internal_links(docs)
    print(f"Documentation covers {len(sources)} modules and representative theorem search entries.")


def check_guide_links():
    docs = ROOT / "docbuild/.lake/build/doc"
    pages = sorted((ROOT / "guide/.lake/build/site/html-multi").rglob("*.html"))
    require(pages, "Missing guide output")
    local_link_re = re.compile(r'<[a-zA-Z][^>]*?\bhref="' + re.escape(API_DOCS_URL) + r'([^"]*)"')
    external_link_re = re.compile(
        r'<[a-zA-Z][^>]*?\bhref="' + re.escape(MATHLIB_DOCS_URL) + r'([^"]*)"'
    )
    anchors = {}
    local_links = set()
    external_links = set()
    for page in pages:
        markup = strip_non_markup(page.read_text())
        local_links.update(html.unescape(target) for target in local_link_re.findall(markup))
        external_links.update(html.unescape(target) for target in external_link_re.findall(markup))
    for target in sorted(local_links):
        path, _, fragment = split_href_target(target)
        rel_path = unquote(path) or "index.html"
        norm = normalize_doc_relpath(rel_path)
        file = resolve_doc_target(docs, norm) if norm is not None else None
        require(file is not None and file.is_file(),
                f"Guide links to a missing documentation page: {path}")
        if fragment:
            if file not in anchors:
                ids = re.findall(r'id="([^"]*)"', file.read_text())
                anchors[file] = {html.unescape(i) for i in ids}
            require(unquote(fragment) in anchors[file],
                    f"Guide links to a missing documentation anchor: {target}")
    external_targets = load_external_targets(docs)
    for target in sorted(external_links):
        verify_external_doc_target(
            target, external_targets, is_guide=True,
        )
    total_links = len(local_links) + len(external_links)
    print(f"The guide's {total_links} links into the documentation resolve.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config-only", action="store_true",
                        help="check pins before invoking Lake; do not require built documentation")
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
    parser.add_argument("--guide", action="store_true",
                        help="also check the built guide's links into the built documentation")
    args = parser.parse_args()
    try:
        check_config()
        if args.config_only:
            print("Documentation configuration is consistent.")
        elif args.prepare_cache:
            prepare_cache(discard_corrupt=args.discard_corrupt)
        elif args.checkpoint_cache:
            checkpoint_cache()
        elif args.trim_only:
            trim_output()
        else:
            if args.trim:
                trim_output()
            check_output()
            if args.guide:
                check_guide_links()
    except (OSError, ValueError, KeyError, StopIteration, sqlite3.Error) as error:
        parser.exit(1, f"Documentation check failed: {error}\n")


if __name__ == "__main__":
    main()
