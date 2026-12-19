# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Discover subsite entries and build the core and textbook search indexes."""
from __future__ import annotations

import html
import json
from pathlib import Path
import posixpath
import re
from urllib.parse import quote, unquote, urlsplit

if __package__:
    from .site_pages import (
        clean_html_text, discover_subsite_pages, doc_exists, extract_page_title,
        guide_pages, resolve_verified_decl_url,
    )
else:
    from site_pages import (
        clean_html_text, discover_subsite_pages, doc_exists, extract_page_title,
        guide_pages, resolve_verified_decl_url,
    )

GUIDE_CHAPTER_ORDER: tuple[tuple[str, str], ...] = (
    ("First-Steps", "First Steps"),
    ("SQL-Query-Semantics", "SQL Query Semantics"),
    ("NP-Completeness", "NP-Completeness"),
    ("Unweighted-Graph-Matching", "Graph Matching"),
    ("Streaming-and-Sketching", "Streaming & Sketching"),
    ("First-Order-Logic-with-Operators", "FO Logic & Operators"),
)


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


def base_class_label(title: str) -> str:
    """Strip an optional trailing `' (decl)'` suffix from a complexity-class search title."""
    cleaned = " ".join(title.split())
    if cleaned.endswith(")") and " (" in cleaned:
        return cleaned.rsplit(" (", 1)[0].strip()
    return cleaned


def object_rows(rows: object) -> list[dict]:
    return [row for row in rows if isinstance(row, dict)] if isinstance(rows, list) else []


def read_search_rows(path: Path) -> list[dict]:
    """Ignore missing or malformed optional subsite indexes and non-object rows."""
    if not path.is_file():
        return []
    try:
        rows = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return []
    return object_rows(rows)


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
    for row in read_search_rows(idx_file):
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
    for html_page in guide_pages(docs):
        rel = html_page.relative_to(docs).as_posix()
        parts = rel.split("/")
        title = extract_page_title(html_page)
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


DROPIN_KIND_MAP = {
    alias: kind
    for kind, aliases in {
        "Result": ("result", "results", "theorem", "standard", "standards"),
        "Guide": ("guide", "chapter", "tutorial"),
        "Class": ("class", "classes", "complexity-class", "separation", "inclusion"),
        "Assumption": ("assumption", "assumptions", "crypto-assumption", "hardness-assumption"),
        "Textbook": ("textbook", "textbooks", "book", "audit"),
        "Map": (
            "map", "maps", "problem", "reduction", "encoding", "crypto-scheme", "algorithm",
            "data-structure", "model", "blueprint", "errata",
        ),
        "Playground": ("playground", "playgrounds", "sandbox", "demo"),
        "Workflow": ("workflow", "workflows", "manual", "procedure"),
        "Page": ("page", "pages", "observatory", "stats"),
    }.items()
    for alias in aliases
}
SUBSITE_KINDS = {
    "maps": "Map", "playground": "Playground", "class-inclusions": "Class",
    "guide": "Guide", "viz": "Result",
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

    def add(title: str, kind: str, subtitle: str, url: str, keywords: str = "") -> bool:
        norm_url = normalize_search_url(url)
        clean_title = " ".join(title.split())
        if not clean_title or norm_url is None:
            return False
        if not doc_exists(docs, norm_url):
            return False
        if kind == "Page":
            canon_url = canonical_page_url(norm_url)
            if canon_url in seen_page_urls:
                return False
            seen_page_urls.add(canon_url)
        key = (kind, clean_title, norm_url)
        if key in seen:
            return False
        seen.add(key)
        entry = {
            "title": clean_title,
            "kind": kind,
            "subtitle": " ".join(subtitle.split())[:180],
            "url": norm_url,
            "keywords": " ".join(keywords.split())[:220],
        }
        items.append(entry)
        return True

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

    # 2–3. Checked guide and maintained workflow pages and sections
    for kind, entries in (("Guide", guide_items), ("Workflow", workflow_items)):
        for entry in entries:
            add(entry["title"], kind, entry["subtitle"], entry["url"], entry.get("keywords", ""))

    # 4. Drop-in `<subsite>/search-index.json` files (used by `/maps/`, `/playground/`, etc.)
    dropin_class_titles: set[str] = set()
    dropin_assumption_titles: set[str] = set()
    dropin_standard_urls: set[str] = set()
    for idx_file in sorted(docs.glob("*/search-index.json")):
        default_kind = SUBSITE_KINDS.get(idx_file.parent.name, "Page")
        for row in read_search_rows(idx_file):
            canonical_kind, extra_kw = normalize_dropin_kind(row.get("kind"), default_kind)
            kw_str = coerce_keywords(row.get("keywords"))
            combined_kw = f"{kw_str} {extra_kw}".strip() if extra_kw else kw_str
            row_title = " ".join(str(row.get("title", "")).split())
            if not add(row_title, canonical_kind, str(row.get("subtitle", "")),
                       str(row.get("url", "")), combined_kw):
                continue
            if canonical_kind == "Class":
                dropin_class_titles.update((row_title, base_class_label(row_title)))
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
    results = (viz_results_data or {}).get("results", {}).get("results")
    for r in object_rows(results):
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
        add(title, "Result", subtitle, target_url, f"{rid} {' '.join(bib_keys)} {short_thms}")

    # 8b. Formalized cryptographic standards (`viz/standards.html`)
    if viz_standards_data and doc_exists(docs, "viz/standards.html"):
        std_rows = viz_standards_data.get("standards", {}).get("standards", [])
        for s in object_rows(std_rows):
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
        books = viz_textbooks_data.get("textbooks", {}).get("books")
        for book in object_rows(books):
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
                    url = f"viz/textbooks.html#book={quote(bkey, safe='')}"
                    if item_str:
                        url += f"&q={quote(item_str, safe='')}"
                else:
                    url = "viz/textbooks.html"
                kw_thms = " ".join(str(t) for t in (thms or [])[:3])
                add(label, "Textbook", f"{status} · {btitle}", url, kw_thms)

    return items


def write_search_indexes(docs: Path, items: list[dict[str, str]]) -> tuple[int, int]:
    """Keep textbook rows in a separate optional index and return both counts."""
    def write(path: Path, rows: list[dict[str, str]]) -> None:
        path.write_text(json.dumps(rows, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")

    core, textbooks = [], []
    for item in items:
        target = textbooks if item["kind"] == "Textbook" else core
        target.append(item)
    write(docs / "site-search.json", core)
    path = docs / "site-search-textbooks.json"
    if textbooks:
        write(path, textbooks)
    elif path.is_file() or path.is_symlink():
        path.unlink()
    return len(core), len(textbooks)
