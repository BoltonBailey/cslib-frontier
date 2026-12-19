# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""HTML and local link helpers used across the assembled documentation site."""
from __future__ import annotations

import html
from pathlib import Path
import posixpath
import re
from urllib.parse import unquote

ID_ATTR_RE = re.compile(r'id="([^"]*)"')
TITLE_RE = re.compile(r"<title>(.*?)</title>", re.IGNORECASE | re.DOTALL)


def esc(text: object) -> str:
    return html.escape(str(text), quote=True)


def clean_html_text(fragment: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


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


def guide_pages(docs: Path) -> list[Path]:
    """Use the same public guide pages for the search index and shared navigation."""
    guide = docs / "guide"
    return [
        page for page in sorted(guide.rglob("*.html"))
        if not any(p.startswith("-") or p == "find" for p in page.relative_to(guide).parts)
    ]


def extract_page_title(page: Path) -> str:
    content = page.read_text(encoding="utf-8")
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
