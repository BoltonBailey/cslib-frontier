# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Render maintained Markdown manuals as workflow pages and collect their search entries."""
from __future__ import annotations

import html
from pathlib import Path
import re
from urllib.parse import quote, unquote, urlsplit

if __package__:
    from .check_docs import API_DOCS_URL
    from .site_pages import clean_html_text, doc_exists, esc, resolve_verified_decl_url
else:
    from check_docs import API_DOCS_URL
    from site_pages import clean_html_text, doc_exists, esc, resolve_verified_decl_url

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
            buf.append("|" if s[i + 1] == "|" else s[i:i + 2])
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
    def alignment(cell: str) -> str:
        if not cell.endswith(":"):
            return ""
        return "center" if cell.startswith(":") else "right"

    return [alignment(cell) for cell in split_table_row(sep_line)]


def strip_markdown_inline(text: str) -> str:
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    cleaned = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", r"\1", cleaned)
    cleaned = cleaned.replace("`", "").replace("**", "")
    return " ".join(cleaned.split())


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
        if cells[:2] == ["Assumption", "Status"]:
            in_table = True
            continue
        if not in_table or TABLE_SEP_RE.match(stripped):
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
            end = text.find(")", gt + 1) if gt >= 0 else -1
            if end == -1:
                out.append("[")
                i = lb + 1
                continue
            url = text[k + 1:gt].strip()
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


def closes_fence(match: re.Match[str] | None, marker: str) -> bool:
    return match is not None and match.group(1).startswith(marker)


def render_fence(
    lines: list[str], start: int, opening: re.Match[str], indent: int = 0,
) -> tuple[str, int]:
    """Render one fenced block, stripping the list indentation when nested."""
    info = opening.group(2).split()
    cls = f' class="language-{esc(info[0])}"' if info else ""
    code = []
    i = start + 1
    while i < len(lines):
        line = lines[i]
        i += 1
        if closes_fence(FENCE_RE.match(line), opening.group(1)):
            break
        code.append(line[indent:])
    return f"<pre><code{cls}>{esc(chr(10).join(code))}</code></pre>", i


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
            if closes_fence(fm, fence):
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
                code, i = render_fence(block_lines, i, fm)
                out.append(code)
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
                    extra = {
                        "CAUTION": " csf-callout-caution",
                        "WARNING": " csf-callout-warn",
                        "TIP": " csf-callout-tip",
                    }.get(kind, "")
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
                styles = [
                    f' style="text-align:{aligns[idx]}"' if idx < len(aligns) and aligns[idx] else ""
                    for idx in range(len(headers))
                ]
                rows_html: list[str] = []
                is_assumption_tbl = assumption_lookup is not None and headers[:2] == ["Assumption", "Status"]
                while i < n and block_lines[i].strip().startswith("|"):
                    cells = split_table_row(block_lines[i])
                    row_attr = ""
                    tds: list[str] = []
                    for idx, style in enumerate(styles):
                        val = cells[idx] if idx < len(cells) else ""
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
                    f'<th scope="col"{style}>{inline(h)}</th>'
                    for h, style in zip(headers, styles)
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
                    i += 1
                    while i < n and not block_lines[i].strip():
                        i += 1
                    if i == n:
                        break
                    nxt = block_lines[i]
                    if len(nxt) - len(nxt.lstrip(" ")) <= base_indent:
                        break
                    continue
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
                    code, i = render_fence(block_lines, i, fm, cur_indent)
                    sub_chunks.append(code)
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
