# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Shared pure-stdlib helpers for standalone `tools/viz/` HTML page builders."""

from __future__ import annotations

import argparse
from collections.abc import Iterable
import datetime as dt
import html
import json
from pathlib import Path
import re
import shutil
import subprocess

import history as h

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "site"
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
SITE_AREAS = [*h.AREAS, h.OTHER]

_DATA_SCRIPT_RE = re.compile(r'<script id="data" type="application/json">(.*?)</script>', re.S)
_SHELL = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{description}">
<link rel="stylesheet" href="viz.css">
{inline_css}
</head><body>
<main>
{body}
</main>
<script id="data" type="application/json">{data}</script>
<script src="viz.js"></script>
<script src="{script}"></script>
</body></html>
"""


def safe_json(obj: object) -> str:
    """Serialize JSON safely for inline `<script>` embedding."""
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


def truncate(text: str, limit: int) -> str:
    cleaned = text.strip()
    if len(cleaned) <= limit:
        return cleaned
    return cleaned[: limit - 1].rstrip(" ,;:") + "…"


def git_head_meta(repo: Path, *, fallback_sha: str = "0" * 40) -> tuple[str, int]:
    """Return `(sha, unix_commit_time)` from git HEAD, falling back cleanly."""
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo), "log", "-1", "--format=%H %ct"],
            stderr=subprocess.DEVNULL, text=True, timeout=5,
        ).strip()
        parts = out.split()
        if len(parts) == 2 and parts[1].isdigit():
            return parts[0], int(parts[1])
    except (OSError, subprocess.SubprocessError, ValueError):
        pass
    return fallback_sha, int(dt.datetime.now(dt.timezone.utc).timestamp())


def resolve_repo_root(hint: Path) -> Path:
    """Resolve the git repository root from a hint path (or fall back to `hint`)."""
    hint = hint.resolve()
    try:
        out = subprocess.check_output(
            ["git", "-C", str(hint), "rev-parse", "--show-toplevel"],
            stderr=subprocess.DEVNULL, text=True, timeout=5,
        ).strip()
        if out:
            return Path(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return hint


def _prepare_page(
    out_dir: Path, repo_root: Path, assets: Iterable[str], *,
    sha: str | None = None, timestamp: int | None = None, repo_url: str = DEFAULT_REPO_URL,
    lean: bool = False, prs: bool = False, agents: bool = False, stats: bool = False,
    fallback_sha: str = "0" * 40,
) -> tuple[Path, dict]:
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    for asset in assets:
        src = ASSETS / asset
        if src.is_file():
            shutil.copyfile(src, out_dir / asset)
    head_sha, head_ts = git_head_meta(repo_root, fallback_sha=fallback_sha)
    meta = {
        "sha": sha or head_sha, "time": timestamp if timestamp is not None else head_ts,
        "repoUrl": repo_url, "apiRoot": "../", "libRoot": "CslibFrontier",
        "areas": SITE_AREAS, "lean": lean, "prs": prs, "agents": agents, "stats": stats,
    }
    return out_dir, meta


def write_template_page(
    out_dir: Path, repo_root: Path, *, html_name: str, assets: Iterable[str],
    placeholder: str, payload_key: str, data: dict, emit_json_name: str | None = None,
    **meta_kw,
) -> Path:
    """Copy assets, embed `data` into `site/<html_name>`, and write `<out_dir>/<html_name>`."""
    out_dir, meta = _prepare_page(out_dir.resolve(), repo_root, assets, **meta_kw)
    payload = {"meta": meta, payload_key: data}
    template = (ASSETS / html_name).read_text(encoding="utf-8")
    embedded = safe_json(payload)
    if placeholder in template:
        rendered = template.replace(placeholder, embedded, 1)
    else:
        rendered = template.replace(
            '<script id="data" type="application/json">{}</script>',
            f'<script id="data" type="application/json">{embedded}</script>', 1,
        )
    out_html = out_dir / html_name
    out_html.write_text(rendered, encoding="utf-8")
    if emit_json_name:
        (out_dir / emit_json_name).write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
    return out_html


def write_shell_page(
    out_dir: Path, repo_root: Path, *, html_name: str, assets: Iterable[str],
    title: str, description: str, inline_css: str, body: str, script: str,
    payload_key: str, data: dict, **meta_kw,
) -> Path:
    """Copy assets and render an inline-shell standalone page with embedded JSON."""
    out_dir, meta = _prepare_page(out_dir, repo_root, assets, **meta_kw)
    out_html = out_dir / html_name
    out_html.write_text(
        _SHELL.format(
            title=html.escape(title), description=html.escape(description),
            inline_css=inline_css, body=body.strip(),
            data=safe_json({"meta": meta, payload_key: data}), script=script,
        ),
        encoding="utf-8",
    )
    return out_html


def make_page_argparser(
    description: str, html_name: str, *, emit_json_name: str | None = None
) -> argparse.ArgumentParser:
    """Build the standard `--out` / `--repo` / `--repo-url` CLI parser for standalone viz pages."""
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument("--out", type=Path, required=True, help=f"output directory for {html_name}")
    ap.add_argument(
        "--repo", type=Path, default=HERE.parents[1],
        help="repository root (defaults to parent of tools/viz)",
    )
    ap.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="repository URL for source links")
    if emit_json_name:
        ap.add_argument("--emit-json", action="store_true",
                        help=f"also write {emit_json_name} alongside {html_name}")
    return ap


def read_embedded_data(html_path: Path) -> dict:
    """Parse the embedded `<script id="data">` JSON payload from a rendered page."""
    m = _DATA_SCRIPT_RE.search(html_path.read_text(encoding="utf-8"))
    return json.loads(m.group(1)) if m else {}
