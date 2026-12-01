# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Shared repository scanning, citation, guide, and doc-gen4 link helpers (stdlib only)."""

from __future__ import annotations

import bisect
import dataclasses
import json
import re
import subprocess
from pathlib import Path

DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
LOCAL_DOC_PREFIXES = ("./CslibFrontier/", "./Cslib/")

_HEADER_RE = re.compile(r"/-!\s*\n(.*?)-/", re.DOTALL)
_BIB_ENTRY_RE = re.compile(r"^@\w+\{\s*([^,\s]+)\s*,(.*?)^\}", re.MULTILINE | re.DOTALL)
_BIB_FIELD_RE = re.compile(r"^\s*(\w+)\s*=\s*\{(.*?)\}\s*,?\s*$", re.MULTILINE | re.DOTALL)
_CITE_KEY_RE = re.compile(r"\[([A-Z][A-Za-z0-9_:-]{2,}\d{2,4}[A-Za-z0-9_]*)\]")
_LATEX_BRACE_RE = re.compile(r"\{([^{}]*)\}")
_DECL_LINE_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?(?:noncomputable\s+)?(?:protected\s+)?"
    r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_.₀-₉']*)",
    re.MULTILINE,
)
_PRIVATE_RE = re.compile(r"^\s*private\s+")
_NS_STMT_RE = re.compile(r"^(namespace|section|end)(?:\s+([A-Za-z0-9_.']+))?\s*$", re.MULTILINE)
_IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+(CslibFrontier\.[A-Za-z0-9_.']+)", re.MULTILINE)
_GUIDE_TITLE_RE = re.compile(r'#doc\s*\(Manual\)\s*"([^"]+)"')
_GUIDE_TAG_RE = re.compile(r'tag\s*:=\s*"([^"]+)"')


@dataclasses.dataclass
class DocIndex:
    """Optional doc-gen4 index lookup, mapping declarations to `../CslibFrontier/...` URLs."""

    exact: dict[str, str]
    by_module_short: dict[tuple[str, str], tuple[str, str]]
    by_short: dict[str, tuple[str, str]]
    loaded: bool = False

    @classmethod
    def empty(cls) -> DocIndex:
        return cls({}, {}, {}, False)

    @classmethod
    def load(cls, path: Path) -> DocIndex:
        raw = json.loads(path.read_text(encoding="utf-8"))
        exact: dict[str, str] = {}
        by_mod: dict[tuple[str, str], tuple[str, str]] = {}
        by_short: dict[str, tuple[str, str]] = {}
        for name in sorted(raw.get("declarations", {})):
            info = raw["declarations"][name]
            link = info.get("docLink", "")
            if not link.startswith(LOCAL_DOC_PREFIXES):
                continue
            rel = "../" + link.removeprefix("./")
            exact[name] = rel
            mod_part = link.removeprefix("./").split(".html#", 1)[0].replace("/", ".")
            short = name.rsplit(".", 1)[-1]
            by_mod.setdefault((mod_part, short), (name, rel))
            # Also index 2-component suffix like `CountingNativeEndpoint.not_ETH`.
            parts = name.split(".")
            if len(parts) >= 2:
                by_mod.setdefault((mod_part, ".".join(parts[-2:])), (name, rel))
                by_short.setdefault(".".join(parts[-2:]), (name, rel))
            by_short.setdefault(short, (name, rel))
        return cls(exact, by_mod, by_short, True)

    def resolve(self, rel_path: str | None, decl: str, *,
                fallback_to_module: bool = True) -> tuple[str, str]:
        """Return `(best_name, api_href)` for `decl` declared in `rel_path` (if known)."""
        if decl in self.exact:
            return decl, self.exact[decl]
        mod = path_to_module(rel_path) if rel_path else ""
        # Check the known defining module first so overloaded names (e.g. `computableInPolyTime_evalCode`)
        # bind to this module's declaration rather than another namespace's namesake.
        if mod:
            for key in (decl, decl.rsplit(".", 1)[-1]):
                hit = self.by_module_short.get((mod, key))
                if hit:
                    return hit
        for prefix in ("Cslib.Complexity.", "Cslib.Crypto.", "Cslib.Circuits.", "Cslib.WordRAM.",
                       "Cslib.Algorithms.", "Cslib.", "Turing.MultiTapeTM."):
            cand = prefix + decl
            if cand in self.exact:
                return cand, self.exact[cand]
        if not self.loaded and mod:
            return decl, module_api_href(rel_path or "") if fallback_to_module else ""
        for key in (decl, decl.rsplit(".", 1)[-1]):
            hit = self.by_short.get(key)
            if hit and not rel_path:
                return hit
        if rel_path and fallback_to_module:
            return decl, module_api_href(rel_path)
        return decl, ""


def path_to_module(rel_path: str) -> str:
    return rel_path.removesuffix(".lean").replace("/", ".")


def module_api_href(rel_path: str) -> str:
    return "../" + rel_path.removesuffix(".lean") + ".html"


def repo_meta(repo: Path, repo_url: str = DEFAULT_REPO_URL) -> dict:
    """Read HEAD commit SHA and author/commit timestamp, falling back gracefully outside Git."""
    sha = "main"
    ts = 0
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo), "log", "-1", "--format=%H %ct"],
            text=True, stderr=subprocess.DEVNULL,
        ).strip()
        parts = out.split()
        if len(parts) == 2:
            sha, ts = parts[0], int(parts[1])
    except (OSError, subprocess.CalledProcessError, ValueError):
        pass
    return {
        "sha": sha,
        "time": ts,
        "repoUrl": repo_url.rstrip("/"),
        "apiRoot": "../",
    }


def _clean_bib_value(val: str) -> str:
    val = re.sub(r"\s+", " ", val).strip()
    val = re.sub(r"\\url\{([^}]+)\}", r"\1", val)
    for _ in range(3):
        val = _LATEX_BRACE_RE.sub(r"\1", val)
    val = (val.replace(r"\&", "&").replace("---", "—").replace("--", "–")
           .replace(r"\neq", "≠").replace("$", ""))
    return val.strip()


def load_bibliography(repo: Path) -> dict[str, dict]:
    """Parse `references.bib` into `{key: {author, title, year, note, url}}`."""
    bib_path = repo / "references.bib"
    if not bib_path.is_file():
        return {}
    text = bib_path.read_text(encoding="utf-8", errors="replace")
    entries: dict[str, dict] = {}
    for m in _BIB_ENTRY_RE.finditer(text):
        key, body = m.group(1), m.group(2)
        fields: dict[str, str] = {}
        for fm in _BIB_FIELD_RE.finditer(body):
            fname = fm.group(1).lower()
            if fname in ("author", "title", "year", "note", "url", "doi", "eprint"):
                fields[fname] = _clean_bib_value(fm.group(2))
        author = fields.get("author", "")
        if " and " in author:
            parts = [p.split(",")[0].strip() for p in author.split(" and ")]
            author = "–".join(parts[:3]) + (" et al." if len(parts) > 3 else "")
        elif "," in author:
            author = author.split(",", 1)[0].strip()
        entries[key] = {
            "key": key,
            "author": author,
            "title": fields.get("title", key),
            "year": fields.get("year", ""),
            "note": fields.get("note", ""),
            "url": fields.get("url") or (f"https://doi.org/{fields['doi']}" if fields.get("doi") else ""),
        }
    return entries


def extract_citations(text: str, bib: dict[str, dict]) -> list[str]:
    """Return deduplicated `references.bib` keys cited in `text`."""
    seen: list[str] = []
    for k in _CITE_KEY_RE.findall(text):
        if (not bib or k in bib) and k not in seen:
            seen.append(k)
    return seen


def load_guide_links(repo: Path) -> dict[str, dict]:
    """Map imported `CslibFrontier/...` relative paths to published `../guide/<Slug>/#<tag>` URLs."""
    guide_dir = repo / "guide" / "CslibFrontierGuide"
    if not guide_dir.is_dir():
        return {}
    mapping: dict[str, dict] = {}
    for lean in sorted(guide_dir.glob("*.lean")):
        txt = lean.read_text(encoding="utf-8", errors="replace")
        tm = _GUIDE_TITLE_RE.search(txt)
        gm = _GUIDE_TAG_RE.search(txt)
        if not tm or not gm:
            continue
        title, tag = tm.group(1).strip(), gm.group(1).strip()
        slug = re.sub(r"[^A-Za-z0-9]+", "-", title).strip("-")
        info = {"title": title, "href": f"../guide/{slug}/#{tag}"}
        for imp in _IMPORT_RE.findall(txt):
            rel = imp.replace(".", "/") + ".lean"
            mapping.setdefault(rel, info)
            # Also map parent module `Foo/Bar.lean` when `Foo/Bar/Baz.lean` is imported.
            parts = imp.split(".")
            if len(parts) > 4:
                parent_rel = "/".join(parts[:-1]) + ".lean"
                mapping.setdefault(parent_rel, info)
    return mapping


def parse_module_header(text: str) -> tuple[str, str, list[str]]:
    """Extract `(title, first_summary_paragraph, main_results_bullets)` from a module's `/-! ... -/`."""
    m = _HEADER_RE.search(text)
    if not m:
        return "", "", []
    block = m.group(1)
    lines = block.splitlines()
    title = ""
    summary_lines: list[str] = []
    results: list[str] = []
    section = "intro"
    in_summary = False
    for raw in lines:
        s = raw.strip()
        if s.startswith("# ") and not title:
            title = s[2:].strip()
            continue
        if s.startswith("## "):
            heading = s[3:].strip().lower()
            if "main result" in heading or "main theorem" in heading:
                section = "results"
            elif "main definition" in heading:
                section = "defs"
            else:
                section = "other"
            continue
        if section == "intro" and title:
            if not s:
                if in_summary:
                    section = "intro_done"
                continue
            in_summary = True
            summary_lines.append(s)
        elif section == "results":
            if s.startswith(("* ", "- ")):
                results.append(s[2:].strip())
            elif results and s and not s.startswith("#"):
                results[-1] += " " + s
    summary = " ".join(summary_lines)
    if len(summary) > 360:
        summary = summary[:357].rsplit(" ", 1)[0] + "…"
    return title, summary, results


def count_public_decls(text: str) -> tuple[int, int]:
    """Fast count of `(public_theorems, public_definitions)` in a Lean source file."""
    thms = 0
    defs = 0
    for m in _DECL_LINE_RE.finditer(text):
        kind = m.group(1)
        if kind in ("theorem", "lemma"):
            thms += 1
        else:
            defs += 1
    return thms, defs


class LineIndex:
    """Fast character-offset to 1-based line-number and active Lean namespace lookup."""

    __slots__ = ("_nl", "_ns_pos", "_ns_val")

    def __init__(self, text: str, track_namespaces: bool = False) -> None:
        self._nl = [i for i, ch in enumerate(text) if ch == "\n"]
        self._ns_pos: list[int] = []
        self._ns_val: list[str] = []
        if track_namespaces:
            stack: list[tuple[str, list[str]]] = []
            for m in _NS_STMT_RE.finditer(text):
                kw, arg = m.group(1), (m.group(2) or "").strip()
                if kw == "namespace" and arg:
                    segs = arg.split(".")
                    stack.append(("ns", segs))
                elif kw == "section":
                    stack.append(("sec", arg.split(".") if arg else []))
                elif kw == "end":
                    if not arg and stack:
                        stack.pop()
                    elif arg:
                        rem = arg.split(".")
                        while stack and rem:
                            kind, segs = stack[-1]
                            if segs == rem[-len(segs):]:
                                rem = rem[: -len(segs)]
                                stack.pop()
                            else:
                                stack.pop()
                                break
                cur = ".".join(seg for kind, segs in stack if kind == "ns" for seg in segs)
                self._ns_pos.append(m.start())
                self._ns_val.append(cur)

    def line_at(self, pos: int) -> int:
        return bisect.bisect_left(self._nl, pos) + 1

    def namespace_at(self, pos: int) -> str:
        idx = bisect.bisect_right(self._ns_pos, pos) - 1
        return self._ns_val[idx] if idx >= 0 else ""


def find_decl_line(text: str, short_or_qual: str) -> int | None:
    """Find 1-based line number of a declaration in `text` by short or qualified name."""
    short = short_or_qual.rsplit(".", 1)[-1]
    pat = re.compile(
        rf"^(?:@\[[^\]]+\]\s*)*(?:public\s+)?(?:noncomputable\s+)?(?:protected\s+)?"
        rf"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
        rf"(?:[A-Za-z0-9_.]+\.)?{re.escape(short)}(?![A-Za-z0-9_₀-₉'?])"
    )
    for ln, line in enumerate(text.splitlines(), 1):
        if pat.match(line.strip()) and not _PRIVATE_RE.match(line):
            return ln
    return None


def load_results_json(path: Path | None) -> dict[str, dict]:
    """Load optional `results.json` mapping theorem names and module paths to registered results."""
    if not path or not path.is_file():
        return {}
    raw = json.loads(path.read_text(encoding="utf-8"))
    items = raw.get("results", raw) if isinstance(raw, dict) else raw
    if isinstance(items, dict):
        items = items.get("results", [])
    by_thm: dict[str, dict] = {}
    for r in items:
        if not isinstance(r, dict):
            continue
        for t in r.get("theorems", []):
            tname = t[0] if isinstance(t, list) else (t.get("name") if isinstance(t, dict) else str(t))
            if tname:
                by_thm[tname] = {"id": r.get("id", ""), "title": r.get("title", "")}
    return by_thm
