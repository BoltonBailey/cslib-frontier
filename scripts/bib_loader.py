#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Shared discovery and BibTeX parsing for `references.bib` and `bib/*.bib` shards (#13909)."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BIB_KEY_RE = re.compile(r"^@\w+\s*\{\s*([^,\s]+)\s*,", re.M)
BIB_ENTRY_RE = re.compile(r"^@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,", re.M)
_BIB_FIELD_HEAD_RE = re.compile(r"([A-Za-z_][\w-]*)\s*=\s*")
SKIP_TYPES = frozenset({"comment", "preamble", "string"})


@dataclass(frozen=True)
class RawBibEntry:
    """One parsed BibTeX entry span with file and 1-based line provenance."""

    key: str
    entry_type: str
    source_file: str
    line: int
    end_line: int
    raw: str
    body: str


def _rel_path(path: Path, root: Path) -> str:
    return path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path)


def discover_bib_files(
    root: Path = ROOT, bib_path: Path | None = None, bib_dir: Path | None = None,
    *, check_nested: bool = True,
) -> tuple[list[Path], list[str]]:
    """Discover `references.bib` plus sorted flat `bib/*.bib` shards under `root`."""
    errors: list[str] = []
    files: list[Path] = []
    seen: set[Path] = set()

    if bib_path is not None:
        files.append(bib_path)
        seen.add(bib_path.resolve())
        shard_dir = bib_dir
    else:
        main_bib = root / "references.bib"
        if main_bib.is_symlink():
            errors.append(f"{_rel_path(main_bib, root)}: bibliography file must not be a symlink")
        elif main_bib.is_file():
            files.append(main_bib)
            seen.add(main_bib.resolve())
        shard_dir = bib_dir if bib_dir is not None else (root / "bib")

    if shard_dir is not None:
        if shard_dir.is_symlink():
            errors.append(
                f"{_rel_path(shard_dir, root)}: bibliography shard directory must not be a symlink"
            )
        elif shard_dir.is_dir():
            for child in sorted(shard_dir.iterdir(), key=lambda p: p.name):
                if child.is_symlink():
                    if child.name.endswith(".bib") or child.is_dir():
                        errors.append(
                            f"{_rel_path(child, root)}: bibliography shard must not be a symlink"
                        )
                elif child.is_dir():
                    nested = sorted(child.rglob("*.bib")) if check_nested else []
                    if nested:
                        errors.append(
                            f"{_rel_path(nested[0], root)}: nested bibliography shards are not "
                            "supported; place shards directly under `bib/*.bib`"
                        )
                elif child.name.startswith(".") and child.name.endswith(".bib"):
                    errors.append(
                        f"{_rel_path(child, root)}: hidden bibliography shard is not supported; "
                        "use a visible `bib/<name>.bib` filename"
                    )
                elif child.suffix == ".bib" and child.is_file():
                    resolved = child.resolve()
                    if resolved not in seen:
                        files.append(child)
                        seen.add(resolved)
        elif bib_dir is not None:
            errors.append(
                f"{_rel_path(shard_dir, root)}: bibliography shard directory does not exist"
            )

    if not files and not errors:
        files.append(root / "references.bib")
    return files, errors


def iter_bib_files(root: Path = ROOT) -> list[tuple[str, Path]]:
    """Return `(repo_rel, path)` pairs for non-symlink `references.bib` and sorted `bib/*.bib`."""
    files, _ = discover_bib_files(root=root, check_nested=False)
    return [(_rel_path(p, root), p) for p in files if p.is_file()]


def parse_bib_fields(body: str, *, normalize_ws: bool = False) -> dict[str, str]:
    """Parse BibTeX `name = value` fields in O(n) time with balanced braces and `\\"` escapes."""
    fields: dict[str, str] = {}
    i, n = 0, len(body)
    while i < n:
        while i < n and body[i] in " \t\r\n,":
            i += 1
        if i >= n or body[i] == "}":
            break
        m = _BIB_FIELD_HEAD_RE.match(body, i)
        if not m:
            nl = body.find("\n", i)
            if nl < 0:
                break
            i = nl + 1
            continue
        fname, i = m.group(1).lower(), m.end()
        if i >= n:
            break
        if body[i] == "{":
            depth, i = 1, i + 1
            start = i
            while i < n and depth > 0:
                depth += (body[i] == "{") - (body[i] == "}")
                i += 1
            val = body[start : i - 1] if depth == 0 else body[start:i]
        elif body[i] == '"':
            i += 1
            start, escaped = i, False
            while i < n:
                ch = body[i]
                if escaped:
                    escaped = False
                elif ch == "\\":
                    escaped = True
                elif ch == '"':
                    break
                i += 1
            val = body[start:i]
            i += i < n
        else:
            start = i
            while i < n and body[i] not in ",}\r\n":
                i += 1
            val = body[start:i].strip()
        fields[fname] = " ".join(val.split()) if normalize_ws else val
    return fields


def iter_raw_entries_text(text: str, rel: str = "references.bib") -> list[RawBibEntry]:
    """Extract BibTeX entry spans with O(n) balanced-brace trimming and 1-based line numbers."""
    matches = list(BIB_ENTRY_RE.finditer(text))
    out: list[RawBibEntry] = []
    line_no, prev_pos, n = 1, 0, len(text)
    for idx, m in enumerate(matches):
        etype = m.group(1).lower()
        if etype in SKIP_TYPES:
            continue
        line_no += text.count("\n", prev_pos, m.start())
        prev_pos = m.start()
        end_pos = matches[idx + 1].start() if idx + 1 < len(matches) else n
        depth, i, in_quote, escaped = 1, m.end(), False, False
        while i < end_pos and depth > 0:
            ch = text[i]
            if in_quote:
                if escaped:
                    escaped = False
                elif ch == "\\":
                    escaped = True
                elif ch == '"':
                    in_quote = False
            elif ch == '"' and depth == 1:
                in_quote = True
            else:
                depth += (ch == "{") - (ch == "}")
            i += 1
        raw = text[m.start() : i].rstrip()
        end_line = line_no + raw.count("\n")
        body_end = i - 1 if depth == 0 else i
        body = text[m.end() : max(m.end(), body_end)]
        out.append(RawBibEntry(m.group(2), etype, rel, line_no, end_line, raw, body))
    return out


def iter_raw_entries(
    root: Path = ROOT, *, reject_duplicates: bool = False, errors: str = "replace"
) -> list[RawBibEntry]:
    """Load raw BibTeX entries across `references.bib` and sorted `bib/*.bib` shards."""
    out: list[RawBibEntry] = []
    seen: dict[str, tuple[str, str, int]] = {}
    for rel, path in iter_bib_files(root):
        text = path.read_text(encoding="utf-8", errors=errors)
        for entry in iter_raw_entries_text(text, rel=rel):
            if reject_duplicates:
                folded = entry.key.casefold()
                if folded in seen:
                    fk, fr, fl = seen[folded]
                    raise ValueError(
                        f"Duplicate BibTeX key `{entry.key}` in {rel}:{entry.line} "
                        f"(conflicts with `{fk}` in {fr}:{fl})"
                    )
                seen[folded] = (entry.key, rel, entry.line)
            out.append(entry)
    return out


def _key_entries(text: str) -> list[tuple[str, str, int]]:
    entries: list[tuple[str, str, int]] = []
    line_no, prev_pos = 1, 0
    for m in BIB_KEY_RE.finditer(text):
        line_no += text.count("\n", prev_pos, m.start())
        prev_pos = m.start()
        entries.append((m.group(1), m.group(1).casefold(), line_no))
    return entries


def load_bibliography_keys(
    root: Path = ROOT, bib_path: Path | None = None, bib_dir: Path | None = None
) -> frozenset[str]:
    """Return all citation keys defined in `references.bib` and `bib/*.bib` shards."""
    files, _ = discover_bib_files(
        root=root, bib_path=bib_path, bib_dir=bib_dir, check_nested=False
    )
    return frozenset(
        m.group(1) for p in files if p.is_file()
        for m in BIB_KEY_RE.finditer(p.read_text(encoding="utf-8"))
    )


def load_bibliography_links(root: Path, repo_url: str) -> dict[str, str]:
    """Map every citation key to its `<repo_url><file>#L<line>` source link."""
    return {
        key: f"{repo_url}{rel}#L{line}"
        for rel, p in iter_bib_files(root)
        for key, _, line in _key_entries(p.read_text(encoding="utf-8"))
    }


def load_bibliography_blocks(root: Path = ROOT) -> tuple[frozenset[str], dict[str, str]]:
    """Return `(keys, key_to_entry_block)` across `references.bib` and `bib/*.bib`."""
    entries = {e.key: e.raw for e in iter_raw_entries(root, errors="strict")}
    return frozenset(entries), entries


def check_bibliography(text: str, rel: str = "references.bib") -> list[str]:
    """Keys are unique and entries sorted by key, compared case-insensitively."""
    errors: list[str] = []
    entries = _key_entries(text)
    seen: dict[str, int] = {}
    for key, folded, line in entries:
        if folded in seen:
            errors.append(f"{rel}:{line}: duplicate key `{key}` (first at line {seen[folded]})")
        seen.setdefault(folded, line)
    for (before, fb, _), (key, folded, line) in zip(entries, entries[1:]):
        if folded < fb:
            errors.append(
                f"{rel}:{line}: entry `{key}` comes after `{before}`; keep entries sorted by key"
            )
    return errors


def check_bibliography_files(root: Path = ROOT) -> list[str]:
    """Check key uniqueness and case-insensitive sorting across `references.bib` and `bib/*.bib`."""
    files, errors = discover_bib_files(root=root)
    seen_global: dict[str, tuple[str, str, int]] = {}
    for path in files:
        if not path.is_file():
            if not errors:
                errors.append(f"{_rel_path(path, root)}: bibliography file not found")
            continue
        rel = _rel_path(path, root)
        text = path.read_text(encoding="utf-8")
        errors.extend(check_bibliography(text, rel=rel))
        seen_local: set[str] = set()
        for key, folded, line in _key_entries(text):
            if folded not in seen_local and folded in seen_global:
                pk, pr, pl = seen_global[folded]
                errors.append(
                    f"{rel}:{line}: duplicate key `{key}` (conflicts with `{pk}` in {pr}:{pl})"
                )
            seen_local.add(folded)
            seen_global.setdefault(folded, (key, rel, line))
    return errors
