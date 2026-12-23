#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Continuous 6-metric Quality Observatory for `cslib-frontier`.

Computes the six north-star repository health metrics directly from a Git revision (or working tree)
with zero hand-maintained counters:

1. Proof-body health (`scripts/proof_lengths.py`): total proof-body lines, proof count, median/p90/
   p95/max proof length, `> 60` / `> 100` / `> 200`-line counts, per-area breakdown, and longest
   proofs.
2. `#18835` proof-compression progress (reproducing `#18835`'s `frontier-ledger.py` methodology
   from first-parent history since baseline `913c03fc6f`): separates `#18835`/`#18890`-linked
   campaign savings (credited toward the `50,000` / `355,397` / `710,793` milestones) from
   repository-wide `refactor…` commits shown as context, using committer timestamps (`%ct`) and
   `--diff-merges=first-parent`.
3. Proof idiom & automation density (comment/string-masked via `scripts/lean_source.py`): `grind`
   file adoption %, non-attribute `grind` tactic calls, `@[...]` `grind` attributes, `scoped grind`
   / `grind_pattern` counts, and `erw` / `unfold` / `by_cases` counts and density per 10K code
   lines.
4. Dependency topology & hub health (excluding `CslibFrontier.Init` from both nodes and edges,
   reusing `tools/viz/history.reach`): `≤ 1`-importer leaf ratio, `0`-importer count, fan-in
   quantiles, and top direct-importer / transitive-rebuild-reach hubs.
5. Monolith inventory: `≥ 1,500`-line warning band and `> 2,000`-line over-cap module counts
   (matching `scripts/check_hygiene.py --max-lines 2000`), area breakdown, and full sortable table
   of `≥ 1,500`-line modules.
6. Allowlist, baseline-debt & `scripts/` footprint: live counts of `scripts/*_allowlist.txt`,
   per-schema finding/gap counts of `scripts/*_baseline.json` (distinguishing reviewed/allowed
   entries from actual gaps), and `scripts/` / `tools/` file footprint.

Run standalone for a read-only snapshot against any revision:
  python3 tools/viz/quality.py [--ref origin/main] [--json out.json] [--summary]
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import datetime as dt
import json
import math
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(HERE), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import history as h  # noqa: E402
import lean_source  # noqa: E402
import proof_lengths  # noqa: E402

AREAS = tuple(h.AREAS)
AREA_SET = frozenset(AREAS)
OTHER_AREA = h.OTHER
INIT_MODULE = "CslibFrontier.Init"

CAMPAIGN_BASELINE = "913c03fc6f"
CAMPAIGN_BASELINE_PROOF_LINES = 3_553_964
CAMPAIGN_CHECKPOINTS = (
    {"label": "Checkpoint 1", "target": 50_000, "note": "compare approaches across areas"},
    {"label": "10% goal", "target": 355_397, "note": "10% of 913c03fc6f baseline"},
    {"label": "20% stretch", "target": 710_793, "note": "20% stretch goal"},
)

MONOLITH_WARN = 1500
MONOLITH_CAP = 2000

ALLOWLIST_FILES = (
    ("heartbeat", "scripts/heartbeat_allowlist.txt", "maxHeartbeats > 200K allowlist"),
    ("rec_depth", "scripts/rec_depth_allowlist.txt", "maxRecDepth allowlist"),
    ("tidy", "scripts/tidy_allowlist.txt", "Legacy tidy-calculus allowlist"),
)

BASELINE_JSON_FILES = (
    ("dead_code", "scripts/dead_code_baseline.json", "Dead-code baseline"),
    ("projection_chains", "scripts/projection_chains_baseline.json", "Projection-chain baseline"),
    ("encoding_readability", "scripts/encoding_readability_baseline.json", "Encoding-readability baseline"),
    ("hardness_assumptions", "scripts/hardness_assumptions_baseline.json", "Hardness-assumptions baseline"),
    ("reduction_witnesses", "scripts/reduction_witnesses_baseline.json", "Reduction-witness baseline"),
    ("security_premises", "scripts/security_premises_baseline.json", "Security-premises baseline"),
    ("tidy_surface", "scripts/tidy_surface_baseline.json", "Tidy-surface baseline"),
)

_IMPORT_RE = re.compile(
    r"^(?:public\s+)?(?:private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(CslibFrontier\.[A-Za-z0-9_.']+)",
    re.MULTILINE,
)
_GRIND_WORD_RE = re.compile(r"\bgrind\b")
_SCOPED_GRIND_RE = re.compile(r"\bscoped\s+grind\b")
_GRIND_PATTERN_RE = re.compile(r"\bgrind_pattern\b")
_ERW_RE = re.compile(r"\berw\b")
_UNFOLD_RE = re.compile(r"\bunfold\b")
_BY_CASES_RE = re.compile(r"\bby_cases\b")
_PR_RE = re.compile(r"\(#(\d+)\)")
_CAMPAIGN_ISSUE_RE = re.compile(r"#(?:18835|18890)\b")
_REFACTOR_SUBJECT_RE = re.compile(r'^(?:revert\s+"?)?refactor\b', re.IGNORECASE)
_NULL_SHA = "0" * 40


def _area_of_path(rel_path: str) -> str:
    parts = rel_path.split("/")
    if len(parts) >= 3 and parts[0] == "CslibFrontier" and parts[1] in AREA_SET:
        return parts[1]
    return OTHER_AREA


def _module_of_path(rel_path: str) -> str:
    if rel_path.endswith(".lean"):
        return rel_path[:-5].replace("/", ".")
    return rel_path.replace("/", ".")


def _strip_attr_brackets(masked: str) -> tuple[str, list[str]]:
    """Split `@[...]` attribute spans from comment/string-masked Lean syntax."""
    if "@[" not in masked:
        return masked, []
    out: list[str] = []
    attrs: list[str] = []
    i = 0
    n = len(masked)
    while i < n:
        pos = masked.find("@[", i)
        if pos == -1:
            out.append(masked[i:])
            break
        out.append(masked[i:pos])
        j = pos + 2
        depth = 1
        while j < n and depth > 0:
            ch = masked[j]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
            j += 1
        attrs.append(masked[pos:j])
        out.append(" ")
        i = j
    return "".join(out), attrs


def _percentile(sorted_vals: list[int], q: float) -> float:
    """Nearest-rank-interpolated percentile on a non-empty sorted list."""
    if not sorted_vals:
        return 0.0
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    pos = (len(sorted_vals) - 1) * q
    lo = math.floor(pos)
    hi = math.ceil(pos)
    if lo == hi:
        return float(sorted_vals[lo])
    frac = pos - lo
    return round(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac, 1)


def _round1(v: float) -> float:
    return round(float(v), 1)


def _round2(v: float) -> float:
    return round(float(v), 2)


def scan_lean_source(rel_path: str, text: str) -> dict[str, Any]:
    """Extract proof lengths, line/code counts, imports, and comment/string-masked idiom metrics."""
    lines = len(text.splitlines())
    no_comments, masked = lean_source.masks(text)
    code = sum(1 for ln in no_comments.splitlines() if ln.strip())

    imports = sorted({
        m.group(1)
        for m in _IMPORT_RE.finditer(masked)
        if m.group(1) != INIT_MODULE
    })

    non_attr_masked, attr_spans = _strip_attr_brackets(masked)
    grind_calls = len(_GRIND_WORD_RE.findall(non_attr_masked))
    grind_attrs = sum(len(_GRIND_WORD_RE.findall(span)) for span in attr_spans)
    scoped_grind = len(_SCOPED_GRIND_RE.findall(masked))
    grind_patterns = len(_GRIND_PATTERN_RE.findall(masked))
    erw = len(_ERW_RE.findall(masked))
    unfold = len(_UNFOLD_RE.findall(masked))
    by_cases = len(_BY_CASES_RE.findall(masked))

    try:
        proofs = proof_lengths.scan(text, rel_path)
    except Exception:
        proofs = []

    proof_line_list = [int(r["body_lines"]) for r in proofs]
    proof_lines = sum(proof_line_list)
    over_60 = sum(1 for n in proof_line_list if n > 60)
    over_100 = sum(1 for n in proof_line_list if n > 100)
    over_200 = sum(1 for n in proof_line_list if n > 200)
    over_100_lines = sum(n for n in proof_line_list if n > 100)
    long_rows = [
        {"name": r["full_name"], "line": int(r["line"]), "lines": int(r["body_lines"])}
        for r in proofs
        if int(r["body_lines"]) > 100
    ]

    return {
        "path": rel_path,
        "module": _module_of_path(rel_path),
        "area": _area_of_path(rel_path),
        "lines": lines,
        "code": code,
        "imports": imports,
        "proof_count": len(proof_line_list),
        "proof_lines": proof_lines,
        "proof_lengths": proof_line_list,
        "over_60": over_60,
        "over_100": over_100,
        "over_200": over_200,
        "over_100_lines": over_100_lines,
        "long_rows": long_rows,
        "grind_calls": grind_calls,
        "grind_attrs": grind_attrs,
        "scoped_grind": scoped_grind,
        "grind_patterns": grind_patterns,
        "uses_grind": (grind_calls + grind_attrs + grind_patterns) > 0,
        "erw": erw,
        "unfold": unfold,
        "by_cases": by_cases,
    }


def _scan_batch(items: list[tuple[str, str]]) -> list[dict[str, Any]]:
    return [scan_lean_source(path, text) for path, text in items]


def _scan_proof_lines_batch(items: list[tuple[str, str, str]]) -> list[tuple[str, int]]:
    out: list[tuple[str, int]] = []
    for sha, rel_path, text in items:
        try:
            total = sum(int(r["body_lines"]) for r in proof_lengths.scan(text, rel_path))
        except Exception:
            total = 0
        out.append((sha, total))
    return out


def _git_output(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def _has_git_ref(repo: Path, ref: str) -> bool:
    r = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return r.returncode == 0


def batch_cat_files(
    repo: Path, blob_specs: list[str], *, chunk_size: int = 500
) -> dict[str, bytes]:
    """Read git objects via chunked `git cat-file --batch` calls (immune to OS pipe deadlocks)."""
    unique = list(dict.fromkeys(blob_specs))
    if not unique:
        return {}
    out: dict[str, bytes] = {}
    for start in range(0, len(unique), chunk_size):
        chunk = unique[start : start + chunk_size]
        proc = subprocess.run(
            ["git", "-C", str(repo), "cat-file", "--batch"],
            input=("\n".join(chunk) + "\n").encode("utf-8"),
            capture_output=True,
            check=False,
        )
        buf = proc.stdout
        pos = 0
        n = len(buf)
        for spec in chunk:
            nl = buf.find(b"\n", pos)
            if nl < 0:
                break
            header = buf[pos:nl].decode("utf-8", errors="replace").strip()
            pos = nl + 1
            parts = header.split()
            if len(parts) < 3 or parts[1] == "missing":
                continue
            try:
                size = int(parts[2])
            except ValueError:
                break
            if pos + size > n:
                break
            out[spec] = buf[pos : pos + size]
            pos += size + 1  # skip trailing LF
    return out


def _read_tree_entries(repo: Path, ref: str | None, prefix: str) -> list[tuple[str, str]]:
    """Return `(rel_path, blob_sha)` for tracked files under `prefix` at `ref`, or disk paths."""
    if ref is not None and _has_git_ref(repo, ref):
        raw = _git_output(repo, "ls-tree", "-r", "-z", ref, "--", prefix)
        entries: list[tuple[str, str]] = []
        for rec in raw.split(b"\0"):
            if not rec:
                continue
            meta, path_b = rec.split(b"\t", 1)
            parts = meta.decode("ascii").split()
            if len(parts) >= 3 and parts[1] == "blob":
                entries.append((path_b.decode("utf-8", "surrogateescape"), parts[2]))
        return entries
    root = repo / prefix
    if not root.exists():
        return []
    return [
        (p.relative_to(repo).as_posix(), "")
        for p in sorted(root.rglob("*"))
        if p.is_file()
    ]


def _load_texts(repo: Path, ref: str | None, entries: list[tuple[str, str]]) -> list[tuple[str, str]]:
    if not entries:
        return []
    if ref is not None and entries[0][1]:
        blobs = batch_cat_files(repo, [sha for _, sha in entries])
        return [
            (path, blobs[sha].decode("utf-8", "replace"))
            for path, sha in entries
            if sha in blobs
        ]
    return [
        (path, (repo / path).read_text(encoding="utf-8", errors="replace"))
        for path, _ in entries
    ]


def _read_single_text(repo: Path, ref: str | None, rel_path: str) -> str | None:
    if ref is not None and _has_git_ref(repo, ref):
        r = subprocess.run(
            ["git", "-C", str(repo), "show", f"{ref}:{rel_path}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
        if r.returncode != 0:
            return None
        return r.stdout.decode("utf-8", "replace")
    p = repo / rel_path
    if not p.exists():
        return None
    return p.read_text(encoding="utf-8", errors="replace")


def compute_topology(file_records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute direct fan-in, leaf ratio, and transitive rebuild reach (excluding `Init`)."""
    # Exclude `CslibFrontier.Init` from both nodes and edges so it is never counted as a leaf.
    mod_by_name = {r["module"]: r for r in file_records if r["module"] != INIT_MODULE}
    all_mods = sorted(mod_by_name)
    n = len(all_mods)

    graph: dict[str, set[str]] = {}
    direct_importers: dict[str, int] = {m: 0 for m in all_mods}
    for m in all_mods:
        deps = {imp for imp in mod_by_name[m]["imports"] if imp in mod_by_name and imp != m}
        graph[m] = deps
        for dep in deps:
            direct_importers[dep] += 1

    reach_by_mod = h.reach(graph) if n else {}
    fan_ins = sorted(direct_importers.values())

    zero_count = sum(1 for c in fan_ins if c == 0)
    leaf_count = sum(1 for c in fan_ins if c <= 1)
    denom = max(n, 1)

    top_hubs = []
    ranked = sorted(
        all_mods,
        key=lambda m: (-reach_by_mod[m], -direct_importers[m], m),
    )
    for m in ranked[:25]:
        rec = mod_by_name[m]
        top_hubs.append({
            "module": m,
            "path": rec["path"],
            "area": rec["area"],
            "fan_in": direct_importers[m],
            "reach": reach_by_mod[m],
            "reach_pct": _round1(100.0 * reach_by_mod[m] / denom),
            "lines": rec["lines"],
            "code": rec["code"],
        })

    return {
        "total_modules": n,
        "excluded_init": any(r["module"] == INIT_MODULE for r in file_records),
        "zero_importer_count": zero_count,
        "zero_importer_pct": _round1(100.0 * zero_count / denom),
        "leaf_count": leaf_count,
        "leaf_pct": _round1(100.0 * leaf_count / denom),
        "median_fan_in": _percentile(fan_ins, 0.50),
        "p95_fan_in": _percentile(fan_ins, 0.95),
        "max_fan_in": fan_ins[-1] if fan_ins else 0,
        "top_hubs": top_hubs,
        "_fan_in_by_mod": direct_importers,
        "_reach_by_mod": reach_by_mod,
    }


def _cumulative_series(by_date_delta: dict[str, int]) -> dict[str, list]:
    dates = sorted(by_date_delta)
    cum = 0
    vals: list[int] = []
    for d in dates:
        cum += by_date_delta[d]
        vals.append(cum)
    return {"dates": dates, "cumulative_saved": vals}


def read_campaign_commits(
    repo: Path,
    ref: str | None,
    baseline_sha: str,
    *,
    include_empty: bool = False,
) -> tuple[int, list[dict[str, Any]]] | None:
    """Read first-parent `#18835`/`#18890` and `refactor` commits since `baseline_sha`.

    Returns `(total_commits, selected_commits)` or `None` when `baseline_sha` is not an ancestor
    of `ref`. Uses `--first-parent --diff-merges=first-parent` and `%ct` committer timestamps so
    squash-merged PRs plot on their landing date and merge commits emit diffs consistently.
    """
    if (
        ref is None
        or not repo.is_dir()
        or not _has_git_ref(repo, ref)
        or not _has_git_ref(repo, baseline_sha)
    ):
        return None
    anc = subprocess.run(
        ["git", "-C", str(repo), "merge-base", "--is-ancestor", baseline_sha, ref],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    if anc.returncode != 0:
        return None
    proc = subprocess.run(
        [
            "git", "-C", str(repo), "log", "--first-parent", "--diff-merges=first-parent",
            "--reverse", "--raw", "--no-renames", "--no-abbrev",
            "--format=%x1eCOMMIT%x1f%H%x1f%ct%x1f%s%x1f%b%x1d",
            f"{baseline_sha}..{ref}",
            "--", "CslibFrontier/",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        return None

    total_commits = 0
    selected: list[dict[str, Any]] = []
    for rec in proc.stdout.split("\x1eCOMMIT\x1f"):
        if not rec or "\x1d" not in rec:
            continue
        hdr, raw_block = rec.split("\x1d", 1)
        parts = hdr.split("\x1f", 3)
        if len(parts) < 4:
            continue
        sha, ts_s, subject, body = parts
        subj = subject.strip()
        total_commits += 1
        is_refactor = bool(_REFACTOR_SUBJECT_RE.match(subj))
        is_tagged = bool(_CAMPAIGN_ISSUE_RE.search(subj) or _CAMPAIGN_ISSUE_RE.search(body))
        if not (is_refactor or is_tagged):
            continue
        changes: list[tuple[str, str, str]] = []
        for line in raw_block.splitlines():
            if not line.startswith(":"):
                continue
            meta, _, path = line.partition("\t")
            if not path.endswith(".lean") or not path.startswith("CslibFrontier/"):
                continue
            cols = meta[1:].split()
            if len(cols) >= 5:
                changes.append((path, cols[2], cols[3]))
        if not changes and not include_empty:
            continue
        pr_m = _PR_RE.findall(subj)
        selected.append({
            "sha": sha,
            "ct": int(ts_s),
            "date": dt.datetime.fromtimestamp(int(ts_s), tz=dt.timezone.utc).strftime("%Y-%m-%d"),
            "subject": subj,
            "pr": int(pr_m[-1]) if pr_m else None,
            "is_refactor": is_refactor,
            "is_tagged": is_tagged,
            "changes": changes,
        })
    return total_commits, selected


def compute_campaign_18835(
    repo: Path,
    ref: str | None,
    current_proof_lines: int,
    baseline_sha: str = CAMPAIGN_BASELINE,
    baseline_proof_lines: int = CAMPAIGN_BASELINE_PROOF_LINES,
    max_workers: int = 1,
) -> dict[str, Any]:
    """Replay `#18835` linked campaign & repo-wide refactor savings since `baseline_sha`."""
    unavailable = {
        "available": False,
        "baseline_sha": baseline_sha,
        "baseline_proof_lines": baseline_proof_lines,
        "current_proof_lines": current_proof_lines,
        "repo_net_delta": current_proof_lines - baseline_proof_lines,
        "total_commits_since_baseline": 0,
        "refactor_commits": 0,
        "refactor_net_saved": 0,
        "campaign_tagged_commits": 0,
        "campaign_tagged_saved": 0,
        "checkpoints": list(CAMPAIGN_CHECKPOINTS),
        "series": {"dates": [], "cumulative_saved": []},
        "campaign_series": {"dates": [], "cumulative_saved": []},
        "top_saves": [],
        "campaign_saves": [],
    }
    parsed = read_campaign_commits(repo, ref, baseline_sha)
    if parsed is None:
        return unavailable
    total_commits, selected_commits = parsed

    if not selected_commits:
        out = dict(unavailable)
        out["available"] = True
        out["total_commits_since_baseline"] = total_commits
        return out

    blob_path: dict[str, str] = {}
    for c in selected_commits:
        for path, old_sha, new_sha in c["changes"]:
            if old_sha != _NULL_SHA and old_sha not in blob_path:
                blob_path[old_sha] = path
            if new_sha != _NULL_SHA and new_sha not in blob_path:
                blob_path[new_sha] = path

    blobs = batch_cat_files(repo, list(blob_path))
    scan_items = [
        (sha, blob_path[sha], blobs[sha].decode("utf-8", "replace"))
        for sha in blob_path
        if sha in blobs
    ]
    blob_proof_lines: dict[str, int] = {}
    if max_workers > 1 and len(scan_items) >= 40:
        chunk = max(16, (len(scan_items) + max_workers * 2 - 1) // (max_workers * 2))
        batches = [scan_items[i : i + chunk] for i in range(0, len(scan_items), chunk)]
        with ProcessPoolExecutor(max_workers=max_workers) as pool:
            for res in pool.map(_scan_proof_lines_batch, batches):
                for sha, n_lines in res:
                    blob_proof_lines[sha] = n_lines
    else:
        for sha, n_lines in _scan_proof_lines_batch(scan_items):
            blob_proof_lines[sha] = n_lines

    refactor_rows: list[dict[str, Any]] = []
    campaign_rows: list[dict[str, Any]] = []
    refactor_by_date: dict[str, int] = defaultdict(int)
    campaign_by_date: dict[str, int] = defaultdict(int)
    refactor_commits = 0
    refactor_net_saved = 0
    tagged_commits = 0
    tagged_saved = 0

    for c in selected_commits:
        before = sum(
            blob_proof_lines.get(old_sha, 0)
            for _, old_sha, _ in c["changes"]
            if old_sha != _NULL_SHA
        )
        after = sum(
            blob_proof_lines.get(new_sha, 0)
            for _, _, new_sha in c["changes"]
            if new_sha != _NULL_SHA
        )
        saved = before - after
        row = {
            "sha": c["sha"][:10],
            "pr": c["pr"],
            "date": c["date"],
            "subject": c["subject"],
            "before": before,
            "after": after,
            "saved": saved,
            "tagged": c["is_tagged"],
        }
        if c["is_refactor"]:
            refactor_commits += 1
            refactor_net_saved += saved
            refactor_by_date[c["date"]] += saved
            refactor_rows.append(row)
        if c["is_tagged"]:
            tagged_commits += 1
            tagged_saved += saved
            campaign_by_date[c["date"]] += saved
            campaign_rows.append(row)

    top_saves = sorted(
        [r for r in refactor_rows if r["saved"] > 0],
        key=lambda r: (-r["saved"], r["date"], r["sha"]),
    )[:25]
    campaign_saves = sorted(
        campaign_rows,
        key=lambda r: (-r["saved"], r["date"], r["sha"]),
    )[:25]

    return {
        "available": True,
        "baseline_sha": baseline_sha,
        "baseline_proof_lines": baseline_proof_lines,
        "current_proof_lines": current_proof_lines,
        "repo_net_delta": current_proof_lines - baseline_proof_lines,
        "total_commits_since_baseline": total_commits,
        "refactor_commits": refactor_commits,
        "refactor_net_saved": refactor_net_saved,
        "campaign_tagged_commits": tagged_commits,
        "campaign_tagged_saved": tagged_saved,
        "checkpoints": list(CAMPAIGN_CHECKPOINTS),
        "series": _cumulative_series(refactor_by_date),
        "campaign_series": _cumulative_series(campaign_by_date),
        "top_saves": top_saves,
        "campaign_saves": campaign_saves,
    }


def _count_baseline_json(key: str, raw: str) -> dict[str, Any]:
    """Count per-schema entries/findings and actual gaps for each `scripts/*_baseline.json`."""
    data = json.loads(raw)
    if not isinstance(data, dict):
        if isinstance(data, list):
            return {"entries": len(data), "gaps": len(data), "detail": {}}
        return {"entries": 0, "gaps": 0, "detail": {}}

    if key in ("dead_code", "projection_chains"):
        # Schema: `{path: [finding, ...]}`.
        total = sum(len(v) if isinstance(v, list) else 1 for v in data.values())
        return {"entries": total, "gaps": total, "detail": {"files": len(data)}}
    if key == "encoding_readability":
        # Schema: `{path: {term: decl_count}}`.
        total = sum(len(v) if isinstance(v, dict) else 1 for v in data.values())
        return {"entries": total, "gaps": total, "detail": {"files": len(data)}}
    if key == "tidy_surface":
        # Schema: `{path: decl_count}`.
        total = sum(int(v) if isinstance(v, int) else 1 for v in data.values())
        return {"entries": total, "gaps": total, "detail": {"files": len(data)}}
    if key == "hardness_assumptions":
        # Schema: `{docstrings: [...], locators: [...], headlines: [...]}`.
        sub = {k: len(v) for k, v in data.items() if isinstance(v, (list, dict))}
        total = sum(sub.values())
        return {"entries": total, "gaps": total, "detail": sub}
    if key == "reduction_witnesses":
        # Schema: `{decl: {"kind": "gap" | "via_certified_program" | "exempt", ...}}`.
        kinds = Counter(
            v.get("kind", "unknown") if isinstance(v, dict) else "unknown"
            for v in data.values()
        )
        return {
            "entries": len(data),
            "gaps": int(kinds.get("gap", 0)),
            "detail": dict(sorted(kinds.items())),
        }
    if key == "security_premises":
        # Schema: `{decl: {"module": ..., "premises": [...], "why": ...}}`.
        # Entries document reviewed allowed premises (rules (a)/(c)/conditional helpers) as well as
        # any #5293 misformalization gaps (`scripts/check_security_premises.py`).
        gaps = 0
        for v in data.values():
            if not isinstance(v, dict):
                gaps += 1
                continue
            why = str(v.get("why", "")).strip()
            if not why or "#5293" in why:
                gaps += 1
        reviewed = len(data) - gaps
        return {
            "entries": len(data),
            "gaps": gaps,
            "detail": {"reviewed": reviewed, "gaps": gaps},
        }
    return {"entries": len(data), "gaps": len(data), "detail": {}}


def compute_allowlists_and_tooling(repo: Path, ref: str | None) -> dict[str, Any]:
    """Count allowlist entries, baseline-debt JSON entries, and `scripts/` / `tools/` footprint."""
    allowlists: list[dict[str, Any]] = []
    allowlist_total = 0
    for key, rel_path, label in ALLOWLIST_FILES:
        text = _read_single_text(repo, ref, rel_path)
        if text is None:
            entries = 0
            exists = False
        else:
            exists = True
            entries = sum(
                1 for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("#")
            )
        allowlist_total += entries
        allowlists.append({
            "key": key,
            "path": rel_path,
            "label": label,
            "entries": entries,
            "exists": exists,
        })

    baselines: list[dict[str, Any]] = []
    baseline_entries_total = 0
    baseline_gaps_total = 0
    for key, rel_path, label in BASELINE_JSON_FILES:
        text = _read_single_text(repo, ref, rel_path)
        if text is None:
            info = {"entries": 0, "gaps": 0, "detail": {}}
            exists = False
        else:
            exists = True
            try:
                info = _count_baseline_json(key, text)
            except json.JSONDecodeError:
                info = {"entries": 0, "gaps": 0, "detail": {}}
        baseline_entries_total += info["entries"]
        baseline_gaps_total += info["gaps"]
        baselines.append({
            "key": key,
            "path": rel_path,
            "label": label,
            "entries": info["entries"],
            "gaps": info["gaps"],
            "detail": info["detail"],
            "exists": exists,
        })

    script_entries = _read_tree_entries(repo, ref, "scripts")
    tool_entries = _read_tree_entries(repo, ref, "tools")

    py_files = [p for p, _ in script_entries if p.endswith(".py")]
    test_py = [p for p in py_files if Path(p).name.startswith("test_")]
    sh_files = [p for p, _ in script_entries if p.endswith(".sh")]
    lean_files = [p for p, _ in script_entries if p.endswith(".lean")]
    script_texts = _load_texts(repo, ref, script_entries)
    script_lines = sum(len(t.splitlines()) for _, t in script_texts)

    return {
        "allowlists": allowlists,
        "allowlist_total": allowlist_total,
        "baselines": baselines,
        "baseline_entries_total": baseline_entries_total,
        "baseline_gaps_total": baseline_gaps_total,
        "scripts": {
            "total_files": len(script_entries),
            "python_files": len(py_files),
            "python_non_test": len(py_files) - len(test_py),
            "python_tests": len(test_py),
            "shell_files": len(sh_files),
            "lean_files": len(lean_files),
            "total_lines": script_lines,
        },
        "tools": {
            "total_files": len(tool_entries),
        },
    }


def build_quality_observatory(
    repo: Path,
    ref: str | None = "HEAD",
    max_workers: int | None = None,
) -> dict[str, Any]:
    """Compute the full 6-metric Quality Observatory payload for `repo` at `ref`."""
    repo = Path(repo).resolve()
    workers = max_workers if max_workers is not None else min(8, os.cpu_count() or 1)

    sha = ""
    if ref is not None and _has_git_ref(repo, ref):
        sha = _git_output(repo, "rev-parse", ref).decode("ascii").strip()

    lib_entries = [
        (p, s)
        for p, s in _read_tree_entries(repo, ref, "CslibFrontier")
        if p.endswith(".lean")
    ]
    lib_texts = _load_texts(repo, ref, lib_entries)

    if workers > 1 and len(lib_texts) >= 200:
        chunk = max(64, (len(lib_texts) + workers * 3 - 1) // (workers * 3))
        batches = [lib_texts[i : i + chunk] for i in range(0, len(lib_texts), chunk)]
        records: list[dict[str, Any]] = []
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for part in pool.map(_scan_batch, batches):
                records.extend(part)
    else:
        records = _scan_batch(lib_texts)

    # 1. Proof-body health
    all_proof_lengths: list[int] = []
    all_long_proofs: list[dict[str, Any]] = []
    total_lines = 0
    total_code = 0
    total_proof_lines = 0
    over_60 = 0
    over_100 = 0
    over_200 = 0
    over_100_lines = 0

    for r in records:
        total_lines += r["lines"]
        total_code += r["code"]
        total_proof_lines += r["proof_lines"]
        over_60 += r["over_60"]
        over_100 += r["over_100"]
        over_200 += r["over_200"]
        over_100_lines += r["over_100_lines"]
        all_proof_lengths.extend(r["proof_lengths"])
        for row in r["long_rows"]:
            all_long_proofs.append({
                "name": row["name"],
                "path": r["path"],
                "module": r["module"],
                "area": r["area"],
                "line": row["line"],
                "lines": row["lines"],
            })

    all_proof_lengths.sort()
    all_long_proofs.sort(key=lambda x: (-x["lines"], x["path"], x["line"]))
    n_proofs = len(all_proof_lengths)

    proof_health = {
        "total_proofs": n_proofs,
        "total_proof_lines": total_proof_lines,
        "median": _percentile(all_proof_lengths, 0.50),
        "mean": _round1(statistics.fmean(all_proof_lengths)) if all_proof_lengths else 0.0,
        "p90": _percentile(all_proof_lengths, 0.90),
        "p95": _percentile(all_proof_lengths, 0.95),
        "p99": _percentile(all_proof_lengths, 0.99),
        "max": all_proof_lengths[-1] if all_proof_lengths else 0,
        "over_60": over_60,
        "over_100": over_100,
        "over_200": over_200,
        "over_100_lines": over_100_lines,
        "top_long_proofs": all_long_proofs[:30],
    }

    # 2. #18835 proof-compression campaign progress
    campaign = compute_campaign_18835(
        repo,
        ref,
        current_proof_lines=total_proof_lines,
        max_workers=workers,
    )

    # 3. Proof idiom & automation density
    n_mods = len(records)
    denom_mods = max(n_mods, 1)
    denom_10k = max(total_code / 10_000.0, 1e-9)
    grind_files = sum(1 for r in records if r["uses_grind"])
    grind_calls = sum(r["grind_calls"] for r in records)
    grind_attrs = sum(r["grind_attrs"] for r in records)
    scoped_grind = sum(r["scoped_grind"] for r in records)
    grind_patterns = sum(r["grind_patterns"] for r in records)
    erw_total = sum(r["erw"] for r in records)
    unfold_total = sum(r["unfold"] for r in records)
    by_cases_total = sum(r["by_cases"] for r in records)
    smell_total = erw_total + unfold_total + by_cases_total

    top_smells = sorted(
        [
            {
                "module": r["module"],
                "path": r["path"],
                "area": r["area"],
                "lines": r["lines"],
                "code": r["code"],
                "proof_lines": r["proof_lines"],
                "erw": r["erw"],
                "unfold": r["unfold"],
                "by_cases": r["by_cases"],
                "smells": r["erw"] + r["unfold"] + r["by_cases"],
                "grind_calls": r["grind_calls"],
            }
            for r in records
            if (r["erw"] + r["unfold"] + r["by_cases"]) > 0
        ],
        key=lambda x: (-x["smells"], -x["erw"], x["path"]),
    )[:30]

    idioms = {
        "grind_files": grind_files,
        "grind_file_pct": _round1(100.0 * grind_files / denom_mods),
        "grind_calls": grind_calls,
        "grind_attrs": grind_attrs,
        "scoped_grind_tags": scoped_grind,
        "grind_patterns": grind_patterns,
        "erw": erw_total,
        "unfold": unfold_total,
        "by_cases": by_cases_total,
        "smell_total": smell_total,
        "erw_per_10k_code": _round2(erw_total / denom_10k) if total_code else 0.0,
        "unfold_per_10k_code": _round2(unfold_total / denom_10k) if total_code else 0.0,
        "by_cases_per_10k_code": _round2(by_cases_total / denom_10k) if total_code else 0.0,
        "smell_per_10k_code": _round2(smell_total / denom_10k) if total_code else 0.0,
        "top_smell_modules": top_smells,
    }

    # 4. Dependency topology & hub health (excluding CslibFrontier.Init)
    topo = compute_topology(records)
    fan_in_by_mod = topo.pop("_fan_in_by_mod")
    reach_by_mod = topo.pop("_reach_by_mod")

    # 5. Monolith inventory (>= 1,500L warning band; > 2,000L over check_hygiene cap)
    file_line_counts = sorted(r["lines"] for r in records)
    mono_rows = sorted(
        [
            {
                "module": r["module"],
                "path": r["path"],
                "area": r["area"],
                "lines": r["lines"],
                "code": r["code"],
                "proof_lines": r["proof_lines"],
                "proof_count": r["proof_count"],
                "grind_calls": r["grind_calls"],
                "erw": r["erw"],
                "unfold": r["unfold"],
                "by_cases": r["by_cases"],
                "fan_in": fan_in_by_mod.get(r["module"], 0),
                "reach": reach_by_mod.get(r["module"], 0),
            }
            for r in records
            if r["lines"] >= MONOLITH_WARN
        ],
        key=lambda x: (-x["lines"], x["path"]),
    )
    ge_1500 = len(mono_rows)
    gt_2000 = sum(1 for r in mono_rows if r["lines"] > MONOLITH_CAP)
    monoliths = {
        "warn_threshold": MONOLITH_WARN,
        "cap_threshold": MONOLITH_CAP,
        "ge_1500_count": ge_1500,
        "gt_2000_count": gt_2000,
        "ge_1500_pct": _round2(100.0 * ge_1500 / denom_mods),
        "gt_2000_pct": _round2(100.0 * gt_2000 / denom_mods),
        "median_lines": _percentile(file_line_counts, 0.50),
        "p95_lines": _percentile(file_line_counts, 0.95),
        "max_lines": file_line_counts[-1] if file_line_counts else 0,
        "modules": mono_rows,
    }

    # 6. Allowlists, baseline debt & scripts/ footprint
    tooling = compute_allowlists_and_tooling(repo, ref)

    # Unified per-area health table
    by_area_recs: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        by_area_recs[r["area"]].append(r)

    area_order = [*AREAS] + ([OTHER_AREA] if OTHER_AREA in by_area_recs else [])
    areas_table: list[dict[str, Any]] = []
    for area in area_order:
        arecs = by_area_recs.get(area, [])
        if not arecs:
            continue
        a_mods = len(arecs)
        a_lines = sum(r["lines"] for r in arecs)
        a_code = sum(r["code"] for r in arecs)
        a_plens = sorted(n for r in arecs for n in r["proof_lengths"])
        a_plines = sum(a_plens)
        a_over100 = sum(r["over_100"] for r in arecs)
        a_grind = sum(1 for r in arecs if r["uses_grind"])
        a_erw = sum(r["erw"] for r in arecs)
        a_unfold = sum(r["unfold"] for r in arecs)
        a_byc = sum(r["by_cases"] for r in arecs)
        a_smells = a_erw + a_unfold + a_byc
        topo_arecs = [r for r in arecs if r["module"] != INIT_MODULE]
        a_leaf = sum(1 for r in topo_arecs if fan_in_by_mod.get(r["module"], 0) <= 1)
        a_leaf_pct = _round1(100.0 * a_leaf / len(topo_arecs)) if topo_arecs else 0.0
        a_1500 = sum(1 for r in arecs if r["lines"] >= MONOLITH_WARN)
        a_gt2000 = sum(1 for r in arecs if r["lines"] > MONOLITH_CAP)
        areas_table.append({
            "area": area,
            "modules": a_mods,
            "lines": a_lines,
            "code": a_code,
            "proof_count": len(a_plens),
            "proof_lines": a_plines,
            "median_proof": _percentile(a_plens, 0.50),
            "p95_proof": _percentile(a_plens, 0.95),
            "over_100": a_over100,
            "grind_files": a_grind,
            "grind_pct": _round1(100.0 * a_grind / max(a_mods, 1)),
            "erw": a_erw,
            "unfold": a_unfold,
            "by_cases": a_byc,
            "smell_per_10k": _round2(a_smells / max(a_code / 10_000.0, 1e-9)) if a_code else 0.0,
            "leaf_pct": a_leaf_pct,
            "ge_1500": a_1500,
            "gt_2000": a_gt2000,
        })

    return {
        "schema_version": 1,
        "sha": sha,
        "totals": {
            "modules": n_mods,
            "lines": total_lines,
            "code": total_code,
        },
        "proof_health": proof_health,
        "campaign_18835": campaign,
        "idioms": idioms,
        "topology": topo,
        "monoliths": monoliths,
        "allowlists_and_tooling": tooling,
        "areas": areas_table,
    }


def format_summary(q: dict[str, Any]) -> str:
    """Render a compact human-readable 6-metric snapshot report."""
    ph = q["proof_health"]
    c = q["campaign_18835"]
    id_ = q["idioms"]
    top = q["topology"]
    mo = q["monoliths"]
    at = q["allowlists_and_tooling"]
    sha = q["sha"][:10] if q["sha"] else "working-tree"
    lines = [
        f"Quality Observatory snapshot ({sha})",
        f"  Library: {q['totals']['modules']:,} modules · {q['totals']['lines']:,} lines ({q['totals']['code']:,} code)",
        f"  1. Proof health: {ph['total_proof_lines']:,} proof lines across {ph['total_proofs']:,} proofs "
        f"(median {ph['median']}, p95 {ph['p95']}, max {ph['max']}; >100L: {ph['over_100']:,})",
    ]
    if c["available"]:
        lines.append(
            f"  2. #18835 compression (since {c['baseline_sha']}): {c['campaign_tagged_saved']:,} net proof lines "
            f"across {c['campaign_tagged_commits']:,} linked commits "
            f"(repo-wide refactors: {c['refactor_net_saved']:,} across {c['refactor_commits']:,}; "
            f"total delta: {c['repo_net_delta']:+,})"
        )
    else:
        lines.append(
            f"  2. #18835 compression: baseline {c['baseline_sha']} not in history "
            f"(total delta vs baseline: {c['repo_net_delta']:+,})"
        )
    al_parts = ", ".join(f"{a['key']}={a['entries']}" for a in at["allowlists"])
    lines.extend([
        f"  3. Idioms & automation: grind in {id_['grind_files']:,}/{q['totals']['modules']:,} modules "
        f"({id_['grind_file_pct']}%, {id_['grind_calls']:,} tactic calls, {id_['scoped_grind_tags']:,} scoped grind, "
        f"{id_['grind_patterns']:,} grind_pattern); "
        f"erw={id_['erw']:,}, unfold={id_['unfold']:,}, by_cases={id_['by_cases']:,} "
        f"({id_['smell_per_10k_code']}/10K code)",
        f"  4. Topology (excl. Init): {top['leaf_count']:,}/{top['total_modules']:,} ≤1-importer leaves "
        f"({top['leaf_pct']}%), {top['zero_importer_count']:,} zero-importer ({top['zero_importer_pct']}%), "
        f"max direct fan-in {top['max_fan_in']:,}",
        f"  5. Monoliths: {mo['ge_1500_count']:,} ≥1,500L · {mo['gt_2000_count']:,} >2,000L "
        f"(max {mo['max_lines']:,}L, p95 {mo['p95_lines']}L)",
        f"  6. Allowlists & tooling: {at['allowlist_total']:,} allowlist entries ({al_parts}), "
        f"{at['baseline_gaps_total']:,} baseline gaps ({at['baseline_entries_total']:,} tracked entries) "
        f"across {len(at['baselines'])} JSON baselines, "
        f"{at['scripts']['total_files']:,} scripts/ files ({at['scripts']['python_files']:,} .py, "
        f"{at['scripts']['total_lines']:,} lines)",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=REPO_ROOT, help="Repository root")
    p.add_argument("--ref", default="HEAD", help="Git ref to inspect (or empty for working tree)")
    p.add_argument("--json", type=Path, help="Write JSON snapshot to this path")
    p.add_argument("--summary", action="store_true", help="Print compact 6-metric summary")
    p.add_argument("--jobs", type=int, default=None, help="Worker processes (1 for serial)")
    args = p.parse_args(argv)

    ref = args.ref or None
    q = build_quality_observatory(args.repo, ref=ref, max_workers=args.jobs)
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(q, indent=2) + "\n", encoding="utf-8")
    if args.summary or not args.json:
        print(format_summary(q))


if __name__ == "__main__":
    main()
