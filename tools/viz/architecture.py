#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Interactive Library Architecture & Cross-Domain Dependency Graph data builder.

Computes the architecture payload embedded in `viz/architecture.html` (and available via
standalone CLI `python3 -B tools/viz/architecture.py [--ref origin/main] [--summary] [--json FILE]`):

1. Top-level area dependency graph (`AREAS` × directed cross-area imports), including exact
   `Foundations → Downstream` upward-leak highlighting consistent with
   `scripts/check_foundations_layering.py` (`ALLOWED_PREFIXES = {"Foundations", "Init", "Tactic"}`)
   and exact 1-based source line anchors for every upward-leak import.
2. Fan-in / fan-out hub explorer & cross-domain bridge catalog (consistently excluding
   `CslibFrontier.Init` from both the node set and edge set), reporting unrestricted transitive
   library import reach (`history.reach`, matching `modules.html`; note Lake 5 private `import`s
   narrow actual rebuilds in `scripts/check_hub_impact.py`), tier badges (`≥ 1,000` / `≥ 500`),
   and cross-area fan-in/fan-out degrees.
3. Clickable cross-domain bridges per directed area pair `A → B`: top imported target modules
   and top importing consumer modules with `modules.html#m=...` short keys (stripping the
   `CslibFrontier.` prefix to match `site_data.modules()`).
4. Monolith burn-down curve (`> 2,000L` strict cap matching `scripts/check_hygiene.py --max-lines 2000`
   and `≥ 1,500L` near-cap) across UTC days from first-parent history (`H.daily()`), alongside
   `#18835` / `#18890` linked-campaign progress cleanly separated from repository-wide `refactor…`
   context since baseline `913c03fc6f` (using `%ct` committer timestamps and
   `--diff-merges=first-parent`).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import datetime as dt
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(HERE), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import check_foundations_layering as cfl  # noqa: E402
import history as h  # noqa: E402
import proof_lengths as pl  # noqa: E402

INIT_MODULE = "CslibFrontier.Init"
MONOLITH_WARN = 1500
MONOLITH_CAP = 2000  # Strict `lines > 2000` matches `scripts/check_hygiene.py --max-lines 2000`.
CRITICAL_REACH = 1000  # Unrestricted transitive library import reach tier.
HIGH_REACH = 500
MODERATE_REACH = 100

CAMPAIGN_BASELINE = "913c03fc6f"
CAMPAIGN_CHECKPOINTS = (
    {"label": "Checkpoint 1", "target": 50_000, "note": "compare approaches across areas"},
    {"label": "10% goal", "target": 355_397, "note": "10% of 913c03fc6f baseline"},
    {"label": "20% stretch", "target": 710_793, "note": "20% stretch goal"},
)

# Deterministic architectural layer assignment (0 = Foundation, 1 = Core, 2 = Applied Domains).
AREA_TIERS: dict[str, int] = {
    "Foundations": 0,
    "Tactic": 0,
    "DataStructure": 1,
    "Probability": 1,
    "Logics": 1,
    "Languages": 1,
    "Algorithms": 2,
    "Computability": 2,
    "Crypto": 2,
    "GameTheory": 2,
    "MachineLearning": 2,
    "Privacy": 2,
}
TIER_LABELS: tuple[str, ...] = (
    "Tier 0 · Foundations & Tactics",
    "Tier 1 · Core Structures, Logic & Probability",
    "Tier 2 · Algorithms, Complexity, Crypto & Domains",
)

_PR_RE = re.compile(r"\(#(\d+)\)")
_CAMPAIGN_ISSUE_RE = re.compile(r"#(?:18835|18890)\b")
_REFACTOR_SUBJECT_RE = re.compile(r'^(?:revert\s+"?)?refactor\b', re.IGNORECASE)
_NULL_SHA = "0" * 40


def short_module(module: str) -> str:
    """Return the `site_data.modules()` short key (without the `CslibFrontier.` prefix)."""
    return module.removeprefix("CslibFrontier.")


def _hub_tier(reach_val: int) -> str:
    if reach_val >= CRITICAL_REACH:
        return "critical"
    if reach_val >= HIGH_REACH:
        return "high"
    if reach_val >= MODERATE_REACH:
        return "moderate"
    return "normal"


def _batch_cat_files(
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
            if len(parts) >= 2 and parts[1] == "missing":
                continue
            if len(parts) < 3:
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


def _exact_upward_leaks(
    repo: Path,
    tree: dict[str, str],
    mod_to_path: dict[str, str],
    graph: dict[str, list[str]],
) -> list[dict[str, Any]]:
    """Compute exact deduplicated `Foundations → Downstream` reverse imports matching
    `scripts/check_foundations_layering.py`, with 1-based source line anchors."""
    candidate_paths: list[str] = []
    for mod, deps in graph.items():
        path = mod_to_path.get(mod)
        if not path or not path.startswith("CslibFrontier/Foundations/"):
            continue
        if any(
            (len(parts := dep.split(".")) >= 2 and parts[0] == "CslibFrontier"
             and parts[1] not in cfl.ALLOWED_PREFIXES)
            for dep in deps
        ):
            candidate_paths.append(path)

    candidate_paths.sort()
    blob_specs = [tree[p] for p in candidate_paths if p in tree]
    blobs = _batch_cat_files(repo, blob_specs) if blob_specs and repo.is_dir() else {}

    leaks: list[dict[str, Any]] = []
    for path in candidate_paths:
        src_mod = h.module_of(path)
        src_short = short_module(src_mod)
        raw = blobs.get(tree.get(path, ""))
        parsed_rows: list[tuple[int, str, str]] | None = None
        if raw is not None:
            text = raw.decode("utf-8", errors="replace")
            try:
                parsed_rows = cfl.find_downstream_imports(text)
            except cfl.AmbiguousHeader:
                parsed_rows = None
        if parsed_rows is not None:
            seen_dst: set[str] = set()
            for lineno, dst_mod, domain in parsed_rows:
                if dst_mod in seen_dst:
                    continue
                seen_dst.add(dst_mod)
                dst_path = mod_to_path.get(dst_mod, dst_mod.replace(".", "/") + ".lean")
                leaks.append({
                    "src": src_short,
                    "src_path": path,
                    "line": lineno,
                    "dst": short_module(dst_mod),
                    "dst_area": domain if domain in AREA_TIERS else h.OTHER,
                    "dst_path": dst_path,
                })
        else:
            # Fallback when blobs are unreadable or header parsing is ambiguous.
            for dst_mod in sorted(set(graph.get(src_mod, []))):
                parts = dst_mod.split(".")
                if len(parts) >= 2 and parts[0] == "CslibFrontier" and parts[1] not in cfl.ALLOWED_PREFIXES:
                    dst_path = mod_to_path.get(dst_mod, dst_mod.replace(".", "/") + ".lean")
                    leaks.append({
                        "src": src_short,
                        "src_path": path,
                        "line": 1,
                        "dst": short_module(dst_mod),
                        "dst_area": parts[1] if parts[1] in AREA_TIERS else h.OTHER,
                        "dst_path": dst_path,
                    })

    leaks.sort(key=lambda r: (r["dst_area"], r["src"], r["line"], r["dst"]))
    return leaks


def _blob_info(H: h.History, blob_sha: str) -> h.BlobInfo | None:
    blobs = H.blobs
    data = getattr(blobs, "data", blobs)
    return data.get(blob_sha)


def monolith_burndown_row(
    H: h.History, day: dt.date, commit: Any, tree: dict[str, str]
) -> dict[str, Any]:
    """Compute one UTC-day monolith burn-down row from a single `H.daily()` snapshot."""
    gt_2000 = 0
    ge_1500 = 0
    max_lines = 0
    total_mods = 0
    for p, blob_sha in tree.items():
        if not h.is_library(p):
            continue
        if h.module_of(p) == INIT_MODULE:
            continue
        info = _blob_info(H, blob_sha)
        if info is None:
            continue
        total_mods += 1
        ln = info.lines
        if ln > max_lines:
            max_lines = ln
        if ln >= MONOLITH_WARN:
            ge_1500 += 1
            if ln > MONOLITH_CAP:
                gt_2000 += 1
    return {
        "date": day.isoformat(),
        "sha": (commit.sha if hasattr(commit, "sha") else str(commit))[:10],
        "modules": total_mods,
        "gt_2000": gt_2000,
        "ge_1500": ge_1500,
        "max_lines": max_lines,
    }


def _monolith_burndown_series(H: h.History) -> list[dict[str, Any]]:
    """Replay UTC daily monolith counts (`> 2,000L` and `≥ 1,500L`) from `H.daily()`."""
    return [monolith_burndown_row(H, day, commit, tree) for day, commit, tree in H.daily()]


def _proof_lines_of_bytes(raw: bytes | None, path: str) -> int:
    if not raw:
        return 0
    try:
        text = raw.decode("utf-8", errors="replace")
        return sum(int(p["body_lines"]) for p in pl.scan(text, path))
    except Exception:
        return 0


def _campaign_progress(repo: Path, head_sha: str) -> dict[str, Any]:
    """Compute `#18835` / `#18890` linked-campaign progress cleanly separated from repo-wide
    `refactor…` context since `CAMPAIGN_BASELINE` (`913c03fc6f`).

    Uses `--first-parent --diff-merges=first-parent` and `%ct` (committer/merge timestamp) so
    squash-merged PRs plot on their landing date and merge commits emit diffs consistently.
    """
    unavailable: dict[str, Any] = {
        "available": False,
        "baseline_sha": CAMPAIGN_BASELINE,
        "checkpoints": list(CAMPAIGN_CHECKPOINTS),
        "linked": {"commits": 0, "proof_saved": 0, "gt_2000_delta": 0, "ge_1500_delta": 0},
        "repo_refactor": {"commits": 0, "proof_saved": 0, "gt_2000_delta": 0, "ge_1500_delta": 0},
        "linked_commits": [],
        "top_refactor_commits": [],
    }
    if not repo.is_dir():
        return unavailable

    chk = subprocess.run(
        ["git", "-C", str(repo), "merge-base", "--is-ancestor", CAMPAIGN_BASELINE, head_sha],
        capture_output=True,
    )
    if chk.returncode != 0:
        return unavailable

    log_proc = subprocess.run(
        [
            "git", "-C", str(repo), "log", "--first-parent", "--diff-merges=first-parent",
            "--reverse", "--raw", "--no-renames", "--no-abbrev",
            "--format=%x1eCOMMIT%x1f%H%x1f%ct%x1f%s%x1f%b%x1d",
            f"{CAMPAIGN_BASELINE}..{head_sha}",
            "--", "CslibFrontier/",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if log_proc.returncode != 0:
        return unavailable

    commits: list[dict[str, Any]] = []
    for rec in log_proc.stdout.split("\x1eCOMMIT\x1f"):
        if not rec or "\x1d" not in rec:
            continue
        header, raw_block = rec.split("\x1d", 1)
        h_parts = header.split("\x1f", 3)
        if len(h_parts) < 4:
            continue
        sha, ct_s, subject, body = h_parts
        is_linked = bool(_CAMPAIGN_ISSUE_RE.search(subject) or _CAMPAIGN_ISSUE_RE.search(body))
        is_refactor = bool(_REFACTOR_SUBJECT_RE.match(subject))
        if not (is_linked or is_refactor):
            continue
        changes: list[tuple[str, str, str]] = []
        for line in raw_block.splitlines():
            if not line.startswith(":"):
                continue
            meta_part, _, path_part = line.partition("\t")
            parts = meta_part.split()
            if len(parts) >= 5 and path_part.endswith(".lean"):
                changes.append((path_part, parts[2], parts[3]))
        commits.append({
            "sha": sha,
            "ct": int(ct_s),
            "date": dt.datetime.fromtimestamp(int(ct_s), dt.timezone.utc).date().isoformat(),
            "subject": subject,
            "is_linked": is_linked,
            "is_refactor": is_refactor,
            "changes": changes,
        })

    blob_shas: list[str] = []
    for c in commits:
        for _, old_sha, new_sha in c["changes"]:
            if old_sha != _NULL_SHA:
                blob_shas.append(old_sha)
            if new_sha != _NULL_SHA:
                blob_shas.append(new_sha)
    blobs = _batch_cat_files(repo, blob_shas)
    proof_cache: dict[tuple[str, str], int] = {}
    line_cache: dict[str, int] = {}

    def get_lines(sha: str) -> int:
        if sha == _NULL_SHA:
            return 0
        if sha not in line_cache:
            raw = blobs.get(sha)
            line_cache[sha] = len(raw.splitlines()) if raw else 0
        return line_cache[sha]

    def get_proofs(sha: str, path: str) -> int:
        if sha == _NULL_SHA:
            return 0
        key = (sha, path)
        if key not in proof_cache:
            proof_cache[key] = _proof_lines_of_bytes(blobs.get(sha), path)
        return proof_cache[key]

    linked_totals = {"commits": 0, "proof_saved": 0, "gt_2000_delta": 0, "ge_1500_delta": 0}
    refactor_totals = {"commits": 0, "proof_saved": 0, "gt_2000_delta": 0, "ge_1500_delta": 0}
    linked_rows: list[dict[str, Any]] = []
    refactor_rows: list[dict[str, Any]] = []

    for c in commits:
        saved = 0
        d_gt2k = 0
        d_ge1500 = 0
        areas_hit: Counter[str] = Counter()
        for path, old_sha, new_sha in c["changes"]:
            old_p = get_proofs(old_sha, path)
            new_p = get_proofs(new_sha, path)
            saved += old_p - new_p
            old_l = get_lines(old_sha)
            new_l = get_lines(new_sha)
            d_gt2k += int(new_l > MONOLITH_CAP) - int(old_l > MONOLITH_CAP)
            d_ge1500 += int(new_l >= MONOLITH_WARN) - int(old_l >= MONOLITH_WARN)
            areas_hit[h.area_of(path)] += 1

        pr_m = _PR_RE.search(c["subject"])
        area = areas_hit.most_common(1)[0][0] if areas_hit else h.OTHER
        row = {
            "sha": c["sha"][:10],
            "date": c["date"],
            "pr": int(pr_m.group(1)) if pr_m else None,
            "area": area,
            "subject": c["subject"],
            "proof_saved": saved,
            "gt_2000_delta": d_gt2k,
            "ge_1500_delta": d_ge1500,
            "files": len(c["changes"]),
        }
        if c["is_linked"]:
            linked_totals["commits"] += 1
            linked_totals["proof_saved"] += saved
            linked_totals["gt_2000_delta"] += d_gt2k
            linked_totals["ge_1500_delta"] += d_ge1500
            linked_rows.append(row)
        if c["is_refactor"]:
            refactor_totals["commits"] += 1
            refactor_totals["proof_saved"] += saved
            refactor_totals["gt_2000_delta"] += d_gt2k
            refactor_totals["ge_1500_delta"] += d_ge1500
            refactor_rows.append(row)

    linked_rows.sort(key=lambda r: (-r["proof_saved"], r["date"]))
    refactor_rows.sort(key=lambda r: (-r["proof_saved"], r["date"]))

    return {
        "available": True,
        "baseline_sha": CAMPAIGN_BASELINE,
        "checkpoints": list(CAMPAIGN_CHECKPOINTS),
        "linked": linked_totals,
        "repo_refactor": refactor_totals,
        "linked_commits": linked_rows[:30],
        "top_refactor_commits": refactor_rows[:25],
    }


def build_architecture(
    H: h.History, *, burndown: list[dict[str, Any]] | None = None
) -> dict[str, Any]:
    """Compute the full interactive Architecture & Cross-Domain Dependency payload from `H`."""
    tree = H.head()
    head = H.commits[-1]

    # Build library module map excluding `CslibFrontier.Init` from BOTH node set and edge set.
    mod_to_path: dict[str, str] = {}
    mod_info: dict[str, h.BlobInfo] = {}
    for p, blob_sha in tree.items():
        if not h.is_library(p):
            continue
        mod = h.module_of(p)
        if mod == INIT_MODULE:
            continue
        info = _blob_info(H, blob_sha)
        if info is None:
            continue
        mod_to_path[mod] = p
        mod_info[mod] = info

    raw_graph = h.import_graph(H.blobs, tree)
    graph: dict[str, list[str]] = {}
    for mod in mod_info:
        deps = [d for d in raw_graph.get(mod, []) if d in mod_info and d != mod]
        graph[mod] = deps

    reverse: dict[str, list[str]] = {mod: [] for mod in mod_info}
    for src, deps in graph.items():
        for dst in deps:
            reverse[dst].append(src)

    reach_map = h.reach(graph)
    longest_len, _ = h.longest_chain(graph)

    # Per-area aggregates and directed cross-area bridge tracking.
    area_mods: dict[str, list[str]] = defaultdict(list)
    for mod, p in mod_to_path.items():
        area_mods[h.area_of(p)].append(mod)

    internal_edges: Counter[str] = Counter()
    out_cross_edges: Counter[str] = Counter()
    in_cross_edges: Counter[str] = Counter()

    pair_count: Counter[tuple[str, str]] = Counter()
    pair_src_mods: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    pair_dst_mods: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)

    mod_in_areas: dict[str, set[str]] = defaultdict(set)
    mod_out_areas: dict[str, set[str]] = defaultdict(set)
    mod_cross_in_count: Counter[str] = Counter()
    mod_cross_out_count: Counter[str] = Counter()

    total_edges = 0
    cross_area_edges = 0

    for src, deps in graph.items():
        sa = h.area_of(mod_to_path[src])
        for dst in deps:
            total_edges += 1
            da = h.area_of(mod_to_path[dst])
            if sa == da:
                internal_edges[sa] += 1
            elif sa in AREA_TIERS and da in AREA_TIERS:
                cross_area_edges += 1
                out_cross_edges[sa] += 1
                in_cross_edges[da] += 1
                mod_out_areas[src].add(da)
                mod_in_areas[dst].add(sa)
                mod_cross_out_count[src] += 1
                mod_cross_in_count[dst] += 1
                pair = (sa, da)
                pair_count[pair] += 1
                pair_src_mods[pair][src] += 1
                pair_dst_mods[pair][dst] += 1

    repo_path = H.repo if isinstance(getattr(H, "repo", None), Path) else Path(".")
    upward_leaks = _exact_upward_leaks(repo_path, tree, mod_to_path, graph)
    upward_leak_files = len({r["src_path"] for r in upward_leaks})

    # Per-area node summaries.
    area_nodes: list[dict[str, Any]] = []
    for area in h.AREAS:
        mods = area_mods.get(area, [])
        n_mods = len(mods)
        code = sum(mod_info[m].code for m in mods)
        thms = sum(
            mod_info[m].decls.get("theorem", 0) + mod_info[m].decls.get("lemma", 0)
            for m in mods
        )
        gt_2000 = sum(1 for m in mods if mod_info[m].lines > MONOLITH_CAP)
        ge_1500 = sum(1 for m in mods if mod_info[m].lines >= MONOLITH_WARN)
        max_r = max((reach_map.get(m, 0) for m in mods), default=0)
        area_nodes.append({
            "name": area,
            "tier": AREA_TIERS[area],
            "modules": n_mods,
            "code": code,
            "theorems": thms,
            "internal_edges": internal_edges[area],
            "out_cross_edges": out_cross_edges[area],
            "in_cross_edges": in_cross_edges[area],
            "upward_leaks": sum(1 for r in upward_leaks if r["dst_area"] == area)
            if area != "Foundations" else len(upward_leaks),
            "monoliths_gt_2000": gt_2000,
            "monoliths_ge_1500": ge_1500,
            "max_reach": max_r,
        })

    # Directed cross-area edge list for interactive layered graph & matrix.
    area_edges: list[dict[str, Any]] = []
    for (sa, da), cnt in sorted(pair_count.items(), key=lambda kv: (-kv[1], kv[0])):
        is_leak = sa == "Foundations" and da not in cfl.ALLOWED_PREFIXES
        top_targets = [
            {
                "short": short_module(m),
                "path": mod_to_path[m],
                "importers": c,
                "reach": reach_map.get(m, 0),
            }
            for m, c in sorted(
                pair_dst_mods[(sa, da)].items(), key=lambda kv: (-kv[1], -reach_map.get(kv[0], 0), kv[0])
            )[:10]
        ]
        top_sources = [
            {
                "short": short_module(m),
                "path": mod_to_path[m],
                "imports": c,
                "lines": mod_info[m].lines,
            }
            for m, c in sorted(
                pair_src_mods[(sa, da)].items(), key=lambda kv: (-kv[1], -mod_info[kv[0]].lines, kv[0])
            )[:10]
        ]
        area_edges.append({
            "from": sa,
            "to": da,
            "count": cnt,
            "src_modules": len(pair_src_mods[(sa, da)]),
            "dst_modules": len(pair_dst_mods[(sa, da)]),
            "is_upward_leak": is_leak,
            "top_targets": top_targets,
            "top_sources": top_sources,
        })

    # Module-level hub / fan-out / cross-bridge / monolith catalogs.
    def mod_record(mod: str) -> dict[str, Any]:
        info = mod_info[mod]
        p = mod_to_path[mod]
        r_val = reach_map.get(mod, 0)
        return {
            "short": short_module(mod),
            "path": p,
            "area": h.area_of(p),
            "subarea": h.subarea_of(p),
            "lines": info.lines,
            "code": info.code,
            "theorems": info.decls.get("theorem", 0) + info.decls.get("lemma", 0),
            "fan_in": len(reverse[mod]),
            "fan_out": len(graph[mod]),
            "reach": r_val,
            "hub_tier": _hub_tier(r_val),
            "cross_area_in": len(mod_in_areas[mod]),
            "cross_area_out": len(mod_out_areas[mod]),
            "cross_in_edges": mod_cross_in_count[mod],
            "cross_out_edges": mod_cross_out_count[mod],
            "in_areas": sorted(mod_in_areas[mod]),
            "out_areas": sorted(mod_out_areas[mod]),
            "over_cap": info.lines > MONOLITH_CAP,
        }

    all_mods = list(mod_info)
    total_modules = len(all_mods)
    leaf_le_1 = sum(1 for m in all_mods if len(reverse[m]) <= 1)
    critical_hubs = sum(1 for m in all_mods if reach_map.get(m, 0) >= CRITICAL_REACH)
    high_hubs = sum(1 for m in all_mods if reach_map.get(m, 0) >= HIGH_REACH)
    monolith_mods = [m for m in all_mods if mod_info[m].lines >= MONOLITH_WARN]
    gt_2000_count = sum(1 for m in monolith_mods if mod_info[m].lines > MONOLITH_CAP)
    max_reach = max((reach_map.get(m, 0) for m in all_mods), default=0)

    top_hubs = [
        mod_record(m)
        for m in sorted(
            all_mods,
            key=lambda m: (-reach_map.get(m, 0), -len(reverse[m]), -mod_info[m].code, m),
        )[:120]
    ]
    top_fan_out = [
        mod_record(m)
        for m in sorted(
            all_mods,
            key=lambda m: (-len(graph[m]), -len(mod_out_areas[m]), -mod_info[m].lines, m),
        )[:100]
    ]
    top_cross_bridges = [
        mod_record(m)
        for m in sorted(
            (m for m in all_mods if mod_in_areas[m]),
            key=lambda m: (
                -len(mod_in_areas[m]),
                -mod_cross_in_count[m],
                -reach_map.get(m, 0),
                m,
            ),
        )[:120]
    ]
    monoliths = [
        mod_record(m)
        for m in sorted(
            monolith_mods,
            key=lambda m: (-mod_info[m].lines, -reach_map.get(m, 0), m),
        )
    ]

    burndown_series = burndown if burndown is not None else _monolith_burndown_series(H)
    campaign = _campaign_progress(repo_path, head.sha)

    return {
        "sha": head.sha,
        "time": head.time,
        "tier_labels": list(TIER_LABELS),
        "summary": {
            "total_modules": total_modules,
            "total_edges": total_edges,
            "cross_area_edges": cross_area_edges,
            "cross_area_pct": round(100.0 * cross_area_edges / total_edges, 1) if total_edges else 0.0,
            "area_edge_pairs": len(area_edges),
            "upward_leak_count": len(upward_leaks),
            "upward_leak_files": upward_leak_files,
            "critical_hubs": critical_hubs,
            "high_hubs": high_hubs,
            "leaf_le_1_count": leaf_le_1,
            "leaf_le_1_pct": round(100.0 * leaf_le_1 / total_modules, 1) if total_modules else 0.0,
            "max_reach": max_reach,
            "longest_chain": longest_len,
            "monoliths_gt_2000": gt_2000_count,
            "monoliths_ge_1500": len(monolith_mods),
        },
        "areas": area_nodes,
        "area_edges": area_edges,
        "upward_leaks": upward_leaks,
        "top_hubs": top_hubs,
        "top_fan_out": top_fan_out,
        "top_cross_bridges": top_cross_bridges,
        "monoliths": monoliths,
        "burndown": burndown_series,
        "campaign": campaign,
    }


def _format_summary(data: dict[str, Any]) -> str:
    s = data["summary"]
    c = data["campaign"]
    lines = [
        f"Architecture Snapshot ({data['sha'][:10]}):",
        f"  Modules (excl. Init):  {s['total_modules']:,} · {s['total_edges']:,} local import edges",
        f"  Cross-area imports:    {s['cross_area_edges']:,} ({s['cross_area_pct']}%) across {s['area_edge_pairs']} directed area pairs",
        f"  Upward leaks:          {s['upward_leak_count']:,} reverse imports across {s['upward_leak_files']} Foundations files",
        f"  Hubs & topology:       {s['critical_hubs']} critical (reach >= 1,000) · {s['high_hubs']} high (>= 500) · max reach {s['max_reach']:,} · longest chain {s['longest_chain']}",
        f"  Leaves (<= 1 importer):{s['leaf_le_1_count']:,} ({s['leaf_le_1_pct']}%)",
        f"  Monoliths:             {s['monoliths_gt_2000']} over-cap (> 2,000L) · {s['monoliths_ge_1500']} near-cap (>= 1,500L)",
    ]
    if c["available"]:
        lk = c["linked"]
        rf = c["repo_refactor"]
        lines.append(
            f"  #18835/#18890 linked:  {lk['commits']} commits, {lk['proof_saved']:,} proof lines saved "
            f"(Δ>2k: {lk['gt_2000_delta']:+d})"
        )
        lines.append(
            f"  Repo refactor context: {rf['commits']} commits, {rf['proof_saved']:,} proof lines saved "
            f"(Δ>2k: {rf['gt_2000_delta']:+d})"
        )
    else:
        lines.append("  #18835/#18890 campaign: unavailable (baseline 913c03fc6f not in history)")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument("--ref", default="HEAD", help="git revision to inspect (default: HEAD)")
    parser.add_argument("--cache", type=Path, default=None, help="optional History blob cache path")
    parser.add_argument("--json", type=Path, default=None, help="write JSON payload to FILE")
    parser.add_argument("--summary", action="store_true", help="print human-readable summary")
    args = parser.parse_args(argv)

    cache = args.cache or (HERE / ".cache" / "blobs.jsonl.gz")
    H = h.History(args.repo.resolve(), ref=args.ref, cache=cache)
    payload = build_architecture(H)
    if args.json is not None:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if args.summary or args.json is None:
        sys.stdout.write(_format_summary(payload))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
