# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""The data behind the interactive pages: briefing, explorers, textbook map, and atlas.

Everything here is computed from the replayed history (`history.py`), the textbook audits
(`audits.py`), the results registry, source/bibliography/assumption/guide/test metadata
(`repo_meta.py`), optional Tokei snapshots, and — when a build is available — the Lean census.
Pages embed their payload, so they work from a static host and from a local file alike.
"""

from __future__ import annotations

from collections import Counter, defaultdict
import datetime as dt
from pathlib import Path
from urllib.parse import quote

import audits
import editions
import history as h
import lean_census as lc
import repo_meta as rm
import standards as standards_mod

DAY = 86400


def _area(module: str) -> str:
    return h.area_of(module.replace(".", "/") + ".lean")


def _theorems(info: h.BlobInfo) -> int:
    return info.decls.get("theorem", 0) + info.decls.get("lemma", 0)


def _definitions(info: h.BlobInfo) -> int:
    return info.decls.get("def", 0) + info.decls.get("abbrev", 0)


def _compact_decl(name: str) -> str:
    return "~" + name[6:] if name.startswith("Cslib.") else name


# --------------------------------------------------------------------------------------------
# Shared repository metadata context


def repo_context(H: h.History) -> dict:
    """Build reusable source, bibliography, assumption, guide, and test indices for `H`."""
    repo = getattr(H, "repo", None)
    if not isinstance(repo, Path) or not repo.is_dir():
        return {
            "lib": None, "bib": {}, "reg_src": {}, "assumptions": [],
            "guides": [], "guide_mods": {}, "guide_decls": {}, "tests": {},
        }
    tree = H.head() if hasattr(H, "head") else {}
    lib_paths = sorted(p for p in tree if h.is_library(p))
    lib_short = {h.module_of(p).removeprefix("CslibFrontier.") for p in lib_paths}
    lib = rm.LibraryIndex(repo, lib_paths) if lib_paths else None
    guides, guide_mods, guide_decls = rm.scan_guide(repo)
    return {
        "lib": lib,
        "bib": rm.parse_bib(repo),
        "reg_src": rm.scan_registry_sources(repo),
        "assumptions": rm.parse_assumptions(repo),
        "guides": guides,
        "guide_mods": guide_mods,
        "guide_decls": guide_decls,
        "tests": rm.scan_tests(repo, lib_short) if lib_short else {},
    }


# --------------------------------------------------------------------------------------------
# Daily series (source text; every past day) and optional Tokei snapshot summary


def measures(H: h.History, tree: dict[str, str]) -> dict:
    """The headline measures of one snapshot of the tree."""
    lib = {p: H.blobs[b] for p, b in tree.items() if h.is_library(p)}
    area_code = Counter()
    for p, i in lib.items():
        area_code[h.area_of(p)] += i.code
    graph = h.import_graph(H.blobs, tree)
    return {
        "lean_lines": sum(H.blobs[b].lines for b in tree.values()),
        "lib_lines": sum(i.lines for i in lib.values()),
        "lib_code": sum(i.code for i in lib.values()),
        "modules": len(lib),
        "theorems": sum(_theorems(i) for i in lib.values()),
        "definitions": sum(_definitions(i) for i in lib.values()),
        "chain": h.longest_chain(graph)[0],
        "imports": sum(len(v) for v in graph.values()),
        "area_code": [area_code[a] for a in h.AREAS + [h.OTHER]],
    }


def rolling(H: h.History) -> dict:
    """The measures now, 24 hours ago and 7 days ago, so changes match the digest's windows."""
    end = H.commits[-1].time
    marks = {"1": end - DAY, "7": end - 7 * DAY}
    out: dict[str, dict] = {}
    tree: dict[str, str] = {}
    for c in H.commits:
        for key, t in marks.items():
            if key not in out and c.time > t:
                out[key] = measures(H, tree)
        for p, b in c.changes:
            if b is None:
                tree.pop(p, None)
            else:
                tree[p] = b
    out["0"] = measures(H, tree)
    for key in marks:
        out.setdefault(key, out["0"])
    out["commits"] = {k: sum(1 for c in H.commits if c.time > t) for k, t in marks.items()}
    return out


def daily(H: h.History, on_snapshot=None) -> dict:
    """Headline measures at the end of every UTC day, from the replayed history."""
    dates, rows = [], []
    for d, commit, tree in H.daily():
        rows.append(measures(H, tree))
        dates.append(d.isoformat())
        if on_snapshot is not None:
            on_snapshot(d, commit, tree)
    commits = Counter(c.date.isoformat() for c in H.commits)
    for d, r in zip(dates, rows):
        r["commits"] = commits[d]
    return {"dates": dates, "rows": rows}


def audit_daily(H: h.History, dates: list[str]) -> dict[str, list[int]]:
    """Covered audit rows per book at the end of each date (carried forward), and under the
    key `"<book>@<window>"` the count 24 hours and 7 days before the head commit."""
    out = {}
    end = H.commits[-1].time
    for book in audits.available_books(H.repo):
        by_day: dict[str, int] = {}
        at = {"1": 0, "7": 0}
        for ct, n in audits.covered_history(H.repo, book):
            day = dt.datetime.fromtimestamp(ct, dt.timezone.utc).date().isoformat()
            by_day[day] = n
            for k, span in (("1", DAY), ("7", 7 * DAY)):
                if ct <= end - span:
                    at[k] = n
        out[f"{book.key}@1"], out[f"{book.key}@7"] = at["1"], at["7"]
        series, last = [], 0
        for d in dates:
            last = by_day.get(d, last)
            series.append(last)
        out[book.key] = series
    return out


def tokei_summary(stats_data: dict | None) -> dict | None:
    """Summarize a `tools/stats` `data.json` report for the Observatory briefing."""
    if not isinstance(stats_data, dict):
        return None
    snaps = stats_data.get("snapshots")
    if not isinstance(snaps, list) or not snaps:
        return None
    cats_cfg = stats_data.get("categories") or []
    last = snaps[-1]
    last_cats = last.get("categories") or {}
    if not last_cats:
        return None

    def _snap_totals(snap: dict) -> dict[str, int]:
        cs = snap.get("categories") or {}
        code = sum(int(v.get("code", 0)) for v in cs.values())
        comments = sum(int(v.get("comments", 0)) for v in cs.values())
        blanks = sum(int(v.get("blanks", 0)) for v in cs.values())
        files = sum(int(v.get("files", 0)) for v in cs.values())
        return {
            "code": code,
            "comments": comments,
            "blanks": blanks,
            "lines": code + comments + blanks,
            "files": files,
        }

    now_tot = _snap_totals(last)
    prev1 = _snap_totals(snaps[-2]) if len(snaps) >= 2 else now_tot
    prev7 = _snap_totals(snaps[-8]) if len(snaps) >= 8 else _snap_totals(snaps[0])

    ordered_ids = [c["id"] for c in cats_cfg if isinstance(c, dict) and c.get("id") in last_cats]
    labels = {c["id"]: c.get("label", c["id"]) for c in cats_cfg if isinstance(c, dict) and "id" in c}
    for cid in last_cats:
        if cid not in ordered_ids:
            ordered_ids.append(cid)

    categories = []
    for cid in ordered_ids:
        v = last_cats[cid]
        code = int(v.get("code", 0))
        comments = int(v.get("comments", 0))
        blanks = int(v.get("blanks", 0))
        files = int(v.get("files", 0))
        categories.append({
            "id": cid,
            "label": labels.get(cid, cid.title()),
            "code": code,
            "comments": comments,
            "blanks": blanks,
            "lines": code + comments + blanks,
            "files": files,
        })

    return {
        "tokei": str(stats_data.get("tokei", "tokei")),
        "date": str(last.get("date", "")),
        "head": str(last.get("commit") or stats_data.get("head") or ""),
        "days": len(snaps),
        "totals": now_tot,
        "delta_1d": {k: now_tot[k] - prev1[k] for k in now_tot},
        "delta_7d": {k: now_tot[k] - prev7[k] for k in now_tot},
        "categories": categories,
        "dashboard_url": "../stats/",
        "csv_url": "../stats/data.csv",
        "json_url": "../stats/data.json",
    }


# --------------------------------------------------------------------------------------------
# What changed


def changes(H: h.History, days: int) -> dict:
    """What the commits of the last `days` days did, from git alone."""
    end = H.commits[-1].time
    start = end - days * DAY
    tree: dict[str, str] = {}
    before: dict[str, str] | None = None
    prs = []
    area_code = Counter()
    for c in H.commits:
        if c.time <= start:
            for p, b in c.changes:
                if b is None:
                    tree.pop(p, None)
                else:
                    tree[p] = b
            continue
        if before is None:
            before = dict(tree)
        code = thm = 0
        touched = 0
        for p, b in c.changes:
            old = tree.get(p)
            if h.is_library(p):
                touched += 1
                oi = H.blobs[old] if old else None
                ni = H.blobs[b] if b else None
                dc = (ni.code if ni else 0) - (oi.code if oi else 0)
                code += dc
                thm += (_theorems(ni) if ni else 0) - (_theorems(oi) if oi else 0)
                area_code[h.area_of(p)] += dc
            if b is None:
                tree.pop(p, None)
            else:
                tree[p] = b
        prs.append({"pr": c.pr, "subject": c.subject, "time": c.time, "code": code,
                    "theorems": thm, "files": touched})
    if before is None:
        before = dict(tree)
    lib_before = {p for p in before if h.is_library(p)}
    lib_after = {p for p in tree if h.is_library(p)}
    added = sorted(lib_after - lib_before, key=lambda p: -H.blobs[tree[p]].code)
    removed = sorted(lib_before - lib_after, key=lambda p: -H.blobs[before[p]].code)
    grown = Counter()
    for p in lib_after & lib_before:
        if tree[p] != before[p]:
            grown[p] = H.blobs[tree[p]].code - H.blobs[before[p]].code
    return {
        "days": days,
        "commits": len(prs),
        "code": sum(x["code"] for x in prs),
        "theorems": sum(x["theorems"] for x in prs),
        "area_code": {a: area_code[a] for a in h.AREAS + [h.OTHER] if area_code[a]},
        "added": [[h.module_of(p), H.blobs[tree[p]].code] for p in added[:40]],
        "added_count": len(added),
        "removed": [[h.module_of(p), H.blobs[before[p]].code] for p in removed[:40]],
        "removed_count": len(removed),
        "grown": [[h.module_of(p), d] for p, d in grown.most_common(12) if d > 0],
        "shrunk": [[h.module_of(p), d] for p, d in sorted(grown.items(), key=lambda x: x[1])[:10]
                   if d < 0],
        "largest": sorted(prs, key=lambda x: -abs(x["code"]))[:12],
        "recent": prs[-15:][::-1],
    }


def census_changes(entries: list[dict], titles: dict[str, str]) -> dict | None:
    """What the Lean census saw change between the last two nightly runs."""
    if len(entries) < 2:
        return None
    a, b = entries[-2], entries[-1]

    def total(e, g):
        return sum(v.get(g, 0) for v in e["by_area"].values())

    out = {"since": a["date"], "sha": a["sha"],
           "theorems": total(b, "Theorems") - total(a, "Theorems"),
           "definitions": total(b, "Definitions") - total(a, "Definitions")}
    if "results" in a and "results" in b:
        ra, rb = set(a["results"]), set(b["results"])
        out["results_added"] = [[r, titles.get(r, r)] for r in sorted(rb - ra)]
        out["results_removed"] = sorted(ra - rb)
    if "audit" in a and "audit" in b:
        moved = []
        for book, rows in b["audit"].items():
            old = a["audit"].get(book, {})
            for rid, cls in rows.items():
                if old.get(rid) != cls:
                    moved.append([book, rid, old.get(rid), cls])
        out["audit"] = moved[:24]
        out["audit_count"] = len(moved)
    return out


# --------------------------------------------------------------------------------------------
# Result-to-result dependency DAG and transitive reduction


def transitive_reduction(
    raw_deps: dict[str, list[str] | set[str]],
) -> tuple[dict[str, list[str]], dict[str, list[str]], dict[str, int], dict[str, int]]:
    """Compute direct prerequisites, direct dependents, and transitive counts for a result graph.

    Removes self-loops and any redundant edge `u -> v` for which another prerequisite `w` of `u`
    already reaches `v` (avoiding cyclic mutual cancellations if two nodes ever form a cycle)."""
    nodes = sorted(raw_deps)
    idx = {u: i for i, u in enumerate(nodes)}
    adj = {u: sorted({v for v in raw_deps[u] if v in idx and v != u}) for u in nodes}

    # Compute transitive closure with iterative post-order relaxation (converges in 1 pass on
    # DAGs; bounded by `len(nodes)` passes on any cycle of arbitrary length).
    order = h.topo_order({u: set(vs) for u, vs in adj.items()})
    reach: dict[str, int] = {u: 0 for u in nodes}
    changed = True
    while changed:
        changed = False
        for u in order:
            bits = 0
            for v in adj[u]:
                bits |= (1 << idx[v]) | reach[v]
            bits &= ~(1 << idx[u])
            if bits != reach[u]:
                reach[u] = bits
                changed = True

    direct_deps: dict[str, list[str]] = {}
    direct_used_by: dict[str, list[str]] = {u: [] for u in nodes}
    rev_reach: dict[str, int] = {u: 0 for u in nodes}
    for u in nodes:
        ub = 1 << idx[u]
        kept = []
        for v in adj[u]:
            vb = 1 << idx[v]
            # `u -> v` is redundant iff some `w != v` in `adj[u]` reaches `v` without forming a
            # mutual cycle with `v`.
            redundant = False
            for w in adj[u]:
                if w == v:
                    continue
                if (reach[w] & vb) and not (reach[v] & (1 << idx[w])):
                    redundant = True
                    break
            if not redundant:
                kept.append(v)
                direct_used_by[v].append(u)
        direct_deps[u] = kept
        # Accumulate reverse transitive reachability.
        bits = reach[u]
        while bits:
            lsb = bits & -bits
            v = nodes[lsb.bit_length() - 1]
            rev_reach[v] |= ub
            bits ^= lsb

    for u in nodes:
        direct_used_by[u].sort()
    trans_deps = {u: reach[u].bit_count() for u in nodes}
    trans_used = {u: rev_reach[u].bit_count() for u in nodes}
    return direct_deps, direct_used_by, trans_deps, trans_used


def _module_ancestors(graph: dict[str, set[str]]) -> tuple[list[str], dict[str, int], dict[str, int]]:
    """For each module `m`, bitmask of all modules `m` transitively imports (excluding `m`)."""
    order = h.topo_order(graph)
    idx = {m: i for i, m in enumerate(order)}
    anc: dict[str, int] = {}
    for m in order:
        bits = 0
        for d in graph.get(m, ()):
            if d in idx and d != m:
                bits |= (1 << idx[d]) | anc.get(d, 0)
        anc[m] = bits
    return order, idx, anc


# --------------------------------------------------------------------------------------------
# Modules


def modules(H: h.History, census, ctx: dict | None = None,
            results_payload: dict | None = None) -> dict:
    """Everything the module explorer shows, as columns."""
    tree = H.head()
    lib = {h.module_of(p): (p, H.blobs[b]) for p, b in tree.items() if h.is_library(p)}
    graph = h.import_graph(H.blobs, tree)
    names = sorted(lib)
    idx = {m: i for i, m in enumerate(names)}
    importers: dict[str, list[str]] = defaultdict(list)
    for m, deps in graph.items():
        for d in deps:
            importers[d].append(m)
    depth = h.depths(graph)
    rch = h.reach(graph)
    touches, first, last, last_pr = Counter(), {}, {}, {}
    for c in H.commits:
        for p, _ in c.changes:
            if not h.is_library(p):
                continue
            m = h.module_of(p)
            touches[m] += 1
            first.setdefault(m, c.time)
            last[m] = c.time
            last_pr[m] = c.pr

    report = census[0] if census else None
    unused = defaultdict(list)
    unused_imp: dict[str, list[str]] = {}
    resting_ids: dict[str, list[int]] = defaultdict(list)
    declared = defaultdict(list)
    resting_mode = "none"

    res_list = (results_payload or {}).get("results") or []
    res_idx_by_id = {r["id"]: ri for ri, r in enumerate(res_list)}

    if report:
        import plots_lean
        for u in report["unused"]:
            unused[u["module"]].append(u["name"])
        if "moduleGraph" in report:
            unused_imp = plots_lean.unused_imports(report)
        resting_mode = "cone"
        for rid, cone in report["cones"].items():
            ri = res_idx_by_id.get(rid)
            for m in cone["modules"]:
                if ri is not None:
                    resting_ids[m].append(ri)
        # Count even when `results_payload` wasn't passed (e.g. unit tests calling `sd.modules`).
        resting_count = Counter()
        for rid, cone in report["cones"].items():
            for m in cone["modules"]:
                resting_count[m] += 1
        for rid, r in report.get("results", {}).items():
            if r.get("module"):
                declared[r["module"]].append(rid)
    else:
        resting_count = Counter()

    # Supplement `declared` (and, without a census, module-import-level `resting_ids`) from
    # `results_payload` so every result links bidirectionally to modules.
    if res_list:
        for ri, r in enumerate(res_list):
            if r.get("module"):
                full_m = "CslibFrontier." + r["module"]
                if r["id"] not in declared[full_m]:
                    declared[full_m].append(r["id"])
        if not report:
            resting_mode = "import"
            order, midx, anc = _module_ancestors(graph)
            for ri, r in enumerate(res_list):
                if not r.get("module"):
                    continue
                full_m = "CslibFrontier." + r["module"]
                if full_m not in midx:
                    continue
                resting_ids[full_m].append(ri)
                bits = anc.get(full_m, 0)
                while bits:
                    lsb = bits & -bits
                    dep_m = order[lsb.bit_length() - 1]
                    resting_ids[dep_m].append(ri)
                    bits ^= lsb
            for m, rids in resting_ids.items():
                resting_count[m] = len(rids)

    lib_meta: rm.LibraryIndex | None = (ctx or {}).get("lib")
    guide_mods: dict[str, list[int]] = (ctx or {}).get("guide_mods") or {}
    tests_map: dict[str, list[str]] = (ctx or {}).get("tests") or {}
    guides_list: list[dict] = (ctx or {}).get("guides") or []
    model_names = [m for m, _ in rm.MODELS]
    model_idx = {m: i for i, m in enumerate(model_names)}

    rows = []
    for m in names:
        p, info = lib[m]
        sm = m.removeprefix("CslibFrontier.")
        kinds = report["modules"].get(m, {}).get("kinds", {}) if report else None
        thm = kinds.get("theorem", 0) if kinds is not None else _theorems(info)
        dfn = (kinds.get("def", 0) + kinds.get("abbrev", 0) + kinds.get("opaque", 0)
               if kinds is not None else _definitions(info))
        types = (kinds.get("structure", 0) + kinds.get("class", 0) + kinds.get("inductive", 0)
                 if kinds is not None else 0)
        inst = kinds.get("instance", 0) if kinds is not None else 0
        doc = lib_meta.mod_doc.get(sm, "") if lib_meta else ""
        raw_hl = lib_meta.mod_headlines.get(sm, [])[:4] if lib_meta else []
        hl = [[_compact_decl(n), kc, ln] for n, kc, ln in raw_hl]
        hints = lib_meta.mod_hints.get(sm, 0) if lib_meta else 0
        model = rm.classify_model(sm, "", doc, [], hints)
        r_ids = sorted(set(resting_ids.get(m, ())))[:32]
        u_imps = [x.removeprefix("CslibFrontier.") if x.startswith("CslibFrontier.") else "=" + x
                  for x in unused_imp.get(m, ())]
        short_tests = [tp.removeprefix("CslibFrontierTests/") for tp in tests_map.get(sm, ())[:3]]
        rows.append([
            sm, _area(m), h.subarea_of(p), info.lines, info.code,
            thm, dfn, types, inst, len(graph.get(m, ())), len(importers[m]), rch.get(m, 0),
            depth.get(m, 0), touches[m], first.get(m, 0), last.get(m, 0), last_pr.get(m),
            unused.get(m, []), resting_count[m], sorted(declared.get(m, [])),
            doc, hl, r_ids, u_imps, guide_mods.get(sm, []), short_tests,
            model_idx.get(model, len(model_names) - 1),
        ])
    return {
        "fields": [
            "name", "area", "subarea", "lines", "code", "theorems", "definitions", "types",
            "instances", "imports", "importers", "reach", "depth", "commits", "first",
            "last", "last_pr", "unused", "results_resting", "results_declared",
            "doc", "headlines", "resting_ids", "unused_imports", "guides", "tests", "model",
        ],
        "models": model_names,
        "rows": rows,
        "imports": [sorted(idx[d] for d in graph.get(m, ()) if d in idx) for m in names],
        "lean": bool(report),
        "resting_mode": resting_mode,
        "guides": guides_list,
        "total": len(names),
    }


# --------------------------------------------------------------------------------------------
# Results and textbooks


def _audit_tail_index(rows_by_book) -> dict[str, list[tuple[str, audits.Row]]]:
    by_tail: dict[str, list[tuple[str, audits.Row]]] = defaultdict(list)
    for rows in rows_by_book.values():
        for r in rows:
            for n in r.theorems:
                by_tail[n.rsplit(".", 1)[-1]].append((n, r))
    return by_tail


def _matches(audit_name: str, full: str) -> bool:
    return full == audit_name or full.endswith("." + audit_name)


def results(H: h.History, census, rows_by_book, ctx: dict | None = None) -> dict:
    """Rich statement-first results payload with citations, trust badges, and dependency DAG."""
    if ctx is None:
        ctx = repo_context(H)
    lib_meta: rm.LibraryIndex | None = ctx.get("lib")
    bib_all: dict[str, dict] = ctx.get("bib") or {}
    reg_src: dict[str, dict] = ctx.get("reg_src") or {}
    all_assumptions: list[dict] = ctx.get("assumptions") or []
    guides_list: list[dict] = ctx.get("guides") or []
    guide_mods: dict[str, list[int]] = ctx.get("guide_mods") or {}
    guide_decls: dict[str, list[int]] = ctx.get("guide_decls") or {}
    tests_map: dict[str, list[str]] = ctx.get("tests") or {}

    registry = lc.registered_results(H.repo)
    if lc.registry_available():
        registry_source = "elaborated"
    elif reg_src:
        registry = list(reg_src.values())
        registry_source = "source"
    else:
        registry_source = "none"

    cones = census[0]["cones"] if census else {}
    audit_by_tail = _audit_tail_index(rows_by_book)
    extractor = rm.TheoremExtractor(H.repo, lib_meta) if lib_meta else None

    cited_bib: dict[str, dict] = {}
    used_assumptions: list[dict] = []
    assumption_idx: dict[str, int] = {}

    out: list[dict] = []
    for r in registry:
        rid = r["id"]
        src_fallback = reg_src.get(rid) or {}
        cone = cones.get(rid)
        thm_modules = {t["name"]: t["module"] for t in (cone or {}).get("theorems", [])}
        hint_mods = src_fallback.get("file_imports") or []
        opens = src_fallback.get("opens") or []
        elab_mod = r.get("module") if registry_source == "elaborated" else ""

        resolved_thms: list[list[str]] = []
        thm_details: list[dict] = []
        inferred_mod = elab_mod or ""
        for raw_t in r.get("theorems", []):
            t_name = raw_t
            t_mod = thm_modules.get(raw_t) or elab_mod or ""
            if not t_mod and lib_meta:
                res = lib_meta.resolve_decl(raw_t, hint_mods, opens)
                if res:
                    t_mod, t_name, _ = res
                elif src_fallback.get("module"):
                    t_mod = src_fallback["module"]
            elif t_mod and lib_meta and raw_t not in lib_meta.decl_map:
                res = lib_meta.resolve_decl(raw_t, [t_mod, *hint_mods], opens)
                if res and res[0] == t_mod:
                    t_name = res[1]
            if not t_mod and src_fallback.get("module"):
                t_mod = src_fallback["module"]
            if t_mod and not inferred_mod:
                inferred_mod = t_mod
            resolved_thms.append([t_name, t_mod])
            if extractor and t_mod:
                thm_details.append(extractor.extract(t_name, t_mod))
            else:
                thm_details.append({"name": t_name, "module": t_mod})
        if not inferred_mod and src_fallback.get("module"):
            inferred_mod = src_fallback["module"]
        if not inferred_mod and resolved_thms:
            # Namespace-prefix fallback for rare declarations defined inside `section` macros:
            # map `Cslib.Crypto.Protocols.PIR.MultiRoundTree.foo` to its closest imported module.
            ns_parts = resolved_thms[0][0].removeprefix("Cslib.").split(".")[:-1]
            if ns_parts and hint_mods:
                best_m, best_score = "", 0
                for hm in hint_mods:
                    hm_parts = set(hm.split("."))
                    sc = sum(1 for part in ns_parts if part in hm_parts)
                    if sc > best_score:
                        best_m, best_score = hm, sc
                if best_score >= 2:
                    inferred_mod = best_m
                    for pair in resolved_thms:
                        if not pair[1]:
                            pair[1] = best_m
                    for d in thm_details:
                        if not d.get("module"):
                            d["module"] = best_m
                            if extractor:
                                d.update(extractor.extract(d["name"], best_m))

        cor_mods = r.get("corollary_modules") or {}
        raw_cors = r.get("corollaries") or src_fallback.get("corollaries") or []
        corollaries: list[list] = []
        for c_raw in raw_cors:
            c_name = c_raw
            c_mod = cor_mods.get(c_raw) or ""
            c_line = 0
            if lib_meta:
                res = lib_meta.resolve_decl(
                    c_raw, ([c_mod] if c_mod else []) + ([inferred_mod] if inferred_mod else []) + hint_mods, opens
                )
                if res:
                    c_mod = c_mod or res[0]
                    c_name = res[1]
                    c_line = res[2]
            corollaries.append([c_name, c_mod or inferred_mod, c_line])

        short_mod = inferred_mod.removeprefix("CslibFrontier.")
        area = _area(f"CslibFrontier.{short_mod}") if short_mod else h.OTHER

        # Textbook audit rows referencing any headline theorem (O(1) tail-indexed lookup; bare
        # single-segment names require library-wide uniqueness so generic names like `gap_pos` or
        # `computableInPolyTime_verifier` never attach to unrelated modules).
        matched_audits = []
        for t_name, _ in resolved_thms:
            tail = t_name.rsplit(".", 1)[-1]
            for an, x in audit_by_tail.get(tail, ()):
                if not _matches(an, t_name):
                    continue
                if "." not in an and lib_meta and len(set(lib_meta.tail_map.get(an, ()))) > 1:
                    continue
                matched_audits.append([x.book, x.id, x.cls, x.line, x.source_path])

        sources = [
            [s.get("bib_key") or "", s.get("source_theorem") or "", s.get("locator") or ""]
            for s in r.get("sources", [])
        ]
        for bk, _, _ in sources:
            if bk and bk in bib_all and bk not in cited_bib:
                cited_bib[bk] = bib_all[bk]

        # Registry provenance & exact source location.
        reg_file = r.get("registry_file") or src_fallback.get("registry_file") or ""
        reg_line = int(r.get("registry_line") or src_fallback.get("registry_line") or 0)
        topic = r.get("topic") or ""
        canonical_topic = r.get("canonical_topic") or topic
        scope = r.get("scope") or ""
        original = bool(r.get("original") or src_fallback.get("original") or False)
        review_note = r.get("review_note") or src_fallback.get("review_note") or ""
        merged_entry = {
            "original": original,
            "review_status": (
                r.get("source_review")
                or r.get("review_status")
                or src_fallback.get("review_status")
                or "recorded"
            ),
        }
        review_key = rm.classify_review(merged_entry, sources)

        if cone:
            if cone.get("sorry"):
                kernel = "sorry"
            elif cone.get("found", 0) < cone.get("requested", 0):
                kernel = "missing"
            else:
                kernel = "verified"
        else:
            kernel = "uncensused"

        sigs = [d.get("sig", "") for d in thm_details if d.get("sig")]
        hints = lib_meta.mod_hints.get(short_mod, 0) if lib_meta else 0
        model = rm.classify_model(short_mod, canonical_topic or topic, scope, sigs, hints)

        # Cryptographic assumptions matched from `assumptions.md`.
        matched_ass = rm.match_assumptions(all_assumptions, short_mod, topic, scope, sigs)
        ass_ids: list[int] = []
        for a in matched_ass:
            if a["name"] not in assumption_idx:
                assumption_idx[a["name"]] = len(used_assumptions)
                used_assumptions.append(a)
                for bk in a.get("bib_keys", ()):
                    if bk in bib_all and bk not in cited_bib:
                        cited_bib[bk] = bib_all[bk]
            ass_ids.append(assumption_idx[a["name"]])

        # Bidirectional guide links & test-witness links.
        g_hits: set[int] = set(guide_mods.get(short_mod, ()))
        for t_name, _ in resolved_thms:
            g_hits.update(guide_decls.get(t_name, ()))
            tail = t_name.rsplit(".", 1)[-1]
            if tail in guide_decls and t_name.endswith("." + tail):
                for gi in guide_decls[tail]:
                    if gi in guide_mods.get(short_mod, ()):
                        g_hits.add(gi)
        test_files = list(tests_map.get(short_mod, ()))
        for a in matched_ass:
            nv = a.get("nonvacuity_file")
            if nv and nv not in test_files and len(test_files) < 6:
                test_files.append(nv)

        # Keep `theorem_details` parallel to `theorems` without duplicating `name`/`module` strings.
        slim_details = [
            {k: v for k, v in d.items() if k in ("line", "sig", "doc") and v}
            for d in thm_details
        ]

        entry: dict = {
            "id": rid,
            "title": r.get("title", rid),
            "topic": topic,
            "canonical_topic": canonical_topic,
            "area": area,
            "module": short_mod,
            "scope": scope,
            "registry_file": reg_file,
            "registry_line": reg_line,
            "sources": sources,
            "theorems": resolved_thms,
            "theorem_details": slim_details,
            "audit": sorted({tuple(x) for x in matched_audits}),
            "kernel": kernel,
            "model": model,
            "review": review_key,
            "locators_verified": rm.locators_complete(sources),
            "original": original,
            "assumptions": ass_ids,
            "guides": sorted(g_hits),
            "tests": test_files,
            "deps": [],
            "used_by": [],
            "deps_total": 0,
            "used_by_total": 0,
        }
        if corollaries:
            entry["corollaries"] = corollaries
        if review_note:
            entry["review_note"] = review_note
        if cone:
            by_area = Counter()
            for m, n in cone["modules"].items():
                by_area[_area(m)] += n
            entry["cone"] = {
                "declarations": cone["declarations"],
                "modules": len(cone["modules"]),
                "sorry": cone["sorry"],
                "found": cone["found"],
                "requested": cone["requested"],
                "areas": [by_area[a] for a in h.AREAS + [h.OTHER]],
                "top": [[m.removeprefix("CslibFrontier."), n] for m, n in
                        sorted(cone["modules"].items(), key=lambda x: -x[1])[:12]],
            }
        out.append(entry)

    # Compute the result-to-result dependency DAG (exact constant cone when present, else clean
    # module-import fallback) and its transitive reduction + reverse dependents.
    dep_mode = "none"
    if out:
        raw_dag: dict[str, list[str]] = {e["id"]: [] for e in out}
        if cones and any("depends_on_results" in c for c in cones.values()):
            dep_mode = "theorem"
            for e in out:
                c = cones.get(e["id"])
                if c and c.get("depends_on_results"):
                    raw_dag[e["id"]] = list(c["depends_on_results"])
        elif cones:
            dep_mode = "cone-module"
            by_mod: dict[str, list[str]] = defaultdict(list)
            for e in out:
                if e["module"]:
                    by_mod["CslibFrontier." + e["module"]].append(e["id"])
            for e in out:
                c = cones.get(e["id"])
                own = "CslibFrontier." + e["module"] if e["module"] else ""
                if c:
                    deps_set: set[str] = set()
                    for m in c.get("modules", ()):
                        if m != own:
                            deps_set.update(by_mod.get(m, ()))
                    raw_dag[e["id"]] = sorted(deps_set)
        elif hasattr(H, "head") and hasattr(H, "blobs"):
            dep_mode = "module-import"
            graph = h.import_graph(H.blobs, H.head())
            order, midx, anc = _module_ancestors(graph)
            by_mod = defaultdict(list)
            for e in out:
                if e["module"]:
                    by_mod["CslibFrontier." + e["module"]].append(e["id"])
            for e in out:
                full_m = "CslibFrontier." + e["module"] if e["module"] else ""
                bits = anc.get(full_m, 0)
                deps_set = set()
                while bits:
                    lsb = bits & -bits
                    dm = order[lsb.bit_length() - 1]
                    if dm in by_mod:
                        deps_set.update(by_mod[dm])
                    bits ^= lsb
                raw_dag[e["id"]] = sorted(deps_set)

        d_deps, d_used, t_deps, t_used = transitive_reduction(raw_dag)
        for e in out:
            eid = e["id"]
            e["deps"] = d_deps.get(eid, [])
            e["used_by"] = d_used.get(eid, [])
            e["deps_total"] = t_deps.get(eid, 0)
            e["used_by_total"] = t_used.get(eid, 0)

    return {
        "results": out,
        "lean": bool(census),
        "registry": registry_source != "none",
        "registry_source": registry_source,
        "dep_mode": dep_mode,
        "bib": cited_bib,
        "assumptions": used_assumptions,
        "guides": guides_list,
        "models": rm.MODELS,
        "review_levels": rm.REVIEW_LEVELS,
    }


ROW_FIELDS = [
    "id",
    "chapter",
    "title",
    "cls",
    "status",
    "line",
    "theorems",
    "results",
    "kind",
    "raw_kind",
    "rationale",
    "source_path",
    "page",
]


def textbooks(
    H: h.History,
    rows_by_book,
    results_payload,
    daily_audit,
    chapter_titles_by_book=None,
    ctx: dict | None = None,
) -> dict:
    by_tail: dict[str, list[tuple[str, str]]] = defaultdict(list)
    thm_to_mod: dict[str, str] = {}
    res_mods: dict[str, set[str]] = defaultdict(set)
    for r in results_payload["results"]:
        rid = r["id"]
        if r.get("module"):
            res_mods[rid].add("CslibFrontier." + r["module"])
        for t, mod in r["theorems"]:
            by_tail[t.rsplit(".", 1)[-1]].append((t, rid))
            if mod:
                res_mods[rid].add(mod)
                thm_to_mod.setdefault(t, mod)
    lib_meta: rm.LibraryIndex | None = (ctx or {}).get("lib")
    decl_links: dict[str, list[str]] = {}
    global_cache: dict[str, list[str] | None] = {}

    def _unique_global(ident: str) -> list[str] | None:
        if ident in global_cache:
            return global_cache[ident]
        hit: list[str] | None = None
        if ident in thm_to_mod and thm_to_mod[ident].startswith("CslibFrontier."):
            hit = [thm_to_mod[ident], ident]
        elif lib_meta:
            res = lib_meta.resolve_decl(ident, require_unique=True)
            if res and res[0].startswith("CslibFrontier."):
                hit = [res[0], res[1]]
        else:
            cands = list(dict.fromkeys(
                (thm_to_mod[t], t)
                for t, _ in by_tail.get(ident.rsplit(".", 1)[-1], ())
                if t in thm_to_mod and thm_to_mod[t].startswith("CslibFrontier.") and _matches(ident, t)
            ))
            if len(cands) == 1:
                hit = [cands[0][0], cands[0][1]]
        global_cache[ident] = hit
        if hit is not None:
            decl_links[ident] = hit
        return hit

    def _resolve_row_decls(book_key: str, row_id: str, idents: tuple[str, ...],
                           linked_rids: list[str]) -> None:
        if not idents:
            return
        unresolved: list[str] = []
        row_hints: list[str] = sorted({m for rid in linked_rids for m in res_mods.get(rid, ())})
        sibling_mods: list[str] = []
        for ident in idents:
            hit = _unique_global(ident)
            if hit is not None:
                if hit[0] not in sibling_mods:
                    sibling_mods.append(hit[0])
            else:
                unresolved.append(ident)
        if not unresolved or not lib_meta:
            return
        # Disambiguate ambiguous short names using linked registered-result modules first, then
        # uniquely-resolved sibling modules on the exact same audit row; leave unlinked otherwise.
        for ident in unresolved:
            for hints in (row_hints, sibling_mods):
                if not hints:
                    continue
                res = lib_meta.resolve_decl(ident, hint_modules=hints, require_unique=True)
                if res and res[0].startswith("CslibFrontier."):
                    decl_links[f"{book_key}:{row_id}:{ident}"] = [res[0], res[1]]
                    break

    titles_map = chapter_titles_by_book or {}
    books = []
    citation_indexes = []
    all_rows: list[audits.Row] = []
    audit_books = audits.available_books(H.repo)
    indexed_books = [b for b in audits.CITATION_INDEXES if (H.repo / b.path).exists()]
    for book in [*audit_books, *indexed_books]:
        is_index = book in indexed_books
        if is_index:
            book_rows, _ = audits.load_book(H.repo, book)
        else:
            book_rows = rows_by_book.get(book.key, [])
            all_rows.extend(book_rows)
            ch_titles = titles_map.get(book.key, {})
        sorted_rows = sorted(
            book_rows,
            key=lambda r: (
                audits.chapter_sort_key(r.chapter),
                1 if r.kind == "Exercise" else 0,
                r.line,
                r.id,
            ),
        )
        rows = []
        by_ch: dict[int | str, list[audits.Row]] = defaultdict(list)
        for r in sorted_rows:
            by_ch[r.chapter].append(r)
            # Only match against registered results unambiguously (full name or unique tail match
            # unless global library index confirms uniqueness).
            linked_set: set[str] = set()
            for an in r.theorems:
                tail_hits = [(t, rid) for t, rid in by_tail.get(an.rsplit(".", 1)[-1], ())
                             if _matches(an, t)]
                if not tail_hits:
                    continue
                if "." in an or len({t for t, _ in tail_hits}) == 1:
                    if "." in an or not lib_meta or _unique_global(an) is not None:
                        linked_set.update(rid for _, rid in tail_hits)
            linked = sorted(linked_set)
            _resolve_row_decls(book.key, r.id, r.theorems, linked)
            rows.append([
                r.id,
                r.chapter,
                r.title,
                r.cls,
                r.status,
                r.line,
                list(r.theorems),
                linked,
                r.kind,
                r.raw_kind,
                r.rationale,
                r.source_path or book.path,
                r.page,
            ])
        if is_index:
            citation_indexes.append({
                "key": book.key,
                "title": book.title,
                "short_title": book.short_title,
                "edition": book.edition,
                "path": book.path,
                "bib_key": book.bib_key,
                "rows": rows,
            })
            continue
        chapters = []
        for ch in sorted(by_ch, key=audits.chapter_sort_key):
            ch_sum = audits.summarize(by_ch[ch])
            chapters.append({
                "chapter": ch,
                "key": str(ch),
                "label": audits.chapter_label(ch),
                "title": ch_titles.get(ch, ""),
                "summary": ch_sum["summary"],
                "by_kind": ch_sum["by_kind"],
            })
        book_sum = audits.summarize(sorted_rows)
        ex_path = (
            book.exercises_path
            if (book.exercises_path and (H.repo / book.exercises_path).exists())
            else None
        )
        books.append({
            "key": book.key,
            "title": book.title,
            "short_title": book.short_title,
            "authors": book.authors,
            "edition": book.edition,
            "path": book.path,
            "exercises_path": ex_path,
            "summary": book_sum["summary"],
            "by_kind": book_sum["by_kind"],
            "chapters": chapters,
            "covered": daily_audit.get(book.key, []),
            "rows": rows,
        })
    agg = audits.summarize(all_rows)
    unique_pairs = {
        (pair[0], pair[1])
        for pair in decl_links.values()
        if len(pair) >= 2 and pair[0] and pair[1]
    }
    referenced_short_mods = {
        full_mod.removeprefix("CslibFrontier.")
        for full_mod, _ in unique_pairs
        if full_mod.startswith("CslibFrontier.")
    }
    decl_sigs = editions.extract_decl_sigs(
        H.repo, lib_meta, unique_pairs, max_sig_chars=480, include_doc=False,
    )
    all_playgrounds = editions.cached_playgrounds(H.repo, ctx)
    playgrounds = {
        m: all_playgrounds[m]
        for m in sorted(referenced_short_mods)
        if m in all_playgrounds
    }
    all_counterexamples = editions.cached_counterexamples(H.repo, lib_meta, ctx)
    rows_meta = []
    for bk in (*books, *citation_indexes):
        bkey = bk["key"]
        for row in bk["rows"]:
            rid, row_thms, row_kind = row[0], row[6], row[8]
            own_names = set(row_thms)
            resolved_decls: list[tuple[str, str]] = []
            for t in row_thms:
                hit = decl_links.get(f"{bkey}:{rid}:{t}") or decl_links.get(t)
                if not hit or not hit[0]:
                    continue
                full_mod, full_name = hit[0], hit[1] or t
                own_names.add(full_name)
                own_names.add(full_name.rsplit(".", 1)[-1])
                if full_mod.startswith("CslibFrontier."):
                    resolved_decls.append((full_mod.removeprefix("CslibFrontier."), full_name))
            if resolved_decls:
                rows_meta.append((f"{bkey}:{rid}", row_kind, own_names, resolved_decls))
    counterexamples = editions.textbook_row_counterexamples(
        H.repo, lib_meta, all_counterexamples, rows_meta,
    )
    return {
        "schema_version": 2,
        "kinds": audits.KINDS,
        "classes": audits.CLASSES,
        "class_descriptions": audits.CLASS_DESCRIPTIONS,
        "class_tokens": audits.CLASS_TOKENS,
        "row_fields": ROW_FIELDS,
        "decl_links": decl_links,
        "decl_sigs": decl_sigs,
        "playgrounds": playgrounds,
        "counterexamples": counterexamples,
        "summary": agg["summary"],
        "by_kind": agg["by_kind"],
        "books": books,
        "citation_indexes": citation_indexes,
    }


def standards(H: h.History, results_payload: dict | None = None,
              ctx: dict | None = None) -> dict:
    """Source-pinned cryptographic standards payload parsed from `results/standards-*.md`."""
    return standards_mod.build_payload(H.repo, results_payload=results_payload, ctx=ctx)


# --------------------------------------------------------------------------------------------
# Compact search index (`viz/search-index.json`, consumed by `scripts/site_shell.py`)


def search_index(meta: dict, modules_payload: dict, results_payload: dict,
                 audit_books: list[dict], citation_indexes: list[dict],
                 standards_payload: dict | None = None,
                 quality_payload: dict | None = None,
                 architecture_payload: dict | None = None) -> list[dict]:
    """Build compact root-relative entries (`viz/...`) for site-wide search."""
    n_mods = modules_payload.get("total", 0)
    n_res = len(results_payload.get("results") or [])
    std_items = (standards_payload or {}).get("standards") or []
    std_counts = (standards_payload or {}).get("counts") or {}
    std_formalized = std_counts.get("formalized", len(std_items))
    std_foundations = std_counts.get("foundations_only", 0)
    std_sub = (
        f"{std_formalized:,} formalized IETF/CFRG and NIST standards"
        + (f" (+ {std_foundations:,} foundations-only)" if std_foundations else "")
        + " with Lean modules, test vectors, security games, and assumptions"
        if std_items else
        "IETF/CFRG, NIST, and C2SP cryptographic standards catalog"
    )
    items: list[dict] = [
        {
            "title": "Theorem & Type-Signature Search",
            "kind": "Page",
            "subtitle": "In-browser theorem search with per-theorem Kernel-Trust Cards (axioms, citations, vectors, non-vacuity)",
            "url": "viz/search.html",
            "keywords": "search theorem signature type axiom propext choice vectors nonvacuity counterexample kernel trust card",
        },
        {
            "title": "Formal Complexity-Barrier Dashboard",
            "kind": "Page",
            "subtitle": "Relativization, Natural Proofs, Algebrization, and Circuit / Proof-Complexity barriers with Lean statements and escapes",
            "url": "viz/barriers.html",
            "keywords": "barriers relativization natural proofs algebrization baker gill solovay razborov rudich aaronson wigderson frege resolution locality",
        },
        {
            "title": "Registered Results Explorer",
            "kind": "Page",
            "subtitle": f"{n_res:,} formalized results with statements, citations, trust badges and dependency DAG",
            "url": "viz/results.html",
            "keywords": "results theorems statements citations bibtex assumptions trust dag",
        },
        {
            "title": "Textbook Coverage Map",
            "kind": "Page",
            "subtitle": f"Source-pinned coverage across {len(audit_books)} audited textbooks by kind and chapter",
            "url": "viz/textbooks.html",
            "keywords": "textbooks books audits exercises definitions theorems lemmas coverage",
        },
        {
            "title": "Cryptographic Standards Explorer",
            "kind": "Page",
            "subtitle": std_sub,
            "url": "viz/standards.html",
            "keywords": "standards rfc fips cfrg nist c2sp ml-kem ml-dsa slh-dsa frost oprf pake test vectors",
        },
        {
            "title": "Module Explorer",
            "kind": "Page",
            "subtitle": f"Search all {n_mods:,} library modules, docstrings, imports, hubs and resting results",
            "url": "viz/modules.html",
            "keywords": "modules files imports dependencies hubs unused docstrings",
        },
        {
            "title": "Library Areas",
            "kind": "Page",
            "subtitle": "Sub-area breakdowns, growth trends, hubs and headline results across all areas",
            "url": "viz/areas.html",
            "keywords": "areas subareas domains growth lines theorems " + " ".join(h.AREAS),
        },
        {
            "title": "Library Architecture & Dependency Map",
            "kind": "Map",
            "subtitle": (
                f"{architecture_payload['summary']['area_edge_pairs']} cross-area bridges · "
                f"{architecture_payload['summary']['upward_leak_count']} Foundations upward leaks · "
                f"{architecture_payload['summary']['critical_hubs']} critical hubs · "
                f"{architecture_payload['summary']['monoliths_gt_2000']} over-cap monoliths"
                if architecture_payload
                else "Top-level area dependency graph, upward-leak highlighting, hub explorer and monolith burn-down"
            ),
            "url": "viz/architecture.html",
            "keywords": "architecture dependency graph upward leaks foundations layering bridges hubs fan-in fan-out monoliths burndown 18835 18890",
        },
        {
            "title": "Interactive Codebase Atlas",
            "kind": "Map",
            "subtitle": f"Zoomable map of all {n_mods:,} modules across areas, sub-areas and import routes",
            "url": "viz/atlas.html",
            "keywords": "atlas map canvas zoom pan territories subareas imports graph",
        },
        {
            "title": "Observatory Briefing",
            "kind": "Page",
            "subtitle": "Nightly growth metrics, 24h/7d change digest, exact Tokei line counts and charts",
            "url": "viz/index.html",
            "keywords": "briefing observatory dashboard metrics growth changelog tokei stats",
        },
        {
            "title": "Quality Observatory",
            "kind": "Page",
            "subtitle": (
                f"{quality_payload['proof_health']['total_proof_lines']:,} proof lines · "
                f"{quality_payload['idioms']['grind_file_pct']}% grind · "
                f"{quality_payload['monoliths']['ge_1500_count']:,} monoliths ≥1,500L"
                if quality_payload else
                "Six north-star health metrics: proof lengths, #18835 compression, grind adoption, topology, monoliths, allowlists"
            ),
            "url": "viz/quality.html",
            "keywords": "quality observatory health metrics proof lengths 18835 grind erw monoliths hubs allowlists scripts",
        },
        {
            "title": "Codebase Chart Gallery",
            "kind": "Page",
            "subtitle": "Growth, structure, dependency, result-cone and activity charts with CSV exports",
            "url": "viz/index.html#charts",
            "keywords": "charts plots treemap hotspots streamgraph cones csv video",
        },
    ]
    if meta.get("prs"):
        items.append({
            "title": "Pull Request Galaxy",
            "kind": "Page",
            "subtitle": "Every pull request over time by area, size, kind and time to merge",
            "url": "viz/prs.html",
            "keywords": "pull requests prs merge queue latency waterfall cleanup",
        })
    if meta.get("agents"):
        items.append({
            "title": "Worker Activity",
            "kind": "Page",
            "subtitle": "Active disclosed worker IDs over 7- and 30-day windows by GitHub account",
            "url": "viz/agents.html",
            "keywords": "workers agents contributors activity disclosures",
        })

    # Per-area entries.
    mf = {f: i for i, f in enumerate(modules_payload["fields"])}
    by_area: dict[str, list[list]] = defaultdict(list)
    for r in modules_payload["rows"]:
        by_area[r[mf["area"]]].append(r)
    res_by_area = Counter(r.get("area", h.OTHER) for r in results_payload.get("results") or [])
    for area in h.AREAS:
        amods = by_area.get(area)
        if not amods:
            continue
        code = sum(int(r[mf["code"]]) for r in amods)
        thms = sum(int(r[mf["theorems"]]) for r in amods)
        subs = sorted({r[mf["subarea"]].split("/", 1)[1] for r in amods if "/" in r[mf["subarea"]]})
        n_ar = res_by_area.get(area, 0)
        res_part = f" · {n_ar} results" if n_ar else ""
        items.append({
            "title": f"{area} (Area)",
            "kind": "Page",
            "subtitle": f"{len(amods):,} modules · {code:,} LOC · {thms:,} theorems{res_part}",
            "url": f"viz/areas.html#area={quote(area, safe='')}",
            "keywords": f"area {area.lower()} " + " ".join(s.lower() for s in subs[:20]),
        })

    # Per-book entries.
    for b in [*audit_books, *citation_indexes]:
        sm = b.get("summary") or {}
        pct = sm.get("covered_of_formalizable_pct")
        if not sm:
            count = len(b["rows"])
            subtitle = f"Citation index · {count:,} indexed {'item' if count == 1 else 'items'}"
        elif pct is not None:
            subtitle = f"{pct:.1f}% formalizable covered ({sm['covered']}/{sm['formalizable']})"
        else:
            subtitle = f"{sm['total']} audited items"
        bib_key = b.get("bib_key") or ""
        items.append({
            "title": b.get("title") or b["key"],
            "kind": "Book",
            "subtitle": subtitle,
            "url": f"viz/textbooks.html#book={quote(str(b['key']), safe='')}",
            "keywords": f"book textbook {'audit' if sm else 'citation index'} {b['key']} {b.get('short_title', '')} {bib_key}",
        })

    # Per-standard entries.
    for s in std_items:
        sid = str(s.get("id") or "")
        spec_id = str(s.get("spec_id") or sid)
        prim = str(s.get("primitive") or "")
        body_lbl = str(s.get("body_label") or s.get("body") or "")
        badges = s.get("badges") or []
        sub_parts = [body_lbl, prim]
        if badges:
            sub_parts.append(", ".join(badges[:4]))
        mods_kw = " ".join(m.rsplit(".", 1)[-1] for m in (s.get("modules") or [])[:5])
        decls_kw = " ".join(str(d[0]) for d in (s.get("decls") or [])[:4] if isinstance(d, list) and d)
        items.append({
            "title": f"{spec_id} — {prim}" if prim else spec_id,
            "kind": "standard",
            "subtitle": " · ".join(p for p in sub_parts if p),
            "url": f"viz/standards.html#s={quote(sid, safe='')}",
            "keywords": f"standard {s.get('body', '')} {spec_id} {s.get('title', '')} {mods_kw} {decls_kw} {s.get('assumptions_text', '')}",
        })

    return items
