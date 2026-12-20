#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the In-Browser Theorem & Type-Signature Search page and Per-Theorem Kernel-Trust Cards.

Usage:
  python3 tools/viz/search_data.py --out DIR [--repo DIR] [--repo-url URL]

Computes the searchable theorem and declaration index using Python 3.11+ standard library only
(reusing `tools/viz/history.py`, `tools/viz/repo_meta.py`, `tools/viz/standards.py`, and
`scripts/results_registry.py`):

  - Registered headline results and declarations (`CslibFrontierResults/Entries/*.lean`),
    with exact Lean type signatures, docstrings, module paths, areas, topics, citations,
    and honest primary-source review classifications.
  - Guarded per-theorem axiom footprints parsed from `#guard_msgs ... in #print axioms ...`
    blocks across `CslibFrontierTests/**/*.lean` (matched strictly by exact fully qualified
    constant name), alongside the global standard-three ceiling audited by
    `scripts/CheckAxioms.lean` (`propext`, `Classical.choice`, `Quot.sound`).
  - Official test-vector coverage from `CslibFrontierTests/Crypto/Vectors/`,
    `CslibFrontierTests/Crypto/AdversarialVectors/`, `*Vectors*.lean`, and verified vector
    test suites in `results/standards-*.md`.
  - Non-vacuity and tightness counterexample links from `CslibFrontierTests/NonVacuity.lean`,
    `*Nonvacuity*.lean`, `*Counterexample*.lean`, and focused subsystem tests.

Renders `tools/viz/site/search.html` into `<out>/search.html` with CSP-safe embedded JSON
(plus `search.js`, `trust-card.js`, `search.css`, `viz.css`, and `viz.js`), so the page works
identically on static hosts (`cslib.io`) and opened from disk.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import datetime as dt
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOOLS_DIR = HERE.parent
SCRIPTS_DIR = HERE.parents[1] / "scripts"
for _p in (str(HERE), str(TOOLS_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import history as h  # noqa: E402
import lean_census as lc  # noqa: E402
import repo_meta as rm  # noqa: E402
import results_registry as registry  # noqa: E402
import standards as standards_mod  # noqa: E402

ASSETS = HERE / "site"
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
SITE_AREAS = [*h.AREAS, h.OTHER]
STANDARD_AXIOMS: tuple[str, ...] = ("propext", "Classical.choice", "Quot.sound")
STANDARD_AXIOM_SET = frozenset(STANDARD_AXIOMS)
DATA_PLACEHOLDER = "<!-- CSLIB_SEARCH_DATA -->"

# Matches a single `/-- info: ... -/` docstring (never crossing `-/` into an earlier comment)
# immediately preceding `#guard_msgs ... in #print axioms <ident>` (single-line or multi-line).
_GUARDED_AXIOM_RE = re.compile(
    r"/--\s*(info:(?:(?!-/).)*?)-/\s*#guard_msgs(?:\s*\([^)]*\))?\s+in\s+#print\s+axioms\s+([^\s\n]+)",
    re.S,
)
_AXIOM_DECL_RE = re.compile(r"info:\s*'([^']+)'")
_AXIOM_LIST_RE = re.compile(r"depends\s+on\s+axioms:\s*\[([^\]]*)\]", re.S)
_IMPORT_LINE_RE = re.compile(
    r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(CslibFrontier\.[\w.']+)",
    re.M,
)
_VECTOR_HINT_RE = re.compile(
    r"\b(?:test vectors?|known-answer|kat|wycheproof|cavp)\b",
    re.I,
)
_NONVACUITY_HINT_RE = re.compile(
    r"\b(?:non-?vacuit\w*|non_vacuit\w*|satisfiab\w+\s+witness)\b",
    re.I,
)
_COUNTEREXAMPLE_HINT_RE = re.compile(
    r"\b(?:counterexample\w*|tightness|sharpness|negative\s+witness\w*|separation\s+witness)\b",
    re.I,
)
_REVIEW_TEST_PATH_RE = re.compile(r"\b(CslibFrontierTests/[A-Za-z0-9_./-]+\.lean)\b")
_SHARED_INFRA_PREFIXES = ("Init", "Tactic.", "Foundations.")
_SIG_MAX_CHARS = 520
_DOC_MAX_CHARS = 320


def _safe_json(obj: object) -> str:
    """Serialize JSON safely for inline `<script>` embedding."""
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


def _truncate(text: str, limit: int) -> str:
    cleaned = text.strip()
    if len(cleaned) <= limit:
        return cleaned
    return cleaned[: limit - 1].rstrip(" ,;:") + "…"


def _line_number(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _git_head_meta(repo: Path) -> tuple[str, int]:
    """Return `(sha, unix_commit_time)` from git HEAD, falling back cleanly."""
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo), "log", "-1", "--format=%H %ct"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        parts = out.split()
        if len(parts) == 2:
            return parts[0], int(parts[1])
    except (OSError, subprocess.SubprocessError, ValueError):
        pass
    return "0" * 40, int(dt.datetime.now(dt.timezone.utc).timestamp())


def resolve_repo_root(hint: Path) -> Path:
    """Resolve the git repository root from a hint path (or fall back to `hint`)."""
    hint = hint.resolve()
    try:
        out = subprocess.check_output(
            ["git", "-C", str(hint), "rev-parse", "--show-toplevel"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        if out:
            return Path(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return hint


def scan_axiom_guards(repo: Path) -> dict[str, dict]:
    """Scan `#guard_msgs ... in #print axioms ...` blocks across `CslibFrontierTests/`.

    Keys strictly by the exact fully qualified constant name printed inside the guarded
    `info: '<FullName>' ...` block (never indexing ambiguous bare tail names or unqualified
    `#print axioms` shorthands, so unrelated theorems can never inherit another declaration's
    axiom badge).
    """
    tdir = repo / "CslibFrontierTests"
    if not tdir.is_dir():
        return {}
    by_full: dict[str, dict] = {}

    for path in sorted(tdir.rglob("*.lean")):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if "#print axioms" not in text:
            continue
        rel = path.relative_to(repo).as_posix()
        for match in _GUARDED_AXIOM_RE.finditer(text):
            info = match.group(1)
            dm = _AXIOM_DECL_RE.search(info)
            if not dm:
                continue
            full_name = dm.group(1).strip()
            if not full_name:
                continue
            if "does not depend on any axioms" in info:
                axioms: list[str] = []
            else:
                am = _AXIOM_LIST_RE.search(info)
                if not am:
                    continue
                axioms = [tok.strip() for tok in am.group(1).split(",") if tok.strip()]
            line = _line_number(text, match.start())
            rec = {
                "name": full_name,
                "axioms": axioms,
                "file": rel,
                "line": line,
            }
            by_full.setdefault(full_name, rec)
    return by_full


def _classify_test_modes(text: str) -> list[str]:
    modes: list[str] = []
    if re.search(r"\bdecide(?:\s*\+\s*kernel)?\b", text):
        modes.append("decide")
    if "#guard" in text:
        modes.append("#guard")
    if "rfl" in text and "decide" not in modes:
        modes.append("rfl")
    return modes


def _is_domain_relevant_import(test_rel: str, short_mod: str, mirror: str) -> bool:
    """Avoid attributing domain-specific test evidence to shared `Init`/`Tactic`/`Foundations` imports."""
    if short_mod == mirror:
        return True
    test_area = test_rel.removeprefix("CslibFrontierTests/").split("/", 1)[0]
    if test_area not in {"Foundations", "Tactic"} and short_mod.startswith(_SHARED_INFRA_PREFIXES):
        return False
    return True


def scan_test_evidence(
    repo: Path,
    lib_short_mods: set[str],
    standards_payload: dict | None = None,
) -> tuple[dict[str, list[dict]], dict[str, list[dict]], dict[str, list[dict]]]:
    """Index official test vectors, non-vacuity checks, and counterexample/tightness tests.

    Returns `(vectors_by_mod, nonvacuity_by_mod, counterexamples_by_mod)` keyed by short module
    names (`CslibFrontier.` stripped).
    """
    vectors_by_mod: dict[str, list[dict]] = defaultdict(list)
    nonvacuity_by_mod: dict[str, list[dict]] = defaultdict(list)
    counterexamples_by_mod: dict[str, list[dict]] = defaultdict(list)
    seen_vec: set[tuple[str, str]] = set()
    seen_nv: set[tuple[str, str]] = set()
    seen_ce: set[tuple[str, str]] = set()

    def _add(
        bucket: dict[str, list[dict]],
        seen: set[tuple[str, str]],
        mod: str,
        item: dict,
        cap: int = 6,
    ) -> None:
        key = (mod, item["path"])
        if key in seen or len(bucket[mod]) >= cap:
            return
        seen.add(key)
        bucket[mod].append(item)

    tdir = repo / "CslibFrontierTests"
    if tdir.is_dir():
        for tf in sorted(tdir.rglob("*.lean")):
            rel = tf.relative_to(repo).as_posix()
            low = rel.lower()
            try:
                head = tf.read_text(encoding="utf-8", errors="replace")[:16384]
            except OSError:
                continue

            imps = [
                h.normalize_module(m).removeprefix("CslibFrontier.")
                for m in _IMPORT_LINE_RE.findall(head)
            ]
            mirror = tf.relative_to(tdir).with_suffix("").as_posix().replace("/", ".")
            target_mods: list[str] = []
            if mirror in lib_short_mods:
                target_mods.append(mirror)
            is_central_nv = rel == "CslibFrontierTests/NonVacuity.lean" or "nonvacuit" in low
            is_central_vec = (
                "/vectors/" in low
                or "/adversarialvectors/" in low
                or low.endswith("vectors.lean")
            )
            max_imps = 80 if (is_central_nv or is_central_vec) else 25
            if len(imps) <= max_imps:
                for sm in imps:
                    if (
                        sm in lib_short_mods
                        and sm not in target_mods
                        and _is_domain_relevant_import(rel, sm, mirror)
                    ):
                        target_mods.append(sm)
            if not target_mods:
                continue

            doc_slice = head[:4500]
            modes = _classify_test_modes(head)

            if is_central_vec or ("crypto/" in low and _VECTOR_HINT_RE.search(doc_slice)):
                kind = "adversarial_vectors" if "adversarial" in low else "vectors"
                label = "Adversarial vectors" if kind == "adversarial_vectors" else "Test vectors"
                item = {"path": rel, "kind": kind, "label": label, "modes": modes}
                for sm in target_mods:
                    _add(vectors_by_mod, seen_vec, sm, item)

            if is_central_nv or _NONVACUITY_HINT_RE.search(doc_slice):
                item = {"path": rel, "kind": "nonvacuity", "label": "Non-vacuity"}
                for sm in target_mods:
                    _add(nonvacuity_by_mod, seen_nv, sm, item)

            if "counterexample" in low or "tightness" in low or _COUNTEREXAMPLE_HINT_RE.search(doc_slice):
                kind = "counterexample" if "counterexample" in (low + doc_slice.lower()) else "tightness"
                label = "Counterexample" if kind == "counterexample" else "Tightness / negative witness"
                item = {"path": rel, "kind": kind, "label": label}
                for sm in target_mods:
                    _add(counterexamples_by_mod, seen_ce, sm, item)

    # Supplement official test-vector mappings from `results/standards-*.md` strictly for files
    # that are vector/KAT suites (never tagging generic security-game tests as vectors).
    for std in (standards_payload or {}).get("standards") or []:
        badges = set(std.get("badges") or ())
        tests = [t for t in (std.get("tests") or []) if isinstance(t, str)]
        mods = [m for m in (std.get("modules") or []) if isinstance(m, str)]
        if "Test Vectors" not in badges and not any("vector" in t.lower() for t in tests):
            continue
        spec_id = str(std.get("spec_id") or std.get("id") or "Standard")
        for tpath in tests:
            if not tpath.endswith(".lean"):
                continue
            low_tp = tpath.lower()
            is_vec_file = "vector" in low_tp or "kat" in low_tp
            if not is_vec_file:
                tp = repo / tpath
                if tp.is_file():
                    try:
                        is_vec_file = bool(
                            _VECTOR_HINT_RE.search(
                                tp.read_text(encoding="utf-8", errors="replace")[:4500]
                            )
                        )
                    except OSError:
                        is_vec_file = False
            if not is_vec_file:
                continue
            item = {
                "path": tpath,
                "kind": "vectors",
                "label": f"{spec_id} vectors",
                "modes": [],
            }
            for sm in mods:
                if sm in lib_short_mods:
                    _add(vectors_by_mod, seen_vec, sm, item)

    return dict(vectors_by_mod), dict(nonvacuity_by_mod), dict(counterexamples_by_mod)


def _lookup_axiom_guard(guards: dict[str, dict], decl_name: str) -> dict | None:
    """Look up an exact fully qualified declaration name in `guards` (no bare-tail fallback)."""
    if decl_name in guards:
        return guards[decl_name]
    if decl_name.startswith("CslibFrontier."):
        alt = "Cslib." + decl_name[len("CslibFrontier.") :]
        if alt in guards:
            return guards[alt]
    return None


def _build_axiom_info(
    decl_name: str,
    guards: dict[str, dict],
    *,
    has_global_audit: bool,
    cone_sorry: bool = False,
) -> dict:
    """Return honest, provenance-tagged axiom footprint metadata for one declaration."""
    if cone_sorry:
        return {
            "mode": "cone_sorry",
            "axioms": ["sorryAx"],
            "guarded": False,
            "standard": False,
            "axiom_free": False,
            "choice_free": False,
            "file": "",
            "line": 0,
        }
    guard = _lookup_axiom_guard(guards, decl_name)
    if guard is not None:
        axs = list(guard["axioms"])
        all_std = all(a in STANDARD_AXIOM_SET for a in axs)
        return {
            "mode": "guarded",
            "axioms": axs,
            "guarded": True,
            "standard": all_std,
            "axiom_free": len(axs) == 0,
            "choice_free": all_std and ("Classical.choice" not in axs),
            "file": guard["file"],
            "line": guard["line"],
        }
    if has_global_audit:
        return {
            "mode": "audit_ceiling",
            "axioms": list(STANDARD_AXIOMS),
            "guarded": False,
            "standard": True,
            "axiom_free": False,
            "choice_free": False,
            "file": "scripts/CheckAxioms.lean",
            "line": 1,
        }
    return {
        "mode": "unverified",
        "axioms": [],
        "guarded": False,
        "standard": False,
        "axiom_free": False,
        "choice_free": False,
        "file": "",
        "line": 0,
    }


def _collect_source_results_payload(
    repo: Path,
    lib_index: rm.LibraryIndex,
    bib_all: dict[str, dict],
    tests_map: dict[str, list[str]],
    all_assumptions: list[dict],
    reg_src: dict[str, dict] | None = None,
) -> dict:
    """Build a compact results payload directly from source when `pages.build` did not pass one."""
    use_cached_lc = lc.registry_available() and repo.resolve() == HERE.parents[1].resolve()
    raw = lc.registered_results(repo) if use_cached_lc else registry.collect_from_source(repo)
    reg_src = reg_src if reg_src is not None else rm.scan_registry_sources(repo)
    extractor = rm.TheoremExtractor(repo, lib_index)
    out_results: list[dict] = []
    cited_bib: dict[str, dict] = {}

    for r in raw:
        rid = str(r.get("id") or "")
        if not rid:
            continue
        src_meta = reg_src.get(rid) or {}
        # Keep full `CslibFrontier.*` module names so `lib_index.resolve_decl` matches cleanly.
        full_hints = [
            m for m in (src_meta.get("file_imports") or r.get("candidate_modules") or ())
            if isinstance(m, str) and m.startswith("CslibFrontier.")
        ]
        opens = list(src_meta.get("opens") or ())
        resolved_thms: list[list[str]] = []
        thm_details: list[dict] = []
        inferred_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
        for raw_t in r.get("theorems") or []:
            t_name = str(raw_t)
            t_mod = ""
            res = lib_index.resolve_decl(t_name, full_hints, opens)
            if res:
                t_mod, t_name, _ = res
            elif inferred_mod:
                t_mod = f"CslibFrontier.{inferred_mod}"
            if t_mod and not inferred_mod:
                inferred_mod = t_mod.removeprefix("CslibFrontier.")
            resolved_thms.append([t_name, t_mod])
            if t_mod:
                thm_details.append(extractor.extract(t_name, t_mod))
            else:
                thm_details.append({"name": t_name, "module": ""})
        short_mod = inferred_mod or (
            full_hints[0].removeprefix("CslibFrontier.") if len(full_hints) == 1 else ""
        )
        area = (
            h.area_of(f"CslibFrontier/{short_mod.replace('.', '/')}.lean")
            if short_mod
            else h.OTHER
        )
        sources = [
            [
                str(s.get("bib_key") or ""),
                str(s.get("source_theorem") or ""),
                str(s.get("locator") or ""),
            ]
            for s in (r.get("sources") or [])
        ]
        for bk, _, _ in sources:
            if bk and bk in bib_all and bk not in cited_bib:
                cited_bib[bk] = bib_all[bk]
        review_note = str(r.get("review_note") or "")
        review_key = rm.classify_review(
            {
                "original": bool(r.get("original")),
                "review_status": r.get("review_status") or r.get("source_review") or "",
                "review_note": review_note,
            },
            sources,
        )
        sigs = [d.get("sig", "") for d in thm_details if d.get("sig")]
        hints = lib_index.mod_hints.get(short_mod, 0)
        topic = str(r.get("topic") or "")
        scope = str(r.get("scope") or "")
        model = rm.classify_model(short_mod, topic, scope, sigs, hints)
        matched_ass = rm.match_assumptions(all_assumptions, short_mod, topic, scope, sigs)
        test_files = list(tests_map.get(short_mod, ()))
        for a in matched_ass:
            nv = a.get("nonvacuity_file")
            if nv and nv not in test_files:
                test_files.append(nv)

        out_results.append({
            "id": rid,
            "title": str(r.get("title") or rid),
            "topic": topic,
            "area": area,
            "module": short_mod,
            "scope": scope,
            "registry_file": str(r.get("registry_file") or ""),
            "registry_line": int(r.get("registry_line") or 0),
            "sources": sources,
            "theorems": resolved_thms,
            "theorem_details": [
                {k: v for k, v in d.items() if k in ("line", "sig", "doc") and v}
                for d in thm_details
            ],
            "kernel": "uncensused",
            "model": model,
            "review": review_key,
            "locators_verified": rm.locators_complete(sources),
            "original": bool(r.get("original")),
            "review_note": review_note,
            "tests": test_files,
        })
    return {"results": out_results, "bib": cited_bib}


def _extract_review_test_links(
    review_note: str,
    repo: Path,
    nv_list: list[dict],
    ce_list: list[dict],
) -> tuple[list[dict], list[dict]]:
    """Capture explicit `CslibFrontierTests/...` non-vacuity/counterexample files in review notes.

    Checks keywords strictly within the local sentence/clause around each path mention rather
    than applying note-wide keywords to unrelated test paths.
    """
    if not review_note:
        return nv_list, ce_list
    out_nv = list(nv_list)
    out_ce = list(ce_list)
    nv_paths = {x["path"] for x in out_nv}
    ce_paths = {x["path"] for x in out_ce}
    for match in _REVIEW_TEST_PATH_RE.finditer(review_note):
        rel = match.group(1)
        if not (repo / rel).is_file():
            continue
        low_rel = rel.lower()
        win_start = max(0, match.start() - 90)
        win_end = min(len(review_note), match.end() + 60)
        local_ctx = review_note[win_start:win_end].lower()
        if ("nonvacuit" in low_rel or _NONVACUITY_HINT_RE.search(local_ctx)) and rel not in nv_paths:
            out_nv.append({"path": rel, "kind": "nonvacuity", "label": "Non-vacuity (review)"})
            nv_paths.add(rel)
        if ("counterexample" in low_rel or _COUNTEREXAMPLE_HINT_RE.search(local_ctx)) and rel not in ce_paths:
            out_ce.append({"path": rel, "kind": "counterexample", "label": "Counterexample (review)"})
            ce_paths.add(rel)
    return out_nv, out_ce


def build_search_data(
    repo: Path,
    *,
    results_payload: dict | None = None,
    standards_payload: dict | None = None,
    ctx: dict | None = None,
    census: tuple | None = None,
    max_extra_decls: int = 1200,
) -> dict:
    """Build the complete searchable theorem and Kernel-Trust Card dataset for `repo`."""
    repo = repo.resolve()
    lib_dir = repo / "CslibFrontier"
    lib_paths = (
        sorted(p.relative_to(repo).as_posix() for p in lib_dir.rglob("*.lean"))
        if lib_dir.is_dir()
        else []
    )
    lib_short_mods = {h.module_of(p).removeprefix("CslibFrontier.") for p in lib_paths}

    lib_index: rm.LibraryIndex | None = (ctx or {}).get("lib")
    if lib_index is None:
        lib_index = rm.LibraryIndex(repo, lib_paths)
    bib_all: dict[str, dict] = (ctx or {}).get("bib") or rm.parse_bib(repo)
    tests_map: dict[str, list[str]] = (
        (ctx or {}).get("tests") or rm.scan_tests(repo, lib_short_mods)
    )
    all_assumptions: list[dict] = (ctx or {}).get("assumptions") or rm.parse_assumptions(repo)
    reg_src: dict[str, dict] | None = (ctx or {}).get("reg_src")

    if results_payload is None:
        results_payload = _collect_source_results_payload(
            repo, lib_index, bib_all, tests_map, all_assumptions, reg_src=reg_src
        )

    if standards_payload is None:
        local_ctx = ctx or {
            "lib": lib_index,
            "bib": bib_all,
            "assumptions": all_assumptions,
            "tests": tests_map,
        }
        standards_payload = standards_mod.build_payload(
            repo, results_payload=results_payload, ctx=local_ctx
        )

    census_report = census[0] if census else None
    census_cones = (census_report or {}).get("cones") or {}

    axiom_guards = scan_axiom_guards(repo)
    has_global_audit = (
        (repo / "scripts/CheckAxioms.lean").is_file()
        or (repo / "CslibFrontierTests/Axioms.lean").is_file()
    )
    vec_by_mod, nv_by_mod, ce_by_mod = scan_test_evidence(
        repo, lib_short_mods, standards_payload=standards_payload
    )
    extractor = rm.TheoremExtractor(repo, lib_index)

    entries: list[dict] = []
    seen_decl_keys: set[tuple[str, str]] = set()
    used_bib: dict[str, dict] = {}
    res_bib = results_payload.get("bib") or {}

    def _register_bib(bk: str) -> None:
        if not bk or bk in used_bib:
            return
        if bk in res_bib:
            used_bib[bk] = res_bib[bk]
        elif bk in bib_all:
            used_bib[bk] = bib_all[bk]

    # 1. Index every theorem from every registered headline result.
    registered_results_count = 0
    for r in results_payload.get("results") or []:
        rid = str(r.get("id") or "")
        if not rid:
            continue
        registered_results_count += 1
        title = str(r.get("title") or rid)
        topic = str(r.get("topic") or "")
        res_area = str(r.get("area") or h.OTHER)
        res_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
        model = str(r.get("model") or "Mathematical")
        review = str(r.get("review") or "recorded_located")
        review_note = str(r.get("review_note") or "")
        original = bool(r.get("original"))
        locators_verified = bool(r.get("locators_verified"))
        sources = list(r.get("sources") or [])
        for src in sources:
            if isinstance(src, (list, tuple)) and src:
                _register_bib(str(src[0]))
        cone = r.get("cone") or census_cones.get(rid) or {}
        cone_sorry = bool(cone.get("sorry"))
        if cone:
            kernel = (
                "sorry"
                if cone_sorry
                else ("missing" if cone.get("found", 0) < cone.get("requested", 0) else "verified")
            )
        else:
            kernel = str(r.get("kernel") or "uncensused")
        reg_file = str(r.get("registry_file") or "")
        reg_line = int(r.get("registry_line") or 0)

        theorems = list(r.get("theorems") or [])
        details = list(r.get("theorem_details") or [])
        if not theorems:
            theorems = [[title, f"CslibFrontier.{res_mod}" if res_mod else ""]]
            details = [{}]

        for idx, pair in enumerate(theorems):
            if not isinstance(pair, (list, tuple)) or not pair:
                continue
            decl_name = str(pair[0])
            full_mod = str(pair[1]) if len(pair) > 1 and pair[1] else (
                f"CslibFrontier.{res_mod}" if res_mod else ""
            )
            short_mod = full_mod.removeprefix("CslibFrontier.")
            area = (
                h.area_of(f"CslibFrontier/{short_mod.replace('.', '/')}.lean")
                if short_mod
                else res_area
            )
            det = details[idx] if idx < len(details) and isinstance(details[idx], dict) else {}
            if not det.get("sig") and full_mod:
                det = extractor.extract(decl_name, full_mod)
            sig = _truncate(str(det.get("sig") or ""), _SIG_MAX_CHARS)
            doc = _truncate(str(det.get("doc") or r.get("scope") or ""), _DOC_MAX_CHARS)
            line = int(det.get("line") or 0)

            vectors = list(vec_by_mod.get(short_mod, ()))
            if not vectors and res_mod and res_mod != short_mod:
                vectors = list(vec_by_mod.get(res_mod, ()))
            nv_links = list(nv_by_mod.get(short_mod, ()))
            ce_links = list(ce_by_mod.get(short_mod, ()))
            nv_links, ce_links = _extract_review_test_links(
                review_note, repo, nv_links, ce_links
            )
            for tf in r.get("tests") or []:
                low_tf = str(tf).lower()
                if "nonvacuit" in low_tf and all(x["path"] != tf for x in nv_links):
                    nv_links.append({"path": tf, "kind": "nonvacuity", "label": "Non-vacuity"})
                if "counterexample" in low_tf and all(x["path"] != tf for x in ce_links):
                    ce_links.append({"path": tf, "kind": "counterexample", "label": "Counterexample"})

            axiom_info = _build_axiom_info(
                decl_name,
                axiom_guards,
                has_global_audit=has_global_audit,
                cone_sorry=cone_sorry,
            )

            decl_key = (short_mod, decl_name)
            seen_decl_keys.add(decl_key)
            entry: dict = {
                "id": f"res:{rid}:{idx}" if len(theorems) > 1 else f"res:{rid}",
                "kind": "result",
                "name": decl_name,
                "title": title,
                "result_id": rid,
                "area": area,
                "module": short_mod,
                "line": line,
                "sig": sig,
                "doc": doc,
                "topic": topic,
                "model": model,
                "review": review,
                "original": original,
                "locators_verified": locators_verified,
                "kernel": kernel,
                "axiom": axiom_info,
                "sources": sources,
                "vectors": vectors,
                "nonvacuity": nv_links,
                "counterexamples": ce_links,
            }
            if reg_file:
                entry["registry_file"] = reg_file
                if reg_line:
                    entry["registry_line"] = reg_line
            if review_note:
                entry["review_note"] = _truncate(review_note, 260)
            entries.append(entry)

    # 2. Index every `#guard_msgs in #print axioms`-guarded library declaration not yet indexed,
    #    plus key public declarations from evidence-backed modules and cross-area breadth headlines.
    extra_candidates: list[tuple[int, str, str, str, int]] = []
    for full_name, rec in sorted(axiom_guards.items()):
        info = lib_index.decl_map.get(full_name)
        if not info:
            continue
        full_mod, kind_code, line_no = info
        short_mod = full_mod.removeprefix("CslibFrontier.")
        if (short_mod, full_name) in seen_decl_keys:
            continue
        extra_candidates.append((0, short_mod, full_name, kind_code, line_no))

    evidence_mods = sorted(set(vec_by_mod) | set(nv_by_mod) | set(ce_by_mod))
    for short_mod in evidence_mods:
        for decl_name, kind_code, line_no in lib_index.mod_headlines.get(short_mod, ())[:3]:
            if (short_mod, decl_name) not in seen_decl_keys:
                extra_candidates.append((1, short_mod, decl_name, kind_code, line_no))

    for short_mod in sorted(lib_short_mods):
        hls = lib_index.mod_headlines.get(short_mod, ())
        if not hls:
            continue
        decl_name, kind_code, line_no = hls[0]
        if (short_mod, decl_name) not in seen_decl_keys:
            extra_candidates.append((2, short_mod, decl_name, kind_code, line_no))

    extra_candidates.sort(key=lambda item: (item[0], item[1], item[4], item[2]))
    kind_label = {"t": "theorem", "d": "def", "a": "def", "s": "def", "c": "def", "i": "def"}

    # Track Priority-2 breadth quota independently so Priority-1 evidence modules cannot starve it.
    added_prio2 = 0
    for prio, short_mod, decl_name, kind_code, line_no in extra_candidates:
        if prio >= 2 and added_prio2 >= max_extra_decls:
            continue
        if (short_mod, decl_name) in seen_decl_keys:
            continue
        full_mod = f"CslibFrontier.{short_mod}"
        det = extractor.extract(decl_name, full_mod)
        sig = _truncate(str(det.get("sig") or ""), _SIG_MAX_CHARS)
        if prio >= 2 and not sig:
            continue
        doc = _truncate(
            str(det.get("doc") or lib_index.mod_doc.get(short_mod, "")),
            _DOC_MAX_CHARS,
        )
        area = h.area_of(f"CslibFrontier/{short_mod.replace('.', '/')}.lean")
        hints = lib_index.mod_hints.get(short_mod, 0)
        model = rm.classify_model(short_mod, "", doc, [sig] if sig else [], hints)
        axiom_info = _build_axiom_info(
            decl_name,
            axiom_guards,
            has_global_audit=has_global_audit,
            cone_sorry=False,
        )
        seen_decl_keys.add((short_mod, decl_name))
        if prio >= 2:
            added_prio2 += 1
        entries.append({
            "id": f"decl:{short_mod}:{decl_name}",
            "kind": kind_label.get(kind_code, "theorem"),
            "name": decl_name,
            "title": decl_name.rsplit(".", 1)[-1],
            "result_id": "",
            "area": area,
            "module": short_mod,
            "line": int(det.get("line") or line_no),
            "sig": sig,
            "doc": doc,
            "topic": "",
            "model": model,
            "review": "unregistered",
            "original": False,
            "locators_verified": False,
            "kernel": (
                "guarded"
                if axiom_info["guarded"]
                else ("audited" if has_global_audit else "unverified")
            ),
            "axiom": axiom_info,
            "sources": [],
            "vectors": list(vec_by_mod.get(short_mod, ())),
            "nonvacuity": list(nv_by_mod.get(short_mod, ())),
            "counterexamples": list(ce_by_mod.get(short_mod, ())),
        })

    area_counts = Counter(e["area"] for e in entries)
    review_counts = Counter(e["review"] for e in entries)
    summary = {
        "total_entries": len(entries),
        "registered_results": registered_results_count,
        "with_signatures": sum(1 for e in entries if e.get("sig")),
        "axiom_guarded": sum(1 for e in entries if e["axiom"]["guarded"]),
        "axiom_free": sum(1 for e in entries if e["axiom"]["axiom_free"]),
        "choice_free": sum(1 for e in entries if e["axiom"]["choice_free"]),
        "with_vectors": sum(1 for e in entries if e.get("vectors")),
        "with_nonvacuity": sum(1 for e in entries if e.get("nonvacuity")),
        "with_counterexamples": sum(1 for e in entries if e.get("counterexamples")),
        "with_witnesses": sum(
            1 for e in entries if e.get("nonvacuity") or e.get("counterexamples")
        ),
        "has_global_axiom_audit": has_global_audit,
        "area_counts": {a: area_counts[a] for a in SITE_AREAS if area_counts[a]},
        "review_counts": dict(sorted(review_counts.items())),
    }

    reviews_meta = {k: {"label": lbl, "desc": desc} for k, lbl, desc in rm.REVIEW_LEVELS}
    reviews_meta["unregistered"] = {
        "label": "Library declaration",
        "desc": (
            "Direct Lean declaration in CslibFrontier/ (not a separate CslibFrontierResults/ "
            "entry; inspect the linked source file and module docstring for provenance)."
        ),
    }

    return {
        "schema_version": 1,
        "summary": summary,
        "areas": [a for a in SITE_AREAS if area_counts[a]],
        "reviews": reviews_meta,
        "bib": used_bib,
        "entries": entries,
    }


def compact_search_payload(data: dict) -> dict:
    """Losslessly compact a `build_search_data()` dict via string/object interning for HTML embedding."""
    test_pool: list[list] = []
    test_idx: dict[tuple, int] = {}
    file_pool: list[str] = []
    file_idx: dict[str, int] = {}
    mod_pool: list[str] = []
    mod_idx: dict[str, int] = {}
    res_pool: dict[str, list] = {}

    def _intern_file(path: str) -> int:
        if path not in file_idx:
            file_idx[path] = len(file_pool)
            file_pool.append(path)
        return file_idx[path]

    def _intern_mod(mod: str) -> int:
        if mod not in mod_idx:
            mod_idx[mod] = len(mod_pool)
            mod_pool.append(mod)
        return mod_idx[mod]

    def _intern_test(item: dict) -> int:
        modes = tuple(item.get("modes") or ())
        key = (item.get("path", ""), item.get("kind", ""), item.get("label", ""), modes)
        if key not in test_idx:
            test_idx[key] = len(test_pool)
            row = [key[0], key[1], key[2]]
            if modes:
                row.append(list(modes))
            test_pool.append(row)
        return test_idx[key]

    def _encode_axiom(ax: dict) -> object:
        mode = ax.get("mode", "unverified")
        if mode == "audit_ceiling":
            return 0
        if mode == "unverified":
            return 1
        if mode == "cone_sorry":
            return 2
        return [list(ax.get("axioms") or ()), _intern_file(ax.get("file", "")), int(ax.get("line") or 0)]

    compact_entries: list[list] = []
    for e in data.get("entries") or ():
        rid = e.get("result_id") or ""
        if rid and rid not in res_pool:
            res_pool[rid] = [
                e.get("title") or "",
                e.get("topic") or "",
                e.get("review") or "recorded_located",
                1 if e.get("original") else 0,
                1 if e.get("locators_verified") else 0,
                e.get("sources") or [],
                e.get("registry_file") or "",
                int(e.get("registry_line") or 0),
                e.get("review_note") or "",
            ]
        title = "" if rid else (e.get("title") or "")
        compact_entries.append([
            e.get("id") or "",
            e.get("kind") or "theorem",
            e.get("name") or "",
            title,
            rid,
            e.get("area") or h.OTHER,
            _intern_mod(e.get("module") or ""),
            int(e.get("line") or 0),
            e.get("sig") or "",
            e.get("doc") or "",
            e.get("model") or "Mathematical",
            e.get("kernel") or "",
            _encode_axiom(e.get("axiom") or {}),
            [_intern_test(x) for x in (e.get("vectors") or ())],
            [_intern_test(x) for x in (e.get("nonvacuity") or ())],
            [_intern_test(x) for x in (e.get("counterexamples") or ())],
        ])

    return {
        "schema_version": data.get("schema_version", 1),
        "compact": 1,
        "summary": data.get("summary") or {},
        "areas": data.get("areas") or [],
        "reviews": data.get("reviews") or {},
        "bib": data.get("bib") or {},
        "mod_pool": mod_pool,
        "file_pool": file_pool,
        "test_pool": test_pool,
        "res_pool": res_pool,
        "entries": compact_entries,
    }


def write_search_page(
    out_dir: Path,
    repo_root: Path,
    *,
    sha: str | None = None,
    timestamp: int | None = None,
    repo_url: str = DEFAULT_REPO_URL,
    lean: bool = False,
    prs: bool = False,
    agents: bool = False,
    stats: bool = False,
    results_payload: dict | None = None,
    standards_payload: dict | None = None,
    ctx: dict | None = None,
    census: tuple | None = None,
    max_extra_decls: int = 1200,
    emit_json: bool = False,
) -> Path:
    """Render `search.html` and its static assets into `out_dir` (plus `search-data.json` when `emit_json`)."""
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    for asset in ("search.js", "trust-card.js", "search.css", "viz.css", "viz.js"):
        src = ASSETS / asset
        if src.is_file():
            shutil.copyfile(src, out_dir / asset)

    head_sha, head_ts = _git_head_meta(repo_root)
    meta = {
        "sha": sha or head_sha,
        "time": timestamp if timestamp is not None else head_ts,
        "repoUrl": repo_url,
        "apiRoot": "../",
        "libRoot": "CslibFrontier",
        "areas": SITE_AREAS,
        "lean": lean,
        "prs": prs,
        "agents": agents,
        "stats": stats,
    }
    search_payload = build_search_data(
        repo_root,
        results_payload=results_payload,
        standards_payload=standards_payload,
        ctx=ctx,
        census=census,
        max_extra_decls=max_extra_decls,
    )
    compact = compact_search_payload(search_payload)
    payload = {"meta": meta, "search": compact}

    template_path = ASSETS / "search.html"
    template = template_path.read_text(encoding="utf-8")
    embedded = _safe_json(payload)
    if DATA_PLACEHOLDER in template:
        rendered = template.replace(DATA_PLACEHOLDER, embedded, 1)
    else:
        rendered = template.replace(
            '<script id="data" type="application/json">{}</script>',
            f'<script id="data" type="application/json">{embedded}</script>',
            1,
        )

    out_html = out_dir / "search.html"
    out_html.write_text(rendered, encoding="utf-8")
    if emit_json:
        (out_dir / "search-data.json").write_text(
            json.dumps(payload, separators=(",", ":")),
            encoding="utf-8",
        )
    return out_html


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Build the In-Browser Theorem Search & Kernel-Trust Cards page."
    )
    ap.add_argument("--out", type=Path, required=True, help="output directory for search.html")
    ap.add_argument(
        "--repo",
        type=Path,
        default=HERE.parents[1],
        help="repository root (defaults to parent of tools/viz)",
    )
    ap.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="repository URL for source links")
    ap.add_argument(
        "--max-extra-decls",
        type=int,
        default=1200,
        help="cap on additional library headline declarations beyond registered results",
    )
    ap.add_argument(
        "--emit-json",
        action="store_true",
        help="also write search-data.json alongside search.html",
    )
    args = ap.parse_args(argv)

    repo_root = resolve_repo_root(args.repo)
    out_path = write_search_page(
        args.out,
        repo_root,
        repo_url=args.repo_url,
        max_extra_decls=args.max_extra_decls,
        emit_json=args.emit_json,
    )
    raw = out_path.read_text(encoding="utf-8")
    m = re.search(r'<script id="data" type="application/json">(.*?)</script>', raw, re.S)
    s = json.loads(m.group(1))["search"]["summary"] if m else {}
    size_kb = out_path.stat().st_size / 1024
    print(
        f"wrote {out_path} ({size_kb:.1f} KB): "
        f"{s.get('total_entries', 0):,} entries, "
        f"{s.get('registered_results', 0):,} results, "
        f"{s.get('with_signatures', 0):,} signatures, "
        f"{s.get('axiom_guarded', 0):,} guarded axioms ({s.get('axiom_free', 0):,} axiom-free), "
        f"{s.get('with_vectors', 0):,} vector-covered, "
        f"{s.get('with_nonvacuity', 0):,} non-vacuity, "
        f"{s.get('with_counterexamples', 0):,} counterexamples"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
