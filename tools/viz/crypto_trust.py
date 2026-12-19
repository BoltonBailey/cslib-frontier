# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Live cryptographic trust and spelling scorecard for `viz/standards.html`.

Computes five deterministic source-only trust checks per catalog standard in `results/standards-*.md`
by importing and reusing the repository's existing checkers without duplicating their Lean parsing:

1. **Baselines & Gaps (`gaps`)**: exact module- and declaration-level matches against
   `scripts/reduction_witnesses_baseline.json`, `scripts/security_premises_baseline.json`, and
   `scripts/hardness_assumptions_baseline.json`.
2. **`import all` Hygiene (`import_all`)**: header-parsed scan (reusing `scripts/ci/select_guide.py`)
   across every linked library and test `.lean` file.
3. **Canonical Game Spelling (`game_spelling`)**: invokes `scripts/check_game_spelling.py`'s
   `scan_text` strictly on deduplicated `CslibFrontier/Crypto/**/*.lean` files referenced by the
   standards catalog.
4. **Negative Witness Coverage (`negative_witnesses`)**: reuses `scripts/check_negative_witnesses.py`
   scoped to the standards' referenced Crypto modules, reaching sibling subsystem modules, and
   matching test files.
5. **Single-Def Correspondence (`single_def`)**: invokes `scripts/check_single_def_vectors.py`
   directly on `results/standards-*.md` and matches each standard row by `(source_path, line)`.
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import sys

_REPO_SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"
_REPO_SCRIPTS_CI = _REPO_SCRIPTS / "ci"
for _scripts_path in (_REPO_SCRIPTS, _REPO_SCRIPTS_CI):
    if _scripts_path.is_dir() and str(_scripts_path) not in sys.path:
        sys.path.append(str(_scripts_path))

MAX_ITEMS_PER_CHECK = 20
_MAX_REASON_CHARS = 240

CHECKS_META: tuple[dict[str, str], ...] = (
    {
        "slug": "gaps",
        "label": "Baseline Gaps",
        "short_label": "Gaps",
        "description": (
            "Baselined uncertified reduction gaps, flagged security premises, and "
            "hardness-assumption audit gaps belonging to this standard's Lean modules."
        ),
    },
    {
        "slug": "import_all",
        "label": "import all",
        "short_label": "import all",
        "description": (
            "Zero `import all` declarations across the standard's linked library and test "
            "Lean files (comment- and string-masked)."
        ),
    },
    {
        "slug": "game_spelling",
        "label": "Game Spelling",
        "short_label": "Spelling",
        "description": (
            "Canonical public Crypto signature spelling (`ℝ≥0`, `Pr[...]`, `Game.advantage`; "
            "flags leaked `ENNReal`/`ℝ≥0∞`, raw `ProbComp.eval ... true`, `StateT.lift`, and "
            "bespoke `*Advantage` definitions)."
        ),
    },
    {
        "slug": "negative_witnesses",
        "label": "Negative Witnesses",
        "short_label": "Witnesses",
        "description": (
            "Checked (sorry-free) attack or refutation witnesses for public security game and "
            "experiment definitions in this standard's Crypto modules."
        ),
    },
    {
        "slug": "single_def",
        "label": "Single-Def Vectors",
        "short_label": "Single-Def",
        "description": (
            "Single-definition correspondence verifying linked test vectors exercise the exact "
            "canonical Lean specification constants with zero two-definition drift, `sorry`, "
            "or `native_decide`."
        ),
    },
)

_VERIFICATION_MODE_LABELS: dict[str, str] = {
    "kernel_decide": "decide",
    "interpreter_guard": "guard",
}

# Fallback regex used only if `scripts/ci/select_guide.py` is unavailable or raises AmbiguousHeader.
_IMPORT_ALL_FALLBACK_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:(?:public|private|meta)\s+)*import\s+all(?=\s+\S)"
)
_GAME_TEXT_NEEDLES = ("Game", "Experiment", "game", "experiment")
_GENERIC_NEEDLE_SHORTS = frozenset({
    "game",
    "experiment",
    "distinguisher",
    "adversary",
    "oracle",
    "scheme",
    "protocol",
})

_FLAGGED_STATUSES = frozenset({"baselined", "flagged", "partial", "missing", "failed"})
_PASSING_STATUSES = frozenset({"clean", "ok"})


def _load_script_modules() -> dict[str, object | None]:
    """Import sibling `scripts/` modules lazily, degrading cleanly if unavailable."""
    loaded: dict[str, object | None] = {
        "select_guide": None,
        "proof_lengths": None,
        "game_spelling": None,
        "negative_witnesses": None,
        "single_def": None,
    }
    for key, mod_name in (
        ("select_guide", "select_guide"),
        ("proof_lengths", "proof_lengths"),
        ("game_spelling", "check_game_spelling"),
        ("negative_witnesses", "check_negative_witnesses"),
        ("single_def", "check_single_def_vectors"),
    ):
        try:
            loaded[key] = __import__(mod_name)
        except Exception:
            loaded[key] = None
    return loaded


def _trim_reason(text: str) -> str:
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    if len(s) > _MAX_REASON_CHARS:
        return s[: _MAX_REASON_CHARS - 1].rstrip() + "…"
    return s


def _normalize_rel(path_str: str) -> str:
    s = str(path_str or "").strip().replace("\\", "/")
    while s.startswith("./"):
        s = s[2:]
    return s


def _module_file(short_mod: str) -> str:
    clean = short_mod.removeprefix("CslibFrontier.")
    return f"CslibFrontier/{clean.replace('.', '/')}.lean"


def _make_fast_import_graph(cgs, root: Path, select_guide_mod=None):
    """Build an `ImportGraph` subclass reusing `select_guide` header parsing and cycle-safe DFS."""

    class _FastImportGraph(cgs.ImportGraph):
        def direct_imports(self, rel_path: str) -> set[str]:
            if rel_path in self._direct:
                return self._direct[rel_path]
            if select_guide_mod is None:
                return super().direct_imports(rel_path)
            path = (self.root / rel_path).resolve()
            try:
                path.relative_to(self.root)
            except ValueError:
                self._direct[rel_path] = set()
                return self._direct[rel_path]
            if not path.is_file() or path.is_symlink():
                self._direct[rel_path] = set()
                return self._direct[rel_path]
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
                _, spans = select_guide_mod.parse_header_spans_text(
                    text, resolve_module_paths=False
                )
            except (OSError, ValueError):
                return super().direct_imports(rel_path)
            imps = {imp.module for _, imp in spans}
            self._direct[rel_path] = imps
            return imps

        def reachable_modules(self, start_file: str) -> set[str]:
            cached = self._reachable.get(start_file)
            if cached is not None:
                return cached
            in_progress: set[str] = set()
            cycle_hits = 0

            def _dfs(rel: str) -> set[str]:
                nonlocal cycle_hits
                if rel in self._reachable:
                    return self._reachable[rel]
                if rel in in_progress:
                    cycle_hits += 1
                    return set()
                in_progress.add(rel)
                hits_before = cycle_hits
                acc: set[str] = set()
                for mod in self.direct_imports(rel):
                    acc.add(mod)
                    if mod.startswith(("CslibFrontier", "CslibFrontierTests")):
                        mod_rel = cgs.module_to_path(mod)
                        sub = self._reachable.get(mod_rel)
                        if sub is None:
                            sub = _dfs(mod_rel)
                        acc.update(sub)
                in_progress.discard(rel)
                if cycle_hits == hits_before:
                    self._reachable[rel] = acc
                return acc

            res = _dfs(start_file)
            if cycle_hits > 0 and start_file not in self._reachable:
                return super().reachable_modules(start_file)
            return res

    return _FastImportGraph(root)


# --------------------------------------------------------------------------------------------
# Check 1: Baselines & Gaps


def _load_json_dict(path: Path) -> tuple[bool, dict]:
    if not path.is_file():
        return False, {}
    try:
        raw = json.loads(path.read_text(encoding="utf-8", errors="replace"))
    except (OSError, json.JSONDecodeError, ValueError):
        return False, {}
    if not isinstance(raw, dict):
        return False, {}
    return True, raw


def _load_baselines(repo: Path) -> dict:
    """Load the three repository baseline JSON files gracefully."""
    scripts_dir = repo / "scripts"
    red_ok, red_raw = _load_json_dict(scripts_dir / "reduction_witnesses_baseline.json")
    prem_ok, prem_raw = _load_json_dict(scripts_dir / "security_premises_baseline.json")
    ha_ok, ha_raw = _load_json_dict(scripts_dir / "hardness_assumptions_baseline.json")

    files_loaded: list[str] = []
    if red_ok:
        files_loaded.append("reduction_witnesses_baseline.json")
    if prem_ok:
        files_loaded.append("security_premises_baseline.json")
    if ha_ok:
        files_loaded.append("hardness_assumptions_baseline.json")

    red_entries: dict[str, dict] = {
        k: v for k, v in red_raw.items() if isinstance(k, str) and isinstance(v, dict)
    }
    prem_entries: dict[str, dict] = {
        k: v for k, v in prem_raw.items() if isinstance(k, str) and isinstance(v, dict)
    }
    ha_sections: dict[str, dict[str, str]] = {}
    for sec in ("docstrings", "locators", "headlines"):
        sec_val = ha_raw.get(sec)
        if isinstance(sec_val, dict):
            ha_sections[sec] = {
                k: str(v) for k, v in sec_val.items() if isinstance(k, str)
            }
        else:
            ha_sections[sec] = {}

    red_kinds = Counter(str(v.get("kind") or "gap") for v in red_entries.values())
    red_gaps = sum(
        cnt for k, cnt in red_kinds.items() if k not in ("via_certified_program", "exempt")
    )
    repo_baselines = {
        "available": bool(files_loaded),
        "files_loaded": files_loaded,
        "reduction_witnesses": len(red_entries),
        "reduction_witnesses_gaps": red_gaps,
        "reduction_witnesses_via": red_kinds.get("via_certified_program", 0),
        "reduction_witnesses_exempt": red_kinds.get("exempt", 0),
        "security_premises": len(prem_entries),
        "hardness_assumptions_docstrings": len(ha_sections["docstrings"]),
        "hardness_assumptions_locators": len(ha_sections["locators"]),
        "hardness_assumptions_headlines": len(ha_sections["headlines"]),
    }
    needs_decl_resolution = bool(
        any(ha_sections.values())
        or any(not str(v.get("module") or "").strip() for v in red_entries.values())
        or any(not str(v.get("module") or "").strip() for v in prem_entries.values())
    )
    return {
        "available": bool(files_loaded),
        "reduction": red_entries,
        "premises": prem_entries,
        "hardness": ha_sections,
        "needs_decl_resolution": needs_decl_resolution,
        "repo_baselines": repo_baselines,
    }


def _resolve_decl_file(
    decl_name: str,
    lib_meta,
    local_decl_files: dict[str, set[str]],
) -> set[str]:
    """Resolve `decl_name` to exact owning `CslibFrontier/...` file path(s), avoiding loose matches."""
    files: set[str] = set()
    if lib_meta is not None:
        dm = lib_meta.decl_map.get(decl_name)
        if dm is not None and decl_name not in getattr(lib_meta, "ambiguous_full", ()):
            if str(dm[0]).startswith("CslibFrontier."):
                files.add(_module_file(dm[0]))
        else:
            tail = decl_name.rsplit(".", 1)[-1]
            for full_mod, full_name in lib_meta.tail_map.get(tail, ()):
                if full_name == decl_name and str(full_mod).startswith("CslibFrontier."):
                    files.add(_module_file(full_mod))
    if not files and decl_name in local_decl_files:
        files.update(local_decl_files[decl_name])
    return files


def _score_gaps_for_standard(
    std: dict,
    std_lib_files: set[str],
    used_assumptions: list[dict],
    raw_assumptions: list[str],
    baselines: dict,
    lib_meta,
    local_decl_files: dict[str, set[str]],
) -> dict:
    """Compute exact baseline-gap matches owned by `std`'s modules or assumptions."""
    if not baselines["available"]:
        return {
            "available": False,
            "reduction_gaps": 0,
            "reduction_via": 0,
            "reduction_exempt": 0,
            "premise_gaps": 0,
            "assumption_gaps": 0,
            "total": 0,
            "items": [],
            "status": "unavailable",
        }

    items: list[dict] = []
    reduction_gaps = 0
    reduction_via = 0
    reduction_exempt = 0
    premise_gaps = 0
    assumption_gaps = 0

    # 1a. Reduction witnesses baseline (`gap` counts as gap; `via_certified_program`/`exempt` tracked separately).
    for name in sorted(baselines["reduction"]):
        rec = baselines["reduction"][name]
        kind = str(rec.get("kind") or "gap")
        mod_file = _normalize_rel(rec.get("module", ""))
        eq_file = _normalize_rel(rec.get("equality_module", ""))
        owned_files: set[str] = set()
        if mod_file:
            owned_files.add(mod_file)
        else:
            owned_files.update(_resolve_decl_file(name, lib_meta, local_decl_files))

        if kind == "via_certified_program":
            via_files = set(owned_files)
            if eq_file:
                via_files.add(eq_file)
            if via_files & std_lib_files:
                reduction_via += 1
            continue
        if kind == "exempt":
            if owned_files & std_lib_files:
                reduction_exempt += 1
            continue

        matched_files = sorted(owned_files & std_lib_files)
        if matched_files:
            reduction_gaps += 1
            items.append({
                "kind": "reduction_gap",
                "name": name,
                "file": matched_files[0],
                "reason": _trim_reason(rec.get("why", "")),
            })

    # 1b. Security premises baseline.
    for name in sorted(baselines["premises"]):
        rec = baselines["premises"][name]
        mod_file = _normalize_rel(rec.get("module", ""))
        owned_files = {mod_file} if mod_file else _resolve_decl_file(name, lib_meta, local_decl_files)
        matched_files = sorted(owned_files & std_lib_files)
        if matched_files:
            premise_gaps += 1
            items.append({
                "kind": "security_premise",
                "name": name,
                "file": matched_files[0],
                "reason": _trim_reason(rec.get("why", "")),
            })

    # 1c. Hardness assumptions baseline (docstrings, locators, headlines).
    std_ass_exact: set[str] = set()
    for ai in std.get("assumptions") or ():
        if 0 <= ai < len(used_assumptions):
            a = used_assumptions[ai]
            if a.get("name"):
                std_ass_exact.add(a["name"])
            if a.get("full"):
                std_ass_exact.add(a["full"])
    # Also include exact raw backticked assumption identifiers from the catalog row
    # when `ctx["assumptions"]` was omitted.
    for tok in raw_assumptions:
        std_ass_exact.add(tok)
        std_ass_exact.add(f"Cslib.Crypto.{tok}")

    std_full_mods = {f"CslibFrontier.{m}" for m in (std.get("modules") or ())}
    std_decl_fulls: set[str] = {
        d[2] for d in (std.get("decls") or ())
        if isinstance(d, list) and len(d) >= 3 and d[1] in std_full_mods and d[2]
    }

    for section in ("docstrings", "locators"):
        sec_map = baselines["hardness"].get(section) or {}
        for name in sorted(sec_map):
            owned_files = _resolve_decl_file(name, lib_meta, local_decl_files)
            matched_files = sorted(owned_files & std_lib_files)
            if name in std_ass_exact or matched_files:
                assumption_gaps += 1
                items.append({
                    "kind": f"assumption_{section}",
                    "name": name,
                    "file": (
                        matched_files[0]
                        if matched_files
                        else "manual/programs-crypto-and-probability/assumptions.md"
                    ),
                    "reason": _trim_reason(sec_map[name]),
                })

    hl_map = baselines["hardness"].get("headlines") or {}
    for name in sorted(hl_map):
        owned_files = _resolve_decl_file(name, lib_meta, local_decl_files)
        matched_files = sorted(owned_files & std_lib_files)
        if matched_files or name in std_decl_fulls:
            assumption_gaps += 1
            file_out = matched_files[0] if matched_files else ""
            if not file_out and owned_files:
                file_out = sorted(owned_files)[0]
            items.append({
                "kind": "assumption_headlines",
                "name": name,
                "file": file_out,
                "reason": _trim_reason(hl_map[name]),
            })

    total = reduction_gaps + premise_gaps + assumption_gaps
    return {
        "available": True,
        "reduction_gaps": reduction_gaps,
        "reduction_via": reduction_via,
        "reduction_exempt": reduction_exempt,
        "premise_gaps": premise_gaps,
        "assumption_gaps": assumption_gaps,
        "total": total,
        "items": items[:MAX_ITEMS_PER_CHECK],
        "status": "clean" if total == 0 else "baselined",
    }


# --------------------------------------------------------------------------------------------
# Check 2: `import all` hygiene


def _strip_comments_fallback(text: str) -> str:
    """Minimal comment/string stripper used only if `select_guide` and `proof_lengths` are absent."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(" " if text[i + 1] != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if text.startswith("--", i):
                nl = text.find("\n", i)
                end = n if nl < 0 else nl
                out.append(" " * (end - i))
                i = end
            elif text.startswith("/-", i):
                depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _scan_import_all_file(
    repo: Path,
    rel: str,
    select_guide_mod,
    proof_lengths_mod,
) -> list[int]:
    """Return 1-based line numbers of real `import all` directives in `rel`."""
    fp = repo / rel
    if not fp.is_file() or fp.is_symlink():
        return []
    try:
        raw = fp.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []

    if select_guide_mod is not None:
        try:
            _, spans = select_guide_mod.parse_header_spans_text(
                raw, resolve_module_paths=False
            )
            return [
                raw.count("\n", 0, start_off) + 1
                for start_off, imp in spans
                if imp.is_all
            ]
        except ValueError:
            pass

    if proof_lengths_mod is not None:
        try:
            _, syntax = proof_lengths_mod.masks(raw)
        except ValueError:
            syntax = _strip_comments_fallback(raw)
    else:
        syntax = _strip_comments_fallback(raw)

    lines: list[int] = []
    for match in _IMPORT_ALL_FALLBACK_RE.finditer(syntax):
        pos = match.start()
        if pos < len(syntax) and syntax[pos] == "\n":
            pos += 1
        lines.append(syntax.count("\n", 0, pos) + 1)
    return lines


def _score_import_all_for_standard(
    std_all_files: list[str],
    existing_files: set[str],
    import_all_cache: dict[str, list[int]],
) -> dict:
    checked = [rel for rel in std_all_files if rel in existing_files]
    if not checked:
        return {
            "files_checked": 0,
            "count": 0,
            "files_total": 0,
            "files": [],
            "status": "na",
        }
    flagged_files: list[dict] = []
    total_hits = 0
    flagged_file_total = 0
    for rel in checked:
        lines = import_all_cache.get(rel) or []
        if lines:
            total_hits += len(lines)
            flagged_file_total += 1
            if len(flagged_files) < MAX_ITEMS_PER_CHECK:
                flagged_files.append({"path": rel, "lines": lines[:MAX_ITEMS_PER_CHECK]})
    return {
        "files_checked": len(checked),
        "count": total_hits,
        "files_total": flagged_file_total,
        "files": flagged_files,
        "status": "clean" if total_hits == 0 else "flagged",
    }


# --------------------------------------------------------------------------------------------
# Check 3: Canonical game spelling


def _scan_game_spelling_files(
    repo: Path,
    crypto_files: list[str],
    cgs,
) -> tuple[bool, dict[str, list]]:
    if cgs is None:
        return False, {}
    out: dict[str, list] = {}
    for rel in crypto_files:
        fp = repo / rel
        if not fp.is_file() or fp.is_symlink():
            continue
        try:
            raw = fp.read_text(encoding="utf-8", errors="replace")
            out[rel] = cgs.scan_text(rel, raw)
        except (OSError, ValueError):
            out[rel] = []
    return True, out


def _score_game_spelling_for_standard(
    std_crypto_files: list[str],
    available: bool,
    gs_cache: dict[str, list],
) -> dict:
    if not available:
        return {
            "available": False,
            "files_checked": 0,
            "active": 0,
            "exempt": 0,
            "by_rule": {},
            "findings": [],
            "status": "unavailable",
        }
    checked = [rel for rel in std_crypto_files if rel in gs_cache]
    if not checked:
        return {
            "available": True,
            "files_checked": 0,
            "active": 0,
            "exempt": 0,
            "by_rule": {},
            "findings": [],
            "status": "na",
        }
    active = []
    exempt_n = 0
    for rel in checked:
        for finding in gs_cache[rel]:
            if finding.exempt:
                exempt_n += 1
            else:
                active.append(finding)
    active.sort(key=lambda f: (f.file, f.line, f.declaration, f.rule))
    by_rule = Counter(f.rule for f in active)
    return {
        "available": True,
        "files_checked": len(checked),
        "active": len(active),
        "exempt": exempt_n,
        "by_rule": dict(sorted(by_rule.items())),
        "findings": [
            {
                "file": f.file,
                "line": f.line,
                "decl": f.declaration,
                "rule": f.rule,
            }
            for f in active[:MAX_ITEMS_PER_CHECK]
        ],
        "status": "clean" if not active else "flagged",
    }


# --------------------------------------------------------------------------------------------
# Check 4: Attack / negative witness coverage


def _audit_negative_witnesses(
    repo: Path,
    crypto_files: list[str],
    linked_tests: list[str],
    cnw,
    cgs,
    shared_graph,
) -> tuple[bool, dict[str, list]]:
    """Audit public security games across `crypto_files` using `check_negative_witnesses.py`."""
    if cnw is None or cgs is None:
        return False, {}

    resolved_root = repo.resolve()
    nw_idx = cnw.WitnessIndex(resolved_root)
    if shared_graph is not None:
        nw_idx._import_graph = shared_graph
    graph = nw_idx._import_graph

    std_games: dict[str, list] = {}
    for rel in crypto_files:
        fp = resolved_root / rel
        if not fp.is_file() or fp.is_symlink():
            continue
        try:
            raw = fp.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if not any(needle in raw for needle in _GAME_TEXT_NEEDLES):
            continue
        mod = nw_idx.load(rel, extract_games=True)
        if mod is not None and mod.games:
            std_games[rel] = mod.games

    if not std_games:
        return True, {}

    sorted_game_files = sorted(std_games)

    # First compute the union of all subsystem siblings reaching ANY game file plus all explicit
    # `-- negative-witness:` file targets; only stub siblings that reach ZERO game files.
    sibs_by_game_file: dict[str, list[str]] = {}
    all_siblings: set[str] = set()
    reaching_siblings: set[str] = set()
    annotated_ref_files: set[str] = set()
    for rel in sorted_game_files:
        sibs = cnw._sibling_files(resolved_root, rel)
        sibs_by_game_file[rel] = sibs
        all_siblings.update(sibs)
        for sib in sibs:
            if graph.imports_reach_module(sib, rel):
                reaching_siblings.add(sib)
        for gm in std_games[rel]:
            if gm.annotation_kind == "ref":
                ref_file, _ = cnw._parse_annotation_target(
                    resolved_root, gm.file, gm.annotation_value
                )
                if ref_file is not None:
                    annotated_ref_files.add(ref_file)

    for sib in sorted((reaching_siblings | annotated_ref_files) - set(nw_idx.modules)):
        nw_idx.load(sib, extract_games=False)
    for sib in sorted(all_siblings - reaching_siblings - annotated_ref_files - set(nw_idx.modules)):
        nw_idx.modules[sib] = cnw.ParsedModule(
            sib, graph.direct_imports(sib), [], {}, [], {}
        )

    # Collect search needles, keeping generic short names (e.g. `game`) tied to their exact
    # defining game files so unlinked tests using receiver dot-notation (`x.game`) are never missed.
    specific_needles: set[str] = set()
    generic_needles: set[str] = set()
    generic_game_files: set[str] = set()
    for rel in sorted_game_files:
        games = std_games[rel]
        local_scope = {rel} | {
            sib for sib in sibs_by_game_file[rel] if graph.imports_reach_module(sib, rel)
        }
        for gm in games:
            if gm.short_name.lower() in _GENERIC_NEEDLE_SHORTS:
                generic_needles.add(gm.short_name)
                generic_game_files.add(rel)
            else:
                specific_needles.add(gm.short_name)
            gnames = set(cnw._dot_suffixes(gm.full_name))
            for srel in local_scope:
                smod = nw_idx.modules.get(srel)
                if smod is None:
                    continue
                for pfull, (_, bidents) in smod.pred_bodies.items():
                    if bidents & gnames:
                        pshort = pfull.rsplit(".", 1)[-1]
                        if pshort.lower() in _GENERIC_NEEDLE_SHORTS:
                            generic_needles.add(pshort)
                            generic_game_files.add(rel)
                        else:
                            specific_needles.add(pshort)
            if gm.annotation_kind == "ref":
                ref_file, ref_decl = cnw._parse_annotation_target(
                    resolved_root, gm.file, gm.annotation_value
                )
                if ref_file is None and ref_decl:
                    rshort = ref_decl.rsplit(".", 1)[-1]
                    if rshort.lower() in _GENERIC_NEEDLE_SHORTS:
                        generic_needles.add(rshort)
                        generic_game_files.add(rel)
                    else:
                        specific_needles.add(rshort)

    specific_re = (
        re.compile(
            r"(?<![\w'!?])(?:"
            + "|".join(re.escape(n) for n in sorted(specific_needles))
            + r")(?![\w'!?])"
        )
        if specific_needles
        else None
    )
    generic_re = (
        re.compile(
            r"(?<![\w'!?])(?:"
            + "|".join(re.escape(n) for n in sorted(generic_needles))
            + r")(?![\w'!?])"
        )
        if generic_needles
        else None
    )
    sorted_generic_files = sorted(generic_game_files)

    def _reaches_any(rel: str, targets: list[str]) -> bool:
        return any(graph.imports_reach_module(rel, target) for target in targets)

    test_dir = resolved_root / cnw.CRYPTO_TESTS_DIR
    if test_dir.is_dir() and (specific_re is not None or generic_re is not None):
        for path in sorted(test_dir.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(resolved_root).as_posix()
            if rel in nw_idx.modules:
                continue
            try:
                raw = path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            if specific_re is not None and specific_re.search(raw):
                if _reaches_any(rel, sorted_game_files):
                    nw_idx.load(rel, extract_games=False)
                continue
            if generic_re is not None and generic_re.search(raw):
                if _reaches_any(rel, sorted_generic_files):
                    nw_idx.load(rel, extract_games=False)

    # Ensure any explicitly linked standard test file (even outside `CslibFrontierTests/Crypto/`)
    # is loaded if it reaches any game module.
    extra_non_crypto_tests: set[str] = set()
    for tf in linked_tests:
        fp = resolved_root / tf
        if not fp.is_file() or fp.is_symlink():
            continue
        if not _reaches_any(tf, sorted_game_files):
            continue
        if tf not in nw_idx.modules:
            nw_idx.load(tf, extract_games=False)
        if not tf.startswith(cnw.CRYPTO_TESTS_DIR + "/"):
            extra_non_crypto_tests.add(tf)

    nw_idx.all_tests_loaded = True

    audits_by_file: dict[str, list] = {}
    for rel in sorted_game_files:
        audits_by_file[rel] = [
            cnw.audit_game(
                resolved_root,
                nw_idx,
                gm,
                extra_scope_files=extra_non_crypto_tests or None,
            )
            for gm in std_games[rel]
        ]
    return True, audits_by_file


def _score_negative_witnesses_for_standard(
    std_crypto_files: list[str],
    available: bool,
    nw_by_file: dict[str, list],
) -> dict:
    if not available:
        return {
            "available": False,
            "games_checked": 0,
            "witnessed": 0,
            "exempt": 0,
            "missing": 0,
            "by_kind": {},
            "missing_games": [],
            "status": "unavailable",
        }
    audits = [a for rel in std_crypto_files for a in nw_by_file.get(rel, ())]
    if not audits:
        return {
            "available": True,
            "games_checked": 0,
            "witnessed": 0,
            "exempt": 0,
            "missing": 0,
            "by_kind": {},
            "missing_games": [],
            "status": "na",
        }
    witnessed = sum(1 for a in audits if a.status == "witnessed")
    exempt = sum(1 for a in audits if a.status == "exempt")
    covered = witnessed + exempt
    missing_list = [a for a in audits if a.status in ("missing", "invalid_ref")]
    missing_list.sort(key=lambda a: (a.game.file, a.game.line, a.game.full_name))
    by_kind = Counter(a.witness_kind for a in audits if a.witness_kind)
    missing_n = len(missing_list)
    if missing_n == 0:
        status = "clean"
    elif covered > 0:
        status = "partial"
    else:
        status = "missing"
    return {
        "available": True,
        "games_checked": len(audits),
        "witnessed": witnessed,
        "exempt": exempt,
        "missing": missing_n,
        "by_kind": dict(sorted(by_kind.items())),
        "missing_games": [
            {
                "file": a.game.file,
                "line": a.game.line,
                "decl": a.game.full_name,
            }
            for a in missing_list[:MAX_ITEMS_PER_CHECK]
        ],
        "status": status,
    }


# --------------------------------------------------------------------------------------------
# Check 5: Single-definition vector correspondence


def _audit_single_def(
    repo: Path,
    csdv,
    shared_graph,
    *,
    extra_lib_files: set[str] | None = None,
) -> tuple[bool, dict[tuple[str, int], object], dict[str, set[str]]]:
    """Run `check_single_def_vectors` across `results/standards-*.md` using `shared_graph`."""
    if csdv is None:
        return False, {}, {}

    resolved_root = repo.resolve()
    standards_files = csdv.discover_standards_files(resolved_root, csdv.DEFAULT_STANDARDS_GLOB)
    sd_index = csdv.RepoIndex(resolved_root)
    if shared_graph is not None:
        sd_index._import_graph = shared_graph

    by_loc: dict[tuple[str, int], object] = {}
    for md_rel in standards_files:
        try:
            text = (resolved_root / md_rel).read_text(encoding="utf-8")
        except OSError:
            continue
        for entry in csdv.parse_standards_text(resolved_root, md_rel, text):
            if entry.schema == "schema_error":
                continue
            audit = csdv.audit_entry(sd_index, entry)
            by_loc[(entry.standards_file, entry.line)] = audit

    # When `lib_meta` is absent and baseline entries require declaration-to-file resolution,
    # also parse any remaining referenced library files (e.g., `sec_cell`-linked modules).
    for rel in sorted(extra_lib_files or ()):
        if rel not in sd_index._file_cache:
            try:
                sd_index.load_file(rel)
            except (OSError, ValueError):
                continue

    local_decl_files: dict[str, set[str]] = {}
    for rel, parsed in sd_index._file_cache.items():
        if not rel.startswith("CslibFrontier/"):
            continue
        for d in parsed.decls:
            if d.full_name:
                local_decl_files.setdefault(d.full_name, set()).add(rel)

    return True, by_loc, local_decl_files


def _score_single_def_for_standard(
    std: dict,
    available: bool,
    sd_by_loc: dict[tuple[str, int], object],
) -> dict:
    if not available:
        return {
            "available": False,
            "status": "unavailable",
            "verified_vectors": 0,
            "verification_modes": [],
            "violations_total": 0,
            "violations": [],
            "spec_constant": "",
        }
    loc = (_normalize_rel(std.get("source_path", "")), int(std.get("line") or 0))
    audit = sd_by_loc.get(loc)
    if audit is None:
        return {
            "available": True,
            "status": "na",
            "verified_vectors": 0,
            "verification_modes": [],
            "violations_total": 0,
            "violations": [],
            "spec_constant": "",
        }
    modes = [
        _VERIFICATION_MODE_LABELS.get(m, m)
        for m in (audit.verification_modes or ())
    ]
    all_violations = list(audit.violations or ())
    return {
        "available": True,
        "status": str(audit.status),
        "verified_vectors": len(audit.verified_vectors or ()),
        "verification_modes": modes,
        "violations_total": len(all_violations),
        "violations": [
            {"code": v.code, "detail": _trim_reason(v.message)}
            for v in all_violations[:MAX_ITEMS_PER_CHECK]
        ],
        "spec_constant": audit.resolved_constant or audit.entry.spec_constant or "",
    }


# --------------------------------------------------------------------------------------------
# Public scorecard assembly


def _summarize_trust(checks: dict[str, dict]) -> dict:
    """Summarize the five per-standard check results into compact pass/flag counters."""
    passed = 0
    applicable = 0
    flagged = 0
    unavailable = 0
    for meta in CHECKS_META:
        st = checks[meta["slug"]]["status"]
        if st in ("na", "skipped"):
            continue
        if st == "unavailable":
            unavailable += 1
            continue
        applicable += 1
        if st in _PASSING_STATUSES:
            passed += 1
        elif st in _FLAGGED_STATUSES:
            flagged += 1
    all_clean = applicable > 0 and flagged == 0 and unavailable == 0
    if flagged > 0:
        overall = "flagged"
    elif all_clean:
        overall = "clean"
    elif unavailable > 0:
        overall = "unavailable"
    else:
        overall = "na"
    return {
        "passed": passed,
        "applicable": applicable,
        "flagged": flagged,
        "unavailable": unavailable,
        "all_clean": all_clean,
        "status": overall,
        **checks,
    }


def _aggregate_summary(entries: list[dict]) -> dict:
    """Aggregate pass/flag/partial/missing/na counts across a list of standard entries."""
    by_check: dict[str, dict[str, int]] = {
        "gaps": {"clean": 0, "baselined": 0, "unavailable": 0, "applicable": 0},
        "import_all": {"clean": 0, "flagged": 0, "na": 0, "applicable": 0},
        "game_spelling": {"clean": 0, "flagged": 0, "na": 0, "unavailable": 0, "applicable": 0},
        "negative_witnesses": {
            "clean": 0, "partial": 0, "missing": 0, "na": 0, "unavailable": 0, "applicable": 0
        },
        "single_def": {
            "ok": 0, "baselined": 0, "failed": 0, "skipped": 0, "na": 0, "unavailable": 0, "applicable": 0
        },
    }
    all_clean = 0
    with_findings = 0
    for e in entries:
        tr = e.get("trust") or {}
        if tr.get("all_clean"):
            all_clean += 1
        if (tr.get("flagged") or 0) > 0:
            with_findings += 1
        for slug, bucket in by_check.items():
            st = (tr.get(slug) or {}).get("status", "na")
            if st in bucket:
                bucket[st] += 1
            if st not in ("na", "skipped", "unavailable"):
                bucket["applicable"] += 1
    return {
        "total": len(entries),
        "all_clean": all_clean,
        "with_findings": with_findings,
        "by_check": by_check,
    }


def build_scorecard(
    repo: Path,
    entries: list[dict],
    *,
    lib_meta=None,
    used_assumptions: list[dict] | None = None,
    raw_assumptions_by_id: dict[str, list[str]] | None = None,
) -> dict:
    """Compute and attach `trust` dicts to `entries` (in place) and return the top-level scorecard."""
    mods = _load_script_modules()
    sg = mods["select_guide"]
    cgs = mods["game_spelling"]
    cnw = mods["negative_witnesses"]
    csdv = mods["single_def"]
    pl = mods["proof_lengths"]

    resolved_root = repo.resolve()
    shared_graph = (
        _make_fast_import_graph(cgs, resolved_root, select_guide_mod=sg)
        if cgs is not None
        else None
    )

    # Deduplicated repository file sets referenced by the catalog entries.
    per_std_lib: list[list[str]] = []
    per_std_all: list[list[str]] = []
    all_lib_files: set[str] = set()
    all_test_files: set[str] = set()
    for e in entries:
        lib_f = sorted({_module_file(m) for m in (e.get("modules") or ())})
        test_f = sorted({_normalize_rel(t) for t in (e.get("tests") or ()) if t})
        per_std_lib.append(lib_f)
        per_std_all.append(sorted(set(lib_f) | set(test_f)))
        all_lib_files.update(lib_f)
        all_test_files.update(test_f)

    existing_files: set[str] = {
        rel for rel in (all_lib_files | all_test_files)
        if (resolved_root / rel).is_file() and not (resolved_root / rel).is_symlink()
    }
    crypto_lib_files = sorted(
        rel for rel in all_lib_files
        if rel in existing_files and rel.startswith("CslibFrontier/Crypto/") and rel.endswith(".lean")
    )
    linked_tests = sorted(rel for rel in all_test_files if rel in existing_files)

    # Run all 5 checks once across the deduplicated scope.
    baselines = _load_baselines(resolved_root)
    import_all_cache = {
        rel: _scan_import_all_file(resolved_root, rel, sg, pl)
        for rel in sorted(existing_files)
    }
    gs_available, gs_cache = _scan_game_spelling_files(resolved_root, crypto_lib_files, cgs)
    extra_lib = (
        (all_lib_files & existing_files)
        if (lib_meta is None and baselines["needs_decl_resolution"])
        else None
    )
    sd_available, sd_by_loc, local_decl_files = _audit_single_def(
        resolved_root, csdv, shared_graph, extra_lib_files=extra_lib
    )
    nw_available, nw_by_file = _audit_negative_witnesses(
        resolved_root, crypto_lib_files, linked_tests, cnw, cgs, shared_graph
    )

    ass_list = used_assumptions or []
    raw_ass_map = raw_assumptions_by_id or {}
    for e, std_lib, std_all in zip(entries, per_std_lib, per_std_all):
        std_lib_set = set(std_lib)
        std_crypto = [
            rel for rel in std_lib
            if rel in existing_files and rel.startswith("CslibFrontier/Crypto/") and rel.endswith(".lean")
        ]
        checks = {
            "gaps": _score_gaps_for_standard(
                e,
                std_lib_set,
                ass_list,
                raw_ass_map.get(e.get("id", ""), []),
                baselines,
                lib_meta,
                local_decl_files,
            ),
            "import_all": _score_import_all_for_standard(
                std_all, existing_files, import_all_cache
            ),
            "game_spelling": _score_game_spelling_for_standard(
                std_crypto, gs_available, gs_cache
            ),
            "negative_witnesses": _score_negative_witnesses_for_standard(
                std_crypto, nw_available, nw_by_file
            ),
            "single_def": _score_single_def_for_standard(e, sd_available, sd_by_loc),
        }
        e["trust"] = _summarize_trust(checks)

    formalized = [e for e in entries if not e.get("foundations_only")]
    return {
        "checks": [dict(c) for c in CHECKS_META],
        "summary": {
            "all": _aggregate_summary(entries),
            "formalized": _aggregate_summary(formalized),
        },
        "repo_baselines": baselines["repo_baselines"],
    }
