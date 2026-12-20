# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Source-pinned cryptographic standards catalogs under `results/standards-*.md`.

Parses the curated IETF/IRTF-CFRG, NIST, and C2SP Markdown tables in `results/` and enriches each
standard with verified `CslibFrontier/` module/declaration metadata (`repo_meta.LibraryIndex`),
matched `manual/programs-crypto-and-probability/assumptions.md` rows, and cross-linked
`CslibFrontierResults` entries so `viz/standards.html` stays automatically in sync with `results/`.
"""

from __future__ import annotations

from collections import Counter, defaultdict
import dataclasses
from pathlib import Path
import re
import sys

_TOOLS_DIR = str(Path(__file__).resolve().parent.parent)
if _TOOLS_DIR not in sys.path:
    sys.path.append(_TOOLS_DIR)

from _md_links import iter_md_links, strip_md_links  # noqa: E402
import crypto_trust  # noqa: E402
import editions  # noqa: E402


@dataclasses.dataclass(frozen=True)
class StandardCatalog:
    key: str
    label: str
    short_label: str
    path: str
    description: str


CATALOGS: tuple[StandardCatalog, ...] = (
    StandardCatalog(
        key="ietf-cfrg",
        label="IETF / IRTF-CFRG",
        short_label="IETF / CFRG",
        path="results/standards-ietf-cfrg.md",
        description="IETF RFCs and IRTF Crypto Forum Research Group drafts (OPRF/VOPRF/POPRF, FROST, CPace, PQ-PAKE, VRF, BBS/BBS+, BLS, DH-KEM, HMAC, PKCS #1, VOLE-ACT).",
    ),
    StandardCatalog(
        key="nist",
        label="NIST",
        short_label="NIST",
        path="results/standards-nist.md",
        description="NIST FIPS standards, SP 800 recommendations, and NIST PQC Round 4 / Additional Digital Signatures (ML-KEM, ML-DSA, SLH-DSA, FN-DSA/Falcon, SHA-3, SHA-2, HMAC, AES, GCM/GHASH, CMAC, CTR_DRBG, HQC, FAEST, UOV).",
    ),
    StandardCatalog(
        key="c2sp",
        label="C2SP",
        short_label="C2SP",
        path="results/standards-c2sp.md",
        description="Community Cryptography Specification Project specs mapped honestly to verified foundations on main and open spec layers (tlog-tiles/checkpoint, X-Wing, age, CCTV).",
    ),
)

CATALOGS_BY_KEY: dict[str, StandardCatalog] = {c.key: c for c in CATALOGS}

# Canonical assurance badges: (slug, label, icon, css_class, description)
BADGES: tuple[tuple[str, str, str, str, str], ...] = (
    (
        "test-vectors",
        "Test Vectors",
        "✓",
        "tb-good",
        "Official spec, NIST ACVP, RFC, or Round-3 KAT test vectors checked in CslibFrontierTests/ or the Lean kernel.",
    ),
    (
        "security-proof",
        "Security Proof",
        "◈",
        "tb-info",
        "Formalized security game and reduction, soundness, unforgeability, or indistinguishability theorem.",
    ),
    (
        "asymptotic-ppt",
        "Asymptotic PPT",
        "⚡",
        "tb-agent",
        "Uniform strict polynomial-time (IsPPT / IsOraclePPT / ComputableInPolyTime) asymptotic theorem with certified reductions.",
    ),
    (
        "uc",
        "UC",
        "⊞",
        "tb-agent",
        "Universal Composability ideal functionality, simulator, or realization in CslibFrontier/Crypto/Protocols/UC/.",
    ),
    (
        "qrom",
        "QROM",
        "⚛",
        "tb-info",
        "Quantum random-oracle model or coherent-query security theorem.",
    ),
    (
        "spec-wire",
        "Spec & Wire",
        "§",
        "tb-model",
        "Byte-level wire framing, encodings, or spec-exact executable algorithms.",
    ),
    (
        "concrete-witnesses",
        "Concrete Witnesses",
        "◇",
        "tb-muted",
        "Checked concrete non-vacuity, boundary, or toy-fixture witnesses in CslibFrontierTests/.",
    ),
    (
        "foundations-only",
        "Foundations only",
        "○",
        "tb-warn",
        "Verified component primitives on main only; no standalone specification wire-format or protocol module yet.",
    ),
)

_BADGE_BY_LOWER: dict[str, str] = {
    label.lower(): label for _, label, _, _, _ in BADGES
}
_BADGE_BY_LOWER.update({slug: label for slug, label, _, _, _ in BADGES})
_BADGE_ORDER: dict[str, int] = {label: i for i, (_, label, _, _, _) in enumerate(BADGES)}

_CODE_SPAN_RE = re.compile(r"`([^`]+)`")
_BOLD_RE = re.compile(r"\*\*([^*]+)\*\*")
_URL_RE = re.compile(r"https?://[^\s,)>\]]+")
_SLUG_RE = re.compile(r"[^a-z0-9]+")
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
_REVIEW_STEP_RE = re.compile(r"^\s*(\d+)\.\s+\*\*([^*]+?)(?::)?\*\*\s*:?\s*(.+)$")


def _md_cells(line: str) -> list[str]:
    """Split a Markdown table row into stripped cell strings, ignoring `|` inside backticks."""
    out: list[str] = []
    cur: list[str] = []
    in_code = False
    escaped = False
    for ch in line.strip().removeprefix("|").removesuffix("|"):
        if escaped:
            cur.append(ch)
            escaped = False
            continue
        if ch == "\\" and not in_code:
            escaped = True
            continue
        if ch == "`":
            in_code = not in_code
        if ch == "|" and not in_code:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    out.append("".join(cur).strip())
    return out


def _clean_text(raw: str) -> str:
    """Strip Markdown links, backticks, emphasis, and bare URLs into clean readable prose."""
    s = strip_md_links(raw, allow_ws=False)
    s = _URL_RE.sub("", s)
    s = s.replace("`", "").replace("**", "").replace("*", "")
    s = re.sub(r"\(\s*[;,\s]*\)", "", s)
    s = re.sub(r";\s*\)", ")", s)
    s = re.sub(r",\s*\)", ")", s)
    s = re.sub(r"\(\s*;\s*", "(", s)
    return re.sub(r"\s+", " ", s).strip(" ,;·")


def _normalize_repo_rel(target: str) -> str:
    """Normalize a relative path from `results/standards-*.md` to a repo-relative path."""
    path_only = target.split("#", 1)[0].strip()
    while path_only.startswith("../"):
        path_only = path_only[3:]
    if path_only.startswith("./"):
        path_only = path_only[2:]
    return path_only


def _extract_repo_paths(cell: str, prefix: str) -> list[str]:
    """Extract deduplicated repo-relative paths starting with `prefix` from Markdown links."""
    seen: set[str] = set()
    out: list[str] = []
    for _, _, _, target in iter_md_links(cell, allow_ws=False):
        if target.startswith(("http://", "https://", "#")):
            continue
        rel = _normalize_repo_rel(target)
        if rel.startswith(prefix) and rel not in seen:
            seen.add(rel)
            out.append(rel)
    return out


def _module_from_path(rel_path: str) -> str:
    """Convert `CslibFrontier/Foo/Bar.lean` to short module name `Foo.Bar`."""
    if rel_path.endswith(".lean"):
        rel_path = rel_path[:-5]
    full = rel_path.replace("/", ".")
    return full.removeprefix("CslibFrontier.")


def _slugify(body_key: str, spec_id: str, seen: set[str]) -> str:
    spec_slug = _SLUG_RE.sub("-", spec_id.lower()).strip("-")
    if spec_slug == body_key or spec_slug.startswith(f"{body_key}-"):
        base = spec_slug
    elif spec_slug:
        base = _SLUG_RE.sub("-", f"{body_key}-{spec_slug}".lower()).strip("-")
    else:
        base = f"{body_key}-standard"
    cand = base
    n = 2
    while cand in seen:
        cand = f"{base}-{n}"
        n += 1
    seen.add(cand)
    return cand


def _parse_badges(cell: str) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()
    for part in cell.split(","):
        tok = _clean_text(part).strip()
        if not tok:
            continue
        canon = _BADGE_BY_LOWER.get(tok.lower(), tok)
        if canon not in seen:
            seen.add(canon)
            out.append(canon)
    out.sort(key=lambda b: (_BADGE_ORDER.get(b, 99), b))
    return out


def _extract_paired_decls(mod_cell: str) -> list[tuple[str, str]]:
    """Extract `(decl_ident, paired_full_module)` pairs from a modules-and-declarations cell.

    Preserves the pairing between each `[File.lean](../CslibFrontier/...)` link and the
    backticked Lean identifiers listed immediately after it (before the next link).
    """
    links: list[tuple[int, int, str]] = []
    for start, end, _, target in iter_md_links(mod_cell, allow_ws=False):
        if target.startswith(("http://", "https://", "#")):
            continue
        rel = _normalize_repo_rel(target)
        if rel.startswith("CslibFrontier/"):
            links.append((start, end, f"CslibFrontier.{_module_from_path(rel)}"))

    segments: list[tuple[int, int, str]] = []
    if not links:
        segments.append((0, len(mod_cell), ""))
    else:
        if links[0][0] > 0:
            segments.append((0, links[0][0], ""))
        for i, (_, end, full_mod) in enumerate(links):
            nxt = links[i + 1][0] if i + 1 < len(links) else len(mod_cell)
            segments.append((end, nxt, full_mod))

    out: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for seg_start, seg_end, paired_mod in segments:
        for cm in _CODE_SPAN_RE.finditer(mod_cell, seg_start, seg_end):
            ident = cm.group(1).strip()
            if _IDENT_RE.match(ident) and (ident, paired_mod) not in seen:
                seen.add((ident, paired_mod))
                out.append((ident, paired_mod))
    return out


def _resolve_decl_for_standard(
    lib_meta,
    ident: str,
    paired_mod: str,
    hint_full_mods: list[str],
) -> tuple[str, str, int] | None:
    """Resolve `ident`, preferring `tail_map` matches in `paired_mod`, then `hint_full_mods`.

    Checks `tail_map` inside the paired module and row hint modules before falling back to
    global `decl_map`, preventing short names like `State` or `sbox` from binding to unrelated
    root-namespace or sibling-module declarations.
    """
    tail = ident.rsplit(".", 1)[-1]
    suffix = "." + ident
    cands = lib_meta.tail_map.get(tail, ())
    matching = list(dict.fromkeys(
        (m, fn) for m, fn in cands if fn == ident or fn.endswith(suffix)
    ))

    def _line_for(mod: str, full_name: str) -> int:
        dm = lib_meta.decl_map.get(full_name)
        return dm[2] if dm is not None and dm[0] == mod else 0

    if paired_mod:
        in_paired = [(m, fn) for m, fn in matching if m == paired_mod]
        if in_paired:
            in_paired.sort(key=lambda pair: (pair[1].count("."), pair[1]))
            m, fn = in_paired[0]
            return m, fn, _line_for(m, fn)
    if hint_full_mods:
        hint_order = {m: i for i, m in enumerate(hint_full_mods)}
        in_hint = [(m, fn) for m, fn in matching if m in hint_order]
        if in_hint:
            in_hint.sort(key=lambda pair: (hint_order[pair[0]], pair[1].count("."), pair[1]))
            m, fn = in_hint[0]
            return m, fn, _line_for(m, fn)
    return lib_meta.resolve_decl(ident, hint_modules=hint_full_mods, require_unique=True)


def _parse_callout_note(text: str) -> str:
    """Extract the first GitHub-style `> [!NOTE]` callout paragraph from a catalog document."""
    lines = text.splitlines()
    for i, raw in enumerate(lines):
        if raw.strip().lower().startswith("> [!note]"):
            parts: list[str] = []
            for follow in lines[i + 1:]:
                s = follow.strip()
                if not s.startswith(">"):
                    break
                content = s[1:].strip()
                if content:
                    parts.append(content)
            if parts:
                return _clean_text(" ".join(parts))
    return ""


def available_catalogs(repo: Path) -> list[StandardCatalog]:
    """Catalogs whose Markdown file exists under `repo`."""
    return [c for c in CATALOGS if (repo / c.path).is_file()]


def parse_catalog(
    text: str,
    *,
    body_key: str,
    body_label: str,
    source_path: str,
    seen_ids: set[str] | None = None,
) -> tuple[list[dict], list[dict]]:
    """Parse one `results/standards-*.md` document into `(entries, review_guide_steps)`."""
    used_ids = seen_ids if seen_ids is not None else set()
    entries: list[dict] = []
    guide: list[dict] = []
    in_table = False
    in_guide = False

    for line_no, raw in enumerate(text.splitlines(), 1):
        stripped = raw.strip()
        if stripped.startswith("## "):
            heading = stripped[3:].strip().lower()
            in_table = False
            in_guide = "review guide" in heading
            continue

        if in_guide:
            gm = _REVIEW_STEP_RE.match(stripped)
            if gm:
                guide.append({
                    "step": int(gm.group(1)),
                    "title": gm.group(2).strip(),
                    "detail": _clean_text(gm.group(3)),
                })
            continue

        if not stripped.startswith("|"):
            in_table = False
            continue
        cols = _md_cells(stripped)
        if len(cols) < 7:
            continue
        if cols[0].lower().startswith("standard") and "primitive" in cols[1].lower():
            in_table = True
            continue
        if not in_table or set(cols[0]) <= {"-", ":", " "}:
            continue

        spec_cell, prim_cell, mod_cell, test_cell, sec_cell, ass_cell, badge_cell = cols[:7]
        spec_urls = list(dict.fromkeys(u.rstrip(".;:") for u in _URL_RE.findall(spec_cell)))
        bm = _BOLD_RE.search(spec_cell)
        spec_id = _clean_text(bm.group(1)) if bm else _clean_text(spec_cell).split("—", 1)[0].strip()
        title = _clean_text(spec_cell)

        prim_clean = _clean_text(prim_cell)
        if "·" in prim_clean:
            primitive, coverage = [p.strip() for p in prim_clean.split("·", 1)]
        else:
            primitive, coverage = prim_clean, ""

        lib_paths = _extract_repo_paths(mod_cell, "CslibFrontier/")
        for extra_p in _extract_repo_paths(sec_cell, "CslibFrontier/"):
            if extra_p not in lib_paths:
                lib_paths.append(extra_p)
        modules = [_module_from_path(p) for p in lib_paths]

        raw_decls = _extract_paired_decls(mod_cell)

        test_paths = _extract_repo_paths(test_cell, "CslibFrontierTests/")
        tests_note = _clean_text(test_cell)
        security_text = _clean_text(sec_cell)
        assumptions_text = _clean_text(ass_cell)
        raw_assumptions = [
            cm.group(1).strip()
            for cm in _CODE_SPAN_RE.finditer(ass_cell)
            if _IDENT_RE.match(cm.group(1).strip())
        ]
        cited_result_slugs = [
            cm.group(1).strip()
            for cm in _CODE_SPAN_RE.finditer(sec_cell)
            if "-" in cm.group(1).strip() and cm.group(1).strip().islower()
        ]
        badges = _parse_badges(badge_cell)

        entries.append({
            "id": _slugify(body_key, spec_id, used_ids),
            "body": body_key,
            "body_label": body_label,
            "spec_id": spec_id,
            "title": title,
            "spec_urls": spec_urls,
            "primitive": primitive,
            "coverage": coverage,
            "modules": modules,
            "raw_decls": raw_decls,
            "tests": test_paths,
            "tests_note": tests_note,
            "security": security_text,
            "assumptions_text": assumptions_text,
            "raw_assumptions": raw_assumptions,
            "cited_result_slugs": cited_result_slugs,
            "badges": badges,
            "source_path": source_path,
            "line": line_no,
        })

    return entries, guide


def _strip_assumption(a: dict) -> dict:
    return {k: v for k, v in a.items() if not k.startswith("_")}


def build_payload(
    repo: Path,
    results_payload: dict | None = None,
    ctx: dict | None = None,
) -> dict:
    """Build the JSON payload embedded in `viz/standards.html`."""
    lib_meta = (ctx or {}).get("lib")
    all_assumptions: list[dict] = (ctx or {}).get("assumptions") or []

    # Index assumptions by short name, full name, and unique suffix.
    ass_by_name: dict[str, dict] = {}
    ass_by_tail: dict[str, list[dict]] = defaultdict(list)
    for a in all_assumptions:
        ass_by_name[a["name"]] = a
        ass_by_name[a["full"]] = a
        ass_by_tail[a["name"].rsplit(".", 1)[-1]].append(a)

    # Index registered results by short module, by full theorem name, and by ID.
    res_by_id: dict[str, dict] = {}
    res_by_mod: dict[str, list[dict]] = defaultdict(list)
    res_by_thm: dict[str, list[dict]] = defaultdict(list)
    for r in (results_payload or {}).get("results") or []:
        rid = r.get("id")
        if not rid:
            continue
        res_by_id[rid] = r
        mod = (r.get("module") or "").removeprefix("CslibFrontier.")
        if mod:
            res_by_mod[mod].append(r)
        for pair in r.get("theorems") or []:
            if isinstance(pair, list) and pair:
                tname = str(pair[0])
                if tname and r not in res_by_thm[tname]:
                    res_by_thm[tname].append(r)
                if len(pair) >= 2 and pair[1]:
                    tm = str(pair[1]).removeprefix("CslibFrontier.")
                    if tm and r not in res_by_mod[tm]:
                        res_by_mod[tm].append(r)

    used_assumptions: list[dict] = []
    used_ass_idx: dict[str, int] = {}

    def _register_ass(a: dict) -> int:
        key = a["name"]
        if key not in used_ass_idx:
            used_ass_idx[key] = len(used_assumptions)
            used_assumptions.append(_strip_assumption(a))
        return used_ass_idx[key]

    seen_ids: set[str] = set()
    all_entries: list[dict] = []
    raw_assumptions_by_id: dict[str, list[str]] = {}
    bodies_meta: list[dict] = []
    review_guides: dict[str, list[dict]] = {}
    ce_index = editions.cached_counterexamples(repo, lib_meta, ctx)
    all_playgrounds = editions.cached_playgrounds(repo, ctx)
    sig_pairs: set[tuple[str, str]] = set()
    referenced_short_mods: set[str] = set()

    for cat in available_catalogs(repo):
        text = (repo / cat.path).read_text(encoding="utf-8", errors="replace")
        raw_entries, guide = parse_catalog(
            text,
            body_key=cat.key,
            body_label=cat.label,
            source_path=cat.path,
            seen_ids=seen_ids,
        )
        if guide:
            review_guides[cat.key] = guide
        note = _parse_callout_note(text)
        n_foundations = sum(1 for e in raw_entries if "Foundations only" in e["badges"])
        bodies_meta.append({
            "key": cat.key,
            "label": cat.label,
            "short_label": cat.short_label,
            "path": cat.path,
            "description": cat.description,
            "note": note,
            "count": len(raw_entries),
            "formalized": len(raw_entries) - n_foundations,
            "foundations_only": n_foundations,
        })
        for e in raw_entries:
            hint_full_mods = [f"CslibFrontier.{m}" for m in e["modules"]]
            resolved_decls: list[list] = []
            for d, paired_mod in e["raw_decls"]:
                full_mod = ""
                full_name = d
                line = 0
                if lib_meta is not None:
                    hit = _resolve_decl_for_standard(lib_meta, d, paired_mod, hint_full_mods)
                    if hit is not None:
                        full_mod, full_name, line = hit
                        sig_pairs.add((full_mod, full_name))
                resolved_decls.append([d, full_mod, full_name, line])
            referenced_short_mods.update(e["modules"])
            for _, full_mod, _, _ in resolved_decls:
                if full_mod.startswith("CslibFrontier."):
                    referenced_short_mods.add(full_mod.removeprefix("CslibFrontier."))

            # Match explicit assumptions against `assumptions.md`.
            ass_ids: list[int] = []
            for tok in e["raw_assumptions"]:
                hit_a = ass_by_name.get(tok) or ass_by_name.get(f"Cslib.Crypto.{tok}")
                if hit_a is None:
                    tail_hits = ass_by_tail.get(tok.rsplit(".", 1)[-1], [])
                    if len(tail_hits) == 1:
                        hit_a = tail_hits[0]
                if hit_a is not None:
                    ai = _register_ass(hit_a)
                    if ai not in ass_ids:
                        ass_ids.append(ai)

            # Cross-link registered results matching this standard's modules or explicit slug mentions.
            linked_res: list[list[str]] = []
            seen_rids: set[str] = set()
            for slug in e["cited_result_slugs"]:
                r = res_by_id.get(slug)
                if r and slug not in seen_rids:
                    seen_rids.add(slug)
                    linked_res.append([slug, r.get("title", slug)])
            for m in e["modules"]:
                for r in res_by_mod.get(m, ()):
                    rid = r["id"]
                    if rid not in seen_rids:
                        seen_rids.add(rid)
                        linked_res.append([rid, r.get("title", rid)])
            for _, _, full_name, _ in resolved_decls:
                for r in res_by_thm.get(full_name, ()):
                    rid = r["id"]
                    if rid not in seen_rids:
                        seen_rids.add(rid)
                        linked_res.append([rid, r.get("title", rid)])

            decl_names = [full_name for _, _, full_name, _ in resolved_decls]
            std_short_mods = list(dict.fromkeys([
                *e["modules"],
                *(
                    fm.removeprefix("CslibFrontier.")
                    for _, fm, _, _ in resolved_decls
                    if fm.startswith("CslibFrontier.")
                ),
            ]))
            counterexamples = editions.counterexamples_for_modules(
                ce_index, std_short_mods, exclude_names=decl_names,
            )

            raw_assumptions_by_id[e["id"]] = e["raw_assumptions"]
            all_entries.append({
                "id": e["id"],
                "body": e["body"],
                "body_label": e["body_label"],
                "spec_id": e["spec_id"],
                "title": e["title"],
                "spec_urls": e["spec_urls"],
                "primitive": e["primitive"],
                "coverage": e["coverage"],
                "modules": e["modules"],
                "decls": resolved_decls,
                "counterexamples": counterexamples,
                "tests": e["tests"],
                "tests_note": e["tests_note"],
                "security": e["security"],
                "assumptions_text": e["assumptions_text"],
                "assumptions": ass_ids,
                "badges": e["badges"],
                "foundations_only": "Foundations only" in e["badges"],
                "results": linked_res,
                "source_path": e["source_path"],
                "line": e["line"],
            })

    scorecard = crypto_trust.build_scorecard(
        repo,
        all_entries,
        lib_meta=lib_meta,
        used_assumptions=used_assumptions,
        raw_assumptions_by_id=raw_assumptions_by_id,
    )
    formalized_entries = [e for e in all_entries if not e["foundations_only"]]
    foundations_entries = [e for e in all_entries if e["foundations_only"]]
    by_body = Counter(e["body"] for e in all_entries)
    by_badge = Counter(b for e in all_entries for b in e["badges"])
    formalized_by_badge = Counter(b for e in formalized_entries for b in e["badges"])
    decl_sigs = editions.extract_decl_sigs(
        repo, lib_meta, sig_pairs, max_sig_chars=1100, include_doc=True,
    )
    playgrounds = {
        m: all_playgrounds[m]
        for m in sorted(referenced_short_mods)
        if m in all_playgrounds
    }
    default_guide = next(iter(review_guides.values()), [])
    return {
        "schema_version": 1,
        "bodies": bodies_meta,
        "badges": [list(b) for b in BADGES],
        "counts": {
            "total": len(all_entries),
            "formalized": len(formalized_entries),
            "foundations_only": len(foundations_entries),
            "by_body": dict(by_body),
            "by_badge": dict(by_badge),
            "formalized_by_badge": dict(formalized_by_badge),
        },
        "scorecard": scorecard,
        "assumptions": used_assumptions,
        "decl_sigs": decl_sigs,
        "playgrounds": playgrounds,
        "standards": all_entries,
        "review_guide": default_guide,
        "review_guides": review_guides,
    }
