# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Extract Live Landmark Blueprints (`ROADMAP.md` + `roadmap/*.md`) and Textbook Errata (`results/*.md`)."""

from __future__ import annotations

import re
from pathlib import Path

import common

_ISSUE_RE = re.compile(r"\[#(\d+)\]\(https://github\.com/cslib-community/cslib-frontier/(?:issues|pull)/\1\)|(?<!\w)#(\d+)\b")
_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
_CODE_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_.₀-₉']*)`")

# Subtrees in `CslibFrontier/` presenting already-landed infrastructure and frontier milestones
# alongside the open roadmap directions (explicitly labeled as landed codebase subtrees, NOT a
# claim that an open roadmap issue is closed!).
LANDMARK_SUBTREES: dict[int, list[str]] = {
    1212: ["CslibFrontier/Crypto/Protocols/OT",
           "CslibFrontier/Crypto/Protocols/MPC",
           "CslibFrontier/Crypto/Computational/GMW"],
    8364: ["CslibFrontier/Computability/PCP"],
    889: ["CslibFrontier/Computability/Circuit/Boolean/ACC0",
          "CslibFrontier/Computability/Complexity/Classes/AlgorithmsToLowerBounds.lean"],
    321: ["CslibFrontier/Computability/Circuit/Arithmetic/Permanent",
          "CslibFrontier/Computability/Circuit/Arithmetic/VNP.lean",
          "CslibFrontier/Computability/Circuit/Arithmetic/Separation"],
    891: ["CslibFrontier/Computability/Circuit/Arithmetic/HittingSet",
          "CslibFrontier/Computability/Complexity/Classes/BPP"],
    892: ["CslibFrontier/Computability/Complexity/Classes/MIP"],
    1213: ["CslibFrontier/Crypto/Computational/LWE",
           "CslibFrontier/Algorithms/LatticeReduction"],
    6105: ["CslibFrontier/Computability/Complexity/Classes/MIPStar"],
    2585: ["CslibFrontier/Crypto/Computational/Homomorphic"],
    798: ["CslibFrontier/Computability/Kolmogorov",
          "CslibFrontier/Computability/MCSP"],
    1124: ["CslibFrontier/Computability/WordRAM",
           "CslibFrontier/Algorithms/WordRAM"],
    4920: ["CslibFrontier/Computability/PropertyTesting"],
}

RECENT_LANDED_SHOWCASE: list[tuple[str, str, list[str], str]] = [
    ("Log-Space Derandomization (Reingold SL = L & Saks–Zhou)",
     "CslibFrontier/Computability/LogSpaceDerandomization",
     ["CslibFrontier/Computability/LogSpaceDerandomization",
      "CslibFrontier/Computability/USTCON"],
     "Zig-zag / powering expander derandomization putting `USTCON ∈ L` (`SL_eq_L`) and `BPL ⊆ DSPACE(log^{3/2} n)`."),
    ("PCP Theorem & Hardness of Approximation",
     "CslibFrontier/Computability/PCP",
     ["CslibFrontier/Computability/PCP"],
     "Dinur gap amplification (`NP_eq_PCP_log`) and approximation-hardness reductions; feeds Håstad MAX-E3SAT (#8364)."),
    ("Algebraic Circuit Separation (VP ⊊ VNP)",
     "CslibFrontier/Computability/Circuit/Arithmetic/Separation",
     ["CslibFrontier/Computability/Circuit/Arithmetic/Separation"],
     "Formalization of `[AnthropicVPVNP2026]` (`VP_ssubset_VNP`, `size_gt_of_charP`; AI-authored paper, not checked by a human mathematician)."),
    ("Fine-Grained k-SAT & #k-SAT Counting",
     "CslibFrontier/Computability/Complexity/FineGrained",
     ["CslibFrontier/Computability/Complexity/FineGrained"],
     "Classical fine-grained hierarchy (PPSZ, PPZ, Schöening, sparsification) and `[OpenAI2026ETH]` native subexponential `#k`-SAT counter (`not_ETH`, not peer reviewed)."),
    ("Fully Homomorphic Encryption & Bootstrapping",
     "CslibFrontier/Crypto/Computational/Homomorphic",
     ["CslibFrontier/Crypto/Computational/Homomorphic"],
     "LWE/GSW homomorphic encryption, key switching, and bootstrapped compact evaluation; active follow-ups in #2585."),
    ("Multiprover Interactive Proofs (MIP & MIP*)",
     "CslibFrontier/Computability/Complexity/Classes/MIP",
     ["CslibFrontier/Computability/Complexity/Classes/MIP",
      "CslibFrontier/Computability/Complexity/Classes/MIPStar"],
     "Classical `MIP = NEXP` (`MIP_eq_NEXP`) and commuting/tensor-product foundations toward `MIP* = RE` (#6105)."),
    ("Post-Quantum Cryptography (ML-KEM, ML-DSA, SLH-DSA, HQC)",
     "CslibFrontier/Crypto/Computational/MLDSA",
     ["CslibFrontier/Crypto/Computational/SIS/MLKEM",
      "CslibFrontier/Crypto/Computational/MLDSA",
      "CslibFrontier/Crypto/Primitives/SLHDSA",
      "CslibFrontier/Crypto/Computational/HQC"],
     "NIST post-quantum primitives, lattice/code/hash assumptions, and standard-model security steps."),
    ("Certified Word RAM & Algorithm Suite",
     "CslibFrontier/Computability/WordRAM",
     ["CslibFrontier/Computability/WordRAM",
      "CslibFrontier/Algorithms/WordRAM",
      "CslibFrontier/DataStructure/WordRAM"],
     "Machine semantics, `DTIME ↔ RAMTIME` bridges, structured compiler, and verified Word-RAM algorithms and data structures."),
]

AREA_SUBTREES: dict[str, list[str]] = {
    "cryptography": ["CslibFrontier/Crypto"],
    "complexity": ["CslibFrontier/Computability/Complexity", "CslibFrontier/Computability/PCP"],
    "circuits": ["CslibFrontier/Computability/Circuit"],
    "pseudorandomness": ["CslibFrontier/Computability/LogSpaceDerandomization",
                         "CslibFrontier/Foundations/Combinatorics"],
    "models": ["CslibFrontier/Computability/Communication", "CslibFrontier/Computability/DecisionTree",
               "CslibFrontier/Computability/QueryComplexity", "CslibFrontier/Computability/PropertyTesting",
               "CslibFrontier/Computability/Distributed", "CslibFrontier/Languages/SQL"],
    "algorithms": ["CslibFrontier/Algorithms"],
    "machines": ["CslibFrontier/Computability/Machines", "CslibFrontier/Computability/WordRAM",
                 "CslibFrontier/DataStructure"],
    "coverage": ["CslibFrontierResults"],
}


def _extract_issues(text: str) -> list[int]:
    out: list[int] = []
    for m in _ISSUE_RE.finditer(text):
        n = int(m.group(1) or m.group(2))
        if n not in out:
            out.append(n)
    return out


def _clean_md(text: str) -> str:
    s = _MD_LINK_RE.sub(r"\1", text)
    s = s.replace("**", "")
    return re.sub(r"\s+", " ", s).strip()


def _subtree_stats(repo: Path, rels: list[str], cache: dict[str, tuple[int, int]]) -> tuple[int, int, list[str]]:
    mods = 0
    thms = 0
    existing: list[str] = []
    for r in rels:
        p = repo / r
        if p.is_file():
            existing.append(r)
            if r not in cache:
                t, _ = common.count_public_decls(p.read_text(encoding="utf-8", errors="replace"))
                cache[r] = (1, t)
            mods += cache[r][0]
            thms += cache[r][1]
        elif p.is_dir():
            existing.append(r)
            if r not in cache:
                fc = 0
                tc = 0
                for lf in p.rglob("*.lean"):
                    fc += 1
                    t, _ = common.count_public_decls(lf.read_text(encoding="utf-8", errors="replace"))
                    tc += t
                cache[r] = (fc, tc)
            mods += cache[r][0]
            thms += cache[r][1]
    return mods, thms, existing


def _parse_area_file(path: Path, rel: str) -> dict:
    text = path.read_text(encoding="utf-8", errors="replace")
    title = path.stem.title()
    section = "General"
    directions: list[dict] = []
    cur: dict | None = None
    for ln, raw in enumerate(text.splitlines(), 1):
        s = raw.strip()
        if s.startswith("# ") and ln <= 5:
            title = s[2:].strip()
            continue
        if s.startswith("## "):
            section = s[3:].strip()
            cur = None
            continue
        bm = re.match(r"^-\s+\*\*([^*]+)\*\*(.*)$", raw)
        if bm:
            dtitle = bm.group(1).strip().rstrip(":")
            rest = bm.group(2).strip().lstrip(":").strip()
            cur = {
                "title": dtitle,
                "section": section,
                "summary": _clean_md(rest),
                "issues": _extract_issues(raw),
                "line": ln,
                "file": rel,
            }
            directions.append(cur)
        elif cur is not None and raw.startswith("  ") and s:
            cur["summary"] = (cur["summary"] + " " + _clean_md(s)).strip()
            for ino in _extract_issues(raw):
                if ino not in cur["issues"]:
                    cur["issues"].append(ino)
        elif not s:
            cur = None
    for d in directions:
        if len(d["summary"]) > 340:
            d["summary"] = d["summary"][:337].rsplit(" ", 1)[0] + "…"
    all_issues = sorted({i for d in directions for i in d["issues"]})
    return {
        "id": path.stem,
        "title": title,
        "file": rel,
        "directionCount": len(directions),
        "issueCount": len(all_issues),
        "directions": directions,
    }


def extract_blueprints(repo: Path) -> dict:
    """Parse `ROADMAP.md` and `roadmap/*.md` cross-referenced with live `CslibFrontier/` subtrees."""
    cache: dict[str, tuple[int, int]] = {}
    rm_path = repo / "ROADMAP.md"
    rm_text = rm_path.read_text(encoding="utf-8", errors="replace") if rm_path.is_file() else ""

    programs: list[dict] = []
    landmarks: list[dict] = []
    optional: list[dict] = []

    sec = ""
    cur_opt: dict | None = None
    for ln, raw in enumerate(rm_text.splitlines(), 1):
        s = raw.strip()
        if s.startswith("## ") or s.startswith("### "):
            sec = s.lstrip("#").strip().lower()
            cur_opt = None
            continue
        if sec == "programs" and s.startswith("|") and not s.startswith("| Program") and not s.startswith("| ---"):
            cols = [c.strip() for c in s.strip("|").split("|")]
            if len(cols) >= 2:
                issues = _extract_issues(cols[1])
                p_name, _, p_desc = cols[0].partition(":")
                sub_rels = [r for i in issues for r in LANDMARK_SUBTREES.get(i, [])]
                mods, thms, existing = _subtree_stats(repo, sub_rels, cache)
                programs.append({
                    "name": _clean_md(p_name),
                    "desc": _clean_md(p_desc),
                    "issues": issues,
                    "line": ln,
                    "subtrees": existing,
                    "modules": mods,
                    "theorems": thms,
                })
        elif sec.startswith("landmark theorems"):
            lm = re.match(r"^(\d+)\.\s+\[([^\]]+)\]\(([^)]+)\)(.*)$", s)
            if lm:
                rank = int(lm.group(1))
                name, target, rest = lm.group(2), lm.group(3), lm.group(4)
                issues = _extract_issues(rest)
                sub_rels = [r for i in issues for r in LANDMARK_SUBTREES.get(i, [])]
                mods, thms, existing = _subtree_stats(repo, sub_rels, cache)
                landmarks.append({
                    "rank": rank,
                    "title": name,
                    "roadmapTarget": target,
                    "issues": issues,
                    "line": ln,
                    "subtrees": existing,
                    "modules": mods,
                    "theorems": thms,
                })
        elif sec.startswith("optional landmark"):
            bm = re.match(r"^-\s+\*\*((?:\\\*|[^*])+)\*\*(.*)$", raw)
            if bm:
                head = bm.group(1).replace(r"\*", "*").strip().rstrip(":")
                title_part, _, scale = head.partition("—")
                rest = bm.group(2).strip().lstrip(":").strip()
                issues = _extract_issues(raw)
                sub_rels = [r for i in issues for r in LANDMARK_SUBTREES.get(i, [])]
                mods, thms, existing = _subtree_stats(repo, sub_rels, cache)
                cur_opt = {
                    "title": title_part.strip(),
                    "scale": scale.strip(),
                    "summary": _clean_md(rest),
                    "issues": issues,
                    "line": ln,
                    "subtrees": existing,
                    "modules": mods,
                    "theorems": thms,
                }
                optional.append(cur_opt)
            elif cur_opt is not None and raw.startswith("  ") and s:
                cur_opt["summary"] = (cur_opt["summary"] + " " + _clean_md(s)).strip()
                for ino in _extract_issues(raw):
                    if ino not in cur_opt["issues"]:
                        cur_opt["issues"].append(ino)

    landed_showcase = []
    for title, prim, rels, desc in RECENT_LANDED_SHOWCASE:
        mods, thms, existing = _subtree_stats(repo, rels, cache)
        if existing:
            landed_showcase.append({
                "title": title,
                "primary": prim,
                "subtrees": existing,
                "modules": mods,
                "theorems": thms,
                "desc": desc,
            })

    areas: list[dict] = []
    roadmap_dir = repo / "roadmap"
    if roadmap_dir.is_dir():
        for md in sorted(roadmap_dir.glob("*.md")):
            rel = str(md.relative_to(repo))
            area = _parse_area_file(md, rel)
            mods, thms, existing = _subtree_stats(repo, AREA_SUBTREES.get(md.stem, []), cache)
            area["subtrees"] = existing
            area["landedModules"] = mods
            area["landedTheorems"] = thms
            areas.append(area)

    # Enrich priority landmarks with the matching scope prose from their `roadmap/*.md` target.
    area_by_file = {a["file"]: a for a in areas}
    for lm in landmarks:
        target_file = lm["roadmapTarget"].split("#", 1)[0]
        area = area_by_file.get(target_file)
        scope = ""
        if area and lm["issues"]:
            for d in area["directions"]:
                if any(i in d["issues"] for i in lm["issues"]):
                    scope = d["summary"]
                    break
        lm["scope"] = scope

    all_issues = {
        *(i for p in programs for i in p["issues"]),
        *(i for l in landmarks for i in l["issues"]),
        *(i for o in optional for i in o["issues"]),
        *(i for a in areas for d in a["directions"] for i in d["issues"]),
    }

    return {
        "landmarks": landmarks,
        "optional": optional,
        "programs": programs,
        "landedShowcase": landed_showcase,
        "areas": areas,
        "stats": {
            "landmarks": len(landmarks),
            "optional": len(optional),
            "programs": len(programs),
            "areas": len(areas),
            "directions": sum(a["directionCount"] for a in areas),
            "distinctIssues": len(all_issues),
        },
    }


# ---- Textbook & draft errata parser (`results/*.md`) --------------------------------------------

_BOLD_LEAD_RE = re.compile(r"^\*\*([^*]+)\*\*\s*(.*)$", re.DOTALL)
_PROSE_S_BULLET = re.compile(
    r"^-\s+\*\*((?:[A-Za-z.]+\s*)?(?:\d+|[A-Z])(?:\s*§[^\s*]+|\.\d+[^\s*]*)(?:\([^)]+\))?)\*\*"
    r"\s*(?:\(([^)]+)\))?:\s*(.+)$"
)
_LEAN_LINK_RE = re.compile(r"\[([^\]]+)\]\(\.\./((?:CslibFrontier|CslibFrontierTests)/[^)#]+\.lean)(?:#[^)]*)?\)")
_CHAPTER_NUM_RE = re.compile(r"(?:^|[\s§])(\d+)(?:[.\s§(]|$)")
_SOURCE_DEFECT_RE = re.compile(
    r"(?:source[\s-]+issue|source[\s-]+corrected|corrected\s+(?:definition|statement|endpoint|formula|bound|range|claim|version))",
    re.IGNORECASE,
)


def _split_table_row(line: str) -> list[str] | None:
    """Split a Markdown pipe row on top-level unescaped `|` (ignoring `|` inside `` `...` `` or `$...$`)."""
    if not (line.startswith("|") and line.endswith("|")):
        return None
    inner = line[1:-1]
    cells: list[str] = []
    buf: list[str] = []
    in_code = False
    in_math = False
    escaped = False
    for ch in inner:
        if escaped:
            buf.append(ch)
            escaped = False
        elif ch == "\\":
            buf.append(ch)
            escaped = True
        elif ch == "`" and not in_math:
            in_code = not in_code
            buf.append(ch)
        elif ch == "$" and not in_code:
            in_math = not in_math
            buf.append(ch)
        elif ch == "|" and not in_code and not in_math:
            cells.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    cells.append("".join(buf).strip())
    if not cells or all(re.fullmatch(r":?-{2,}:?", c) for c in cells):
        return None
    return cells


def _extract_chapter(rid: str) -> int:
    m = _CHAPTER_NUM_RE.search(rid)
    return int(m.group(1)) if m else 0


def _classify_table_header(cells: list[str]) -> str:
    """Identify audit table schema (`main3`, `main4`, `exercise4`, or `skip` for scorecards)."""
    low = [c.lower() for c in cells]
    # Skip summary/scorecard tables (`| Kind | Total | Covered | ...`, `| Chapter | ... |`).
    if any(k in low[0] for k in ("kind", "status", "disposition", "total", "chapter", "area", "summary")):
        return "skip"
    if len(low) >= 2 and "total" in low[1]:
        return "skip"
    if len(low) == 4 and low[2] in ("class", "tier", "category"):
        return "exercise4"
    if len(low) == 4 and any("disposition" in c or "status" in c or "endpoint" in c for c in low[3:]):
        return "main4"
    if len(low) == 3 and any("disposition" in c or "status" in c or "endpoint" in c or "coverage" in c for c in low[2:]):
        return "main3"
    return "unknown"


def _classify_errata_disposition(status: str) -> str | None:
    """Return `'Covered, source corrected'`, `'Source issue'`, or `None` for a bold lead status."""
    st = status.strip().rstrip(".").lower()
    if not _SOURCE_DEFECT_RE.search(st):
        return None
    if "covered" in st and "not covered" not in st:
        return "Covered, source corrected"
    return "Source issue"


def _book_title(stem: str, text: str) -> tuple[str, bool]:
    known = {
        "arora-barak-2007": ("Arora–Barak (2007 draft)", False),
        "arora-barak-2007-exercises": ("Arora–Barak (2007 draft) — Exercises", True),
        "goldreich-2007": ("Goldreich (2007 draft)", False),
        "goldreich-2007-exercises": ("Goldreich (2007 draft) — Exercises", True),
    }
    if stem in known:
        return known[stem]
    for line in text.splitlines()[:10]:
        if line.startswith("# "):
            t = line[2:].strip()
            return t, "exercise" in stem.lower() or "exercise" in t.lower()
    return stem.replace("-", " ").title(), "exercise" in stem.lower()


def _defect_kind(note: str) -> str:
    low = note.lower()
    if "counterexample" in low or "is false" in low or "impossible" in low or "contradict" in low:
        return "False as printed / counterexample"
    if "sign" in low or "typo" in low or "exponent" in low or "constant" in low or "misprint" in low:
        return "Sign, constant or typo"
    if "omits" in low or "missing" in low or "hypothesis" in low or "assumption" in low or "requires" in low:
        return "Missing hypothesis or boundary"
    if "unresolved" in low or "placeholder" in low or "??" in low or "undetermined" in low or "numbering" in low:
        return "Unresolved reference or specification"
    return "Statement / definition defect"


def _extract_row_artifacts(raw_note: str, doc_index: common.DocIndex) -> tuple[list[dict], list[dict], list[int]]:
    lean_files: list[dict] = []
    seen_f: set[str] = set()
    for label, rel in _LEAN_LINK_RE.findall(raw_note):
        if rel not in seen_f:
            seen_f.add(rel)
            is_test = rel.startswith("CslibFrontierTests/")
            lean_files.append({
                "label": label.strip("`"),
                "path": rel,
                "isTest": is_test,
                "apiHref": "" if is_test else common.module_api_href(rel),
            })
    lib_files = [f["path"] for f in lean_files if not f["isTest"]]
    theorems: list[dict] = []
    seen_t: set[str] = set()
    for tok in _CODE_RE.findall(raw_note):
        if tok.endswith(".lean") or ("." not in tok and "_" not in tok):
            continue
        if tok in seen_t:
            continue
        seen_t.add(tok)
        # Do not attach fallback module API links when `doc_index` is loaded, so Mathlib and
        # test-only identifiers are not mislinked to unrelated `CslibFrontier` pages.
        full_d, href = tok, ""
        if doc_index.loaded:
            for lf in lib_files:
                cand_d, cand_h = doc_index.resolve(lf, tok, fallback_to_module=False)
                if cand_h:
                    full_d, href = cand_d, cand_h
                    break
            if not href and not lib_files and "." in tok:
                cand_d, cand_h = doc_index.resolve(None, tok, fallback_to_module=False)
                if cand_h:
                    full_d, href = cand_d, cand_h
        elif lib_files:
            full_d, href = doc_index.resolve(lib_files[0], tok, fallback_to_module=True)
        theorems.append({"name": full_d if (doc_index.loaded and href) else tok, "apiHref": href})
        if len(theorems) >= 6:
            break
    issues = _extract_issues(raw_note)
    return lean_files, theorems, issues


def _clean_errata_note(raw: str) -> str:
    s = _MD_LINK_RE.sub(r"\1", raw)
    s = s.replace(r"\|", "|").replace("**", "")
    s = re.sub(r"\s+", " ", s).strip()
    if len(s) > 720:
        s = s[:717].rsplit(" ", 1)[0] + "…"
    return s


def parse_errata_file(rel: str, stem: str, text: str, doc_index: common.DocIndex) -> tuple[dict, list[dict]]:
    """Parse one `results/*.md` audit file for all `Source issue` and `Covered, source corrected` rows."""
    title, is_exercises = _book_title(stem, text)
    # Extract header tracking issues plus any source-issue ledger references (e.g. #4771, #4781).
    head_lines = text.splitlines()
    intro_end = next((i for i, l in enumerate(head_lines) if l.startswith("## Chapter")), 160)
    tracking_issues = _extract_issues("\n".join(head_lines[:intro_end]))
    for ledger in (4771, 4781):
        if f"#{ledger}" in text and ledger not in tracking_issues:
            tracking_issues.insert(0, ledger)
        elif ledger in tracking_issues:
            tracking_issues.remove(ledger)
            tracking_issues.insert(0, ledger)
    entries_by_id: dict[str, dict] = {}
    in_prose_s = False
    table_mode = "unknown"
    saw_header = False

    for ln, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        if s.startswith("## ") or s.startswith("### "):
            in_prose_s = False
            table_mode = "unknown"
            saw_header = False
        low_s = s.lower()
        if low_s.startswith(("source issues (s):", "source issue (s):")):
            in_prose_s = True
            tail = s.split(":", 1)[1].strip()
            im = re.match(r"^(\d+\.\d+(?:\([^)]+\))?)\s*\((.+)\)\.?$", tail)
            if im:
                rid_clean, note = im.group(1), im.group(2)
                entries_by_id[rid_clean] = {
                    "book": stem, "bookTitle": title, "file": rel, "line": ln,
                    "id": rid_clean, "chapter": _extract_chapter(rid_clean),
                    "itemTitle": f"Exercise {rid_clean}", "pages": "",
                    "disposition": "Source issue", "statusRaw": "S (exercise source issue)",
                    "defectKind": _defect_kind(note), "hasCounterexample": False,
                    "note": _clean_errata_note(note), "files": [], "theorems": [], "issues": [],
                }
            continue

        if s.startswith("|") and s.endswith("|"):
            cells = _split_table_row(s)
            if cells is None:
                # Separator row `|---|---|` right after header row.
                continue
            if not saw_header:
                table_mode = _classify_table_header(cells)
                saw_header = True
                continue
            if table_mode == "skip":
                continue

            # 1. 4-column exercise table (`| Exercise | Page | **S** | Endpoint |`).
            if (table_mode == "exercise4" or (table_mode == "unknown" and len(cells) == 4)) and cells[2] == "**S**":
                rid_clean, pages, note = cells[0].strip(), cells[1].strip(), cells[3]
                if not rid_clean or rid_clean.lower() == "total":
                    continue
                note_low = note.lower()
                corrected = ("covered" in note_low and "not covered" not in note_low)
                cls = "Covered, source corrected" if corrected else "Source issue"
                files, thms, row_issues = _extract_row_artifacts(note, doc_index)
                entries_by_id[rid_clean] = {
                    "book": stem, "bookTitle": title, "file": rel, "line": ln,
                    "id": rid_clean, "chapter": _extract_chapter(rid_clean),
                    "itemTitle": f"Exercise {rid_clean}", "pages": pages,
                    "disposition": cls, "statusRaw": "S (exercise source issue)",
                    "defectKind": _defect_kind(note),
                    "hasCounterexample": any(f["isTest"] for f in files) or "counterexample" in note_low,
                    "note": _clean_errata_note(note),
                    "files": files, "theorems": thms, "issues": row_issues,
                }
                continue

            # 2. Main audit row: 3-column `| Item | Page | Disposition |` or
            #    4-column `| Item | Kind | Page | Disposition |`.
            item_cell = kind_cell = pages = disp_cell = ""
            if len(cells) == 3 and table_mode in ("main3", "unknown"):
                item_cell, pages, disp_cell = cells
            elif len(cells) == 4 and table_mode in ("main4", "unknown"):
                item_cell, kind_cell, pages, disp_cell = cells
            if disp_cell:
                bm = _BOLD_LEAD_RE.match(disp_cell)
                if bm:
                    status, rest = bm.group(1), bm.group(2)
                    cls = _classify_errata_disposition(status)
                    if cls is not None:
                        rid_part, _, ititle = item_cell.partition(",")
                        rid_clean = rid_part.strip()
                        if not rid_clean or rid_clean.lower() in ("total", "overall", "all"):
                            continue
                        label = ititle.strip() or (f"{kind_cell.strip()} {rid_clean}".strip() if kind_cell.strip() else rid_clean)
                        full_note = rest if rest.strip() else status
                        files, thms, row_issues = _extract_row_artifacts(full_note, doc_index)
                        entries_by_id[rid_clean] = {
                            "book": stem, "bookTitle": title, "file": rel, "line": ln,
                            "id": rid_clean, "chapter": _extract_chapter(rid_clean),
                            "itemTitle": label, "pages": pages.strip().strip("`"),
                            "disposition": cls, "statusRaw": status.strip().rstrip("."),
                            "defectKind": _defect_kind(status + " " + rest),
                            "hasCounterexample": any(f["isTest"] for f in files) or "counterexample" in full_note.lower(),
                            "note": _clean_errata_note(full_note),
                            "files": files, "theorems": thms, "issues": row_issues,
                        }
            continue
        else:
            saw_header = False
            table_mode = "unknown"

        # 3. Prose `Source issues (S):` bullet list in exercise audits.
        if in_prose_s:
            if s.startswith("- **"):
                pm = _PROSE_S_BULLET.match(s)
                if pm:
                    rid_clean, pages, note = pm.group(1).strip(), (pm.group(2) or "").strip(), pm.group(3)
                    pages = pages.removeprefix("printed ").strip()
                    ch = _extract_chapter(rid_clean)
                    note_low = note.lower()
                    corrected = ("**covered" in note_low or "corrected endpoint, covered" in note_low
                                 or "covered by" in note_low)
                    cls = "Covered, source corrected" if corrected else "Source issue"
                    files, thms, row_issues = _extract_row_artifacts(note, doc_index)
                    has_counterex = any(f["isTest"] for f in files) or "counterexample" in note_low
                    entries_by_id[rid_clean] = {
                        "book": stem,
                        "bookTitle": title,
                        "file": rel,
                        "line": ln,
                        "id": rid_clean,
                        "chapter": ch,
                        "itemTitle": f"Exercise {rid_clean}",
                        "pages": pages,
                        "disposition": cls,
                        "statusRaw": "S (exercise source issue)",
                        "defectKind": _defect_kind(note),
                        "hasCounterexample": has_counterex,
                        "note": _clean_errata_note(note),
                        "files": files,
                        "theorems": thms,
                        "issues": row_issues,
                    }
            elif s and not raw_is_continuation(line):
                in_prose_s = False

    rows = list(entries_by_id.values())
    book_meta = {
        "id": stem,
        "title": title,
        "file": rel,
        "isExercises": is_exercises,
        "trackingIssues": tracking_issues[:4],
        "count": len(rows),
        "corrected": sum(1 for r in rows if r["disposition"] == "Covered, source corrected"),
        "sourceIssue": sum(1 for r in rows if r["disposition"] == "Source issue"),
    }
    return book_meta, rows


def raw_is_continuation(line: str) -> bool:
    return line.startswith("  ")


def extract_errata(repo: Path, doc_index: common.DocIndex) -> dict:
    """Scan every `results/*.md` audit file (excluding `README.md`) for source defects caught in Lean."""
    results_dir = repo / "results"
    books: list[dict] = []
    entries: list[dict] = []
    if results_dir.is_dir():
        for md in sorted(results_dir.glob("*.md")):
            if md.name.lower() == "readme.md":
                continue
            rel = str(md.relative_to(repo))
            txt = md.read_text(encoding="utf-8", errors="replace")
            bmeta, rows = parse_errata_file(rel, md.stem, txt, doc_index)
            if rows:
                books.append(bmeta)
                entries.extend(rows)

    kind_counts: dict[str, int] = {}
    for e in entries:
        kind_counts[e["defectKind"]] = kind_counts.get(e["defectKind"], 0) + 1

    return {
        "books": books,
        "entries": entries,
        "defectKinds": [{"kind": k, "count": v} for k, v in sorted(kind_counts.items(), key=lambda x: -x[1])],
        "stats": {
            "total": len(entries),
            "books": len(books),
            "corrected": sum(1 for e in entries if e["disposition"] == "Covered, source corrected"),
            "sourceIssue": sum(1 for e in entries if e["disposition"] == "Source issue"),
            "counterexamples": sum(1 for e in entries if e["hasCounterexample"]),
            "withLeanLinks": sum(1 for e in entries if e["files"] or e["theorems"]),
        },
    }
