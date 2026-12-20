#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the Formal Complexity-Barrier Dashboard (`viz/barriers.html`).

Usage:
  python3 tools/viz/barriers_data.py --out DIR [--repo DIR] [--repo-url URL]

Indexes formalized Relativization, Natural Proofs, Algebrization, and Circuit / Locality /
Proof-Complexity barriers directly from `CslibFrontierResults/` and `CslibFrontier/` using
Python 3.11+ standard library only (reusing `tools/viz/history.py`, `tools/viz/repo_meta.py`,
and `scripts/results_registry.py`).

Emits `<out>/barriers.html` with CSP/XSS-safe embedded JSON alongside `barriers.js`,
`barriers.css`, `viz.css`, and `viz.js`.
"""

from __future__ import annotations

import argparse
from collections import Counter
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

ASSETS = HERE / "site"
DEFAULT_REPO_URL = "https://github.com/cslib-community/cslib-frontier"
SITE_AREAS = [*h.AREAS, h.OTHER]
DATA_PLACEHOLDER = "<!-- CSLIB_BARRIERS_DATA -->"
_SIG_MAX_CHARS = 480
_SCOPE_MAX_CHARS = 360

PILLARS: tuple[dict[str, str], ...] = (
    {
        "key": "relativization",
        "label": "Relativization",
        "short": "Relativization",
        "accent": "--s1",
        "description": (
            "Oracle separations, collapses, and random-oracle bounds showing that black-box "
            "relativizing simulations cannot resolve major classical or quantum class separations."
        ),
    },
    {
        "key": "natural_proofs",
        "label": "Natural Proofs",
        "short": "Natural Proofs",
        "accent": "--s2",
        "description": (
            "Razborov–Rudich natural-proof obstructions (Boolean and algebraic) showing that "
            "large, constructive circuit-lower-bound properties collide with pseudorandomness, "
            "alongside Williams/CIKK learning and AC⁰ boundary analyses."
        ),
    },
    {
        "key": "algebrization",
        "label": "Algebrization",
        "short": "Algebrization",
        "accent": "--s7",
        "description": (
            "Aaronson–Wigderson algebraic-extension oracle barriers separating or collapsing "
            "classes relative to low-degree multilinear extensions, ruling out purely "
            "algebrizing arithmetization proofs."
        ),
    },
    {
        "key": "circuit_proof",
        "label": "Circuit, Locality & Proof-Complexity",
        "short": "Circuit & Proof",
        "accent": "--s3",
        "description": (
            "Formalized locality barriers for hardness magnification, specialized circuit-method "
            "barriers (submodularity, contraction, p-adic, Mod₆, stretch-depth), and propositional "
            "proof-complexity lower bounds (Resolution, Cutting Planes, PC, Frege, SoS)."
        ),
    },
)
PILLAR_KEYS = {p["key"] for p in PILLARS}

# Landmark barrier modules in `CslibFrontier/` surfaced when not already covered by a registered
# result entry (strictly pointing to declaration-bearing modules, never 0-decl barrel files).
_LANDMARK_MODULES: tuple[tuple[str, str, str, list[str]], ...] = (
    (
        "Computability.Complexity.Classes.Oracle.Collapse",
        "relativization",
        "Baker–Gill–Solovay: P^A = NP^A via TQBF and P^B ≠ NP^B (relativization barrier)",
        ["P vs NP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.BakerGillSolovay",
        "relativization",
        "Baker–Gill–Solovay diagonal oracle separation P^B ⊊ NP^B",
        ["P vs NP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.BennettGill",
        "relativization",
        "Bennett–Gill random oracle separations P^R ⊂ NP^R and NP^R ≠ coNP^R a.s.",
        ["P vs NP", "NP vs coNP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.Algebrization",
        "algebrization",
        "Aaronson–Wigderson algebrization framework and multilinear extension oracles",
        ["P vs NP", "BPP / MA / IP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.AlgebrizationCollapse",
        "algebrization",
        "Algebrizing collapse via low-degree extension oracles",
        ["P vs NP", "BPP / MA / IP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.AlgebrizationBPP",
        "algebrization",
        "Algebrization barrier for BPP / NP / MA separations",
        ["BPP / MA / IP"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform",
        "algebrization",
        "Non-uniform algebrization barrier for circuit lower bounds",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Circuit.Arithmetic.NaturalProof",
        "natural_proofs",
        "Algebraic natural proofs barrier (Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf)",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Circuit.Boolean.NaturalProof",
        "natural_proofs",
        "Boolean natural proofs framework and keyed-family distinguisher obstruction",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Circuit.Boolean.NaturalProof.Rudich",
        "natural_proofs",
        "Rudich demi-bit / super-bit obstruction for P/poly-natural proofs against NP",
        ["P vs P/poly & Circuit LBs", "P vs NP"],
    ),
    (
        "Computability.Circuit.Boolean.FormalComplexityMeasure.SubmodularBarrier",
        "circuit_proof",
        "Submodular formal complexity measure barrier for formula lower bounds",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Circuit.Boolean.Formula.ParityContractionBarrier",
        "circuit_proof",
        "Parity contraction barrier for shrinkage-based formula lower bounds",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Circuit.Boolean.Mod6.ModSixORBarriers",
        "circuit_proof",
        "Mod₆ OR-gate approximation and polynomial-representation barriers",
        ["NEXP vs ACC⁰ / TC⁰"],
    ),
    (
        "Computability.Circuit.Arithmetic.PIT.SetMultilinear.PadicNormBarrier",
        "circuit_proof",
        "p-adic norm barrier for set-multilinear PIT / arithmetic lower bounds",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.BQP.SearchBarrier",
        "relativization",
        "Quantum unstructured search oracle barrier (BBBV Ω(√N) query lower bound)",
        ["BQP / QMA vs Classical"],
    ),
    (
        "Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier",
        "relativization",
        "Classical polynomial-oracle barrier for QMA vs QCMA",
        ["BQP / QMA vs Classical"],
    ),
    (
        "Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.LowerBounds",
        "circuit_proof",
        "Stretch-depth barrier for range avoidance and explicit circuit constructions",
        ["P vs P/poly & Circuit LBs"],
    ),
    (
        "Computability.MCSP.FormulaMagnification.ShrinkageBarrier",
        "circuit_proof",
        "Shrinkage barrier for formula hardness magnification",
        ["MCSP & Magnification"],
    ),
    (
        "Computability.MCSP.PolynomialBarrier",
        "circuit_proof",
        "Polynomial barrier for MCSP lower-bound reductions",
        ["MCSP & Magnification"],
    ),
    (
        "Computability.Complexity.ProofSystem.Razborov",
        "circuit_proof",
        "Razborov proof-complexity naturalization / interpolation obstruction",
        ["Proof Complexity (Res / CP / PC / Frege / SoS)"],
    ),
)

# Verified formalized escapes / circumventions present in the repository (filtered live against
# existing registered results and modules so zero stale links are emitted).
_KNOWN_ESCAPES: dict[str, tuple[dict[str, str], ...]] = {
    "relativization": (
        {
            "label": "IP = PSPACE (Shamir — non-relativizing arithmetization)",
            "result_id": "shamir",
            "module": "Computability.Complexity.Classes.IP.Shamir",
            "note": "Arithmetization bypasses relativization (there exist oracles where IP^A ≠ PSPACE^A).",
        },
        {
            "label": "NEXP ⊄ ACC⁰ (Williams — non-relativizing easy-witness + SAT algorithm)",
            "result_id": "williams-nexp-not-in-acc0",
            "module": "Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0",
            "note": "Combines non-relativizing PCP/easy-witness lemmas with fast ACC⁰ SAT algorithms.",
        },
    ),
    "natural_proofs": (
        {
            "label": "AC⁰ escape (No-constant-restriction property)",
            "result_id": "ac0-natural-proof-and-no-exp-secure-prf",
            "module": "Computability.Circuit.Boolean.NaturalProof.SubclassBarrier",
            "note": "AC⁰ cannot compute exponentially secure PRFs, so P/poly-natural proofs succeed against AC⁰.",
        },
        {
            "label": "NEXP ⊄ ACC⁰ (Williams — algorithmic / non-natural lower-bound route)",
            "result_id": "williams-nexp-not-in-acc0",
            "module": "Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0",
            "note": "Bypasses largeness via fast SAT algorithms and easy-witness arguments.",
        },
    ),
    "algebrization": (
        {
            "label": "NEXP ⊄ ACC⁰ (Williams — non-algebrizing circuit lower bound)",
            "result_id": "williams-nexp-not-in-acc0",
            "module": "Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0",
            "note": "Gate-by-gate circuit evaluation of ACC⁰ circuits does not algebrize.",
        },
    ),
    "circuit_proof": (
        {
            "label": "Monotone & constant-depth unconditional lower bounds (Razborov, Håstad, Smolensky)",
            "result_id": "constant-depth-mod-p",
            "module": "Computability.Circuit.Boolean.Smolensky",
            "note": "Restricted circuit classes admit unconditional super-polynomial lower bounds.",
        },
    ),
}

SEPARATION_ROWS: tuple[str, ...] = (
    "P vs NP",
    "NP vs coNP",
    "BPP / MA / IP",
    "BQP / QMA vs Classical",
    "P vs P/poly & Circuit LBs",
    "NEXP vs ACC⁰ / TC⁰",
    "MCSP & Magnification",
    "Proof Complexity (Res / CP / PC / Frege / SoS)",
)

# Explicit exclusions for non-barrier entries that happen to share a registry file or citation
# with barrier results (soundness checkers, upper-bound characterizations, descriptive logic).
_NON_BARRIER_IDS = frozenset({
    "cakepb-clique-encode-correct",
    "cakepb-clique-bounds-of-check",
    "buss-hay-pnplog-eq-pnpparallel",
    "wagner-oddmaxsat-pnplog-complete",
    "depth-preserving-bfnw-capp",
    "middle-slice-mod-two",
    "middle-slice-lower-bound-mod-two",
    "cai-furer-immerman-linear-width",
})


def _safe_json(obj: object) -> str:
    return json.dumps(obj, separators=(",", ":")).replace("<", "\\u003c")


def _truncate(text: str, limit: int) -> str:
    cleaned = text.strip()
    if len(cleaned) <= limit:
        return cleaned
    return cleaned[: limit - 1].rstrip(" ,;:") + "…"


def _git_head_meta(repo: Path) -> tuple[str, int]:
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


def classify_barrier_pillar(entry: dict) -> str | None:
    """Classify a registered result entry into one of the four formal barrier pillars, or `None`."""
    rid = str(entry.get("id") or "").lower()
    if rid in _NON_BARRIER_IDS:
        return None
    title = str(entry.get("title") or "").lower()
    topic = str(entry.get("topic") or "").lower()
    mod = str(entry.get("module") or "").lower()
    reg_file = str(entry.get("registry_file") or "").lower()
    bib_keys = {str(s[0]).lower() for s in (entry.get("sources") or []) if s}
    id_title_mod = f"{rid} {title} {mod}"

    # 1. Algebrization (checked before relativization since it lives under Classes/Oracle/).
    if (
        "algebriz" in id_title_mod
        or "aaronsonwigderson2009" in bib_keys
        or "algebrization" in topic
    ):
        return "algebrization"

    # 2. Natural Proofs (avoid sweeping unrelated BFNW/unconditional lower bounds by citation alone).
    if (
        "naturalproof" in mod
        or "razborov.natural" in mod
        or "williamsnaturalproofs" in reg_file
        or "natural-proof" in rid
        or "natural-ac0" in rid
        or "natural-property" in rid
        or "natural proof" in title
        or "natural propert" in title
        or "constructive useful property" in title
        or ("natural" in title and "useful" in title)
    ):
        return "natural_proofs"

    # 3. Circuit, Locality & Proof-Complexity Barriers (checked before broad oracle-file matches
    #    so decision-tree shrinkage / locality barriers land in circuit_proof rather than relativization;
    #    explicitly excludes descriptive-complexity FO locality such as Hanf/Gaifman bounded-degree).
    if (
        topic == "proof complexity"
        or "proofsystem." in mod
        or "proofcomplexity." in mod
        or "locality-barrier" in rid
        or "localitybarrier" in mod
        or "magnification-locality" in rid
        or "merge-tree-locality" in rid
        or "shrinkage-of-compositions" in rid
        or "linear-barrier" in rid
        or "barrier" in mod
        or (
            topic != "descriptive complexity"
            and "locality" in rid
            and any(k in reg_file for k in ("magnification", "mktp", "vertexcoverlocality", "localityupperbounds", "localitybarriermajority"))
        )
        or any(
            k in reg_file
            for k in (
                "localityupperbounds",
                "purereductionmagnification",
                "vertexcoverlocality",
                "gapmktplocality",
                "localitybarriermajority",
                "frege",
                "cuttingplanes",
                "polynomialcalculus",
                "weakpigeonhole",
                "knapsacksos",
                "optimalproofsystems",
                "proofsysteminterpolation",
            )
        )
        or (reg_file.endswith("/veripbclique.lean") and "lower" in title)
    ):
        return "circuit_proof"

    # 4. Relativization & Oracle Barriers (strict: avoid crypto ROM / ML oracle inequalities / P^{NP[log]}).
    if (
        topic == "relativization"
        or re.search(r"(?:^|-)relativized(?:-|$)", rid)
        or re.search(r"\brelativized\b", title)
        or "classes.oracle." in mod
        or "bakergillsolovay" in id_title_mod
        or "bennettgill" in id_title_mod
        or "random-oracle-separations" in rid
        or "oracle-counterexample" in rid
        or "oracle-circuits" in rid
        or "unitary-oracle" in rid
        or ("oracle" in rid and any(k in id_title_mod for k in ("bqp", "qma", "qcma", "pspace", "mcsp", "barrier", "separation", "collapse")))
        or any(
            k in reg_file
            for k in (
                "randomoracleseparations",
                "oraclebqp",
                "oracleqma",
                "aaronsonkuperberg",
            )
        )
        or (reg_file.endswith("/oracleparallelpspace.lean") and "pspace" in id_title_mod)
    ):
        return "relativization"

    return None


def infer_separations(pillar: str, text_blob: str) -> list[str]:
    """Infer target complexity separations / proof systems addressed by a barrier record."""
    low = text_blob.lower()
    targets: list[str] = []

    def _add(label: str) -> None:
        if label not in targets:
            targets.append(label)

    # Strip prose comparison `"baker–gill–solovay-style"` so quantum oracle collapses don't
    # spuriously land in `P vs NP`.
    low_clean = re.sub(r"baker[–—-]gill[–—-]solovay[–—-]style", "", low)

    if re.search(
        r"(?:\bp\s*(?:≠|!=|=|⊊|⊂|vs\.?)\s*np\b|\bp-(?:n?eq|vs)-np\b|"
        r"\bbaker[–—\s-]*gill|\bbennett[–—\s-]*gill|\b3sat\b|\bnp-complete\b|\bnp\s+vs\b)",
        low_clean,
    ):
        _add("P vs NP")
    if re.search(r"\b(?:conp|co-np)\b", low_clean):
        _add("NP vs coNP")
    if re.search(
        r"(?:\b(?:bpp|ma|am|pspace|merlin|arthur|interactive\s+proof)\b|"
        r"\bip\b(?!-lifted)(?=\s*(?:=|≠|!=|⊂|⊊|vs|\^|and|with|upper|lower|collapse|separation)))",
        low_clean,
    ):
        _add("BPP / MA / IP")
    if re.search(r"\b(?:bqp|qma|qcma|quantum|unitary|grover|bbbv)\b", low_clean):
        _add("BQP / QMA vs Classical")
    if re.search(r"\b(?:nexp|acc0|acc⁰|tc0|tc⁰|mod6|mod_6|mod₆)\b", low_clean):
        _add("NEXP vs ACC⁰ / TC⁰")
    if re.search(r"\b(?:mcsp|mktp|magnification|locality|shrinkage)\b", low_clean):
        _add("MCSP & Magnification")
    if re.search(
        r"\b(?:resolution|frege|cutting\s*planes|polynomial\s*calculus|proof\s*(?:system|complexity)|"
        r"pigeonhole|feasible\s+interpolation|proof[- ]system\s+interpolation|"
        r"sum-of-squares|sos|veripb|stabbing\s*planes)\b",
        low_clean,
    ):
        _add("Proof Complexity (Res / CP / PC / Frege / SoS)")
    if re.search(
        r"\b(?:p/poly|circuit|formula|natural\s*proof|ac0|ac⁰|monotone|pit|arithmetic|submodular|local\s+prgs?)\b",
        low_clean,
    ):
        _add("P vs P/poly & Circuit LBs")

    if not targets:
        default_by_pillar = {
            "relativization": "P vs NP",
            "natural_proofs": "P vs P/poly & Circuit LBs",
            "algebrization": "BPP / MA / IP",
            "circuit_proof": "Proof Complexity (Res / CP / PC / Frege / SoS)",
        }
        _add(default_by_pillar.get(pillar, "P vs NP"))
    return targets


def _available_escapes(repo: Path, res_ids: set[str], lib_short_mods: set[str]) -> dict[str, list[dict]]:
    out: dict[str, list[dict]] = {}
    for pillar, items in _KNOWN_ESCAPES.items():
        kept: list[dict] = []
        for item in items:
            rid = item.get("result_id", "")
            mod = item.get("module", "")
            has_res = bool(rid and rid in res_ids)
            has_mod = bool(mod and mod in lib_short_mods)
            if has_res or has_mod:
                kept.append({
                    "label": item["label"],
                    "result_id": rid if has_res else "",
                    "module": mod if has_mod else "",
                    "note": item["note"],
                })
        out[pillar] = kept
    return out


def build_barriers_data(
    repo: Path,
    *,
    results_payload: dict | None = None,
    ctx: dict | None = None,
) -> dict:
    """Scan `repo` and build the complete Formal Complexity-Barrier Dashboard dataset."""
    repo = repo.resolve()
    lib_dir = repo / "CslibFrontier"
    lib_paths = (
        sorted(p.relative_to(repo).as_posix() for p in lib_dir.rglob("*.lean"))
        if lib_dir.is_dir()
        else []
    )
    lib_short_mods = {h.module_of(p).removeprefix("CslibFrontier.") for p in lib_paths}
    lib_path_set = set(lib_paths)

    # Collect registered results from either prebuilt `results_payload` or source scanner.
    if results_payload is not None and results_payload.get("results"):
        raw_results = list(results_payload["results"])
        from_site_data = True
        reg_src: dict[str, dict] = (ctx or {}).get("reg_src") or {}
    else:
        use_cached_lc = lc.registry_available() and repo.resolve() == HERE.parents[1].resolve()
        raw_results = (
            lc.registered_results(repo)
            if use_cached_lc
            else registry.collect_from_source(repo)
        )
        from_site_data = False
        reg_src = (ctx or {}).get("reg_src") or rm.scan_registry_sources(repo)

    # Pre-filter candidate barrier entries so standalone `LibraryIndex` indexes every referenced
    # module (`candidate_modules` / `file_imports`) plus landmark modules — guaranteeing 100%
    # module and signature resolution in <5 seconds without scanning unrelated library areas.
    matched_raw: list[tuple[dict, str, list[str], list[str]]] = []
    needed_paths: set[str] = set()
    for short_mod, _, _, _ in _LANDMARK_MODULES:
        rel_p = f"CslibFrontier/{short_mod.replace('.', '/')}.lean"
        if rel_p in lib_path_set:
            needed_paths.add(rel_p)

    for r in raw_results:
        rid = str(r.get("id") or "")
        if not rid:
            continue
        src_meta = reg_src.get(rid) or {}
        full_hints: list[str] = [
            m for m in (src_meta.get("file_imports") or r.get("candidate_modules") or ())
            if isinstance(m, str) and m.startswith("CslibFrontier.")
        ]
        opens: list[str] = list(src_meta.get("opens") or ())
        if from_site_data:
            short_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
            sources = list(r.get("sources") or [])
        else:
            short_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
            if not short_mod and len(full_hints) == 1:
                short_mod = full_hints[0].removeprefix("CslibFrontier.")
            sources = [
                [
                    str(s.get("bib_key") or ""),
                    str(s.get("source_theorem") or ""),
                    str(s.get("locator") or ""),
                ]
                for s in (r.get("sources") or [])
            ]
        probe = {
            "id": rid,
            "title": r.get("title") or rid,
            "topic": r.get("topic") or "",
            "module": short_mod,
            "registry_file": r.get("registry_file") or "",
            "sources": sources,
        }
        pillar = classify_barrier_pillar(probe)
        if not pillar:
            continue
        matched_raw.append((r, pillar, full_hints, opens))
        for m in full_hints:
            rel_p = m.replace(".", "/") + ".lean"
            if rel_p in lib_path_set:
                needed_paths.add(rel_p)
        if short_mod:
            rel_p = f"CslibFrontier/{short_mod.replace('.', '/')}.lean"
            if rel_p in lib_path_set:
                needed_paths.add(rel_p)

    lib_index: rm.LibraryIndex | None = (ctx or {}).get("lib")
    if lib_index is None:
        # Include 1-hop local `CslibFrontier.*` imports of needed barrel/wrapper modules so
        # re-exported theorems (e.g., `TC0Frege`, `PolynomialCalculus`) resolve exact signatures.
        expanded_paths = set(needed_paths)
        imp_re = re.compile(
            r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(CslibFrontier\.[\w.']+)",
            re.M,
        )
        for rel_p in list(needed_paths):
            p = repo / rel_p
            if not p.is_file():
                continue
            try:
                head = p.read_text(encoding="utf-8", errors="replace")[:8192]
            except OSError:
                continue
            for imp in imp_re.findall(head):
                sub_rel = imp.replace(".", "/") + ".lean"
                if sub_rel in lib_path_set:
                    expanded_paths.add(sub_rel)
        lib_index = rm.LibraryIndex(repo, sorted(expanded_paths) if expanded_paths else lib_paths)

    bib_all: dict[str, dict] = (ctx or {}).get("bib") or rm.parse_bib(repo)
    tests_map: dict[str, list[str]] = (
        (ctx or {}).get("tests") or rm.scan_tests(repo, lib_short_mods)
    )
    extractor = rm.TheoremExtractor(repo, lib_index)

    all_res_ids = {str(r.get("id") or "") for r in raw_results if r.get("id")}
    barriers: list[dict] = []
    covered_modules: set[str] = set()
    used_bib: dict[str, dict] = {}

    def _add_bib(bk: str) -> None:
        if bk and bk in bib_all and bk not in used_bib:
            used_bib[bk] = bib_all[bk]

    # 1. Process matched registered results with full module & signature resolution.
    for r, pillar, full_hints, opens in matched_raw:
        rid = str(r.get("id") or "")
        if from_site_data:
            short_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
            sources = list(r.get("sources") or [])
            theorems_out: list[dict] = []
            details = list(r.get("theorem_details") or [])
            for idx, pair in enumerate(r.get("theorems") or []):
                if not isinstance(pair, (list, tuple)) or not pair:
                    continue
                t_name = str(pair[0])
                t_mod = str(pair[1]) if len(pair) > 1 and pair[1] else (
                    f"CslibFrontier.{short_mod}" if short_mod else ""
                )
                det = details[idx] if idx < len(details) and isinstance(details[idx], dict) else {}
                if not det.get("sig") and t_mod:
                    det = extractor.extract(t_name, t_mod)
                theorems_out.append({
                    "name": t_name,
                    "module": t_mod.removeprefix("CslibFrontier."),
                    "line": int(det.get("line") or 0),
                    "sig": _truncate(str(det.get("sig") or ""), _SIG_MAX_CHARS),
                })
            review_key = str(r.get("review") or "recorded_located")
            review_note = _truncate(str(r.get("review_note") or ""), 240)
            tests = list(r.get("tests") or [])
        else:
            sources = [
                [
                    str(s.get("bib_key") or ""),
                    str(s.get("source_theorem") or ""),
                    str(s.get("locator") or ""),
                ]
                for s in (r.get("sources") or [])
            ]
            inferred_mod = str(r.get("module") or "").removeprefix("CslibFrontier.")
            theorems_out = []
            resolved_mod = ""
            for raw_t in (r.get("theorems") or [])[:8]:
                t_name = str(raw_t)
                t_mod = ""
                res = lib_index.resolve_decl(t_name, full_hints, opens)
                if res:
                    t_mod, t_name, _ = res
                elif inferred_mod:
                    t_mod = f"CslibFrontier.{inferred_mod}"
                if t_mod and not resolved_mod:
                    resolved_mod = t_mod.removeprefix("CslibFrontier.")
                det = extractor.extract(t_name, t_mod) if t_mod else {}
                theorems_out.append({
                    "name": t_name,
                    "module": t_mod.removeprefix("CslibFrontier."),
                    "line": int(det.get("line") or 0),
                    "sig": _truncate(str(det.get("sig") or ""), _SIG_MAX_CHARS),
                })
            short_mod = resolved_mod or inferred_mod or (
                full_hints[0].removeprefix("CslibFrontier.") if len(full_hints) == 1 else ""
            )
            review_note = _truncate(str(r.get("review_note") or ""), 240)
            review_key = rm.classify_review(
                {
                    "original": bool(r.get("original")),
                    "review_status": r.get("review_status") or r.get("source_review") or "",
                    "review_note": review_note,
                },
                sources,
            )
            tests = list(tests_map.get(short_mod, ()))

        for s in sources:
            if isinstance(s, (list, tuple)) and s:
                _add_bib(str(s[0]))
        if short_mod:
            covered_modules.add(short_mod)
        for thm in theorems_out:
            if thm["module"]:
                covered_modules.add(thm["module"])
        scope = _truncate(str(r.get("scope") or ""), _SCOPE_MAX_CHARS)
        title = str(r.get("title") or rid)
        separations = infer_separations(pillar, f"{rid} {title} {short_mod} {scope}")

        barriers.append({
            "id": f"res:{rid}",
            "result_id": rid,
            "pillar": pillar,
            "title": title,
            "topic": str(r.get("topic") or ""),
            "module": short_mod,
            "scope": scope,
            "review": review_key,
            "review_note": review_note,
            "sources": sources,
            "theorems": theorems_out,
            "separations": separations,
            "tests": tests[:4],
            "registry_file": str(r.get("registry_file") or ""),
            "registry_line": int(r.get("registry_line") or 0),
        })

    # 2. Supplement with landmark barrier modules directly from `CslibFrontier/` not yet listed.
    for short_mod, pillar, fallback_title, explicit_seps in _LANDMARK_MODULES:
        if short_mod not in lib_short_mods or short_mod in covered_modules:
            continue
        full_mod = f"CslibFrontier.{short_mod}"
        hls = lib_index.mod_headlines.get(short_mod, ())[:5]
        theorems_out = []
        for decl_name, _, line_no in hls:
            det = extractor.extract(decl_name, full_mod)
            theorems_out.append({
                "name": decl_name,
                "module": short_mod,
                "line": int(det.get("line") or line_no),
                "sig": _truncate(str(det.get("sig") or ""), _SIG_MAX_CHARS),
            })
        doc = _truncate(lib_index.mod_doc.get(short_mod, ""), _SCOPE_MAX_CHARS)
        covered_modules.add(short_mod)
        barriers.append({
            "id": f"mod:{short_mod}",
            "result_id": "",
            "pillar": pillar,
            "title": fallback_title,
            "topic": pillar.replace("_", " "),
            "module": short_mod,
            "scope": doc,
            "review": "unregistered",
            "review_note": "",
            "sources": [],
            "theorems": theorems_out,
            "separations": list(explicit_seps),
            "tests": list(tests_map.get(short_mod, ()))[:4],
            "registry_file": "",
            "registry_line": 0,
        })

    # Sort deterministically: pillar order -> registered results first -> title.
    pillar_rank = {p["key"]: i for i, p in enumerate(PILLARS)}
    barriers.sort(
        key=lambda b: (pillar_rank.get(b["pillar"], 99), 0 if b["result_id"] else 1, b["title"].lower())
    )

    # Build Separation × Pillar coverage matrix.
    matrix: list[dict] = []
    for sep in SEPARATION_ROWS:
        counts = {
            p["key"]: sum(1 for b in barriers if b["pillar"] == p["key"] and sep in b["separations"])
            for p in PILLARS
        }
        total = sum(counts.values())
        matrix.append({"separation": sep, "counts": counts, "total": total})

    pillar_counts = Counter(b["pillar"] for b in barriers)
    total_theorems = sum(len(b["theorems"]) for b in barriers)
    escapes = _available_escapes(repo, all_res_ids, lib_short_mods)
    reviews_meta = {k: {"label": lbl, "desc": desc} for k, lbl, desc in rm.REVIEW_LEVELS}
    reviews_meta["unregistered"] = {
        "label": "Direct module (unregistered)",
        "desc": (
            "Direct Lean module in CslibFrontier/ without a separate CslibFrontierResults/ "
            "entry; open the linked module docstring for primary-source references."
        ),
    }

    return {
        "schema_version": 1,
        "pillars": [
            {
                **p,
                "count": pillar_counts[p["key"]],
                "theorems": sum(len(b["theorems"]) for b in barriers if b["pillar"] == p["key"]),
                "escapes": escapes.get(p["key"], []),
            }
            for p in PILLARS
        ],
        "summary": {
            "total_barriers": len(barriers),
            "total_theorems": total_theorems,
            "registered_count": sum(1 for b in barriers if b["result_id"]),
            "module_count": len({b["module"] for b in barriers if b["module"]}),
            "by_pillar": {p["key"]: pillar_counts[p["key"]] for p in PILLARS},
        },
        "matrix": matrix,
        "reviews": reviews_meta,
        "bib": used_bib,
        "barriers": barriers,
    }


def write_barriers_page(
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
    ctx: dict | None = None,
    emit_json: bool = False,
) -> Path:
    """Render `barriers.html` and static assets into `out_dir`."""
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    for asset in ("barriers.js", "barriers.css", "viz.css", "viz.js"):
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
    barriers_payload = build_barriers_data(
        repo_root, results_payload=results_payload, ctx=ctx
    )
    payload = {"meta": meta, "barriers": barriers_payload}

    template_path = ASSETS / "barriers.html"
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

    out_html = out_dir / "barriers.html"
    out_html.write_text(rendered, encoding="utf-8")
    if emit_json:
        (out_dir / "barriers-data.json").write_text(
            json.dumps(payload, separators=(",", ":")),
            encoding="utf-8",
        )
    return out_html


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Build the Formal Complexity-Barrier Dashboard page."
    )
    ap.add_argument("--out", type=Path, required=True, help="output directory for barriers.html")
    ap.add_argument(
        "--repo",
        type=Path,
        default=HERE.parents[1],
        help="repository root (defaults to parent of tools/viz)",
    )
    ap.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="repository URL for source links")
    ap.add_argument(
        "--emit-json",
        action="store_true",
        help="also write barriers-data.json alongside barriers.html",
    )
    args = ap.parse_args(argv)

    repo_root = resolve_repo_root(args.repo)
    out_path = write_barriers_page(
        args.out, repo_root, repo_url=args.repo_url, emit_json=args.emit_json
    )
    raw = out_path.read_text(encoding="utf-8")
    m = re.search(r'<script id="data" type="application/json">(.*?)</script>', raw, re.S)
    s = json.loads(m.group(1))["barriers"]["summary"] if m else {}
    size_kb = out_path.stat().st_size / 1024
    by_p = s.get("by_pillar", {})
    print(
        f"wrote {out_path} ({size_kb:.1f} KB): "
        f"{s.get('total_barriers', 0):,} barriers ({s.get('total_theorems', 0):,} theorems) — "
        f"relativization={by_p.get('relativization', 0)}, "
        f"natural_proofs={by_p.get('natural_proofs', 0)}, "
        f"algebrization={by_p.get('algebrization', 0)}, "
        f"circuit_proof={by_p.get('circuit_proof', 0)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
