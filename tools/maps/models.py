# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Build the Live Computation-Model Map with verified repo counts and simulation bridges."""

from __future__ import annotations

from pathlib import Path

import common

# Core computation models in `CslibFrontier/`. Every `primaryModule` and `paths` entry is checked
# against the repository checkout, computing live module and public declaration counts.
MODEL_SPECS: list[dict] = [
    {
        "id": "multitape-tm",
        "name": "Multi-Tape Turing Machine",
        "family": "Uniform machines",
        "primaryModule": "CslibFrontier/Computability/Machines/Turing/MultiTape/Deterministic.lean",
        "paths": ["CslibFrontier/Computability/Machines/Turing/MultiTape",
                  "CslibFrontier/Computability/PolyTime"],
        "costModel": "Exact step count & work-tape cells (`ComputableInO`, `ComputableInPolyTime`, `LogSpace`)",
        "encoding": "Explicit injective bit encodings `enc : α ↪ List Bool` (`encBits`, `encNat`, `enc_structure`)",
        "classes": "L, SL, RL, BPL, NL, P, NP, PH, #P, PP, PSPACE, EXP, NEXP, EXPSPACE",
        "summary": "Primary uniform machine foundation (read-only input tape, k work tapes, write-only output tape; deterministic, nondeterministic, probabilistic, counting, and alternating modes).",
    },
    {
        "id": "singletape-tm",
        "name": "Single-Tape TM & Partrec",
        "family": "Uniform machines",
        "primaryModule": "CslibFrontier/Computability/Machines/Turing/MultiTape/SingleTape.lean",
        "paths": ["CslibFrontier/Computability/Kolmogorov",
                  "CslibFrontier/Computability/BlumComplexity",
                  "CslibFrontier/Computability/PostCorrespondence",
                  "CslibFrontier/Computability/BusyBeaver"],
        "costModel": "Single-tape step count (`TimeComputable`), Post `TM0`/`TM1`, and Mathlib `Partrec` / Blum measures",
        "encoding": "List symbols `List Symbol` / `List Bool` and Gödel-coded `Nat.Partrec.Code`",
        "classes": "Decidable, RE, Kolmogorov complexity K(x), Blum complexity classes",
        "summary": "Upstream cslib `SingleTapeTM` and Mathlib `TM0`/`Partrec` computability models, bridged into native multi-tape time and workspace.",
    },
    {
        "id": "oracle-tm",
        "name": "Oracle Turing Machine & PCP",
        "family": "Uniform machines",
        "primaryModule": "CslibFrontier/Computability/Complexity/Classes/Oracle.lean",
        "paths": ["CslibFrontier/Computability/Complexity/Classes/Oracle",
                  "CslibFrontier/Computability/Complexity/Reduction",
                  "CslibFrontier/Computability/PCP",
                  "CslibFrontier/Computability/Interactive"],
        "costModel": "Query-tape steps + adaptive/nonadaptive query budgets (`PWithOracle`, `PCP r q`, `IP`, `MIP`)",
        "encoding": "Bit-string oracle queries via `enc : α ↪ List Bool`; proof arrays for `PCP`",
        "classes": "P^A, NP^A, P^PP = P^#P, PH, PCP[O(log n), O(1)] = NP, IP = PSPACE, MIP = NEXP",
        "summary": "Stateful oracle machines, truth-table/Turing reductions, nonadaptive PCP verifiers, and single/multiprover interactive proof systems.",
    },
    {
        "id": "word-ram",
        "name": "Certified Word RAM",
        "family": "RAM & memory",
        "primaryModule": "CslibFrontier/Computability/WordRAM/Defs.lean",
        "paths": ["CslibFrontier/Computability/WordRAM",
                  "CslibFrontier/Algorithms/WordRAM",
                  "CslibFrontier/DataStructure/WordRAM",
                  "CslibFrontier/Computability/RAM",
                  "CslibFrontier/Computability/GenericRAM",
                  "CslibFrontier/Computability/PointerMachine"],
        "costModel": "Exact instruction count at word width `w = Ω(log n)` over explicit operation `Basis` (`RAMTIME`); also randomized & resizable Word RAM",
        "encoding": "Bounded `w`-bit machine words (`Fin (2^w)`) in linear addressable memory; bit-per-word input convention for `RAMTIME`",
        "classes": "RAMTIME, fine-grained algorithm bounds (Dijkstra, MSF, Hopcroft–Karp, Strassen, 3SUM, subexp k-SAT)",
        "summary": "Default model for concrete algorithm and data-structure running times, with verified compilers and bidirectional multi-tape TM simulation theorems.",
    },
    {
        "id": "probcomp",
        "name": "ProbComp & Oracle PPT",
        "family": "Probabilistic & crypto",
        "primaryModule": "CslibFrontier/Computability/Probabilistic/Time.lean",
        "paths": ["CslibFrontier/Computability/Probabilistic",
                  "CslibFrontier/Computability/Program",
                  "CslibFrontier/Crypto/Game",
                  "CslibFrontier/Crypto/Negligible"],
        "costModel": "Uniform strict polynomial-time coin/oracle execution (`IsPPT`, `IsPPTOn`, `IsOraclePPT`) + `PFunctor.FreeM` query counts",
        "encoding": "Explicit unary security parameter `encUnary κ` paired with typed word encodings; exact `PMF` semantics",
        "classes": "Strict PPT, Oracle-PPT, cryptographic IND-CPA/CCA2, EUF-CMA, ZK, MPC, UC",
        "summary": "Monadic probabilistic and stateful oracle programs realized directly by uniform multi-tape coin/oracle machines for cryptographic games and reductions.",
    },
    {
        "id": "boolean-circuit",
        "name": "Boolean Circuits & Formulas",
        "family": "Circuits",
        "primaryModule": "CslibFrontier/Computability/Circuit/Boolean/PPoly.lean",
        "paths": ["CslibFrontier/Computability/Circuit/Boolean",
                  "CslibFrontier/Computability/MCSP"],
        "costModel": "Gate count (size) and longest-path depth across De Morgan, monotone, unbounded `AND`/`OR`, `MOD_m`, and threshold bases",
        "encoding": "Input slices `{0, 1}ⁿ` (`Fin n → Bool` / `Language Bool`); uniform families via logspace/polytime generators",
        "classes": "AC⁰ ⊊ AC⁰[2] ⊊ ACC⁰ ⊆ TC⁰ ⊆ Formula = NC¹ ⊆ AC¹ ⊆ NC² ⊆ P/poly",
        "summary": "Acyclic DAG circuits and tree formulas powering circuit lower bounds (Håstad, Razborov–Smolensky, monotone clique), natural proofs, and MCSP.",
    },
    {
        "id": "arithmetic-circuit",
        "name": "Arithmetic Circuits (VP / VNP)",
        "family": "Circuits",
        "primaryModule": "CslibFrontier/Computability/Circuit/Arithmetic/VP.lean",
        "paths": ["CslibFrontier/Computability/Circuit/Arithmetic"],
        "costModel": "Total gate count (fan-in-2 `+`, `×`, and field constants) and formal polynomial degree; border approximation over `K⟦ε⟧[ε⁻¹]`",
        "encoding": "Formal multivariate polynomial families `MvPolynomial (Fin (vars n)) K` over an arbitrary ring/field `K`",
        "classes": "VP F ⊊ VNP F, border VP̄ F, ΣΠΣ / depth-5 circuits, ROABPs, tensor rank ω",
        "summary": "Valiant's algebraic complexity model over arbitrary fields, including determinant in VP, PIT hitting sets, border complexity, and VP ≠ VNP.",
    },
    {
        "id": "branching-program",
        "name": "Branching & Catalytic Programs",
        "family": "Circuits",
        "primaryModule": "CslibFrontier/Computability/Circuit/Boolean/Barrington.lean",
        "paths": ["CslibFrontier/Computability/BranchingProgram",
                  "CslibFrontier/Computability/Catalytic",
                  "CslibFrontier/Computability/TreeEval",
                  "CslibFrontier/Computability/Pebbling"],
        "costModel": "Program length and layer width (`MonoidProgram`, `Perm (Fin 5)`), read-once NBP size, and borrowed catalytic memory",
        "encoding": "Indexed bit queries `Fin n → Bool` mapped to group/monoid elements or reversible register updates",
        "classes": "Width-5 perm BP = NC¹ (Barrington), catalytic space, Cook–Mertz TreeEval",
        "summary": "Nonuniform monoid/permutation branching programs, read-once branching programs, pebbling games, and catalytic register-restoring programs.",
    },
    {
        "id": "descriptive-fo",
        "name": "Descriptive Logic FO(LFP) / FO(TC)",
        "family": "Logic & query languages",
        "primaryModule": "CslibFrontier/Computability/Complexity/ImmermanVardi.lean",
        "paths": ["CslibFrontier/Logics/FirstOrder",
                  "CslibFrontier/Computability/Complexity/ImmermanVardi",
                  "CslibFrontier/Computability/Complexity/Fagin",
                  "CslibFrontier/Computability/Complexity/Classes/LogSpace/FirstOrder"],
        "costModel": "Quantifier rank, tuple arity, and monotone/positive fixed-point or transitive-closure operator nesting",
        "encoding": "Ordered finite relational structures with `<` and `BIT`, serialized to bit strings by canonical table encodings",
        "classes": "FO(LFP) = P (Immerman–Vardi), FO(TC) = FO(pos TC) = NL (Immerman), ESO = NP (Fagin)",
        "summary": "Finite model theory and descriptive complexity over Mathlib first-order structures extended with scoped LFP, TC, and existential second-order operators.",
    },
    {
        "id": "query-cellprobe",
        "name": "Decision Trees & Cell Probe",
        "family": "Information access",
        "primaryModule": "CslibFrontier/Computability/CellProbe/OfWordRAM.lean",
        "paths": ["CslibFrontier/Computability/DecisionTree",
                  "CslibFrontier/Computability/QueryComplexity",
                  "CslibFrontier/Computability/CellProbe",
                  "CslibFrontier/DataStructure/CellProbe",
                  "CslibFrontier/Computability/PropertyTesting"],
        "costModel": "Worst-case / randomized / distributional bit queries `D(f), R(f)` and adaptive `w`-bit memory cell probes (computation free)",
        "encoding": "Boolean cube `Fin n → Bool` or array of `s` words of `w` bits",
        "classes": "Sensitivity / certificate / degree polynomial relations, Yao minimax, chronogram lower bounds",
        "summary": "Information-theoretic query and data-structure lower-bound models; randomized and deterministic Word-RAM programs compile down to cell-probe trees.",
    },
    {
        "id": "communication",
        "name": "Communication & Streaming",
        "family": "Information access",
        "primaryModule": "CslibFrontier/Computability/Communication/Rank.lean",
        "paths": ["CslibFrontier/Computability/Communication",
                  "CslibFrontier/Computability/Streaming",
                  "CslibFrontier/Computability/Distributed"],
        "costModel": "Exchanged bits (deterministic, nondeterministic, private/public-coin, NOF), sketch space in bits, or synchronous/async message rounds",
        "encoding": "Split inputs `(X, Y)` / `k`-party forehead inputs / sequential update streams",
        "classes": "D(f), R^pub(f), N(f), UPP(f) ≈ log sign-rank (Paturi–Simon), streaming F_k lower bounds",
        "summary": "Two-party and number-on-forehead protocol trees, rectangle/rank/discrepancy lower bounds, one-pass/multi-pass streaming sketches, and distributed protocols.",
    },
    {
        "id": "quantum",
        "name": "Quantum Circuits & Query",
        "family": "Quantum",
        "primaryModule": "CslibFrontier/Computability/Complexity/Classes/BQP.lean",
        "paths": ["CslibFrontier/Computability/Complexity/Classes/BQP",
                  "CslibFrontier/Computability/Complexity/Classes/QMA",
                  "CslibFrontier/Computability/Complexity/Classes/MIPStar",
                  "CslibFrontier/Algorithms/Quantum"],
        "costModel": "Gate count over universal finite gate sets (Hadamard + Toffoli/phase) with native polytime circuit generation, and phase-oracle query count",
        "encoding": "Computational-basis states on `n` qubits + ancillas; Born-rule acceptance probabilities",
        "classes": "EQTIME, BQP, QMA, PostBQP = PP, quantum query bounds",
        "summary": "Finite-dimensional unitary circuit families generated uniformly by native multi-tape machines, supporting BQP, QMA amplification, PostBQP = PP, and quantum algorithms.",
    },
    {
        "id": "sql",
        "name": "SQL Relational Query Semantics",
        "family": "Logic & query languages",
        "primaryModule": "CslibFrontier/Languages/SQL/QueryEquiv.lean",
        "paths": ["CslibFrontier/Languages/SQL",
                  "CslibFrontier/Computability/RelationAlgebra",
                  "CslibFrontier/Computability/RelationProgram"],
        "costModel": "Executable three-valued (`NULL`) scalar/row evaluation and bag/set/ordered relational query equivalence (`EquivLevel`)",
        "encoding": "Schema-typed relational tables (lists/multisets of positional rows with nullable SQL values)",
        "classes": "Ordered ≤ Bag ≤ Set query equivalence, verified rewrite rules, AGM/join-size bounds",
        "summary": "Executable SQL query engine and rewrite-verification framework with three-valued logic, schema typing, safety proofs, and join cardinality bounds.",
    },
]

# Verified simulation, equivalence, and lower-bound transfer bridges between computation models.
# Every `(module, decl)` pair is validated against the actual repository source at build time!
BRIDGE_SPECS: list[tuple[str, str, str, str, str, str, bool]] = [
    # (from_id, to_id, label, module_rel, decl_name, note, bidirectional)
    ("singletape-tm", "multitape-tm", "Single-tape TM → Multi-tape TM",
     "CslibFrontier/Computability/Machines/Turing/MultiTape/SingleTape.lean",
     "computesInTimeAndSpace_ofSingleTapeTM",
     "Simulates any `SingleTapeTM` (and Post `TM0` via `computesInTimeAndSpace_ofTM0`) on a native multi-tape machine with explicit time and workspace bounds.",
     False),
    ("multitape-tm", "word-ram", "DTIME ↔ RAMTIME (additive basis)",
     "CslibFrontier/Computability/Complexity/Classes/Time/WordRAM.lean",
     "DTIME_subset_RAMTIME_additive",
     "Paired with `RAMTIME_additive_subset_DTIME` and `ComputableInPolyTime.exists_wordRAM`: polynomial-overhead equivalence between multi-tape TMs and logarithmic-word additive Word RAM.",
     True),
    ("multitape-tm", "word-ram", "Poly-space TM → log-word Word RAM",
     "CslibFrontier/Computability/WordRAM/OfTuring/Space.lean",
     "uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace",
     "Transfers even superpolynomial-time multi-tape deciders (such as subexponential `k`-SAT) to one fixed Word-RAM program whenever workspace is polynomial.",
     False),
    ("oracle-tm", "multitape-tm", "P^A = P and NP^A = NP for A ∈ P",
     "CslibFrontier/Computability/Complexity/Classes/Oracle/PolyTime.lean",
     "PWithOracle_eq_P",
     "Inlines any polynomial-time decidable oracle back into an ordinary multi-tape TM (`ComputableInPolyTimeWithOracle.computableInPolyTime`); Dinur's `NP_eq_PCP_log` bridges PCP ↔ NP.",
     True),
    ("multitape-tm", "probcomp", "Deterministic TM → strict PPT ProbComp",
     "CslibFrontier/Computability/Probabilistic/Time.lean",
     "computesInTimeOn",
     "Lifts `ComputableInTimeAndSpace` functions into `ProbComp` with native coin-tape runtime certificates (`IsPPTOn`).",
     False),
    ("multitape-tm", "boolean-circuit", "P ⊆ P/poly (Cook–Levin / circuit unrolling)",
     "CslibFrontier/Computability/Circuit/Boolean/PolynomialTime.lean",
     "P_subset_PPolyOn",
     "Unrolls uniform polynomial-time multi-tape TMs into polynomial-size Boolean circuit families; `PPoly_eq_PAdvice` characterizes `P/poly` via advice TMs.",
     False),
    ("probcomp", "boolean-circuit", "BPP ⊆ P/poly (Adleman's theorem)",
     "CslibFrontier/Computability/Circuit/Boolean/PolynomialTime.lean",
     "BPP_subset_PPolyOn",
     "Fixes a good random seed per input length to convert bounded-error probabilistic machines into nonuniform polynomial-size Boolean circuits (`BPP_ssubset_PPoly` at `encBits`).",
     False),
    ("boolean-circuit", "branching-program", "NC¹ = width-5 permutation BPs (Barrington)",
     "CslibFrontier/Computability/Circuit/Boolean/Barrington.lean",
     "exists_monoidProgram_computes_of_formulaDepth",
     "Barrington's theorem: `O(log n)`-depth Boolean formulas and polynomial-length width-5 `S₅` permutation branching programs compute the exact same languages (`NC_one_eq_polyLength_perm_five`).",
     True),
    ("descriptive-fo", "multitape-tm", "FO(LFP) = P (Immerman–Vardi)",
     "CslibFrontier/Computability/Complexity/ImmermanVardi.lean",
     "lfpDefinable_iff_encodedLanguage_mem_P",
     "On ordered finite relational structures, positive least-fixed-point logic captures deterministic polynomial time `P` exactly.",
     True),
    ("descriptive-fo", "multitape-tm", "FO(TC) = NL (Immerman)",
     "CslibFrontier/Computability/Complexity/Classes/LogSpace/FirstOrder/TransitiveClosure/Converse.lean",
     "tcDefinable_iff_encodedLanguage_mem_NL",
     "On ordered finite relational structures, first-order logic with transitive closure captures nondeterministic logarithmic space `NL`.",
     True),
    ("probcomp", "quantum", "BPP ⊆ BQP (Bernstein–Vazirani)",
     "CslibFrontier/Computability/Complexity/Classes/QMA/MA.lean",
     "BPP_subset_BQP",
     "Simulates classical bounded-error randomized computation on uniform polynomial-size quantum circuits via reversible gates and Hadamard coin preparation.",
     False),
    ("quantum", "multitape-tm", "BQP ⊆ PP & PostBQP = PP (Adleman–DeMarrais–Huang; Aaronson)",
     "CslibFrontier/Computability/Complexity/Classes/BQP/Counting.lean",
     "BQP_subset_PP",
     "Path-sum simulation puts uniform quantum circuits inside classical counting classes (`BQP ⊆ PP ⊆ PSPACE`, `QMA_subset_PP`, `PostBQP_eq_PP`).",
     False),
    ("word-ram", "query-cellprobe", "Word RAM → Cell-probe simulation",
     "CslibFrontier/Computability/CellProbe/OfWordRAM/Randomized.lean",
     "simExecRand",
     "Simulates randomized and bounded deterministic Word-RAM executions (`simExecRand`, `simExecWithin`, `simProgDet_spec`) by adaptive cell-probe trees so chronogram lower bounds transfer to Word RAM.",
     False),
    ("communication", "multitape-tm", "Streaming space → Communication complexity",
     "CslibFrontier/Computability/Streaming/Communication.lean",
     "ecomplexityFun_le_of_spaceLE",
     "Converts bounded-space deterministic and randomized streaming algorithms (`toProtocol`) into communication protocols so communication lower bounds transfer to stream space (alongside Paturi–Simon sign-rank in `Communication/PaturiSimon.lean`).",
     False),
    ("arithmetic-circuit", "boolean-circuit", "Finite-field arithmetic ↔ Boolean simulation",
     "CslibFrontier/Computability/Circuit/Boolean/FiniteSimulation.lean",
     "exists_finite_boolean",
     "Constant-factor per-gate Boolean simulation of finite-carrier circuits (`Circuit.exists_finite_boolean`), paired with the 5-gate-per-Boolean-gate ring simulation `Boolean.exists_ring_simulation` (`Circuit/Boolean/ArithmeticRing.lean`; Arora–Barak Ch. 14 Ex. 1).",
     True),
    ("arithmetic-circuit", "multitape-tm", "Encoded arithmetic circuit evaluation in P",
     "CslibFrontier/Computability/Circuit/Arithmetic/EvaluationTime.lean",
     "computableInPolyTime_evalCode",
     "Evaluates encoded straight-line arithmetic circuits on native polynomial-time multi-tape Turing machines (`computableInPolyTime_evalCode`, `computableInPolyTime_evalOutput`).",
     False),
]


def _parse_frozen_map_counts(repo: Path) -> dict[str, int]:
    """Count entries in the frozen Nov 2026 `manual/model-map.md` for reference comparison."""
    p = repo / "manual" / "model-map.md"
    if not p.is_file():
        return {}
    counts: dict[str, int] = {}
    sec = ""
    for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("## "):
            sec = line[3:].strip()
            counts[sec] = 0
        elif sec and line.startswith("| `"):
            counts[sec] += 1
    return counts


def extract(repo: Path, doc_index: common.DocIndex, guide_links: dict[str, dict],
            strict: bool = True) -> dict:
    """Compute live model counts and verify every simulation/equivalence bridge theorem."""
    models: list[dict] = []
    covered_file_thms: dict[Path, int] = {}
    for spec in MODEL_SPECS:
        prim = repo / spec["primaryModule"]
        if strict and not prim.is_file():
            raise ValueError(f"models.py: missing primary module {spec['primaryModule']}")
        seen_files: set[Path] = set()
        for rel_dir in spec["paths"]:
            target = repo / rel_dir
            if target.is_dir():
                seen_files.update(target.rglob("*.lean"))
            elif target.with_suffix(".lean").is_file():
                seen_files.add(target.with_suffix(".lean"))
        if prim.is_file():
            seen_files.add(prim)

        thms = 0
        defs = 0
        guide = guide_links.get(spec["primaryModule"])
        for fp in sorted(seen_files):
            txt = fp.read_text(encoding="utf-8", errors="replace")
            t, d = common.count_public_decls(txt)
            thms += t
            defs += d
            covered_file_thms[fp] = t
            if not guide:
                g = guide_links.get(str(fp.relative_to(repo)))
                if g:
                    guide = g

        models.append({
            "id": spec["id"],
            "name": spec["name"],
            "family": spec["family"],
            "primaryModule": spec["primaryModule"],
            "apiHref": common.module_api_href(spec["primaryModule"]),
            "paths": spec["paths"],
            "modules": len(seen_files),
            "theorems": thms,
            "defs": defs,
            "costModel": spec["costModel"],
            "encoding": spec["encoding"],
            "classes": spec["classes"],
            "summary": spec["summary"],
            "guide": guide,
        })

    bridges: list[dict] = []
    for src, dst, label, mod_rel, decl, note, bidir in BRIDGE_SPECS:
        mod_file = repo / mod_rel
        if not mod_file.is_file():
            if strict:
                raise ValueError(f"models.py: missing bridge module {mod_rel}")
            continue
        txt = mod_file.read_text(encoding="utf-8", errors="replace")
        lno = common.find_decl_line(txt, decl)
        if lno is None:
            if strict:
                raise ValueError(f"models.py: declaration `{decl}` not found in {mod_rel}")
            continue
        full_d, api_href = doc_index.resolve(mod_rel, decl)
        bridges.append({
            "from": src,
            "to": dst,
            "bidirectional": bidir,
            "label": label,
            "decl": full_d,
            "short": decl,
            "module": mod_rel,
            "line": lno,
            "apiHref": api_href,
            "note": note,
        })

    frozen = _parse_frozen_map_counts(repo)
    return {
        "models": models,
        "bridges": bridges,
        "frozenManual": {
            "path": "manual/model-map.md",
            "total": sum(frozen.values()),
            "bySection": frozen,
        },
        "stats": {
            "models": len(models),
            "bridges": len(bridges),
            "bidirectional": sum(1 for b in bridges if b["bidirectional"]),
            "modulesCovered": len(covered_file_thms),
            "theoremsCovered": sum(covered_file_thms.values()),
            "frozenEntries": sum(frozen.values()),
        },
    }
