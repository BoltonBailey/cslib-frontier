#!/usr/bin/env python3
"""End-to-end differential and certificate regression runner for `cdcl` and `lrat_check`.

Generates structured SAT and UNSAT DIMACS CNF formula families — pigeonhole principles `PHP(m, n)`,
Tseitin parity formulas on connected graphs (cycles, cliques, cube, grid, Petersen), graph
`k`-coloring (cliques, odd/even cycles, Petersen, Mycielski/Grötzsch `M_4`), strict ordering
principles `GT(n)`, boundary clauses (empty formula, empty clause, unit chains, duplicate literals,
tautologies, sparse variable IDs), CDCL heuristic flag combinations, and seeded random 3-SAT at the
phase transition `m ≈ 4.26 n` — then invokes the compiled formalized binaries:

* Every `SAT` verdict (exit `10`, `s SATISFIABLE`) is checked independently in Python: `v` lines
  terminate with a single `0`, contain no duplicate or contradictory variables, list exactly the
  variables occurring in the DIMACS formula in strictly increasing order within `[1, nvars]`, and
  satisfy every original clause.
* Every `UNSAT` verdict (exit `20`, `s UNSATISFIABLE`) writes an LRAT proof that is fed directly to
  the verified `lrat_check` executable, requiring exit `0` and exact output `s VERIFIED UNSAT`.
* Every formula with a mathematically known satisfiability status must match that status.
* Negative soundness controls corrupt genuine LRAT proofs (truncation, empty file, satisfiable
  formula substitution, dropped hint, nonexistent hint, flipped literal sign, use-after-delete,
  malformed bytes, invalid UTF-8 CNF) and verify that `lrat_check` rejects every single one.

Usage:
    lake build cdcl lrat_check
    python3 -B scripts/diff_test_sat.py --random 60 --seed 42
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CDCL = ROOT / ".lake/build/bin/cdcl"
DEFAULT_LRAT_CHECK = ROOT / ".lake/build/bin/lrat_check"


@dataclass(frozen=True)
class CnfInstance:
    """A DIMACS CNF benchmark with optional known satisfiability (`True`, `False`, or `None`)."""

    name: str
    family: str
    nvars: int
    clauses: tuple[tuple[int, ...], ...]
    expected_sat: bool | None = None
    cdcl_flags: tuple[str, ...] = ()

    def to_dimacs(self) -> str:
        header = f"c {self.name} ({self.family})\np cnf {self.nvars} {len(self.clauses)}\n"
        body = "".join(
            (" ".join(str(lit) for lit in clause) + " 0\n") if clause else "0\n"
            for clause in self.clauses
        )
        return header + body

    def occurring_vars(self) -> list[int]:
        return sorted({abs(lit) for clause in self.clauses for lit in clause})


# --- Formula generators --------------------------------------------------------------------------


def pigeonhole(pigeons: int, holes: int) -> CnfInstance:
    """`PHP(pigeons, holes)`: SAT iff `pigeons <= holes`."""

    def var(i: int, j: int) -> int:
        return i * holes + j + 1

    clauses: list[tuple[int, ...]] = []
    # Every pigeon enters at least one hole.
    for i in range(pigeons):
        clauses.append(tuple(var(i, j) for j in range(holes)))
    # No two distinct pigeons share a hole.
    for j in range(holes):
        for i1 in range(pigeons):
            for i2 in range(i1 + 1, pigeons):
                clauses.append((-var(i1, j), -var(i2, j)))
    return CnfInstance(
        name=f"php_{pigeons}_{holes}",
        family="pigeonhole",
        nvars=pigeons * holes,
        clauses=tuple(clauses),
        expected_sat=(pigeons <= holes),
    )


def tseitin(
    graph_name: str,
    n_vertices: int,
    edges: list[tuple[int, int]],
    charges: list[int],
) -> CnfInstance:
    """Tseitin parity formula on a connected graph: SAT iff `sum(charges) % 2 == 0`."""
    if len(charges) != n_vertices or any(c not in (0, 1) for c in charges):
        raise ValueError("invalid vertex charges")
    incident: list[list[int]] = [[] for _ in range(n_vertices)]
    for edge_idx, (u, v) in enumerate(edges, start=1):
        if u == v or not (0 <= u < n_vertices and 0 <= v < n_vertices):
            raise ValueError(f"invalid edge {(u, v)}")
        incident[u].append(edge_idx)
        incident[v].append(edge_idx)
    clauses: list[tuple[int, ...]] = []
    for v in range(n_vertices):
        inc = incident[v]
        charge = charges[v]
        # Forbid every assignment to `inc` whose parity differs from `charge`.
        for bits in itertools.product((0, 1), repeat=len(inc)):
            if sum(bits) % 2 != charge:
                clauses.append(tuple(-e if b == 1 else e for e, b in zip(inc, bits)))
    parity = sum(charges) % 2
    tag = "unsat" if parity == 1 else "sat"
    return CnfInstance(
        name=f"tseitin_{graph_name}_{tag}",
        family="tseitin",
        nvars=len(edges),
        clauses=tuple(clauses),
        expected_sat=(parity == 0),
    )


def graph_coloring(
    graph_name: str,
    n_vertices: int,
    edges: list[tuple[int, int]],
    k: int,
    *,
    expected_sat: bool,
) -> CnfInstance:
    """`k`-coloring of a simple graph."""

    def var(v: int, c: int) -> int:
        return v * k + c + 1

    clauses: list[tuple[int, ...]] = []
    for v in range(n_vertices):
        # At least one color per vertex.
        clauses.append(tuple(var(v, c) for c in range(k)))
        # At most one color per vertex.
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append((-var(v, c1), -var(v, c2)))
    # Adjacent vertices have distinct colors.
    for u, v in edges:
        for c in range(k):
            clauses.append((-var(u, c), -var(v, c)))
    return CnfInstance(
        name=f"color_{graph_name}_k{k}",
        family="coloring",
        nvars=n_vertices * k,
        clauses=tuple(clauses),
        expected_sat=expected_sat,
    )


def ordering_principle(n: int, *, require_predecessor: bool) -> CnfInstance:
    """Strict partial order on `n` elements. With `require_predecessor=True` every element must
    have a strict predecessor (UNSAT on finite nonempty sets); otherwise adds totality (SAT)."""
    if n < 2:
        raise ValueError("ordering_principle expects n >= 2")
    pair_var: dict[tuple[int, int], int] = {}
    for i in range(n):
        for j in range(n):
            if i != j:
                pair_var[(i, j)] = len(pair_var) + 1
    clauses: list[tuple[int, ...]] = []
    # Asymmetry: not (x_{i,j} and x_{j,i}).
    for i in range(n):
        for j in range(i + 1, n):
            clauses.append((-pair_var[(i, j)], -pair_var[(j, i)]))
            if not require_predecessor:
                clauses.append((pair_var[(i, j)], pair_var[(j, i)]))
    # Transitivity: x_{i,j} and x_{j,k} -> x_{i,k}.
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            for k in range(n):
                if k in (i, j):
                    continue
                clauses.append((-pair_var[(i, j)], -pair_var[(j, k)], pair_var[(i, k)]))
    if require_predecessor:
        for i in range(n):
            clauses.append(tuple(pair_var[(j, i)] for j in range(n) if j != i))
    kind = "unsat" if require_predecessor else "total_sat"
    return CnfInstance(
        name=f"gt_{n}_{kind}",
        family="ordering",
        nvars=len(pair_var),
        clauses=tuple(clauses),
        expected_sat=(not require_predecessor),
    )


def random_3sat(rng: random.Random, index: int, nvars: int, ratio: float = 4.26) -> CnfInstance:
    """Uniform random 3-SAT instance at clause/variable ratio `ratio`."""
    nclauses = max(1, round(ratio * nvars))
    clauses: list[tuple[int, ...]] = []
    for _ in range(nclauses):
        vs = rng.sample(range(1, nvars + 1), 3)
        clauses.append(tuple(v if rng.random() < 0.5 else -v for v in vs))
    return CnfInstance(
        name=f"rnd3sat_{index:03d}_n{nvars}_m{nclauses}",
        family="random_3sat",
        nvars=nvars,
        clauses=tuple(clauses),
        expected_sat=None,
    )


# --- Standard small graphs -----------------------------------------------------------------------


def cycle_edges(n: int) -> list[tuple[int, int]]:
    return [(i, (i + 1) % n) for i in range(n)]


def clique_edges(n: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def cube_edges() -> list[tuple[int, int]]:
    return [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]


def grid_edges(rows: int, cols: int) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if c + 1 < cols:
                edges.append((u, u + 1))
            if r + 1 < rows:
                edges.append((u, u + cols))
    return edges


def petersen_edges() -> list[tuple[int, int]]:
    outer = [(i, (i + 1) % 5) for i in range(5)]
    inner = [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    spokes = [(i, 5 + i) for i in range(5)]
    return outer + inner + spokes


def mycielski_step(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    """Mycielskian of a triangle-free graph: stays triangle-free and increments chromatic number."""
    out = list(edges)
    apex = 2 * n
    for u, v in edges:
        out.append((u, n + v))
        out.append((v, n + u))
    for i in range(n):
        out.append((n + i, apex))
    return 2 * n + 1, out


def structured_corpus() -> list[CnfInstance]:
    """Full deterministic structured + boundary + solver-flag corpus."""
    insts: list[CnfInstance] = []

    # 1. Pigeonhole PHP(n+1, n) UNSAT and PHP(n, n) SAT.
    for n in (1, 2, 3, 4, 5):
        insts.append(pigeonhole(n + 1, n))
        insts.append(pigeonhole(n, n))

    # 2. Tseitin parity formulas (both UNSAT odd-charge and SAT even-charge).
    graphs: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("c5", 5, cycle_edges(5)),
        ("c7", 7, cycle_edges(7)),
        ("k4", 4, clique_edges(4)),
        ("k5", 5, clique_edges(5)),
        ("cube", 8, cube_edges()),
        ("grid3x3", 9, grid_edges(3, 3)),
        ("petersen", 10, petersen_edges()),
    ]
    for gname, nv, gedges in graphs:
        odd = [1] + [0] * (nv - 1)
        even = [1, 1] + [0] * (nv - 2)
        insts.append(tseitin(gname, nv, gedges, odd))
        insts.append(tseitin(gname, nv, gedges, even))

    # 3. Graph k-coloring (cliques, cycles, Petersen, and triangle-free Grötzsch graph M_4).
    for n in (3, 4, 5):
        insts.append(graph_coloring(f"k{n}", n, clique_edges(n), n - 1, expected_sat=False))
        insts.append(graph_coloring(f"k{n}", n, clique_edges(n), n, expected_sat=True))
    insts.append(graph_coloring("c5", 5, cycle_edges(5), 2, expected_sat=False))
    insts.append(graph_coloring("c5", 5, cycle_edges(5), 3, expected_sat=True))
    insts.append(graph_coloring("c6", 6, cycle_edges(6), 2, expected_sat=True))
    insts.append(graph_coloring("c7", 7, cycle_edges(7), 2, expected_sat=False))
    insts.append(graph_coloring("petersen", 10, petersen_edges(), 2, expected_sat=False))
    insts.append(graph_coloring("petersen", 10, petersen_edges(), 3, expected_sat=True))
    # Grötzsch graph M_4 = Mycielski(C_5): 11 vertices, 20 edges, chromatic number 4.
    m4_n, m4_edges = mycielski_step(5, cycle_edges(5))
    insts.append(graph_coloring("grotzsch_m4", m4_n, m4_edges, 3, expected_sat=False))
    insts.append(graph_coloring("grotzsch_m4", m4_n, m4_edges, 4, expected_sat=True))

    # 4. Ordering principles GT(n).
    for n in (2, 3, 4, 5):
        insts.append(ordering_principle(n, require_predecessor=True))
        insts.append(ordering_principle(n, require_predecessor=False))

    # 5. Boundary DIMACS clauses (empty, units, duplicates, tautologies, sparse variables).
    chain_n = 20
    chain_implications = tuple((-i, i + 1) for i in range(1, chain_n))
    insts.extend([
        CnfInstance("empty_0vars", "boundary", 0, (), expected_sat=True),
        CnfInstance("empty_5vars", "boundary", 5, (), expected_sat=True),
        CnfInstance("single_empty_clause", "boundary", 0, ((),), expected_sat=False),
        CnfInstance(
            "embedded_empty_clause",
            "boundary",
            3,
            ((1, 2), (), (-2, 3)),
            expected_sat=False,
        ),
        CnfInstance("single_pos_unit", "boundary", 1, ((1,),), expected_sat=True),
        CnfInstance("single_neg_unit", "boundary", 1, ((-1,),), expected_sat=True),
        CnfInstance("contradictory_units", "boundary", 1, ((1,), (-1,)), expected_sat=False),
        CnfInstance(
            "unit_chain_sat",
            "boundary",
            chain_n,
            ((1,), *chain_implications),
            expected_sat=True,
        ),
        CnfInstance(
            "unit_chain_unsat",
            "boundary",
            chain_n,
            ((1,), *chain_implications, (-chain_n,)),
            expected_sat=False,
        ),
        CnfInstance(
            "duplicate_literals_sat",
            "boundary",
            3,
            ((1, 1, 1), (-1, 2, 2, -1), (-2, -3, -3)),
            expected_sat=True,
        ),
        CnfInstance(
            "duplicate_literals_unsat",
            "boundary",
            2,
            ((1, 1, 2, 2), (1, -2, -2), (-1, -1, 2), (-1, -2, -1, -2)),
            expected_sat=False,
        ),
        CnfInstance(
            "tautological_clauses_sat",
            "boundary",
            3,
            ((1, -1), (2, 3, -2), (-3,)),
            expected_sat=True,
        ),
        CnfInstance(
            "tautological_with_unsat_core",
            "boundary",
            3,
            ((1, -1), (2, 3), (2, -3), (-2, 3), (-2, -3), (3, -3)),
            expected_sat=False,
        ),
        CnfInstance(
            "sparse_vars_sat",
            "boundary",
            1000,
            ((7, 500), (-500, 1000), (-7, 1000)),
            expected_sat=True,
        ),
        CnfInstance(
            "sparse_vars_unsat",
            "boundary",
            1000,
            ((7, 1000), (7, -1000), (-7, 1000), (-7, -1000)),
            expected_sat=False,
        ),
    ])

    # 6. CDCL solver option-flag coverage on both UNSAT and SAT.
    base_unsat = pigeonhole(4, 3)
    base_sat = graph_coloring("petersen", 10, petersen_edges(), 3, expected_sat=True)
    for flag in (
        "--no-vsids",
        "--no-phase",
        "--no-restarts",
        "--no-reduce",
        "--keep-input",
        "--ccmin=0",
        "--ccmin=1",
        "--ccmin=2",
        "--check",
    ):
        clean = flag.lstrip("-").replace("=", "")
        insts.append(
            CnfInstance(
                f"flag_{clean}_unsat",
                "cdcl_flags",
                base_unsat.nvars,
                base_unsat.clauses,
                expected_sat=False,
                cdcl_flags=(flag,),
            )
        )
        insts.append(
            CnfInstance(
                f"flag_{clean}_sat",
                "cdcl_flags",
                base_sat.nvars,
                base_sat.clauses,
                expected_sat=True,
                cdcl_flags=(flag,),
            )
        )

    return insts


def random_3sat_corpus(count: int, seed: int) -> list[CnfInstance]:
    rng = random.Random(seed)
    sizes = (12, 16, 20, 24, 30)
    return [random_3sat(rng, i, sizes[i % len(sizes)]) for i in range(count)]


# --- Independent SAT model verifier --------------------------------------------------------------


def parse_cdcl_output(stdout: str) -> tuple[str | None, list[int]]:
    """Extract the `s` status line and flattened `v`-line integer tokens from `cdcl` stdout."""
    status: str | None = None
    v_tokens: list[int] = []
    for line in stdout.splitlines():
        if line.startswith("c ") or line == "c" or not line.strip():
            continue
        if line.startswith("s "):
            if status is not None:
                raise ValueError(f"duplicate status line: {line!r}")
            status = line.strip()
        elif line.startswith("v ") or line == "v":
            v_tokens.extend(int(tok) for tok in line.split()[1:])
        else:
            raise ValueError(f"unexpected output line from cdcl: {line!r}")
    return status, v_tokens


def verify_sat_model(
    tokens: list[int], nvars: int, clauses: tuple[tuple[int, ...], ...]
) -> tuple[bool, str]:
    """Independently check that `tokens` is a legitimate, complete satisfying assignment."""
    if not tokens or tokens[-1] != 0:
        return False, "model does not terminate with 0"
    lits = tokens[:-1]
    if any(lit == 0 for lit in lits):
        return False, "unexpected interior 0 in v-lines"
    abs_vars = [abs(lit) for lit in lits]
    if any(v < 1 or v > nvars for v in abs_vars):
        return False, f"literal variable outside header range [1, {nvars}]"
    # No duplicate or contradictory assignments; cdcl guarantees strictly increasing variable IDs.
    if abs_vars != sorted(set(abs_vars)):
        return False, "variables in model are duplicated, contradictory, or not strictly increasing"
    expected_vars = sorted({abs(lit) for clause in clauses for lit in clause})
    if abs_vars != expected_vars:
        return False, f"model variables {abs_vars} != occurring variables {expected_vars}"
    true_lits = set(lits)
    for idx, clause in enumerate(clauses, start=1):
        if not any(lit in true_lits for lit in clause):
            return False, f"clause #{idx} {clause} is falsified by returned model"
    return True, "ok"


# --- LRAT certificate corruption helpers for negative soundness controls -------------------------


def negative_lrat_controls(
    lrat_check_bin: Path,
    workdir: Path,
    sample_cnf: CnfInstance | None,
    sample_lrat: str | None,
    timeout: float,
) -> tuple[int, list[str]]:
    """Verify `lrat_check` rejects corrupted LRAT proofs and passes `scripts/lrat_check_test.sh`."""
    failures: list[str] = []
    checks = 0

    def run_check(label: str, cnf_bytes: bytes, lrat_bytes: bytes, want_rc: int, want_prefix: str) -> None:
        nonlocal checks
        checks += 1
        cpath = workdir / f"ctrl_{checks}.cnf"
        ppath = workdir / f"ctrl_{checks}.lrat"
        cpath.write_bytes(cnf_bytes)
        ppath.write_bytes(lrat_bytes)
        proc = subprocess.run(
            [str(lrat_check_bin), str(cpath), str(ppath)],
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        out = proc.stdout.strip()
        if proc.returncode != want_rc or not out.startswith(want_prefix):
            failures.append(
                f"lrat_control/{label}: rc={proc.returncode} (want {want_rc}), "
                f"stdout={out!r} (want prefix {want_prefix!r})"
            )

    if sample_cnf is None or sample_lrat is None:
        failures.append(
            "lrat_control/php_3_2_prerequisite: missing php_3_2 proof from structured corpus"
        )
    else:
        cnf_bytes = sample_cnf.to_dimacs().encode("utf-8")
        proof_lines = [ln for ln in sample_lrat.splitlines() if ln.strip()]
        # 1. Empty proof file on UNSAT formula.
        run_check("empty_proof", cnf_bytes, b"", 1, "s REJECTED")
        # 2. Truncated proof (drop final empty-clause derivation).
        truncated = (
            ("\n".join(proof_lines[:-1]) + "\n").encode("utf-8") if len(proof_lines) > 1 else b""
        )
        run_check("truncated_no_empty_clause", cnf_bytes, truncated, 1, "s REJECTED")
        # 3. Replay genuine proof on a satisfiable subformula (drop last clause of PHP(3, 2)).
        sat_sub = CnfInstance(
            "sat_subformula", "control", sample_cnf.nvars, sample_cnf.clauses[:-1]
        ).to_dimacs().encode("utf-8")
        run_check(
            "proof_on_satisfiable_subformula", sat_sub, sample_lrat.encode("utf-8"), 1, "s REJECTED"
        )

    # Targeted step-level corruptions on a 4-clause UNSAT formula over 2 variables.
    f4_cnf = b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
    run_check(
        "dropped_rup_hint",
        f4_cnf,
        b"5 1 0 1 0\n6 2 0 5 3 0\n7 0 5 6 4 0\n",
        1,
        "s REJECTED",
    )
    run_check(
        "nonexistent_hint_id",
        f4_cnf,
        b"5 1 0 1 99 0\n6 2 0 5 3 0\n7 0 5 6 4 0\n",
        1,
        "s REJECTED",
    )
    run_check(
        "flipped_derived_literal",
        f4_cnf,
        b"5 -1 0 1 2 0\n6 2 0 5 3 0\n7 0 5 6 4 0\n",
        1,
        "s REJECTED",
    )
    run_check(
        "use_after_delete",
        f4_cnf,
        b"5 1 0 1 2 0\n5 d 5 0\n6 2 0 5 3 0\n7 0 5 6 4 0\n",
        1,
        "s REJECTED",
    )
    run_check(
        "corrupted_rat_missing_resolvent",
        f4_cnf,
        b"5 3 0 0\n6 -3 1 0 -5 1 0\n7 1 0 6 5 0\n8 0 7 3 4 0\n",
        1,
        "s REJECTED",
    )
    run_check("syntactic_garbage_lrat", f4_cnf, b"not an lrat proof at all\n", 1, "s REJECTED")

    # Standalone text/binary RAT, CaDiCaL binary, invalid-UTF-8 and CLI exit-code checks live in
    # `scripts/lrat_check_test.sh`; delegate to it rather than duplicating its fixtures.
    checks += 1
    standalone = subprocess.run(
        ["bash", str(ROOT / "scripts/lrat_check_test.sh"), str(lrat_check_bin.resolve())],
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if standalone.returncode != 0:
        failures.append(
            f"lrat_control/lrat_check_test_sh: rc={standalone.returncode}: "
            f"{standalone.stdout.strip()} {standalone.stderr.strip()}"
        )

    return checks, failures


# --- Main suite runner ---------------------------------------------------------------------------


@dataclass
class SatSuiteReport:
    total_instances: int = 0
    structured_instances: int = 0
    random_instances: int = 0
    sat_verified: int = 0
    unsat_lrat_verified: int = 0
    lrat_controls: int = 0
    elapsed_s: float = 0.0
    by_family: dict[str, dict[str, int]] = field(default_factory=dict)
    failures: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.failures


def run_suite(
    cdcl_bin: Path,
    lrat_check_bin: Path,
    *,
    random_count: int = 60,
    seed: int = 42,
    timeout: float = 60.0,
) -> SatSuiteReport:
    start = time.monotonic()
    report = SatSuiteReport()
    structured = structured_corpus()
    rnd = random_3sat_corpus(random_count, seed)
    instances = structured + rnd
    report.structured_instances = len(structured)
    report.random_instances = len(rnd)
    report.total_instances = len(instances)

    php32_instance: CnfInstance | None = None
    php32_proof: str | None = None

    with tempfile.TemporaryDirectory(prefix="cslib-diff-sat-") as tmp:
        workdir = Path(tmp)
        for idx, inst in enumerate(instances):
            fam_stats = report.by_family.setdefault(inst.family, {"sat": 0, "unsat": 0})
            cnf_path = workdir / f"f_{idx}.cnf"
            lrat_path = workdir / f"f_{idx}.lrat"
            cnf_path.write_text(inst.to_dimacs(), encoding="utf-8")

            cmd = [str(cdcl_bin), *inst.cdcl_flags, str(cnf_path), str(lrat_path)]
            try:
                proc = subprocess.run(
                    cmd, capture_output=True, text=True, timeout=timeout, check=False
                )
            except subprocess.TimeoutExpired:
                report.failures.append(f"{inst.name}: cdcl timed out after {timeout}s")
                continue

            try:
                status_line, v_tokens = parse_cdcl_output(proc.stdout)
            except ValueError as exc:
                report.failures.append(f"{inst.name}: malformed cdcl output: {exc}")
                continue

            if proc.returncode == 10:
                if status_line != "s SATISFIABLE":
                    report.failures.append(
                        f"{inst.name}: exit 10 but status line {status_line!r}"
                    )
                    continue
                if inst.expected_sat is False:
                    report.failures.append(
                        f"{inst.name}: SOUNDNESS FAILURE — cdcl returned SAT on known UNSAT!"
                    )
                    continue
                ok, reason = verify_sat_model(v_tokens, inst.nvars, inst.clauses)
                if not ok:
                    report.failures.append(f"{inst.name}: INVALID SAT MODEL — {reason}")
                    continue
                report.sat_verified += 1
                fam_stats["sat"] += 1

            elif proc.returncode == 20:
                if status_line != "s UNSATISFIABLE":
                    report.failures.append(
                        f"{inst.name}: exit 20 but status line {status_line!r}"
                    )
                    continue
                if v_tokens:
                    report.failures.append(f"{inst.name}: unexpected v-lines on UNSAT output")
                    continue
                if inst.expected_sat is True:
                    report.failures.append(
                        f"{inst.name}: SOUNDNESS FAILURE — cdcl returned UNSAT on known SAT!"
                    )
                    continue
                if not lrat_path.is_file():
                    report.failures.append(f"{inst.name}: cdcl did not write LRAT file")
                    continue
                chk = subprocess.run(
                    [str(lrat_check_bin), str(cnf_path), str(lrat_path)],
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                    check=False,
                )
                if chk.returncode != 0 or chk.stdout.strip() != "s VERIFIED UNSAT":
                    report.failures.append(
                        f"{inst.name}: lrat_check REJECTED cdcl proof "
                        f"(rc={chk.returncode}, out={chk.stdout.strip()!r}, err={chk.stderr.strip()!r})"
                    )
                    continue
                if inst.name == "php_3_2":
                    php32_instance = inst
                    php32_proof = lrat_path.read_text(encoding="utf-8")
                report.unsat_lrat_verified += 1
                fam_stats["unsat"] += 1

            else:
                report.failures.append(
                    f"{inst.name}: unexpected cdcl exit {proc.returncode}: "
                    f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
                )

            for p in (cnf_path, lrat_path):
                if p.exists():
                    p.unlink()

        ctrl_count, ctrl_failures = negative_lrat_controls(
            lrat_check_bin, workdir, php32_instance, php32_proof, timeout
        )
        report.lrat_controls = ctrl_count
        report.failures.extend(ctrl_failures)

    report.elapsed_s = time.monotonic() - start
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run verified SAT (`cdcl`) + LRAT (`lrat_check`) differential regression suite."
    )
    parser.add_argument(
        "--cdcl",
        type=Path,
        default=DEFAULT_CDCL,
        help=f"path to compiled cdcl binary (default: {DEFAULT_CDCL.relative_to(ROOT)})",
    )
    parser.add_argument(
        "--lrat-check",
        type=Path,
        default=DEFAULT_LRAT_CHECK,
        help=f"path to compiled lrat_check binary (default: {DEFAULT_LRAT_CHECK.relative_to(ROOT)})",
    )
    parser.add_argument(
        "--random",
        type=int,
        default=60,
        help="number of seeded random 3-SAT instances at m ≈ 4.26n (default: 60)",
    )
    parser.add_argument("--seed", type=int, default=42, help="PRNG seed (default: 42)")
    parser.add_argument(
        "--timeout",
        type=float,
        default=60.0,
        help="per-instance timeout in seconds (default: 60)",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON summary")
    args = parser.parse_args(argv)

    for label, path in (("cdcl", args.cdcl), ("lrat_check", args.lrat_check)):
        if not path.is_file():
            print(
                f"diff_test_sat: {label} binary not found at {path}; "
                "run `lake build cdcl lrat_check` first",
                file=sys.stderr,
            )
            return 2

    report = run_suite(
        args.cdcl,
        args.lrat_check,
        random_count=args.random,
        seed=args.seed,
        timeout=args.timeout,
    )

    if args.json:
        print(
            json.dumps(
                {
                    "status": "ok" if report.ok else "failed",
                    "seed": args.seed,
                    "totalInstances": report.total_instances,
                    "structuredInstances": report.structured_instances,
                    "randomInstances": report.random_instances,
                    "satModelsVerified": report.sat_verified,
                    "unsatLratVerified": report.unsat_lrat_verified,
                    "lratControls": report.lrat_controls,
                    "byFamily": report.by_family,
                    "elapsedSeconds": round(report.elapsed_s, 3),
                    "failures": report.failures,
                },
                indent=2,
            )
        )
    else:
        verdict = "PASS" if report.ok else "FAIL"
        print(
            f"{verdict}: {report.total_instances} CNF instances "
            f"({report.structured_instances} structured + {report.random_instances} random 3-SAT, "
            f"seed={args.seed}): {report.sat_verified} SAT models independently verified, "
            f"{report.unsat_lrat_verified} UNSAT LRAT certificates accepted by lrat_check, "
            f"{report.lrat_controls} LRAT soundness controls (incl. lrat_check_test.sh) passed "
            f"in {report.elapsed_s:.2f}s"
        )
        for failure in report.failures:
            print(f"  FAIL: {failure}", file=sys.stderr)

    return 0 if report.ok else 1


if __name__ == "__main__":
    sys.exit(main())
