#!/usr/bin/env python3
"""Unit and live integration tests for `scripts/diff_test_sat.py`."""

from __future__ import annotations

import importlib.util
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT_DIR = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("diff_test_sat", SCRIPT_DIR / "diff_test_sat.py")
assert SPEC is not None and SPEC.loader is not None
sat = importlib.util.module_from_spec(SPEC)
sys.modules["diff_test_sat"] = sat
SPEC.loader.exec_module(sat)


def brute_force_sat(inst: sat.CnfInstance) -> bool:
    """Exact truth-table satisfiability oracle for small formulas."""
    vs = inst.occurring_vars()
    assert len(vs) <= 12
    for bits in itertools.product((False, True), repeat=len(vs)):
        true_lits = {v if b else -v for v, b in zip(vs, bits)}
        if all(any(lit in true_lits for lit in clause) for clause in inst.clauses):
            return True
    return False


class GeneratorAndVerifierTests(unittest.TestCase):
    def test_structured_generators_match_brute_force_truth_tables(self) -> None:
        small_instances = [
            sat.pigeonhole(2, 1),
            sat.pigeonhole(2, 2),
            sat.pigeonhole(3, 2),
            sat.pigeonhole(3, 3),
            sat.tseitin("c5", 5, sat.cycle_edges(5), [1, 0, 0, 0, 0]),
            sat.tseitin("c5", 5, sat.cycle_edges(5), [1, 1, 0, 0, 0]),
            sat.tseitin("k4", 4, sat.clique_edges(4), [1, 1, 1, 0]),
            sat.tseitin("k4", 4, sat.clique_edges(4), [1, 1, 1, 1]),
            sat.graph_coloring("k3", 3, sat.clique_edges(3), 2, expected_sat=False),
            sat.graph_coloring("k3", 3, sat.clique_edges(3), 3, expected_sat=True),
            sat.graph_coloring("c5", 5, sat.cycle_edges(5), 2, expected_sat=False),
            sat.ordering_principle(3, require_predecessor=True),
            sat.ordering_principle(3, require_predecessor=False),
        ]
        for inst in small_instances:
            with self.subTest(name=inst.name):
                self.assertEqual(brute_force_sat(inst), inst.expected_sat)
                text = inst.to_dimacs()
                self.assertIn(f"p cnf {inst.nvars} {len(inst.clauses)}\n", text)

    def test_model_verifier_accepts_valid_and_rejects_malformed_models(self) -> None:
        clauses = ((1, 2), (-1, 3), (-2, 3))
        self.assertEqual(sat.verify_sat_model([1, -2, 3, 0], 3, clauses), (True, "ok"))
        # Empty formula has model `v 0`.
        self.assertEqual(sat.verify_sat_model([0], 5, ()), (True, "ok"))
        # Sparse variables: only occurring vars appear, in strictly increasing order.
        sparse = ((7, 500), (-7, 500))
        self.assertEqual(sat.verify_sat_model([-7, 500, 0], 1000, sparse), (True, "ok"))

        bad_models = [
            ("missing_terminator", [1, -2, 3], 3, clauses),
            ("interior_zero", [1, 0, 3, 0], 3, clauses),
            ("out_of_range", [1, -2, 4, 0], 3, clauses),
            ("contradictory", [1, -1, -2, 3, 0], 3, clauses),
            ("unsorted_vars", [3, 1, -2, 0], 3, clauses),
            ("missing_occurring_var", [1, 3, 0], 3, clauses),
            ("extra_non_occurring_var", [1, -2, 3, 4, 0], 4, clauses),
            ("falsified_clause", [1, 2, -3, 0], 3, clauses),
        ]
        for label, tokens, nvars, cls in bad_models:
            with self.subTest(label=label):
                ok, _ = sat.verify_sat_model(tokens, nvars, cls)
                self.assertFalse(ok)

    def test_parse_cdcl_output(self) -> None:
        status, toks = sat.parse_cdcl_output(
            "c stats line\ns SATISFIABLE\nv 1 -2\nv 3 0\n"
        )
        self.assertEqual(status, "s SATISFIABLE")
        self.assertEqual(toks, [1, -2, 3, 0])
        with self.assertRaises(ValueError):
            sat.parse_cdcl_output("s SATISFIABLE\ns UNSATISFIABLE\n")
        with self.assertRaises(ValueError):
            sat.parse_cdcl_output("unexpected line\n")

    def test_random_3sat_determinism_and_well_formedness(self) -> None:
        a = sat.random_3sat_corpus(20, seed=42)
        b = sat.random_3sat_corpus(20, seed=42)
        c = sat.random_3sat_corpus(20, seed=43)
        self.assertEqual(a, b)
        self.assertNotEqual(a, c)
        for inst in a:
            for clause in inst.clauses:
                self.assertEqual(len(clause), 3)
                self.assertEqual(len({abs(x) for x in clause}), 3)
                self.assertTrue(all(1 <= abs(x) <= inst.nvars for x in clause))

    def test_cli_reports_missing_binary_with_exit_code_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "missing_cdcl"
            proc = subprocess.run(
                [sys.executable, "-B", str(SCRIPT_DIR / "diff_test_sat.py"), "--cdcl", str(missing)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertIn("cdcl", proc.stderr)


@unittest.skipUnless(
    sat.DEFAULT_CDCL.is_file() and sat.DEFAULT_LRAT_CHECK.is_file(),
    "cdcl and lrat_check binaries not built",
)
class LiveSatLratDifferentialTests(unittest.TestCase):
    def test_live_cdcl_and_lrat_check_suite(self) -> None:
        report = sat.run_suite(
            sat.DEFAULT_CDCL, sat.DEFAULT_LRAT_CHECK, random_count=12, seed=7, timeout=30.0
        )
        self.assertTrue(report.ok, "\n".join(report.failures))
        self.assertGreater(report.sat_verified, 20)
        self.assertGreater(report.unsat_lrat_verified, 20)
        self.assertEqual(report.lrat_controls, 10)

    def test_missing_php32_proof_records_failure_without_subprocess_crash(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            checks, failures = sat.negative_lrat_controls(
                sat.DEFAULT_LRAT_CHECK, Path(tmp), None, None, timeout=15.0
            )
        self.assertEqual(checks, 7)
        self.assertEqual(len(failures), 1)
        self.assertIn("php_3_2_prerequisite", failures[0])


if __name__ == "__main__":
    unittest.main()
