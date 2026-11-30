#!/usr/bin/env python3
"""Unit and live integration tests for `scripts/diff_test_sql.py`."""

from __future__ import annotations

from collections import Counter
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT_DIR = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("diff_test_sql", SCRIPT_DIR / "diff_test_sql.py")
assert SPEC is not None and SPEC.loader is not None
dts = importlib.util.module_from_spec(SPEC)
sys.modules["diff_test_sql"] = dts
SPEC.loader.exec_module(dts)


class BagAndTranslationTests(unittest.TestCase):
    def test_tagged_bag_distinguishes_bool_int_text_and_null(self) -> None:
        # In Python `True == 1` and `False == 0`; tagged cells must never conflate them.
        b_bool = dts.bag_from_json_rows([[True], [False], [None], [True]], ["bool"])
        b_int = dts.bag_from_json_rows([[1], [0], [None], [1]], ["int"])
        b_text = dts.bag_from_json_rows([["1"], ["0"], [None], ["1"]], ["text"])
        self.assertNotEqual(b_bool, b_int)
        self.assertNotEqual(b_int, b_text)
        self.assertNotEqual(b_bool, b_text)
        # Reordered rows produce identical multisets.
        b_reordered = dts.bag_from_json_rows([[None], [True], [True], [False]], ["bool"])
        self.assertEqual(b_bool, b_reordered)
        # SQLite's 0/1 booleans match JSON booleans under a `bool` schema.
        b_sqlite = dts.bag_from_sqlite_rows([(0,), (1,), (None,), (1,)], ["bool"])
        self.assertEqual(b_bool, b_sqlite)

    def test_tag_sqlite_cell_rejects_overflow_float_and_non_boolean_int(self) -> None:
        with self.assertRaises(ValueError):
            dts.tag_sqlite_cell(1.5, "int")
        with self.assertRaises(ValueError):
            dts.tag_sqlite_cell(2, "bool")
        with self.assertRaises(ValueError):
            dts.tag_sqlite_cell(123, "text")

    def test_nested_unary_minus_does_not_emit_sql_comment(self) -> None:
        expr = dts.e_un("neg", dts.e_un("neg", dts.e_col(0)))
        sql = dts.expr_to_sql(expr, ['"t"."c0"'], [dts.make_col("x", "int")])
        self.assertNotIn("--", sql)

    def test_column_name_resolution_handles_qualifiers_and_ambiguity(self) -> None:
        cols = [dts.make_col("id", "int", "r"), dts.make_col("id", "int", "s")]
        self.assertEqual(dts.resolve_column_py(cols, "r", "id"), 0)
        self.assertEqual(dts.resolve_column_py(cols, "s", "id"), 1)
        with self.assertRaisesRegex(ValueError, "ambiguousColumn"):
            dts.resolve_column_py(cols, None, "id")
        with self.assertRaisesRegex(ValueError, "unknownColumn"):
            dts.resolve_column_py(cols, "r", "missing")

    def test_int64_bounds_tagged_ints_and_nul_rejection(self) -> None:
        self.assertIn("9223372036854775807", dts.datum_to_sql(-(1 << 63)))
        self.assertEqual(dts.datum_to_sql({"int": "-42"}), "(-42)")
        for bad in (
            1 << 63,
            {"int": True},
            {"int": 42},
            {"int": "1_0"},
            {"int": "1", "extra": 2},
            {"bool": "no"},
            {"null": True},
            {"string": "x"},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                dts.datum_to_sql(bad)
        with self.assertRaises(ValueError):
            dts.quote_sql_string("a\x00b")

    def test_curated_corpus_executes_in_sqlite_with_expected_semantics(self) -> None:
        by_name = {c.name: c for c in dts.curated_cases()}
        self.assertGreaterEqual(len(by_name), 25)
        for case in by_name.values():
            rows = dts.execute_sqlite(case.spec)
            self.assertIsInstance(rows, list, case.name)

        # Excluded middle drops the 3 rows where `a IS NULL` out of 9 rows in the 3x3 table.
        self.assertEqual(len(dts.execute_sqlite(by_name["kleene_excluded_middle_where"].spec)), 6)
        # `WHERE x NOT IN (0, NULL)` returns 0 rows because `0 -> FALSE` and non-zero -> `UNKNOWN`.
        self.assertEqual(len(dts.execute_sqlite(by_name["where_not_in_with_null_is_empty"].spec)), 0)
        # Equijoin on `r.k = s.k`: key 1 appears 3x in r and 2x in s (6), key 2 1x1 (1), NULL 0 -> 7.
        self.assertEqual(len(dts.execute_sqlite(by_name["equijoin_dup_and_null_keys"].spec)), 7)
        # Self-equijoin of r on k: F_2([1, 1, 1, 2, 4]) = 9 + 1 + 1 = 11 (2 NULL rows excluded).
        self.assertEqual(len(dts.execute_sqlite(by_name["self_equijoin_f2_moment"].spec)), 11)
        # Empty table skips evaluating `WHERE 1 / 0 = 1` and returns 0 rows.
        self.assertEqual(len(dts.execute_sqlite(by_name["empty_table_skips_div_by_zero"].spec)), 0)
        # DISTINCT deduplicates duplicate NULL rows: 9 input rows collapse to 5 distinct rows.
        self.assertEqual(len(dts.execute_sqlite(by_name["distinct_dedups_null_tuples"].spec)), 5)
        # Bag projection without DISTINCT keeps all 9 rows.
        proj_rows = dts.execute_sqlite(by_name["bag_preserves_duplicates_on_project"].spec)
        self.assertEqual(len(proj_rows), 9)
        self.assertEqual(Counter(proj_rows)[("x", 1)], 4)

    def test_seeded_random_generator_is_deterministic_and_sqlite_valid(self) -> None:
        first = dts.generate_random_cases(40, seed=7)
        second = dts.generate_random_cases(40, seed=7)
        other = dts.generate_random_cases(40, seed=8)
        self.assertEqual(first, second)
        self.assertNotEqual(first, other)
        for case in first:
            rows = dts.execute_sqlite(case.spec)
            for row in rows:
                for cell in row:
                    # Ensure integer arithmetic stays within signed 64-bit range (never REAL).
                    self.assertNotIsInstance(cell, float, case.name)

    def test_cli_reports_missing_binary_with_exit_code_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "nonexistent_sql_eval"
            proc = subprocess.run(
                [sys.executable, "-B", str(SCRIPT_DIR / "diff_test_sql.py"), "--sql-eval", str(missing)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertIn("sql_eval", proc.stderr)


@unittest.skipUnless(dts.DEFAULT_SQL_EVAL.is_file(), "sql_eval binary not built")
class LiveSqlEvalDifferentialTests(unittest.TestCase):
    def test_help_and_file_input_modes(self) -> None:
        help_proc = subprocess.run(
            [str(dts.DEFAULT_SQL_EVAL), "--help"], capture_output=True, text=True, check=False
        )
        self.assertEqual(help_proc.returncode, 0)
        self.assertIn("usage: sql_eval", help_proc.stdout)

        sample = dts.curated_cases()[0]
        with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8") as fh:
            json.dump(sample.spec, fh)
            fh.flush()
            file_proc = subprocess.run(
                [str(dts.DEFAULT_SQL_EVAL), "--simplify", "--join-size", fh.name],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(file_proc.returncode, 0, file_proc.stderr)
            out = json.loads(file_proc.stdout)
            _, _, err = dts.verify_one_result(sample, 0, out)
            self.assertIsNone(err)

    def test_simplify_changed_flag_and_join_size_gating(self) -> None:
        by_name = {c.name: c for c in dts.curated_cases()}
        # Sugared but already-simplified queries (`eq_cols`, implicit cross join, `col_name`, alias)
        # must report `changed = False`, and `--simplify` alone must omit `equijoinSizes`.
        for name in (
            "equijoin_dup_and_null_keys",
            "cross_join_bag_product",
            "three_way_join_shadowed_column_names",
        ):
            with self.subTest(unchanged=name):
                code, out, err = dts.invoke_sql_eval(
                    dts.DEFAULT_SQL_EVAL, by_name[name].spec, simplify=True, join_size=False
                )
                self.assertEqual(code, 0, err)
                self.assertIs(out["simplified"]["changed"], False)
                self.assertNotIn("equijoinSizes", out)
        # Genuinely simplified query and expression report `changed = True`.
        code, out, err = dts.invoke_sql_eval(
            dts.DEFAULT_SQL_EVAL,
            by_name["fuse_stacked_projections_and_push_where"].spec,
            simplify=True,
            join_size=False,
        )
        self.assertEqual(code, 0, err)
        self.assertIs(out["simplified"]["changed"], True)

        for changed_expected, expr in (
            (True, dts.e_bin("add", dts.e_col(0), dts.e_lit(0))),
            (False, dts.e_col(0)),
        ):
            code, out, err = dts.invoke_sql_eval(
                dts.DEFAULT_SQL_EVAL,
                {"context": ["int"], "row": [7], "expr": expr},
                simplify=True,
                join_size=False,
            )
            self.assertEqual(code, 0, err)
            self.assertIs(out["simplified"]["changed"], changed_expected)
            self.assertEqual(out["value"], 7)

    def test_live_differential_suite_against_sqlite(self) -> None:
        report = dts.run_suite(dts.DEFAULT_SQL_EVAL, random_count=50, seed=99)
        self.assertTrue(report.ok, "\n".join(report.failures))
        self.assertGreater(report.simplifier_rewrites, 10)
        self.assertGreater(report.equijoin_checks, 5)
        self.assertEqual(report.boundary_checks, len(dts.boundary_cases()))


if __name__ == "__main__":
    unittest.main()
