"""Unit tests for scripts/ci/run_python_tests.py."""

from __future__ import annotations

import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

from scripts.ci import run_python_tests as runner


class DiscoverModulesTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-python-tests-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_discovers_largest_first_and_follows_only_packages(self) -> None:
        self.write("scripts/test_small.py", "x = 1\n")
        self.write("scripts/test_large.py", "x = " + "1" * 200 + "\n")
        self.write("scripts/helper.py", "x = 1\n")
        self.write("scripts/test-not-ident.py", "x = 1\n")
        self.write("scripts/pkg/__init__.py", "")
        self.write("scripts/pkg/test_nested.py", "x = " + "1" * 50 + "\n")
        self.write("scripts/nonpkg/test_ignored.py", "x = 1\n")
        self.write("scripts/__pycache__/test_cache.py", "x = 1\n")

        modules = [name for name, _ in runner.discover_modules(self.scripts)]
        self.assertEqual(modules, ["test_large", "pkg.test_nested", "test_small"])

    def test_missing_start_dir_returns_empty(self) -> None:
        self.assertEqual(runner.discover_modules(self.root / "missing"), [])


class RunSuiteTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-python-tests-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_suite(self, **kwargs) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_suite(self.scripts, root=self.root, out=out, err=err, **kwargs)
        return code, out.getvalue(), err.getvalue()

    def test_passes_with_both_script_local_and_repo_package_imports(self) -> None:
        self.write("scripts/helper_mod.py", "VALUE = 41\n")
        self.write("scripts/ci/pkg_mod.py", "BONUS = 1\n")
        self.write(
            "scripts/test_imports.py",
            "import os, unittest\n"
            "import helper_mod\n"
            "from scripts.ci import pkg_mod\n"
            "class T(unittest.TestCase):\n"
            "    def test_values_and_cwd(self):\n"
            "        self.assertEqual(helper_mod.VALUE + pkg_mod.BONUS, 42)\n"
            f"        self.assertEqual(os.path.realpath(os.getcwd()), {str(self.root.resolve())!r})\n"
            "    @unittest.skip('expected skip')\n"
            "    def test_skipped(self):\n"
            "        self.fail('should skip')\n",
        )
        self.write(
            "scripts/test_second.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_ok(self):\n"
            "        self.assertTrue(True)\n",
        )

        code, out, err = self.run_suite(workers=2)
        self.assertEqual(code, 0, out + err)
        self.assertEqual(err, "")
        self.assertIn("Ran 2 modules (3 tests, 1 skipped)", out)
        self.assertIn("2 ok, 0 failed", out)
        self.assertIn("Slowest modules:", out)

    def test_reports_failing_module_output_and_exits_nonzero(self) -> None:
        self.write(
            "scripts/test_ok.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_ok(self): pass\n",
        )
        self.write(
            "scripts/test_bad.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_boom(self):\n"
            "        print('stdout-marker')\n"
            "        self.fail('stderr-marker')\n",
        )

        code, out, err = self.run_suite(workers=2)
        self.assertEqual(code, 1)
        self.assertIn("FAIL", out)
        self.assertIn("1 ok, 1 failed", out)
        self.assertIn("=== FAIL: test_bad", err)
        self.assertIn("stdout-marker", err)
        self.assertIn("stderr-marker", err)

    def test_zero_discovered_modules_exits_nonzero(self) -> None:
        code, _, err = self.run_suite(workers=2)
        self.assertEqual(code, 1)
        self.assertIn("no test modules", err)

    def test_missing_start_dir_exits_nonzero(self) -> None:
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_suite(self.root / "missing", root=self.root, out=out, err=err)
        self.assertEqual(code, 1)
        self.assertIn("does not exist", err.getvalue())

    def test_invalid_workers_rejected_by_cli(self) -> None:
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr), self.assertRaises(SystemExit) as ctx:
            runner.main(["--workers", "0"])
        self.assertEqual(ctx.exception.code, 2)
        self.assertIn("--workers must be at least 1", stderr.getvalue())

    def test_non_utf8_output_does_not_crash_runner(self) -> None:
        self.write(
            "scripts/test_binary_ok.py",
            "import sys, unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_bytes(self):\n"
            "        sys.stdout.buffer.write(b'\\xff\\xfe\\n')\n"
            "        sys.stdout.buffer.flush()\n"
            "        sys.stderr.buffer.write(b'\\xff\\xfe\\n')\n"
            "        sys.stderr.buffer.flush()\n",
        )
        self.write(
            "scripts/test_binary_fail.py",
            "import sys, unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_fail_bytes(self):\n"
            "        sys.stdout.buffer.write(b'out-\\xff\\xfe\\n')\n"
            "        sys.stdout.buffer.flush()\n"
            "        sys.stderr.buffer.write(b'err-\\xff\\xfe\\n')\n"
            "        sys.stderr.buffer.flush()\n"
            "        self.fail('still-reported')\n",
        )

        code, out, err = self.run_suite(workers=2)
        self.assertEqual(code, 1)
        self.assertIn("test_binary_ok (1 test)", out)
        self.assertIn("1 ok, 1 failed", out)
        self.assertIn("=== FAIL: test_binary_fail", err)
        self.assertIn("out-\ufffd\ufffd", err)
        self.assertIn("err-\ufffd\ufffd", err)
        self.assertIn("still-reported", err)

    def test_nested_ran_summary_uses_final_unittest_summary(self) -> None:
        self.assertEqual(
            runner.parse_unittest_counts(
                "Ran 99 tests in 0.010s\n\nOK (skipped=7)\n"
                "----------------------------------------------------------------------\n"
                "Ran 2 tests in 0.001s\n\nOK\n"
            ),
            (2, 0),
        )
        self.assertEqual(
            runner.parse_unittest_counts(
                "Ran 99 tests in 0.010s\n\nOK (skipped=7)\n"
                "----------------------------------------------------------------------\n"
                "Ran 3 tests in 0.001s\n\nOK (skipped=1)\n"
            ),
            (3, 1),
        )

        self.write(
            "scripts/test_nested_output.py",
            "import sys, unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_emits_nested_summary(self):\n"
            "        sys.stderr.write('Ran 99 tests in 0.010s\\n\\nOK (skipped=7)\\n')\n"
            "        sys.stderr.flush()\n",
        )
        code, out, err = self.run_suite(workers=1)
        self.assertEqual(code, 0, out + err)
        self.assertIn("test_nested_output (1 test)\n", out)
        self.assertIn("Ran 1 modules (1 tests) in", out)
        self.assertNotIn("99", out)
        self.assertNotIn("skipped", out)

    def test_import_error_exits_nonzero_with_traceback(self) -> None:
        self.write("scripts/test_broken.py", "import nonexistent_module_xyz_12345\n")
        code, out, err = self.run_suite(workers=1)
        self.assertEqual(code, 1)
        self.assertIn("FAIL", out)
        self.assertIn("test_broken", out)
        self.assertIn("=== FAIL: test_broken", err)
        self.assertIn("ModuleNotFoundError", err)
        self.assertIn("nonexistent_module_xyz_12345", err)

    @unittest.skipUnless(sys.version_info >= (3, 12), "unittest exit code 5 added in Python 3.12")
    def test_zero_test_module_exits_nonzero_on_python_312_plus(self) -> None:
        self.write("scripts/test_empty.py", "VALUE = 1\n")
        code, out, err = self.run_suite(workers=1)
        self.assertEqual(code, 1)
        self.assertIn("FAIL", out)
        self.assertIn("test_empty (exit 5)", out)
        self.assertIn("=== FAIL: test_empty (exit 5,", err)
        self.assertIn("Ran 0 tests", err)

    def test_disables_git_background_maintenance_in_subprocesses(self) -> None:
        self.write(
            "scripts/test_git_env.py",
            "import os, subprocess, unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_git_config_without_git_config_env(self):\n"
            "        self.assertFalse(any(k.startswith('GIT_CONFIG_') for k in os.environ))\n"
            "        gc = subprocess.check_output(['git', 'config', '--get', 'gc.auto'], text=True).strip()\n"
            "        maint = subprocess.check_output(['git', 'config', '--get', 'maintenance.auto'], text=True).strip()\n"
            "        self.assertEqual(gc, '0')\n"
            "        self.assertEqual(maint, 'false')\n",
        )
        code, out, err = self.run_suite(workers=1)
        self.assertEqual(code, 0, out + err)

    def test_explicit_modules_supports_paths_and_names_in_size_order(self) -> None:
        self.write(
            "scripts/test_small.py",
            "import unittest\nclass T(unittest.TestCase):\n    def test_a(self): pass\n",
        )
        self.write(
            "scripts/test_large.py",
            "import unittest\n" + "# pad\n" * 40 + "class T(unittest.TestCase):\n    def test_b(self): pass\n",
        )
        self.write(
            "scripts/test_unselected.py",
            "raise AssertionError('unselected module must not run')\n",
        )
        resolved, errs = runner.resolve_explicit_modules(
            self.scripts,
            ["scripts/test_small.py", "test_large", "test_small"],
            root=self.root,
        )
        self.assertEqual(errs, [])
        self.assertEqual([name for name, _ in resolved], ["test_large", "test_small"])

        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = runner.main(
                [
                    "--root", str(self.root),
                    "--workers", "2",
                    "--modules", "scripts/test_small.py", "test_large",
                ]
            )
        self.assertEqual(code, 0, out.getvalue() + err.getvalue())
        self.assertIn("Ran 2 modules (2 tests)", out.getvalue())
        self.assertNotIn("test_unselected", out.getvalue())

    def test_explicit_modules_fails_closed_on_missing_or_outside_path(self) -> None:
        self.write("outside.py", "x = 1\n")
        code, _, err = self.run_suite(
            modules=["test_does_not_exist", str(self.root / "outside.py")],
            workers=1,
        )
        self.assertEqual(code, 1)
        self.assertIn("does not exist", err)
        self.assertIn("outside", err)


if __name__ == "__main__":
    unittest.main()
