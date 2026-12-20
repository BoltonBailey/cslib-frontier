#!/usr/bin/env python3
"""Unit and real-Lean tests for `scripts/run_linter.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_linter  # noqa: E402


class RunLinterTests(unittest.TestCase):
    def test_dispatches_checked_in_module_and_ephemeral_glob_barrel(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-run-linter-") as tmp:
            root = Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text("module\n", encoding="utf-8")
            (root / "CslibFrontierResults").mkdir()
            (root / "CslibFrontierResults/Registry.lean").write_text("-- reg\n", encoding="utf-8")
            (root / ".lake/build/lib/lean/CslibFrontier").mkdir(parents=True)

            calls: list[tuple[list[str], str]] = []

            def fake_run(cmd, *, cwd=None, env=None, capture_output=False, text=False):
                calls.append((list(cmd), (env or {}).get("LEAN_PATH", "")))
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with mock.patch.object(
                run_linter,
                "resolve_linter_env",
                return_value=("/bin/runLinter", "/bin/lean", {"LEAN_PATH": "/base/lean"}),
            ), mock.patch.object(run_linter.subprocess, "run", side_effect=fake_run):
                rc = run_linter.run_linter(root, allow_build=False)

            self.assertEqual(rc, 0)
            # First target (`CslibFrontier`) compiles ephemeral `.olean` then invokes `runLinter`.
            self.assertEqual(calls[0][0][0], "/bin/lean")
            self.assertIn("-R", calls[0][0])
            self.assertEqual(calls[1][0], ["/bin/runLinter", "--no-build", "CslibFrontier"])
            self.assertTrue(calls[1][1].endswith(f"{os.pathsep}/base/lean"))
            # Second target (`CslibFrontierResults.Registry`) runs directly on base LEAN_PATH.
            self.assertEqual(
                calls[2][0], ["/bin/runLinter", "--no-build", "CslibFrontierResults.Registry"]
            )
            self.assertEqual(calls[2][1], "/base/lean")
            # Zero files written inside the repository root.
            self.assertFalse((root / "CslibFrontier.lean").exists())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "Lean/Lake required")
    def test_real_lean_ephemeral_olean_loads_glob_submodules(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-run-linter-lean-") as tmp:
            root = Path(tmp) / "proj"
            root.mkdir()
            toolchain = (Path(__file__).resolve().parents[1] / "lean-toolchain").read_text()
            (root / "lean-toolchain").write_text(toolchain, encoding="utf-8")
            (root / "lakefile.toml").write_text(
                'name = "demo"\n'
                'defaultTargets = ["Demo"]\n'
                '[[lean_lib]]\n'
                'name = "Demo"\n'
                'roots = []\n'
                'globs = ["Demo.+"]\n',
                encoding="utf-8",
            )
            (root / "Demo").mkdir()
            (root / "Demo/Alpha.lean").write_text(
                "module\n@[expose] public def alpha : Nat := 1\n", encoding="utf-8"
            )
            (root / "Demo/Beta.lean").write_text(
                "module\npublic import Demo.Alpha\npublic theorem beta : alpha = 1 := rfl\n",
                encoding="utf-8",
            )
            built = subprocess.run(["lake", "build"], cwd=root, capture_output=True, text=True)
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

            probe = subprocess.check_output(
                [
                    "lake", "env", sys.executable, "-B", "-P", "-c",
                    "import json, os, shutil; print(json.dumps({'lean': shutil.which('lean'), 'env': dict(os.environ)}))",
                ],
                cwd=root,
                text=True,
            ).splitlines()[-1]
            info = json.loads(probe)
            with tempfile.TemporaryDirectory(prefix="eph-") as eph:
                aug_env = run_linter._build_ephemeral_olean(
                    root, "Demo", Path(eph), info["lean"], info["env"]
                )
                self.assertTrue((Path(eph) / "Demo.olean").is_file())
                self.assertFalse((root / "Demo.lean").exists())
                # Verify importing `Demo` via `aug_env` loads both submodules cleanly.
                driver = Path(eph) / "Check.lean"
                driver.write_text(
                    "import Lean\n"
                    "open Lean\n"
                    "unsafe def main : IO Unit := do\n"
                    "  initSearchPath (← findSysroot)\n"
                    "  let env ← importModules #[{ module := `Demo }] {}\n"
                    "  unless env.contains `alpha && env.contains `beta do\n"
                    "    throw <| IO.userError \"missing declarations\"\n",
                    encoding="utf-8",
                )
                res = subprocess.run(
                    [info["lean"], "--run", str(driver)],
                    cwd=root,
                    env=aug_env,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)


if __name__ == "__main__":
    unittest.main()
