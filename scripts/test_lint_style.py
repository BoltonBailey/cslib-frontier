#!/usr/bin/env python3
"""Unit and real-binary regressions for `scripts/lint_style.py`."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lint_style  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LINT_STYLE_BIN = ROOT / ".lake/packages/mathlib/.lake/build/bin/lint-style"


class LintStyleWrapperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="test-lint-style-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def write(self, rel: str, text: str = "-- fixture\n") -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_discovers_submodules_in_sorted_order(self) -> None:
        self.write("DemoResults/Entries/Zed.lean")
        self.write("DemoResults/Registry.lean")
        self.write("DemoResults/Entries/Alpha.lean")
        self.assertEqual(
            lint_style.discover_submodules(self.root, "DemoResults"),
            [
                "DemoResults.Entries.Alpha",
                "DemoResults.Entries.Zed",
                "DemoResults.Registry",
            ],
        )

    def test_ephemeral_barrel_only_created_for_glob_libraries(self) -> None:
        self.write("CheckedIn.lean", "import CheckedIn.A\n")
        self.write("CheckedIn/A.lean")
        self.write("GlobOnly/Registry.lean")
        self.write("GlobOnly/Entries/One.lean")
        with tempfile.TemporaryDirectory(prefix="test-lint-eph-") as tmp:
            temp_dir = Path(tmp)
            created = lint_style.write_ephemeral_barrels(
                self.root, ["CheckedIn", "GlobOnly"], temp_dir
            )
            self.assertEqual(created, [temp_dir / "GlobOnly.lean"])
            self.assertFalse((temp_dir / "CheckedIn.lean").exists())
            self.assertEqual(
                (temp_dir / "GlobOnly.lean").read_text(encoding="utf-8"),
                "import GlobOnly.Entries.One\nimport GlobOnly.Registry\n",
            )

    def test_rejects_empty_glob_directory_and_invalid_names(self) -> None:
        (self.root / "EmptyLib").mkdir()
        with self.assertRaisesRegex(ValueError, "no Lean source files"):
            lint_style.discover_submodules(self.root, "EmptyLib")
        with self.assertRaisesRegex(ValueError, "invalid module name"):
            lint_style.discover_submodules(self.root, "../Escape")

    def test_run_lint_style_prepends_temp_dir_and_forwards_flags(self) -> None:
        self.write("CheckedIn.lean", "import CheckedIn.A\n")
        self.write("CheckedIn/A.lean")
        self.write("GlobOnly/B.lean")
        captured: dict[str, object] = {}

        def fake_run(cmd, cwd=None, env=None, **_kwargs):
            captured["cmd"] = cmd
            captured["cwd"] = cwd
            captured["src_path"] = env["LEAN_SRC_PATH"]
            eph_dir = Path(env["LEAN_SRC_PATH"].split(os.pathsep)[0])
            captured["barrel_text"] = (eph_dir / "GlobOnly.lean").read_text(encoding="utf-8")
            captured["checked_in_shadowed"] = (eph_dir / "CheckedIn.lean").exists()
            return subprocess.CompletedProcess(cmd, 0)

        with mock.patch.object(
            lint_style,
            "resolve_lint_style",
            return_value=("/fake/lint-style", {"LEAN_SRC_PATH": str(self.root)}),
        ), mock.patch.object(lint_style.subprocess, "run", side_effect=fake_run):
            rc = lint_style.run_lint_style(
                ["CheckedIn", "GlobOnly"], root=self.root, github=True, fix=True
            )

        self.assertEqual(rc, 0)
        self.assertEqual(
            captured["cmd"], ["/fake/lint-style", "--github", "--fix", "CheckedIn", "GlobOnly"]
        )
        self.assertEqual(captured["cwd"], self.root)
        self.assertEqual(captured["barrel_text"], "import GlobOnly.B\n")
        self.assertFalse(captured["checked_in_shadowed"])
        self.assertTrue(str(captured["src_path"]).endswith(os.pathsep + str(self.root)))

    @unittest.skipUnless(LINT_STYLE_BIN.is_file(), "Requires built mathlib/lint-style binary")
    def test_real_lint_style_catches_and_passes_glob_library(self) -> None:
        self.write(
            "lakefile.toml",
            'name = "demo"\ndefaultTargets = ["DemoLib"]\n'
            '[leanOptions]\nweak.linter.mathlibStandardSet = true\n'
            '[[lean_lib]]\nname = "DemoLib"\nroots = []\nglobs = ["DemoLib.+"]\n',
        )
        shutil.copyfile(ROOT / "lean-toolchain", self.root / "lean-toolchain")
        self.write("scripts/nolints-style.txt", "")
        self.write(
            "DemoLib/Good.lean",
            "/-\nCopyright (c) 2026 Test. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: Test\n-/\n\ndef x := 1\n",
        )
        bad = self.write(
            "DemoLib/bad_name.lean",
            "/-\nCopyright (c) 2026 Test. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: Test\n-/\n\nexample : True := by trivial ; trivial\n",
        )
        # Capture Lake's own environment (`LAKE_HOME`, `LEAN_SYSROOT`, etc.) for the fixture root.
        _, fixture_env = lint_style.resolve_lint_style(ROOT, allow_build=False)
        fixture_env["LEAN_SRC_PATH"] = str(self.root)
        with mock.patch.object(
            lint_style, "resolve_lint_style", return_value=(str(LINT_STYLE_BIN), fixture_env)
        ):
            self.assertNotEqual(
                lint_style.run_lint_style(["DemoLib"], root=self.root, allow_build=False), 0
            )
            bad.unlink()
            self.assertEqual(
                lint_style.run_lint_style(["DemoLib"], root=self.root, allow_build=False), 0
            )


if __name__ == "__main__":
    unittest.main()
