#!/usr/bin/env python3
"""Unit tests for `scripts/barrel_gen.py`."""

from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import barrel_gen  # noqa: E402


class BarrelGenTests(unittest.TestCase):
    def test_discover_render_and_idempotent_atomic_write(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-barrel-gen-") as tmp:
            root = Path(tmp)
            (root / "CslibFrontier/Sub").mkdir(parents=True)
            (root / "CslibFrontier/Zed.lean").write_text("module\n", encoding="utf-8")
            (root / "CslibFrontier/Alpha.lean").write_text("module\n", encoding="utf-8")
            (root / "CslibFrontier/Sub/Beta.lean").write_text("module\n", encoding="utf-8")

            mods = barrel_gen.discover_submodules(root, "CslibFrontier")
            self.assertEqual(
                mods,
                ["CslibFrontier.Alpha", "CslibFrontier.Sub.Beta", "CslibFrontier.Zed"],
            )

            out = root / "docbuild/.lake/generated/CslibFrontierDoc.lean"
            count, changed = barrel_gen.generate_barrel(root, "CslibFrontier", out)
            self.assertEqual((count, changed), (3, True))
            self.assertEqual(
                out.read_text(encoding="utf-8"),
                barrel_gen.MODULE_HEADER
                + "public import CslibFrontier.Alpha\n"
                + "public import CslibFrontier.Sub.Beta\n"
                + "public import CslibFrontier.Zed\n",
            )
            # Second run must not rewrite or bump mtime (keeps Lake incremental builds warm).
            os.utime(out, (1_700_000_000, 1_700_000_000))
            count2, changed2 = barrel_gen.generate_barrel(root, "CslibFrontier", out)
            self.assertEqual((count2, changed2), (3, False))
            self.assertEqual(int(out.stat().st_mtime), 1_700_000_000)

    def test_refuses_in_tree_root_or_library_writes_and_symlinks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-barrel-gen-safe-") as tmp:
            root = Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text("module\n", encoding="utf-8")

            with self.assertRaisesRegex(ValueError, "refusing to write repo-root barrel"):
                barrel_gen.generate_barrel(root, "CslibFrontier", root / "CslibFrontier.lean")
            with self.assertRaisesRegex(ValueError, "refusing to write inside compiled source tree"):
                barrel_gen.generate_barrel(
                    root, "CslibFrontier", root / "CslibFrontier/Generated.lean"
                )
            (root / "CslibFrontier/Link.lean").symlink_to(root / "CslibFrontier/A.lean")
            with self.assertRaisesRegex(ValueError, "symlinked entry"):
                barrel_gen.discover_submodules(root, "CslibFrontier")


if __name__ == "__main__":
    unittest.main()
