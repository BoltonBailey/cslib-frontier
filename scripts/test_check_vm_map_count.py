"""Unit tests for `scripts/check_vm_map_count.py`."""

import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

try:
    import check_vm_map_count as vma
except ModuleNotFoundError:
    from scripts import check_vm_map_count as vma


SAMPLE_MAPS = """\
55d8f0000000-55d8f0020000 r-xp 00000000 fd:01 100 /elan/bin/lean
7f0000010000-7f0000020000 r-xp 00000000 fd:01 101 /usr/lib/libc.so.6
7f0000030000-7f0000035000 rw-p 00000000 fd:01 201 /repo/.lake/build/lib/lean/CslibFrontier/Foo.olean
7f0000040000-7f0000042000 rw-p 00000000 fd:01 202 /repo/.lake/build/lib/lean/CslibFrontier/Foo.olean.server
7f0000050000-7f0000058000 rw-p 00000000 fd:01 203 /repo/.lake/build/lib/lean/CslibFrontier/Foo.olean.private
7f0000060000-7f0000061000 rw-p 00000000 fd:01 204 /repo/.lake/build/lib/lean/CslibFrontier/Foo.ir.sig
7f0000070000-7f0000074000 rw-p 00000000 fd:01 205 /repo/.lake/build/lib/lean/CslibFrontier/Foo.ir
7ffdf0000000-7ffdf0021000 rw-p 00000000 00:00 0   [stack]
"""


class CheckVmMapCountTests(unittest.TestCase):
    def test_count_root_aggregate_imports_and_threshold(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "CslibFrontier.lean").write_text(
                "-- comment\nimport CslibFrontier.A\npublic import CslibFrontier.B\n\n",
                encoding="utf-8",
            )
            self.assertEqual(vma.count_root_aggregate_imports(root), 2)
            needed, count = vma.required_map_count(root)
            self.assertEqual(count, 2)
            self.assertGreaterEqual(needed, vma.DEFAULT_MIN_MAP_COUNT)

        # Without `CslibFrontier.lean` (Stage 2b glob layout), counts `.lean` files under `CslibFrontier/`.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "CslibFrontier/Sub").mkdir(parents=True)
            (root / "CslibFrontier/A.lean").write_text("module\n", encoding="utf-8")
            (root / "CslibFrontier/Sub/B.lean").write_text("module\n", encoding="utf-8")
            self.assertEqual(vma.count_root_aggregate_imports(root), 2)
            needed, count = vma.required_map_count(root)
            self.assertEqual(count, 2)
            self.assertGreaterEqual(needed, vma.DEFAULT_MIN_MAP_COUNT)

        self.assertIsNotNone(vma.IMPORT_LINE.match("  public import CslibFrontier.Init  "))
        for bad_line in ("import Init\n", "import\nInit", "public\nimport Init", "import Init\r"):
            with self.subTest(bad_line=bad_line):
                self.assertIsNone(vma.IMPORT_LINE.match(bad_line))

    def test_preflight_rejects_default_65530_limit_with_actionable_guidance(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "CslibFrontier.lean").write_text(
                "".join(f"import CslibFrontier.M{i}\n" for i in range(7000)),
                encoding="utf-8",
            )
            proc = root / "max_map_count"
            proc.write_text("65530\n", encoding="utf-8")
            out = io.StringIO()
            status = vma.preflight(root=root, out=out, proc_path=proc)
            self.assertEqual(status, 1)
            msg = out.getvalue()
            self.assertIn("65,530", msg)
            self.assertIn("failed to read file", msg)
            self.assertIn("vm.max_map_count=", msg)
            self.assertIn("--quick --no-full-fallback", msg)
            self.assertIn("do NOT modify host kernel settings", msg)

    def test_preflight_passes_when_limit_is_sufficient_or_non_linux(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "CslibFrontier.lean").write_text("import CslibFrontier.A\n", encoding="utf-8")
            proc = root / "max_map_count"
            proc.write_text("262144\n", encoding="utf-8")
            out = io.StringIO()
            self.assertEqual(vma.preflight(root=root, out=out, proc_path=proc), 0)
            self.assertEqual(out.getvalue(), "")
            missing = root / "absent_proc"
            self.assertEqual(vma.preflight(root=root, out=out, proc_path=missing), 0)

    def test_classify_maps_counts_all_five_module_artifacts(self):
        summary = vma.classify_maps(SAMPLE_MAPS)
        self.assertEqual(summary["total_vmas"], 8)
        self.assertEqual(summary[".olean"], 1)
        self.assertEqual(summary[".olean.server"], 1)
        self.assertEqual(summary[".olean.private"], 1)
        self.assertEqual(summary[".ir"], 1)
        self.assertEqual(summary[".ir.sig"], 1)
        self.assertEqual(summary[".so"], 1)
        self.assertEqual(summary["other"], 2)

    def test_measure_reports_breakdown_and_flags_insufficient_headroom(self):
        fake = subprocess.CompletedProcess(["lake"], 0, stdout=SAMPLE_MAPS, stderr="")
        with tempfile.TemporaryDirectory() as temp, \
             patch.object(vma, "measure_importer", return_value=fake):
            root = Path(temp)
            fake_maps = root / "self_maps"
            fake_maps.write_text("", encoding="utf-8")
            out_ok = io.StringIO()
            self.assertEqual(
                vma.run_measure(["CslibFrontierResults.Entries"], root=root, out=out_ok,
                                max_map_count=100_000, maps_path=fake_maps),
                0,
            )
            self.assertIn("Child `lean` VMAs (`/proc/self/maps`): 8", out_ok.getvalue())
            out_low = io.StringIO()
            self.assertEqual(
                vma.run_measure(["CslibFrontierResults.Entries"], root=root, out=out_low,
                                max_map_count=10, maps_path=fake_maps),
                1,
            )
            self.assertIn("measured 8 VMAs", out_low.getvalue())

    def test_measure_rejects_invalid_module_names(self):
        for bad in (
            "CslibFrontier; rm -rf /",
            "Init\n",
            "CslibFrontier.Init\n",
            "Init\n#eval 1",
            "\nInit",
            "",
            "Foo..Bar",
        ):
            with self.subTest(bad=bad):
                self.assertIsNone(vma.MODULE_NAME.match(bad))
                with self.assertRaises(ValueError):
                    vma.measure_importer([bad])

    def test_classify_maps_only_counts_shared_library_suffixes(self):
        maps = "\n".join([
            "7f000001-7f000002 r-xp 0000 00:00 1 /home/user/.source/foo.lean",
            "7f000002-7f000003 r-xp 0000 00:00 2 /home/user/.so/bar.bin",
            "7f000003-7f000004 r-xp 0000 00:00 3 /home/user/.so",
            "7f000004-7f000005 r-xp 0000 00:00 4 /home/user/foo.source",
            "7f000005-7f000006 r-xp 0000 00:00 5 /home/user/foo.so.txt",
            "7f000006-7f000007 r-xp 0000 00:00 6 /usr/lib/libfoo.so",
            "7f000007-7f000008 r-xp 0000 00:00 7 /usr/lib/libc.so.6",
            "7f000008-7f000009 r-xp 0000 00:00 8 /usr/lib/libgmp.so.10.5.0",
            "7f000009-7f00000a r-xp 0000 00:00 9 /usr/lib/libc.so.6 (deleted)",
        ])
        summary = vma.classify_maps(maps)
        self.assertEqual(summary["total_vmas"], 9)
        self.assertEqual(summary[".so"], 4)
        self.assertEqual(summary["other"], 5)

    def test_run_measure_handles_unreadable_proc_missing_maps_and_timeout(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            bad_proc = root / "bad_max_map_count"
            bad_proc.write_text("not-an-int\n", encoding="utf-8")
            fake_maps = root / "self_maps"
            fake_maps.write_text("", encoding="utf-8")

            out_err = io.StringIO()
            self.assertEqual(
                vma.run_measure(["Init"], root=root, out=out_err,
                                proc_path=bad_proc, maps_path=fake_maps),
                1,
            )
            self.assertIn("cannot read", out_err.getvalue())

            # Even when --max-map-count is passed, missing /proc/self/maps exits 2 without running Lean.
            missing_maps = root / "no_such_maps"
            out_nonlinux = io.StringIO()
            with patch.object(vma, "measure_importer") as mock_measure:
                self.assertEqual(
                    vma.run_measure(["Init"], root=root, out=out_nonlinux,
                                    max_map_count=100_000, maps_path=missing_maps),
                    2,
                )
            mock_measure.assert_not_called()
            self.assertIn("/proc/self/maps", out_nonlinux.getvalue())

            # Subprocess timeout is passed through and reported cleanly.
            with patch.object(vma.subprocess, "run",
                              side_effect=subprocess.TimeoutExpired(["lake"], 5)) as mock_run:
                out_timeout = io.StringIO()
                self.assertEqual(
                    vma.run_measure(["Init"], root=root, out=out_timeout,
                                    max_map_count=100_000, maps_path=fake_maps, timeout=5),
                    1,
                )
            self.assertEqual(mock_run.call_args.kwargs["timeout"], 5)
            self.assertIn("timed out after 5s", out_timeout.getvalue())


if __name__ == "__main__":
    unittest.main()
