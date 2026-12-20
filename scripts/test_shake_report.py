"""Unit tests for scripts/shake_report.py and .github/workflows/release.yml."""

from __future__ import annotations

import contextlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import shake_report as sr  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


class ShakeReportTests(unittest.TestCase):
    def test_parses_only_missing_cslib_and_mathlib_add_entries(self) -> None:
        sample = (
            f"{ROOT}/CslibFrontier/Computability/Circuit/Synthesis.lean:\n"
            "  remove #[public import Cslib.Circuits.Basic]\n"
            "  add #[import Mathlib.Data.Finset.Basic, public import Cslib.Circuits.Synthesis, "
            "import CslibFrontier.Local.Helper]\n"
            f"{ROOT}/CslibFrontier/Computability/WordRAM/Time.lean:\n"
            "  remove #[import Cslib.Computability.Basic]\n"
            "  add #[import Mathlib.Analysis.Asymptotics.Defs, import Mathlib.Data.Finset.Basic]\n"
            f"{ROOT}/CslibFrontier/CleanLocalOnly.lean:\n"
            "  remove #[import CslibFrontier.A]\n"
            "  add #[import CslibFrontier.B]\n"
        )
        parsed = sr.parse_shake_output(sample, root=ROOT)
        self.assertEqual(parsed, {
            "CslibFrontier/Computability/Circuit/Synthesis.lean": (
                "Mathlib.Data.Finset.Basic",
                "Cslib.Circuits.Synthesis",
            ),
            "CslibFrontier/Computability/WordRAM/Time.lean": (
                "Mathlib.Analysis.Asymptotics.Defs",
                "Mathlib.Data.Finset.Basic",
            ),
        })
        summary = sr.ShakeSummary(target="CslibFrontier", missing_by_file=parsed)
        self.assertEqual(summary.files_affected, 2)
        self.assertEqual(summary.total_missing, 4)
        self.assertEqual(summary.counts_by_root(), {"Cslib": 1, "Mathlib": 3})
        self.assertEqual(summary.top_modules()[0], ("Mathlib.Data.Finset.Basic", 2))
        md = summary.format_markdown()
        self.assertIn("**2** file(s) need **4** direct upstream import(s)", md)
        self.assertIn("`Mathlib.Data.Finset.Basic` | 2", md)
        self.assertNotIn("CleanLocalOnly.lean", md)

    def test_visibility_downgrades_are_subtracted_and_import_all_is_parsed(self) -> None:
        sample = (
            f"{ROOT}/CslibFrontier/DowngradeOnly.lean:\n"
            "  remove #[public import Mathlib.X, public import all Cslib.Z]\n"
            "  add #[import Mathlib.X, import all Cslib.Z]\n"
            f"{ROOT}/CslibFrontier/Mixed.lean:\n"
            "  remove #[public import Mathlib.X]\n"
            "  add #[import Mathlib.X, import all Mathlib.Y]\n"
        )
        parsed = sr.parse_shake_output(sample, root=ROOT)
        self.assertEqual(parsed, {
            "CslibFrontier/Mixed.lean": ("Mathlib.Y",),
        })

    def test_discover_sink_modules_expands_glob_library_to_unimported_leaves(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-shake-sinks-") as tmp:
            root = Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/Base.lean").write_text("module\n", encoding="utf-8")
            (root / "CslibFrontier/Mid.lean").write_text(
                "module\npublic import CslibFrontier.Base\n"
                "-- import CslibFrontier.Leaf\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier/Leaf.lean").write_text(
                "module\npublic import CslibFrontier.Mid\n", encoding="utf-8"
            )
            (root / "CslibFrontier/Leaf2.lean").write_text(
                "module\npublic import CslibFrontier.Base\n", encoding="utf-8"
            )
            self.assertEqual(
                sr.resolve_shake_targets("CslibFrontier", root=root),
                ["CslibFrontier.Leaf", "CslibFrontier.Leaf2"],
            )
            # Checked-in root barrel still passes the root name directly.
            (root / "CslibFrontier.lean").write_text("module\n", encoding="utf-8")
            self.assertEqual(sr.resolve_shake_targets("CslibFrontier", root=root), ["CslibFrontier"])

    def test_timeout_and_tool_error_still_exit_zero_and_write_summary(self) -> None:
        with mock.patch.object(sr, "resolve_shake_targets", return_value=["CslibFrontier"]):
            with mock.patch.object(sr.subprocess, "run",
                                   side_effect=subprocess.TimeoutExpired(["lake"], 10)):
                timed = sr.run_shake(timeout=10)
            self.assertIn("timed out after 10s", timed.warning)

            err_proc = subprocess.CompletedProcess(
                ["lake", "shake"], 1, stdout="",
                stderr="error: `lake shake` only works with `module`s currently\n",
            )
            with mock.patch.dict(os.environ, {"GH_TOKEN": "secret", "GITHUB_TOKEN": "secret2"}), \
                    mock.patch.object(sr.subprocess, "run", return_value=err_proc) as run_mock:
                failed = sr.run_shake()
            self.assertIn("only works with 'module's", failed.warning)
            self.assertNotIn("``", failed.warning)
            passed_env = run_mock.call_args.kwargs["env"]
            self.assertNotIn("GH_TOKEN", passed_env)
            self.assertNotIn("GITHUB_TOKEN", passed_env)

            # Silent signal/OOM crash (non-zero exit, empty stdout AND empty stderr) must warn.
            for rc, expected in ((-9, "signal 9"), (137, "exited 137 with no output")):
                with self.subTest(rc=rc):
                    crash_proc = subprocess.CompletedProcess(
                        ["lake", "shake"], rc, stdout="", stderr=""
                    )
                    with mock.patch.object(sr.subprocess, "run", return_value=crash_proc):
                        crashed = sr.run_shake()
                    self.assertIn(expected, crashed.warning)
                    self.assertIn("Report incomplete", crashed.format_markdown())

            with tempfile.TemporaryDirectory() as tmp:
                summary_file = Path(tmp) / "summary.md"
                ok_proc = subprocess.CompletedProcess(
                    ["lake", "shake"], 1,
                    stdout=f"{ROOT}/CslibFrontier/A.lean:\n  add #[import Cslib.Foo]\n",
                    stderr="",
                )
                out = io.StringIO()
                with mock.patch.object(sr.subprocess, "run", return_value=ok_proc), \
                        mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_file)}), \
                        contextlib.redirect_stdout(out):
                    rc = sr.main(["--github"])
                self.assertEqual(rc, 0)
                self.assertIn("`Cslib.Foo`", out.getvalue())
                self.assertIn("`Cslib.Foo`", summary_file.read_text())


class ReleaseWorkflowTests(unittest.TestCase):
    def test_release_workflow_tag_filters_permissions_and_repo_guard(self) -> None:
        wf = (ROOT / ".github/workflows/release.yml").read_text()
        self.assertIn('"v[0-9]+.[0-9]+.[0-9]+"', wf)
        self.assertIn('"v[0-9]+.[0-9]+.[0-9]+-rc[0-9]+"', wf)
        self.assertIn("if: github.repository == 'cslib-community/cslib-frontier'", wf)
        self.assertIn("softprops/action-gh-release@76df9a0d4636bcedaa4271df5a97749b18adabf5 # v3.0.6", wf)
        self.assertIn("prerelease: ${{ contains(github.ref, '-rc') }}", wf)
        self.assertIn("make_latest: ${{ !contains(github.ref, '-rc') }}", wf)

    def test_tag_requires_matching_toolchain_and_main_build(self) -> None:
        wf = (ROOT / ".github/workflows/release.yml").read_text()
        self.assertIn("!github.event.deleted", wf)
        self.assertIn("actions: read", wf)
        before_release = wf.split("      - name: Create GitHub Release")[0]
        guard = before_release.split("        run: |\n")[-1]
        # Exercise the actual release check without credentials or a network connection.
        stub = """gh() {
          case "$2" in
            repos/a/b/commits/tagobj) echo abc ;;
            "repos/a/b/commits/refs/tags/$GITHUB_REF_NAME")
              if [[ "$LIVE" == deleted ]]; then return 1; fi
              echo "$LIVE" ;;
            repos/a/b/contents/lean-toolchain?ref=abc) echo "leanprover/lean4:$PIN" ;;
            "repos/a/b/actions/workflows/lean_action_ci.yml/runs?branch=main&event=push&head_sha=abc&per_page=1")
              echo "$RESULT" ;;
            *) return 2 ;;
          esac
        }
        """
        stable, rc = "v4.37.0", "v4.37.0-rc2"
        for tag, pin, result, live, ok in [
            (stable, stable, "success", "abc", True),
            (rc, rc, "success", "abc", True),
            (stable, rc, "success", "abc", False),
            (stable, stable, "failure", "abc", False),
            (stable, stable, "", "abc", False),
            (stable, stable, "success", "moved", False),
            (stable, stable, "success", "deleted", False),
        ]:
            with self.subTest(tag=tag, pin=pin, result=result, live=live):
                proc = subprocess.run(
                    ["bash", "-c", stub + guard], capture_output=True, text=True,
                    env=dict(os.environ, GITHUB_REPOSITORY="a/b", GITHUB_SHA="tagobj",
                             GITHUB_REF_NAME=tag, PIN=pin, RESULT=result, LIVE=live),
                )
                self.assertEqual(proc.returncode == 0, ok, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
