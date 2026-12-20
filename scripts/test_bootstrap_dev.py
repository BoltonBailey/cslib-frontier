# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/bootstrap_dev.py` (stdlib-only, zero Lean builds)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import bootstrap_dev as bd  # noqa: E402


class BootstrapDevUnitTests(unittest.TestCase):
    def test_extract_lean_version_tag(self) -> None:
        self.assertEqual(
            bd.extract_lean_version_tag(
                "Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit abcdef)"
            ),
            "v4.37.0",
        )
        self.assertEqual(
            bd.extract_lean_version_tag("Lean (version 4.37.0-rc1, arm64)"),
            "v4.37.0-rc1",
        )
        self.assertEqual(bd.extract_lean_version_tag("unexpected output"), "")

    def test_toolchain_mismatch_warns_with_remediation(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
            with mock.patch.object(bd.shutil, "which", side_effect=lambda t: f"/usr/bin/{t}"):
                with mock.patch.object(
                    bd,
                    "_run_cmd",
                    return_value=(0, "Lean (version 4.36.0, x86_64)\n", "", 0.05),
                ):
                    items = bd.check_toolchain(repo)
            tc = next(i for i in items if i.name == "lean-toolchain")
            self.assertEqual(tc.status, "warn")
            self.assertIn("v4.36.0", tc.detail)
            self.assertIn("elan toolchain install", tc.remediation)

    def test_hydrate_cache_delegates_to_ensure_sh_with_refresh(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            ensure = repo / "scripts/cache/ensure.sh"
            ensure.parent.mkdir(parents=True)
            ensure.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            olean = repo / ".lake/build/lib/lean/CslibFrontier/Init.olean"
            olean.parent.mkdir(parents=True)
            olean.write_bytes(b"stub")

            captured: list[list[str]] = []

            def fake_run(cmd, *, cwd, timeout=120.0, env=None):
                captured.append(cmd)
                return 0, "ok", "", 1.25

            with mock.patch.object(bd, "_run_cmd", side_effect=fake_run):
                res = bd.hydrate_cache(repo, refresh=True, skip=False)

            self.assertEqual(res.status, "pass")
            self.assertIn("--refresh", captured[0])
            self.assertIn("1 `.olean`", res.detail)

    def test_warm_build_pass_budget_warn_and_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            with mock.patch.object(bd.shutil, "which", return_value="/usr/bin/lake"):
                with mock.patch.object(bd, "_run_cmd", return_value=(0, "ok", "", 4.2)):
                    ok = bd.verify_warm_build(repo, target="CslibFrontier.Init", budget_s=60.0)
                self.assertEqual(ok.status, "pass")
                self.assertIn("within 60s", ok.detail)

                with mock.patch.object(bd, "_run_cmd", return_value=(0, "ok", "", 75.5)):
                    slow = bd.verify_warm_build(repo, target="CslibFrontier.Init", budget_s=60.0)
                self.assertEqual(slow.status, "warn")
                self.assertIn("exceeded 60s", slow.detail)

                with mock.patch.object(bd, "_run_cmd", return_value=(1, "", "build error", 2.0)):
                    fail = bd.verify_warm_build(repo, target="CslibFrontier.Init", budget_s=60.0)
                self.assertEqual(fail.status, "fail")
                self.assertIn("build error", fail.detail)

    def test_toolchain_missing_and_unparseable_do_not_false_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            with mock.patch.object(bd.shutil, "which", side_effect=lambda t: f"/usr/bin/{t}"):
                with mock.patch.object(
                    bd, "_run_cmd", return_value=(0, "Lean (version 4.37.0)\n", "", 0.01)
                ):
                    items_missing = bd.check_toolchain(repo)
            tc_missing = next(i for i in items_missing if i.name == "lean-toolchain")
            self.assertEqual(tc_missing.status, "fail")

            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
            with mock.patch.object(bd.shutil, "which", side_effect=lambda t: f"/usr/bin/{t}"):
                with mock.patch.object(
                    bd, "_run_cmd", return_value=(0, "unexpected banner\n", "", 0.01)
                ):
                    items_bad = bd.check_toolchain(repo)
            tc_bad = next(i for i in items_bad if i.name == "lean-toolchain")
            self.assertEqual(tc_bad.status, "warn")

    def test_hydrate_cache_warns_when_zero_oleans_or_nonzero_fetch_stamp(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            ensure = repo / "scripts/cache/ensure.sh"
            ensure.parent.mkdir(parents=True)
            ensure.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            with mock.patch.object(bd, "_run_cmd", return_value=(0, "ok", "", 1.0)):
                cold = bd.hydrate_cache(repo, refresh=False, skip=False)
            self.assertEqual(cold.status, "warn")
            self.assertIn("0 `.olean`", cold.detail)

            olean = repo / ".lake/build/lib/lean/CslibFrontier/Init.olean"
            olean.parent.mkdir(parents=True)
            olean.write_bytes(b"stub")
            stamp = repo / ".lake/cache-bootstrap/attempt.json"
            stamp.parent.mkdir(parents=True)
            stamp.write_text(json.dumps({"fetch_exit_code": 1}), encoding="utf-8")
            with mock.patch.object(bd, "_run_cmd", return_value=(0, "ok", "", 1.0)):
                miss = bd.hydrate_cache(repo, refresh=False, skip=False)
            self.assertEqual(miss.status, "warn")
            self.assertIn("fetch_exit_code=1", miss.detail)

    def test_strict_markdown_header_matches_fail_exit_and_rejects_nan_budget(self) -> None:
        rep = bd.BootstrapReport(checks=[bd.CheckItem("git-branch", "warn", "on main")])
        self.assertIn("**PASS**", bd.render_markdown(rep, strict=False))
        self.assertIn("**FAIL**", bd.render_markdown(rep, strict=True))
        with self.assertRaises(SystemExit):
            bd.main(["--budget", "nan"])

    def test_cli_check_only_json_and_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")

            def fake_run(cmd, *, cwd, timeout=120.0, env=None):
                if cmd[:2] == ["lean", "--version"]:
                    return 0, "Lean (version 4.37.0, linux)\n", "", 0.02
                if cmd[:2] == ["git", "rev-parse"]:
                    return 0, str(repo.resolve()) + "\n", "", 0.01
                if cmd[:2] == ["git", "remote"]:
                    return 0, "https://github.com/cslib-community/cslib-frontier.git\n", "", 0.01
                if cmd[:2] == ["git", "symbolic-ref"]:
                    return 0, "feat/demo\n", "", 0.01
                if cmd[:2] == ["git", "status"]:
                    return 0, "", "", 0.01
                if cmd[:2] == ["git", "config"]:
                    return 0, "dev@users.noreply.github.com\n", "", 0.01
                return 0, "", "", 0.01

            buf = io.StringIO()
            with (
                mock.patch.object(bd.shutil, "which", side_effect=lambda t: f"/usr/bin/{t}"),
                mock.patch.object(bd, "_run_cmd", side_effect=fake_run),
                mock.patch.object(bd.resource, "getrlimit", return_value=(8192, 65536)),
                mock.patch.object(bd.shutil, "disk_usage", return_value=mock.MagicMock(free=80 << 30)),
                mock.patch.dict(bd.os.environ, {"LEAN_NUM_THREADS": "4"}),
                redirect_stdout(buf),
            ):
                rc = bd.main(["--root", str(repo), "--check-only", "--strict", "--json"])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["schema_version"], 1)
            self.assertTrue(payload["passed"])
            self.assertTrue(payload["strict_passed"])
            by_name = {c["name"]: c["status"] for c in payload["checks"]}
            self.assertEqual(by_name["cache-hydrate"], "skip")
            self.assertEqual(by_name["warm-build"], "skip")
            self.assertEqual(by_name["lean-toolchain"], "pass")


if __name__ == "__main__":
    unittest.main()
