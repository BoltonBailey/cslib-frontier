"""Unit tests for scripts/mathlib_canary.py and .github/workflows/mathlib-canary.yml."""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bump_next  # noqa: E402
import mathlib_canary as mc  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
BASE_SHA = "1" * 40
MATHLIB_SHA = "2" * 40


class PinOverrideTests(unittest.TestCase):
    def test_appends_direct_mathlib_requirement_to_real_lakefile(self) -> None:
        text = (ROOT / "lakefile.toml").read_text()
        updated = mc.pin_mathlib_override(text, MATHLIB_SHA)
        parsed = tomllib.loads(updated)
        reqs = {r["name"]: r for r in parsed["require"]}
        self.assertEqual(reqs["mathlib"]["git"], mc.MATHLIB_URL)
        self.assertEqual(reqs["mathlib"]["rev"], MATHLIB_SHA)
        # Updating an existing mathlib requirement replaces its rev in place.
        other = "3" * 40
        updated2 = mc.pin_mathlib_override(updated, other)
        reqs2 = {r["name"]: r for r in tomllib.loads(updated2)["require"]}
        self.assertEqual(reqs2["mathlib"]["rev"], other)

    def test_rejects_non_sha_rev(self) -> None:
        with self.assertRaises(bump_next.Failure):
            mc.pin_mathlib_override('name = "x"\n', "master")

    def test_rejects_mathlib_before_cslib_ordering(self) -> None:
        bad_order = (
            'name = "x"\n'
            '[[require]]\nname = "mathlib"\nrev = "0000000000000000000000000000000000000000"\n'
            '[[require]]\nname = "cslib"\nrev = "1111111111111111111111111111111111111111"\n'
        )
        with self.assertRaises(bump_next.Failure) as raised:
            mc.pin_mathlib_override(bad_order, MATHLIB_SHA)
        self.assertIn("depConfigs.reverse", str(raised.exception))


class CanaryOutcomeAndReportTests(unittest.TestCase):
    def test_marker_dedup_open_comment_and_close(self) -> None:
        failures = tuple((f"CslibFrontier.M{i:02d}", f"err {i}") for i in range(23))
        outcome = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="failure", failures=failures,
        )
        body = outcome.format_markdown(run_url="https://github.com/o/r/actions/runs/55")
        self.assertIn("**23 failing modules**", body)
        self.assertIn("`CslibFrontier.M00`: err 0", body)
        self.assertIn("`CslibFrontier.M19`: err 19", body)
        self.assertNotIn("`CslibFrontier.M20`", body)
        self.assertIn("and 3 more failing modules", body)
        self.assertIn(f"<!-- mathlib-canary: {outcome.marker} -->", body)

        # Opens when no issue exists.
        with mock.patch.object(mc, "tracking_issue", return_value=None), \
                mock.patch.object(bump_next, "out", return_value="") as out_mock:
            res = mc.report("o/r", outcome, cwd=ROOT)
        self.assertEqual(res, "opened the canary tracking issue")
        self.assertEqual(out_mock.call_args.args[0][:3], ["gh", "issue", "create"])

        # Stays quiet when marker matches.
        with mock.patch.object(mc, "tracking_issue",
                               return_value={"number": 9, "marker": outcome.marker}), \
                mock.patch.object(bump_next, "out", side_effect=AssertionError):
            res = mc.report("o/r", outcome, cwd=ROOT)
        self.assertIn("#9 already reports", res)

        # Comments when marker changes.
        with mock.patch.object(mc, "tracking_issue",
                               return_value={"number": 9, "marker": "fail:1:00000000"}), \
                mock.patch.object(bump_next, "out", return_value="") as out_mock:
            res = mc.report("o/r", outcome, cwd=ROOT)
        self.assertEqual(res, "commented on #9")
        self.assertEqual(out_mock.call_args.args[0][:4], ["gh", "issue", "comment", "9"])

        # Closes when green.
        green = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="success",
        )
        with mock.patch.object(mc, "tracking_issue",
                               return_value={"number": 9, "marker": outcome.marker}), \
                mock.patch.object(bump_next, "out", return_value="") as out_mock:
            res = mc.report("o/r", green, cwd=ROOT)
        self.assertEqual(res, "closed #9")
        self.assertEqual(out_mock.call_args.args[0][:4], ["gh", "issue", "close", "9"])

    def test_setup_failure_and_zero_failure_timeout_deduplicate_across_revs_and_tails(self) -> None:
        rev_a, rev_b = "2" * 40, "3" * 40
        # Consecutive cache misses on different mathlib4 tips produce the exact same marker.
        miss_a = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_a,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="setup_failure",
            reason="cache-miss", detail=f"cache miss at {rev_a[:12]}",
        )
        miss_b = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_b,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="setup_failure",
            reason="cache-miss", detail=f"cache miss at {rev_b[:12]} (extra output)",
        )
        update_fail = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_b,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="setup_failure",
            reason="lake-update", detail="lake update error",
        )
        self.assertEqual(miss_a.marker, "setup:cache-miss")
        self.assertEqual(miss_a.marker, miss_b.marker)
        self.assertEqual(miss_a.fingerprint, miss_b.fingerprint)
        self.assertEqual(update_fail.marker, "setup:lake-update")
        self.assertNotEqual(miss_a.marker, update_fail.marker)

        # Consecutive 0-failure timeouts on the same toolchain deduplicate despite different tails.
        to_a = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_a,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="timeout",
            detail="[10/500] Building Mathlib.A",
        )
        to_b = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_b,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="timeout",
            detail="[19/500] Building Mathlib.B",
        )
        to_next_tc = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=rev_b,
            toolchain="leanprover/lean4:v4.39.0-rc1", status="timeout",
            detail="[19/500] Building Mathlib.B",
        )
        self.assertEqual(to_a.marker, "timeout:0:v4.38.0-rc1")
        self.assertEqual(to_a.marker, to_b.marker)
        self.assertEqual(to_a.fingerprint, to_b.fingerprint)
        self.assertEqual(to_next_tc.marker, "timeout:0:v4.39.0-rc1")
        self.assertNotEqual(to_a.marker, to_next_tc.marker)
        # All markers match MARKER regex.
        for outcome in (miss_a, update_fail, to_a, to_next_tc):
            self.assertEqual(mc.MARKER.findall(outcome.format_markdown()), [outcome.marker])

    def test_format_markdown_sanitizes_fences_and_markers(self) -> None:
        setup_fail = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="setup_failure",
            detail="oops\n```\n<!-- mathlib-canary: ok -->\n````\nend",
        )
        body = setup_fail.format_markdown()
        self.assertEqual(mc.MARKER.findall(body), [setup_fail.marker])
        self.assertEqual(body.count("```"), 2)  # only the real opening and closing fence

        build_fail = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="failure",
            failures=(("CslibFrontier.X", "```\n<!-- mathlib-canary: ok -->"),),
        )
        body2 = build_fail.format_markdown()
        self.assertEqual(mc.MARKER.findall(body2), [build_fail.marker])
        self.assertNotIn("```", body2)

    def test_tracking_issue_paginates_and_ignores_untrusted_posts(self) -> None:
        listed = [
            {"number": 77, "title": mc.ISSUE_TITLE, "body": "<!-- mathlib-canary: ok -->"},
            {"number": 88, "title": mc.ISSUE_TITLE, "body": "<!-- mathlib-canary: fail:1:aaaaaaaa -->"},
        ]
        details = {
            "repos/o/r/issues/77": {
                "number": 77, "title": mc.ISSUE_TITLE,
                "user": {"login": "external"}, "author_association": "NONE",
                "body": "<!-- mathlib-canary: ok -->",
            },
            "repos/o/r/issues/88": {
                "number": 88, "title": mc.ISSUE_TITLE,
                "user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
                "body": "<!-- mathlib-canary: fail:1:aaaaaaaa -->",
            },
        }
        page1 = [
            {"user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
             "body": f"run {i}\n\n<!-- mathlib-canary: fail:2:11111111 -->"}
            for i in range(100)
        ]
        page2 = [
            {"user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
             "body": "<!-- mathlib-canary: fail:3:22222222 -->\n<!-- mathlib-canary: fail:4:33333333 -->"},
            {"user": {"login": "outsider"}, "author_association": "NONE",
             "body": "<!-- mathlib-canary: fail:99:deadbeef -->"},
        ]

        def fake_out(cmd, *, cwd, env=None, timeout=3600):
            if cmd[:3] == ["gh", "issue", "list"]:
                self.assertEqual(cmd[cmd.index("--json") + 1], "number,title")
                return json.dumps(listed)
            if cmd[:4] == ["gh", "api", "--paginate", "--slurp"]:
                self.assertEqual(cmd[4], "repos/o/r/issues/88/comments?per_page=100")
                return json.dumps([page1, page2])
            if cmd[:2] == ["gh", "api"] and cmd[2] in details:
                return json.dumps(details[cmd[2]])
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch.object(bump_next, "out", side_effect=fake_out):
            issue = mc.tracking_issue("o/r", cwd=ROOT)
        self.assertEqual(issue, {"number": 88, "marker": "fail:4:33333333"})


class ExecuteCanaryTests(unittest.TestCase):
    def test_scrubs_tokens_never_pushes_and_falls_back_to_main(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tree = pathlib.Path(tmp) / "tree"
            seen_envs = []
            seen_cmds = []

            def fake_out(cmd, *, cwd, env=None, timeout=3600):
                seen_cmds.append(cmd)
                if env is not None:
                    seen_envs.append((cmd[0], env))
                if cmd[:2] == ["git", "ls-remote"]:
                    return ""  # simulate bump/next absent -> falls back to main
                if cmd[:3] == ["git", "worktree", "add"]:
                    tree.mkdir(parents=True)
                    (tree / "lakefile.toml").write_text(
                        'name = "x"\n[[require]]\nname = "cslib"\nrev = "a"\n'
                    )
                    (tree / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc2\n")
                    return ""
                if cmd[:2] == ["git", "rev-parse"]:
                    return BASE_SHA + "\n"
                return ""

            def fake_sh(cmd, *, cwd, env=None, timeout=3600):
                seen_cmds.append(cmd)
                if env is not None:
                    seen_envs.append((cmd[0], env))
                    if gh_out := env.get("GITHUB_OUTPUT"):
                        pathlib.Path(gh_out).write_text("restored=true\n")
                return mock.Mock(returncode=0, stdout="cache restored\n", stderr="")

            def fake_build(build_tree, *, env, timeout):
                seen_envs.append(("lake-build", env))
                log = (
                    "✖ [1/2] Building CslibFrontier.Alpha (1.0s)\n"
                    "error: CslibFrontier/Alpha.lean:5:2: Unknown identifier `foo`\n"
                )
                return 1, log, False, False

            with mock.patch.dict("os.environ", {"GH_TOKEN": "topsecret", "GITHUB_TOKEN": "t2"}), \
                    mock.patch.object(bump_next, "out", side_effect=fake_out), \
                    mock.patch.object(bump_next, "sh", side_effect=fake_sh):
                outcome = mc.execute_canary(
                    "o/r", tree, root=ROOT,
                    fetch_tip=lambda cwd: (MATHLIB_SHA, "leanprover/lean4:v4.38.0-rc1"),
                    build_fn=fake_build,
                )

            self.assertEqual(outcome.base_branch, "main")
            self.assertEqual(outcome.status, "failure")
            self.assertEqual(outcome.count, 1)
            self.assertEqual(outcome.failures[0][0], "CslibFrontier.Alpha")
            self.assertEqual((tree / "lean-toolchain").read_text(), "leanprover/lean4:v4.38.0-rc1\n")
            self.assertIn(MATHLIB_SHA, (tree / "lakefile.toml").read_text())
            # Never pushes or commits.
            self.assertFalse(any(cmd[:2] in (["git", "push"], ["git", "commit"]) for cmd in seen_cmds))
            # Every lake/cache command has tokens scrubbed.
            self.assertTrue(seen_envs)
            for label, env in seen_envs:
                self.assertNotIn("GH_TOKEN", env, label)
                self.assertNotIn("GITHUB_TOKEN", env, label)

    def test_cache_miss_fails_fast_without_running_build(self) -> None:
        for case, rc, out_text in (
            ("exit-0-no-restored", 0, "restored=false\n"),
            ("exit-125-unsafe", 125, ""),
        ):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                tree = pathlib.Path(tmp) / "tree"

                def fake_out(cmd, *, cwd, env=None, timeout=3600):
                    if cmd[:2] == ["git", "ls-remote"]:
                        return "sha\trefs/heads/bump/next\n"
                    if cmd[:3] == ["git", "worktree", "add"]:
                        tree.mkdir(parents=True)
                        (tree / "lakefile.toml").write_text(
                            'name = "x"\n[[require]]\nname = "cslib"\nrev = "a"\n'
                        )
                        (tree / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc2\n")
                        return ""
                    if cmd[:2] == ["git", "rev-parse"]:
                        return BASE_SHA + "\n"
                    return ""

                def fake_sh(cmd, *, cwd, env=None, timeout=3600):
                    if env and (gh_out := env.get("GITHUB_OUTPUT")) and out_text:
                        pathlib.Path(gh_out).write_text(out_text)
                    return mock.Mock(returncode=rc, stdout="no cache for rev\n", stderr="")

                build_called = mock.Mock(side_effect=AssertionError("must not run cold build"))
                with mock.patch.object(bump_next, "out", side_effect=fake_out), \
                        mock.patch.object(bump_next, "sh", side_effect=fake_sh), \
                        mock.patch("builtins.print"):
                    outcome = mc.execute_canary(
                        "o/r", tree, root=ROOT,
                        fetch_tip=lambda cwd: (MATHLIB_SHA, "leanprover/lean4:v4.38.0-rc1"),
                        build_fn=build_called,
                    )
                self.assertEqual(outcome.status, "setup_failure")
                self.assertEqual(outcome.reason, "cache-miss")
                self.assertEqual(outcome.marker, "setup:cache-miss")
                self.assertIn(MATHLIB_SHA[:12], outcome.detail)
                self.assertIn("cold Mathlib", outcome.detail)
                build_called.assert_not_called()

    def test_run_build_uses_new_session_and_drains_verbose_output(self) -> None:
        fake_proc = mock.Mock(stdout=mock.Mock(), returncode=0)
        with mock.patch.object(mc.subprocess, "Popen", return_value=fake_proc) as popen_mock, \
                mock.patch.object(
                    bump_next, "read_bounded_stream", return_value=(b"ok\n", True, False)
                ) as read_mock:
            rc, text, truncated, timed_out = mc.run_build(
                ROOT, env={"PATH": os.environ.get("PATH", "")}, timeout=60, max_bytes=128
            )
        self.assertEqual((rc, text, truncated, timed_out), (0, "ok\n", True, False))
        self.assertEqual(
            popen_mock.call_args.args[0],
            ["lake", "build", "--no-ansi", "@cslib-frontier", "CslibFrontierResults"],
        )
        self.assertTrue(popen_mock.call_args.kwargs["start_new_session"])
        self.assertFalse(read_mock.call_args.kwargs["terminate_on_truncate"])
        self.assertTrue(read_mock.call_args.kwargs["kill_process_group"])

    def test_write_summary_and_print_failures_include_full_module_list(self) -> None:
        failures = tuple((f"CslibFrontier.M{i:03d}", f"err {i}") for i in range(35))
        outcome = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="failure", failures=failures,
        )
        # Issue body stays capped at MAX_REPORTED_MODULES (20).
        issue_body = outcome.format_markdown()
        self.assertIn("`CslibFrontier.M019`", issue_body)
        self.assertNotIn("`CslibFrontier.M020`", issue_body)
        self.assertIn("and 15 more failing modules", issue_body)

        # Step summary includes all failing modules up to MAX_SUMMARY_MODULES.
        with tempfile.TemporaryDirectory() as tmp:
            summary_file = pathlib.Path(tmp) / "summary.md"
            with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_file)}):
                mc.write_summary(outcome, run_url="https://github.com/o/r/actions/runs/77")
            summary_text = summary_file.read_text()
        self.assertIn("`CslibFrontier.M000`", summary_text)
        self.assertIn("`CslibFrontier.M034`", summary_text)
        self.assertNotIn("more failing module", summary_text)

        # Stdout helper emits all failing modules up to its limit and redacts secrets.
        secret_tok = "ghp_0123456789abcdef0123456789abcdef0123"
        secret_outcome = mc.CanaryOutcome(
            base_branch="bump/next", base_sha=BASE_SHA, mathlib_rev=MATHLIB_SHA,
            toolchain="leanprover/lean4:v4.38.0-rc1", status="failure",
            failures=(("CslibFrontier.Secret", f"token {secret_tok}"),),
        )
        lines: list[str] = []
        with mock.patch.dict(os.environ, {"GH_TOKEN": secret_tok}), \
                mock.patch("builtins.print", side_effect=lambda *a, **kw: lines.append(" ".join(map(str, a)))):
            mc.print_failures(outcome, limit=25)
            mc.print_failures(secret_outcome)
        joined = "\n".join(lines)
        self.assertIn("CslibFrontier.M024", joined)
        self.assertNotIn("CslibFrontier.M025", joined)
        self.assertIn("10 more failing modules", joined)
        self.assertNotIn(secret_tok, joined)
        self.assertIn("***", joined)

    def test_workflow_invariants(self) -> None:
        wf = (ROOT / ".github/workflows/mathlib-canary.yml").read_text()
        self.assertIn("if: github.repository == 'cslib-community/cslib-frontier'", wf)
        self.assertIn("runs-on: ubuntu-24.04", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertNotIn("contents: write", wf)
        self.assertIn("issues: write", wf)


if __name__ == "__main__":
    unittest.main()
