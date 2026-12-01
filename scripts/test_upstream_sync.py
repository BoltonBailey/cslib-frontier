#!/usr/bin/env python3
"""Regression tests for upstream status reports, without network access."""

from __future__ import annotations

import contextlib
import datetime as dt
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import upstream_sync  # noqa: E402


class UpstreamSyncTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory(prefix="test-upstream-sync-")
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        (self.repo / "CslibFrontier").mkdir()
        root = patch.object(upstream_sync, "ROOT", self.repo)
        root.start()
        self.addCleanup(root.stop)

    def report(self, lakefile: str, head: str) -> str:
        (self.repo / "lakefile.toml").write_text(lakefile)
        out = io.StringIO()
        with patch.object(sys, "argv", ["upstream_sync.py"]), \
                patch.object(upstream_sync, "run", return_value=f"{head}\trefs/heads/main\n"), \
                contextlib.redirect_stdout(out):
            upstream_sync.main()
        return out.getvalue()

    def test_only_actual_line_comments_are_markers(self) -> None:
        path = Path("CslibFrontier/Markers.lean")
        (self.repo / path).write_text(
            "module\n/- Example with /- nesting -/:\n-- upstream: submitted #1\n-/\n"
            'def exampleText := r#"\n-- upstream: submitted #2\n"#\n'
            "-- upstream: submitted #3 @abcdef0\n"
            "  -- upstream: vendored owner:feature/branch @1234567\n"
        )
        self.assertEqual(upstream_sync.markers(), [
            (path, "submitted #3 @abcdef0"),
            (path, "vendored owner:feature/branch @1234567"),
        ])

    def test_pin_is_read_from_its_toml_table_regardless_of_key_order(self) -> None:
        head = "b" * 40
        report = self.report(
            '# name = "cslib"\n# rev = "aaaaaaaa"\n'
            "[[require]]\nrev = 'bbbbbbbb'\nname = 'cslib'\n"
            '[[require]]\nname = "other"\nrev = "cccccccc"\n', head)
        self.assertIn("cslib pin bbbbbbbb, upstream main bbbbbbbb: CURRENT", report)

    def test_offline_classifies_the_status_not_its_explanation(self) -> None:
        (self.repo / "CslibFrontier/Markers.lean").write_text(
            "module\n-- upstream: candidate (not submitted #1)\n"
            "-- upstream: candidate (related to vendored owner:feature/branch)\n"
            "-- upstream: submitted #3 @abcdef0\n"
        )
        out = io.StringIO()
        with patch.object(sys, "argv", ["upstream_sync.py", "--offline"]), \
                patch.object(upstream_sync, "run") as run, contextlib.redirect_stdout(out):
            upstream_sync.main()
        run.assert_not_called()
        self.assertEqual(out.getvalue(), "#3: 1 file(s)\n")

    def test_missing_pin_does_not_borrow_another_dependency_revision(self) -> None:
        report = self.report(
            '[[require]]\nname = "cslib"\npath = "../cslib"\n'
            '[[require]]\nname = "other"\nrev = "aaaaaaaa"\n', "a" * 40)
        self.assertIn("cslib pin ?, upstream main aaaaaaaa: UNTRACKED", report)

    def test_different_hash_does_not_imply_ancestry(self) -> None:
        report = self.report('[[require]]\nname = "cslib"\nrev = "aaaaaaaa"\n', "b" * 40)
        self.assertIn("cslib pin aaaaaaaa, upstream main bbbbbbbb: DIFFERS", report)

    def test_offline_impact_and_json_report_downstream_unblocks(self) -> None:
        (self.repo / "lakefile.toml").write_text(
            '[[require]]\nname = "cslib"\nrev = "1234567890abcdef"\n', encoding="utf-8"
        )
        (self.repo / "CslibFrontier/Init.lean").write_text(
            "module\n-- upstream: local-only (root)\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/Sub.lean").write_text(
            "module\n-- upstream: submitted #101 @abcdef01\npublic import CslibFrontier.Init\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/ClientA.lean").write_text(
            "module\n-- upstream: candidate\npublic import CslibFrontier.Sub\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/ClientB.lean").write_text(
            "module\n-- upstream: candidate\nimport CslibFrontier.ClientA\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/BlockHost.lean").write_text(
            "module\n-- upstream: candidate\npublic import CslibFrontier.Init\n"
            "-- upstream: submitted #102 @fedcba98\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/BlockUser.lean").write_text(
            "module\n-- upstream: candidate\nimport CslibFrontier.BlockHost\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/Vend.lean").write_text(
            "module\n-- upstream: vendored alice:feat/x @11111111 (unsubmitted)\n",
            encoding="utf-8",
        )
        (self.repo / "CslibFrontier/VendClient.lean").write_text(
            "module\n-- upstream: candidate\nimport CslibFrontier.Vend\n",
            encoding="utf-8",
        )

        text_out = io.StringIO()
        with patch.object(upstream_sync, "run") as run, contextlib.redirect_stdout(text_out):
            upstream_sync.main(["--offline", "--impact"])
        run.assert_not_called()
        lines = text_out.getvalue()
        self.assertIn("#101: 1 file(s) (unblocks 1, 2 transitive downstream)", lines)
        self.assertIn(
            "#102: 1 file(s) (unblocks 0, 0 transitive downstream, 1 block copy(ies), "
            "2 downstream w/ blocks)",
            lines,
        )
        self.assertIn("alice:feat/x: 1 file(s) (unblocks 1, 1 transitive downstream)", lines)

        json_out = io.StringIO()
        with patch.object(upstream_sync, "run") as run, contextlib.redirect_stdout(json_out):
            upstream_sync.main(["--offline", "--json"])
        run.assert_not_called()
        payload = json.loads(json_out.getvalue())
        self.assertEqual(payload["mode"], "offline")
        self.assertEqual(payload["pin"]["recorded"], "1234567890abcdef")
        by_pr = {r["pr"]: r for r in payload["submitted_prs"]}
        self.assertEqual(by_pr[101]["impact"]["direct_unblocks"], 1)
        self.assertEqual(by_pr[101]["impact"]["transitive_downstream"], 2)
        self.assertEqual(by_pr[102]["impact"]["block_module_count"], 1)
        self.assertEqual(by_pr[102]["impact"]["transitive_downstream_with_blocks"], 2)
        self.assertEqual(payload["vendored_branches"][0]["impact"]["direct_unblocks"], 1)

    def test_online_json_and_text_flag_closed_merged_moved_stale_and_gone(self) -> None:
        (self.repo / "lakefile.toml").write_text(
            '[[require]]\nname = "cslib"\nrev = "aaaaaaaa"\n', encoding="utf-8"
        )
        (self.repo / "CslibFrontier/PrMerged.lean").write_text(
            "module\n-- upstream: submitted #10 @11111111\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/PrClosed.lean").write_text(
            "module\n-- upstream: submitted #20 @22222222\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/ClosedDep.lean").write_text(
            "module\n-- upstream: candidate\nimport CslibFrontier.PrClosed\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/PrStale.lean").write_text(
            "module\n-- upstream: submitted #30 @33333333\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/PrFresh.lean").write_text(
            "module\n-- upstream: submitted #40 @44444444\n", encoding="utf-8"
        )
        (self.repo / "CslibFrontier/VendGone.lean").write_text(
            "module\n-- upstream: vendored bob:old-branch @55555555\n", encoding="utf-8"
        )

        fixed_now = dt.datetime(2026, 6, 1, 0, 0, tzinfo=dt.timezone.utc)
        pr_responses = {
            "10": {
                "state": "MERGED",
                "headRefOid": "11111111" * 5,
                "mergeCommit": {"oid": "99999999" * 5},
                "title": "Merged feature",
                "updatedAt": "2026-05-30T00:00:00Z",
            },
            "20": {
                "state": "CLOSED",
                "headRefOid": "22222222" * 5,
                "mergeCommit": None,
                "title": "Withdrawn attempt",
                "updatedAt": "2026-05-15T00:00:00Z",
            },
            "30": {
                "state": "OPEN",
                "headRefOid": "33333333" * 5,
                "mergeCommit": None,
                "title": "Long-waiting PR",
                "updatedAt": "2026-04-01T00:00:00Z",  # 61 days old
            },
            "40": {
                "state": "OPEN",
                "headRefOid": "44444444" * 5,
                "mergeCommit": None,
                "title": "Active PR",
                "updatedAt": "2026-05-29T00:00:00Z",  # 3 days old
            },
        }

        def fake_run(*cmd: str) -> str:
            if cmd[:2] == ("git", "ls-remote"):
                if "leanprover/cslib" in cmd[2]:
                    return ("a" * 40) + "\trefs/heads/main\n"
                return ""  # bob:old-branch gone
            if cmd[:3] == ("gh", "pr", "view"):
                return json.dumps(pr_responses[cmd[3]])
            raise AssertionError(f"unexpected command: {cmd}")

        json_out = io.StringIO()
        with patch.object(upstream_sync, "run", side_effect=fake_run), \
                patch.object(upstream_sync, "utc_now", return_value=fixed_now), \
                contextlib.redirect_stdout(json_out):
            upstream_sync.main(["--json", "--stale-days", "30"])
        report = json.loads(json_out.getvalue())
        self.assertEqual(report["pin"]["state"], "CURRENT")
        prs = {r["pr"]: r for r in report["submitted_prs"]}
        self.assertEqual(prs[10]["action"], "adopt_and_shim")
        self.assertEqual(prs[20]["action"], "closed_unmerged")
        self.assertEqual(prs[20]["impact"]["direct_unblocks"], 1)
        self.assertTrue(prs[30]["stale"])
        self.assertEqual(prs[30]["days_since_update"], 61)
        self.assertEqual(prs[30]["action"], "stale_open_pr")
        self.assertFalse(prs[40]["stale"])
        self.assertEqual(prs[40]["action"], "none")
        self.assertEqual(report["vendored_branches"][0]["action"], "branch_gone")
        att_targets = {a["target"]: a["kind"] for a in report["attention"]}
        self.assertEqual(
            att_targets,
            {
                "#10": "adopt_and_shim",
                "#20": "closed_unmerged",
                "#30": "stale_open_pr",
                "bob:old-branch": "branch_gone",
            },
        )

        text_out = io.StringIO()
        with patch.object(upstream_sync, "run", side_effect=fake_run), \
                patch.object(upstream_sync, "utc_now", return_value=fixed_now), \
                contextlib.redirect_stdout(text_out):
            upstream_sync.main(["--impact", "--stale-days", "30"])
        txt = text_out.getvalue()
        self.assertIn("#10 MERGED as 99999999", txt)
        self.assertIn("#20 CLOSED", txt)
        self.assertIn("#20 note: CLOSED UNMERGED 'Withdrawn attempt' (unblocks 1", txt)
        self.assertIn("#30 note: STALE (61d inactive) 'Long-waiting PR'", txt)
        self.assertIn("bob:old-branch BRANCH GONE", txt)


if __name__ == "__main__":
    unittest.main()
