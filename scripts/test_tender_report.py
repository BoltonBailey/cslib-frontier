"""Tests for the tender report's classification of open PRs, from fixtures without the network."""

from __future__ import annotations

import contextlib
from datetime import timedelta
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records as gr  # noqa: E402
import tender_report as tr  # noqa: E402
from test_gh_records import OLD, REPO, T0, fake_github, permission, stamp  # noqa: E402

NOW = T0 + timedelta(hours=24)
MAIN_REF = f"repos/{REPO}/git/ref/heads/main"


def sha(number: int) -> str:
    return format(number, "040x")


def pr(number: int, *, head: str | None = None, base: str = "main", draft: bool = False,
       ref: str | None = None) -> dict:
    return {"number": number, "title": f"PR {number}", "html_url": f"https://x/pull/{number}",
            "draft": draft, "created_at": stamp(-48), "user": {"login": "author"}, "body": "",
            "node_id": f"N{number}",
            "head": {"sha": head or sha(number), "ref": ref or f"feat/{number}",
                     "repo": {"full_name": REPO}},
            "base": {"ref": base}}


def comment(body: str, hours: float, login: str = "SamuelSchlesinger",
            author_association: str = "") -> dict:
    event = {"event": "commented", "created_at": stamp(hours), "body": body,
             "user": {"login": login}, "html_url": f"https://x/c/{hours}"}
    if author_association:
        event["author_association"] = author_association
    return event


def review(state: str, commit: str, hours: float, body: str = "", login: str = "rev") -> dict:
    return {"event": "reviewed", "submitted_at": stamp(hours), "state": state, "commit_id": commit,
            "body": body, "user": {"login": login}, "html_url": f"https://x/r/{hours}"}


def approve(number: int, hours: float = 1, extra: str = "", head: str | None = None,
            login: str = "SamuelSchlesinger") -> dict:
    return comment(f"**APPROVE** at `{head or sha(number)}` by `rev-{number}`{extra}", hours,
                   login)


def runs(conclusion: str | None = "success", status: str = "completed", app: int = 15368) -> dict:
    return {"total_count": 1, "check_runs": [
        {"name": "ci-checks", "status": status, "conclusion": conclusion,
         "started_at": stamp(2), "app": {"id": app}}]}


def routes(pulls: list[dict], timelines: dict[int, list[dict]], checks: dict[int, dict] = {},
           mergeable: dict[int, object] = {}, extra: dict | None = None) -> dict:
    found = {f"repos/{REPO}/pulls?state=open&per_page=100": pulls,
             MAIN_REF: {"object": {"sha": sha(9000)}}}
    for number, events in timelines.items():
        found[f"repos/{REPO}/issues/{number}/timeline?per_page=100"] = events
    for number, value in checks.items():
        head = next(p["head"]["sha"] for p in pulls if p["number"] == number)
        found[f"repos/{REPO}/commits/{head}/check-runs?check_name=ci-checks&filter=all"
              "&per_page=100"] = value
    for number, value in mergeable.items():
        found[f"repos/{REPO}/pulls/{number}"] = value
    found.update(extra or {})
    return found


class TenderReportTests(unittest.TestCase):
    def setUp(self):
        held = "HOLD owner=rev until=2026-11-22T00:00Z reason=wait for #9"
        pulls = [pr(n) for n in (1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17)]
        pulls[3] = pr(4)
        pulls += [pr(5, base="feat/lower"), pr(11, draft=True), pr(13, base="feat/14")]
        timelines = {
            1: [approve(1)],
            2: [approve(2), comment(held, 2)],
            3: [approve(3, extra="\n\nQueueing held until #7 lands.")],
            4: [approve(4, head=OLD)],
            5: [approve(5)],
            6: [approve(6), {"event": "automatic_base_change_succeeded", "created_at": stamp(3)}],
            7: [approve(7)],
            8: [approve(8), {"event": "added_to_merge_queue", "created_at": stamp(2)}],
            9: [comment("HOLD owner=x until=2026-11-20T13:00Z reason=old", 0),
                comment(f"CLAIM review head={sha(9)} by=rev-9 until=2026-11-20T14:00Z", 1)],
            10: [approve(10), comment(f"**REQUEST_CHANGES** at {sha(10)} by `other`", 2)],
            11: [],
            12: [comment(f"Agent review: APPROVED at exact head {sha(12)} (PR #12)", 1)],
            13: [approve(13)],
            14: [],
            15: [review("approved", sha(15), 1, "Looks right.")],
            16: [approve(16)],
            17: [approve(17), comment(
                f"CLAIM review head={sha(17)} by=rev-17 until=2026-11-21T12:30Z", 23.5)],
        }
        self.run_routes = routes(
            pulls, timelines,
            checks={1: runs(), 3: runs(), 7: runs(None, "in_progress"), 12: runs(),
                    15: {"check_runs": runs()["check_runs"] + [
                        {**runs("failure")["check_runs"][0], "started_at": stamp(3)},
                        {**runs("success", app=1)["check_runs"][0], "started_at": stamp(4)}]},
                    16: runs(), 17: runs()},
            mergeable={1: {"mergeable": True}, 3: {"mergeable": True}, 7: {"mergeable": None},
                       12: {"mergeable": True}, 15: {"mergeable": True},
                       16: {"mergeable": False}, 17: {"mergeable": True}},
            extra={f"repos/{REPO}/pulls?state=closed&head=o:feat%2Flower&per_page=100":
                   [{"number": 50, "merged_at": stamp(5)}]})
        self.gh = fake_github(self.run_routes)
        self.report = tr.build_report(self.gh, NOW, sleep=lambda s: None)

    def numbers(self, key: str) -> list[int]:
        return [entry["number"] for entry in self.report[key]]

    def test_ready_rows_carry_the_queue_command(self):
        self.assertEqual(self.numbers("ready"), [1])
        self.assertEqual(self.report["ready"][0]["command"],
                         f"python3 {tr.TRUSTED}/scripts/queue_pr.py 1 {sha(1)} --repo {REPO}")

    def test_free_text_holds_and_other_approvals_need_reading(self):
        self.assertEqual(self.numbers("needs_check"), [3, 12, 17])
        three, twelve, seventeen = self.report["needs_check"]
        self.assertIn("Queueing held until #7 lands.", three["reasons"][0])
        self.assertIn("is not a verdict line", twelve["reasons"][0])
        self.assertEqual(seventeen["reasons"], [
            "[review CLAIM](https://x/c/23.5) by `rev-17` active until 2026-11-21T12:15Z"])

    def test_sequencing_unswept_holds_claims_and_questionable_approvals_need_reading(self):
        cases = {
            21: ([approve(21, hours=1),
                  comment("The queue now has #8474 ahead. I'll verify the delta before queueing.",
                          2, "edemaine")], ""),
            22: ([comment("HOLD owner=maintainer until=2026-11-20T13:00Z reason=needs check", 0.2),
                  approve(22, hours=1)], ""),
            23: ([comment(f"CLAIM review head={sha(23)} by=rev-x until=2026-11-21T12:40Z", 23.5),
                  approve(23, hours=23.6)], ""),
            24: ([comment(f"**REQUEST_CHANGES** at {sha(24)} by rev-b", 0.5),
                  approve(24, hours=1)], ""),
            25: ([comment(f"**APPROVE** at {sha(25)}", 1)], ""),
            26: ([comment(f"**APPROVE** at {sha(26)} by worker-x", 1)],
                 "`worker-x` (Jetski worker agent). This is agent action."),
        }
        pulls = []
        for number, (_, body) in cases.items():
            item = pr(number)
            item["body"] = body
            pulls.append(item)
        gh = fake_github(routes(pulls, {n: ev for n, (ev, _) in cases.items()},
                                checks={n: runs() for n in cases},
                                mergeable={n: {"mergeable": True} for n in cases}))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual(report["ready"], [])
        self.assertEqual([e["number"] for e in report["needs_check"]], sorted(cases))

    def test_supersedes_and_unlabelled_or_formal_change_requests(self):
        cases = {
            # Supersedes clears a prior REQUEST_CHANGES by rev-a -> ready!
            31: [comment(f"**REQUEST_CHANGES** at {sha(31)} by rev-a", 0.5),
                 approve(31, hours=1, extra="\n\nSupersedes: rev-a — fixed the nit")],
            # Unlabelled **REQUEST_CHANGES** (reviewer=="") without Supersedes -> needs_check!
            32: [comment(f"**REQUEST_CHANGES** at {sha(32)}", 0.5),
                 approve(32, hours=1)],
            # Unlabelled **REQUEST_CHANGES** (reviewer=="") WITH Supersedes -> ready!
            33: [comment(f"**REQUEST_CHANGES** at {sha(33)}", 0.5),
                 approve(33, hours=1, extra="\n\nSupersedes: addressed all comments")],
            # Formal CHANGES_REQUESTED whose body is unlabelled **REQUEST_CHANGES** -> needs_check!
            34: [review("changes_requested", sha(34), 0.5,
                        body=f"**REQUEST_CHANGES** at {sha(34)}", login="rev"),
                 approve(34, hours=1)],
            # Formal CHANGES_REQUESTED by another reviewer without Supersedes -> needs_check!
            35: [review("changes_requested", sha(35), 0.5, body="Fix edge case.", login="rev-a"),
                 approve(35, hours=1)],
            # Formal CHANGES_REQUESTED cleared by Supersedes -> ready!
            36: [review("changes_requested", sha(36), 0.5, body="Fix edge case.", login="rev-a"),
                 approve(36, hours=1, extra="\n\nSupersedes: rev-a — edge case fixed")],
            # Fenced Supersedes does NOT clear REQUEST_CHANGES -> needs_check!
            37: [comment(f"**REQUEST_CHANGES** at {sha(37)} by rev-a", 0.5),
                 approve(37, hours=1, extra="\n\n```\nSupersedes: rev-a — quoted\n```")],
        }
        gh = fake_github(routes(
            [pr(n) for n in cases], cases,
            checks={n: runs() for n in cases},
            mergeable={n: {"mergeable": True} for n in cases},
        ))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual([e["number"] for e in report["ready"]], [31, 33, 36])
        self.assertEqual([e["number"] for e in report["needs_check"]], [32, 34, 35, 37])
        # Direct check for a formal CHANGES_REQUESTED Verdict with reviewer=="" + another's APPROVE.
        item = pr(38)
        rev_post = gr.Post(NOW - timedelta(hours=2), "", "", "https://x/r/1", "review", seq=1,
                           state="changes_requested", commit=sha(38), writer=True)
        app_post = gr.Post(NOW - timedelta(hours=1), "SamuelSchlesinger",
                           f"**APPROVE** at {sha(38)} by rev-38", "https://x/c/2", "comment",
                           seq=2, writer=True)
        fake_verdicts = [
            gr.Verdict("REQUEST_CHANGES", sha(38), rev_post, formal=True, reviewer=""),
            gr.Verdict("APPROVE", sha(38), app_post, formal=False, reviewer="rev-38"),
        ]
        with mock.patch.object(tr.gr, "posts", return_value=[rev_post, app_post]), \
             mock.patch.object(tr.gr, "verdicts", return_value=fake_verdicts), \
             mock.patch.object(tr.gr, "current_approval", return_value=fake_verdicts[1]):
            analysis = tr.analyze(item, [], lambda _: True)
        self.assertTrue(analysis.at_head)
        self.assertEqual(len(analysis.notes), 1)
        self.assertIn("Supersedes:", analysis.notes[0])

    def test_other_approval_ignores_fenced_code_blocks(self):
        cases = {
            51: [comment(f"Example:\n```\nAPPROVED {sha(51)}\n```", 1)],
            52: [comment(f"Example:\n~~~text\nAPPROVED at {sha(52)}\n~~~", 1)],
            53: [comment(f"1. Note:\n   ```markdown\n   APPROVED {sha(53)}\n   ```", 1)],
            54: [comment(f"APPROVED\n```\n{sha(54)}\n```", 1)],
            55: [comment(f"```foo``` inline\n\nAgent review: APPROVED {sha(55)}", 1)],
        }
        gh = fake_github(routes(
            [pr(n) for n in cases], cases,
            checks={n: runs() for n in cases},
            mergeable={n: {"mergeable": True} for n in cases},
        ))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual(report["ready"], [])
        self.assertEqual([e["number"] for e in report["needs_check"]], [55])
        self.assertEqual([e["number"] for e in report["needs_review"]], [51, 52, 53, 54, 55])
        for n in (51, 52, 53, 54):
            items = gr.posts(pr(n), cases[n], lambda _: True)
            self.assertIsNone(tr.other_approval(items, sha(n)), f"PR {n} should not match")
        self.assertIsNotNone(tr.other_approval(gr.posts(pr(55), cases[55], lambda _: True), sha(55)))

    def test_records_from_accounts_without_write_access_do_not_count(self):
        release = "HOLD-RELEASED by=maintainer reason=fine"
        held = "HOLD owner=maintainer until=2026-11-22T00:00Z reason=statement review"
        cases = {
            # An approval nobody with write access gave: not approved at all.
            41: [approve(41, login="mallory")],
            42: [review("approved", sha(42), 1, "Looks right.", login="mallory")],
            43: [comment(f"Agent review: APPROVED at exact head {sha(43)}", 1, "mallory")],
            # Approved, then an outside request for changes, hold and claim: still ready, but
            # listed for a person to read.
            44: [approve(44), comment(f"**REQUEST_CHANGES** at {sha(44)} by rev-44", 2, "mallory"),
                 comment("HOLD owner=m until=2026-11-30T00:00Z reason=mine", 3, "drive-by"),
                 comment(f"CLAIM review head={sha(44)} by=m until=2026-11-21T12:40Z", 23.5,
                         "mallory")],
            # The maintainer's hold: released from the maintainer's account, and from no other.
            45: [comment(held, 0.5), approve(45), comment(release, 2, "mallory")],
            46: [comment(held, 0.5), approve(46), comment(release, 2, "other-fleet")],
            47: [comment(held, 0.5), approve(47), comment(release, 2)],
        }
        gh = fake_github(routes(
            [pr(n) for n in cases], cases, checks={n: runs() for n in cases},
            mergeable={n: {"mergeable": True} for n in cases},
            extra={**permission("mallory", "read"), **permission("drive-by", "none")}))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual([e["number"] for e in report["ready"]], [47])
        self.assertEqual([e["number"] for e in report["needs_check"]], [44])
        self.assertEqual(report["needs_check"][0]["reasons"], [
            "[review records](https://x/c/23.5) from `drive-by`, `mallory`, without write access, "
            f"do not count: CLAIM review head={sha(44)} by=m until=2026-11-21T12:40Z"])
        blocked = {e["number"]: e["reasons"] for e in report["blocked"]}
        self.assertEqual(sorted(blocked), [45, 46])
        self.assertEqual(blocked[45], blocked[46])
        self.assertIn("HOLD by `maintainer`", blocked[45][0])
        self.assertEqual((report["restack"], report["expired_holds"], report["stale_claims"]),
                         ([], [], []))
        # A permission that cannot be read, a 404 included, stops the report: it must not drop
        # the hold on #45.
        unreadable = fake_github(routes(
            [pr(45)], {45: cases[45]}, extra=permission("SamuelSchlesinger", None)))
        with self.assertRaisesRegex(gr.GitHubError, "HTTP 404"):
            tr.build_report(unreadable, NOW, sleep=lambda s: None)
        # One permission lookup per account across the whole scan.
        lookups = [e for _, e, _ in gh._run.calls if "/collaborators/" in e]
        self.assertEqual(sorted(lookups), sorted(
            f"repos/{REPO}/collaborators/{login}/permission"
            for login in ("SamuelSchlesinger", "author", "drive-by", "mallory", "other-fleet")))

    def test_bot_reviews_skip_collaborator_lookup_while_non_bots_fail_closed(self):
        copilot = {"login": "Copilot", "type": "Bot"}
        bot_comment = {"event": "reviewed", "submitted_at": stamp(0.5), "state": "commented",
                       "commit_id": sha(48), "body": "Suggestion.", "user": copilot,
                       "html_url": "https://x/r/copilot"}
        bot_approve = {"event": "reviewed", "submitted_at": stamp(1), "state": "approved",
                       "commit_id": sha(49), "body": "Looks good.", "user": copilot,
                       "html_url": "https://x/r/copilot-approve"}
        gh = fake_github(routes(
            [pr(48), pr(49)], {48: [bot_comment, approve(48)], 49: [bot_approve]},
            checks={48: runs(), 49: runs()},
            mergeable={48: {"mergeable": True}, 49: {"mergeable": True}},
            extra=permission("Copilot", None)))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual([e["number"] for e in report["ready"]], [48])
        self.assertEqual([e["number"] for e in report["needs_review"]], [49])
        lookups = [e for _, e, _ in gh._run.calls if "/collaborators/" in e]
        self.assertEqual(sorted(lookups), sorted(
            f"repos/{REPO}/collaborators/{login}/permission"
            for login in ("SamuelSchlesinger", "author")))
        # A non-Bot account returning 404 still fails closed.
        non_bot = {**bot_comment, "user": {"login": "Copilot", "type": "User"}}
        failing = fake_github(routes([pr(48)], {48: [non_bot, approve(48)]},
                                     extra=permission("Copilot", None)))
        with self.assertRaisesRegex(gr.GitHubError, "HTTP 404"):
            tr.build_report(failing, NOW, sleep=lambda s: None)

    def test_blocked_rows_name_their_reasons(self):
        reasons = {e["number"]: e["reasons"] for e in self.report["blocked"]}
        self.assertEqual(sorted(reasons), [2, 7, 13, 15, 16])
        self.assertEqual(reasons[2], ["HOLD by `rev` until 2026-11-22T00:00Z: wait for #9"])
        self.assertEqual(reasons[7], ["required checks pending",
                                      "GitHub has not computed mergeability yet"])
        self.assertEqual(reasons[13], ["stacked on open #14"])
        self.assertEqual(reasons[15], ["required checks failed: ci-checks"])
        self.assertEqual(reasons[16], ["conflicts with `main`"])

    def test_restack_candidates(self):
        rows = {e["number"]: e for e in self.report["restack"]}
        self.assertEqual(sorted(rows), [4, 5, 6])
        self.assertEqual(rows[4]["situation"], "head moved since approval")
        self.assertIn(f"check_restack.py {OLD} {sha(4)}", rows[4]["next"])
        self.assertEqual(rows[5]["situation"], "lower PR #50 merged; approved head unchanged")
        self.assertTrue(
            rows[6]["situation"].startswith("retargeted to `main` at 2026-11-20T15:00Z"))

    def test_expired_holds_and_claims_are_listed(self):
        self.assertEqual(self.report["expired_holds"],
                         [{"number": 9, "owner": "x", "until": "2026-11-20T13:00Z",
                           "reason": "old", "url": "https://x/c/0"}])
        self.assertEqual([(c["number"], c["by"], c["until"]) for c in self.report["stale_claims"]],
                         [(9, "rev-9", "2026-11-20T13:45Z")])

    def test_queued_requested_changes_and_drafts_are_left_out(self):
        listed = {e["number"] for key in ("ready", "needs_check", "blocked", "restack", "released")
                  for e in self.report[key]}
        self.assertFalse(listed & {8, 10, 11, 14})
        self.assertEqual((self.report["scanned"], self.report["drafts_scanned"]), (17, 1))

    def test_render_and_json_entry_point(self):
        text = tr.render(self.report)
        for heading in ("## Ready to queue (1)", "## Needs a human-readable check (3)",
                        "## Restack candidates (3)", "## Expired HOLD lines (1)"):
            self.assertIn(heading, text)
        out = io.StringIO()
        with mock.patch.object(tr.gr, "GitHub", return_value=fake_github(self.run_routes)), \
                mock.patch.object(tr.gr, "utcnow", return_value=NOW), \
                contextlib.redirect_stdout(out):
            self.assertEqual(tr.main(["--json", "--pr", "1", "--pr", "2"]), 0)
        report = json.loads(out.getvalue())
        self.assertEqual(([e["number"] for e in report["ready"]], report["scanned"]), ([1], 2))

    def test_unknown_pr_numbers_are_refused(self):
        with self.assertRaisesRegex(gr.GitHubError, "not open: #99"):
            tr.build_report(fake_github(self.run_routes), NOW, [1, 99])


class ActionTests(unittest.TestCase):
    def test_one_assignment_per_head(self):
        pulls = [pr(n) for n in range(1, 15)]
        pulls[6]["body"] = "Depends-on: #1"
        events = {n: [] for n in range(1, 15)}
        events.update({
            1: [comment(f"**REQUEST_CHANGES** at {sha(1)} by rev", 22)],
            2: [comment(f"**REQUEST_CHANGES** at {sha(2)} by rev", -30),
                comment("Tested the change", 10, login="author")],
            3: [approve(3, head=OLD)],
            4: [comment(f"CLAIM review head={sha(4)} by=r until=2026-11-21T12:20Z", 23.75)],
            5: [comment(f"**REQUEST_CHANGES** at {sha(5)} by rev-5", 0), approve(5)],
            6: [comment("HOLD owner=r until=2026-11-21T13:00Z reason=check source", 23)],
            8: [comment(f"Scope APPROVED at {sha(8)}", 10)],
            14: [approve(14), {"event": "removed_from_merge_queue", "created_at": stamp(4)}],
        })
        gh = fake_github(routes(pulls, events, checks={5: runs(), 8: runs(), 14: runs()},
                                mergeable={n: {"mergeable": True} for n in (5, 8, 14)}))
        with mock.patch.object(tr, "action_status", return_value={
                n: {"ci": "failure" if n == 9 else "success",
                    "mergeable": "CONFLICTING" if n == 10 else "MERGEABLE",
                    "changed": n == 11} for n in range(1, 13)}):
            report = tr.build_report(gh, NOW, actions=True)
        self.assertEqual(len(report["actions"]), len(pulls))
        rows = {r["number"]: r for r in report["actions"]}
        self.assertEqual([rows[n]["action"] for n in range(1, 15)], [
            "Answer review", "Check response", "Check replay", "Await verdict",
            "Verify before queue", "Check hold or stack", "Check dependency",
            "Check review evidence", "Inspect failed checks", "Resolve conflict",
            "Refresh PR", "Review", "Recheck CI and base", "Investigate queue removal"])
        self.assertEqual(rows[1]["age"], "2h")
        self.assertEqual(rows[2]["owner"], "rev")
        self.assertIn("Check replay", tr.render_actions(report))

    def test_new_request_after_author_response(self):
        request = f"**REQUEST_CHANGES** at {sha(1)} by rev"
        events = [comment(request, 5), comment("Updated", 10, login="author"), comment(request, 17)]
        gh = fake_github(routes([pr(1)], {1: events}))
        with mock.patch.object(tr, "action_status", return_value={}):
            row, = tr.build_report(gh, NOW, actions=True)["actions"]
        self.assertEqual((row["action"], row["owner"]), ("Answer review", "author"))
        self.assertEqual((row["url"], row["age"]), ("https://x/c/17", "7h"))
        self.assertIn("https://x/c/5", str(row["flags"]))

    def test_batch_rejects_moved_incomplete_and_unavailable_heads(self):
        analyses = [tr.analyze(pr(n), [], lambda _: True) for n in range(1, 42)]
        check = {"name": "ci-checks", "status": "COMPLETED", "conclusion": "SUCCESS",
                 "checkSuite": {"app": {"databaseId": 15368}}}
        nodes = []
        for n in range(1, 41):
            contexts = {"pageInfo": {"hasNextPage": n == 3}, "nodes": [check]}
            commit = {"oid": sha(n), "committedDate": stamp(1),
                      "statusCheckRollup": {"contexts": contexts}}
            nodes.append({"id": f"N{n}", "state": "OPEN", "isDraft": False,
                          "baseRefName": "main", "headRefOid": OLD if n == 2 else sha(n),
                          "mergeable": "MERGEABLE", "mergeQueueEntry": None,
                          "commits": {"nodes": [{"commit": commit}]}})
        gh = mock.Mock()
        gh.graphql.side_effect = [{"data": {"nodes": nodes}}, gr.GitHubError("unavailable")]
        with contextlib.redirect_stderr(io.StringIO()):
            status = tr.action_status(gh, analyses)
        self.assertEqual(gh.graphql.call_count, 2)
        self.assertEqual(status[1]["ci"], "success")
        self.assertTrue(status[2]["changed"])
        self.assertNotIn("ci", status[3])
        self.assertNotIn(41, status)


class ReviewIntakeTests(unittest.TestCase):
    def test_exact_heads_and_expired_claims(self):
        live = "2026-11-21T12:30Z"
        pulls = [pr(n, head=f"{n:x}" * 40) for n in range(1, 9)]
        pulls[6]["user"]["login"] = "outside"
        events = {
            1: [comment(f"**REQUEST_CHANGES** at {OLD} by rev", 2),
                comment(f"CLAIM review head={OLD} by=rev until={live}", 23.5)],
            2: [comment(f"CLAIM review head={'2' * 40} by=rev until={live}", 23.5)],
            3: [comment(f"CLAIM review head={'3' * 40} by=rev until={live}", 23)],
            4: [review("changes_requested", "4" * 40, 2)],
            5: [{"event": "added_to_merge_queue", "created_at": stamp(2)}],
            6: [comment(f"**REQUEST_CHANGES** at {'6' * 12} by rev", 2)],
            7: [comment(f"**REQUEST_CHANGES** at {'7' * 40} by outside", 2, login="outside")],
            8: [comment(f"CLAIM review head={'8' * 40} by=rev until={live}", 23.5),
                comment(f"CLAIM-RELEASED head={'8' * 40} by=rev reason=stepping back", 23.75)],
        }
        gh = fake_github(routes(pulls, events, extra=permission("outside", "read")))
        report = tr.build_report(gh, NOW)
        self.assertEqual([(e["number"], e["head"]) for e in report["needs_review"]],
                         [(n, str(n) * 40) for n in (7, 1, 3, 8)])
        self.assertEqual(report["review_deferred"], [])
        rendered = tr.render(report)
        self.assertIn("## Needs review (4)", rendered)
        self.assertIn(f"`{'1' * 40}`", rendered)

    def test_possible_free_text_holds_need_a_thread_check(self):
        hold = "HOLD: the PR is on hold"
        pulls = [pr(n) for n in (1, 2, 3)]
        events = {
            1: [comment(hold, 1)],
            2: [comment(hold, 1, login="outside")],
            3: [comment(hold, 1), comment("HOLD-RELEASED by=owner reason=resolved", 2)],
        }
        gh = fake_github(routes(pulls, events, extra=permission("outside", "read")))
        report = tr.build_report(gh, NOW)
        self.assertEqual([e["number"] for e in report["needs_review"]], [2, 3])
        self.assertEqual([(e["number"], e["reasons"]) for e in report["review_deferred"]], [
            (1, [f"[possible free-text hold](https://x/c/1): {hold}"]),
        ])

    def test_inviting_human_review_does_not_defer_review_or_queueing(self):
        events = {1: [comment("I requested a human review.", 1)],
                  2: [approve(2), comment("Human review requested.", 2)]}
        gh = fake_github(routes([pr(1), pr(2)], events, {2: runs()}, {2: {"mergeable": True}}))
        report = tr.build_report(gh, NOW)
        self.assertEqual([e["number"] for e in report["needs_review"]], [1])
        self.assertEqual([e["number"] for e in report["ready"]], [2])

    def test_holds_and_stack_roots(self):
        now = NOW + timedelta(hours=48)
        pulls = [pr(1, draft=True), pr(2, base="feat/1"), pr(3, base="feat/2"),
                 pr(4), pr(5, base="feat/4"), pr(6), pr(7, base="feat/6"),
                 pr(8), pr(9, base="feat/8"), pr(10, base="missing"), pr(11), pr(12),
                 pr(13), pr(14, base="feat/13"), pr(15), pr(16, base="feat/15")]
        events = {n: [] for n in range(1, 17)}
        events[4] = [comment(f"**REQUEST_CHANGES** at {sha(4)} by rev", 24),
                     approve(4, hours=25, head=OLD)]
        events[6] = [comment(f"**REQUEST_CHANGES** at {sha(6)} by rev", 2),
                     comment("Working on the fix.", 5, login="author")]
        events[8] = [comment(f"**REQUEST_CHANGES** at {OLD} by rev", 1)]
        events[11] = [comment("HOLD owner=maintainer until=2026-11-24T00:00Z reason=wait", 2)]
        events[12] = [comment("HOLD owner=maintainer until=2026-11-22T00:00Z reason=wait", 2)]
        events[13] = [comment(f"**REQUEST_CHANGES** at {sha(13)} by rev", 2),
                      approve(13, hours=4, extra="\n\nSupersedes: rev — conflict fixed")]
        events[15] = [comment(f"**REQUEST_CHANGES** at {sha(15)} by rev", 2),
                      comment(f"**APPROVE** at {sha(15)} by author\n\n"
                              "Supersedes: rev — conflict fixed", 4, login="author")]
        listing = routes(pulls, events, checks={13: runs(), 15: runs()},
                         mergeable={13: {"mergeable": True}, 15: {"mergeable": True}})
        report = tr.build_report(fake_github(listing), now)
        self.assertEqual([e["number"] for e in report["needs_review"]], [7, 8, 9, 12, 14])
        self.assertEqual({e["number"]: e["reasons"] for e in report["review_deferred"]}, {
            2: ["stack root #1 is a draft"],
            3: ["stack root #1 is a draft"],
            5: ["stack root #4 has an unanswered change request for at least 48 hours"],
            10: ["verify the lower PRs"],
            11: ["HOLD by `maintainer` until 2026-11-24T00:00Z: wait"],
            16: ["stack root #15 has an unanswered change request for at least 48 hours"],
        })
        self.assertIn("## Review deferred (6)", tr.render(report))

        gh = fake_github(listing)
        filtered = tr.build_report(gh, now, [1, 2, 7])
        self.assertEqual([e["reasons"] for e in filtered["review_deferred"]], [
            ["stack root #1 is a draft"], ["stack root #6 was outside this scan"],
        ])
        self.assertNotIn(f"repos/{REPO}/issues/6/timeline?per_page=100",
                         [endpoint for _, endpoint, _ in gh._run.calls])


class ReleaseTests(unittest.TestCase):
    def test_released_prs_require_owner_identity_include_drafts_and_check_takeover(self):
        released = "RELEASED by=`agy-1` reason=session stopped"
        pulls = [
            pr(1),
            pr(2),
            pr(3),
            pr(4),
            pr(5),
            pr(6),
            pr(7),
            pr(8, draft=True),
            pr(9, draft=True),
        ]
        timelines = {
            # Ready PR released by its author.
            1: [comment(released, 1, login="author")],
            # Ready PR released by its author, then taken over by a collaborator.
            2: [comment(released, 1, login="author"),
                comment("**TAKEOVER by=coord-2**", 2, login="coord",
                        author_association="COLLABORATOR")],
            # HOLD-RELEASED is not a PR release.
            3: [comment("HOLD-RELEASED by=x reason=done", 1, login="author")],
            # Fenced RELEASED is ignored.
            4: [comment(f"```\n{released}\n```", 1, login="author")],
            # Unrelated account posting RELEASED must be ignored.
            5: [comment(released, 1, login="unrelated", author_association="COLLABORATOR")],
            # Returning PR author TAKEOVER clears the release.
            6: [comment(released, 1, login="author"),
                comment("TAKEOVER by=author-2", 2, login="author")],
            # Unverified account TAKEOVER does not clear the release and is reported.
            7: [comment(released, 1, login="author"),
                comment("TAKEOVER by=outsider-1", 2, login="outsider", author_association="NONE")],
            # Draft PR validly released by its author appears in the default tender scan.
            8: [comment(released, 1, login="author")],
            # Draft PR with RELEASED from an unrelated account does not appear.
            9: [comment(released, 1, login="unrelated")],
        }
        report = tr.build_report(fake_github(routes(pulls, timelines)), NOW, sleep=lambda s: None)
        self.assertEqual(
            [(e["number"], e["draft"], e["by"], e["reason"],
              [(t["by"], t["author"]) for t in e["unverified_takeovers"]])
             for e in report["released"]],
            [
                (1, False, "agy-1", "session stopped", []),
                (7, False, "agy-1", "session stopped", [("outsider-1", "outsider")]),
                (8, True, "agy-1", "session stopped", []),
            ],
        )
        # Drafts remain excluded from queueing sections even when released.
        for key in ("ready", "needs_check", "blocked", "restack"):
            self.assertNotIn(8, [e["number"] for e in report[key]])
        rendered = tr.render(report)
        self.assertIn("## Released to coordinators (3)", rendered)
        self.assertIn("(draft)", rendered)
        self.assertIn("Unverified TAKEOVER", rendered)
        self.assertIn("`outsider-1`", rendered)


class DeclaredDependencyTests(unittest.TestCase):
    """`Depends-on:` lines in PR descriptions (scripts/queue_depends.py)."""

    def setUp(self):
        bodies = {30: "Depends-on: #90", 31: "Depends-on: #90, #33", 32: "Depends-on: #91\n",
                  33: "", 34: "Depends-on: #92 and #35", 35: "Depends-on: soon",
                  36: "Depends-on: #93"}
        pulls = [{**pr(n, draft=n == 36), "body": body} for n, body in bodies.items()]
        timelines = {n: [approve(n)] for n in bodies}
        timelines[35].append({"event": "added_to_merge_queue", "created_at": stamp(2)})
        self.routes = routes(
            pulls, timelines, checks={30: runs(), 33: runs()},
            mergeable={30: {"mergeable": True}, 33: {"mergeable": True}},
            extra={f"repos/{REPO}/pulls/90": {"state": "closed", "merged_at": stamp(5),
                                              "base": {"ref": "main"}},
                   f"repos/{REPO}/pulls/91": {"state": "closed", "merged_at": None,
                                              "base": {"ref": "main"}},
                   f"repos/{REPO}/pulls/93": {"state": "closed", "merged_at": stamp(5),
                                              "base": {"ref": "feat/lower"}}})
        self.gh = fake_github(self.routes)
        self.report = tr.build_report(self.gh, NOW, sleep=lambda s: None)
        self.depends = {e["number"]: e for e in self.report["depends"]}

    def test_only_prs_with_lines_are_listed_with_their_dependencies(self):
        self.assertEqual({n: e["depends"] for n, e in self.depends.items()},
                         {30: [90], 31: [90, 33], 32: [91], 34: [92, 35], 35: [], 36: [93]})
        self.assertTrue(self.depends[36]["draft"])

    def test_merged_dependencies_leave_the_pr_ready_to_queue(self):
        self.assertEqual(self.depends[30]["waiting"], [])
        self.assertEqual([e["number"] for e in self.report["ready"]], [30, 33])

    def test_waiting_reasons_name_each_state(self):
        self.assertEqual(len(self.depends[31]["waiting"]), 1)
        self.assertIn("#33 is still open", self.depends[31]["waiting"][0])
        self.assertIn("#91 was closed without merging", self.depends[32]["waiting"][0])
        missing, queued = self.depends[34]["waiting"]
        self.assertIn("#92, which is not a pull request", missing)
        self.assertIn("#35 is in the merge queue", queued)
        self.assertIn("is not a list of `#N`", self.depends[35]["waiting"][0])
        self.assertIn("#93 merged into `feat/lower`, not `main`", self.depends[36]["waiting"][0])

    def test_an_approved_pr_that_waits_is_not_ready(self):
        blocked = {e["number"]: e["reasons"] for e in self.report["blocked"]}
        self.assertEqual(sorted(blocked), [31, 32, 34])
        self.assertEqual(blocked[31], self.depends[31]["waiting"])

    def test_each_closed_dependency_costs_one_call_and_open_ones_none(self):
        asked = sorted(endpoint for _, endpoint, _ in self.gh._run.calls
                       if "/pulls/9" in endpoint)
        # #90 is read once although two PRs name it; #33 and #35 are open and cost nothing.
        self.assertEqual(asked, [f"repos/{REPO}/pulls/{n}" for n in (90, 91, 92, 93)])

    def test_other_read_failures_stop_the_report(self):
        failing = dict(self.routes)
        failing[f"repos/{REPO}/pulls/91"] = gr.GitHubError("HTTP 502", 502)
        with self.assertRaises(gr.GitHubError):
            tr.build_report(fake_github(failing), NOW, sleep=lambda s: None)

    def test_render_splits_merged_from_waiting(self):
        text = tr.render(self.report)
        self.assertIn("## Declared dependencies (6)", text)
        self.assertIn("### Dependencies all merged (1)", text)
        self.assertIn("| [#30](https://x/pull/30) PR 30 | #90 | queue it once it is listed "
                      "under Ready to queue |", text)
        self.assertIn("### Waiting (5)", text)
        self.assertIn("| [#36](https://x/pull/36) PR 36 (draft) | #93 |", text)

    def test_no_lines_no_calls_and_an_empty_section(self):
        gh = fake_github(routes([pr(40)], {40: []}))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        self.assertEqual(report["depends"], [])
        self.assertIn("## Declared dependencies (0)", tr.render(report))


class CheckStateTests(unittest.TestCase):
    def test_latest_run_from_the_required_app_decides(self):
        run = runs()["check_runs"][0]
        self.assertEqual(tr.ci_state([run]), ("success", []))
        self.assertEqual(tr.ci_state([]), ("pending", []))
        self.assertEqual(tr.ci_state([{**run, "app": {"id": 1}}]), ("pending", []))
        rerun = {**run, "status": "in_progress", "conclusion": None, "started_at": stamp(5)}
        self.assertEqual(tr.ci_state([run, rerun]), ("pending", []))
        failed = {**run, "conclusion": "cancelled", "started_at": stamp(5)}
        self.assertEqual(tr.ci_state([run, failed]), ("failure", ["ci-checks"]))


class PinCheckTests(unittest.TestCase):
    def test_old_passing_lean_jobs_are_compared_to_live_main(self):
        entry = pr(1)
        entry["base"]["sha"] = OLD
        endpoint = (f"repos/{REPO}/commits/{sha(1)}/check-runs?check_name=lean-checks"
                    "&filter=all&per_page=100")
        old = {**runs()["check_runs"][0], "name": "lean-checks"}
        cases = {
            "old": ([old], True),
            "skipped": ([{**old, "conclusion": "skipped"}], False),
            "wrong app": ([{**old, "app": {"id": 1}}], False),
            "pending rerun": ([old, {**old, "status": "queued", "started_at": None}], False),
            "fresh": ([old, {**old, "started_at": stamp(4)}], False),
            "missing timestamp": ([{**old, "started_at": None}], False),
            "no Lean check": ([], False),
        }
        for case, (jobs, advisory) in cases.items():
            with self.subTest(case=case):
                gh = fake_github(routes([entry], {1: [approve(1)]}, checks={1: runs()},
                                        mergeable={1: {"mergeable": True}},
                                        extra={endpoint: {"check_runs": jobs}}))
                with mock.patch.object(tr, "latest_pin_change",
                                       return_value=(sha(8000), gr.parse_time(stamp(3)))) as pin:
                    report = tr.build_report(gh, NOW)
                    pin.assert_called_once_with(sha(9000))
                if advisory:
                    self.assertEqual(report["ready"], [])
                    self.assertIn("Verify a build on the current pins", tr.render(report))
                    self.assertIn("queue_pr.py", report["needs_check"][0]["command"])
                else:
                    self.assertEqual(report["needs_check"], [])
                    self.assertEqual([e["number"] for e in report["ready"]], [1])

    def test_unavailable_base_history_does_not_query_lean_checks(self):
        entry = pr(1)
        entry["base"]["sha"] = OLD
        gh = fake_github(routes([entry], {1: [approve(1)]}, checks={1: runs()},
                                mergeable={1: {"mergeable": True}}))
        with mock.patch.object(tr, "latest_pin_change", return_value=None):
            report = tr.build_report(gh, NOW)
        self.assertEqual([e["number"] for e in report["ready"]], [1])


class ImprovementShareTests(unittest.TestCase):
    def test_counts_improvement_titles_and_labels_advisory_proxy(self):
        log = "\n".join(["A\tfeat(X): add a theorem (#1)"] * 8
                        + ["A\trefactor(X)!: share a lemma (#2)", "A\tperf: faster (#3)",
                           "B\tfeat: one (#4)", "B\tstyle(Y): rename (#5)",
                           "C\tfeat(Z): add (#6)"] + ["C\tfeat(Z): more (#7)"] * 9
                        + ["D\trefactoring is not a type (#8)", "malformed line"])
        rows = {r["author"]: r for r in tr.improvement_share(log)}
        self.assertEqual((rows["A"]["merged"], rows["A"]["improvements"], rows["A"]["below"]),
                         (10, 2, False))
        self.assertEqual((rows["B"]["improvements"], rows["B"]["below"]), (1, False))
        self.assertEqual((rows["C"]["merged"], rows["C"]["below"]), (10, True))
        self.assertEqual(rows["D"]["improvements"], 0)
        self.assertNotIn("malformed line", rows)
        rendered = tr.render_share(list(rows.values()), "main", 7)
        self.assertIn("Advisory, title-based per-author proxy", rendered)
        self.assertIn("proxy below one in five", rendered)

        out = io.StringIO()
        fake_proc = mock.Mock(stdout=log)
        with mock.patch.object(tr.subprocess, "run", return_value=fake_proc) as run_mock, \
                contextlib.redirect_stdout(out):
            self.assertEqual(tr.main(["--share", "--json"]), 0)
        cmd = run_mock.call_args.args[0]
        self.assertIn("--end-of-options", cmd)
        self.assertLess(cmd.index("--end-of-options"), cmd.index("origin/main"))
        self.assertEqual(cmd[-1], "--")
        payload = json.loads(out.getvalue())
        self.assertTrue(payload["advisory"])
        self.assertIn("title-based per-author proxy", payload["basis"])
        self.assertEqual(payload["exempt_below"], tr.SHARE_EXEMPT_BELOW)
        self.assertEqual(len(payload["authors"]), 4)

    def test_share_ref_rejects_flag_injection(self):
        for bad_ref in ("--output=/tmp/pwned", "-n1", "--all", "", "main\n--all"):
            err = io.StringIO()
            with self.subTest(bad_ref=bad_ref), \
                 mock.patch.object(tr.subprocess, "run") as run_mock, \
                 contextlib.redirect_stderr(err):
                self.assertEqual(tr.main(["--share", f"--ref={bad_ref}"]), 2)
            run_mock.assert_not_called()
            self.assertIn("cannot read", err.getvalue())

    def test_negative_days_rejected_by_argparse(self):
        err = io.StringIO()
        with mock.patch.object(tr.subprocess, "run") as run_mock, \
             contextlib.redirect_stderr(err):
            with self.assertRaises(SystemExit) as ctx:
                tr.main(["--share", "--days", "-1"])
        self.assertEqual(ctx.exception.code, 2)
        run_mock.assert_not_called()
        self.assertIn("--days", err.getvalue())

    def test_stalled_change_request_handles_force_push_without_created_at(self):
        root = {**pr(10), "user": None}
        events = [
            comment(f"**REQUEST_CHANGES** at {sha(10)} by `rev`", 1),
            {"event": "commented", "created_at": stamp(10), "user": None, "body": "Ghost reply."},
            {"event": "head_ref_force_pushed"},
            {"event": "head_ref_force_pushed", "created_at": None},
            {"event": "head_ref_force_pushed", "created_at": "not-a-date"},
            {"event": "committed", "sha": "c" * 40, "committer": {"date": "bad"}},
        ]
        analysis = tr.analyze(root, events, lambda _u: True)
        self.assertTrue(tr.has_stalled_change_request(analysis, events, T0 + timedelta(hours=60)))


class BumpNextHealthTests(unittest.TestCase):
    ISSUE_ROUTE = tr.BUMP_NEXT_ISSUE_SEARCH_FMT.format(repo=REPO)
    RUNS_ROUTE = tr.BUMP_NEXT_RUNS_FMT.format(repo=REPO)

    def test_open_issue_with_digest_marker_and_failed_ci(self):
        extra = {
            self.ISSUE_ROUTE: {"items": [{
                "number": 12401,
                "title": "ci: bump/next needs attention",
                "html_url": "https://x/issues/12401",
                "created_at": stamp(-48),
                "user": {"login": "github-actions[bot]"},
                "author_association": "CONTRIBUTOR",
                "body": "Initial pin error\n\n<!-- bump-next: pin -->",
                "comments": 2,
            }]},
            f"repos/{REPO}/issues/12401/comments?per_page=100": [
                {"user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
                 "body": "Lean CI failed...\n\n<!-- bump-next: ci:58:deadbeef -->"},
                {"user": {"login": "dev"}, "author_association": "MEMBER",
                 "body": "Taking the repair now."},
            ],
            self.RUNS_ROUTE: {"workflow_runs": [
                {"id": 100, "event": "workflow_dispatch", "status": "completed",
                 "conclusion": "success", "head_sha": sha(10), "created_at": stamp(1),
                 "html_url": "https://x/runs/100"},
                {"id": 200, "event": "workflow_dispatch", "status": "completed",
                 "conclusion": "failure", "head_sha": sha(20), "created_at": stamp(20),
                 "html_url": "https://x/runs/200"},
            ]},
        }
        gh = fake_github(routes([pr(1)], {1: []}, extra=extra))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        bn = report["bump_next"]
        self.assertIsNotNone(bn)
        self.assertEqual(bn["issue"]["number"], 12401)
        self.assertEqual(bn["issue"]["age"], "3d")
        self.assertEqual(bn["issue"]["marker"], "ci:58:deadbeef")
        self.assertEqual(bn["ci"]["status"], "failure")
        self.assertEqual(bn["ci"]["head"], sha(20))
        self.assertEqual(bn["failing_modules"], 58)
        rendered = tr.render(report)
        self.assertIn("## bump/next health", rendered)
        self.assertIn("[#12401](https://x/issues/12401) open for 3d (marker: `ci:58:deadbeef`)",
                      rendered)
        self.assertIn(f"`failure` at `{gr.short(sha(20))}`", rendered)
        self.assertIn("**Failing modules:** 58", rendered)

    def test_falls_back_to_ci_job_log_when_issue_lacks_module_count(self):
        extra = {
            self.ISSUE_ROUTE: {"items": [{
                "number": 12401,
                "title": "ci: bump/next needs attention",
                "html_url": "https://x/issues/12401",
                "created_at": stamp(0),
                "user": {"login": "github-actions[bot]"},
                "author_association": "CONTRIBUTOR",
                "body": "Lean CI failed\n\n<!-- bump-next: ci -->",
                "comments": 0,
            }]},
            self.RUNS_ROUTE: {"workflow_runs": [{
                "id": 300, "event": "workflow_dispatch", "status": "completed",
                "conclusion": "failure", "head_sha": sha(30), "created_at": stamp(22),
                "html_url": "https://x/runs/300",
            }]},
            f"repos/{REPO}/actions/runs/300/jobs?per_page=100": {"jobs": [
                {"id": 999, "name": "lean-checks", "conclusion": "failure"},
            ]},
        }
        sample_log = (
            "✖ [1/2] Building CslibFrontier.Foo (1s)\n"
            "error: CslibFrontier/Foo.lean:1:1: bad\n"
            "✖ [2/2] Building CslibFrontier.Bar (1s)\n"
            "error: CslibFrontier/Bar.lean:2:1: worse\n"
        )
        gh = fake_github(routes([], {}, extra=extra))
        bn = tr.bump_next_health(gh, NOW, fetch_log=lambda repo, jid: (sample_log, False))
        self.assertEqual(bn["failing_modules"], 2)
        self.assertEqual(bn["ci"]["status"], "failure")

    def test_healthy_branch_and_degraded_api_errors(self):
        healthy_extra = {
            self.ISSUE_ROUTE: {"items": []},
            self.RUNS_ROUTE: {"workflow_runs": [{
                "id": 400, "event": "workflow_dispatch", "status": "completed",
                "conclusion": "success", "head_sha": sha(40), "created_at": stamp(22),
                "html_url": "https://x/runs/400",
            }]},
        }
        gh = fake_github(routes([], {}, extra=healthy_extra))
        bn = tr.bump_next_health(gh, NOW)
        self.assertIsNone(bn["issue"])
        self.assertEqual(bn["ci"]["status"], "success")
        self.assertIsNone(bn["failing_modules"])
        self.assertEqual(bn["errors"], [])

        # Non-404 API errors are captured as notes without failing build_report.
        err_extra = {
            self.ISSUE_ROUTE: gr.GitHubError("HTTP 502", 502),
            self.RUNS_ROUTE: gr.GitHubError("HTTP 503", 503),
        }
        report = tr.build_report(fake_github(routes([], {}, extra=err_extra)), NOW)
        self.assertEqual(len(report["bump_next"]["errors"]), 2)
        rendered = tr.render(report)
        self.assertIn("**Tracking issue:** none open", rendered)
        self.assertIn("**Note:**", rendered)

        # Filtered --pr scans omit repo-wide bump/next health.
        filtered = tr.build_report(fake_github(routes([pr(1)], {1: []}, extra=healthy_extra)),
                                   NOW, numbers=[1])
        self.assertIsNone(filtered["bump_next"])
        self.assertNotIn("## bump/next health", tr.render(filtered))

    def test_ignores_untrusted_issue_and_comments_and_suppresses_stale_count_on_green_ci(self):
        extra = {
            self.ISSUE_ROUTE: {"items": [
                {
                    "number": 55555,
                    "title": "ci: bump/next needs attention",
                    "html_url": "https://x/issues/55555",
                    "created_at": stamp(0),
                    "user": {"login": "external-spoof"},
                    "author_association": "NONE",
                    "body": "Spoof\n\n<!-- bump-next: ci:999:00000000 -->",
                    "comments": 0,
                },
                {
                    "number": 12401,
                    "title": "ci: bump/next needs attention",
                    "html_url": "https://x/issues/12401",
                    "created_at": stamp(-48),
                    "user": {"login": "github-actions[bot]"},
                    "author_association": "CONTRIBUTOR",
                    "body": "Initial\n\n<!-- bump-next: pin -->",
                    "comments": 2,
                },
            ]},
            f"repos/{REPO}/issues/12401/comments?per_page=100": [
                {"user": {"login": "github-actions[bot]"}, "author_association": "CONTRIBUTOR",
                 "body": "Quoted `<!-- bump-next: ci:1:11111111 -->`\n\n"
                         "<!-- bump-next: ci:58:deadbeef -->"},
                {"user": {"login": "outsider"}, "author_association": "NONE",
                 "body": "Spoof\n\n<!-- bump-next: ci:999:ffffffff -->"},
            ],
            self.RUNS_ROUTE: {"workflow_runs": [{
                "id": 500, "event": "workflow_dispatch", "status": "completed",
                "conclusion": "success", "head_sha": sha(50), "created_at": stamp(23),
                "html_url": "https://x/runs/500",
            }]},
        }
        gh = fake_github(routes([], {}, extra=extra))
        report = tr.build_report(gh, NOW)
        bn = report["bump_next"]
        self.assertEqual(bn["issue"]["number"], 12401)
        self.assertEqual(bn["issue"]["marker"], "ci:58:deadbeef")
        self.assertEqual(bn["ci"]["status"], "success")
        # Stale failing count from the still-open issue is suppressed once CI is green.
        self.assertIsNone(bn["failing_modules"])
        rendered = tr.render(report)
        self.assertIn("`success`", rendered)
        self.assertNotIn("Failing modules:", rendered)

    def test_render_escapes_unsafe_marker_characters(self):
        report = {
            "repo": REPO, "generated_at": stamp(24), "scanned": 0, "drafts_scanned": 0,
            "bump_next": {
                "issue": {"number": 12401, "url": "https://x/12401", "age": "1d",
                          "marker": "bad`marker|with\nnewline"},
                "ci": None, "failing_modules": None, "errors": [],
            },
            "needs_review": [], "review_deferred": [], "ready": [], "needs_check": [],
            "blocked": [], "restack": [], "expired_holds": [], "stale_claims": [],
            "released": [], "depends": [],
        }
        rendered = tr.render(report)
        self.assertIn("(marker: `bad'marker\\|with newline`)", rendered)

    def test_step_and_zero_markers_never_report_zero_failing_modules(self):
        for marker in ("ci:step:abcdef12", "ci:0:abcdef12"):
            with self.subTest(marker=marker):
                extra = {
                    self.ISSUE_ROUTE: {"items": [{
                        "number": 12401,
                        "title": "ci: bump/next needs attention",
                        "html_url": "https://x/issues/12401",
                        "created_at": stamp(0),
                        "user": {"login": "github-actions[bot]"},
                        "author_association": "CONTRIBUTOR",
                        "body": f"Step failed\n\n<!-- bump-next: {marker} -->",
                        "comments": 0,
                    }]},
                    self.RUNS_ROUTE: {"workflow_runs": [{
                        "id": 600, "event": "workflow_dispatch", "status": "completed",
                        "conclusion": "failure", "head_sha": sha(60), "created_at": stamp(22),
                        "html_url": "https://x/runs/600",
                    }]},
                    f"repos/{REPO}/actions/runs/600/jobs?per_page=100": {"jobs": [
                        {"id": 601, "name": "lean-checks", "conclusion": "failure"},
                    ]},
                }
                # 1. When job log has no module failures, failing_modules stays None (never 0).
                gh = fake_github(routes([], {}, extra=extra))
                bn = tr.bump_next_health(gh, NOW, fetch_log=lambda repo, jid: ("step failed\n", False))
                self.assertEqual(bn["issue"]["marker"], marker)
                self.assertIsNone(bn["issue"]["failing_modules"])
                self.assertIsNone(bn["failing_modules"])
                report = {
                    "repo": REPO, "generated_at": stamp(24), "scanned": 0, "drafts_scanned": 0,
                    "bump_next": bn,
                    "needs_review": [], "review_deferred": [], "ready": [], "needs_check": [],
                    "blocked": [], "restack": [], "expired_holds": [], "stale_claims": [],
                    "released": [], "depends": [],
                }
                self.assertNotIn("Failing modules:", tr.render(report))

                # 2. When job log DOES contain module failures, fallback populates the real count.
                sample_log = "✖ [1/1] Building CslibFrontier.Foo (1s)\nerror: bad\n"
                gh2 = fake_github(routes([], {}, extra=extra))
                bn2 = tr.bump_next_health(gh2, NOW, fetch_log=lambda repo, jid: (sample_log, False))
                self.assertEqual(bn2["failing_modules"], 1)


class SourceCheckQueueTests(unittest.TestCase):
    def _hold(self, reason: str, owner: str = "rev-1") -> gr.Hold:
        post = gr.Post(T0, "SamuelSchlesinger", "", "https://x/c/1", "comment", seq=1, writer=True)
        return gr.Hold(owner=owner, until=NOW + timedelta(hours=2), reason=reason, post=post,
                       line=0)

    def test_is_primary_source_hold_positive_and_negative_phrases(self):
        positives = [
            ("rev-1", '"awaiting separate non-author primary-source check for the '
                      'CslibFrontierResults entry"'),
            ("rev-2", '"awaiting separate non-author primary-source delta check of '
                      'disjoint-set-two-param-inverse-ackermann-lower-bound against Tarjan1977 '
                      '(policy/review.md)"'),
            ("rev-3", '"awaiting separate non-author delta primary-source check for '
                      'chaum-pedersen-sigma-protocol"'),
            ("rev-4", '"awaiting confirmation or outside-authoring-fleet source check of '
                      'changed extensive-sequence-form-lp-minimax scope"'),
            ("reviewer-17853-source", '"outside-authoring-fleet verification of Roth '
                                      'Proposition 8.7 for the BCH inventory entry"'),
            ("pr-rev-s1", "pending-independent-primary-source-check-of-eprint-2025-300-"
                          "corollary-5-4-for-register-result"),
            ("rev-5", '"partial source check posted in issuecomment-1; awaiting remaining '
                      'non-author primary-source check of JCSS pp. 426-427"'),
            ("rev-6", '"new CslibFrontierResults/Entries/X.lean entry x awaits a separate '
                      'non-author primary-source check per policy/review.md before enqueue"'),
            ("rev-7", "awaiting source check for foo-bar"),
            ("rev-8", "primary-source check of Theorem 3.2 in [Foo2020]"),
            ("rev-9", "primary-source check requested in #issuecomment-123"),
            ("rev-10", "primary-source check in #issuecomment-123 found a gap; "
                       "awaiting separate primary-source check of Theorem 3.3"),
        ]
        for owner, reason in positives:
            with self.subTest(expected=True, owner=owner, reason=reason):
                self.assertTrue(tr.is_primary_source_hold(self._hold(reason, owner)))

        negatives = [
            ("ci-wait:rev-1", "awaiting primary-source check"),
            ("ci-wait", "awaiting separate non-author primary-source check"),
            ("rev-1", '"source check posted in issuecomment-1; awaiting author update to '
                      'CslibFrontierResults/Entries/Laplace.lean review status and note"'),
            ("coord-1", '"source check confirms a remaining finite-bound gap in the '
                        'Theorem 4.3 headline"'),
            ("source:rev-2", '"awaiting corrected REE inventory scope and Gold '
                             'source-check reference"'),
            ("rev-3", "awaiting exact-head source-checks, lean-checks, ci-checks, and "
                      "compiled lean-advisory-notices.md audit"),
            ("rev-4", '"awaiting maintainer workflow approval to start hosted CI, plus '
                      'completion of source-checks/lean-checks/ci-checks"'),
            ("rev-5", '"awaiting explicit human maintainer sign-off for net-positive '
                      'scripts/reduction_witnesses_baseline.json"'),
            ("rev-6", '"awaiting removal of frozen reference chapter edits"'),
            ("rev-7", "waiting on Depends-on: #13230"),
            ("rev-8", "awaiting author fix; then separate non-author primary-source check"),
            ("rev-9", "primary-source check failed: locator mismatch"),
            ("rev-10", "outside-authoring-fleet verification failed on Theorem 2"),
            ("rev-11", ""),
            ("rev-12", "primary-source check in #issuecomment-123 found blocking §8 issue; "
                       "awaiting revision and §8 source delta"),
            ("rev-13", "primary-source check in #issuecomment-456 requested scope corrections; "
                       "awaiting revision and restack"),
        ]
        for owner, reason in negatives:
            with self.subTest(expected=False, owner=owner, reason=reason):
                self.assertFalse(tr.is_primary_source_hold(self._hold(reason, owner)))

    def test_source_check_queue_classification_ordering_and_backwards_compat(self):
        future = "2026-11-22T00:00Z"
        past = "2026-11-20T13:00Z"
        src_hold = (f'HOLD owner=rev-src until={future} reason="awaiting separate non-author '
                    'primary-source check of foo-entry against Bar2020"')
        fleet_hold = (f'HOLD owner=rev-fleet until={future} reason="outside-authoring-fleet '
                      'verification of Roth Prop 8.7"')
        authors = {
            101: "alice", 102: "bob", 103: "carol", 104: "dave", 105: "eve", 106: "frank",
            107: "grace", 108: "heidi", 109: "ivan", 110: "judy", 111: "kate", 112: "leo",
            113: "mia",
        }
        pulls = []
        for num, login in authors.items():
            item = pr(num, draft=(num == 111))
            item["user"] = {"login": login}
            if num == 102:
                item["body"] = "Depends-on: #101"
            pulls.append(item)

        timelines = {
            # Approved at head, ONLY primary-source hold.
            101: [approve(101), comment(src_hold, 2)],
            # Approved at head, primary-source hold + open Depends-on.
            102: [approve(102), comment(fleet_hold, 2)],
            # Head moved since approval + active primary-source hold.
            103: [approve(103, head=OLD), comment(src_hold, 2)],
            # Approved at head, primary-source hold + another non-source hold.
            104: [approve(104), comment(src_hold, 2),
                  comment(f"HOLD owner=maint until={future} reason=maintainer sign-off", 3)],
            # Completed source check awaiting author update -> excluded.
            105: [approve(105), comment(
                f'HOLD owner=rev-105 until={future} reason="source check posted in '
                'issuecomment-1; awaiting author update to Entries/Laplace.lean"', 2)],
            # Maintainer workflow approval & CI -> excluded.
            106: [approve(106), comment(
                f'HOLD owner=rev-106 until={future} reason="awaiting maintainer workflow '
                'approval and source-checks/lean-checks"', 2)],
            # Expired primary-source hold -> excluded.
            107: [approve(107), comment(
                f'HOLD owner=rev-107 until={past} reason="awaiting separate non-author '
                'primary-source check"', 0.5)],
            # Released primary-source hold -> excluded (ready instead).
            108: [approve(108), comment(src_hold, 2),
                  comment("HOLD-RELEASED by=rev-src reason=source check recorded", 3)],
            # Already in merge queue -> excluded.
            109: [approve(109), comment(src_hold, 2),
                  {"event": "added_to_merge_queue", "created_at": stamp(3)}],
            # Uncleared REQUEST_CHANGES at current head -> excluded.
            110: [comment(src_hold, 1),
                  comment(f"**REQUEST_CHANGES** at {sha(110)} by rev-110", 2)],
            # Draft PR -> excluded.
            111: [comment(src_hold, 2)],
            # Hold posted by non-writer -> excluded.
            112: [approve(112), comment(src_hold, 2, login="outsider")],
            # Multiple active primary-source holds -> deduplicated, uses latest.
            113: [approve(113), comment(src_hold, 2),
                  comment(f'HOLD owner=rev-src2 until={future} reason="awaiting separate '
                          'non-author primary-source check of updated Theorem 4.2"', 3)],
        }
        gh = fake_github(routes(
            pulls, timelines,
            checks={107: runs(), 108: runs(), 112: runs()},
            mergeable={107: {"mergeable": True}, 108: {"mergeable": True},
                       112: {"mergeable": True}},
            extra=permission("outsider", "read"),
        ))
        report = tr.build_report(gh, NOW, sleep=lambda s: None)
        queue = report["source_check_needed"]
        # Ordered: only-blocker first (101, 113), then approved+other blockers (102, 104),
        # then not-approved-at-head (103).
        self.assertEqual([e["number"] for e in queue], [101, 113, 102, 104, 103])
        by_num = {e["number"]: e for e in queue}

        self.assertEqual(by_num[101]["author"], "alice")
        self.assertEqual(by_num[101]["head"], sha(101))
        self.assertTrue(by_num[101]["approved_at_head"])
        self.assertEqual(by_num[101]["hold_owner"], "rev-src")
        self.assertEqual(by_num[101]["hold_until"], future)
        self.assertEqual(by_num[101]["hold_url"], "https://x/c/2")
        self.assertIn("foo-entry against Bar2020", by_num[101]["reason"])
        self.assertEqual(by_num[101]["other_blockers"], [])

        # Latest active primary-source hold wins on deduplicated PR #113.
        self.assertEqual(by_num[113]["hold_owner"], "rev-src2")
        self.assertIn("updated Theorem 4.2", by_num[113]["reason"])
        self.assertEqual(by_num[113]["other_blockers"], [])

        # PR #102 retains open Depends-on in other_blockers; PR #104 retains non-source hold.
        self.assertTrue(by_num[102]["approved_at_head"])
        self.assertIn("#101 is still open", by_num[102]["other_blockers"][0])
        self.assertTrue(by_num[104]["approved_at_head"])
        self.assertEqual(by_num[104]["other_blockers"],
                         [f"HOLD by `maint` until {future}: maintainer sign-off"])

        # PR #103 is marked not approved at head.
        self.assertFalse(by_num[103]["approved_at_head"])
        self.assertEqual(by_num[103]["other_blockers"], ["head moved since approval"])

        # Outside-fleet filtering by author works directly.
        self.assertEqual([e["number"] for e in queue if e["author"] != "alice"],
                         [113, 102, 104, 103])

        # Backwards compatibility: approved held PRs remain in `blocked`, released PR is `ready`.
        blocked_nums = {e["number"] for e in report["blocked"]}
        self.assertTrue({101, 102, 104, 105, 106, 113}.issubset(blocked_nums))
        self.assertEqual([e["number"] for e in report["ready"]], [108])

        rendered = tr.render(report)
        self.assertIn("## Primary-source checks needed (5)", rendered)
        self.assertIn("| PR | Author | Head | Hold owner | Until | Status | Reason |", rendered)
        self.assertIn("`alice`", rendered)
        self.assertIn("only blocker", rendered)
        self.assertIn(f"[{future}](https://x/c/2)", rendered)
        self.assertIn("foo-entry against Bar2020", rendered)

    def test_source_check_stacked_retargeted_and_self_approval_blockers(self):
        future = "2026-11-22T00:00Z"
        src_hold = (f'HOLD owner=rev-src until={future} reason="awaiting separate non-author '
                    'primary-source check for entry"')
        pulls = [
            pr(200, ref="feat/base"),
            pr(201, base="feat/base"),
            pr(202),
            pr(203),
        ]
        pulls[3]["user"] = {"login": "self-author"}
        timelines = {
            200: [],
            201: [approve(201), comment(src_hold, 2)],
            202: [approve(202), {"event": "base_ref_changed", "created_at": stamp(2)},
                  comment(src_hold, 3)],
            203: [comment(f"**APPROVE** at `{sha(203)}` by `self-author`", 1),
                  comment(src_hold, 2)],
        }
        report = tr.build_report(fake_github(routes(pulls, timelines)), NOW, sleep=lambda s: None)
        by_num = {e["number"]: e for e in report["source_check_needed"]}
        self.assertEqual(sorted(by_num), [201, 202, 203])
        self.assertFalse(by_num[201]["approved_at_head"])
        self.assertEqual(by_num[201]["other_blockers"], ["stacked on open #200"])
        self.assertFalse(by_num[202]["approved_at_head"])
        self.assertIn("retargeted to `main`", by_num[202]["other_blockers"][0])
        self.assertFalse(by_num[203]["approved_at_head"])
        self.assertIn("names the PR author", by_num[203]["other_blockers"][0])

    def test_source_checks_cli_flag_markdown_json_and_rest_savings(self):
        future = "2026-11-22T00:00Z"
        src_hold = (f'HOLD owner=rev-src until={future} reason="awaiting separate non-author '
                    'primary-source check for entry-1"')
        p1 = pr(301)
        p1["user"] = {"login": "alice"}
        p2 = pr(302)
        p2["user"] = {"login": "bob"}
        p3 = pr(303, draft=True)
        run_routes = routes(
            [p1, p2, p3],
            {301: [approve(301), comment(src_hold, 2)], 302: [approve(302)], 303: []},
        )
        # Markdown mode: focused queue only, skipping bump/next, check-runs, mergeable, and drafts.
        gh_md = fake_github(run_routes)
        out_md = io.StringIO()
        with mock.patch.object(tr.gr, "GitHub", return_value=gh_md), \
                mock.patch.object(tr.gr, "utcnow", return_value=NOW), \
                contextlib.redirect_stdout(out_md):
            self.assertEqual(tr.main(["--source-checks"]), 0)
        text = out_md.getvalue()
        self.assertIn("# Primary-source check queue", text)
        self.assertIn("## Primary-source checks needed (1)", text)
        self.assertIn("`alice`", text)
        self.assertNotIn("## Needs review", text)
        self.assertNotIn("## bump/next health", text)
        endpoints = [ep for _, ep, _ in gh_md._run.calls]
        self.assertFalse(any("check-runs" in ep for ep in endpoints))
        self.assertFalse(any("search/issues" in ep for ep in endpoints))
        self.assertFalse(any("/issues/303/timeline" in ep for ep in endpoints))

        # JSON mode: focused payload with matching `source_check_needed` key.
        gh_json = fake_github(run_routes)
        out_json = io.StringIO()
        with mock.patch.object(tr.gr, "GitHub", return_value=gh_json), \
                mock.patch.object(tr.gr, "utcnow", return_value=NOW), \
                contextlib.redirect_stdout(out_json):
            self.assertEqual(tr.main(["--source-checks", "--json"]), 0)
        payload = json.loads(out_json.getvalue())
        self.assertEqual(sorted(payload.keys()),
                         ["api_calls", "generated_at", "repo", "scanned", "source_check_needed"])
        self.assertEqual([(e["number"], e["author"]) for e in payload["source_check_needed"]],
                         [(301, "alice")])

        # Incompatible with --share.
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            with self.assertRaises(SystemExit) as ctx:
                tr.main(["--source-checks", "--share"])
        self.assertEqual(ctx.exception.code, 2)
        self.assertIn("--source-checks", err.getvalue())


if __name__ == "__main__":
    unittest.main()
