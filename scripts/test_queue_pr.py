"""Offline tests for the precondition checks in scripts/queue_pr.py."""

from __future__ import annotations

import contextlib
import copy
import datetime
import importlib.util
import io
import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import call, patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import queue_pr  # noqa: E402

SHA = "a" * 40
BASE_SHA = "d" * 40
COMMIT_ID = "COMMIT_1"


REAL_FETCH_REVIEW_POSTS = queue_pr.fetch_review_posts
REAL_CHANGES_LIBRARY = queue_pr.changes_library


def setUpModule() -> None:
    # `main` reads review records over REST on every run; tests that do not exercise them see a
    # PR without any, and never reach the network. ReviewRecordTests patch their own.
    # Likewise for the changed files, which `main` reads once review records are required.
    # Nor do they see a queue freeze, which `main` reads from labelled issues.
    for target, value in (("fetch_review_posts", []), ("changes_library", False),
                          ("freeze_check", (None, False))):
        patcher = patch.object(queue_pr, target, return_value=value)
        patcher.start()
        unittest.addModuleCleanup(patcher.stop)
    # Nor do they see `Depends-on:` lines in the description (scripts/test_queue_depends.py).
    depends = patch.object(queue_pr, "dependency_refusal", return_value=None)
    depends.start()
    unittest.addModuleCleanup(depends.stop)


def check_run(name: str = "ci-checks", status: str = "COMPLETED",
              conclusion: str | None = "SUCCESS", started: str = "2026-11-07T10:00:00Z",
              app: int = 15368) -> dict:
    return {"name": name, "status": status, "conclusion": conclusion, "startedAt": started,
            "checkSuite": {"app": {"databaseId": app}}}


def connection(*checks: dict, cursor: str | None = None) -> dict:
    return {"nodes": list(checks), "pageInfo": {"endCursor": cursor,
                                                "hasNextPage": cursor is not None}}


def pr(*checks: dict, committed: str = "2026-11-07T09:00:00Z", retargeted: str | None = None,
       **fields) -> dict:
    commit = {"id": COMMIT_ID, "oid": SHA, "committedDate": committed,
              "statusCheckRollup": {"contexts": connection(*checks)}}
    return {"id": "PR_1", "state": "OPEN", "isDraft": False, "baseRefName": "main",
            "baseRefOid": BASE_SHA, "headRefOid": SHA, "mergeable": "MERGEABLE",
            "mergeQueueEntry": None,
            "timelineItems": {"nodes": [{"createdAt": retargeted}] if retargeted else []},
            "commits": {"nodes": [{"commit": commit}]}, **fields}


def first_page(*checks: dict, cursor: str | None = "page-1", **fields) -> dict:
    result = pr(**fields)
    result["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"] = connection(
        *checks, cursor=cursor)
    return {"repository": {"pullRequest": result}}


def later_page(*checks: dict, cursor: str | None = None, oid: str = SHA) -> dict:
    return {"node": {"oid": oid, "statusCheckRollup": {
        "contexts": connection(*checks, cursor=cursor)}}}


class AssessTests(unittest.TestCase):
    def test_green_approved_head_is_ready(self) -> None:
        self.assertEqual(queue_pr.assess(pr(check_run(), check_run("HTTP cache origin")), SHA),
                         ("ready", []))

    def test_moved_head_is_refused(self) -> None:
        status, reasons = queue_pr.assess(pr(check_run(), headRefOid="b" * 40), SHA)
        self.assertEqual(status, "refused")
        self.assertIn("not the approved", reasons[0])

    def test_already_queued_is_reported(self) -> None:
        entry = {"position": 2, "state": "AWAITING_CHECKS"}
        self.assertEqual(queue_pr.assess(pr(check_run(), mergeQueueEntry=entry), SHA)[0],
                         "queued")

    def test_draft_stacked_and_conflicting_prs_are_refused(self) -> None:
        status, reasons = queue_pr.assess(
            pr(check_run(), isDraft=True, baseRefName="feat/lower", mergeable="CONFLICTING"), SHA)
        self.assertEqual(status, "refused")
        self.assertEqual(len(reasons), 3)

    def test_failed_required_check_is_refused(self) -> None:
        status, reasons = queue_pr.assess(pr(check_run(conclusion="FAILURE")), SHA)
        self.assertEqual(status, "refused")
        self.assertEqual(len(reasons), 1)
        self.assertIn("ci-checks", reasons[0])

    def test_failed_optional_check_refuses_until_newer_rerun_succeeds(self) -> None:
        for conclusion in ("FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED"):
            with self.subTest(conclusion=conclusion):
                status, reasons = queue_pr.assess(
                    pr(check_run(), check_run("playground", conclusion=conclusion)), SHA)
                self.assertEqual(status, "refused")
                self.assertIn("playground", reasons[0])
        # Non-required check with missing app ID is still refused.
        no_app = {"name": "playground", "status": "COMPLETED", "conclusion": "FAILURE",
                  "startedAt": "2026-11-07T10:00:00Z", "checkSuite": None}
        self.assertEqual(queue_pr.assess(pr(check_run(), no_app), SHA)[0], "refused")
        # A newer successful rerun of the same (name, app) clears the older failure.
        failed = check_run("playground", conclusion="FAILURE", started="2026-11-07T10:00:00Z")
        rerun_ok = check_run("playground", conclusion="SUCCESS", started="2026-11-07T11:00:00Z")
        self.assertEqual(queue_pr.assess(pr(check_run(), failed, rerun_ok), SHA), ("ready", []))
        # A success from a different app does not clear app 15368's failure.
        other_app_ok = check_run("playground", conclusion="SUCCESS",
                                 started="2026-11-07T11:00:00Z", app=999)
        self.assertEqual(queue_pr.assess(pr(check_run(), failed, other_app_ok), SHA)[0], "refused")
        # An in-flight rerun (QUEUED or IN_PROGRESS) does not mask an older completed failure.
        queued = check_run("playground", status="QUEUED", conclusion=None, started=None)
        in_prog = check_run("playground", status="IN_PROGRESS", conclusion=None,
                            started="2026-11-07T11:00:00Z")
        self.assertEqual(queue_pr.assess(pr(check_run(), failed, queued), SHA)[0], "refused")
        self.assertEqual(queue_pr.assess(pr(check_run(), failed, in_prog), SHA)[0], "refused")
        # A completed run with startedAt=None does not outrank a timestamped completed run.
        unstarted_skip = check_run("playground", conclusion="SKIPPED", started=None)
        self.assertEqual(queue_pr.assess(pr(check_run(), failed, unstarted_skip), SHA)[0],
                         "refused")
        self.assertEqual(queue_pr.assess(pr(check_run(), unstarted_skip, failed), SHA)[0],
                         "refused")
        # A startedAt=None STARTUP_FAILURE still refuses until a later timestamped SUCCESS arrives.
        startup_fail = check_run("playground", conclusion="STARTUP_FAILURE", started=None)
        self.assertEqual(queue_pr.assess(pr(check_run(), startup_fail), SHA)[0], "refused")
        self.assertEqual(queue_pr.assess(pr(check_run(), startup_fail, rerun_ok), SHA),
                         ("ready", []))
        # An optional failure refuses immediately even while the required check is still running.
        running_req = check_run(status="IN_PROGRESS", conclusion=None)
        self.assertEqual(queue_pr.assess(pr(running_req, failed), SHA)[0], "refused")

    def test_skipped_neutral_cancelled_and_running_optional_checks_do_not_block(self) -> None:
        extras = [
            check_run("lean-checks", conclusion="SKIPPED"),
            check_run("pr-notices", conclusion="NEUTRAL"),
            check_run("playground", conclusion="CANCELLED"),
            check_run("docs", conclusion="STALE"),
            check_run("guide", status="IN_PROGRESS", conclusion=None),
            {},  # non-CheckRun StatusContext placeholder
        ]
        self.assertEqual(queue_pr.assess(pr(check_run(), *extras), SHA), ("ready", []))

    def test_running_or_missing_required_check_is_pending(self) -> None:
        self.assertEqual(queue_pr.assess(pr(check_run(status="IN_PROGRESS", conclusion=None)),
                                         SHA)[0], "pending")
        self.assertEqual(queue_pr.assess(pr(check_run("HTTP cache origin")), SHA)[0], "pending")

    def test_only_the_latest_run_of_a_check_counts(self) -> None:
        cancelled = check_run(conclusion="CANCELLED", started="2026-11-07T09:00:00Z")
        self.assertEqual(queue_pr.assess(pr(cancelled, check_run()), SHA)[0], "ready")
        rerun = check_run(status="IN_PROGRESS", conclusion=None, started="2026-11-07T11:00:00Z")
        self.assertEqual(queue_pr.assess(pr(check_run(), rerun), SHA)[0], "pending")

    def test_unknown_mergeability_is_pending(self) -> None:
        status, reasons = queue_pr.assess(pr(check_run(), mergeable="UNKNOWN"), SHA)
        self.assertEqual(status, "pending")
        self.assertIn("merges cleanly", reasons[0])

    def test_check_from_another_app_does_not_count(self) -> None:
        self.assertEqual(queue_pr.assess(pr(check_run(app=1)), SHA)[0], "pending")

    def test_retargeted_head_must_merge_main_first(self) -> None:
        status, reasons = queue_pr.assess(pr(check_run(), retargeted="2026-11-07T09:30:00Z"), SHA)
        self.assertEqual(status, "refused")
        self.assertIn("base changed", reasons[0])
        already_merged = pr(check_run(), retargeted="2026-11-07T09:30:00Z", baseIsAncestor=True)
        self.assertEqual(queue_pr.assess(already_merged, SHA), ("ready", []))
        later = pr(check_run(), retargeted="2026-11-07T08:00:00Z")
        self.assertEqual(queue_pr.assess(later, SHA)[0], "ready")

    def test_stale_latest_commit_is_refused(self) -> None:
        stale = pr(check_run())
        stale["commits"]["nodes"][0]["commit"]["oid"] = "c" * 40
        self.assertEqual(queue_pr.assess(stale, SHA)[0], "refused")

    def test_closed_pr_is_refused(self) -> None:
        self.assertEqual(queue_pr.assess(pr(check_run(), state="MERGED"), SHA)[0], "refused")


class ArgumentTests(unittest.TestCase):
    def test_abbreviated_sha_and_bad_repo_are_rejected(self) -> None:
        for argv in (["12", "abc1234"], ["12", SHA, "--repo", "cslib-frontier"],
                     ["12", SHA, "--hold-hubs", "--allow-hub"]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                queue_pr.main(argv)


class QueueEstimateTests(unittest.TestCase):
    def test_estimate_counts_the_entries_ahead_of_a_new_or_queued_pr(self) -> None:
        self.assertEqual(
            queue_pr.queue_estimate(pr(queueDepth=16), 12),
            "Merge queue: 16 entries ahead of #12; roughly 42 min to land (16 x 14 min / 8 "
            "concurrent group builds, then its own build) if no group build fails.")
        queued = pr(queueDepth=16, mergeQueueEntry={"position": 2, "state": "QUEUED"})
        self.assertIn("1 entry ahead of #12; roughly 16 min", queue_pr.queue_estimate(queued, 12))
        self.assertIn("0 entries ahead of #12; roughly 14 min",
                      queue_pr.queue_estimate(pr(queueDepth=0), 12))
        self.assertIsNone(queue_pr.queue_estimate(pr(), 12))

    def test_fetch_pr_reads_the_queue_depth_only_when_well_formed(self) -> None:
        for queue, depth in (({"entries": {"totalCount": 5}}, 5), (None, None),
                             ({"entries": {"totalCount": True}}, None),
                             ({"entries": {"totalCount": -1}}, None)):
            response = first_page(check_run(), cursor=None)
            response["repository"]["mergeQueue"] = queue
            with self.subTest(queue=queue), \
                 patch.object(queue_pr, "gh_graphql", return_value=response):
                self.assertEqual(queue_pr.fetch_pr("o", "r", 12).get("queueDepth"), depth)

    def test_every_run_prints_the_estimate_first_even_when_refused(self) -> None:
        for fields, status in (({}, 0), ({"isDraft": True}, 1)):
            out = io.StringIO()
            with self.subTest(fields=fields), \
                 patch.object(queue_pr, "fetch_pr",
                              return_value=pr(check_run(), queueDepth=3, **fields)), \
                 patch.object(queue_pr, "check_queue_prefix", return_value=None), \
                 patch.object(queue_pr, "gh_graphql", return_value={
                     "enqueuePullRequest": {"mergeQueueEntry": {"position": 4}}}), \
                 contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                self.assertEqual(queue_pr.main(["12", SHA]), status, out.getvalue())
                self.assertTrue(out.getvalue().startswith(
                    "Merge queue: 3 entries ahead of #12; roughly 19 min"), out.getvalue())


class PaginationTests(unittest.TestCase):
    def run_main(self, *responses: dict | Exception, wait: str = "0"):
        out = io.StringIO()
        with patch.object(queue_pr, "gh_graphql", side_effect=responses) as graphql, \
             patch.object(queue_pr, "fetch_discussion", return_value=("unchanged",)), \
             patch.object(queue_pr, "check_queue_prefix", return_value=None), \
             patch.object(queue_pr.time, "sleep"), contextlib.redirect_stdout(out), \
             contextlib.redirect_stderr(out):
            status = queue_pr.main(["12", SHA, "--wait", wait])
        return status, out.getvalue(), graphql.call_args_list

    def test_required_attempt_after_first_hundred_can_fail_or_be_pending(self) -> None:
        first = [check_run(), *(check_run(f"other-{i}") for i in range(99))]
        for latest in (check_run(conclusion="FAILURE", started="2026-11-07T11:00:00Z"),
                       check_run(status="IN_PROGRESS", conclusion=None,
                                 started="2026-11-07T11:00:00Z")):
            with self.subTest(latest=latest):
                status, out, calls = self.run_main(first_page(*first), later_page(latest))
                self.assertEqual(status, 1, out)
                self.assertEqual([c.args[0] for c in calls],
                                 [queue_pr.QUERY, queue_pr.CONTEXTS_QUERY])

    def test_required_check_on_third_page_queues_the_exact_head(self) -> None:
        other = [check_run(f"other-{i}") for i in range(100)]
        entry = {"enqueuePullRequest": {"mergeQueueEntry": {"position": 3, "state": "QUEUED"}}}
        status, out, calls = self.run_main(first_page(*other),
                                            later_page(*other, cursor="page-2"),
                                            later_page(check_run()), entry)
        self.assertEqual(status, 0, out)
        self.assertEqual(calls, [
            call(queue_pr.QUERY, owner="cslib-community", name="cslib-frontier", number=12),
            call(queue_pr.CONTEXTS_QUERY, id=COMMIT_ID, after="page-1"),
            call(queue_pr.CONTEXTS_QUERY, id=COMMIT_ID, after="page-2"),
            call(queue_pr.ENQUEUE, id="PR_1", sha=SHA)])

    def test_later_page_still_requires_the_configured_app(self) -> None:
        status, _, calls = self.run_main(first_page(check_run("other")),
                                          later_page(check_run(app=1)))
        self.assertEqual(status, 1)
        self.assertEqual(len(calls), 2)

    def test_later_page_does_not_override_a_newer_first_page_failure(self) -> None:
        status, _, calls = self.run_main(
            first_page(check_run(conclusion="FAILURE", started="2026-11-07T11:00:00Z")),
            later_page(check_run()))
        self.assertEqual(status, 1)
        self.assertEqual(len(calls), 2)

    def test_later_page_optional_check_failure_is_refused(self) -> None:
        status, out, calls = self.run_main(
            first_page(check_run()),
            later_page(check_run("playground", conclusion="FAILURE")))
        self.assertEqual(status, 1, out)
        self.assertIn("playground", out)
        self.assertEqual(len(calls), 2)

    def test_wrong_or_missing_commit_cannot_supply_a_later_page(self) -> None:
        for page in ({"node": None}, later_page(check_run(), oid="b" * 40)):
            with self.subTest(page=page):
                status, out, calls = self.run_main(first_page(check_run()), page)
                self.assertEqual(status, 2, out)
                self.assertIn("matching commit", out)
                self.assertEqual(len(calls), 2)

    def test_push_during_pagination_cannot_enqueue_a_replacement_head(self) -> None:
        # Page two is still fetched by the immutable old commit ID. A concurrent push makes
        # GitHub reject enqueue's unchanged expectedHeadOid, rather than queueing the new head.
        status, out, calls = self.run_main(first_page(check_run("other")),
                                            later_page(check_run()),
                                            queue_pr.GhError("head changed before enqueue"))
        self.assertEqual(status, 2, out)
        self.assertEqual(calls[1], call(queue_pr.CONTEXTS_QUERY, id=COMMIT_ID, after="page-1"))
        self.assertEqual(calls[2], call(queue_pr.ENQUEUE, id="PR_1", sha=SHA))

    def test_null_rollup_on_first_page_is_pending(self) -> None:
        first = first_page()
        commit = first["repository"]["pullRequest"]["commits"]["nodes"][0]["commit"]
        commit["statusCheckRollup"] = None
        self.assertEqual(self.run_main(first)[0], 1)

    def test_null_or_incomplete_later_page_is_an_error(self) -> None:
        for rollup in (None, {"contexts": None}, {"contexts": {"nodes": []}},
                       {"contexts": {"nodes": [None], "pageInfo": {"hasNextPage": False}}}):
            with self.subTest(rollup=rollup):
                page = {"node": {"oid": SHA, "statusCheckRollup": rollup}}
                status, out, calls = self.run_main(first_page(check_run()),
                                                    page)
                self.assertEqual(status, 2, out)
                self.assertIn("incomplete check-context page", out)
                self.assertEqual(len(calls), 2)

    def test_missing_or_repeated_cursor_stops_without_enqueuing(self) -> None:
        for cursor in (None, ""):
            with self.subTest(cursor=cursor):
                first = first_page(check_run())
                info = first["repository"]["pullRequest"]["commits"]["nodes"][0]["commit"]
                info["statusCheckRollup"]["contexts"]["pageInfo"]["endCursor"] = cursor
                self.assertEqual(self.run_main(first)[0], 2)
        status, out, calls = self.run_main(first_page(check_run()),
                                            later_page(check_run(), cursor="page-1"))
        self.assertEqual(status, 2, out)
        self.assertEqual(len(calls), 2)

    def test_graphql_failure_on_later_page_stops_without_enqueuing(self) -> None:
        status, out, calls = self.run_main(first_page(check_run()), queue_pr.GhError("API error"))
        self.assertEqual(status, 2)
        self.assertIn("API error", out)
        self.assertEqual(len(calls), 2)

    def test_mergeability_retry_fetches_all_pages_again(self) -> None:
        status, out, calls = self.run_main(
            first_page(check_run(), mergeable="UNKNOWN"), later_page(check_run("other")),
            first_page(check_run()),
            later_page(check_run(conclusion="FAILURE", started="2026-11-07T11:00:00Z")))
        self.assertEqual(status, 1, out)
        self.assertEqual([c.args[0] for c in calls],
                         [queue_pr.QUERY, queue_pr.CONTEXTS_QUERY] * 2)

    def test_waiting_for_checks_fetches_fresh_pages(self) -> None:
        entry = {"enqueuePullRequest": {"mergeQueueEntry": {"position": 1, "state": "QUEUED"}}}
        status, out, calls = self.run_main(
            first_page(check_run("other")),
            later_page(check_run(status="IN_PROGRESS", conclusion=None)),
            first_page(check_run("other")), later_page(check_run()), entry, wait="1")
        self.assertEqual(status, 0, out)
        self.assertEqual([c.args[0] for c in calls],
                         [queue_pr.QUERY, queue_pr.CONTEXTS_QUERY] * 2 + [queue_pr.ENQUEUE])


class GraphqlResponseTests(unittest.TestCase):
    def test_invalid_json_null_data_and_graphql_errors_raise_gh_error(self) -> None:
        for output in ("not JSON", "null", '{"data": null}',
                       json.dumps({"data": None, "errors": [{"message": "denied"}]})):
            with self.subTest(output=output), \
                 patch.object(queue_pr.subprocess, "run",
                              return_value=subprocess.CompletedProcess([], 0, output, "")), \
                 self.assertRaises(queue_pr.GhError):
                queue_pr.gh_graphql(queue_pr.QUERY)


def discussion_comment(identity: str = "C1", body: str = "approve", **fields) -> dict:
    return {"id": identity, "body": body, "updatedAt": "2026-11-13T11:16:09Z", **fields}


def discussion_page() -> dict:
    return {"node": {"id": "PR_1", "body": "PR scope", "comments": connection(),
                     "reviews": connection(), "reviewThreads": connection()}}


def discussion_thread(identity: str = "T1", **fields) -> dict:
    return {"id": identity, "isResolved": True, "comments": connection(
        discussion_comment("RC1", state="SUBMITTED")), **fields}


class DiscussionTests(unittest.TestCase):
    def snapshot(self, *pages):
        with patch.object(queue_pr, "gh_graphql", side_effect=pages) as api:
            result = queue_pr.fetch_discussion("PR_1")
        return result, api.call_args_list

    def test_body_comments_reviews_and_inline_changes_are_observable(self) -> None:
        initial = discussion_page()
        node = initial["node"]
        node["comments"] = connection(discussion_comment())
        node["reviews"] = connection(discussion_comment(
            "R1", state="APPROVED", submittedAt="2026-11-13T11:16:09Z"))
        node["reviewThreads"] = connection(discussion_thread())
        baseline, _ = self.snapshot(initial)
        # The old comment is edited without advancing its second-resolution timestamp.
        changes = [lambda p: p.update(body="human review required"),
                   lambda p: p["comments"]["nodes"].append(discussion_comment("C2", "hold")),
                   lambda p: p["comments"]["nodes"][0].update(body="hold"),
                   lambda p: p["comments"]["nodes"].clear(),
                   lambda p: p["reviews"]["nodes"][0].update(body="approval held"),
                   lambda p: p["reviews"]["nodes"][0].update(state="DISMISSED"),
                   lambda p: p["reviews"]["nodes"].append(discussion_comment(
                       "R2", state="CHANGES_REQUESTED", submittedAt="2026-11-13T11:17:49Z")),
                   lambda p: p["reviewThreads"]["nodes"][0].update(isResolved=False),
                   lambda p: p["reviewThreads"]["nodes"][0]["comments"]["nodes"][0].update(
                       body="still broken"),
                   lambda p: p["reviewThreads"]["nodes"][0]["comments"]["nodes"].append(
                       discussion_comment("RC2", "hold", state="SUBMITTED"))]
        for index, change in enumerate(changes):
            with self.subTest(change=index):
                changed = copy.deepcopy(initial)
                change(changed["node"])
                self.assertNotEqual(self.snapshot(changed)[0], baseline)

    def test_order_ci_events_reactions_and_unpublished_drafts_do_not_change_snapshot(self) -> None:
        initial = discussion_page()
        initial["node"]["comments"] = connection(discussion_comment(), discussion_comment("C2"))
        baseline, _ = self.snapshot(initial)
        changed = copy.deepcopy(initial)
        node = changed["node"]
        node.update(updatedAt="later", statusCheckRollup="new CI event")
        node["comments"]["nodes"].reverse()
        node["comments"]["nodes"][0]["reactions"] = ["THUMBS_UP"]
        node["reviews"] = connection(discussion_comment("R1", state="PENDING", submittedAt=None))
        node["reviewThreads"] = connection(discussion_thread(comments=connection(
            discussion_comment("RC1", state="PENDING"))))
        self.assertEqual(self.snapshot(changed)[0], baseline)

    def test_all_three_connections_and_nested_comments_are_paginated_by_owner(self) -> None:
        first = discussion_page()
        first["node"].update(comments=connection(discussion_comment(), cursor="c1"),
                             reviews=connection(cursor="r1"),
                             reviewThreads=connection(cursor="t1"))
        thread = discussion_thread(comments=connection(cursor="rc1"))
        result, calls = self.snapshot(
            first,
            {"node": {"id": "PR_1", "comments": connection(discussion_comment("C2"), cursor="c2")}},
            {"node": {"id": "PR_1", "comments": connection(discussion_comment("C3", "hold"))}},
            {"node": {"id": "PR_1", "reviews": connection(discussion_comment(
                "R1", state="DISMISSED", submittedAt="2026-11-13T11:16:09Z"))}},
            {"node": {"id": "PR_1", "reviewThreads": connection(thread)}},
            {"node": {"id": "T1", "comments": connection(
                discussion_comment("RC1", state="SUBMITTED"))}})
        self.assertEqual(len(result[1]), 3)
        self.assertEqual(result[1][-1][1], "hold")
        self.assertEqual(result[2][0][3], "DISMISSED")
        self.assertEqual(len(result[3][0][2]), 1)
        self.assertEqual([c.kwargs for c in calls], [
            {"id": "PR_1"}, {"id": "PR_1", "after": "c1"},
            {"id": "PR_1", "after": "c2"}, {"id": "PR_1", "after": "r1"},
            {"id": "PR_1", "after": "t1"}, {"id": "T1", "after": "rc1"}])
        self.assertIn("... on PullRequestReviewThread", calls[-1].args[0])

    def test_missing_pr_identity_or_body_is_an_error(self) -> None:
        for node in (None, {}, {"id": "another"}, {"id": "PR_1", "body": None}):
            with self.subTest(node=node), self.assertRaises(queue_pr.GhError):
                self.snapshot({"node": node})

    def test_null_malformed_or_incomplete_connections_are_errors(self) -> None:
        bad = (None, [], "bad", {}, {"nodes": [], "pageInfo": {}},
               {"nodes": [None], "pageInfo": {"hasNextPage": False}})
        for field in ("comments", "reviews", "reviewThreads", "inline"):
            for connection_value in bad:
                with self.subTest(field=field, value=connection_value), \
                     self.assertRaises(queue_pr.GhError):
                    page = discussion_page()
                    if field == "inline":
                        page["node"]["reviewThreads"] = connection(
                            discussion_thread(comments=connection_value))
                    else:
                        page["node"][field] = connection_value
                    self.snapshot(page)

    def test_missing_text_review_time_and_thread_states_are_errors(self) -> None:
        for field, item in (
                ("comments", discussion_comment(body=None)),
                ("comments", discussion_comment(updatedAt=None)),
                ("reviews", discussion_comment("R1", state="APPROVED", submittedAt=None)),
                ("reviews", discussion_comment("R1", state=[])),
                ("reviewThreads", discussion_thread(isResolved=None)),
                ("reviewThreads", discussion_thread(comments=connection(
                    discussion_comment("RC1", state=None))))):
            with self.subTest(field=field, item=item), self.assertRaises(queue_pr.GhError):
                page = discussion_page()
                page["node"][field] = connection(item)
                self.snapshot(page)

    def test_later_pages_require_matching_owner_valid_cursor_and_distinct_ids(self) -> None:
        initial = discussion_page()
        initial["node"]["comments"] = connection(discussion_comment(), cursor="c1")
        for later in ({"node": None}, {"node": {"id": "another"}},
                      {"node": {"id": "PR_1", "comments": connection(discussion_comment())}},
                      {"node": {"id": "PR_1", "comments": connection({"body": "no ID"})}},
                      {"node": {"id": "PR_1", "comments": connection(cursor="c1")}},
                      queue_pr.GhError("API failed")):
            with self.subTest(later=later), self.assertRaises(queue_pr.GhError):
                self.snapshot(copy.deepcopy(initial), later)
        for cursor in (None, ""):
            with self.subTest(cursor=cursor), self.assertRaises(queue_pr.GhError):
                malformed = copy.deepcopy(initial)
                malformed["node"]["comments"]["pageInfo"]["endCursor"] = cursor
                self.snapshot(malformed)


class WaitingDiscussionTests(unittest.TestCase):
    def run_main(self, prs, discussions=("same", "same"), wait="1"):
        out, events = io.StringIO(), []
        def snapshot(_):
            events.append("discussion")
            response = next(snapshots)
            if isinstance(response, Exception):
                raise response
            return response
        snapshots = iter(discussions)
        with patch.object(queue_pr, "fetch_pr", side_effect=prs), \
             patch.object(queue_pr, "fetch_discussion", side_effect=snapshot) as discussion, \
             patch.object(queue_pr, "check_queue_prefix", return_value=None), \
             patch.object(queue_pr.time, "sleep", side_effect=lambda _: events.append("sleep")), \
             patch.object(queue_pr, "gh_graphql", return_value={
                 "enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}) as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            result = queue_pr.main(["5134", SHA, "--wait", wait])
        return result, out.getvalue(), events, discussion, api

    def test_hold_posted_during_wait_refuses_without_enqueuing(self) -> None:
        pending = pr(check_run(status="IN_PROGRESS", conclusion=None))
        result, out, events, _, api = self.run_main(
            [pending, pr(check_run())], ("source approval", "final material review held"))
        self.assertEqual(result, 1, out)
        self.assertIn("discussion changed", out)
        self.assertIn("reread", out)
        self.assertEqual(events, ["discussion", "sleep", "discussion"])
        api.assert_not_called()

    def test_unchanged_discussion_is_read_only_twice_and_queues_expected_head(self) -> None:
        pending = pr(check_run(status="IN_PROGRESS", conclusion=None))
        result, out, events, _, api = self.run_main([pending, pending, pr(check_run())])
        self.assertEqual(result, 0, out)
        self.assertEqual(events, ["discussion", "sleep", "sleep", "discussion"])
        api.assert_called_once_with(queue_pr.ENQUEUE, id="PR_1", sha=SHA)

    def test_automatic_mergeability_wait_is_guarded_even_without_wait_option(self) -> None:
        result, out, events, _, api = self.run_main(
            [pr(check_run(), mergeable="UNKNOWN"), pr(check_run())],
            ("approved", "hold"), wait="0")
        self.assertEqual(result, 1, out)
        self.assertEqual(events, ["discussion", "sleep", "discussion"])
        api.assert_not_called()

    def test_instant_ready_or_no_sleep_pending_does_not_read_discussion(self) -> None:
        for initial, expected in ((pr(check_run()), 0), (pr(), 1)):
            with self.subTest(expected=expected):
                result, out, events, discussion, _ = self.run_main([initial], wait="0")
                self.assertEqual(result, expected, out)
                self.assertEqual(events, [])
                discussion.assert_not_called()

    def test_already_queued_does_not_read_discussion_or_mutate_even_after_wait(self) -> None:
        queued = pr(check_run(), mergeQueueEntry={"position": 2, "state": "QUEUED"})
        for prs in ([queued], [pr(check_run(), mergeable="UNKNOWN"), queued]):
            with self.subTest(prs=prs):
                result, out, events, _, api = self.run_main(prs, ("baseline",))
                self.assertEqual(result, 0, out)
                self.assertEqual(events.count("discussion"), len(prs) - 1)
                api.assert_not_called()

    def test_incomplete_initial_or_final_snapshot_prevents_enqueue(self) -> None:
        pending = pr(check_run(), mergeable="UNKNOWN")
        for discussions in ((queue_pr.GhError("incomplete discussion"),),
                            ("baseline", queue_pr.GhError("incomplete discussion"))):
            with self.subTest(discussions=discussions):
                result, out, _, _, api = self.run_main([pending, pr(check_run())], discussions)
                self.assertEqual(result, 2, out)
                self.assertIn("incomplete discussion", out)
                api.assert_not_called()

    def test_failed_check_or_changed_head_still_prevents_enqueue(self) -> None:
        pending = pr(check_run(status="IN_PROGRESS", conclusion=None))
        for final in (pr(check_run(conclusion="FAILURE")), pr(check_run(), headRefOid="b" * 40)):
            with self.subTest(final=final):
                result, out, events, _, api = self.run_main([pending, final], ("baseline",))
                self.assertEqual(result, 1, out)
                self.assertEqual(events.count("discussion"), 1)
                api.assert_not_called()


NOW = queue_pr.datetime.datetime(2026, 11, 25, 5, 0, tzinfo=queue_pr.datetime.timezone.utc)
HEAD_TIME = "2026-11-25T03:00:00Z"


def post(body: str, posted: str = "2026-11-25T04:00:00Z", url: str = "c", *,
         author: str = "fleet-account", writer: bool = True) -> queue_pr.ReviewPost:
    return queue_pr.ReviewPost(url, posted, body, author, writer)


def outside(body: str, posted: str = "2026-11-25T04:00:00Z",
            url: str = "outside") -> queue_pr.ReviewPost:
    """A post from an account without write access."""
    return post(body, posted, url, author="mallory", writer=False)


def approve(posted: str = "2026-11-25T04:00:00Z", sha: str = SHA, by: str = "rev-a",
            url: str = "approve") -> queue_pr.ReviewPost:
    return post(f"**APPROVE** at {sha} by {by} (agent)\n\nLooks right.", posted, url)


class ReviewRecordTests(unittest.TestCase):
    def check(self, *posts: queue_pr.ReviewPost, reviewer: str | None = None):
        return queue_pr.review_record_check(list(posts), SHA, now=NOW, since=HEAD_TIME,
                                            reviewer=reviewer)

    def assertRefused(self, result, *fragments: str) -> None:
        refusals, _ = result
        self.assertTrue(any(all(f in r for f in fragments) for r in refusals),
                        f"no refusal mentions {fragments}: {refusals}")

    def test_no_records_or_a_plain_approval_allow_queueing(self) -> None:
        self.assertEqual(self.check(), ([], []))
        self.assertEqual(self.check(approve()), ([], []))

    def test_hold_in_force_refuses_until_its_owner_releases_it_or_it_expires(self) -> None:
        hold = post("Waiting on the lower PR.\n  **HOLD owner=rev-b until=2026-11-25T08:00Z "
                    "reason=lower PR #10 has not landed", "2026-11-25T03:30:00Z", "hold")
        self.assertRefused(self.check(hold, approve()), "HOLD owner=rev-b", "lower PR #10",
                           "HOLD-RELEASED by=rev-b")
        released = post("HOLD-RELEASED by=rev-b reason=#10 landed", "2026-11-25T04:30:00Z")
        self.assertEqual(self.check(hold, approve(), released)[0], [])
        by_other = post("HOLD-RELEASED by=rev-c reason=impatient", "2026-11-25T04:30:00Z")
        self.assertRefused(self.check(hold, approve(), by_other), "HOLD owner=rev-b")
        earlier_release = post("HOLD-RELEASED by=rev-b reason=old", "2026-11-25T03:00:00Z")
        self.assertRefused(self.check(earlier_release, hold, approve()), "HOLD owner=rev-b")
        expired = post("HOLD owner=rev-b until=2026-11-25T04:59Z reason=x", "2026-11-25T03:30:00Z")
        self.assertEqual(self.check(expired, approve())[0], [])

    def test_a_hold_named_in_the_approval_itself_refuses(self) -> None:
        named = post(f"**APPROVE** at {SHA} by rev-a\n\nHOLD owner=maintainer "
                     "until=2026-11-26T00:00Z reason=migration first", "2026-11-25T04:00:00Z")
        self.assertRefused(self.check(named), "HOLD owner=maintainer", "migration first",
                           "posted from the `SamuelSchlesinger` account")
        for by in ("maintainer", "SamuelSchlesinger"):
            for account in ("SamuelSchlesinger", "samuelschlesinger"):
                released = post(f"HOLD-RELEASED by={by} reason=done", "2026-11-25T04:10:00Z",
                                author=account)
                self.assertEqual(self.check(named, released)[0], [])
        self.assertRefused(self.check(named, post("HOLD-RELEASED by=rev-a reason=done",
                                                  "2026-11-25T04:10:00Z",
                                                  author="SamuelSchlesinger")),
                           "owner=maintainer")

    def test_the_maintainers_hold_is_released_only_from_the_maintainers_account(self) -> None:
        for owner in ("maintainer", "SamuelSchlesinger"):
            hold = post(f"HOLD owner={owner} until=2026-11-26T00:00Z reason=statement review",
                        "2026-11-25T03:30:00Z", "hold")
            for by in ("maintainer", "SamuelSchlesinger"):
                line = f"HOLD-RELEASED by={by} reason=reviewed"
                with self.subTest(owner=owner, by=by):
                    # Typing the maintainer's name from another account, with or without write
                    # access, releases nothing.
                    for other in (post(line, "2026-11-25T04:10:00Z", author="other-fleet"),
                                  post(line, "2026-11-25T04:10:00Z", author=""),
                                  outside(line, "2026-11-25T04:10:00Z")):
                        self.assertRefused(self.check(hold, approve(), other), f"owner={owner}")
                    own = post(line, "2026-11-25T04:10:00Z", author="SamuelSchlesinger")
                    self.assertEqual(self.check(hold, approve(), own)[0], [])
        # Another owner's hold is still released by its id, from any account with write access.
        hold = post("HOLD owner=rev-b until=2026-11-26T00:00Z reason=x", "2026-11-25T03:30:00Z")
        release = post("HOLD-RELEASED by=rev-b reason=done", "2026-11-25T04:10:00Z",
                       author="other-fleet")
        self.assertEqual(self.check(hold, approve(), release)[0], [])

    def test_ci_wait_hold_is_capped_at_25_minutes_and_shared_among_writers(self) -> None:
        # Posted 20 minutes before NOW (05:00Z) with a 5-hour until: still active, capped to 05:05Z.
        active = post("HOLD owner=ci-wait:rev-a until=2026-11-25T09:40Z reason=awaiting lean-checks",
                      "2026-11-25T04:40:00Z", "ci-hold")
        self.assertRefused(self.check(approve(), active),
                           "HOLD owner=ci-wait:rev-a until=2026-11-25T05:05Z",
                           "any write-access reviewer or coordinator")
        # Posted 25 minutes before NOW with a 5-hour until: capped lease has elapsed.
        lapsed = post("HOLD owner=ci-wait:rev-a until=2026-11-25T09:35Z reason=awaiting lean-checks",
                      "2026-11-25T04:35:00Z", "ci-hold")
        self.assertEqual(self.check(approve(), lapsed)[0], [])
        # Any write-access account may release ci-wait or ci-wait:<id> with a non-empty reason.
        for owner in ("ci-wait", "ci-wait:rev-a"):
            hold = post(f"HOLD owner={owner} until=2026-11-25T05:05Z reason=awaiting lean-checks",
                        "2026-11-25T04:45:00Z", "ci-hold")
            shared = post("HOLD-RELEASED by=coord-1 reason=ci-green-advisories-clean",
                          "2026-11-25T04:50:00Z", author="other-fleet")
            self.assertEqual(self.check(approve(), hold, shared)[0], [])
            # Non-writer, empty reason, and premature `expired` do not release it.
            self.assertRefused(
                self.check(approve(), hold,
                           outside("HOLD-RELEASED by=coord-1 reason=ci-green",
                                   "2026-11-25T04:50:00Z")),
                f"owner={owner}")
            self.assertRefused(
                self.check(approve(), hold,
                           post("HOLD-RELEASED by=coord-1 reason=", "2026-11-25T04:50:00Z")),
                f"owner={owner}")
            self.assertRefused(
                self.check(approve(), hold,
                           post("HOLD-RELEASED by=coord-1 reason=expired", "2026-11-25T04:50:00Z")),
                f"owner={owner}")
        # Releasing a separate exact-owner hold leaves the ci-wait hold active.
        dep = post("HOLD owner=rev-b until=2026-11-25T08:00Z reason=lower PR #10",
                   "2026-11-25T04:40:00Z", "dep")
        dep_rel = post("HOLD-RELEASED by=rev-b reason=#10 landed", "2026-11-25T04:50:00Z")
        self.assertRefused(self.check(approve(), dep, active, dep_rel), "owner=ci-wait:rev-a")
        # A shared release clears ci-wait without clearing a maintainer hold.
        maint = post("HOLD owner=maintainer until=2026-11-26T00:00Z reason=sign-off",
                     "2026-11-25T04:40:00Z", "maint")
        ci_rel = post("HOLD-RELEASED by=coord-1 reason=ci-green", "2026-11-25T04:50:00Z")
        refusals, _ = self.check(approve(), maint, active, ci_rel)
        self.assertEqual(len(refusals), 1)
        self.assertIn("owner=maintainer", refusals[0])
        # `_releases` itself remains exact-owner so `queue_freeze.py` is unaffected.
        self.assertFalse(queue_pr._releases("ci-wait:rev-a", "coord-1", "other-fleet"))

    def test_records_in_fenced_code_blocks_are_examples_not_records(self) -> None:
        example = post("Use this form:\n```\nHOLD owner=rev-b until=2026-11-25T08:00Z reason=x\n"
                       f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z\n```\n"
                       "~~~text\nHOLD owner=rev-c until=2026-11-25T08:00Z reason=y\n~~~\n"
                       "Holding nothing here.", "2026-11-25T04:50:00Z", "example")
        self.assertEqual(self.check(approve(), example),
                         ([], ["example: Holding nothing here."]))
        after = post("```\nnot closed\nHOLD owner=rev-b until=2026-11-25T08:00Z reason=x",
                     "2026-11-25T04:50:00Z")
        self.assertEqual(self.check(approve(), after)[0], [])

    def test_commonmark_fences_handle_nesting_lengths_inline_code_and_indentation(self) -> None:
        hold = "HOLD owner=rev-b until=2026-11-25T08:00Z reason=live"
        # 4-backtick outer fence containing a 3-backtick inner block must not leak a quoted HOLD.
        nested_bt = (
            "Example:\n````markdown\n```lean\nsome code\n```\n"
            f"{hold}\n````\n"
        )
        self.assertEqual(queue_pr._unfenced_lines(nested_bt), ["Example:"])
        self.assertEqual(self.check(approve(), post(nested_bt, "2026-11-25T04:50:00Z"))[0], [])

        # Line-leading inline triple-backtick code span is not an opening fence; live HOLD counts.
        inline_bt = f"```foo``` is clean.\n{hold}\n"
        self.assertEqual(queue_pr._unfenced_lines(inline_bt), ["```foo``` is clean.", hold])
        self.assertRefused(self.check(approve(), post(inline_bt, "2026-11-25T04:50:00Z")),
                           "HOLD owner=rev-b", "live")
        # Backtick anywhere in info string disqualifies a backtick opening fence.
        info_bt = f"```lean`\n{hold}\n"
        self.assertEqual(queue_pr._unfenced_lines(info_bt), ["```lean`", hold])

        # Empty fence, longer closing fence, and closing fence with trailing spaces/tabs all close.
        for fenced in (
                f"```\n```\n{hold}\n",
                f"```lean\nHOLD owner=rev-c until=2026-11-25T08:00Z reason=quoted\n````\n{hold}\n",
                f"   ```text\nHOLD owner=rev-c until=2026-11-25T08:00Z reason=quoted\n   ``` \t \n"
                f"{hold}\n",
                f"~~~~markdown\n~~~text\n```\nHOLD owner=rev-c until=2026-11-25T08:00Z reason=q\n"
                f"~~~~~\n{hold}\n"):
            with self.subTest(fenced=fenced.splitlines()[0]):
                self.assertEqual(queue_pr._unfenced_lines(fenced), [hold])
                self.assertRefused(self.check(approve(), post(fenced, "2026-11-25T04:50:00Z")),
                                   "HOLD owner=rev-b", "live")

        # Closing fence with trailing text, wrong char, or 4+ spaces does not close the block.
        for still_fenced in (
                f"```\n```lean\n{hold}\n```\n",
                f"```\n``` trailing\n{hold}\n```\n",
                f"```\n~~~\n{hold}\n```\n",
                f"```\n    ```\n{hold}\n```\n",
                f"~~~\n```\n{hold}\n~~~\n",
                f"~~~\n~~~ trailing\n{hold}\n~~~\n"):
            with self.subTest(still_fenced=still_fenced.splitlines()[1]):
                self.assertEqual(queue_pr._unfenced_lines(still_fenced), [])
                self.assertEqual(self.check(approve(), post(still_fenced, "2026-11-25T04:50:00Z"))[0],
                                 [])

        # 4-space indented or tab-indented backticks/tildes do not open a fenced block.
        for not_opener in (f"    ```\n{hold}\n", f"\t```\n{hold}\n", f"    ~~~\n{hold}\n"):
            with self.subTest(not_opener=not_opener.splitlines()[0]):
                self.assertEqual(queue_pr._unfenced_lines(not_opener)[-1], hold)
                self.assertRefused(self.check(approve(), post(not_opener, "2026-11-25T04:50:00Z")),
                                   "HOLD owner=rev-b", "live")

        # Linear-time smoke check on pathological repeated fence characters.
        long_inline = "`" * 100_000 + "a`\n" + hold + "\n"
        self.assertEqual(queue_pr._unfenced_lines(long_inline)[-1], hold)
        long_tilde = "~" * 100_000 + "\nquoted\n" + "~" * 100_000 + "\n" + hold + "\n"
        self.assertEqual(queue_pr._unfenced_lines(long_tilde), [hold])

    def test_list_item_fenced_blocks_at_four_plus_spaces_stay_fenced(self) -> None:
        live_hold = post("HOLD owner=rev-b until=2026-11-25T08:00Z reason=real blocker",
                         "2026-11-25T03:30:00Z", "hold")
        # 5-space fenced HOLD-RELEASED inside a nested list item must NOT release a live hold.
        quoted_release = post(
            "1. Note:\n"
            "   - To release later, post:\n"
            "     ```text\n"
            "     HOLD-RELEASED by=rev-b reason=example\n"
            "     ```\n",
            "2026-11-25T04:30:00Z",
            "example-release",
        )
        self.assertRefused(self.check(live_hold, approve(), quoted_release),
                           "HOLD owner=rev-b", "real blocker")

        # 5-space fenced Supersedes inside a nested list item must NOT clear REQUEST_CHANGES.
        changes = post(f"**REQUEST_CHANGES** at {SHA} by rev-b\n\nNeeds fix.",
                       "2026-11-25T04:10:00Z", "rc")
        quoted_supersedes = post(
            f"**APPROVE** at {SHA} by rev-a\n\n"
            "1. Note:\n"
            "   - Format example:\n"
            "     ```\n"
            "     Supersedes: rev-b — example\n"
            "     ```\n",
            "2026-11-25T04:20:00Z",
            "app-quoted",
        )
        self.assertRefused(self.check(changes, quoted_supersedes), "(rc)", "rev-b")

        # 4- and 5-space fenced HOLD inside list items (including same-line `- ``` `) must NOT
        # trigger a false blocking hold, while a live HOLD after dedenting an unclosed list-item
        # fence MUST still fire.
        for quoted_hold in (
                "10. Example:\n    ```text\n    HOLD owner=rev-c until=2026-11-25T08:00Z reason=q\n    ```\n",
                "1. Note:\n   - Example:\n\n     ```text\n     HOLD owner=rev-c until=2026-11-25T08:00Z reason=q\n     ```\n",
                "- ```text\n  HOLD owner=rev-c until=2026-11-25T08:00Z reason=q\n  ```\n"):
            with self.subTest(quoted_hold=quoted_hold.splitlines()[0]):
                self.assertEqual(self.check(approve(), post(quoted_hold, "2026-11-25T04:50:00Z"))[0], [])

        unclosed_list_fence = (
            "1. Note:\n"
            "   - Example:\n"
            "     ```text\n"
            "     HOLD owner=rev-c until=2026-11-25T08:00Z reason=quoted\n"
            "HOLD owner=rev-d until=2026-11-25T08:00Z reason=real\n"
        )
        refusals = self.check(approve(), post(unclosed_list_fence, "2026-11-25T04:50:00Z"))[0]
        self.assertEqual(len(refusals), 1, refusals)
        self.assertIn("HOLD owner=rev-d", refusals[0])

        # Quoted review-record lines inside a 5-space list-item fenced block are not parsed.
        quoted_record = (
            f"**APPROVE** at {SHA} by rev-a\n\n"
            "1. Template:\n"
            "   - Format:\n"
            "     ```text\n"
            "     Scope: whole\n"
            "     Callers: fake\n"
            "     Nearest results: fake\n"
            "     Strength: fake\n"
            "     Proofs: fake\n"
            "     Removals: fake\n"
            "     ```\n"
        )
        self.assertEqual(queue_pr._record_fields(quoted_record), {})

    def test_unexpired_claim_of_another_reviewer_without_a_verdict_refuses(self) -> None:
        claim = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z",
                     "2026-11-25T04:50:00Z", "claim")
        self.assertRefused(self.check(approve(), claim), "`rev-b` claims review",
                           "2026-11-25T05:30Z", "--reviewer")
        self.assertEqual(self.check(approve(), claim, reviewer="rev-b")[0], [])
        refused = self.check(approve(), claim, reviewer="rev-a")
        self.assertRefused(refused, "`rev-b` claims review")
        self.assertNotIn("--reviewer", " ".join(refused[0]))
        other_head = post(f"CLAIM review head={'b' * 40} by=rev-b until=2026-11-25T05:30Z",
                          "2026-11-25T04:50:00Z")
        self.assertEqual(self.check(approve(), other_head)[0], [])
        expired = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T04:59Z",
                       "2026-11-25T04:20:00Z")
        self.assertEqual(self.check(approve(), expired)[0], [])

    def test_a_claim_holds_at_most_forty_five_minutes_after_it_was_posted(self) -> None:
        overlong = post(f"**CLAIM review head={SHA} by=rev-b until=2026-11-26T00:00Z**",
                        "2026-11-25T04:10:00Z")
        self.assertEqual(self.check(approve(), overlong)[0], [])
        recent = post(f"**CLAIM review head={SHA} by=rev-b until=2026-11-26T00:00Z**",
                      "2026-11-25T04:30:00Z")
        self.assertRefused(self.check(approve(), recent), "until 2026-11-25T05:15Z")

    def test_the_claimants_verdict_at_the_head_ends_its_claim(self) -> None:
        claim = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z",
                     "2026-11-25T04:40:00Z")
        for verdict, ends in (
                (approve("2026-11-25T04:50:00Z", by="rev-b"), True),
                (post(f"**APPROVE** at {SHA} by rev-b. This is agent review.",
                      "2026-11-25T04:50:00Z"), True),
                (post(f"**APPROVE** at {SHA} by `rev-b`),", "2026-11-25T04:50:00Z"), True),
                (post(f"**REQUEST_CHANGES** at `{SHA[:12]}` by `rev-b`", "2026-11-25T04:50:00Z"),
                 True),
                (post(f"**APPROVE** at {SHA}\n\n`rev-b` (agent) checked the statement.",
                      "2026-11-25T04:50:00Z"), True),
                (approve("2026-11-25T04:50:00Z", by="rev-c"), False),
                (approve("2026-11-25T04:50:00Z", sha="b" * 40, by="rev-b"), False),
                (approve("2026-11-25T04:30:00Z", by="rev-b"), False)):
            with self.subTest(verdict=verdict.body.splitlines()[0], posted=verdict.posted):
                posts = sorted([claim, verdict], key=lambda p: p.posted)
                claims = [r for r in self.check(*posts)[0] if "claims review" in r]
                self.assertEqual(claims == [], ends, claims)

    def test_claim_released_ends_only_the_matching_reviewers_earlier_claim_at_the_head(self) -> None:
        claim = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z",
                     "2026-11-25T04:40:00Z", "claim")
        released = post(f"CLAIM-RELEASED head={SHA} by=rev-b reason=already reviewed",
                        "2026-11-25T04:45:00Z")
        self.assertEqual(self.check(approve(), claim, released), ([], []))
        bold_with_hold_word = post(
            f"  **CLAIM-RELEASED head={SHA} by=rev-b reason=holding off for another reviewer**",
            "2026-11-25T04:45:00Z")
        self.assertEqual(self.check(approve(), claim, bold_with_hold_word), ([], []))
        same_post = post(
            f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z\n"
            f"CLAIM-RELEASED head={SHA} by=rev-b reason=yielded to earlier claim",
            "2026-11-25T04:40:00Z")
        self.assertEqual(self.check(approve(), same_post), ([], []))
        by_other = post(f"CLAIM-RELEASED head={SHA} by=rev-c reason=impatient",
                        "2026-11-25T04:45:00Z")
        self.assertRefused(self.check(approve(), claim, by_other),
                           "`rev-b` claims review", f"CLAIM-RELEASED head={SHA} by=rev-b")
        other_head = post(f"CLAIM-RELEASED head={'b' * 40} by=rev-b reason=stale",
                          "2026-11-25T04:45:00Z")
        self.assertRefused(self.check(approve(), claim, other_head), "`rev-b` claims review")
        fenced = post(f"```\nCLAIM-RELEASED head={SHA} by=rev-b reason=example\n```",
                      "2026-11-25T04:45:00Z")
        self.assertRefused(self.check(approve(), claim, fenced), "`rev-b` claims review")
        reclaimed = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:35Z",
                         "2026-11-25T04:50:00Z")
        self.assertRefused(self.check(approve(), claim, released, reclaimed),
                           "`rev-b` claims review")

    def test_request_changes_after_the_newest_approval_at_the_head_refuses(self) -> None:
        changes = post(f"**REQUEST_CHANGES** at `{SHA[:12]}` by `rev-b`\n\nThe name overclaims.",
                       "2026-11-25T04:30:00Z", "changes")
        self.assertRefused(self.check(approve(), changes), "**REQUEST_CHANGES**", "changes")
        self.assertRefused(self.check(changes), "**REQUEST_CHANGES**")
        self.assertEqual(
            self.check(changes, approve("2026-11-25T04:40:00Z", by="rev-b"))[0], [])
        at_old_head = post(f"**REQUEST_CHANGES** at {'b' * 40}", "2026-11-25T04:30:00Z")
        self.assertEqual(self.check(approve(), at_old_head)[0], [])
        not_first_line = post(f"Note\n**REQUEST_CHANGES** at {SHA}", "2026-11-25T04:30:00Z")
        self.assertEqual(self.check(approve(), not_first_line)[0], [])
        short = post("**REQUEST_CHANGES** at aaaaaa", "2026-11-25T04:30:00Z")
        self.assertEqual(self.check(approve(), short)[0], [])

    def test_cross_reviewer_override_requires_supersedes_with_reason(self) -> None:
        changes = post(f"**REQUEST_CHANGES** at `{SHA[:12]}` by `rev-b`\n\nThe name overclaims.",
                       "2026-11-25T04:30:00Z", "https://example.test/rc1")
        # Plain approval from a different reviewer is refused with URL, reviewer ID and format.
        self.assertRefused(
            self.check(changes, approve("2026-11-25T04:40:00Z", by="rev-a")),
            "https://example.test/rc1", "rev-b", "Supersedes: rev-b — <reason>")
        # Empty/punctuation reasons, wrong IDs, partial token matches and fenced lines fail.
        for extra in (
                "Supersedes: rev-b",
                "Supersedes: rev-b —",
                "Supersedes: rev-b — . — - :",
                "Supersedes: rev-b -   ",
                "Supersedes: rev-b: ...",
                "Supersedes: rev-b — ,",
                "Supersedes: rev-b — \t , ; \t",
                "**Supersedes: rev-b —**",
                "Supersedes: rev-c — addressed",
                "Supersedes: rev-b2 — addressed",
                "Supersedes: rev-b-2 — addressed",
                "Supersedes: rev-b.1 — addressed",
                "Supersedes: old-rev-b — addressed",
                "Supersedes: rev-c — disagrees with rev-b",
                "```\nSupersedes: rev-b — addressed\n```",
                "~~~text\nSupersedes: rev-b — addressed\n~~~"):
            with self.subTest(rejected=extra):
                override = post(f"**APPROVE** at {SHA} by rev-a\n\n{extra}",
                                "2026-11-25T04:40:00Z", "app")
                self.assertRefused(self.check(changes, override),
                                   "https://example.test/rc1", "rev-b")
        # Valid unfenced Supersedes lines (with —, -, :, backticks, bullet/bold) clear it.
        for extra in (
                "Supersedes: rev-b — name matches cited theorem",
                "Supersedes: rev-b - name matches cited theorem",
                "Supersedes: rev-b: name matches cited theorem",
                "Supersedes: `rev-b` — name matches cited theorem",
                "- **Supersedes:** rev-b — name matches cited theorem",
                "1. **Supersedes**: rev-b — name matches cited theorem"):
            with self.subTest(accepted=extra):
                override = post(f"**APPROVE** at {SHA} by rev-a\n\n{extra}",
                                "2026-11-25T04:40:00Z", "app")
                self.assertEqual(self.check(changes, override)[0], [])

    def test_unlabelled_request_changes_requires_supersedes_reason(self) -> None:
        changes = post(f"**REQUEST_CHANGES** at {SHA}\n\nMissing check.",
                       "2026-11-25T04:30:00Z", "https://example.test/rc-anon")
        for body in (
                f"**APPROVE** at {SHA}\n\nLooks fine.",
                f"**APPROVE** at {SHA} by rev-a\n\nLooks fine.",
                f"**APPROVE** at {SHA} by rev-a\n\nSupersedes:  .—-:",
                f"**APPROVE** at {SHA} by rev-a\n\nSupersedes: \t,\t",
                f"**APPROVE** at {SHA} by rev-a\n\n```\nSupersedes: fixed\n```"):
            with self.subTest(rejected=body):
                self.assertRefused(
                    self.check(changes, post(body, "2026-11-25T04:40:00Z")),
                    "https://example.test/rc-anon", "Supersedes: <reason>")
        cleared = post(f"**APPROVE** at {SHA} by rev-a\n\nSupersedes: check already present",
                       "2026-11-25T04:40:00Z")
        self.assertEqual(self.check(changes, cleared)[0], [])

    def test_free_text_holds_since_the_approval_are_advisories_not_refusals(self) -> None:
        before = post("Hold until #10 lands.", "2026-11-25T03:30:00Z", "before")
        malformed = post("HOLD owner=rev-b until=tomorrow reason=x", "2026-11-25T04:10:00Z",
                         "malformed")
        prose = post("The hypotheses hold for every n.", "2026-11-25T04:20:00Z", "prose")
        plural = post("Holds. None remain; the threshold holds.", "2026-11-25T04:25:00Z")
        refusals, advisories = self.check(before, approve(), malformed, prose, plural)
        self.assertEqual(refusals, [])
        self.assertEqual(advisories, ["malformed: HOLD owner=rev-b until=tomorrow reason=x",
                                      "prose: The hypotheses hold for every n."])
        # Without an approval at the head, posts since the head was committed are listed.
        self.assertEqual(self.check(post("hold this", "2026-11-25T02:00:00Z", "old"),
                                    post("hold that", "2026-11-25T03:10:00Z", "new"))[1],
                         ["new: hold that"])
        structured = post("HOLD owner=rev-b until=2026-11-25T04:10Z reason=expired",
                          "2026-11-25T04:05:00Z")
        self.assertEqual(self.check(approve(), structured), ([], []))


class RecordAuthorTests(unittest.TestCase):
    """Records and verdicts count only from accounts with write access."""

    def check(self, *posts: queue_pr.ReviewPost, reviewer: str | None = None):
        return queue_pr.review_record_check(list(posts), SHA, now=NOW, since=HEAD_TIME,
                                            reviewer=reviewer)

    def assertRefused(self, result, *fragments: str) -> None:
        self.assertTrue(any(all(f in r for f in fragments) for r in result[0]),
                        f"no refusal mentions {fragments}: {result[0]}")

    def test_an_outside_release_does_not_release_a_hold(self) -> None:
        hold = post("HOLD owner=rev-b until=2026-11-25T08:00Z reason=lower PR",
                    "2026-11-25T03:30:00Z", "hold")
        release = "HOLD-RELEASED by=rev-b reason=landed"
        self.assertRefused(self.check(hold, approve(), outside(release, "2026-11-25T04:30:00Z")),
                           "HOLD owner=rev-b")
        self.assertEqual(self.check(hold, approve(), post(release, "2026-11-25T04:30:00Z"))[0], [])

    def test_an_outside_hold_claim_or_request_for_changes_blocks_nothing(self) -> None:
        for body in ("HOLD owner=mallory until=2026-11-26T00:00Z reason=never",
                     f"CLAIM review head={SHA} by=mallory until=2026-11-25T05:30Z",
                     f"**REQUEST_CHANGES** at {SHA} by mallory\n\nNo."):
            with self.subTest(body=body.splitlines()[0]):
                self.assertEqual(self.check(approve(), outside(body, "2026-11-25T04:50:00Z")),
                                 ([], []))
                self.assertNotEqual(self.check(approve(), post(body, "2026-11-25T04:50:00Z"))[0],
                                    [])

    def test_an_outside_verdict_or_release_does_not_end_a_claim(self) -> None:
        claim = post(f"CLAIM review head={SHA} by=rev-b until=2026-11-25T05:30Z",
                     "2026-11-25T04:40:00Z", "claim")
        for body in (f"**REQUEST_CHANGES** at {SHA} by rev-b\n\nNo.",
                     f"CLAIM-RELEASED head={SHA} by=rev-b reason=done"):
            with self.subTest(body=body.splitlines()[0]):
                self.assertRefused(self.check(approve(), claim,
                                              outside(body, "2026-11-25T04:50:00Z")),
                                   "`rev-b` claims review")
        ended = post(f"CLAIM-RELEASED head={SHA} by=rev-b reason=done", "2026-11-25T04:50:00Z")
        self.assertEqual(self.check(approve(), claim, ended)[0], [])

    def test_an_outside_approval_does_not_clear_a_request_for_changes(self) -> None:
        changes = post(f"**REQUEST_CHANGES** at {SHA} by rev-b\n\nThe name overclaims.",
                       "2026-11-25T04:30:00Z", "changes")
        for body in (f"**APPROVE** at {SHA} by rev-b\n\nFixed.",
                     f"**APPROVE** at {SHA} by rev-c\n\nSupersedes: rev-b — not blocking"):
            with self.subTest(body=body.splitlines()[-1]):
                self.assertRefused(
                    self.check(approve("2026-11-25T04:00:00Z"), changes,
                               outside(body, "2026-11-25T04:40:00Z")),
                    "**REQUEST_CHANGES**", "(changes)", "not followed by a later **APPROVE**")
                self.assertEqual(self.check(changes, post(body, "2026-11-25T04:40:00Z"))[0], [])

    def test_an_approval_that_does_not_count_refuses_while_it_is_the_only_one(self) -> None:
        forged = outside(f"**APPROVE** at {SHA} by rev-a\n\nScope: whole", url="forged")
        self.assertRefused(self.check(forged), "the only **APPROVE** at aaaaaaaaaaaa",
                           "`mallory`", "forged", "write access")
        self.assertRefused(self.check(approve(sha="b" * 40), forged), "the only **APPROVE**")
        self.assertRefused(
            self.check(post(f"**APPROVE** at {SHA}", author="", writer=False)), "`no account`")
        # With an approval that counts, or with none claimed at this head, it has no say.
        self.assertEqual(self.check(approve(), forged)[0], [])
        self.assertEqual(self.check(outside(f"**APPROVE** at {'b' * 40} by rev-a"))[0], [])
        self.assertEqual(self.check(outside("Looks approved to me."))[0], [])

    def test_free_text_from_any_account_is_still_an_advisory(self) -> None:
        note = outside("Please hold this until I push the fix.\n"
                       "HOLD owner=mallory until=2026-11-26T00:00Z reason=mine",
                       "2026-11-25T04:30:00Z", "note")
        self.assertEqual(self.check(approve(), note),
                         ([], ["note: Please hold this until I push the fix."]))

    def test_ignored_records_lists_what_did_not_count(self) -> None:
        long_hold = f"HOLD owner=m until=2026-11-26T00:00Z reason={'x' * 200}"
        posts = [
            approve(),
            outside(f"**APPROVE** at {SHA} by rev-a (agent)\n\nSupersedes: rev-b — fine\n"
                    "```\nHOLD owner=example until=2026-11-26T00:00Z reason=quoted\n```",
                    url="u1"),
            outside("Thanks!\n  **HOLD-RELEASED by=maintainer reason=ok\n"
                    f"CLAIM review head={'b' * 40} by=m until=2026-11-25T05:30Z", url="u2"),
            post(long_hold, url="u3", author="", writer=False),
            outside("No records here, only a hold in prose.", url="u4"),
        ]
        self.assertEqual(queue_pr.ignored_records(posts), [
            f"u1 (`mallory`): **APPROVE** at {SHA} by rev-a (agent)",
            "u2 (`mallory`): **HOLD-RELEASED by=maintainer reason=ok",
            f"u2 (`mallory`): CLAIM review head={'b' * 40} by=m until=2026-11-25T05:30Z",
            f"u3 (`no account`): {long_hold[:97]}...",
        ])
        self.assertEqual(queue_pr.ignored_records([approve(), post("HOLD-RELEASED by=x reason=y")]),
                         [])


class ReviewRecordMainTests(unittest.TestCase):
    def run_main(self, posts, *args: str):
        out = io.StringIO()
        with patch.object(queue_pr, "fetch_pr", return_value=pr(check_run())), \
             patch.object(queue_pr, "fetch_review_posts", side_effect=posts) as read, \
             patch.object(queue_pr, "fetch_discussion") as discussion, \
             patch.object(queue_pr, "check_queue_prefix", return_value=None), \
             patch.object(queue_pr, "gh_graphql", return_value={
                 "enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}) as api, \
             patch.object(queue_pr, "utc_now", return_value=NOW), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            result = queue_pr.main(["12", SHA, *args])
        return result, out.getvalue(), read, discussion, api

    def test_instant_ready_run_reads_records_and_refuses_a_hold_without_enqueuing(self) -> None:
        hold = post("HOLD owner=rev-b until=2026-11-25T08:00Z reason=lower PR", url="hold")
        result, out, read, discussion, api = self.run_main([[approve(), hold]])
        self.assertEqual(result, 1, out)
        self.assertIn("#12 not queued: HOLD owner=rev-b", out)
        read.assert_called_once_with("cslib-community", "cslib-frontier", 12)
        discussion.assert_not_called()  # no sleep and no prefix: no discussion snapshot
        api.assert_not_called()

    def test_reviewer_exempts_its_own_claim_and_advisories_do_not_block(self) -> None:
        claim = post(f"CLAIM review head={SHA} by=rev-a until=2026-11-25T05:30Z",
                     "2026-11-25T04:50:00Z")
        note = post("Holding off on a nit; not blocking.", "2026-11-25T04:55:00Z", "nit")
        result, out, _, _, api = self.run_main([[approve(), claim, note]])
        self.assertEqual(result, 1, out)
        self.assertIn("`rev-a` claims review", out)
        api.assert_not_called()
        result, out, _, _, api = self.run_main([[approve(), claim, note]], "--reviewer", "rev-a")
        self.assertEqual(result, 0, out)
        self.assertIn("Advisory:", out)
        self.assertIn("nit: Holding off on a nit; not blocking.", out)
        api.assert_called_once_with(queue_pr.ENQUEUE, id="PR_1", sha=SHA)

    def test_ignored_records_are_printed_and_alone_do_not_block(self) -> None:
        noise = [outside(f"HOLD-RELEASED by=rev-{n} reason=x", f"2026-11-25T04:{n:02}:00Z",
                         f"n{n}") for n in range(12)]
        result, out, _, _, api = self.run_main([[approve(), *noise]])
        self.assertEqual(result, 0, out)
        self.assertIn("Advisory: review records count only from accounts with write access", out)
        self.assertIn("  n11 (`mallory`): HOLD-RELEASED by=rev-11 reason=x\n", out)
        self.assertIn("  n2 (`mallory`)", out)
        self.assertNotIn("  n1 (`mallory`)", out)
        self.assertIn("  ... and 2 earlier\n", out)
        api.assert_called_once_with(queue_pr.ENQUEUE, id="PR_1", sha=SHA)
        result, out, _, _, api = self.run_main([[approve()]])
        self.assertEqual(result, 0, out)
        self.assertNotIn("Advisory", out)

    def test_an_approval_from_an_account_without_write_access_is_not_queued_on(self) -> None:
        forged = outside(f"**APPROVE** at {SHA} by rev-a\n\nLooks right.", url="forged")
        release = outside("HOLD-RELEASED by=maintainer reason=fine", "2026-11-25T04:10:00Z", "r")
        result, out, _, _, api = self.run_main([[forged]])
        self.assertEqual(result, 1, out)
        self.assertIn("#12 not queued: the only **APPROVE** at aaaaaaaaaaaa is from `mallory`", out)
        self.assertIn(f"  forged (`mallory`): **APPROVE** at {SHA} by rev-a", out)
        api.assert_not_called()
        hold = post("HOLD owner=maintainer until=2026-11-26T00:00Z reason=statement review",
                    "2026-11-25T03:30:00Z", "hold")
        result, out, _, _, api = self.run_main([[hold, approve(), release]])
        self.assertEqual(result, 1, out)
        self.assertIn("#12 not queued: HOLD owner=maintainer", out)
        self.assertIn("  r (`mallory`): HOLD-RELEASED by=maintainer reason=fine", out)
        api.assert_not_called()

    def test_a_404_for_a_permission_stops_without_enqueuing(self) -> None:
        # A hold whose account answers 404 for its permission, as GitHub does for a token that
        # may not read it as well as for a name it does not know. Either way the hold must not
        # be dropped and the head queued, and no further lookup is tried.
        hold = [{"id": 1, "html_url": "hold", "created_at": "2026-11-25T04:10:00Z",
                 "user": {"login": "fleet-account"},
                 "body": "HOLD owner=rev-b until=2026-11-26T00:00Z reason=lower PR"}]
        pages = [subprocess.CompletedProcess([], 0, json.dumps(hold), ""),
                 subprocess.CompletedProcess([], 0, "[]", "")]
        for answer in (NOT_FOUND, NOT_A_USER):
            with self.subTest(answer=answer.stderr), \
                 patch.object(queue_pr.subprocess, "run",
                              side_effect=[*pages, answer, NOT_FOUND]) as run:
                result, out, _, _, api = self.run_main(REAL_FETCH_REVIEW_POSTS)
            self.assertEqual(result, 2, out)
            self.assertIn("queue_pr: cannot read the repository permission of `fleet-account`",
                          out)
            self.assertEqual(run.call_count, 3)
            api.assert_not_called()

    def test_unreadable_records_stop_without_enqueuing(self) -> None:
        result, out, _, _, api = self.run_main(queue_pr.GhError("HTTP 502"))
        self.assertEqual(result, 2, out)
        self.assertIn("queue_pr: HTTP 502", out)
        api.assert_not_called()

    def test_malformed_reviewer_is_rejected(self) -> None:
        for bad in ("two words", "foo[bar]", "[bot]"):
            with self.subTest(reviewer=bad), self.assertRaises(SystemExit), \
                 contextlib.redirect_stderr(io.StringIO()):
                queue_pr.main(["12", SHA, "--reviewer", bad])

    def test_reviewer_flag_accepts_bot_suffix_for_own_claim(self) -> None:
        bot_id = "cslib-frontier-auto-reviewer[bot]"
        claim = post(f"CLAIM review head={SHA} by={bot_id} until=2026-11-25T05:30Z",
                     "2026-11-25T04:50:00Z", author=bot_id)
        approval = post(f"**APPROVE** at {SHA} by {bot_id}\n\nLooks right.",
                        "2026-11-25T04:55:00Z", author=bot_id)
        # An earlier claim without a later verdict is exempted by `--reviewer ...[bot]`.
        result, out, _, _, api = self.run_main([[approve(), claim]], "--reviewer", bot_id)
        self.assertEqual(result, 0, out)
        api.assert_called_once_with(queue_pr.ENQUEUE, id="PR_1", sha=SHA)
        # And the bot's own later verdict ends its claim even without `--reviewer`.
        result, out, _, _, api = self.run_main([[claim, approval]])
        self.assertEqual(result, 0, out)
        api.assert_called_once_with(queue_pr.ENQUEUE, id="PR_1", sha=SHA)


class RecordRefusalTests(unittest.TestCase):
    OLD, OLDER = "b" * 40, "c" * 40
    AFTER = "2026-12-08T04:00:00Z"
    ANSWERS = "\n".join(f"{label}: checked `x`" for label in queue_pr.RECORD_LABELS)

    def verdict(self, sha: str, text: str, kind: str = "APPROVE", posted: str = AFTER,
                writer: bool = True):
        return queue_pr.ReviewPost(f"u-{sha[0]}", posted,
                                   f"**{kind}** at {sha} by rev-a\n\n{text}",
                                   "fleet-account" if writer else "mallory", writer)

    def check(self, *posts: queue_pr.ReviewPost) -> str | None:
        return queue_pr.record_refusal(list(posts), SHA)

    def test_a_whole_approval_needs_every_answer(self) -> None:
        self.assertIsNone(self.check(self.verdict(SHA, f"Scope: whole\n{self.ANSWERS}")))
        self.assertIn("no valid `Scope:`", self.check(self.verdict(SHA, self.ANSWERS)))
        for label in queue_pr.RECORD_LABELS:
            for value in ("", " ..."):
                with self.subTest(label=label, value=value):
                    text = self.ANSWERS.replace(f"{label}: checked `x`", f"{label}:{value}")
                    refusal = self.check(self.verdict(SHA, f"Scope: whole\n{text}"))
                    self.assertIn(f"does not answer {label} (u-a)", refusal)

    def test_markdown_labels_and_answers_below_the_label_are_read(self) -> None:
        text = "Scope: whole\n" + "\n".join(
            form.format(label) for form, label in zip(
                ("**{}:** a", "**{}**: a", "- {}: a", "1. **{}:** a", "{}:\n- a"),
                queue_pr.RECORD_LABELS))
        self.assertIsNone(self.check(self.verdict(SHA, text)))
        # Multi-line nested sub-bullets under a bulleted label and numbered lists under a plain
        # label both stay attached to their field.
        nested = (
            "Scope: whole\n"
            "- Callers: ok\n"
            "- Nearest results: ok\n"
            "- Strength: ok\n"
            "- Proofs:\n"
            "  - `Foo.bar` (70 lines): induction\n"
            "\t- `Foo.baz` (65 lines): direct\n"
            "- Removals: none\n"
        )
        self.assertIsNone(self.check(self.verdict(SHA, nested)))
        fields = queue_pr._record_fields(nested)
        self.assertIn("Foo.bar", fields["Proofs"])
        self.assertIn("Foo.baz", fields["Proofs"])

    def test_trailing_prose_headings_rules_controls_and_sibling_bullets_end_a_field(self) -> None:
        late = "2026-12-14T00:00:00Z"
        base_answers = (
            "- Scope: whole\n"
            "- Callers: ok\n"
            "- Nearest results: ok\n"
            "- Strength: ok\n"
            "- Removals: none\n"
            "- Proofs:\n"
        )
        # Blank line, ATX heading, horizontal rule, control line, or sibling bullet must not
        # populate an empty `Proofs:` field or supply a missing long-proof name.
        trailers = (
            "\nNote: I did not check foo_long_theorem yet, will follow up.\n",
            "### Notes\nDid not check foo_long_theorem yet.\n",
            "---\nNote: foo_long_theorem pending.\n",
            "* * *\nNote: foo_long_theorem pending.\n",
            "HOLD owner=rev-a until=2026-12-20T00:00Z reason=foo_long_theorem\n",
            "Supersedes: rev-b — foo_long_theorem\n",
            "- Limits: did not check foo_long_theorem yet.\n",
        )
        for trailer in trailers:
            with self.subTest(trailer=trailer.splitlines()[0] or "<blank>"):
                verdict = self.verdict(SHA, base_answers + trailer, posted=late)
                self.assertEqual(queue_pr._record_fields(verdict.body)["Proofs"], "")
                refusal = self.check(verdict)
                self.assertIsNotNone(refusal)
                self.assertIn("does not answer Proofs", refusal)

        # Even when `Proofs:` is non-empty, trailing prose after a blank line cannot satisfy the
        # missing long-proof name check.
        partial = self.verdict(
            SHA,
            base_answers.replace("- Proofs:\n", "- Proofs: checked `bar_ok`.\n\n"
                                 "Note: I did not check `foo_long_theorem` yet.\n"),
            posted=late,
        )
        problem, answers = queue_pr.read_record([partial], SHA)
        self.assertIsNone(problem)
        assert answers is not None
        rows = [{"full_name": "N.foo_long_theorem", "body_lines": 70}]
        with patch.object(queue_pr, "pr_long_proofs", return_value=rows):
            refusal = queue_pr.unnamed_proofs_refusal("o", "r", 12, SHA, answers)
        self.assertIsNotNone(refusal)
        assert refusal is not None
        self.assertIn("does not name `N.foo_long_theorem`", refusal)

        # Linear-time smoke check on `RECORD_SECTION_BREAK` against repeated rule characters.
        long_non_rule = "- " * 50_000 + "x"
        self.assertIsNone(queue_pr.RECORD_SECTION_BREAK.match(long_non_rule))

    def test_fenced_examples_and_unapproved_heads_do_not_count(self) -> None:
        fenced = self.verdict(SHA, f"```\nScope: whole\n{self.ANSWERS}\n```")
        self.assertIn("no valid `Scope:`", self.check(fenced))
        for posts in ((), (self.verdict(self.OLD, f"Scope: whole\n{self.ANSWERS}"),),
                      (self.verdict(SHA, f"Scope: whole\n{self.ANSWERS}", "REQUEST_CHANGES"),)):
            self.assertIn("no **APPROVE**", self.check(*posts))

    def test_delta_and_restack_lead_back_to_a_whole_verdict(self) -> None:
        whole = self.verdict(self.OLDER, f"Scope: whole\n{self.ANSWERS}", "REQUEST_CHANGES")
        delta = self.verdict(self.OLD, f"Scope: delta from {self.OLDER[:12]}")
        restack = self.verdict(SHA, f"Scope: restack of `{self.OLD}`")
        self.assertIsNone(self.check(whole, delta, restack))
        self.assertIn(f"no verdict at {self.OLDER[:12]}", self.check(delta, restack))
        self.assertIn("no **APPROVE**", self.check(
            whole, self.verdict(SHA, f"Scope: restack of {self.OLDER}")))
        partial = self.verdict(self.OLDER, "Scope: whole\nCallers: a")
        self.assertIn("does not answer Nearest results", self.check(partial, delta, restack))

    def test_scopes_that_refer_back_to_themselves_are_refused(self) -> None:
        self.assertIn("already visited",
                      self.check(self.verdict(SHA, f"Scope: delta from {SHA[:9]}")))
        self.assertIn("already visited", self.check(
            self.verdict(SHA, f"Scope: delta from {self.OLD}"),
            self.verdict(self.OLD, f"Scope: delta from {SHA}")))

    def test_a_record_from_an_account_without_write_access_does_not_count(self) -> None:
        whole = f"Scope: whole\n{self.ANSWERS}"
        self.assertIsNone(self.check(self.verdict(SHA, whole)))
        self.assertIn(f"no **APPROVE** at {SHA[:12]}",
                      self.check(self.verdict(SHA, whole, writer=False)))
        # Nor does one that a counted verdict's scope leads to.
        delta = self.verdict(SHA, f"Scope: delta from {self.OLD}")
        self.assertIsNone(self.check(self.verdict(self.OLD, whole), delta))
        self.assertIn(f"no verdict at {self.OLD[:12]}",
                      self.check(self.verdict(self.OLD, whole, writer=False), delta))
        before = "2026-12-06T23:59:59Z"
        self.assertIsNotNone(self.check(self.verdict(SHA, "Fine.", posted=before, writer=False)))

    def test_verdicts_before_the_rule_are_accepted(self) -> None:
        before = "2026-12-06T23:59:59Z"
        self.assertIsNone(self.check(self.verdict(SHA, "Fine.", posted=before)))
        self.assertIsNone(self.check(self.verdict(self.OLD, "Fine.", posted=before),
                                     self.verdict(SHA, f"Scope: delta from {self.OLD}")))

    def test_main_refuses_only_library_changes_after_the_rule(self) -> None:
        late = datetime.datetime(2026, 12, 8, 5, tzinfo=datetime.timezone.utc)
        bare = self.verdict(SHA, "Fine.")
        for now, library, expected in ((late, True, 1), (late, False, 0), (NOW, True, 0)):
            with self.subTest(now=now, library=library), \
                 patch.object(queue_pr, "fetch_pr", return_value=pr(check_run())), \
                 patch.object(queue_pr, "fetch_review_posts", return_value=[bare]), \
                 patch.object(queue_pr, "check_queue_prefix", return_value=None), \
                 patch.object(queue_pr, "changes_library", return_value=library), \
                 patch.object(queue_pr, "utc_now", return_value=now), \
                 patch.object(queue_pr, "gh_graphql", return_value={
                     "enqueuePullRequest": {"mergeQueueEntry": {"position": 1}}}) as api, \
                 contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(queue_pr.main(["12", SHA]), expected, out.getvalue())
                self.assertEqual(api.called, expected == 0)
                self.assertEqual("lacks a complete review record" in out.getvalue(), expected == 1)

    def test_changes_library_reads_file_names_and_fails_closed(self) -> None:
        for items, expected in (([{"filename": "policy/review.md"}], False),
                                ([{"filename": "CslibFrontier.lean"}], False),
                                ([{"filename": "CslibFrontierTests/A.lean"}], False),
                                ([{"filename": "CslibFrontier/A.lean"}], True),
                                ([{"filename": "x.md",
                                   "previous_filename": "CslibFrontier/A.lean"}], True)):
            with self.subTest(items=items), \
                 patch.object(queue_pr, "gh_rest_items", return_value=items):
                self.assertIs(REAL_CHANGES_LIBRARY("o", "r", 12), expected)
        with patch.object(queue_pr, "gh_rest_items", return_value=[{}]), \
             self.assertRaises(queue_pr.GhError):
            REAL_CHANGES_LIBRARY("o", "r", 12)


    def test_the_proofs_answers_on_the_way_name_each_long_proof(self) -> None:
        late = "2026-12-14T00:00:00Z"
        whole = self.verdict(self.OLD, f"Scope: whole\n{self.ANSWERS}", posted=late)
        delta = self.verdict(SHA, f"Scope: delta from {self.OLD}\nProofs: `Foo.b'` by induction")
        problem, answers = queue_pr.read_record([whole, delta], SHA)
        self.assertIsNone(problem)
        rows = [{"full_name": name, "body_lines": 70} for name in ("N.x", "Foo.b'", "Foo.b", "Bar.y")]
        with patch.object(queue_pr, "pr_long_proofs", return_value=rows):
            refusal = queue_pr.unnamed_proofs_refusal("o", "r", 12, SHA, answers)
        self.assertIn("does not name `Foo.b` (70 lines), `Bar.y` (70 lines); see", refusal)
        # Another verdict at the same head, outside the chain, does not supply a missing name.
        stray = self.verdict(SHA, "Scope: partly\nProofs: `Foo.b` and `Bar.y`", posted=late)
        self.assertEqual(queue_pr.read_record([whole, stray, delta], SHA), (None, answers))
        early = self.verdict(self.OLD, f"Scope: whole\n{self.ANSWERS}")
        self.assertEqual(queue_pr.read_record([early, delta], SHA), (None, None))
        with patch.object(queue_pr, "fetch_pr", return_value=pr(check_run())), \
             patch.object(queue_pr, "fetch_review_posts", return_value=[whole, delta]), \
             patch.object(queue_pr, "check_queue_prefix", return_value=None), \
             patch.object(queue_pr, "pr_long_proofs", return_value=rows), \
             patch.object(queue_pr, "utc_now", return_value=datetime.datetime(
                 2026, 12, 15, tzinfo=datetime.timezone.utc)), \
             patch.object(queue_pr, "gh_graphql") as api, \
             contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(queue_pr.main(["12", SHA]), 1)
        api.assert_not_called()
        self.assertIn("does not name `Foo.b`", out.getvalue())


    def test_names_denote_one_listed_proof(self) -> None:
        for listed, text, expected in (
                ("A.step B.C.step", "`B.C.step`", "B.C.step"),
                ("A.step B.A.step", "`B.A.step`", "B.A.step"),
                ("A.step B.A.step", "A.step, step", "A.step"),
                ("A.step B.C.step", "`step` and `C.step`.", "B.C.step"),
                ("T.loopWith", "`_root_.T.loopWith`", "T.loopWith"),
                ("N.ces N.other", "ces.{u}: by cases; another", "N.ces"),
                ("N.b N.b'", "b' by induction", "N.b'")):
            with self.subTest(listed=listed, text=text):
                self.assertEqual(queue_pr._named(set(listed.split()), text), {expected})

    def test_pr_long_proofs_reads_the_changed_modules(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + f"  {name}_step\n" * lines

        sources = {
            ("New.lean", SHA): proof("fresh", 70), ("Mod.lean", "base"): proof("grown", 61),
            ("Mod.lean", SHA): proof("grown", 72), ("Old.lean", "base"): proof("moved", 80),
            ("Ren.lean", SHA): proof("moved", 81), ("Gone.lean", "base"): proof("gone", 90)}

        def run(command: list[str], **_: object) -> subprocess.CompletedProcess:
            if "compare" in command[2]:
                return subprocess.CompletedProcess(command, 0, "base\n", "")
            path, ref = command[-1].split("/contents/CslibFrontier/")[1].split("?ref=")
            return subprocess.CompletedProcess(command, 0, sources[path, ref], "")

        items = [{"filename": f"CslibFrontier/{path}", "status": status, "changes": changes, **more}
                 for path, status, changes, more in (
                     ("New.lean", "added", 71, {}), ("Mod.lean", "modified", 11, {}),
                     ("Ren.lean", "renamed", 2, {"previous_filename": "CslibFrontier/Old.lean"}),
                     ("Same.lean", "renamed", 0, {"previous_filename": "CslibFrontier/Was.lean"}),
                     ("Gone.lean", "removed", 91, {}), ("notes.md", "added", 5, {}))]
        with patch.object(queue_pr, "gh_rest_items", return_value=items), \
             patch.object(queue_pr.subprocess, "run", side_effect=run):
            rows = queue_pr.pr_long_proofs("o", "r", 12, SHA)
            self.assertEqual([(row["full_name"], row["body_lines"]) for row in rows],
                             [("grown", 72), ("fresh", 70)])
            with patch.dict(sys.modules, {"proof_lengths": None}), \
                 self.assertRaisesRegex(queue_pr.GhError, "without `scripts/proof_lengths.py`"):
                queue_pr.pr_long_proofs("o", "r", 12, SHA)
        for item in ({}, None, {"filename": None, "status": "modified", "changes": 1},
                     {**items[0], "changes": 1, "status": "modified", "previous_filename": 3}):
            with self.subTest(item=item), self.assertRaisesRegex(queue_pr.GhError, "malformed"), \
                 patch.object(queue_pr, "gh_rest_items", return_value=[item]):
                queue_pr.pr_long_proofs("o", "r", 12, SHA)


# GitHub answers 404 to a token that may not read a permission, and for a name it does not know.
NOT_FOUND = subprocess.CompletedProcess([], 1, '{"message": "Not Found"}',
                                        "gh: Not Found (HTTP 404)")
NOT_A_USER = subprocess.CompletedProcess([], 1, '{"message": "x is not a user"}',
                                         "gh: x is not a user (HTTP 404)")


def permission(level: str) -> subprocess.CompletedProcess:
    """GitHub's answer to a permission lookup."""
    return subprocess.CompletedProcess(
        [], 0, json.dumps({"permission": level, "role_name": level, "user": {"login": "x"}}), "")


class FetchReviewPostsTests(unittest.TestCase):
    COMMENTS = [{"id": 1, "html_url": "u1", "created_at": "2026-11-25T04:10:00Z",
                 "body": "late", "user": {"login": "writer"}},
                {"id": 5, "html_url": "u5", "created_at": "2026-11-25T04:30:00Z",
                 "body": "again", "user": {"login": "writer"}},
                {"id": 6, "html_url": "u6", "created_at": "2026-11-25T04:40:00Z",
                 "body": "no account", "user": None}]
    REVIEWS = [{"id": 2, "html_url": "u2", "submitted_at": "2026-11-25T04:00:00Z",
                "state": "APPROVED", "body": "early", "user": {"login": "app[bot]"}},
               {"id": 3, "state": "PENDING", "body": "draft", "user": {"login": "drafter"}},
               {"id": 4, "html_url": "u4", "submitted_at": "2026-11-25T04:20:00Z",
                "state": "COMMENTED", "body": None, "user": {"login": "reader"}}]

    def fetch(self, *lookups: subprocess.CompletedProcess):
        pages = [json.dumps(self.COMMENTS),
                 json.dumps(self.REVIEWS[:2]) + json.dumps(self.REVIEWS[2:])]
        with patch.object(queue_pr.subprocess, "run", side_effect=[
                *(subprocess.CompletedProcess([], 0, page, "") for page in pages),
                *lookups]) as run:
            return REAL_FETCH_REVIEW_POSTS("o", "r", 12), run

    def test_comments_and_submitted_reviews_are_read_over_rest_oldest_first(self) -> None:
        posts, run = self.fetch(permission("none"), permission("read"), permission("write"))
        self.assertEqual(posts, [
            queue_pr.ReviewPost("u2", "2026-11-25T04:00:00Z", "early", "app[bot]", False),
            queue_pr.ReviewPost("u1", "2026-11-25T04:10:00Z", "late", "writer", True),
            queue_pr.ReviewPost("u4", "2026-11-25T04:20:00Z", "", "reader", False),
            queue_pr.ReviewPost("u5", "2026-11-25T04:30:00Z", "again", "writer", True),
            queue_pr.ReviewPost("u6", "2026-11-25T04:40:00Z", "no account", "", False)])
        # One lookup for each account that posted; none for a draft review or a missing account.
        self.assertEqual([c.args[0] for c in run.call_args_list], [
            ["gh", "api", "--paginate", "repos/o/r/issues/12/comments?per_page=100"],
            ["gh", "api", "--paginate", "repos/o/r/pulls/12/reviews?per_page=100"],
            ["gh", "api", "repos/o/r/collaborators/app%5Bbot%5D/permission"],
            ["gh", "api", "repos/o/r/collaborators/reader/permission"],
            ["gh", "api", "repos/o/r/collaborators/writer/permission"]])

    def test_github_bot_accounts_skip_permission_lookup_while_non_bots_fail_closed(self) -> None:
        comments = [
            {"id": 1, "html_url": "u1", "created_at": "2026-11-25T04:10:00Z", "body": "ok",
             "user": {"login": "writer", "type": "User"}},
            {"id": 2, "html_url": "u2", "created_at": "2026-11-25T04:15:00Z", "body": "bot note",
             "user": {"login": "Copilot", "type": "Bot"}},
        ]
        reviews = [
            {"id": 3, "html_url": "u3", "submitted_at": "2026-11-25T04:05:00Z",
             "state": "COMMENTED", "body": "review",
             "user": {"login": "Copilot", "type": "Bot"}},
            {"id": 4, "html_url": "u4", "submitted_at": "2026-11-25T04:20:00Z",
             "state": "COMMENTED", "body": "legacy", "user": {"login": "app[bot]"}},
        ]
        with patch.object(queue_pr.subprocess, "run", side_effect=[
                subprocess.CompletedProcess([], 0, json.dumps(comments), ""),
                subprocess.CompletedProcess([], 0, json.dumps(reviews), ""),
                permission("none"), permission("write")]) as run:
            posts = REAL_FETCH_REVIEW_POSTS("o", "r", 12)
        self.assertEqual(posts, [
            queue_pr.ReviewPost("u3", "2026-11-25T04:05:00Z", "review", "Copilot", False),
            queue_pr.ReviewPost("u1", "2026-11-25T04:10:00Z", "ok", "writer", True),
            queue_pr.ReviewPost("u2", "2026-11-25T04:15:00Z", "bot note", "Copilot", False),
            queue_pr.ReviewPost("u4", "2026-11-25T04:20:00Z", "legacy", "app[bot]", False)])
        self.assertEqual([c.args[0] for c in run.call_args_list], [
            ["gh", "api", "--paginate", "repos/o/r/issues/12/comments?per_page=100"],
            ["gh", "api", "--paginate", "repos/o/r/pulls/12/reviews?per_page=100"],
            ["gh", "api", "repos/o/r/collaborators/app%5Bbot%5D/permission"],
            ["gh", "api", "repos/o/r/collaborators/writer/permission"]])
        # Without type == "Bot", a 404 still fails closed.
        for user in ({"login": "Copilot", "type": "User"}, {"login": "Copilot"}):
            with self.subTest(user=user), patch.object(queue_pr.subprocess, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, "[]", ""),
                    subprocess.CompletedProcess([], 0, json.dumps([
                        {**reviews[0], "user": user}]), ""),
                    NOT_A_USER]), self.assertRaises(queue_pr.GhError):
                REAL_FETCH_REVIEW_POSTS("o", "r", 12)

    def test_trusted_reviewer_bot_is_repo_scoped_and_skips_permission_lookup(self) -> None:
        bot_login = "cslib-frontier-auto-reviewer[bot]"
        mixed_bot_login = "CSLib-Frontier-Auto-Reviewer[bot]"
        comments = [
            {"id": 1, "html_url": "c-bot", "created_at": "2026-11-25T04:10:00Z",
             "body": f"CLAIM review head={SHA} by={bot_login} until=2026-11-25T05:30Z",
             "user": {"login": bot_login, "type": "Bot"}},
            {"id": 2, "html_url": "c-copilot", "created_at": "2026-11-25T04:15:00Z",
             "body": f"**APPROVE** at {SHA} by Copilot",
             "user": {"login": "Copilot", "type": "Bot"}},
            {"id": 3, "html_url": "c-other", "created_at": "2026-11-25T04:20:00Z",
             "body": f"**APPROVE** at {SHA} by some-other-bot[bot]",
             "user": {"login": "some-other-bot[bot]", "type": "Bot"}},
            {"id": 4, "html_url": "c-empty-bot", "created_at": "2026-11-25T04:22:00Z",
             "body": "empty", "user": {"login": "", "type": "Bot"}},
        ]
        reviews = [
            {"id": 5, "html_url": "r-bot", "submitted_at": "2026-11-25T04:25:00Z",
             "state": "APPROVED",
             "body": f"**APPROVE** at {SHA} by {bot_login}\n\nLooks sound.",
             "user": {"login": mixed_bot_login, "type": "Bot"}},
        ]
        for owner, name, expected_trusted in (
                ("cslib-community", "cslib-frontier", True),
                ("CSLib-Community", "CSLib-Frontier", True),
                ("other-org", "other-repo", False)):
            with self.subTest(repo=f"{owner}/{name}"), patch.object(
                    queue_pr.subprocess, "run", side_effect=[
                        subprocess.CompletedProcess([], 0, json.dumps(comments), ""),
                        subprocess.CompletedProcess([], 0, json.dumps(reviews), ""),
                    ]) as run:
                posts = REAL_FETCH_REVIEW_POSTS(owner, name, 12)
            # Zero `/collaborators/.../permission` lookups for any Bot account.
            self.assertEqual([c.args[0] for c in run.call_args_list], [
                ["gh", "api", "--paginate", f"repos/{owner}/{name}/issues/12/comments?per_page=100"],
                ["gh", "api", "--paginate", f"repos/{owner}/{name}/pulls/12/reviews?per_page=100"],
            ])
            by_url = {p.url: p for p in posts}
            self.assertIs(by_url["c-bot"].writer, expected_trusted)
            self.assertIs(by_url["r-bot"].writer, expected_trusted)
            self.assertFalse(by_url["c-copilot"].writer)
            self.assertFalse(by_url["c-other"].writer)
            self.assertFalse(by_url["c-empty-bot"].writer)
            # On another repo, the bot's sole approval is refused by `review_record_check`.
            refusals, _ = queue_pr.review_record_check(
                [by_url["r-bot"]], SHA, now=NOW, since=HEAD_TIME)
            if expected_trusted:
                self.assertEqual(refusals, [])
            else:
                self.assertTrue(any("the only **APPROVE**" in r for r in refusals), refusals)
            # Untrusted bots' sole approvals are refused even on `cslib-community/cslib-frontier`.
            for url in ("c-copilot", "c-other"):
                bot_refusals, _ = queue_pr.review_record_check(
                    [by_url[url]], SHA, now=NOW, since=HEAD_TIME)
                self.assertTrue(any("the only **APPROVE**" in r for r in bot_refusals),
                                bot_refusals)
        # Without `type == "Bot"`, even an allowlisted login still calls permission and fails closed.
        for user in ({"login": bot_login, "type": "User"}, {"login": bot_login}):
            with self.subTest(user=user), patch.object(queue_pr.subprocess, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, json.dumps([
                        {**comments[0], "user": user}]), ""),
                    subprocess.CompletedProcess([], 0, "[]", ""),
                    NOT_A_USER]), self.assertRaises(queue_pr.GhError):
                REAL_FETCH_REVIEW_POSTS("cslib-community", "cslib-frontier", 12)

    def test_trusted_reviewer_bot_records_holds_claims_and_supersedes(self) -> None:
        bot_login = "cslib-frontier-auto-reviewer[bot]"
        bot_bare = "cslib-frontier-auto-reviewer"

        def fetch_on_main(comment_bodies: list[tuple[str, str, str]]) -> list[queue_pr.ReviewPost]:
            items = [
                {"id": idx, "html_url": url, "created_at": posted, "body": body,
                 "user": {"login": bot_login, "type": "Bot"}}
                for idx, (url, posted, body) in enumerate(comment_bodies, 1)
            ]
            with patch.object(queue_pr.subprocess, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, json.dumps(items), ""),
                    subprocess.CompletedProcess([], 0, "[]", ""),
            ]) as run:
                posts = REAL_FETCH_REVIEW_POSTS("cslib-community", "cslib-frontier", 12)
            self.assertEqual(run.call_count, 2)
            return posts

        # CLAIM, HOLD, REQUEST_CHANGES, APPROVE, and Supersedes work for both `[bot]` and bare IDs.
        for reviewer_id in (bot_login, bot_bare):
            with self.subTest(reviewer_id=reviewer_id):
                # Active CLAIM blocks until ended by verdict or CLAIM-RELEASED.
                claim_posts = fetch_on_main([
                    ("claim", "2026-11-25T04:50:00Z",
                     f"CLAIM review head={SHA} by={reviewer_id} until=2026-11-25T05:30Z"),
                ])
                refusals, _ = queue_pr.review_record_check(
                    [approve(), *claim_posts], SHA, now=NOW, since=HEAD_TIME)
                self.assertTrue(any(f"`{reviewer_id}` claims review" in r for r in refusals),
                                refusals)
                ended = fetch_on_main([
                    ("claim", "2026-11-25T04:50:00Z",
                     f"CLAIM review head={SHA} by={reviewer_id} until=2026-11-25T05:30Z"),
                    ("verdict", "2026-11-25T04:55:00Z",
                     f"**APPROVE** at {SHA} by {reviewer_id}\n\nVerified."),
                ])
                self.assertEqual(
                    queue_pr.review_record_check(ended, SHA, now=NOW, since=HEAD_TIME)[0], [])

                # Active HOLD blocks until released by the same owner.
                hold_posts = fetch_on_main([
                    ("hold", "2026-11-25T04:40:00Z",
                     f"HOLD owner={reviewer_id} until=2026-11-25T08:00Z reason=waiting on CI"),
                ])
                refusals, _ = queue_pr.review_record_check(
                    [approve(), *hold_posts], SHA, now=NOW, since=HEAD_TIME)
                self.assertTrue(any(f"HOLD owner={reviewer_id}" in r for r in refusals), refusals)
                released = fetch_on_main([
                    ("hold", "2026-11-25T04:40:00Z",
                     f"HOLD owner={reviewer_id} until=2026-11-25T08:00Z reason=waiting on CI"),
                    ("rel", "2026-11-25T04:50:00Z",
                     f"HOLD-RELEASED by={reviewer_id} reason=resolved"),
                ])
                self.assertEqual(
                    queue_pr.review_record_check([approve(), *released], SHA, now=NOW,
                                                 since=HEAD_TIME)[0],
                    [])

                # REQUEST_CHANGES blocks until cleared by same reviewer or Supersedes with reason.
                rc_posts = fetch_on_main([
                    ("rc", "2026-11-25T04:30:00Z",
                     f"**REQUEST_CHANGES** at `{SHA[:12]}` by `{reviewer_id}`\n\nNeeds fix."),
                ])
                refusals, _ = queue_pr.review_record_check(
                    [*rc_posts, approve("2026-11-25T04:40:00Z", by="rev-a")],
                    SHA, now=NOW, since=HEAD_TIME)
                self.assertTrue(
                    any(f"by `{reviewer_id}`" in r and f"Supersedes: {reviewer_id} — <reason>" in r
                        for r in refusals),
                    refusals)
                override = post(
                    f"**APPROVE** at {SHA} by rev-a\n\n"
                    f"Supersedes: {reviewer_id} — verified against source",
                    "2026-11-25T04:40:00Z", "override")
                self.assertEqual(
                    queue_pr.review_record_check([*rc_posts, override], SHA, now=NOW,
                                                 since=HEAD_TIME)[0],
                    [])

        # Partial token matches involving `[bot]` must not clear unrelated reviewer IDs.
        for req_id, bad_target in (
                ("bot", bot_login),
                (bot_bare, bot_login),
                (bot_login, bot_bare),
                (bot_login, f"{bot_login}2")):
            with self.subTest(req_id=req_id, bad_target=bad_target):
                rc = post(f"**REQUEST_CHANGES** at {SHA} by {req_id}\n\nFix.",
                          "2026-11-25T04:30:00Z", "rc")
                override = post(
                    f"**APPROVE** at {SHA} by rev-a\n\nSupersedes: {bad_target} — reason",
                    "2026-11-25T04:40:00Z", "override")
                refusals, _ = queue_pr.review_record_check(
                    [rc, override], SHA, now=NOW, since=HEAD_TIME)
                self.assertTrue(any(f"by `{req_id}`" in r for r in refusals), refusals)

        # Even as a trusted reviewer bot (`writer=True`), it CANNOT release maintainer holds.
        for owner in ("maintainer", "SamuelSchlesinger"):
            maint_hold = post(
                f"HOLD owner={owner} until=2026-11-26T00:00Z reason=maintainer sign-off",
                "2026-11-25T03:30:00Z", "maint-hold", author="SamuelSchlesinger")
            for by in ("maintainer", "SamuelSchlesinger"):
                with self.subTest(owner=owner, by=by):
                    bot_release = fetch_on_main([
                        ("bot-rel", "2026-11-25T04:50:00Z",
                         f"HOLD-RELEASED by={by} reason=attempted bot release"),
                    ])
                    refusals, _ = queue_pr.review_record_check(
                        [maint_hold, approve(), *bot_release], SHA, now=NOW, since=HEAD_TIME)
                    self.assertTrue(any(f"HOLD owner={owner}" in r for r in refusals), refusals)

        # Complete review record posted by the trusted bot passes `record_refusal`.
        answers = "\n".join(f"{label}: checked `x`" for label in queue_pr.RECORD_LABELS)
        bot_record = fetch_on_main([
            ("rec", "2026-12-08T04:00:00Z",
             f"**APPROVE** at {SHA} by {bot_login}\n\nScope: whole\n{answers}"),
        ])
        self.assertIsNone(queue_pr.record_refusal(bot_record, SHA))

    def test_an_unreadable_permission_is_an_error_not_a_refusal_to_count(self) -> None:
        # A 404 is no exception: it does not show that the account is gone, so its records must
        # not be dropped.
        for lookup in (
                NOT_FOUND, NOT_A_USER,
                subprocess.CompletedProcess(
                    [], 1, "", "gh: Must have push access to view collaborator permission. "
                    "(HTTP 403)"),
                subprocess.CompletedProcess([], 1, "", "gh: Bad Gateway (HTTP 502)"),
                subprocess.CompletedProcess([], 1, "HTTP 404", ""),
                subprocess.CompletedProcess([], 0, "not JSON", ""),
                subprocess.CompletedProcess([], 0, "[]", ""),
                subprocess.CompletedProcess([], 0, "{}", ""),
                subprocess.CompletedProcess([], 0, '{"permission": null}', ""),
                subprocess.CompletedProcess([], 0, '{"permission": "maintain"}', "")):
            with self.subTest(lookup=lookup), self.assertRaises(queue_pr.GhError):
                self.fetch(lookup, permission("read"), permission("write"))

    def test_write_access_is_githubs_base_role_for_the_account(self) -> None:
        for level, expected in (("admin", True), ("write", True), ("read", False),
                                ("none", False)):
            with self.subTest(level=level), patch.object(
                    queue_pr.subprocess, "run", return_value=permission(level)) as run:
                self.assertIs(queue_pr.has_write_access("o", "r", "a b/c"), expected)
                run.assert_called_once_with(
                    ["gh", "api", "repos/o/r/collaborators/a%20b%2Fc/permission"],
                    capture_output=True, text=True)
        for answer in (NOT_FOUND, NOT_A_USER):
            with self.subTest(answer=answer.stderr), patch.object(
                    queue_pr.subprocess, "run", return_value=answer) as run, \
                 self.assertRaisesRegex(queue_pr.GhError, r"\(HTTP 404\)"):
                queue_pr.has_write_access("o", "r", "x")
            run.assert_called_once()  # no second question can settle it

    def test_concatenated_pages_from_gh_paginate_are_decoded(self) -> None:
        for stdout, items in (('[{"a": 1}][{"a": 2}]', [{"a": 1}, {"a": 2}]),
                              ('[{"a": 1}]\n[]\n[{"a": 3}]\n', [{"a": 1}, {"a": 3}]),
                              ("[]", [])):
            with self.subTest(stdout=stdout), patch.object(
                    queue_pr.subprocess, "run",
                    return_value=subprocess.CompletedProcess([], 0, stdout, "")):
                self.assertEqual(queue_pr.gh_rest_items("e"), items)

    def test_errors_and_malformed_responses_raise_gh_error(self) -> None:
        for result in (subprocess.CompletedProcess([], 1, "", "unknown flag: --slurp"),
                       subprocess.CompletedProcess([], 0, "not JSON", ""),
                       subprocess.CompletedProcess([], 0, "", ""),
                       subprocess.CompletedProcess([], 0, "[][", ""),
                       subprocess.CompletedProcess([], 0, '{"message": "x"}', ""),
                       subprocess.CompletedProcess([], 0, '[]{"message": "x"}', ""),
                       subprocess.CompletedProcess([], 0, "[1]", ""),
                       subprocess.CompletedProcess([], 0, '[{"created_at": null}]', ""),
                       subprocess.CompletedProcess(
                           [], 0, '[{"created_at": "2026-11-25T04:00Z", "body": ""}]', "")):
            with self.subTest(result=result), \
                 patch.object(queue_pr.subprocess, "run", return_value=result), \
                 self.assertRaises(queue_pr.GhError):
                REAL_FETCH_REVIEW_POSTS("o", "r", 12)


class RetargetAncestorTests(unittest.TestCase):
    def compare_result(self, payload: dict | str, returncode: int = 0) -> subprocess.CompletedProcess:
        text = payload if isinstance(payload, str) else json.dumps(payload)
        return subprocess.CompletedProcess([], returncode, text, "")

    def test_retarget_after_commit_allows_head_already_containing_main(self) -> None:
        entry = {"enqueuePullRequest": {"mergeQueueEntry": {"position": 1, "state": "QUEUED"}}}
        for status in ("ahead", "identical"):
            with self.subTest(status=status):
                page = {"repository": {"pullRequest": pr(
                    check_run(), retargeted="2026-11-07T09:30:00Z")}}
                compare = self.compare_result({
                    "status": status,
                    "behind_by": 0,
                    "merge_base_commit": {"sha": BASE_SHA},
                })
                out = io.StringIO()
                with patch.object(queue_pr, "gh_graphql", side_effect=[page, entry]) as graphql, \
                     patch.object(queue_pr, "check_queue_prefix", return_value=None), \
                     patch.object(queue_pr.subprocess, "run", return_value=compare) as run, \
                     contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                    rc = queue_pr.main(["7108", SHA])
                self.assertEqual(rc, 0, out.getvalue())
                run.assert_called_once_with(
                    ["gh", "api", f"repos/{queue_pr.REPO}/compare/{BASE_SHA}...{SHA}"],
                    capture_output=True, text=True)
                self.assertEqual(graphql.call_args_list[-1],
                                 call(queue_pr.ENQUEUE, id="PR_1", sha=SHA))

    def test_retarget_after_commit_refuses_when_main_not_ancestor_or_compare_fails(self) -> None:
        cases = (
            self.compare_result({"status": "diverged", "behind_by": 2,
                                 "merge_base_commit": {"sha": "e" * 40}}),
            self.compare_result({"status": "behind", "behind_by": 1,
                                 "merge_base_commit": {"sha": SHA}}),
            self.compare_result({"status": "ahead", "behind_by": 0,
                                 "merge_base_commit": {"sha": "e" * 40}}),
            self.compare_result({"status": "ahead", "behind_by": 1,
                                 "merge_base_commit": {"sha": BASE_SHA}}),
            self.compare_result("not json"),
            self.compare_result({}, returncode=1),
        )
        for compare in cases:
            with self.subTest(compare=compare):
                page = {"repository": {"pullRequest": pr(
                    check_run(), retargeted="2026-11-07T09:30:00Z")}}
                out = io.StringIO()
                with patch.object(queue_pr, "gh_graphql", return_value=page) as graphql, \
                     patch.object(queue_pr.subprocess, "run", return_value=compare), \
                     contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                    rc = queue_pr.main(["7108", SHA])
                self.assertEqual(rc, 1, out.getvalue())
                self.assertIn("its base changed after the approved head was committed",
                              out.getvalue())
                self.assertEqual(len(graphql.call_args_list), 1)

    def test_compare_is_skipped_when_retarget_did_not_follow_commit(self) -> None:
        for candidate in (
                pr(check_run()),
                pr(check_run(), retargeted="2026-11-07T08:00:00Z"),
                pr(check_run(), retargeted="2026-11-07T09:30:00Z", baseRefName="feat/lower"),
                pr(check_run(), retargeted="2026-11-07T09:30:00Z",
                   mergeQueueEntry={"position": 1, "state": "QUEUED"})):
            with self.subTest(candidate=candidate), \
                 patch.object(queue_pr, "gh_graphql",
                              return_value={"repository": {"pullRequest": candidate}}), \
                 patch.object(queue_pr.subprocess, "run") as run:
                queue_pr.fetch_pr("cslib-community", "cslib-frontier", 12)
                run.assert_not_called()

    def test_retargeted_head_without_rollup_yet_waits_for_checks_when_main_is_ancestor(self) -> None:
        raw = pr(retargeted="2026-11-07T09:30:00Z")
        raw["commits"]["nodes"][0]["commit"]["statusCheckRollup"] = None
        compare = self.compare_result({
            "status": "ahead",
            "behind_by": 0,
            "merge_base_commit": {"sha": BASE_SHA},
        })
        with patch.object(queue_pr, "gh_graphql", return_value={"repository": {"pullRequest": raw}}), \
             patch.object(queue_pr.subprocess, "run", return_value=compare):
            fetched = queue_pr.fetch_pr("cslib-community", "cslib-frontier", 7108)
        self.assertEqual(queue_pr.assess(fetched, SHA),
                         ("pending", ["required checks are still running at the approved head"]))


class QueuePrefixTests(unittest.TestCase):
    OTHER_SHA = "c" * 40

    def test_empty_queue_skips_object_fetch_even_without_local_repo(self) -> None:
        import queue_status

        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(queue_status, "prefix", return_value=(BASE_SHA, [])) as pref, \
             patch.object(queue_status, "fetch_objects") as fetch:
            self.assertIsNone(
                queue_pr.check_queue_prefix("o", "r", 12, SHA, root=pathlib.Path(tmp)))
            pref.assert_called_once_with("o", "r", 12, SHA, graphql=queue_pr.gh_graphql)
            fetch.assert_not_called()

    def test_nonempty_queue_without_repo_or_helper_refuses_instead_of_skipping(self) -> None:
        import queue_status

        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(queue_status, "prefix", return_value=(BASE_SHA, [(10, self.OTHER_SHA)])):
            reason = queue_pr.check_queue_prefix("o", "r", 12, SHA, root=pathlib.Path(tmp))
            self.assertIsNotNone(reason)
            assert reason is not None
            self.assertIn("merge queue has entries ahead (#10)", reason)

        with patch.dict(sys.modules, {"queue_status": None}), \
             patch.object(queue_pr, "snapshot_queue_prefix",
                          return_value=(BASE_SHA, [(10, self.OTHER_SHA)])):
            reason_no_helper = queue_pr.check_queue_prefix("o", "r", 12, SHA)
            self.assertIsNotNone(reason_no_helper)
            assert reason_no_helper is not None
            self.assertIn("merge queue has entries ahead (#10)", reason_no_helper)

    def test_conflicting_queue_prefix_and_bare_git_dir_from_scratch(self) -> None:
        import queue_status

        env = {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
               "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.test",
               "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.test"}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, env):
            base_dir = pathlib.Path(tmp)
            root = base_dir / "work"
            bare = base_dir / "bare.git"
            scratch = base_dir / "scratch"
            root.mkdir()
            scratch.mkdir()

            def git(*args: str) -> str:
                return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

            def commit(path: str, content: str) -> str:
                (root / path).write_text(content)
                git("add", ".")
                git("commit", "-qm", path)
                return git("rev-parse", "HEAD")

            git("init", "-q", "-b", "main")
            base = commit("rows", "old\n")
            non_conflicting = commit("other", "first PR\n")
            git("branch", "non-conflicting")
            git("switch", "-q", "--detach", base)
            conflicting = commit("rows", "queued PR\n")
            git("branch", "conflicting")
            git("switch", "-q", "--detach", base)
            candidate = commit("rows", "candidate PR\n")
            git("branch", "candidate")
            subprocess.run(["git", "clone", "-q", "--bare", str(root), str(bare)], check=True)

            old_cwd = pathlib.Path.cwd()
            try:
                os.chdir(scratch)
                with patch.dict(os.environ, {"GIT_DIR": ".." + os.sep + "bare.git"}), \
                     patch.object(queue_status, "prefix",
                                  return_value=(base, [(10, non_conflicting)])), \
                     patch.object(queue_status, "fetch_objects"):
                    self.assertIsNone(queue_pr.check_queue_prefix("o", "r", 12, candidate))

                with patch.dict(os.environ, {"GIT_DIR": str(bare)}), \
                     patch.object(queue_status, "prefix",
                                  return_value=(base, [(10, non_conflicting), (11, conflicting)])), \
                     patch.object(queue_status, "fetch_objects"):
                    reason = queue_pr.check_queue_prefix("o", "r", 12, candidate)
                    self.assertIsNotNone(reason)
                    assert reason is not None
                    self.assertIn("'rows' first conflicts at #11", reason)
            finally:
                os.chdir(old_cwd)

            ready_pr = pr(check_run(), headRefOid=candidate)
            ready_pr["commits"]["nodes"][0]["commit"]["oid"] = candidate
            out = io.StringIO()
            with patch.object(queue_pr, "fetch_pr", return_value=ready_pr), \
                 patch.object(queue_pr, "check_queue_prefix", return_value=reason), \
                 patch.object(queue_pr, "gh_graphql") as api, \
                 contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                rc = queue_pr.main(["12", candidate])
            self.assertEqual(rc, 1, out.getvalue())
            self.assertIn("#12 not queued:", out.getvalue())
            api.assert_not_called()

    def test_hold_introduced_during_prefix_replay_stops_enqueue(self) -> None:
        import queue_status

        ready_pr = pr(check_run())
        state = {"discussion": ("before_replay",)}

        def fake_check_prefix(_root: pathlib.Path, _base: str,
                              _entries: list[tuple[int, str]], _sha: str) -> int:
            state["discussion"] = ("hold_comment_added_during_replay",)
            return 0

        out = io.StringIO()
        with patch.object(queue_pr, "fetch_pr", return_value=ready_pr), \
             patch.object(queue_pr, "fetch_discussion",
                          side_effect=lambda _id: state["discussion"]) as disc, \
             patch.object(queue_status, "prefix",
                          return_value=(BASE_SHA, [(10, self.OTHER_SHA)])), \
             patch.object(queue_status, "fetch_objects"), \
             patch.object(queue_status, "check_prefix", side_effect=fake_check_prefix), \
             patch.object(queue_pr, "replay_repository", return_value=queue_pr.ROOT), \
             patch.object(queue_pr, "gh_graphql") as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = queue_pr.main(["12", SHA])
        self.assertEqual(rc, 1, out.getvalue())
        self.assertEqual(disc.call_count, 2)
        self.assertIn("its review discussion changed while waiting", out.getvalue())
        api.assert_not_called()

    def test_changed_queue_prefix_during_replay_stops_enqueue(self) -> None:
        import queue_status

        ready_pr = pr(check_run())
        third_sha = "d" * 40
        prefixes = iter([
            (BASE_SHA, [(10, self.OTHER_SHA)]),
            (BASE_SHA, [(10, self.OTHER_SHA), (11, third_sha)]),
        ])
        out = io.StringIO()
        with patch.object(queue_pr, "fetch_pr", return_value=ready_pr), \
             patch.object(queue_pr, "fetch_discussion", return_value=("unchanged",)), \
             patch.object(queue_status, "prefix", side_effect=lambda *a, **kw: next(prefixes)), \
             patch.object(queue_status, "fetch_objects"), \
             patch.object(queue_status, "check_prefix", return_value=0), \
             patch.object(queue_pr, "replay_repository", return_value=queue_pr.ROOT), \
             patch.object(queue_pr, "gh_graphql") as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = queue_pr.main(["12", SHA])
        self.assertEqual(rc, 1, out.getvalue())
        self.assertIn("the merge queue changed during prefix replay", out.getvalue())
        api.assert_not_called()

    def test_cli_and_separately_loaded_entrypoint_catch_prefix_gh_error(self) -> None:
        import queue_status

        spec = importlib.util.spec_from_file_location("cli_queue_pr", queue_pr.__file__)
        assert spec is not None and spec.loader is not None
        cli_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cli_mod)
        self.assertIsNot(cli_mod.GhError, queue_pr.GhError)
        ready_pr = pr(check_run())
        out = io.StringIO()
        err = io.StringIO()
        with patch.object(cli_mod, "fetch_pr", return_value=ready_pr), \
             patch.object(cli_mod, "freeze_check", return_value=(None, False)), \
             patch.object(queue_status, "prefix",
                          side_effect=queue_pr.GhError("prefix API failed")), \
             patch.object(cli_mod, "gh_graphql") as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cli_mod.main(["12", SHA])
        self.assertEqual(rc, 2)
        self.assertIn("queue_pr: prefix API failed", err.getvalue())
        api.assert_not_called()

        with tempfile.TemporaryDirectory() as tmp:
            bin_dir = pathlib.Path(tmp)
            calls_log = bin_dir / "calls.log"
            pr_payload = json.dumps({"data": {"repository": {"pullRequest": ready_pr}}})
            fake_gh = bin_dir / "gh"
            fake_gh.write_text(
                f"#!{sys.executable}\n"
                "import pathlib, sys\n"
                f"log = pathlib.Path({str(calls_log)!r})\n"
                "joined = ' '.join(sys.argv[1:])\n"
                "with log.open('a', encoding='utf-8') as fh:\n"
                "    fh.write(joined + '\\n')\n"
                "if 'enqueuePullRequest' in joined:\n"
                "    sys.exit(99)\n"
                "if 'labels=queue-freeze' in joined:\n"
                "    sys.stdout.write('[]')\n"
                "    sys.exit(0)\n"
                "if 'mergeQueue { entries' in joined:\n"
                "    sys.stderr.write('HTTP 502 from GitHub\\n')\n"
                "    sys.exit(1)\n"
                f"sys.stdout.write({pr_payload!r})\n",
                encoding="utf-8",
            )
            fake_gh.chmod(fake_gh.stat().st_mode | stat.S_IXUSR)
            env = {**os.environ, "PATH": f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}"}
            proc = subprocess.run(
                [sys.executable, str(pathlib.Path(queue_pr.__file__).resolve()), "12", SHA],
                capture_output=True, text=True, env=env,
            )
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("queue_pr:", proc.stderr)
            self.assertIn("HTTP 502 from GitHub", proc.stderr)
            self.assertNotIn("enqueuePullRequest", calls_log.read_text(encoding="utf-8"))

    def test_inconsistent_queue_listing_fails_closed_without_enqueuing(self) -> None:
        import queue_status

        ready_pr = pr(check_run())
        out = io.StringIO()
        err = io.StringIO()
        with patch.object(queue_pr, "fetch_pr", return_value=ready_pr), \
             patch.object(queue_status, "prefix", side_effect=ValueError("queue changed")), \
             patch.object(queue_pr, "gh_graphql") as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = queue_pr.main(["12", SHA])
        self.assertEqual(rc, 2, err.getvalue())
        self.assertIn("merge-queue prefix check failed", err.getvalue())
        api.assert_not_called()


class HubImpactQueueTests(unittest.TestCase):
    GIT_ENV = {
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "t",
        "GIT_AUTHOR_EMAIL": "t@example.test",
        "GIT_COMMITTER_NAME": "t",
        "GIT_COMMITTER_EMAIL": "t@example.test",
    }

    def _seed_hub_repo(self, base_dir: pathlib.Path) -> tuple[pathlib.Path, dict[str, str]]:
        root = base_dir / "repo"
        (root / "CslibFrontier").mkdir(parents=True)
        (root / "CslibFrontierTests").mkdir(parents=True)

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

        def write(rel: str, text: str) -> None:
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

        def commit(msg: str) -> str:
            git("add", "-A")
            git("commit", "-qm", msg)
            return git("rev-parse", "HEAD")

        git("init", "-q", "-b", "main")
        write("CslibFrontier/Hub.lean", "module\npublic def hubVal := 0\n")
        write("CslibFrontier/Mid.lean", "module\npublic import CslibFrontier.Hub\npublic def midVal := 0\n")
        write("CslibFrontier/Leaf1.lean", "module\npublic import CslibFrontier.Mid\ndef l1 := 0\n")
        write("CslibFrontier/Leaf2.lean", "module\npublic import CslibFrontier.Mid\ndef l2 := 0\n")
        write("CslibFrontierTests/Smoke.lean", "module\nimport CslibFrontier.Leaf1\n")
        write("CslibFrontier.lean", "module\npublic import CslibFrontier.Hub\n")
        m0 = commit("m0")

        # Active queue entry #10 touches an unrelated file.
        write("README.md", "queued ahead\n")
        queued_sha = commit("queued-10")
        git("switch", "-q", "--detach", m0)

        # Candidate PR A modifies `CslibFrontier/Hub.lean` (4 transitive importers).
        write("CslibFrontier/Hub.lean", "module\npublic def hubVal := 1\n")
        hub_pr_sha = commit("hub-pr")
        git("switch", "-q", "--detach", m0)

        # Candidate PR B modifies `CslibFrontier/Mid.lean` (3 transitive importers).
        write("CslibFrontier/Mid.lean", "module\npublic import CslibFrontier.Hub\npublic def midVal := 1\n")
        mid_pr_sha = commit("mid-pr")
        git("switch", "-q", "--detach", m0)

        # Candidate PR C only adds a new module and updates root aggregate `CslibFrontier.lean`.
        write("CslibFrontier/BrandNew.lean", "module\ndef brandNew := 0\n")
        write("CslibFrontier.lean", "module\npublic import CslibFrontier.BrandNew\npublic import CslibFrontier.Hub\n")
        new_mod_sha = commit("new-mod-pr")
        git("switch", "-q", "--detach", m0)

        # Advance `main` on `Hub.lean` AFTER `leaf_pr_sha` branched from `m0` to verify 3-dot merge-base diffing.
        write("CslibFrontier/Leaf2.lean", "module\npublic import CslibFrontier.Mid\ndef l2 := 9\n")
        leaf_pr_sha = commit("leaf-pr")
        git("switch", "-q", "main")
        git("reset", "-q", "--hard", m0)
        write("CslibFrontier/Hub.lean", "module\npublic def hubVal := 42\n")
        m1 = commit("main-hub-advance")

        return root, {
            "m0": m0,
            "m1": m1,
            "queued": queued_sha,
            "hub_pr": hub_pr_sha,
            "mid_pr": mid_pr_sha,
            "new_mod": new_mod_sha,
            "leaf_pr": leaf_pr_sha,
        }

    @staticmethod
    def _run_main(root: pathlib.Path, sha: str, base_sha: str, entries: list[tuple[int, str]],
                  extra_args: list[str] = (), threshold: int = 3,
                  high: int = 4) -> tuple[int, str, int]:
        import check_hub_impact
        import queue_status

        enqueue_ok = {"enqueuePullRequest": {"mergeQueueEntry": {"position": 2, "state": "QUEUED"}}}
        candidate_pr = pr(check_run(), baseRefOid=base_sha, headRefOid=sha)
        candidate_pr["commits"]["nodes"][0]["commit"]["oid"] = sha
        out = io.StringIO()
        with patch.object(queue_pr, "ROOT", root), \
             patch.object(queue_pr, "replay_repository", return_value=root), \
             patch.object(queue_pr, "fetch_pr", return_value=candidate_pr), \
             patch.object(queue_pr, "fetch_discussion", return_value=("same",)), \
             patch.object(queue_status, "prefix", return_value=(base_sha, entries)), \
             patch.object(queue_status, "fetch_objects"), \
             patch.object(check_hub_impact, "DEFAULT_THRESHOLD", threshold), \
             patch.object(check_hub_impact, "HIGH_THRESHOLD", high), \
             patch.object(queue_pr, "gh_graphql", return_value=enqueue_ok) as api, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = queue_pr.main(["12", sha, *extra_args])
        return rc, out.getvalue(), api.call_count

    def test_hub_notice_and_hold_hubs_with_active_queue(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, self.GIT_ENV):
            root, shas = self._seed_hub_repo(pathlib.Path(tmp))

            def run_case(*args, **kwargs) -> tuple[int, str, int]:
                return self._run_main(root, *args, **kwargs)

            # 1. >= HIGH_THRESHOLD (4 >= 4): default queues and prints `Warning:`.
            rc, out, calls = run_case(shas["hub_pr"], shas["m0"], [(10, shas["queued"])])
            self.assertEqual(rc, 0, out)
            self.assertEqual(calls, 1)
            self.assertIn("#12 queued at", out)
            self.assertIn("Warning: #12 modifies high-fan-in hub module(s) (`CslibFrontier/Hub.lean` (4 transitive importers))", out)
            self.assertIn("(#10)", out)

            # 2. DEFAULT_THRESHOLD <= count < HIGH_THRESHOLD (3 in [3, 4)): prints `Note:`.
            rc, out, calls = run_case(shas["mid_pr"], shas["m0"], [(10, shas["queued"])])
            self.assertEqual(rc, 0, out)
            self.assertEqual(calls, 1)
            self.assertIn("Note: #12 modifies high-fan-in hub module(s) (`CslibFrontier/Mid.lean` (3 transitive importers))", out)

            # 3. `--hold-hubs` refuses before ENQUEUE when queue has active entries.
            rc, out, calls = run_case(shas["hub_pr"], shas["m0"], [(10, shas["queued"])], ["--hold-hubs"])
            self.assertEqual(rc, 1, out)
            self.assertEqual(calls, 0)
            self.assertIn("#12 not queued: modifies high-fan-in hub module(s)", out)
            self.assertIn("`CslibFrontier/Hub.lean` (4 transitive importers)", out)

            # 4. Empty queue allows `--hold-hubs` to enqueue cleanly without warning.
            rc, out, calls = run_case(shas["hub_pr"], shas["m0"], [], ["--hold-hubs"])
            self.assertEqual(rc, 0, out)
            self.assertEqual(calls, 1)
            self.assertNotIn("modifies high-fan-in hub", out)

            # 5. Adding a brand-new module + root aggregate `CslibFrontier.lean` triggers no hub hit.
            rc, out, calls = run_case(shas["new_mod"], shas["m0"], [(10, shas["queued"])], ["--hold-hubs"], threshold=1)
            self.assertEqual(rc, 0, out)
            self.assertEqual(calls, 1)
            self.assertNotIn("modifies high-fan-in hub", out)

            # 6. Leaf PR branched before `main` edited `Hub.lean` is not blamed for `main`'s hub edit.
            rc, out, calls = run_case(shas["leaf_pr"], shas["m1"], [(10, shas["queued"])], ["--hold-hubs"], threshold=2)
            self.assertEqual(rc, 0, out)
            self.assertEqual(calls, 1)
            self.assertNotIn("Hub.lean", out)

    def test_hub_pacing_refuses_by_queue_depth_and_the_rebuilds_it_adds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, self.GIT_ENV), \
             patch.object(queue_pr, "HUB_PACING_DEPTH", 1):
            root, shas = self._seed_hub_repo(pathlib.Path(tmp))
            # `Hub.lean` rebuilds Hub, Mid, Leaf1, Leaf2 and Smoke; #11 already rebuilds only Leaf2.
            leaf_ahead = [(10, shas["queued"]), (11, shas["leaf_pr"])]
            rc, out, calls = self._run_main(root, shas["hub_pr"], shas["m0"], leaf_ahead)
            self.assertEqual((rc, calls), (1, 0), out)
            self.assertIn("#12 not queued: modifies high-fan-in hub module(s) "
                          "(`CslibFrontier/Hub.lean` (4 transitive importers)) and it adds 4 "
                          "modules to the 1 that the 2 entries ahead already rebuild; a hub PR "
                          "waits while more than 1 entries are ahead", out)
            self.assertIn("--allow-hub", out)

            rc, out, calls = self._run_main(root, shas["hub_pr"], shas["m0"], leaf_ahead,
                                            ["--allow-hub"])
            self.assertEqual((rc, calls), (0, 1), out)
            self.assertIn("Warning: #12 modifies high-fan-in hub module(s)", out)
            self.assertIn("(#10, #11); it adds 4 modules to the 1 that the 2 entries ahead", out)

            # #11 already rebuilds Mid's cone, so the hub PR adds only Hub itself: below threshold.
            mid_ahead = [(10, shas["queued"]), (11, shas["mid_pr"])]
            rc, out, calls = self._run_main(root, shas["hub_pr"], shas["m0"], mid_ahead)
            self.assertEqual((rc, calls), (0, 1), out)
            self.assertIn("it adds 1 module to the 4 that the 2 entries ahead already rebuild", out)

            # At most `HUB_PACING_DEPTH` entries ahead: advisory only.
            rc, out, calls = self._run_main(root, shas["hub_pr"], shas["m0"], leaf_ahead[1:])
            self.assertEqual((rc, calls), (0, 1), out)
            self.assertIn("it adds 4 modules to the 1 that the 1 entries ahead", out)

    def test_bare_repo_without_checkout_skips_advisory_but_fails_closed_for_hold_hubs(self) -> None:
        import queue_status

        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, self.GIT_ENV):
            base_dir = pathlib.Path(tmp)
            root, shas = self._seed_hub_repo(base_dir)
            bare = base_dir / "bare.git"
            scratch = base_dir / "scratch"
            scratch.mkdir()
            subprocess.run(["git", "clone", "-q", "--bare", str(root), str(bare)], check=True)

            notices: list[str] = []
            with patch.dict(os.environ, {"GIT_DIR": str(bare)}), \
                 patch.object(queue_status, "prefix", return_value=(shas["m0"], [(10, shas["queued"])])), \
                 patch.object(queue_status, "fetch_objects"):
                # Explicit `root=scratch` has no `CslibFrontier/` checkout: advisory skips cleanly.
                self.assertIsNone(
                    queue_pr.check_queue_prefix(
                        "o", "r", 12, shas["hub_pr"], root=scratch, on_hub_notice=notices.append,
                    )
                )
                self.assertEqual(notices, [])
                # Hub pacing that cannot check the PR still queues it, with a note saying so.
                with patch.object(queue_pr, "HUB_PACING_DEPTH", 0):
                    for allow_hub in (False, True):
                        notices = []
                        self.assertIsNone(queue_pr.check_queue_prefix(
                            "o", "r", 12, shas["hub_pr"], root=scratch,
                            on_hub_notice=notices.append, allow_hub=allow_hub))
                        if allow_hub:
                            self.assertEqual(notices, [])
                        else:
                            self.assertEqual(len(notices), 1, notices)
                            self.assertTrue(notices[0].startswith(
                                "Note: hub pacing needs a local `CslibFrontier/` checkout"),
                                notices)
                # `--hold-hubs` fails closed when `CslibFrontier/*.lean` changed and cannot be scanned.
                refusal = queue_pr.check_queue_prefix(
                    "o", "r", 12, shas["hub_pr"], root=scratch, hold_hubs=True,
                )
                self.assertIsNotNone(refusal)
                assert refusal is not None
                self.assertIn("--hold-hubs", refusal)

                # Stale checkout missing `Hub.lean` on disk while `base` has it also fails closed.
                (scratch / "CslibFrontier").mkdir()
                stale_refusal = queue_pr.check_queue_prefix(
                    "o", "r", 12, shas["hub_pr"], root=scratch, hold_hubs=True,
                )
                self.assertIsNotNone(stale_refusal)
                assert stale_refusal is not None
                self.assertIn("missing or symlinked locally", stale_refusal)

    def test_opaque_reverse_graph_compatibility_for_pr_7768(self) -> None:
        import check_hub_impact
        import queue_status

        class FakeReverseGraph:
            pass

        sentinel = FakeReverseGraph()
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, self.GIT_ENV):
            root, shas = self._seed_hub_repo(pathlib.Path(tmp))
            seen: list[tuple[object, str]] = []

            def fake_rebuilt(graph: object, mod: str) -> set[str]:
                seen.append((graph, mod))
                return {f"CslibFrontier.Client{i}" for i in range(650)}

            notices: list[str] = []
            with patch.object(queue_status, "prefix", return_value=(shas["m0"], [(10, shas["queued"])])), \
                 patch.object(queue_status, "fetch_objects"), \
                 patch.object(check_hub_impact, "build_reverse_graph", return_value=(sentinel, 1000)), \
                 patch.object(check_hub_impact, "rebuilt_importers", side_effect=fake_rebuilt):
                rc_reason = queue_pr.check_queue_prefix(
                    "o", "r", 12, shas["hub_pr"], root=root, on_hub_notice=notices.append,
                )
            self.assertIsNone(rc_reason)
            self.assertEqual(seen, [(sentinel, "CslibFrontier.Hub")])
            self.assertEqual(len(notices), 1)
            self.assertIn("650 transitive importers", notices[0])


if __name__ == "__main__":
    unittest.main()
