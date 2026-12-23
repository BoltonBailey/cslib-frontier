#!/usr/bin/env python3
"""Unit tests for scripts/ci/stale_hygiene.py and .github/workflows/stale-hygiene.yml."""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "ci"))
import stale_hygiene  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
NOW = dt.datetime(2026, 12, 21, 12, 0, tzinfo=dt.timezone.utc)
REPO = "cslib-community/cslib-frontier"
HEAD_SHA = "a" * 40


def _iso_days_ago(days: float) -> str:
  return (NOW - dt.timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%SZ")


def _iso_hours_ago(hours: float) -> str:
  return (NOW - dt.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")


def _iso_hours_from_now(hours: float) -> str:
  return (NOW + dt.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%MZ")


def _comment(
    body: str,
    *,
    days_ago: float | None = None,
    hours_ago: float | None = None,
    login: str = "reviewer",
    typename: str = "User",
    assoc: str = "COLLABORATOR",
) -> dict:
  ts = _iso_hours_ago(hours_ago) if hours_ago is not None else _iso_days_ago(days_ago or 0.0)
  return {
      "createdAt": ts,
      "body": body,
      "url": "https://github.com/example/comment",
      "authorAssociation": assoc,
      "author": {"__typename": typename, "login": login},
  }


def _review(
    state: str,
    *,
    body: str = "",
    commit: str = HEAD_SHA,
    days_ago: float | None = None,
    hours_ago: float | None = None,
    login: str = "reviewer",
    typename: str = "User",
    assoc: str = "COLLABORATOR",
) -> dict:
  ts = _iso_hours_ago(hours_ago) if hours_ago is not None else _iso_days_ago(days_ago or 0.0)
  return {
      "submittedAt": ts,
      "state": state,
      "body": body,
      "url": "https://github.com/example/review",
      "authorAssociation": assoc,
      "commit": {"oid": commit},
      "author": {"__typename": typename, "login": login},
  }


def _make_pr(
    number: int,
    *,
    is_draft: bool = False,
    is_in_merge_queue: bool = False,
    mergeable: str = "MERGEABLE",
    head_sha: str = HEAD_SHA,
    created_days_ago: float = 20.0,
    updated_days_ago: float = 10.0,
    committed_days_ago: float | None = None,
    author: str = "alice",
    author_assoc: str = "CONTRIBUTOR",
    body: str = "",
    title: str = "feat: sample",
    labels: list[str] | None = None,
    labels_truncated: bool = False,
    comments: list[dict] | None = None,
    comments_truncated: bool = False,
    reviews: list[dict] | None = None,
    reviews_truncated: bool = False,
    timeline_nodes: list[dict] | None = None,
    closing_issues: list[dict] | None = None,
    closing_issues_truncated: bool = False,
) -> dict:
  commit_age = created_days_ago if committed_days_ago is None else committed_days_ago
  return {
      "id": f"PR_node_{number}",
      "number": number,
      "title": title,
      "body": body,
      "url": f"https://github.com/{REPO}/pull/{number}",
      "isDraft": is_draft,
      "isInMergeQueue": is_in_merge_queue,
      "mergeable": mergeable,
      "headRefOid": head_sha,
      "createdAt": _iso_days_ago(created_days_ago),
      "updatedAt": _iso_days_ago(updated_days_ago),
      "authorAssociation": author_assoc,
      "author": {"__typename": "User", "login": author},
      "labels": {
          "pageInfo": {"hasNextPage": labels_truncated},
          "nodes": [{"name": lbl} for lbl in (labels or [])],
      },
      "commits": {
          "nodes": [{"commit": {"committedDate": _iso_days_ago(commit_age)}}],
      },
      "comments": {
          "pageInfo": {"hasPreviousPage": comments_truncated},
          "nodes": list(comments or []),
      },
      "reviews": {
          "pageInfo": {"hasPreviousPage": reviews_truncated},
          "nodes": list(reviews or []),
      },
      "timelineItems": {
          "pageInfo": {"hasPreviousPage": False},
          "nodes": list(timeline_nodes or []),
      },
      "closingIssuesReferences": {
          "pageInfo": {"hasNextPage": closing_issues_truncated},
          "nodes": list(closing_issues or []),
      },
  }


def _make_issue(
    number: int,
    *,
    created_days_ago: float = 30.0,
    updated_days_ago: float = 16.0,
    edited_days_ago: float | None = None,
    author: str = "alice",
    labels: list[str] | None = None,
    labels_truncated: bool = False,
    comments: list[dict] | None = None,
    comments_truncated: bool = False,
    pr_refs: list[dict] | None = None,
    timeline_truncated: bool = False,
) -> dict:
  return {
      "closedByPullRequestsReferences": {"totalCount": 0},
      "number": number,
      "createdAt": _iso_days_ago(created_days_ago),
      "updatedAt": _iso_days_ago(updated_days_ago),
      "lastEditedAt": _iso_days_ago(edited_days_ago) if edited_days_ago is not None else None,
      "url": f"https://github.com/{REPO}/issues/{number}",
      "author": {"__typename": "User", "login": author},
      "labels": {
          "pageInfo": {"hasNextPage": labels_truncated},
          "nodes": [{"name": lbl} for lbl in (labels or [])],
      },
      "comments": {
          "pageInfo": {"hasPreviousPage": comments_truncated},
          "nodes": list(comments or []),
      },
      "timelineItems": {
          "pageInfo": {"hasPreviousPage": timeline_truncated},
          "nodes": list(pr_refs or []),
      },
  }


def _pr_ref(
    number: int,
    *,
    state: str = "MERGED",
    merged: bool = True,
    merged_days_ago: float | None = 20.0,
    event_days_ago: float = 22.0,
    repo: str = REPO,
) -> dict:
  return {
      "createdAt": _iso_days_ago(event_days_ago),
      "source": {
          "__typename": "PullRequest",
          "number": number,
          "state": state,
          "merged": merged,
          "mergedAt": _iso_days_ago(merged_days_ago) if merged_days_ago is not None else None,
          "updatedAt": _iso_days_ago(event_days_ago),
          "repository": {"nameWithOwner": repo},
      },
  }


class TestStaleHygiene(unittest.TestCase):
  def test_collect_doc_referenced_issues_protects_roadmap_and_repo_qualified_refs(self) -> None:
    with tempfile.TemporaryDirectory() as td:
      root = Path(td)
      # Governance / roadmap / policy / results docs MUST be permanently protected.
      (root / "AGENTS.md").write_text("Governance #101 and cslib-community/cslib-frontier#102.\n", encoding="utf-8")
      (root / "CONTRIBUTING.md").write_text("See #103.\n", encoding="utf-8")
      (root / "README.md").write_text("See cslib-community/cslib-frontier#104 and other/repo#88888.\n", encoding="utf-8")
      (root / "policy").mkdir()
      (root / "policy/review.md").write_text("See #13224 and prefix-cslib-community/cslib-frontier#777.\n", encoding="utf-8")
      (root / "results").mkdir()
      (root / "results/README.md").write_text(
          "See [Handbook](https://github.com/cslib-community/cslib-frontier/issues/9974) "
          "and external https://github.com/other/repo/issues/77777 and #4711.\n",
          encoding="utf-8",
      )
      (root / "ROADMAP.md").write_text("Direction #897 and #1212.\n", encoding="utf-8")
      (root / "roadmap").mkdir()
      (root / "roadmap/cryptography.md").write_text("Direction #2767 and #5770.\n", encoding="utf-8")

      refs = stale_hygiene.collect_doc_referenced_issues(root, repo=REPO)
      self.assertEqual(refs, {101, 102, 103, 104, 897, 1212, 2767, 4711, 5770, 9974, 13224})
      for excluded in (77777, 88888, 777):
        self.assertNotIn(excluded, refs)

  def test_parse_iso_rejects_naive_timestamps(self) -> None:
    self.assertIsNotNone(stale_hygiene.parse_iso("2026-12-21T12:00:00Z"))
    self.assertIsNone(stale_hygiene.parse_iso("2026-12-21T12:00:00"))
    self.assertIsNone(stale_hygiene.parse_iso("not-a-date"))

  def test_non_draft_prs_convert_to_draft_never_close_directly(self) -> None:
    prs = [
        None,  # Null GraphQL node skipped safely
        # Eligible: 48h+ unanswered REQUEST_CHANGES from collaborator -> convert to draft
        _make_pr(
            101,
            created_days_ago=5,
            updated_days_ago=3,
            committed_days_ago=5,
            reviews=[_review("CHANGES_REQUESTED", hours_ago=60)],
        ),
        # Eligible: 14d+ conflicting non-draft PR without code/author activity -> convert to draft (NEVER close!)
        _make_pr(
            102,
            mergeable="CONFLICTING",
            created_days_ago=20,
            updated_days_ago=16,
            committed_days_ago=16,
        ),
        # Protected: REQUEST_CHANGES from Bot (not a write-access human collaborator)
        _make_pr(
            103,
            created_days_ago=5,
            updated_days_ago=3,
            committed_days_ago=5,
            reviews=[
                _review("CHANGES_REQUESTED", hours_ago=60, login="auto-bot", typename="Bot", assoc="NONE")
            ],
        ),
        # Protected: REQUEST_CHANGES answered by HEAD_REF_FORCE_PUSHED_EVENT (even with old committedDate!)
        _make_pr(
            104,
            created_days_ago=20,
            updated_days_ago=1,
            committed_days_ago=20,
            reviews=[_review("CHANGES_REQUESTED", hours_ago=72)],
            timeline_nodes=[
                {
                    "__typename": "HeadRefForcePushedEvent",
                    "createdAt": _iso_hours_ago(24),
                    "actor": {"__typename": "User", "login": "alice"},
                }
            ],
        ),
        # Protected: conflicting non-draft PR with recent force-push (old committedDate)
        _make_pr(
            105,
            mergeable="CONFLICTING",
            created_days_ago=20,
            updated_days_ago=4,
            committed_days_ago=20,
            timeline_nodes=[
                {
                    "__typename": "HeadRefForcePushedEvent",
                    "createdAt": _iso_days_ago(4),
                    "actor": {"__typename": "User", "login": "alice"},
                }
            ],
        ),
        # Protected: fresh conflicting PR created 4d ago from old cherry-picked commit (20d ago)
        _make_pr(
            106,
            mergeable="CONFLICTING",
            created_days_ago=4,
            updated_days_ago=4,
            committed_days_ago=20,
        ),
        # Protected: REQUEST_CHANGES answered by author reply comment
        _make_pr(
            107,
            created_days_ago=10,
            updated_days_ago=1,
            committed_days_ago=10,
            reviews=[_review("CHANGES_REQUESTED", hours_ago=72)],
            comments=[_comment("Working on a fix now.", hours_ago=24, login="alice", assoc="CONTRIBUTOR")],
        ),
        # Protected: conflicting non-draft PR with recent human discussion (<3d)
        _make_pr(
            108,
            mergeable="CONFLICTING",
            created_days_ago=20,
            updated_days_ago=1,
            committed_days_ago=18,
            comments=[_comment("Reviewing conflict resolution plan.", days_ago=1, login="bob")],
        ),
        # Protected: in merge queue / protected label / truncated labels or comments
        _make_pr(109, is_in_merge_queue=True, mergeable="CONFLICTING", created_days_ago=20, committed_days_ago=20),
        _make_pr(110, mergeable="CONFLICTING", labels=["keep-open"], created_days_ago=20, committed_days_ago=20),
        _make_pr(111, mergeable="CONFLICTING", labels_truncated=True, created_days_ago=20, committed_days_ago=20),
        _make_pr(112, mergeable="CONFLICTING", comments_truncated=True, created_days_ago=20, committed_days_ago=20),
        _make_pr(113, mergeable="CONFLICTING", reviews_truncated=True, created_days_ago=20, committed_days_ago=20),
    ]
    sel = stale_hygiene.select_stale_prs(prs, NOW, repo=REPO)
    self.assertEqual(
        [(r["number"], r["action"], r["reason"]) for r in sel],
        [
            (102, "pr_convert_to_draft", "stale_conflicting_pr"),
            (101, "pr_convert_to_draft", "unanswered_request_changes"),
        ],
    )
    for rec in sel:
      self.assertNotEqual(rec["action"], "pr_close_draft")
      self.assertIn(stale_hygiene.PR_TO_DRAFT_MARKER, rec["comment"])

  def test_pr_honors_released_active_claim_hold_and_takeover(self) -> None:
    prs = [
        # Protected: author-posted RELEASED on non-draft PR with 60h unanswered REQUEST_CHANGES
        _make_pr(
            201,
            created_days_ago=10,
            committed_days_ago=10,
            comments=[_comment("RELEASED by=w-1 reason=stopping", days_ago=4, login="alice", assoc="CONTRIBUTOR")],
            reviews=[_review("CHANGES_REQUESTED", hours_ago=60)],
        ),
        # Protected: author-posted RELEASED on 20d draft PR with 10d-old check-in notice
        _make_pr(
            202,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            comments=[
                _comment("RELEASED by=w-2 reason=handing off", days_ago=15, login="alice", assoc="CONTRIBUTOR"),
                _comment(f"Check-in\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=10, login="github-actions", typename="Bot", assoc="NONE"),
            ],
        ),
        # Protected: RELEASED with unverified outsider TAKEOVER (still released!)
        _make_pr(
            203,
            created_days_ago=10,
            committed_days_ago=10,
            comments=[
                _comment("RELEASED by=w-3 reason=stopping", days_ago=5, login="alice", assoc="CONTRIBUTOR"),
                _comment("TAKEOVER by=outsider", days_ago=4, login="outsider", assoc="NONE"),
            ],
            reviews=[_review("CHANGES_REQUESTED", hours_ago=60)],
        ),
        # Protected: active review CLAIM (not yet expired)
        _make_pr(
            204,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            comments=[
                _comment(
                    f"CLAIM review head={HEAD_SHA} by=rev-1 until={_iso_hours_from_now(0.5)}",
                    hours_ago=0.1,
                    login="reviewer",
                    assoc="COLLABORATOR",
                )
            ],
        ),
        # Protected: active HOLD (not yet expired)
        _make_pr(
            205,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            comments=[
                _comment(
                    f"HOLD owner=coord-1 until={_iso_hours_from_now(1.0)} reason=waiting",
                    hours_ago=0.2,
                    login="coord",
                    assoc="COLLABORATOR",
                )
            ],
        ),
        # Protected: RELEASED closed by a recent authorized collaborator TAKEOVER (resets clock!)
        _make_pr(
            206,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            comments=[
                _comment("RELEASED by=w-6 reason=stopping", days_ago=12, login="alice", assoc="CONTRIBUTOR"),
                _comment("TAKEOVER by=coord-6", days_ago=2, login="coord", assoc="COLLABORATOR"),
            ],
        ),
        # Eligible: forged RELEASED from unrelated user does NOT block 48h REQUEST_CHANGES
        _make_pr(
            207,
            created_days_ago=10,
            committed_days_ago=10,
            comments=[_comment("RELEASED by=fake reason=forged", days_ago=4, login="stranger", assoc="NONE")],
            reviews=[_review("CHANGES_REQUESTED", hours_ago=60)],
        ),
    ]
    sel = stale_hygiene.select_stale_prs(prs, NOW, repo=REPO)
    self.assertEqual([(r["number"], r["action"]) for r in sel], [(207, "pr_convert_to_draft")])

  def test_draft_pr_two_step_warn_then_close_and_milestone_protection(self) -> None:
    issues = [
        # Active recent milestone issue (updated 3d ago) cross-referencing PR #305
        _make_issue(901, created_days_ago=20, updated_days_ago=3, pr_refs=[_pr_ref(305, state="OPEN", merged=False, merged_days_ago=None, event_days_ago=18)]),
        # Active recent milestone issue (updated 4d ago) referenced in PR #306 body
        _make_issue(902, created_days_ago=20, updated_days_ago=4),
        # Old dormant issue (updated 25d ago) cross-referencing PR #307 (does NOT block closing dead draft)
        _make_issue(903, created_days_ago=30, updated_days_ago=25, pr_refs=[_pr_ref(307, state="OPEN", merged=False, merged_days_ago=None, event_days_ago=25)]),
    ]
    prs = [
        # Idle 20d draft with NO prior check-in notice -> WARN first, NEVER close on first warning!
        _make_pr(301, is_draft=True, created_days_ago=20, committed_days_ago=20),
        # Idle 10d draft already warned 2d ago -> skip (no duplicate notice, wait 7d grace)
        _make_pr(
            302,
            is_draft=True,
            created_days_ago=10,
            committed_days_ago=10,
            labels=["stale"],
            comments=[_comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=2, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft warned 8d ago with stale-hygiene marker, no active milestone issue -> CLOSE
        _make_pr(
            303,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            labels=["stale"],
            comments=[_comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft warned 8d ago with stale_notices.py marker -> CLOSE (reuses marker!)
        _make_pr(
            304,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[_comment("Notice\n\n<!-- stale-notice:drafts -->", days_ago=8, login="coord", assoc="COLLABORATOR")],
        ),
        # Idle 16d draft warned 8d ago BUT linked to active recent milestone issue #901 -> PROTECTED
        _make_pr(
            305,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            labels=["stale"],
            comments=[_comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft warned 8d ago BUT body mentions active milestone issue #902 -> PROTECTED
        _make_pr(
            306,
            is_draft=True,
            body="Progress toward #902",
            created_days_ago=16,
            committed_days_ago=16,
            labels=["stale"],
            comments=[_comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft warned 8d ago linked only to dormant issue #903 (25d old) -> CLOSE
        _make_pr(
            307,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            labels=["stale"],
            comments=[_comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft with ONLY a `to-draft` comment 8d ago -> WARN (do NOT treat to-draft as draft-warn!)
        _make_pr(
            308,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[_comment(f"Converted\n\n{stale_hygiene.PR_TO_DRAFT_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Idle 16d draft converted to draft 6h ago -> 24h cooldown skips immediate draft-warn
        _make_pr(
            309,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[_comment(f"Converted\n\n{stale_hygiene.PR_TO_DRAFT_MARKER}", hours_ago=6, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Previously stale draft where author replied 2d ago -> UNMARK stale
        _make_pr(
            310,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            labels=["stale"],
            comments=[
                _comment(f"Notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}", days_ago=8, login="github-actions", typename="Bot", assoc="NONE"),
                _comment("Resuming this week.", days_ago=2, login="alice", assoc="CONTRIBUTOR"),
            ],
        ),
    ]
    sel = stale_hygiene.select_stale_prs(prs, NOW, repo=REPO, issues=issues)
    self.assertEqual(
        [(r["number"], r["action"]) for r in sel],
        [
            (310, "pr_unmark_stale"),
            (301, "pr_warn_draft"),
            (303, "pr_close_draft"),
            (304, "pr_close_draft"),
            (307, "pr_close_draft"),
            (308, "pr_warn_draft"),
        ],
    )

  def test_issues_with_and_without_merges_require_a_check_in(self) -> None:
    issues = [
        None,
        # Protected: permanent governance/policy/results doc ref
        _make_issue(401, created_days_ago=40, updated_days_ago=40),
        # Protected: keep-open label
        _make_issue(402, created_days_ago=40, updated_days_ago=40, labels=["keep-open"]),
        # Protected: github-actions bot canary
        _make_issue(403, created_days_ago=40, updated_days_ago=40, author="github-actions"),
        # Protected: truncated timelineItems fail-safe
        _make_issue(404, created_days_ago=40, updated_days_ago=40, timeline_truncated=True, pr_refs=[_pr_ref(500)]),
        # Protected: open PR in target repo (always deferred even if PR closes in same run!)
        _make_issue(
            405,
            created_days_ago=40,
            updated_days_ago=40,
            pr_refs=[_pr_ref(303, state="OPEN", merged=False, merged_days_ago=None, event_days_ago=40)],
        ),
        # Protected: fork merged PR must NOT trigger completed close (16d dormant -> warn only!)
        _make_issue(
            406,
            created_days_ago=20,
            updated_days_ago=16,
            pr_refs=[_pr_ref(12, state="MERGED", merged=True, merged_days_ago=16, repo="someone/fork")],
        ),
        # Eligible: target-repo merged PR quiet 16d -> check in and name the merged PRs
        _make_issue(
            407,
            created_days_ago=30,
            updated_days_ago=16,
            pr_refs=[_pr_ref(501, merged_days_ago=16), _pr_ref(502, merged_days_ago=18)],
        ),
        # Protected: target-repo merged PR merged only 5d ago (even if issue updatedAt is 30d old!)
        _make_issue(
            408,
            created_days_ago=35,
            updated_days_ago=30,
            pr_refs=[_pr_ref(503, merged_days_ago=5, event_days_ago=30)],
        ),
        # Dormant 10d -> skip (<14d)
        _make_issue(409, created_days_ago=10, updated_days_ago=10),
        # Dormant 30d issue with NO prior warning -> WARN first!
        _make_issue(410, created_days_ago=30, updated_days_ago=30),
        # Dormant warned 4d ago (updatedAt bumped by warning within 120s grace) -> wait 7d grace
        _make_issue(
            411,
            created_days_ago=20,
            updated_days_ago=4.0,
            labels=["stale"],
            comments=[_comment(f"Warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}", days_ago=4.0, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Dormant 25d, warned 8d ago (updatedAt == warning timestamp), no reply since -> CLOSE not_planned!
        _make_issue(
            412,
            created_days_ago=25,
            updated_days_ago=8.0,
            labels=["stale"],
            comments=[_comment(f"Warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}", days_ago=8.0, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Dormant warned 8d ago, human replied 2d ago -> UNMARK stale (reset clock, do NOT close!)
        _make_issue(
            413,
            created_days_ago=25,
            updated_days_ago=2.0,
            labels=["stale"],
            comments=[
                _comment(f"Warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}", days_ago=8.0, login="github-actions", typename="Bot", assoc="NONE"),
                _comment("Still active, keeping open.", days_ago=2.0, login="alice", assoc="CONTRIBUTOR"),
            ],
        ),
        # Dormant warned 8d ago, issue body edited 2d ago -> UNMARK stale (reset clock!)
        _make_issue(
            414,
            created_days_ago=25,
            updated_days_ago=2.0,
            edited_days_ago=2.0,
            labels=["stale"],
            comments=[_comment(f"Warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}", days_ago=8.0, login="github-actions", typename="Bot", assoc="NONE")],
        ),
        # Dormant warned 25d ago, human replied 15d ago, idle 15d since reply -> fresh WARN (not close!)
        _make_issue(
            415,
            created_days_ago=45,
            updated_days_ago=15.0,
            comments=[
                _comment(f"Warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}", days_ago=25.0, login="github-actions", typename="Bot", assoc="NONE"),
                _comment("Will look soon.", days_ago=15.0, login="alice", assoc="CONTRIBUTOR"),
            ],
        ),
    ]
    sel = stale_hygiene.select_stale_issues(issues, NOW, doc_refs={401}, repo=REPO)
    by_num = {r["number"]: r for r in sel}
    self.assertEqual(
        [(r["number"], r["action"], r.get("state_reason")) for r in sel],
        [
            (413, "issue_unmark_stale", None),
            (414, "issue_unmark_stale", None),
            (410, "issue_warn_dormant", None),
            (412, "issue_close_dormant", "not_planned"),
            (406, "issue_warn_dormant", None),
            (407, "issue_warn_dormant", None),
            (415, "issue_warn_dormant", None),
        ],
    )
    self.assertIn("#501, #502", by_num[407]["comment"])
    self.assertIn(stale_hygiene.ISSUE_WARN_MARKER, by_num[407]["comment"])
    self.assertIn(stale_hygiene.ISSUE_WARN_MARKER, by_num[410]["comment"])
    self.assertIn("reopen", by_num[410]["comment"])
    self.assertIn("reopen", by_num[412]["comment"])
    self.assertNotIn("ROADMAP.md", by_num[410]["comment"])
    self.assertNotIn("ROADMAP.md", by_num[412]["comment"])

  def test_forged_markers_from_untrusted_accounts_are_ignored_on_prs_and_issues(self) -> None:
    prs = [
        # Forged draft-warn marker from non-collaborator 8d ago -> MUST warn, NEVER close prematurely!
        _make_pr(
            701,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[
                _comment(
                    f"Forged notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    days_ago=8,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Forged stale-notice:drafts marker from non-collaborator 8d ago -> MUST warn, NEVER close!
        _make_pr(
            702,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[
                _comment(
                    "Forged notice\n\n<!-- stale-notice:drafts -->",
                    days_ago=8,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Forged marker posted 2h ago by non-collaborator -> MUST NOT trigger 24h cooldown to suppress real warning!
        _make_pr(
            703,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[
                _comment(
                    f"Spam\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    hours_ago=2,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Forged marker from unrelated third-party Bot -> MUST warn, NEVER close!
        _make_pr(
            704,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[
                _comment(
                    f"Third-party bot\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    days_ago=8,
                    login="other-bot",
                    typename="Bot",
                    assoc="NONE",
                )
            ],
        ),
        # Untrusted author comment containing marker 2d ago -> counted as normal author activity (NOT excluded!)
        _make_pr(
            705,
            is_draft=True,
            created_days_ago=20,
            committed_days_ago=20,
            comments=[
                _comment(
                    f"Still working on this\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    days_ago=2,
                    login="alice",
                    typename="User",
                    assoc="CONTRIBUTOR",
                )
            ],
        ),
        # Untrusted non-collaborator comment with marker on conflicting non-draft PR 1d ago -> counted as human activity!
        _make_pr(
            706,
            mergeable="CONFLICTING",
            created_days_ago=20,
            updated_days_ago=1,
            committed_days_ago=18,
            comments=[
                _comment(
                    f"Looking at conflicts\n\n{stale_hygiene.PR_TO_DRAFT_MARKER}",
                    days_ago=1,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Non-Bot User typename claiming github-actions login -> rejected (MUST warn, NEVER close!)
        _make_pr(
            707,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            comments=[
                _comment(
                    f"Spoofed\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    days_ago=8,
                    login="github-actions",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Legitimate workflow bot login `github-actions[bot]` (Bot) -> honored -> CLOSE
        _make_pr(
            708,
            is_draft=True,
            created_days_ago=16,
            committed_days_ago=16,
            labels=["stale"],
            comments=[
                _comment(
                    f"Real notice\n\n{stale_hygiene.PR_DRAFT_WARN_MARKER}",
                    days_ago=8,
                    login="github-actions[bot]",
                    typename="Bot",
                    assoc="NONE",
                )
            ],
        ),
    ]
    pr_sel = stale_hygiene.select_stale_prs(prs, NOW, repo=REPO)
    self.assertEqual(
        [(r["number"], r["action"]) for r in pr_sel],
        [
            (701, "pr_warn_draft"),
            (702, "pr_warn_draft"),
            (703, "pr_warn_draft"),
            (704, "pr_warn_draft"),
            (707, "pr_warn_draft"),
            (708, "pr_close_draft"),
        ],
    )

    issues = [
        # Forged issue-warn from non-collaborator 22d ago on 35d issue -> MUST warn first, NEVER close prematurely!
        _make_issue(
            801,
            created_days_ago=35,
            updated_days_ago=22.0,
            comments=[
                _comment(
                    f"Forged\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=22.0,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Forged issue-warn from non-collaborator 8d ago on 25d issue -> normal activity 8d ago (<14d), NOT excluded & NOT closed!
        _make_issue(
            802,
            created_days_ago=25,
            updated_days_ago=8.0,
            comments=[
                _comment(
                    f"Forged\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=8.0,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                )
            ],
        ),
        # Real workflow-bot warn 8d ago, then non-collaborator posts comment with forged marker 2d ago -> normal activity -> UNMARK stale!
        _make_issue(
            803,
            created_days_ago=30,
            updated_days_ago=2.0,
            labels=["stale"],
            comments=[
                _comment(
                    f"Real warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=8.0,
                    login="github-actions",
                    typename="Bot",
                    assoc="NONE",
                ),
                _comment(
                    f"Reply quoting marker\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=2.0,
                    login="random-user",
                    typename="User",
                    assoc="NONE",
                ),
            ],
        ),
        # Forged issue-warn from unrelated third-party Bot 22d ago -> MUST warn, NEVER close!
        _make_issue(
            804,
            created_days_ago=35,
            updated_days_ago=22.0,
            comments=[
                _comment(
                    f"Third-party bot\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=22.0,
                    login="other-bot",
                    typename="Bot",
                    assoc="NONE",
                )
            ],
        ),
        # Legitimate write-access collaborator warn 8d ago on 25d issue -> honored -> CLOSE not_planned!
        _make_issue(
            805,
            created_days_ago=25,
            updated_days_ago=8.0,
            labels=["stale"],
            comments=[
                _comment(
                    f"Real warn\n\n{stale_hygiene.ISSUE_WARN_MARKER}",
                    days_ago=8.0,
                    login="coord",
                    typename="User",
                    assoc="COLLABORATOR",
                )
            ],
        ),
    ]
    issue_sel = stale_hygiene.select_stale_issues(issues, NOW, doc_refs=set(), repo=REPO)
    self.assertEqual(
        [(r["number"], r["action"], r.get("state_reason")) for r in issue_sel],
        [
            (803, "issue_unmark_stale", None),
            (805, "issue_close_dormant", "not_planned"),
            (801, "issue_warn_dormant", None),
            (804, "issue_warn_dormant", None),
        ],
    )

  def test_full_week_for_anyone_to_answer_after_a_partial_merge(self) -> None:
    issue = _make_issue(77, created_days_ago=45, updated_days_ago=30, pr_refs=[_pr_ref(501, merged_days_ago=26)])
    issue["assignees"] = {"nodes": [{"login": "alice"}, {"login": "bob"}]}

    def select(now=NOW):
      return stale_hygiene.select_stale_issues([issue], now, doc_refs=set())

    [notice] = select()
    self.assertEqual(notice["action"], "issue_warn_dormant")
    self.assertEqual(notice["comment"].count("@alice"), 1)
    self.assertIn("@bob", notice["comment"])
    self.assertIn("7 days", notice["comment"])
    self.assertIn("still interested", notice["comment"])
    issue["comments"]["nodes"] = [_comment(notice["comment"], days_ago=7)]
    issue["updatedAt"] = _iso_days_ago(7)
    issue["labels"]["nodes"] = [{"name": "stale"}]
    self.assertEqual(select(NOW - dt.timedelta(seconds=1)), [])
    [close] = select()
    self.assertEqual(close["state_reason"], "not_planned")
    issue["comments"]["nodes"].append(
        _comment("still interested", days_ago=7, login="someone", assoc="NONE")
    )
    # GitHub timestamps can tie to the second. Even a simultaneous reply counts.
    self.assertEqual(select()[0]["action"], "issue_unmark_stale")
    issue["comments"]["nodes"].pop()
    issue["timelineItems"]["nodes"].append(_pr_ref(502, merged_days_ago=2))
    self.assertEqual(select()[0]["action"], "issue_unmark_stale")
    with self.assertRaises(ValueError):
      stale_hygiene.select_stale_issues([issue], NOW, doc_refs=set(), dormant_issue_grace_days=6)

  def test_open_closing_link_without_cross_reference_protects_issue(self) -> None:
    issue = _make_issue(77, updated_days_ago=8,
                        comments=[_comment(stale_hygiene.ISSUE_WARN_MARKER, days_ago=8)])
    self.assertIn("closedByPullRequestsReferences(first: 1, includeClosedPrs: false)",
                  stale_hygiene.ISSUE_QUERY)
    for links in ({"totalCount": 1}, None):
      issue["closedByPullRequestsReferences"] = links
      self.assertEqual(stale_hygiene.select_stale_issues([issue], NOW, doc_refs=set()), [])

  def test_legacy_warning_does_not_start_interest_window(self) -> None:
    old = _comment("Marking stale.\n\n<!-- stale-hygiene:issue-warn -->", days_ago=16)
    issue = _make_issue(77, updated_days_ago=16, comments=[old])
    [action] = stale_hygiene.select_stale_issues([issue], NOW, doc_refs=set())
    self.assertEqual(action["action"], "issue_warn_dormant")
    self.assertIn("still interested", action["comment"])

  def test_changed_issue_skipped_before_closure(self) -> None:
    def changed(cmd, **kwargs):
      self.assertEqual(cmd, ["gh", "api", f"repos/{REPO}/issues/77"])
      payload = {"state": "open", "updated_at": _iso_days_ago(0)}
      return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(payload))

    action = {"number": 77, "action": "issue_close_dormant", "updated_at": _iso_days_ago(8)}
    with contextlib.redirect_stderr(io.StringIO()):
      self.assertEqual(stale_hygiene.apply_actions(REPO, [], [action], runner=changed), 0)

  def test_apply_actions_fail_closed_on_comment_and_draft_conversion_errors(self) -> None:
    calls: list[tuple[list[str], str | None]] = []

    def failing_comment_runner(cmd, **kwargs):
      calls.append((cmd, kwargs.get("input")))
      if cmd[-1].endswith("/issues/22") and "PATCH" not in cmd:
        payload = {"state": "open", "updated_at": _iso_days_ago(8)}
        return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(payload))
      if "comments" in " ".join(cmd):
        raise subprocess.CalledProcessError(1, cmd, stderr="HTTP 502 comment failed")
      if "graphql" in cmd:
        return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"errors": [{"message": "denied"}]}), stderr="")
      return subprocess.CompletedProcess(cmd, 0, stdout="{}", stderr="")

    pr_actions = [
        {"number": 10, "node_id": "PR_10", "action": "pr_convert_to_draft", "comment": "drafted"},
        {"number": 11, "action": "pr_warn_draft", "comment": "warn"},
        {"number": 12, "action": "pr_close_draft", "comment": "closing"},
    ]
    issue_actions = [
        {"number": 20, "action": "issue_warn_dormant", "comment": "warn"},
        {"number": 22, "action": "issue_close_dormant", "updated_at": _iso_days_ago(8), "comment": "bye"},
    ]
    with contextlib.redirect_stderr(io.StringIO()):
      failures = stale_hygiene.apply_actions(
          REPO, pr_actions, issue_actions, runner=failing_comment_runner, sleep=lambda _: None
      )
    self.assertEqual(failures, 5)
    # Neither close PATCH, nor label POST, nor post-conversion comment may run after a prerequisite fails!
    for cmd, _ in calls:
      self.assertNotIn("PATCH", cmd)
      self.assertFalse(any(part.endswith("/labels") for part in cmd))

    # Happy path verifies exact API endpoints & state_reason payloads.
    ok_calls: list[tuple[list[str], str | None]] = []

    def ok_runner(cmd, **kwargs):
      ok_calls.append((cmd, kwargs.get("input")))
      if cmd[-1].endswith("/issues/22") and "PATCH" not in cmd:
        payload = {"state": "open", "updated_at": _iso_days_ago(8)}
        return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(payload))
      if "graphql" in cmd:
        return subprocess.CompletedProcess(
            cmd,
            0,
            stdout=json.dumps({"data": {"convertPullRequestToDraft": {"pullRequest": {"isDraft": True}}}}),
            stderr="",
        )
      return subprocess.CompletedProcess(cmd, 0, stdout="{}", stderr="")

    ok_failures = stale_hygiene.apply_actions(
        REPO,
        [
            {"number": 10, "node_id": "PR_10", "action": "pr_convert_to_draft", "comment": "drafted"},
            {"number": 12, "action": "pr_close_draft", "comment": "closing"},
            {"number": 13, "action": "pr_unmark_stale"},
        ],
        [
            {"number": 20, "action": "issue_warn_dormant", "comment": "warn"},
            {"number": 22, "action": "issue_close_dormant", "updated_at": _iso_days_ago(8), "comment": "bye"},
            {"number": 23, "action": "issue_unmark_stale"},
        ],
        runner=ok_runner,
        sleep=lambda _: None,
    )
    self.assertEqual(ok_failures, 0)
    patches = {
        cmd[4]: json.loads(inp)
        for cmd, inp in ok_calls
        if "PATCH" in cmd and inp is not None
    }
    self.assertEqual(patches[f"repos/{REPO}/pulls/12"], {"state": "closed"})
    self.assertEqual(patches[f"repos/{REPO}/issues/22"], {"state": "closed", "state_reason": "not_planned"})
    label_adds = [cmd[4] for cmd, _ in ok_calls if "POST" in cmd and cmd[4].endswith("/labels")]
    self.assertEqual(label_adds, [f"repos/{REPO}/issues/20/labels"])
    label_dels = [cmd[4] for cmd, _ in ok_calls if "DELETE" in cmd]
    self.assertEqual(
        label_dels,
        [f"repos/{REPO}/issues/13/labels/stale", f"repos/{REPO}/issues/23/labels/stale"],
    )

    # _remove_label treats HTTP 404 as idempotent success, but fails closed on 500 or timeout.
    self.assertTrue(stale_hygiene._remove_label(
        REPO, 13, "stale",
        runner=lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, stdout="", stderr="HTTP 404"),
    ))
    with contextlib.redirect_stderr(io.StringIO()):
      self.assertFalse(stale_hygiene._remove_label(
          REPO, 13, "stale",
          runner=lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, stdout="", stderr="HTTP 500"),
      ))
      self.assertFalse(stale_hygiene._remove_label(
          REPO, 13, "stale",
          runner=lambda cmd, **kw: (_ for _ in ()).throw(subprocess.TimeoutExpired(cmd, 30)),
      ))

  def test_graphql_paginate_fails_closed_on_errors_and_cursor_loops(self) -> None:
    def err_runner(cmd, **kwargs):
      return subprocess.CompletedProcess(
          cmd, 0, stdout=json.dumps({"data": {}, "errors": [{"message": "boom"}]}), stderr=""
      )

    with self.assertRaisesRegex(RuntimeError, "GraphQL returned errors"):
      stale_hygiene._graphql_paginate("o", "r", "q", "issues", runner=err_runner)

    def loop_runner(cmd, **kwargs):
      payload = {
          "data": {
              "repository": {
                  "issues": {
                      "pageInfo": {"hasNextPage": True, "endCursor": "SAME_CUR"},
                      "nodes": [None, {"number": 1}],
                  }
              }
          }
      }
      return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(payload), stderr="")

    with self.assertRaisesRegex(RuntimeError, "cursor stalled/repeated"):
      stale_hygiene._graphql_paginate("o", "r", "q", "issues", runner=loop_runner)

  def test_workflow_defaults_sparse_checkout_and_no_deprecated_pushed_date(self) -> None:
    wf = (ROOT / ".github/workflows/stale-hygiene.yml").read_text(encoding="utf-8")
    self.assertIn("default: false", wf)
    self.assertIn("default: '15'", wf)
    self.assertIn("inputs.max_per_run || '15'", wf)
    self.assertIn("/AGENTS.md", wf)
    self.assertIn("/CONTRIBUTING.md", wf)
    self.assertIn("/README.md", wf)
    self.assertIn("/ROADMAP.md", wf)
    self.assertIn("/policy/", wf)
    self.assertIn("/results/", wf)
    self.assertIn("/roadmap/", wf)
    self.assertIn("/scripts/gh_records.py", wf)
    self.assertIn("/scripts/stale_notices.py", wf)
    self.assertIn("/scripts/ci/stale_hygiene.py", wf)
    self.assertNotIn("pushedDate", stale_hygiene.PR_QUERY)

  def test_validate_args_bounds(self) -> None:
    def _ns(**over):
      base = dict(
          repo=REPO,
          changes_hours=48.0,
          conflicting_pr_days=14.0,
          draft_warn_days=7.0,
          draft_close_days=14.0,
          draft_notice_grace_days=7.0,
          merged_issue_days=14.0,
          dormant_issue_warn_days=14.0,
          dormant_issue_close_days=21.0,
          dormant_issue_grace_days=7.0,
          max_per_run=15,
      )
      base.update(over)
      return argparse.Namespace(**base)

    stale_hygiene._validate_args(_ns())
    for flag, value in (("dormant_issue_grace_days", 6.99), ("dormant_issue_warn_days", 13),
                        ("dormant_issue_close_days", 20)):
      with self.assertRaises(ValueError):
        stale_hygiene._validate_args(_ns(**{flag: value}))
    with self.assertRaises(ValueError):
      stale_hygiene._validate_args(_ns(repo="badrepo"))
    with self.assertRaises(ValueError):
      stale_hygiene._validate_args(_ns(draft_close_days=5.0))
    with self.assertRaises(ValueError):
      stale_hygiene._validate_args(_ns(dormant_issue_close_days=10.0))
    with self.assertRaises(ValueError):
      stale_hygiene._validate_args(_ns(max_per_run=101))


if __name__ == "__main__":
  unittest.main(verbosity=2)
