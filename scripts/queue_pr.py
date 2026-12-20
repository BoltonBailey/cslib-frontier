#!/usr/bin/env python3
"""Add a pull request to the merge queue at exactly the approved head.

Usage: python3 scripts/queue_pr.py PR SHA [--wait MINUTES] [--hold-hubs | --allow-hub]
                                   [--reviewer ID] [--jump] [--repo OWNER/NAME]

This is the queueing half of approve-and-queue (AGENTS.md, "Approve and queue"). It refuses
unless the pull request is open, not a draft, based on `main`, has head SHA, and merges cleanly
into its base, the required check (`REQUIRED_CHECKS`) has succeeded at SHA, and no other check
run's latest completed attempt has failed (`FAILED_CONCLUSIONS`). All pages of check contexts are
read from the same commit before selecting each `(name, app)` pair's latest attempt.
While that required check is still running it waits up to `--wait` minutes (default 0: report and
stop) without waiting on running non-required checks;
it always waits briefly for GitHub to compute mergeability. Just before enqueueing, if other pull
requests are already ahead in the merge queue, it replays that queue prefix in a full local Git
repository (supporting `GIT_DIR`, including bare repositories) and refuses on a textual conflict or
when automatic replay is unavailable. When active queue entries are ahead and the PR modifies
high-fan-in `CslibFrontier/` hub modules (`>= 500` transitive importers), it compares the modules
the PR rebuilds with the union of those the entries ahead already rebuild. It refuses when more
than `HUB_PACING_DEPTH` entries are ahead and the PR adds at least 500 modules to that union, unless
`--allow-hub` is passed; `--hold-hubs` refuses whenever entries are ahead. Otherwise it prints an
advisory rebuild notice after enqueueing. It then enqueues with `expectedHeadOid` = SHA, so a push
after the approval can never be queued in its place. Every run prints the queue depth ahead of the
PR and a rough time to land.
Whenever it sleeps or replays a non-empty queue prefix, it snapshots the PR discussion beforehand
and rereads it on the mutation side just before enqueueing. A changed body, comment, submitted
review or inline thread stops the enqueue so the reviewer can reread and rerun. Check events and
reactions are not discussion changes.

It refuses while a pull request named on a `Depends-on: #N` line of the PR description has not
merged into the same base, or when such a line is not a list of `#N` numbers
(`scripts/queue_depends.py`; policy/review.md, "Declared dependencies"). The description is read
for this with the review records, just before enqueueing, after any wait and queue replay.

On every run, just before enqueueing, it reads the PR's comments and submitted reviews for review
records, each a whole line outside fenced code blocks:
- `HOLD owner=ID until=YYYY-MM-DDTHH:MMZ reason=TEXT`, in force until `until` passes or its owner
  posts a later `HOLD-RELEASED by=ID reason=TEXT` (for `owner=maintainer`, `by=maintainer` or
  `by=SamuelSchlesinger`, posted from the maintainer's own GitHub account);
- `CLAIM review head=SHA by=ID until=YYYY-MM-DDTHH:MMZ`, a review lease of at most 45 minutes after
  it is posted, which the same reviewer's verdict at SHA or a later
  `CLAIM-RELEASED head=SHA by=ID reason=TEXT` ends;
- verdicts: posts whose first non-empty line begins `**APPROVE** at SHA` or
  `**REQUEST_CHANGES** at SHA`, naming the reviewer as ` by ID`.
It refuses while a hold is in force, while another reviewer's claim on the head is unexpired, or
when a `**REQUEST_CHANGES**` at the head is not cleared by a later `**APPROVE**` there from the
same reviewer or containing an unfenced `Supersedes: <reviewer-id> — <reason>` line (`-` and `:`
separators also accepted, or `Supersedes: <reason>` when the `**REQUEST_CHANGES**` has no
` by <id>`).
`--reviewer ID` exempts your own claim.
A record or verdict counts only when the GitHub account that posted it has write access to the
repository or is an allowlisted review bot for that repository (`TRUSTED_REVIEWER_BOTS`; one
permission lookup for each non-bot account in the discussion, GitHub Bot accounts with
`type == "Bot"` skip the permission lookup and count only when allowlisted, and any lookup that
cannot be read, a 404 included, stops the run). An id in a record is a label that anyone can type,
so other accounts' lines hold, release, claim, approve and block nothing; they are printed as an
advisory.
While the only `**APPROVE**` at the head is one of them, it refuses, since whoever is queueing
may be relying on it.
When the PR changes modules under `CslibFrontier/`, it also refuses unless an `**APPROVE**` at the
head has a `Scope:` line that leads, through verdicts with `Scope: delta from SHA` or
`Scope: restack of SHA` (an approved head), to one with `Scope: whole` and all `RECORD_LABELS` filled in
(policy/review.md, "Review record"). Verdicts posted before `RECORD_REQUIRED_SINCE` are accepted
without these lines. The `Proofs:` answers along that way must also name every proof that
`proof_lengths.long_proofs` lists for the PR (read over REST at its merge base and head), unless the
verdict with `Scope: whole` was posted before `PROOFS_NAMED_SINCE`.
Free-text holds cannot be parsed: comments since the approval that say "hold" or "holding" outside a record are listed as an advisory.

It also refuses while the merge queue is frozen for another landing: an open pull request or
issue labelled `queue-freeze` with a `FREEZE` line in force (`scripts/queue_freeze.py`), unless
this PR holds that freeze or a `FREEZE-ADMIT` line there names it. The freeze is read before the
queue prefix is replayed and again just before enqueueing. `--jump` enqueues at the front of the
queue, and only for the PR that holds a freeze. Nothing is ahead of such an entry, so the prefix
replay and hub pacing are skipped; every entry it passes is rebuilt on top of it, and one that
then conflicts or fails leaves the queue for its author to repair.

It does not judge the approval itself or a free-text hold; the reviewer checks those before
running it. The discussion read is not atomic with enqueue and does not inspect linked issues. Its
retarget check (a base change
newer than the head's commit date when current `main` is not already an ancestor of the head) only
catches the common mistake of queueing a stacked PR before it merges `main`;
`scripts/check_restack.py` is what verifies a restacked head.

Exit status: 0 when the PR is queued (or already was), 1 when it is refused or the check is still
running, 2 on a `gh` error. Requires an authenticated `gh` with write access to the repository.
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
import contextlib
import datetime
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import NamedTuple
from urllib.parse import quote

if __name__ == "__main__":
    sys.modules.setdefault("queue_pr", sys.modules[__name__])

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)
import gh_records  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
REPO = "cslib-community/cslib-frontier"
# The checks the `main` ruleset requires (Settings → Rules → main), each with the GitHub App that
# must report it (15368 is GitHub Actions), as the ruleset pins them; keep in sync with it.
REQUIRED_CHECKS = {"ci-checks": 15368}
# Completed conclusions that block enqueueing on any non-required check's latest attempt.
# `SKIPPED`, `NEUTRAL`, `CANCELLED` and `STALE` are ignored; running non-required checks are not waited on.
FAILED_CONCLUSIONS = frozenset({"FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED"})
POLL_SECONDS = 30
# GitHub computes mergeability lazily, so the first query can return UNKNOWN; re-ask this often.
MERGEABLE_RETRIES, MERGEABLE_SECONDS = 10, 3
# Rough merge-queue timing for the printed estimate: a successful group build takes about this many
# minutes, and the ruleset builds this many groups at once (keep in sync with it).
GROUP_BUILD_MINUTES, CONCURRENT_GROUP_BUILDS = 14, 8
# A PR that adds a high-fan-in hub's rebuild cone to the queue waits while more entries than this
# are ahead (every later group build pays for that cone until the PR lands), unless `--allow-hub`.
HUB_PACING_DEPTH = 6

QUERY = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    mergeQueue { entries { totalCount } }
    pullRequest(number: $number) {
      id state isDraft baseRefName baseRefOid headRefOid mergeable
      mergeQueueEntry { position state }
      timelineItems(last: 1, itemTypes: [BASE_REF_CHANGED_EVENT,
                                         AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT]) {
        nodes {
          ... on BaseRefChangedEvent { createdAt }
          ... on AutomaticBaseChangeSucceededEvent { createdAt }
        }
      }
      commits(last: 1) { nodes { commit { id oid committedDate
        statusCheckRollup { contexts(first: 100) {
          nodes {
            ... on CheckRun { name status conclusion startedAt checkSuite { app { databaseId } } }
          }
          pageInfo { endCursor hasNextPage }
        } } } } }
    }
  }
}"""

CONTEXTS_QUERY = """
query($id: ID!, $after: String!) {
  node(id: $id) {
    ... on Commit { oid
      statusCheckRollup { contexts(first: 100, after: $after) {
        nodes {
          ... on CheckRun { name status conclusion startedAt checkSuite { app { databaseId } } }
        }
        pageInfo { endCursor hasNextPage }
      } }
    }
  }
}"""

PAGE_INFO = "pageInfo { endCursor hasNextPage }"
COMMENT_FIELDS = "id body updatedAt"
INLINE_FIELDS = f"{COMMENT_FIELDS} state"
REVIEW_FIELDS = f"{COMMENT_FIELDS} state submittedAt"
THREAD_FIELDS = (f"id isResolved comments(first: 100) {{ nodes {{ {INLINE_FIELDS} }} "
                 f"{PAGE_INFO} }}")
DISCUSSION_QUERY = f"""
query($id: ID!) {{
  node(id: $id) {{
    ... on PullRequest {{ id body
      comments(first: 100) {{ nodes {{ {COMMENT_FIELDS} }} {PAGE_INFO} }}
      reviews(first: 100) {{ nodes {{ {REVIEW_FIELDS} }} {PAGE_INFO} }}
      reviewThreads(first: 100) {{ nodes {{ {THREAD_FIELDS} }} {PAGE_INFO} }}
    }}
  }}
}}"""

ENQUEUE = """
mutation($id: ID!, $sha: GitObjectID!) {
  enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $sha}) {
    mergeQueueEntry { position state }
  }
}"""
ENQUEUE_JUMP = ENQUEUE.replace("expectedHeadOid: $sha", "expectedHeadOid: $sha, jump: true")


class GhError(Exception):
    pass


def gh_graphql(query: str, **variables: str | int) -> dict:
    command = ["gh", "api", "graphql", "-f", f"query={query}"]
    for key, value in variables.items():
        command += ["-F" if isinstance(value, int) else "-f", f"{key}={value}"]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        data = json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error
    if not isinstance(data, dict):
        raise GhError("GitHub returned no GraphQL response object")
    if data.get("errors"):
        raise GhError("; ".join(error.get("message", str(error)) for error in data["errors"]))
    if not isinstance(data.get("data"), dict):
        raise GhError("GitHub returned no GraphQL data")
    return data["data"]


def is_ancestor(owner: str, name: str, base: str, head: str) -> bool:
    """Return True when GitHub reports `base` is an ancestor of `head` (fail-closed on error)."""
    if base == head:
        return True
    result = subprocess.run(
        ["gh", "api", f"repos/{owner}/{name}/compare/{base}...{head}"],
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        return False
    try:
        data = json.loads(result.stdout)
    except ValueError:
        return False
    return (
        isinstance(data, dict)
        and data.get("status") in {"ahead", "identical"}
        and data.get("behind_by") == 0
        and isinstance(data.get("merge_base_commit"), dict)
        and data["merge_base_commit"].get("sha") == base
    )


def fetch_pr(owner: str, name: str, number: int) -> dict:
    """Read the PR and every check page, pinned to its initial commit's node ID and OID.

    Querying `commits(last: 1)` again during pagination could mix two heads after a push. The
    immutable commit node keeps these pages together; enqueue's `expectedHeadOid` still rejects
    a push after this read. Null or incomplete later pages must never make an old success usable.
    """
    repository = gh_graphql(QUERY, owner=owner, name=name, number=number).get("repository")
    pr = (repository or {}).get("pullRequest")
    if not isinstance(pr, dict):
        raise GhError(f"no pull request #{number} in {owner}/{name}")
    depth = (((repository.get("mergeQueue") or {}).get("entries")) or {}).get("totalCount")
    if isinstance(depth, int) and not isinstance(depth, bool) and depth >= 0:
        pr["queueDepth"] = depth  # only for the printed estimate; the prefix check rereads the queue
    commits = (pr.get("commits") or {}).get("nodes")
    if not isinstance(commits, list):
        raise GhError("GitHub returned no commit list for the pull request")
    if not commits:
        return pr  # `assess` refuses a PR without a latest commit.
    commit = (commits[0] or {}).get("commit")
    if not isinstance(commit, dict) or not commit.get("id") or not commit.get("oid"):
        raise GhError("GitHub returned no latest commit identity")
    retargets = [
        e["createdAt"] for e in ((pr.get("timelineItems") or {}).get("nodes") or [])
        if isinstance(e, dict) and isinstance(e.get("createdAt"), str) and e["createdAt"]
    ]
    committed = commit.get("committedDate")
    base_oid = pr.get("baseRefOid")
    if (pr.get("state") == "OPEN"
            and not pr.get("mergeQueueEntry")
            and pr.get("baseRefName") == "main"
            and isinstance(committed, str) and committed
            and retargets and retargets[-1] > committed
            and isinstance(base_oid, str) and re.fullmatch(r"[0-9a-f]{40}", base_oid)
            and isinstance(commit["oid"], str) and re.fullmatch(r"[0-9a-f]{40}", commit["oid"])):
        pr["baseIsAncestor"] = is_ancestor(owner, name, base_oid, commit["oid"])
    if commit.get("statusCheckRollup") is None:
        return pr  # No checks have been reported yet.
    page, contexts, seen = commit, [], set()
    while True:
        connection = (page.get("statusCheckRollup") or {}).get("contexts")
        nodes = (connection or {}).get("nodes")
        info = (connection or {}).get("pageInfo")
        if (not isinstance(nodes, list) or any(not isinstance(node, dict) for node in nodes)
                or not isinstance(info, dict) or not isinstance(info.get("hasNextPage"), bool)):
            raise GhError("GitHub returned an incomplete check-context page")
        contexts.extend(nodes)
        if not info["hasNextPage"]:
            break
        cursor = info.get("endCursor")
        if not isinstance(cursor, str) or not cursor or cursor in seen:
            raise GhError("GitHub returned a missing or repeated check-context cursor")
        seen.add(cursor)
        page = gh_graphql(CONTEXTS_QUERY, id=commit["id"], after=cursor).get("node")
        if not isinstance(page, dict) or page.get("oid") != commit["oid"]:
            raise GhError("GitHub returned no matching commit for the next check-context page")
    commit["statusCheckRollup"]["contexts"] = {"nodes": contexts, "pageInfo": info}
    return pr


def discussion_nodes(owner: dict, kind: str, field: str, fields: str) -> list[dict]:
    """Read every page of one discussion connection, pinned to its owning node ID."""
    page, nodes, cursors, identities = owner, [], set(), set()
    while True:
        connection = page.get(field)
        batch = connection.get("nodes") if isinstance(connection, dict) else None
        info = connection.get("pageInfo") if isinstance(connection, dict) else None
        if (not isinstance(batch, list) or any(not isinstance(n, dict) for n in batch)
                or not isinstance(info, dict) or not isinstance(info.get("hasNextPage"), bool)):
            raise GhError(f"GitHub returned an incomplete discussion {field} page")
        for node in batch:
            identity = node.get("id")
            if not isinstance(identity, str) or not identity or identity in identities:
                raise GhError(f"GitHub returned a missing or repeated discussion {field} ID")
            identities.add(identity)
        nodes.extend(batch)
        if not info["hasNextPage"]:
            return nodes
        cursor = info.get("endCursor")
        if not isinstance(cursor, str) or not cursor or cursor in cursors:
            raise GhError(f"GitHub returned a missing or repeated discussion {field} cursor")
        cursors.add(cursor)
        query = f"""
query($id: ID!, $after: String!) {{
  node(id: $id) {{
    ... on {kind} {{ id
      {field}(first: 100, after: $after) {{ nodes {{ {fields} }} {PAGE_INFO} }}
    }}
  }}
}}"""
        page = gh_graphql(query, id=owner["id"], after=cursor).get("node")
        if not isinstance(page, dict) or page.get("id") != owner["id"]:
            raise GhError(f"GitHub returned no matching node for discussion {field} pagination")


def discussion_text(node: dict) -> tuple[str, str, str]:
    """Keep exact text as well as its edit time, including edits within the same second."""
    if (not isinstance(node.get("body"), str) or not isinstance(node.get("updatedAt"), str)
            or not node["updatedAt"]):
        raise GhError("GitHub returned incomplete discussion text")
    return node["id"], node["body"], node["updatedAt"]


def fetch_discussion(pr_id: str) -> tuple:
    """Snapshot visible discussion, without interpreting approvals or hold prose.

    Use explicit reviewThreads: timelineItems does not reliably return inline threads. Read
    all comments, not just the newest, so edits/deletions of older holds are observable. Draft
    reviews and unpublished inline comments do not change the submitted discussion. GitHub has
    no expected-discussion lease; this read and the enqueue mutation still have a bounded race.
    """
    pr = gh_graphql(DISCUSSION_QUERY, id=pr_id).get("node")
    if not isinstance(pr, dict) or pr.get("id") != pr_id or not isinstance(pr.get("body"), str):
        raise GhError("GitHub returned no matching pull request discussion")
    comments = [discussion_text(c) for c in discussion_nodes(
        pr, "PullRequest", "comments", COMMENT_FIELDS)]
    reviews = []
    for review in discussion_nodes(pr, "PullRequest", "reviews", REVIEW_FIELDS):
        text = discussion_text(review)
        state, submitted = review.get("state"), review.get("submittedAt")
        if (not isinstance(state, str)
                or state not in {"PENDING", "APPROVED", "CHANGES_REQUESTED", "COMMENTED",
                                 "DISMISSED"}):
            raise GhError("GitHub returned an incomplete discussion review state")
        if state != "PENDING":
            if not isinstance(submitted, str) or not submitted:
                raise GhError("GitHub returned no submitted discussion review time")
            reviews.append((*text, state, submitted))
    threads = []
    for thread in discussion_nodes(pr, "PullRequest", "reviewThreads", THREAD_FIELDS):
        if not isinstance(thread.get("isResolved"), bool):
            raise GhError("GitHub returned an incomplete discussion thread state")
        inline = []
        for comment in discussion_nodes(
                thread, "PullRequestReviewThread", "comments", INLINE_FIELDS):
            text = discussion_text(comment)
            if comment.get("state") not in ("PENDING", "SUBMITTED"):
                raise GhError("GitHub returned an incomplete inline discussion comment state")
            if comment["state"] == "SUBMITTED":
                inline.append(text)
        if inline:
            threads.append((thread["id"], thread["isResolved"], tuple(sorted(inline))))
    return pr["body"], tuple(sorted(comments)), tuple(sorted(reviews)), tuple(sorted(threads))


def _latest_check_runs(pr: dict, *, completed_only: bool = False) -> dict[tuple[str, int | None], dict]:
    """Latest `CheckRun` per `(name, app_id)` on the PR's latest commit.

    With `completed_only=False`, missing `startedAt` sorts newest via `"~"` so an unstarted rerun
    marks a required check pending. With `completed_only=True`, in-flight runs are ignored so they
    cannot mask an older completed failure, and missing `startedAt` sorts before real timestamps
    via `""` (breaking ties by list index).
    """
    commits = pr["commits"]["nodes"]
    rollup = commits[0]["commit"].get("statusCheckRollup") if commits else None
    contexts = rollup["contexts"]["nodes"] if rollup else []
    grouped: dict[tuple[str, int | None], list[tuple[int, dict]]] = {}
    for index, context in enumerate(contexts):
        name = context.get("name")
        if not isinstance(name, str) or not name:
            continue
        if completed_only and context.get("status") != "COMPLETED":
            continue
        app = ((context.get("checkSuite") or {}).get("app") or {}).get("databaseId")
        grouped.setdefault((name, app), []).append((index, context))
    if completed_only:
        return {
            key: max(runs, key=lambda item: (item[1].get("startedAt") or "", item[0]))[1]
            for key, runs in grouped.items()
        }
    return {
        key: max(runs, key=lambda item: item[1].get("startedAt") or "~")[1]
        for key, runs in grouped.items()
    }


def check_state(pr: dict) -> tuple[str, list[str]]:
    """Combined state of the required checks on the PR's latest commit, with failing names.

    Only check runs from the app the ruleset names count, and, like branch protection, only the
    most recent run of each check (an earlier run of the same commit may have been cancelled or
    failed). `success` when every required check's latest run succeeded, `pending` while one is
    missing or running, `failure` otherwise.
    """
    latest_runs = _latest_check_runs(pr)
    pending, failed = False, []
    for key in REQUIRED_CHECKS.items():
        latest = latest_runs.get(key)
        if latest is None:
            pending = True
            continue
        if latest.get("status") != "COMPLETED":
            pending = True
        elif latest.get("conclusion") != "SUCCESS":
            failed.append(key[0])
    if failed:
        return "failure", failed
    return ("pending" if pending else "success"), []


def failed_other_checks(pr: dict) -> list[str]:
    """Sorted names of non-required check runs whose latest completed attempt failed."""
    required = set(REQUIRED_CHECKS.items())
    return sorted({
        name for (name, app), latest in _latest_check_runs(pr, completed_only=True).items()
        if (name, app) not in required and latest.get("conclusion") in FAILED_CONCLUSIONS
    })


def assess(pr: dict, sha: str) -> tuple[str, list[str]]:
    """`queued`, `ready`, `pending` or `refused`, with reasons for a refusal or wait."""
    if pr["state"] != "OPEN":
        return "refused", [f"the pull request is {pr['state'].lower()}"]
    if pr["headRefOid"] != sha:
        return "refused", [f"its head is {pr['headRefOid']}, not the approved {sha}; "
                           "review the new head (or run scripts/check_restack.py) first"]
    if pr.get("mergeQueueEntry"):
        return "queued", []
    commits = pr["commits"]["nodes"]
    if not commits or commits[0]["commit"]["oid"] != sha:
        return "refused", ["GitHub's latest commit for it is not the approved head; retry shortly"]
    reasons = []
    retargets = [e["createdAt"] for e in pr["timelineItems"]["nodes"] if e.get("createdAt")]
    if (retargets and retargets[-1] > commits[0]["commit"]["committedDate"]
            and not pr.get("baseIsAncestor")):
        reasons.append("its base changed after the approved head was committed (a stacked PR "
                       "retargeted when its lower PR landed); merge `main` into it, run "
                       "scripts/check_restack.py, and queue the new head")
    if pr["isDraft"]:
        reasons.append("it is a draft")
    if pr["baseRefName"] != "main":
        reasons.append(f"it is based on `{pr['baseRefName']}`, not `main`; queue it once the "
                       "lower PR lands and GitHub retargets it")
    if pr["mergeable"] == "CONFLICTING":
        reasons.append("it conflicts with `main`; merge `main` into it first")
    state, failed = check_state(pr)
    if state == "failure":
        reasons.append(f"required checks failed at the approved head: {', '.join(failed)}")
    if other_failed := failed_other_checks(pr):
        reasons.append(f"other checks failed at the approved head: {', '.join(other_failed)}")
    if reasons:
        return "refused", reasons
    waiting = []
    if pr["mergeable"] != "MERGEABLE":
        waiting.append("GitHub has not yet determined whether it merges cleanly")
    if state == "pending":
        waiting.append("required checks are still running at the approved head")
    return ("pending", waiting) if waiting else ("ready", [])


def queue_estimate(pr: dict, number: int) -> str | None:
    """The queue depth ahead of the PR and a rough time to land, if no group build fails."""
    entry = pr.get("mergeQueueEntry")
    if isinstance(entry, dict) and isinstance(entry.get("position"), int):
        ahead = entry["position"] - 1
    elif isinstance(pr.get("queueDepth"), int):
        ahead = pr["queueDepth"]  # a new entry joins the end of the queue
    else:
        return None
    minutes = round(ahead * GROUP_BUILD_MINUTES / CONCURRENT_GROUP_BUILDS) + GROUP_BUILD_MINUTES
    return (f"Merge queue: {ahead} {'entry' if ahead == 1 else 'entries'} ahead of #{number}; "
            f"roughly {minutes} min to land ({ahead} x {GROUP_BUILD_MINUTES} min / "
            f"{CONCURRENT_GROUP_BUILDS} concurrent group builds, then its own build) if no group "
            "build fails.")


# Review records (see the module docstring): whole lines of a PR comment or review body, outside
# fenced code blocks. Matching is case-sensitive; leading whitespace and a leading `**` are
# tolerated.
RECORD_TIME = r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}Z"
HOLD_LINE = re.compile(rf"HOLD owner=(\S+) until=({RECORD_TIME}) reason=(.*)")
RELEASE_LINE = re.compile(r"HOLD-RELEASED by=(\S+) reason=(.*)")
CLAIM_LINE = re.compile(rf"CLAIM review head=([0-9a-f]{{40}}) by=(\S+) until=({RECORD_TIME})"
                        r"(?:\*\*)?")
CLAIM_RELEASE_LINE = re.compile(r"CLAIM-RELEASED head=([0-9a-f]{40}) by=(\S+) reason=(.*)")
VERDICT_LINE = re.compile(r"\*\*(APPROVE|REQUEST_CHANGES)\*\* at `?([0-9a-f]{7,40})`?"
                          r"(?: by `?([^\s`]+)`?)?")
CLAIM_LEASE = datetime.timedelta(minutes=45)  # the longest lease a claim line can hold
RECORD_LINES = (("HOLD", HOLD_LINE), ("HOLD-RELEASED", RELEASE_LINE), ("CLAIM", CLAIM_LINE),
                ("CLAIM-RELEASED", CLAIM_RELEASE_LINE))
# `owner=maintainer` names Samuel, and so does his GitHub login. Either word releases his hold, but
# only in a post from his own account: any account can type the word.
MAINTAINER_LOGIN = "SamuelSchlesinger"
MAINTAINER_IDS = frozenset({"maintainer", MAINTAINER_LOGIN})
# Repo-installed review GitHub Apps whose CLAIM/HOLD/verdict records count
# on cslib-community/cslib-frontier (GitHub's collaborators/permission API
# returns 404 for Bot accounts, so trusted review bots are allowlisted
# explicitly per repository rather than treating all bots as writers).
TRUSTED_REVIEWER_BOTS: dict[tuple[str, str], frozenset[str]] = {
    ("cslib-community", "cslib-frontier"): frozenset({
        "cslib-frontier-auto-reviewer[bot]",
    }),
}
# GitHub's base roles for an account on a repository (it reports `maintain` as `write` and
# `triage` as `read`), and those that can push.
PERMISSIONS = frozenset({"admin", "write", "read", "none"})
WRITE_PERMISSIONS = frozenset({"admin", "write"})
IGNORED_SHOWN = 10  # how many ignored records the advisory prints, newest last
LEGACY_HOLD = re.compile(r"\bhold(?:ing)?\b", re.IGNORECASE)
SUPERSEDES_LINE = re.compile(
    r"\s*(?:[-*]\s+|\d+\.\s+)?(?:\*\*)?Supersedes(?::\*\*|\*\*:|:)(.*)")
SUPERSEDES_SEP = re.compile(r"\s*[—–]\s*|\s*:(?=\s|$)\s*|\s+--?(?=\s|$)\s*")


class ReviewPost(NamedTuple):
    """A PR comment or submitted review: where it is, when it was posted, its text, and who
    posted it."""
    url: str
    posted: str  # GitHub's `YYYY-MM-DDTHH:MM:SSZ`; equal-width strings sort chronologically
    body: str
    author: str  # the posting account's GitHub login; empty when GitHub names no account
    writer: bool  # write-access account or allowlisted review bot; only then do its records count


def gh_rest_items(endpoint: str) -> list:
    """Every item of a paginated REST list endpoint.

    `gh api --paginate` prints each page's JSON array in turn (`[...][...]`). Its `--slurp`, which
    would join them, needs gh 2.48, newer than some machines that run this script have.
    """
    result = subprocess.run(["gh", "api", "--paginate", endpoint], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    decoder, text, index, pages = json.JSONDecoder(), result.stdout, 0, []
    while True:
        while index < len(text) and text[index].isspace():
            index += 1
        if index == len(text):
            break
        try:
            page, index = decoder.raw_decode(text, index)
        except ValueError as error:
            raise GhError("GitHub returned invalid JSON") from error
        pages.append(page)
    if not pages or any(not isinstance(page, list) for page in pages):
        raise GhError(f"GitHub returned no list for {endpoint}")
    return [item for page in pages for item in page]


def has_write_access(owner: str, name: str, login: str) -> bool:
    """Whether GitHub reports that the account `login` can push to the repository.

    GitHub answers only a caller that has write access itself, which queueing needs anyway. Any
    failure is an error, a 404 included: GitHub answers 404 to a token that may not read the
    permission as well as for a name it does not know, and reading either as "no" would silently
    drop that account's holds and requests for changes. (The posts of a deleted account belong
    to `ghost`, which GitHub answers for like any other account.)
    """
    result = subprocess.run(
        ["gh", "api", f"repos/{owner}/{name}/collaborators/{quote(login, safe='')}/permission"],
        capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"cannot read the repository permission of `{login}`: "
                      f"{result.stderr.strip() or result.stdout.strip()}")
    try:
        data = json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error
    permission = data.get("permission") if isinstance(data, dict) else None
    if permission not in PERMISSIONS:
        raise GhError(f"GitHub returned no repository permission for `{login}`")
    return permission in WRITE_PERMISSIONS


def _trusted_reviewer_bots(owner: str, name: str) -> frozenset[str]:
    """Lowercased logins of allowlisted review bots for `owner/name`."""
    repo_key = (owner.lower(), name.lower())
    return frozenset(
        bot.lower()
        for (trusted_owner, trusted_name), bots in TRUSTED_REVIEWER_BOTS.items()
        if (trusted_owner.lower(), trusted_name.lower()) == repo_key
        for bot in bots
    )


def fetch_review_posts(owner: str, name: str, number: int) -> list[ReviewPost]:
    """The PR's comments and submitted reviews, oldest first, read over REST.

    Each is marked with whether its records count (`ReviewPost.writer`): write access looked up
    once per non-bot account, or membership in `TRUSTED_REVIEWER_BOTS` for `(owner, name)` for
    GitHub Bot accounts (`user["type"] == "Bot"`). Bot accounts always skip the collaborator
    permission endpoint, since bots are not repository collaborators and some (such as `Copilot`)
    answer 404 there.
    """
    found = []
    for kind, endpoint, time_key in (
            ("comment", f"repos/{owner}/{name}/issues/{number}/comments?per_page=100",
             "created_at"),
            ("review", f"repos/{owner}/{name}/pulls/{number}/reviews?per_page=100",
             "submitted_at")):
        for item in gh_rest_items(endpoint):
            if not isinstance(item, dict):
                raise GhError(f"GitHub returned a malformed {kind}")
            if kind == "review" and item.get("state") == "PENDING":
                continue  # an unsubmitted draft review is not visible discussion
            posted, body = item.get(time_key), item.get("body") or ""
            if not isinstance(posted, str) or not re.fullmatch(
                    r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", posted) or not isinstance(body, str):
                raise GhError(f"GitHub returned a {kind} without its time or text")
            user = item.get("user")
            login = user.get("login") if isinstance(user, dict) else None
            is_bot = isinstance(user, dict) and user.get("type") == "Bot"
            found.append((str(item.get("html_url") or f"{kind} {item.get('id')}"), posted, body,
                          login if isinstance(login, str) else "", is_bot))
    trusted_bots = _trusted_reviewer_bots(owner, name)
    writers = {login: has_write_access(owner, name, login)
               for login in sorted({login for *_, login, is_bot in found if login and not is_bot})}
    return sorted((ReviewPost(url, posted, body, login,
                              (bool(login) and login.lower() in trusted_bots) if is_bot
                              else writers.get(login, False))
                   for url, posted, body, login, is_bot in found), key=lambda post: post.posted)


def utc_now() -> datetime.datetime:
    return datetime.datetime.now(datetime.timezone.utc)


def _record_time(value: str) -> datetime.datetime:
    return datetime.datetime.strptime(value, "%Y-%m-%dT%H:%MZ").replace(
        tzinfo=datetime.timezone.utc)


def _posted_time(post: ReviewPost) -> datetime.datetime:
    return datetime.datetime.strptime(post.posted, "%Y-%m-%dT%H:%M:%SZ").replace(
        tzinfo=datetime.timezone.utc)


def _record_line(line: str) -> str:
    line = line.strip()
    return line[2:] if line.startswith("**") else line


def _unfenced_lines(body: str) -> list[str]:
    """The lines of `body` outside CommonMark fenced code blocks, where examples of records are
    quoted (`gh_records.unfenced_lines`)."""
    return [line for _, line in gh_records.unfenced_lines(body)]


def _record(raw: str) -> tuple[str, re.Match[str]] | None:
    """The record that the whole line `raw` of a post is, as `(kind, match)`."""
    line = _record_line(raw)
    for kind, pattern in RECORD_LINES:
        if match := pattern.fullmatch(line):
            return kind, match
    return None


def _hold_expires(owner: str, until: str, post: ReviewPost) -> datetime.datetime:
    """Effective expiry of a `HOLD` line, capping `ci-wait` holds at `CI_WAIT_HOLD_LEASE`."""
    parsed = _record_time(until)
    if gh_records.is_ci_wait_owner(owner):
        return min(parsed, _posted_time(post) + gh_records.CI_WAIT_HOLD_LEASE)
    return parsed


def _releases(owner: str, by: str, author: str) -> bool:
    """Whether `HOLD-RELEASED by=<by>`, posted from the account `author`, releases the hold of
    `owner`."""
    if owner in MAINTAINER_IDS:
        return by in MAINTAINER_IDS and author.lower() == MAINTAINER_LOGIN.lower()
    return by == owner


def _excerpt(line: str) -> str:
    return line if len(line) <= 100 else line[:97] + "..."


def _verdict(post: ReviewPost) -> tuple[str, str, str | None] | None:
    """`(verdict, sha prefix, reviewer or None)` when the post's first non-empty line is one."""
    first = next((line.strip() for line in post.body.splitlines() if line.strip()), "")
    match = VERDICT_LINE.match(first)
    if not match:
        return None
    return match[1], match[2], match[3].rstrip(".,;:)") if match[3] else None


def _has_reason(text: str) -> bool:
    return any(ch.isalnum() for ch in text)


def supersedes(body: str, req_by: str | None) -> bool:
    """Whether an unfenced `Supersedes:` line in `body` clears `req_by` with a non-empty reason."""
    token = (re.compile(rf"(?<![\w.\[\]-]){re.escape(req_by)}(?![\w\[\]-]|\.\w)")
             if req_by is not None else None)
    for line in _unfenced_lines(body):
        match = SUPERSEDES_LINE.match(line)
        if not match:
            continue
        value = match[1].strip()
        if token is None:
            if _has_reason(value):
                return True
            continue
        parts = SUPERSEDES_SEP.split(value, maxsplit=1)
        if len(parts) == 2 and token.search(parts[0]) and _has_reason(parts[1]):
            return True
    return False


def review_record_check(posts: list[ReviewPost], sha: str, *, now: datetime.datetime,
                        since: str, reviewer: str | None = None) -> tuple[list[str], list[str]]:
    """`(refusals, advisories)` from the review records in `posts`, for queueing head `sha`.

    Refuses while a hold is in force (no later `HOLD-RELEASED` by its owner, `until` not passed);
    while another reviewer's claim on `sha` is unexpired (at most `CLAIM_LEASE` after it was
    posted) and that reviewer has posted no verdict at `sha` or `CLAIM-RELEASED` for `sha` since;
    and when a `**REQUEST_CHANGES**`
    at `sha` is not cleared by a strictly later `**APPROVE**` at `sha` from the same labelled
    reviewer or containing an unfenced `Supersedes:` line naming that reviewer with a non-empty
    reason (or any non-empty `Supersedes: <reason>` when unlabelled). A verdict names its reviewer
    by ` by <id>` on its line or, for ending a claim, anywhere in its post. Free-text holds cannot
    be parsed: posts since the newest approval at `sha` (else since `since`) whose other lines
    mention a hold are listed as advisories.

    Records and verdicts count only in posts from write-access accounts or allowlisted review bots
    (`ReviewPost.writer`); `ignored_records` lists the others. The maintainer's hold is released
    only from the maintainer's own account. Refuses when the only `**APPROVE**` at `sha` is one
    that does not count.
    """
    def at_head(prefix: str) -> bool:
        return sha.startswith(prefix)

    verdicts = [(index, post, verdict) for index, post in enumerate(posts)
                if post.writer and (verdict := _verdict(post)) is not None
                and at_head(verdict[1])]
    approvals = [(index, post, verdict[2]) for index, post, verdict in verdicts
                 if verdict[0] == "APPROVE"]
    newest_approval = approvals[-1][0] if approvals else None
    refusals: list[str] = []
    uncounted = [post for post in posts
                 if not post.writer and (verdict := _verdict(post)) is not None
                 and verdict[0] == "APPROVE" and at_head(verdict[1])]
    if uncounted and not approvals:
        refusals.append(
            f"the only **APPROVE** at {sha[:12]} is from `{uncounted[-1].author or 'no account'}`, "
            f"an account without write access ({uncounted[-1].url}); an approval counts only "
            "from an account with write access")
    for _, post, (kind, _, req_by) in verdicts:
        if kind != "REQUEST_CHANGES":
            continue
        later = [(app_post, app_by) for _, app_post, app_by in approvals
                 if app_post.posted > post.posted]
        if not later:
            refusals.append(f"a **REQUEST_CHANGES** at {sha[:12]} ({post.url}) is not followed by "
                            "a later **APPROVE** at that head")
        elif not any((req_by is not None and app_by == req_by)
                     or supersedes(app_post.body, req_by)
                     for app_post, app_by in later):
            if req_by is not None:
                refusals.append(
                    f"a **REQUEST_CHANGES** at {sha[:12]} by `{req_by}` ({post.url}) is not "
                    f"cleared by a later **APPROVE** from `{req_by}` or with "
                    f"`Supersedes: {req_by} — <reason>`")
            else:
                refusals.append(
                    f"an unlabelled **REQUEST_CHANGES** at {sha[:12]} ({post.url}) is not cleared "
                    "by a later **APPROVE** with `Supersedes: <reason>`")

    holds: list[tuple[tuple[int, int], str, str, str, ReviewPost]] = []
    released_holds: set[tuple[int, int]] = set()
    claims: list[tuple[tuple[int, int], str, str, ReviewPost]] = []
    claim_releases: list[tuple[tuple[int, int], str]] = []
    advisories: list[str] = []
    for index, post in enumerate(posts):
        free_text = []
        for number, raw in enumerate(_unfenced_lines(post.body)):
            record = _record(raw)
            if record is None:
                if LEGACY_HOLD.search(raw):
                    free_text.append(raw.strip())
                continue
            kind, match = record
            if not post.writer:
                continue
            if kind == "HOLD":
                holds.append(((index, number), match[1], match[2], match[3].strip(), post))
            elif kind == "HOLD-RELEASED":
                rel_by = match[1]
                rel_reason = gh_records.clean_reason(match[2])
                open_holds = [h for h in holds if h[0] not in released_holds]
                exact_match = any(_releases(h[1], rel_by, post.author) for h in open_holds)
                for h_pos, h_owner, h_until, _, h_post in open_holds:
                    if (_releases(h_owner, rel_by, post.author)
                            or (rel_reason.startswith("expired")
                                and _hold_expires(h_owner, h_until, h_post) <= _posted_time(post))
                            or (not exact_match and bool(rel_by) and bool(rel_reason)
                                and not rel_reason.startswith("expired")
                                and gh_records.is_ci_wait_owner(h_owner))):
                        released_holds.add(h_pos)
            elif match[1] == sha:
                if kind == "CLAIM":
                    claims.append(((index, number), match[2], match[3], post))
                else:
                    claim_releases.append(((index, number), match[2]))
        start = posts[newest_approval].posted if newest_approval is not None else since
        if free_text and post.posted >= start:
            advisories.append(f"{post.url}: {_excerpt(free_text[0])}")

    for position, owner, until, reason, post in holds:
        if position in released_holds:
            continue
        expires = _hold_expires(owner, until, post)
        if expires > now:
            if gh_records.is_ci_wait_owner(owner):
                shown = expires.strftime("%Y-%m-%dT%H:%MZ")
                refusals.append(
                    f"HOLD owner={owner} until={shown} is in force ({post.url}): {reason}; "
                    "any write-access reviewer or coordinator releases it with "
                    "`HOLD-RELEASED by=<id> reason=...` once CI and advisory notices are checked")
            else:
                where = (f", posted from the `{MAINTAINER_LOGIN}` account"
                         if owner in MAINTAINER_IDS else "")
                refusals.append(
                    f"HOLD owner={owner} until={until} is in force ({post.url}): {reason}; "
                    f"its owner releases it with `HOLD-RELEASED by={owner} reason=...`"
                    f"{where}")

    for position, by, until, post in claims:
        if by == reviewer:
            continue
        if any(release_by == by and later > position for later, release_by in claim_releases):
            continue
        expires = min(_record_time(until), _posted_time(post) + CLAIM_LEASE)
        if expires <= now:
            continue
        index = position[0]
        mention = re.compile(rf"(?<![\w\[\]-]){re.escape(by)}(?![\w\[\]-])")
        if any(later >= index and (verdict[2] == by if verdict[2] else
                                   bool(mention.search(verdict_post.body)))
               for later, verdict_post, verdict in verdicts):
            continue
        hint = "" if reviewer else " (pass --reviewer ID if the claim is yours)"
        refusals.append(f"`{by}` claims review of {sha[:12]} until "
                        f"{expires.strftime('%Y-%m-%dT%H:%MZ')} with no verdict yet ({post.url}); "
                        f"wait for its verdict, for `CLAIM-RELEASED head={sha} by={by} reason=...`, "
                        f"or for the claim to expire{hint}")
    return refusals, advisories


def ignored_records(posts: list[ReviewPost]) -> list[str]:
    """The verdicts and record lines in posts from accounts without write access, oldest first.

    `review_record_check` and `read_record` count none of them, so `main` prints them for the
    reader to judge."""
    ignored = []
    for post in posts:
        if post.writer:
            continue
        lines = [raw.strip() for raw in _unfenced_lines(post.body) if _record(raw) is not None]
        if _verdict(post) is not None:
            lines.insert(0, next(line.strip() for line in post.body.splitlines() if line.strip()))
        ignored += [f"{post.url} (`{post.author or 'no account'}`): {_excerpt(line)}"
                    for line in lines]
    return ignored


# The review record (policy/review.md): labelled lines of a verdict on a library change.
RECORD_LABELS = ("Callers", "Nearest results", "Strength", "Proofs", "Removals")
RECORD_REQUIRED_SINCE = "2026-12-07T00:00:00Z"  # compares as a string with `ReviewPost.posted`
PROOFS_NAMED_SINCE = "2026-12-14T00:00:00Z"
RECORD_LABEL_LINE = re.compile(
    rf"\s*(?:[-*]\s+|\d+\.\s+)?(?:\*\*)?({'|'.join(RECORD_LABELS)}|Scope)"
    r"(?::\*\*|\*\*:|:)(.*)")
SCOPE_VALUE = re.compile(r"whole|(delta from|restack of) `?([0-9a-f]{7,40})`?")
RECORD_SECTION_BREAK = re.compile(r" {0,3}(?:#{1,6}(?:[ \t]|$)|([-*_])(?:[ \t]*\1){2,}[ \t]*$)")
LIST_ITEM_INDENT = re.compile(r"([ \t]*)(?:[-*+][ \t]+|\d+\.[ \t]+)")


def _record_fields(body: str) -> dict[str, str]:
    """The text after each record label in `body`, up to the next label or section boundary
    (blank line, heading, horizontal rule, record control line, or sibling list item); the first
    of each label wins."""
    fields: dict[str, str] = {}
    current = None
    bullet_indent: int | None = None
    for line in _unfenced_lines(body):
        if match := RECORD_LABEL_LINE.match(line):
            current = match[1] if match[1] not in fields else None
            if current is not None:
                fields[current] = match[2].strip()
                item = LIST_ITEM_INDENT.match(line)
                bullet_indent = len(item[1].expandtabs(4)) if item else None
            else:
                bullet_indent = None
        elif current is not None and current != "Scope":
            if (not line.strip() or RECORD_SECTION_BREAK.match(line)
                    or _record(line) is not None or SUPERSEDES_LINE.match(line)):
                current = None
                bullet_indent = None
            elif (bullet_indent is not None
                  and (item := LIST_ITEM_INDENT.match(line)) is not None
                  and len(item[1].expandtabs(4)) <= bullet_indent):
                current = None
                bullet_indent = None
            else:
                fields[current] = f"{fields[current]} {line.strip()}".strip()
    return fields


def record_refusal(posts: list[ReviewPost], sha: str) -> str | None:
    """Why no approval of `sha` in `posts` leads to a whole verdict with a complete record."""
    return read_record(posts, sha)[0]


def read_record(posts: list[ReviewPost], sha: str) -> tuple[str | None, list[str] | None]:
    """The reason for a refusal (see `record_refusal`), or else the joined `Proofs:` answers of each
    chain of verdicts from an approval of `sha` to a complete whole verdict, newest approval first.

    The answers are `None` if a chain ends in a verdict that need not name the long proofs. Only the
    verdicts of a chain contribute to its answers, not others at the same heads. Only verdicts from
    write-access accounts or allowlisted review bots (`ReviewPost.writer`) are read."""
    verdicts = [(post, verdict) for post in posts
                if post.writer and (verdict := _verdict(post)) is not None]

    def follow(head: str, seen: frozenset[str],
               approval: bool) -> tuple[str, list[list[ReviewPost] | None]]:
        problem = f"no {'**APPROVE**' if approval else 'verdict'} at {head[:12]}"
        chains: list[list[ReviewPost] | None] = []
        for post, verdict in reversed(verdicts):
            if not (head.startswith(verdict[1]) or verdict[1].startswith(head)):
                continue
            if approval and verdict[0] != "APPROVE":
                continue
            if post.posted < RECORD_REQUIRED_SINCE:
                chains.append(None)
                continue
            fields = _record_fields(post.body)
            scope = SCOPE_VALUE.fullmatch(fields.get("Scope", ""))
            if scope is None:
                problem = f"its verdict has no valid `Scope:` line ({post.url})"
            elif scope[2] is None:
                missing = [label for label in RECORD_LABELS
                           if not fields.get(label, "").strip(" .")]
                if missing:
                    problem = f"its whole verdict does not answer {', '.join(missing)} ({post.url})"
                else:
                    chains.append([post] if post.posted >= PROOFS_NAMED_SINCE else None)
            elif any(scope[2].startswith(old) or old.startswith(scope[2]) for old in seen):
                problem = f"its scope refers back to an already visited head ({post.url})"
            else:
                problem, deeper = follow(scope[2], seen | {scope[2]}, scope[1] == "restack of")
                chains += [None if chain is None else [post, *chain] for chain in deeper]
        return problem, chains

    problem, chains = follow(sha, frozenset({sha}), True)
    if not chains:
        return (f"the approval of {sha[:12]} lacks a complete review record: {problem}; see "
                "policy/review.md#review-record"), None
    if None in chains:
        return None, None
    return None, ["\n".join(_record_fields(post.body).get("Proofs", "") for post in chain)
                  for chain in chains]


def _named(full_names: set[str], text: str) -> set[str]:
    """The `full_names` that a whole name in `text` denotes: in full, or by trailing components
    that fit only one of them."""
    named = set()
    for token in re.findall(r"[\w'!?.«»]+", text):
        token = token.strip(".").removeprefix("_root_.")
        # The punctuation may be the sentence's, when no name is written with it.
        for mention in (token, token.rstrip("!?."), token.strip("'"), token.removesuffix("'s")):
            fits = ({mention} if mention in full_names else
                    {name for name in full_names if name.endswith("." + mention)})
            if fits:
                named |= fits if len(fits) == 1 else set()
                break
    return named


def unnamed_proofs_refusal(owner: str, name: str, number: int, sha: str,
                           answers: list[str]) -> str | None:
    """Why no text in `answers` names each long proof the PR adds or lengthens (see `_named`)."""
    proofs = pr_long_proofs(owner, name, number, sha)
    full_names = {row["full_name"] for row in proofs}
    unnamed = [full_names - _named(full_names, answer) for answer in answers]
    if not all(unnamed):
        return None
    rows = [row for row in proofs if row["full_name"] in unnamed[0]]
    listed = ", ".join(f"`{row['full_name']}` ({row['body_lines']} lines)" for row in rows[:10])
    more = f" and {len(rows) - 10} more" if len(rows) > 10 else ""
    return (f"the `Proofs:` answer does not name {listed}{more}; see "
            "policy/review.md#review-record")


def pr_long_proofs(owner: str, name: str, number: int, sha: str) -> list[dict]:
    """The rows of `proof_lengths.long_proofs` for the PR's files at its merge base and `sha`."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    try:
        import proof_lengths
    except ImportError as error:
        raise GhError("cannot measure the proof lengths without `scripts/proof_lengths.py`") from error

    def gh(*args: str) -> str:
        result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
        if result.returncode != 0:
            raise GhError(result.stderr.strip() or result.stdout.strip())
        return result.stdout

    def source(path: str, ref: str) -> str:
        return gh("-H", "Accept: application/vnd.github.raw+json",
                  f"repos/{owner}/{name}/contents/{quote(path)}?ref={ref}")

    base, old, new = None, {}, {}
    try:
        for item in gh_rest_items(f"repos/{owner}/{name}/pulls/{number}/files?per_page=100"):
            path, status = item["filename"], item["status"]
            before = item.get("previous_filename") or path
            if (status != "added" and item["changes"] and before.startswith("CslibFrontier/")
                    and before.endswith(".lean")):
                base = base or gh(f"repos/{owner}/{name}/compare/main...{sha}?per_page=1",
                                  "--jq", ".merge_base_commit.sha").strip()
                old[before] = source(before, base)
            if (status != "removed" and item["changes"]
                    and path.startswith("CslibFrontier/") and path.endswith(".lean")):
                new[path] = source(path, sha)
        return proof_lengths.long_proofs(old, new)
    except (AttributeError, KeyError, TypeError) as error:
        raise GhError("GitHub returned a malformed file entry") from error
    except ValueError as error:
        raise GhError(f"cannot measure the proof lengths: {error}") from error


def changes_library(owner: str, name: str, number: int) -> bool:
    """Whether the PR adds, changes, moves or removes a module under `CslibFrontier/`."""
    files = gh_rest_items(f"repos/{owner}/{name}/pulls/{number}/files?per_page=100")
    for item in files:
        if not isinstance(item, dict) or not isinstance(item.get("filename"), str):
            raise GhError("GitHub returned a malformed file entry")
    return any(path.startswith("CslibFrontier/") and path.endswith(".lean")
               for item in files
               for path in (item["filename"], item.get("previous_filename") or ""))


QUEUE_PREFIX_QUERY = """
query($owner: String!, $name: String!, $number: Int!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    ref(qualifiedName: "refs/heads/main") { target { oid } }
    pullRequest(number: $number) { headRefOid baseRefName state }
    mergeQueue { entries(first: 100, after: $cursor) {
      totalCount nodes { position pullRequest { number headRefOid } }
      pageInfo { endCursor hasNextPage }
    } }
  }
}"""


def dependency_refusal(owner: str, name: str, number: int) -> str | None:
    """Why the PR's `Depends-on:` lines keep it out of the queue, or `None`
    (`scripts/queue_depends.py`, imported here because that module imports this one)."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import queue_depends
    # When this file runs under another module name, `queue_depends` raises the `GhError` of the
    # `queue_pr` it imported, which `main` would not catch.
    imported_gh_error = getattr(getattr(queue_depends, "queue_pr", None), "GhError", GhError)
    try:
        return queue_depends.refusal(owner, name, number, graphql=gh_graphql)
    except GhError:
        raise
    except imported_gh_error as error:
        raise GhError(str(error)) from error


def _oid(value: str) -> str:
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("expected a full lowercase commit SHA")
    return value


def snapshot_queue_prefix(
    owner: str,
    name: str,
    number: int,
    approved: str,
    *,
    graphql: Callable[..., dict] | None = None,
) -> tuple[str, list[tuple[int, str]]]:
    """Snapshot the merge-queue entries ahead of `number`, or the whole queue for a new entry."""
    call = gh_graphql if graphql is None else graphql
    entries: list[tuple[int, str]] = []
    numbers: set[int] = set()
    cursors: set[str] = set()
    variables: dict[str, object] = dict(owner=owner, name=name, number=number)
    while True:
        repo = call(QUEUE_PREFIX_QUERY, **variables)["repository"]
        pr = repo["pullRequest"]
        if not pr or (pr["state"], pr["baseRefName"], pr["headRefOid"]) != ("OPEN", "main", approved):
            raise ValueError(f"#{number} is not an open PR targeting main at {approved}")
        page = repo["mergeQueue"]["entries"]
        snapshot = (_oid(repo["ref"]["target"]["oid"]), page["totalCount"])
        if not entries:
            main_oid, count = snapshot
        elif (main_oid, count) != snapshot:
            raise ValueError("the queue changed during pagination; retry")
        for entry in page["nodes"]:
            queued = entry["pullRequest"]
            n = queued["number"]
            if entry["position"] != len(entries) + 1 or n in numbers:
                raise ValueError("queue positions changed during pagination; retry")
            if n == number:
                return main_oid, entries
            numbers.add(n)
            entries.append((n, _oid(queued["headRefOid"])))
        if not page["pageInfo"]["hasNextPage"]:
            if len(entries) != count:
                raise ValueError("incomplete queue listing; retry")
            return main_oid, entries
        cursor = page["pageInfo"]["endCursor"]
        if not cursor or cursor in cursors:
            raise ValueError("incomplete queue listing; retry")
        variables["cursor"] = cursor
        cursors.add(cursor)


def replay_repository(root: Path | None = None) -> Path | None:
    """Locate a non-shallow Git repository for prefix replay, honoring `GIT_DIR` (including bare
    repositories), `ROOT`, and the current working directory."""
    env = {k: v for k, v in os.environ.items()
           if k not in ("GIT_ATTR_SOURCE", "GIT_CONFIG", "GIT_SHALLOW_FILE")
           and not k.startswith("GIT_TEST_")}
    if env.get("GIT_DIR"):
        git_dir = Path(env["GIT_DIR"])
        if not git_dir.is_absolute():
            env["GIT_DIR"] = str((Path.cwd() / git_dir).resolve())
        candidates = [root] if root is not None else [Path.cwd()]
    elif root is not None:
        candidates = [root]
    else:
        candidates = [ROOT, Path.cwd()]
    seen: set[str] = set()
    for candidate in candidates:
        key = str(candidate)
        if key in seen or not candidate.exists():
            continue
        seen.add(key)
        probe = subprocess.run(
            ["git", "-c", "core.commitGraph=false", "-C", key,
             "rev-parse", "--is-shallow-repository"],
            capture_output=True, text=True, env=env,
        )
        if probe.returncode == 0 and probe.stdout.strip() == "false":
            return candidate
    return None


def _format_hub_hits(hits: list[tuple[str, int]], limit: int = 3) -> str:
    shown = [f"`{rel}` ({trans:,} transitive importers)" for rel, trans in hits[:limit]]
    if len(hits) > limit:
        shown.append(f"and {len(hits) - limit} more")
    return ", ".join(shown)


def _modified_library_paths(cr_mod, repo_dir: Path, base: str, sha: str) -> list[str]:
    """`CslibFrontier/*.lean` paths that `sha` modifies or deletes since its merge base with `base`."""
    diff = cr_mod.git(
        repo_dir, "diff", "--no-ext-diff", "--no-renames", "--diff-filter=MD",
        "--name-only", "-z", cr_mod.merge_base(repo_dir, base, sha), sha, "--", "CslibFrontier/",
    )
    return sorted(
        p for p in diff.stdout.decode("utf-8", "surrogateescape").split("\0") if p.endswith(".lean")
    )


def _module_name(rel: str) -> str:
    return ".".join(Path(rel).with_suffix("").parts)


def _evaluate_hub_impact(
    repo_dir: Path,
    base: str,
    sha: str,
    entries: list[tuple[int, str]],
    number: int,
    *,
    cr_mod,
    root: Path | None = None,
    hold_hubs: bool = False,
    allow_hub: bool = False,
) -> tuple[str | None, str | None]:
    """Check whether `sha` modifies high-fan-in `CslibFrontier/` modules behind queue `entries`.

    Returns `(refusal, notice)`. `--hold-hubs` refuses a hub PR behind any entry, and fails closed
    whenever `sha` modifies existing `CslibFrontier/*.lean` modules and fan-in cannot be verified.
    Otherwise, while more than `HUB_PACING_DEPTH` entries are ahead and `allow_hub` is unset, a hub
    PR is refused when it adds at least the hub threshold of modules to the union of the modules
    the entries ahead rebuild, and gets a note when that cannot be verified. A hub PR that is not
    refused gets an advisory notice.
    """
    ahead = ", ".join(f"#{n}" for n, _ in entries)
    pace = not hold_hubs and not allow_hub and len(entries) > HUB_PACING_DEPTH

    def unverified(reason: str) -> tuple[str | None, str | None]:
        if hold_hubs:
            return f"--hold-hubs {reason}; run from a full checkout of current `main` or omit it.", None
        if pace:
            return None, (f"Note: hub pacing {reason}, so #{number} was queued behind "
                          f"{len(entries)} entries without checking its rebuild cone.")
        return None, None

    for oid in (base, sha):
        if cr_mod.git(repo_dir, "cat-file", "-e", f"{oid}^{{commit}}", ok=(0, 1, 128)).returncode:
            return unverified(f"could not inspect commit {oid[:12]} in {repo_dir}")
    try:
        modified = _modified_library_paths(cr_mod, repo_dir, base, sha)
    except cr_mod.GitError as error:
        return unverified(f"could not diff {sha[:12]} against {base[:12]}: {error}")
    if not modified:
        return None, None
    scan_root = (
        repo_dir if (repo_dir / "CslibFrontier").is_dir()
        else (ROOT if root is None and (ROOT / "CslibFrontier").is_dir() else None)
    )
    try:
        import check_hub_impact
    except ImportError:
        check_hub_impact = None
    if scan_root is None or check_hub_impact is None:
        return unverified("needs a local `CslibFrontier/` checkout and `scripts/check_hub_impact.py`")
    try:
        graph, _total = check_hub_impact.build_reverse_graph(scan_root)
    except OSError as error:
        return unverified(f"could not scan `CslibFrontier/` imports: {error}")
    threshold = check_hub_impact.DEFAULT_THRESHOLD
    high_threshold = getattr(check_hub_impact, "HIGH_THRESHOLD", 2000)
    cones: dict[str, set[str]] = {}

    def rebuilds(mod: str) -> set[str]:
        if mod not in cones:
            cones[mod] = check_hub_impact.rebuilt_importers(graph, mod) | {mod}
        return cones[mod]

    hits: list[tuple[str, int]] = []
    own: set[str] = set()
    for rel in modified:
        target = scan_root / rel
        if not target.is_file() or target.is_symlink():
            if (hold_hubs or pace) and not cr_mod.git(
                repo_dir, "cat-file", "-e", f"{base}:{rel}", ok=(0, 1, 128)
            ).returncode:
                return unverified(f"needs `{scan_root}` updated to current `main` "
                                  f"(`{rel}` is missing or symlinked locally)")
            continue
        cone = rebuilds(_module_name(rel))
        own |= cone
        if len(cone) - 1 >= threshold:
            hits.append((rel, len(cone) - 1))
    if not hits:
        return None, None
    hits.sort(key=lambda item: (-item[1], item[0]))
    summary = _format_hub_hits(hits)
    if hold_hubs:
        return (
            f"modifies high-fan-in hub module(s) ({summary}) while merge queue has entries ahead "
            f"({ahead}); wait for the queue to clear or omit --hold-hubs.",
            None,
        )
    # Every group build behind an entry rebuilds that entry's modules too, so what this PR costs
    # the queue is the part of its rebuild set that the entries ahead do not already rebuild.
    queued: set[str] = set()
    for _, entry_sha in entries:
        for rel in _modified_library_paths(cr_mod, repo_dir, base, entry_sha):
            queued |= rebuilds(_module_name(rel))
    added = len(own - queued)
    cost = (f"it adds {added:,} module{'' if added == 1 else 's'} to the {len(queued):,} that the "
            f"{len(entries)} entries ahead already rebuild")
    if pace and added >= threshold:
        return (
            f"modifies high-fan-in hub module(s) ({summary}) and {cost}; a hub PR waits while more "
            f"than {HUB_PACING_DEPTH} entries are ahead, because every later group build rebuilds "
            "its modules until it lands. Rerun when the queue is shorter, or pass --allow-hub to "
            "queue it now.",
            None,
        )
    severity = "Warning" if hits[0][1] >= high_threshold else "Note"
    notice = (
        f"{severity}: #{number} modifies high-fan-in hub module(s) ({summary}) with active queue "
        f"entries ahead ({ahead}); {cost}. Sequence broad hub refactors so trailing PRs do not "
        "stall behind cold rebuilds."
    )
    return None, notice


def check_queue_prefix(
    owner: str,
    name: str,
    number: int,
    sha: str,
    root: Path | None = None,
    before_replay: Callable[[], None] | None = None,
    hold_hubs: bool = False,
    on_hub_notice: Callable[[str], None] | None = None,
    allow_hub: bool = False,
) -> str | None:
    """Replay any merge-queue entries ahead of `number`.

    Returns `None` when the queue ahead of `number` is empty or merges cleanly, and returns a
    refusal description when the replay conflicts, when hub pacing or `--hold-hubs` blocks a
    high-fan-in hub PR behind active queue entries (`_evaluate_hub_impact`), or when non-empty queue
    entries cannot be replayed automatically (missing helper scripts or no full local Git
    repository).
    """
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    try:
        import queue_status
    except ImportError:
        queue_status = None
    imported_gh_error = (
        getattr(getattr(queue_status, "queue_pr", None), "GhError", GhError)
        if queue_status is not None else GhError
    )
    git_error = queue_status.cr.GitError if queue_status is not None else ()
    try:
        if queue_status is not None:
            base, entries = queue_status.prefix(owner, name, number, sha, graphql=gh_graphql)
        else:
            base, entries = snapshot_queue_prefix(owner, name, number, sha, graphql=gh_graphql)
        if not entries:
            return None
        if before_replay is not None:
            before_replay()
        ahead = ", ".join(f"#{n}" for n, _ in entries)
        repo_dir = replay_repository(root)
        if queue_status is None or repo_dir is None:
            return (f"merge queue has entries ahead ({ahead}) and automatic prefix replay needs "
                    "`scripts/queue_status.py` and a full Git repository (or `GIT_DIR`); run "
                    f"`python3 scripts/queue_status.py prefix {number} {sha}` from a full clone "
                    "or wait for the queue to clear.")
        env_patch = {}
        if os.environ.get("GIT_DIR") and not Path(os.environ["GIT_DIR"]).is_absolute():
            env_patch["GIT_DIR"] = str((Path.cwd() / os.environ["GIT_DIR"]).resolve())
        old_git_dir = os.environ.get("GIT_DIR")
        hub_refusal, hub_notice = None, None
        try:
            if env_patch:
                os.environ["GIT_DIR"] = env_patch["GIT_DIR"]
            queue_status.fetch_objects(
                repo_dir, f"{owner}/{name}", [base, sha, *(queued_sha for _, queued_sha in entries)]
            )
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                rc = queue_status.check_prefix(repo_dir, base, entries, sha)
            if rc == 0:
                hub_refusal, hub_notice = _evaluate_hub_impact(
                    repo_dir, base, sha, entries, number,
                    cr_mod=queue_status.cr, root=root, hold_hubs=hold_hubs, allow_hub=allow_hub,
                )
        finally:
            if env_patch:
                if old_git_dir is None:
                    os.environ.pop("GIT_DIR", None)
                else:
                    os.environ["GIT_DIR"] = old_git_dir
        if rc == 0 and hub_refusal is not None:
            return hub_refusal
        if rc == 0 and queue_status.prefix(owner, name, number, sha,
                                           graphql=gh_graphql) != (base, entries):
            return "the merge queue changed during prefix replay; rerun the helper."
    except GhError:
        raise
    except imported_gh_error as error:
        raise GhError(str(error)) from error
    except (KeyError, TypeError, OSError, ValueError, subprocess.SubprocessError,
            git_error) as error:
        raise GhError(f"merge-queue prefix check failed: {error}") from error
    if rc == 0:
        if hub_notice is not None and on_hub_notice is not None:
            on_hub_notice(hub_notice)
        return None
    details = " ".join(line.strip() for line in output.getvalue().splitlines() if line.strip())
    return (f"{details}; wait for the conflicting queue entry to land or leave the queue, "
            "then rerun.")


def freeze_check(owner: str, name: str, number: int) -> tuple[str | None, bool]:
    """`(refusal, holds)`: why a queue freeze keeps `number` out, if one does, and whether
    `number` itself holds a freeze in force (`scripts/queue_freeze.py`). Leases are judged at
    the time the freeze records have been read, not at an earlier one."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import queue_freeze
    # Run as a script or loaded under another name, this module is not the `queue_pr` that
    # `queue_freeze` imports, and neither is its `GhError`.
    try:
        freezes = queue_freeze.active_freezes(owner, name)
    except GhError:
        raise
    except queue_freeze.GhError as error:
        raise GhError(str(error)) from error
    return queue_freeze.refusal(freezes, number), queue_freeze.holds(freezes, number)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=int, help="pull request number")
    parser.add_argument("sha", help="the full approved head commit")
    parser.add_argument("--reviewer", metavar="ID",
                        help="your reviewer ID, so that your own review claim does not block")
    parser.add_argument("--wait", type=float, default=0, metavar="MINUTES",
                        help="wait this long for running required checks (default 0)")
    hubs = parser.add_mutually_exclusive_group()
    hubs.add_argument("--hold-hubs", action="store_true",
                      help="refuse to enqueue when active queue entries are ahead and the PR "
                           "modifies a high-fan-in CslibFrontier hub (>= 500 importers)")
    hubs.add_argument("--allow-hub", action="store_true",
                      help=f"enqueue a hub PR even when more than {HUB_PACING_DEPTH} entries are "
                           "ahead (default: refuse when it adds >= 500 modules to their rebuilds)")
    parser.add_argument("--jump", action="store_true",
                        help="enqueue at the front of the queue; only for the PR that holds a "
                             "queue freeze (scripts/queue_freeze.py)")
    parser.add_argument("--repo", default=REPO, help=f"OWNER/NAME (default {REPO})")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[0-9a-f]{40}", args.sha):
        parser.error("SHA must be the full 40-character commit hash")
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.reviewer is not None and not re.fullmatch(r"[A-Za-z0-9_.-]+(?:\[bot\])?",
                                                      args.reviewer):
        parser.error(
            "--reviewer must be an ID of letters, digits, '.', '_' or '-' (with optional `[bot]`)"
        )
    owner, name = args.repo.split("/", 1)
    deadline = time.monotonic() + 60 * args.wait
    retries = MERGEABLE_RETRIES
    discussion = None
    try:
        while True:
            pr = fetch_pr(owner, name, args.pr)
            status, reasons = assess(pr, args.sha)
            if status != "pending":
                break
            if pr["mergeable"] == "UNKNOWN" and retries > 0:
                retries -= 1
                delay = MERGEABLE_SECONDS
            elif time.monotonic() < deadline:
                delay = POLL_SECONDS
            else:
                break
            if discussion is None:
                discussion = fetch_discussion(pr["id"])
            time.sleep(delay)
        if (estimate := queue_estimate(pr, args.pr)) is not None:
            print(estimate)
        if status == "queued":
            entry = pr["mergeQueueEntry"]
            print(f"#{args.pr} is already queued at {args.sha[:12]} "
                  f"(position {entry['position']}, {entry['state'].lower()}).")
            if args.jump and entry["position"] != 1:
                print("--jump does not move an entry that is already queued; remove it from the "
                      "queue and rerun to enqueue it at the front.")
            return 0
        if status != "ready":
            verb = "not queued yet" if status == "pending" else "not queued"
            print(f"#{args.pr} {verb}: " + "; ".join(reasons) + ".")
            return 1

        def snapshot_before_replay() -> None:
            nonlocal discussion
            if discussion is None:
                discussion = fetch_discussion(pr["id"])

        frozen, holds_freeze = freeze_check(owner, name, args.pr)
        if frozen is None and args.jump and not holds_freeze:
            frozen = ("`--jump` is only for the pull request that holds a queue freeze "
                      "(scripts/queue_freeze.py); queue it without `--jump`")
        if frozen is not None:
            print(f"#{args.pr} not queued: {frozen}.")
            return 1
        notices: list[str] = []
        # With `--jump` nothing is ahead of the new entry, so there is no prefix to replay and
        # no hub pacing: the entries it passes are rebuilt behind it, and GitHub removes any that
        # no longer merge or build (policy/review.md, "Queue freeze").
        conflict = None if args.jump else check_queue_prefix(
            owner, name, args.pr, args.sha, before_replay=snapshot_before_replay,
            hold_hubs=args.hold_hubs, on_hub_notice=notices.append, allow_hub=args.allow_hub)
        if conflict is not None:
            print(f"#{args.pr} not queued: {conflict}")
            return 1
        if discussion is not None and fetch_discussion(pr["id"]) != discussion:
            print(f"#{args.pr} not queued: its review discussion changed while waiting; "
                  "reread the PR and any review holds, then rerun the helper.")
            return 1
        posts, now = fetch_review_posts(owner, name, args.pr), utc_now()
        refusals, advisories = review_record_check(
            posts, args.sha, now=now, reviewer=args.reviewer,
            since=pr["commits"]["nodes"][0]["commit"]["committedDate"])
        if now.strftime("%Y-%m-%dT%H:%M:%SZ") >= RECORD_REQUIRED_SINCE:
            missing, answers = read_record(posts, args.sha)
            if answers is not None:
                missing = unnamed_proofs_refusal(owner, name, args.pr, args.sha, answers)
                if missing is not None:
                    refusals.append(missing)
            elif missing is not None and changes_library(owner, name, args.pr):
                refusals.append(missing)
        # Read here, at the last gate before the mutation, so that a line added to the
        # description at any earlier point of this run is seen.
        if (waiting := dependency_refusal(owner, name, args.pr)) is not None:
            refusals.append(waiting)
        if advisories:
            print(f"Advisory: comments since the approval of {args.sha[:12]} mention a hold "
                  "that is not a HOLD line; check that none is still in force:")
            for advisory in advisories:
                print(f"  {advisory}")
        if ignored := ignored_records(posts):
            print("Advisory: review records count only from accounts with write access "
                  "(policy/review.md#verdicts-claims-and-holds); these were ignored:")
            for line in ignored[-IGNORED_SHOWN:]:
                print(f"  {line}")
            if len(ignored) > IGNORED_SHOWN:
                print(f"  ... and {len(ignored) - IGNORED_SHOWN} earlier")
        # Read again: a freeze can start, end, lapse or change hands while the prefix is replayed
        # and the review records are read. This is the last read before the mutation.
        frozen, holds_freeze = freeze_check(owner, name, args.pr)
        if frozen is not None:
            refusals.append(frozen)
        if args.jump and not holds_freeze:
            refusals.append("this pull request no longer holds a queue freeze, which `--jump` "
                            "requires")
        if refusals:
            print(f"#{args.pr} not queued: " + "; ".join(refusals) + ".")
            return 1
        entry = (gh_graphql(ENQUEUE_JUMP if args.jump else ENQUEUE, id=pr["id"],
                            sha=args.sha).get("enqueuePullRequest") or {}).get("mergeQueueEntry")
    except GhError as error:
        print(f"queue_pr: {error}", file=sys.stderr)
        return 2
    if entry is None:
        print(f"queue_pr: GitHub returned no queue entry for #{args.pr}; check its state",
              file=sys.stderr)
        return 2
    print(f"#{args.pr} queued at {args.sha[:12]} (position {entry['position']}).")
    for notice in notices:
        print(notice)
    return 0


if __name__ == "__main__":
    sys.exit(main())
