#!/usr/bin/env python3
"""Find open pull requests that need review, queueing or other tender action.

Usage: python3 scripts/tender_report.py [--pr N ...] [--source-checks | --actions] [--json] [--jobs 4]
                                        [--repo OWNER/NAME]
       python3 scripts/tender_report.py --share [--days 7] [--ref origin/main] [--json]

`--share` instead prints an advisory, title-based per-author proxy for the improvement share
([policy/workflow.md](../policy/workflow.md#improvement-share)) from local Git history, without
REST calls: of the commits on `--ref`'s first-parent history in the last `--days` days, how many
have a `refactor`, `perf` or `style` title prefix. Because squash merges record only the Git author
display name and titles do not verify improvement evidence, a shared account combines its fleets
and the output is strictly advisory (not a gate). Authors with at least ten merges and a proxy
share below one in five are noted. Fetch first; a stale `--ref` gives a stale count.

With `--actions`, show one advisory assignment per non-draft PR, including open change
requests. It adds one GraphQL call per 40 heads. JSON retains the underlying classifications.
An unavailable or truncated check snapshot cannot promote a head to review or queueing.

Read-only: it never comments, queues, pushes or restacks. It reads each open non-draft PR's
timeline (comments, submitted reviews, pushes, base changes and merge-queue events) through the
REST API, checks open draft PRs for author-posted `RELEASED` lines, and on full scans checks the
health of the `bump/next` branch, reporting:

* **bump/next health**: whether the open `"ci: bump/next needs attention"` tracking issue exists,
  its age, the latest `lean_action_ci.yml` status on `bump/next`, and the failing module count
  (parsed from the tracking issue marker/digest or, as a fallback, from the failed `lean-checks`
  job log), so tenders spot upgrade breakage immediately.

* **Needs review**: ready, unqueued PRs whose exact current head has neither a recorded verdict
  nor a live review claim. Active holds, possible free-text holds from accounts with write access,
  and heads above a blocked or unverified stack root appear under **Review deferred**. Recheck the
  live head and thread before claiming.
* **Ready to queue**: approved at the exact current head (a submitted approving review on that
  commit, or a verdict line `**APPROVE** at <sha>` naming it), with no request for changes after
  that approval; based on `main` and not retargeted since the approval; the required checks
  (`queue_pr.REQUIRED_CHECKS`) succeeded at the head; GitHub reports it mergeable; not a draft;
  not in the merge queue; no unreleased `HOLD` line whose `until` is still ahead; and no
  free-text hold found (`gh_records.free_text_holds`). Each row prints the `queue_pr.py` command
  for a non-author to run from a trusted checkout of current `main` after reading the PR.
* **Needs a human-readable check**: otherwise ready, but with likely free-text hold wording
  (including an explicit wait for human review, or any mention of queueing, sequencing or waiting after
  the approval, such as another coordinator's sequencing note), an expired unswept `HOLD` line, a
  `HOLD-RELEASED` line from someone other than a hold's owner, a review `CLAIM` still in its lease,
  an unanswered `REQUEST_CHANGES` at the head from another reviewer, or an approval of the head
  that is not a verdict line naming a non-author reviewer. This section also flags a passing
  `lean-checks` attempt that started before the latest pin change on the live `main` branch.
  Fetch `main` in a full checkout to enable that advisory. A later start date alone cannot
  establish which pins were tested.
* **Primary-source checks needed**: open, non-draft, unqueued PRs without an uncleared
  `REQUEST_CHANGES` at the current head that carry an active `HOLD` awaiting a separate
  non-author / outside-fleet primary-source check (excluding `ci-wait`, CI `source-checks`
  waits, maintainer workflow/meta approvals, and completed source checks awaiting author edits).
  Lists PR, author login (so outside fleets can filter `author != <login>`), head SHA, hold
  owner/expiry, status (`only blocker` vs. other blockers), and reason. `--source-checks`
  renders only this queue and skips unrelated checks to save REST calls.
* **Approved at the head, not ready**: an active `HOLD`, required checks pending or failed,
  a conflict, mergeability not yet computed, or a base other than `main`.
* **Restack candidates**: approved PRs whose lower PR has landed (the base branch's PR merged, or
  the PR was retargeted after its approval) and whose head is unchanged (restack it, then run
  `scripts/check_restack.py`), and approved PRs whose head moved after the approval (run
  `scripts/check_restack.py <approved> <current>` before anyone queues the new head).
* **Declared dependencies**: open PRs (draft or ready) whose description has `Depends-on: #N`
  lines (`scripts/queue_depends.py`; policy/review.md, "Declared dependencies"), split into those
  whose named PRs have all merged into the same base, which a non-author may queue once the PR
  is approved at its head and appears under **Ready to queue**, and those still waiting, with the
  reason for each. An approved PR that is still waiting is listed under **Approved at the head,
  not ready**, since `queue_pr.py` would refuse it.
* **Expired HOLD lines** that no release line answered, for a coordinator to sweep after
  checking that the condition no longer applies or that the owner was notified.
* **Expired review CLAIMs with no verdict** after them.
* **Released to coordinators**: open PRs (draft or ready) whose PR author posted
  `RELEASED by=<id> reason=<text>` with no later authorized `TAKEOVER by=<id>` (from a repository
  collaborator, member or owner, or from the returning PR author), for a coordinator to take over
  (policy/review.md, Release). Any unverified `TAKEOVER` line is noted rather than clearing the
  release.

The approval, holds and claims are read from PR bodies, comments and review bodies, not inline
review comments or linked issues, and only in posts from GitHub accounts with write access to the
repository: a verdict, hold, claim or release from any other account counts for nothing. A PR that
is otherwise ready but carries such lines is listed under the human-readable check, naming the
accounts. "Approved" means agent or human review recorded in the PR; the
report does not judge whether the review was sufficient, and the queueing reviewer still rereads
the discussion. Mergeability is GitHub's cached answer for the current base.

Cost: about one REST call per open PR (two for long timelines), two per approved candidate,
and one lookup of live `main` plus one per otherwise ready candidate when that tip is available
locally. Also one per closed PR that a `Depends-on:` line names and one per posting account
(GitHub answers that permission lookup only for a caller with write access). On full scans
(without `--pr`), the `bump/next` health check adds 2–5 REST calls (1 GitHub Search API call for
the open tracking issue, 1 Actions workflow-runs lookup, plus up to 1 issue-comments call, 1
failed-run jobs lookup, and 1 `actions/jobs/{id}/logs` download when needed). It refuses to start
with fewer than `--min-remaining` REST calls left.
Exit status: 0 when the report was produced, 2 when GitHub could not be read.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable
from dataclasses import dataclass, field
from datetime import datetime, timedelta
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bump_next  # noqa: E402
import gh_records as gr  # noqa: E402
import queue_depends  # noqa: E402
from queue_pr import REQUIRED_CHECKS, check_state, failed_other_checks, supersedes  # noqa: E402
from stale_notices import request_unanswered  # noqa: E402

APPROVED_WORD = re.compile(r"\bAPPROVED?\b")
AUTHOR_ID = re.compile(r"^[ \t]*`([A-Za-z0-9][\w.\-/@]*)`")
TRUSTED = "/path/to/trusted-main"
ROOT = Path(__file__).resolve().parents[1]
# The improvement share of policy/workflow.md#improvement-share.
IMPROVEMENT_TYPES = frozenset({"refactor", "perf", "style"})
SHARE_FLOOR = 5  # at least one improvement in every SHARE_FLOOR merges
SHARE_EXEMPT_BELOW = 10  # merges in the window
TITLE_TYPE = re.compile(r"(\w+)(?:\([^)]*\))?!?:")
BUMP_NEXT_MARKER_CI = re.compile(r"\bci:(\d+):[0-9a-f]+\b")
BUMP_NEXT_FAILING_COUNT = re.compile(
    r"(?:\*\*)?(\d+)\s+failing\s+module(?:s|\(s\))?(?:\*\*)?", re.IGNORECASE
)
BUMP_NEXT_ISSUE_SEARCH_FMT = (
    "search/issues?q=repo:{repo}+is:issue+is:open+in:title+"
    "%22ci:+bump/next+needs+attention%22&per_page=10"
)
BUMP_NEXT_RUNS_FMT = (
    "repos/{repo}/actions/workflows/lean_action_ci.yml/runs?branch=bump/next&per_page=5"
)
# Active HOLD reasons indicating a pending independent / outside-fleet primary-source check,
# distinct from CI `source-checks` waits, maintainer approvals, or author-fix holds.
_AWAITING_AUTHOR = re.compile(
    r"\b(?:await(?:s|ing)?|waiting[\s-]+(?:for|on)|needs?)[\s-]+(?:the[\s-]+)?author\b",
    re.IGNORECASE,
)
_SOURCE_CHECK_RESULT_OR_FIX = re.compile(
    r"\b(?:(?:(?:(?:primary|independent|separate|delta)[\s-]+)?source"
    r"|outside[\s-]+(?:authoring[\s-]+)?fleet(?:[\s-]+(?:primary[\s-]+)?source)?)"
    r"[\s-]+(?:delta[\s-]+)?(?:check|verif\w*)[\s-]+"
    r"(?:in\s+#issuecomment-\d+\s+(?:found|requested\b[^;]*\bcorrections?)|"
    r"reference|confirm\w*|found|report\w*|identif\w*|fail\w*|"
    r"posted|record\w*|complet\w*|reject\w*|passed|cleared)"
    r"|(?:await(?:s|ing)?|waiting[\s-]+(?:for|on)|needs?)[\s-]+(?:the[\s-]+)?"
    r"(?:corrected|removal|maintainer|fix\w*|update\w*|revision))\b",
    re.IGNORECASE,
)
_SOURCE_CHECK_PENDING = re.compile(
    r"\b(?:"
    r"(?:await(?:s|ing)?|pending|need(?:s|ed)?|require(?:s|d)?|waiting[\s-]+(?:for|on))"
    r"[\s-]+(?:[A-Za-z0-9_/]+[\s-]+){0,6}"
    r"(?:(?:primary[\s-]+)?source[\s-]+(?:delta[\s-]+)?(?:check(?!s\b)|review|verif\w*)"
    r"|outside[\s-]+(?:authoring[\s-]+)?fleet[\s-]+(?:(?:primary[\s-]+)?source[\s-]+)?"
    r"(?:delta[\s-]+)?(?:check(?!s\b)|verif\w*))"
    r"|outside[\s-]+(?:authoring[\s-]+)?fleet[\s-]+(?:(?:primary[\s-]+)?source[\s-]+)?"
    r"(?:delta[\s-]+)?(?:check(?!s\b)|verif\w*)"
    r"|(?:(?:separate|independent|non[\s-]+author)[\s-]+){1,3}"
    r"(?:primary[\s-]+)?source[\s-]+(?:delta[\s-]+)?(?:check(?!s\b)|verif\w*)"
    r")\b"
    r"|^(?:delta[\s-]+)?primary[\s-]+source[\s-]+(?:delta[\s-]+)?"
    r"(?:check(?!s\b)|review|verif\w*)\b",
    re.IGNORECASE,
)


def is_primary_source_hold(hold: gr.Hold) -> bool:
    """Whether a `HOLD` is waiting on a separate/outside-fleet primary-source check."""
    if gr.is_ci_wait_owner(hold.owner):
        return False
    text = hold.reason.strip().strip("\"'")
    if not text or _AWAITING_AUTHOR.search(text):
        return False
    for clause in re.split(r"[;\n]+", text):
        clause = clause.strip()
        if not clause or _SOURCE_CHECK_RESULT_OR_FIX.search(clause):
            continue
        if _SOURCE_CHECK_PENDING.search(clause):
            return True
    return False


def improvement_share(log: str) -> list[dict]:
    """Tally `author<TAB>subject` lines into an advisory title-based per-author proxy."""
    counts: dict[str, list[int]] = {}
    for line in log.splitlines():
        author, _, subject = line.partition("\t")
        if not subject:
            continue
        kind = TITLE_TYPE.match(subject)
        tally = counts.setdefault(author, [0, 0])
        tally[0] += 1
        tally[1] += bool(kind and kind.group(1) in IMPROVEMENT_TYPES)
    return sorted(({"author": author, "merged": merged, "improvements": improved,
                    "below": merged >= SHARE_EXEMPT_BELOW and SHARE_FLOOR * improved < merged}
                   for author, (merged, improved) in counts.items()),
                  key=lambda row: (-row["merged"], row["author"]))


def render_share(rows: list[dict], ref: str, days: int) -> str:
    out = [
        f"# Advisory improvement-share proxy on `{ref}` over the last {days} days",
        "",
        "Advisory, title-based per-author proxy only: groups by Git author display name "
        "(combining fleets on a shared account) and counts `refactor`/`perf`/`style` title "
        "prefixes without verifying improvement evidence. Authors with fewer than "
        f"{SHARE_EXEMPT_BELOW} merges are exempt.",
        "",
        "| Author | Merged | Title-matched | Share | Advisory |",
        "|---|---:|---:|---:|---|",
    ]
    out += [f"| {gr.markdown_cell(r['author'])} | {r['merged']} | {r['improvements']} | "
            f"{100 * r['improvements'] // r['merged']}% | "
            f"{'proxy below one in five' if r['below'] else ''} |"
            for r in rows]
    return "\n".join(out)


@dataclass
class Analysis:
    """What a PR's timeline says about its approval, holds and claims."""

    pr: dict
    posts: list[gr.Post]
    current_verdicts: list[gr.Verdict]
    approval: gr.Verdict | None
    at_head: bool
    holds: list[gr.Hold]
    claims: list[gr.Claim]
    free_text: list[tuple[gr.Post, str]]
    other_approval: gr.Post | None
    queued: bool
    retargeted: datetime | None  # the last base change after the approval
    notes: list[str] = field(default_factory=list)

    @property
    def number(self) -> int:
        return self.pr["number"]

    @property
    def head(self) -> str:
        return self.pr["head"]["sha"]

    def active_claims(self, now: datetime) -> list[gr.Claim]:
        return [c for c in self.claims
                if c.head == self.head and c.ended_by is None and c.expires > now]


def other_approval(items: list[gr.Post], head: str) -> gr.Post | None:
    """A later post approving `head` in words other than a verdict line (outside fenced blocks)."""
    if not head:
        return None
    last_verdict = max((v.post.seq for v in gr.verdicts(items)), default=-1)
    for post in reversed(items):
        if post.seq <= last_verdict or post.kind == "body":
            break
        if not post.writer:
            continue
        unfenced = "\n".join(line for _, line in post.unfenced_lines())
        if APPROVED_WORD.search(unfenced) and (head in unfenced or head[:12] in unfenced):
            return post
    return None


def _request_cleared(pr: dict, request: gr.Verdict, later_verdicts: Iterable[gr.Verdict]) -> bool:
    """Whether a later non-author approval clears `request` (same reviewer or `Supersedes:`)."""
    return any(
        later.decision == "APPROVE"
        and later.post.when > request.post.when
        and not author_approval_reason(pr, later)
        and ((bool(request.reviewer) and later.reviewer == request.reviewer)
             or supersedes(later.post.body, request.reviewer or None))
        for later in later_verdicts
    )


def open_requests(a: Analysis) -> list[gr.Verdict]:
    """Unresolved requests in discussion order on this exact head."""
    return [v for i, v in enumerate(a.current_verdicts)
            if v.decision == "REQUEST_CHANGES"
            and not _request_cleared(a.pr, v, a.current_verdicts[i + 1:])]


def author_approval_reason(pr: dict, approval: gr.Verdict) -> str:
    """Explain a known self-approval, including identity on a shared account."""
    pr_author = ((pr.get("user") or {}).get("login") or "").strip().lower()
    if approval.formal:
        if pr_author and approval.post.author.lower() == pr_author:
            return f"is by the PR author (`{approval.post.author}`)"
        return ""
    first_body = next((line for line in (pr.get("body") or "").splitlines() if line.strip()), "")
    body_agent = match.group(1).lower() if (match := AUTHOR_ID.match(first_body)) else ""
    if approval.reviewer and approval.reviewer.lower() in (pr_author, body_agent):
        return f"names the PR author (`{approval.reviewer}`)"
    return ""


def analyze(pr: dict, events: list[dict], can_write, maintainer: str = gr.MAINTAINER) -> Analysis:
    """Read the PR's records; `can_write` says which accounts' records count (`gr.posts`)."""
    items = gr.posts(pr, events, can_write)
    approval = gr.current_approval(items)
    head = pr["head"]["sha"]
    at_head = bool(approval and gr.sha_matches(approval.sha, head))
    changes = [t for t in gr.base_changes(events) if approval and t > approval.post.when]
    found = gr.holds(items, maintainer)
    current_verdicts = [v for v in gr.verdicts(items) if gr.sha_matches(v.sha, head)]
    analysis = Analysis(
        pr, items, current_verdicts, approval, at_head, found, gr.claims(items),
        gr.free_text_holds(items, approval.post if at_head else None, maintainer),
        None if at_head else other_approval(items, head), gr.queued(events),
        changes[-1] if changes else None)
    for hold in found:
        if not hold.released_by and hold.other_releases:
            analysis.notes.append(
                f"HOLD by `{hold.owner}` was followed by a release from "
                f"{', '.join(f'`{by}`' for by in hold.other_releases)}, not its owner")
    if ignored := gr.ignored_records(items):
        accounts = sorted({post.author or "no account" for post, _ in ignored})
        analysis.notes.append(
            f"{link(ignored[-1][0], 'review records')} from "
            f"{', '.join(f'`{account}`' for account in accounts)}, without write access, do not "
            f"count: {ignored[-1][1]}")
    if at_head and approval is not None:
        if not approval.formal and not approval.reviewer:
            analysis.notes.append(
                f"{link(approval.post, 'approval')} does not name a reviewer (`by <id>`)")
        elif reason := author_approval_reason(pr, approval):
            analysis.notes.append(f"{link(approval.post, 'approval')} {reason}")
        for verdict in open_requests(analysis):
            if verdict.reviewer:
                analysis.notes.append(
                    f"{link(verdict.post, 'REQUEST_CHANGES')} by `{verdict.reviewer}` at "
                    f"this head has no later approval from `{verdict.reviewer}` or "
                    "`Supersedes:`")
            else:
                analysis.notes.append(
                    f"{link(verdict.post, 'REQUEST_CHANGES')} at this head has no later "
                    "approval with `Supersedes:`")
    return analysis


def latest_check(runs: list[dict], name: str, app: int) -> dict | None:
    return max((r for r in runs if r.get("name") == name and (r.get("app") or {}).get("id") == app),
               key=lambda r: r.get("started_at") or "~", default=None)


def ci_state(runs: list[dict]) -> tuple[str, list[str]]:
    """`success`, `pending` or `failure` for the required checks, judged like `queue_pr.py`."""
    pending, failed = False, []
    for name, app in REQUIRED_CHECKS.items():
        latest = latest_check(runs, name, app)
        if latest is None or latest.get("status") != "completed":
            pending = True
        elif latest.get("conclusion") != "success":
            failed.append(name)
    if failed:
        return "failure", failed
    return ("pending" if pending else "success"), []


def check_runs(gh: gr.GitHub, sha: str, names: Iterable[str] = REQUIRED_CHECKS) -> list[dict]:
    runs = []
    for name in names:
        runs += gh.get_all(f"repos/{gh.repo}/commits/{sha}/check-runs?check_name={quote(name)}"
                           "&filter=all&per_page=100", "check_runs")
    return runs


def latest_pin_change(base: str) -> tuple[str, datetime] | None:
    """Read the latest pin change on the given main revision's first-parent history."""
    if not re.fullmatch(r"[0-9a-f]{40}", base):
        return None
    try:
        shallow = subprocess.check_output(["git", "rev-parse", "--is-shallow-repository"],
                                          cwd=ROOT, text=True, stderr=subprocess.DEVNULL)
        if shallow.strip() != "false":
            return None
        data = subprocess.check_output(
            ["git", "log", "--first-parent", "-1", "--format=%H %cI", base, "--",
             "lean-toolchain", "lake-manifest.json"], cwd=ROOT, text=True, stderr=subprocess.DEVNULL)
        commit, committed = data.split()
        return commit, gr.parse_time(committed)
    except (OSError, subprocess.CalledProcessError, ValueError):
        return None


def pre_pin_check(gh: gr.GitHub, head: str, pin: tuple[str, datetime]) -> str | None:
    """Flag CI evidence that started before the pin change's commit timestamp."""
    commit, committed = pin
    runs = check_runs(gh, head, ("lean-checks",))
    lean = latest_check(runs, "lean-checks", REQUIRED_CHECKS["ci-checks"])
    if not lean or lean.get("status") != "completed" or lean.get("conclusion") != "success":
        return None
    try:
        started = gr.parse_time(lean.get("started_at") or "")
    except ValueError:
        return None
    if started.tzinfo is None or started >= committed:
        return None
    return (f"passing `lean-checks` started at {gr.fmt_time(started)}, before pin change "
            f"`{gr.short(commit)}` ({gr.fmt_time(committed)}). Verify a build on the current pins.")


def mergeable(gh: gr.GitHub, number: int, sleep=time.sleep) -> bool | None:
    """GitHub's mergeability for the PR, asking once more if it is still being computed."""
    for attempt in range(2):
        value = gh.get(f"repos/{gh.repo}/pulls/{number}").get("mergeable")
        if value is not None or attempt:
            return value
        sleep(3)
    return None


def lower_pr(gh: gr.GitHub, pr: dict, open_heads: dict[str, int]) -> tuple[str, int | None]:
    """Whether the PR's base branch belongs to an `open` or `merged` PR, or is `unknown`."""
    base = pr["base"]["ref"]
    if base in open_heads:
        return "open", open_heads[base]
    owner = gh.repo.split("/")[0]
    for lower in gh.get(f"repos/{gh.repo}/pulls?state=closed&head={owner}:{quote(base, safe='')}"
                        "&per_page=100") or []:
        if lower.get("merged_at"):
            return "merged", lower["number"]
    return "unknown", None


def stack_root(pr: dict, open_pulls: dict[int, dict], open_heads: dict[str, int]) -> dict | None:
    """Follow known open lower PRs to the layer based on `main`."""
    visited = {pr["number"]}
    while (base := pr["base"]["ref"]) != "main":
        lower = open_heads.get(base)
        if lower is None or lower in visited:
            return None
        visited.add(lower)
        pr = open_pulls[lower]
    return pr


def has_stalled_change_request(a: Analysis, events: list[dict], now: datetime) -> bool:
    """Whether this stack root has an uncleared request unanswered for 48 hours."""
    return any(now - request.post.when >= timedelta(hours=48)
               and request_unanswered(a.pr, events, a.posts, request)
               for request in open_requests(a))


def dependency_states(gh: gr.GitHub, declared: dict[int, queue_depends.Declared],
                      open_pulls: dict[int, dict], queued: set[int],
                      jobs: int) -> dict[int, queue_depends.Dependency | None]:
    """The state of every pull request that a `Depends-on:` line in `declared` names: open ones
    from the listing already read, each other one from one REST call (`None` when the number is
    not a pull request)."""
    named = sorted({n for d in declared.values() for n in d.numbers})
    states: dict[int, queue_depends.Dependency | None] = {
        n: queue_depends.Dependency(n, "OPEN", open_pulls[n]["base"]["ref"], n in queued)
        for n in named if n in open_pulls}

    def closed(number: int) -> queue_depends.Dependency | None:
        try:
            found = gh.get(f"repos/{gh.repo}/pulls/{number}")
        except gr.GitHubError as error:
            if error.status == 404:  # an issue, or no such number
                return None
            raise
        if not isinstance(found, dict):
            raise gr.GitHubError(f"GitHub returned no pull request for #{number}")
        # `open` here means reopened since the listing was read.
        state = ("OPEN" if found.get("state") == "open"
                 else "MERGED" if found.get("merged_at") else "CLOSED")
        return queue_depends.Dependency(number, state, (found.get("base") or {}).get("ref", ""))

    rest = [n for n in named if n not in states]
    states.update(zip(rest, gr.parallel(closed, rest, jobs)))
    return states


def queue_command(number: int, sha: str, repo: str) -> str:
    return f"python3 {TRUSTED}/scripts/queue_pr.py {number} {sha} --repo {repo}"


def link(post: gr.Post, label: str) -> str:
    return f"[{label}]({post.url})" if post.url else label


def parse_bump_next_issue_state(posts: Iterable[dict]) -> tuple[str | None, int | None]:
    """Return `(newest_marker, failing_modules)` from trusted issue/comment posts only."""
    trusted_bodies = [
        post.get("body") or ""
        for post in posts
        if bump_next.is_trusted_issue_post(post)
    ]
    marked = [
        (marker, text)
        for text in trusted_bodies
        if text and (marker := bump_next.extract_last_marker(text, bump_next.MARKER)) is not None
    ]
    if marked:
        marker, text = marked[-1]
        if ci_match := BUMP_NEXT_MARKER_CI.search(marker):
            count = int(ci_match.group(1))
            return marker, (count if count > 0 else None)
        if count_match := BUMP_NEXT_FAILING_COUNT.search(text):
            count = int(count_match.group(1))
            return marker, (count if count > 0 else None)
        return marker, None
    for text in reversed(trusted_bodies):
        if text and (count_match := BUMP_NEXT_FAILING_COUNT.search(text)):
            count = int(count_match.group(1))
            if count > 0:
                return None, count
    return None, None


def bump_next_health(gh: gr.GitHub, now: datetime, *, fetch_log=None) -> dict:
    """Read-only summary of `bump/next`: open tracking issue, latest CI run, failing modules."""
    issue_info: dict | None = None
    ci_info: dict | None = None
    errors: list[str] = []

    try:
        found = gh.get(BUMP_NEXT_ISSUE_SEARCH_FMT.format(repo=gh.repo))
        items = (found or {}).get("items") if isinstance(found, dict) else []
        matched = next(
            (item for item in (items or [])
             if isinstance(item, dict) and item.get("title") == bump_next.ISSUE_TITLE
             and "pull_request" not in item
             and bump_next.is_trusted_issue_post(item)),
            None,
        )
        if matched is not None:
            number = matched["number"]
            created = gr.parse_time(matched["created_at"])
            posts = [matched]
            if matched.get("comments", 0) > 0:
                try:
                    comments = gh.get_all(
                        f"repos/{gh.repo}/issues/{number}/comments?per_page=100"
                    )
                    posts.extend(c for c in comments if isinstance(c, dict))
                except gr.GitHubError as error:
                    if error.status != 404:
                        errors.append(f"could not read #{number} comments: {error}")
            marker, issue_failing = parse_bump_next_issue_state(posts)
            issue_info = {
                "number": number,
                "url": matched.get("html_url", ""),
                "created_at": gr.fmt_time(created),
                "age": gr.fmt_age(now, created),
                "marker": marker,
                "failing_modules": issue_failing,
            }
    except gr.GitHubError as error:
        if error.status != 404:
            errors.append(f"could not search bump/next issue: {error}")

    try:
        runs_payload = gh.get(BUMP_NEXT_RUNS_FMT.format(repo=gh.repo))
        runs = (runs_payload or {}).get("workflow_runs") if isinstance(runs_payload, dict) else []
        valid_runs = [r for r in (runs or []) if isinstance(r, dict) and r.get("created_at")]
        dispatch_runs = [r for r in valid_runs if r.get("event") == "workflow_dispatch"]
        pool = dispatch_runs or valid_runs
        if pool:
            latest = max(pool, key=lambda r: r["created_at"])
            created = gr.parse_time(latest["created_at"])
            if latest.get("status") != "completed":
                status = "running"
            elif latest.get("conclusion") == "success":
                status = "success"
            elif latest.get("conclusion") in bump_next.FAILED:
                status = "failure"
            else:
                status = str(latest.get("conclusion") or "none")
            ci_info = {
                "id": latest.get("id"),
                "status": status,
                "conclusion": latest.get("conclusion"),
                "head": latest.get("head_sha") or "",
                "url": latest.get("html_url") or "",
                "created_at": gr.fmt_time(created),
                "age": gr.fmt_age(now, created),
            }
    except gr.GitHubError as error:
        if error.status != 404:
            errors.append(f"could not read bump/next CI runs: {error}")

    if ci_info is not None and ci_info["status"] == "success":
        failing_modules = None
    else:
        failing_modules = issue_info["failing_modules"] if issue_info is not None else None
    if (failing_modules is None and ci_info is not None
            and ci_info["status"] == "failure" and ci_info.get("id")):
        try:
            jobs_payload = gh.get(
                f"repos/{gh.repo}/actions/runs/{ci_info['id']}/jobs?per_page=100"
            )
            jobs = (jobs_payload or {}).get("jobs") if isinstance(jobs_payload, dict) else []
            lean_job = next(
                (j for j in (jobs or [])
                 if isinstance(j, dict) and j.get("name") == "lean-checks"
                 and j.get("conclusion") in bump_next.FAILED and j.get("id")),
                None,
            )
            if lean_job is not None:
                log_reader = fetch_log if fetch_log is not None else bump_next.fetch_job_log
                fetched = log_reader(gh.repo, lean_job["id"])
                if fetched is not None:
                    log_text, _ = fetched
                    parsed = bump_next.parse_lake_failures(log_text)
                    if parsed:
                        failing_modules = len(parsed)
        except (gr.GitHubError, OSError, ValueError, subprocess.SubprocessError):
            pass

    return {
        "issue": issue_info,
        "ci": ci_info,
        "failing_modules": failing_modules,
        "errors": errors,
    }


def build_report(gh: gr.GitHub, now: datetime, numbers: list[int] | None = None, jobs: int = 4,
                 maintainer: str = gr.MAINTAINER, sleep=time.sleep, *,
                 source_checks_only: bool = False, actions: bool = False) -> dict:
    pulls = gh.open_pulls()
    same_repo = [p for p in pulls
                 if (((p.get("head") or {}).get("repo") or {}).get("full_name") or "").lower()
                 == gh.repo.lower()]
    open_heads = {p["head"]["ref"]: p["number"] for p in same_repo}
    if numbers:
        wanted = set(numbers)
        scan = [p for p in pulls if p["number"] in wanted]
        missing = wanted - {p["number"] for p in scan}
        if missing:
            raise gr.GitHubError("not open: " + ", ".join(f"#{n}" for n in sorted(missing)))
        drafts = []
    else:
        scan = [p for p in pulls if not p.get("draft")]
        drafts = [] if source_checks_only else [p for p in pulls if p.get("draft")]
    scan.sort(key=lambda p: p["number"])
    drafts.sort(key=lambda p: p["number"])
    timelines = gr.parallel(lambda p: gh.timeline(p["number"]), scan + drafts, jobs)
    scan_events = {p["number"]: events for p, events in zip(scan, timelines)}
    analyses = [analyze(p, scan_events[p["number"]], gh.can_write, maintainer) for p in scan]
    draft_items = [(p, gr.posts(p, events)) for p, events in zip(drafts, timelines[len(scan):])]
    open_pulls = {p["number"]: p for p in pulls}
    scanned = {a.number: a for a in analyses}

    report = {"repo": gh.repo, "generated_at": gr.fmt_time(now),
              "scanned": len(scan) + len(drafts), "drafts_scanned": len(drafts),
              "bump_next": (bump_next_health(gh, now)
                            if not numbers and not source_checks_only else None),
              "needs_review": [], "review_deferred": [], "ready": [],
              "source_check_needed": [], "needs_check": [], "blocked": [], "restack": [],
              "expired_holds": [], "stale_claims": [], "released": [], "depends": []}
    if source_checks_only:
        dep_targets = [
            a.pr for a in analyses
            if not a.queued and not a.pr.get("draft")
            and any(h.state(now) == "active" and is_primary_source_hold(h) for h in a.holds)
        ]
    else:
        dep_targets = scan + drafts
    declared = {p["number"]: found for p in dep_targets
                if (found := queue_depends.parse(p.get("body"))).numbers or found.malformed}
    states = dependency_states(gh, declared, open_pulls,
                               {a.number for a in analyses if a.queued}, jobs)
    waiting = {number: queue_depends.waiting(number, found, states,
                                             open_pulls[number]["base"]["ref"])
               for number, found in declared.items()}
    if not source_checks_only:
        for number in sorted(declared):
            p = open_pulls[number]
            report["depends"].append({
                "number": number, "title": p.get("title", ""), "url": p.get("html_url", ""),
                "head": p["head"]["sha"], "draft": bool(p.get("draft")),
                "depends": list(declared[number].numbers), "waiting": waiting[number]})

    def row(a: Analysis, **extra) -> dict:
        approval = (a.other_approval if a.other_approval and not a.at_head
                    else a.approval.post if a.approval else None)
        return {"number": a.number, "title": a.pr.get("title", ""), "url": a.pr.get("html_url", ""),
                "head": a.head, "approval_url": approval.url if approval else "",
                "approval_age": gr.fmt_age(now, approval.when) if approval else "", **extra}

    def review_intake(a: Analysis, active_holds: list[str]) -> None:
        if a.pr.get("draft") or a.active_claims(now) or a.current_verdicts:
            return
        base = a.pr["base"]["ref"]
        reasons = active_holds + [f"{link(post, 'possible free-text hold')}: {text}"
                                  for post, text in a.free_text if post.writer]
        if base != "main":
            root = stack_root(a.pr, open_pulls, open_heads)
            if root is None:
                reasons.append("verify the lower PRs")
            elif root.get("draft"):
                reasons.append(f"stack root #{root['number']} is a draft")
            elif (root_analysis := scanned.get(root["number"])) is None:
                reasons.append(f"stack root #{root['number']} was outside this scan")
            elif has_stalled_change_request(root_analysis, scan_events[root_analysis.number], now):
                reasons.append(f"stack root #{root['number']} has an unanswered "
                               "change request for at least 48 hours")
        author = next(p for p in a.posts if p.kind == "body")
        entry = {"number": a.number, "title": a.pr.get("title", ""),
                 "url": a.pr.get("html_url", ""), "head": a.head,
                 "author": author.author, "author_can_write": author.writer, "base": base}
        if reasons:
            report["review_deferred"].append({**entry, "reasons": reasons})
        else:
            report["needs_review"].append(entry)

    def release_row(pr_data: dict, release: gr.Release, analysis: Analysis | None = None) -> dict:
        extra = {
            "draft": bool(pr_data.get("draft")),
            "by": release.by,
            "reason": release.reason,
            "release_url": release.post.url,
            "since": gr.fmt_age(now, release.post.when),
            "unverified_takeovers": [
                {"by": t.by, "author": t.post.author, "url": t.post.url}
                for t in release.unverified_takeovers
            ],
        }
        if analysis is not None:
            return row(analysis, **extra)
        return {"number": pr_data["number"], "title": pr_data.get("title", ""),
                "url": pr_data.get("html_url", ""), "head": pr_data["head"]["sha"],
                "approval_url": "", "approval_age": "", **extra}

    def restack(a: Analysis, where: str) -> None:
        approved = a.approval.sha
        if a.at_head:
            report["restack"].append(row(
                a, approved=approved, situation=f"{where}; approved head unchanged",
                next=(f"restack onto `main` (scripts/restack_mechanical.py {a.number} "
                      f"--approved-head {approved} when only generated files conflict), then "
                      f"scripts/check_restack.py {approved} <new head> "
                      "--approved-base <lower head at approval>")))
        else:
            report["restack"].append(row(
                a, approved=approved, situation=f"{where}; head moved since approval",
                next=(f"scripts/check_restack.py {approved} {a.head} "
                      "--approved-base <lower head at approval>")))

    candidates = []
    for a in analyses:
        pr_author = ((a.pr.get("user") or {}).get("login") or "")
        if not source_checks_only:
            if release := gr.open_release(a.posts, author=pr_author):
                report["released"].append(release_row(a.pr, release, a))
            for hold in a.holds:
                if hold.state(now) == "expired":
                    report["expired_holds"].append({
                        "number": a.number, "owner": hold.owner, "until": gr.fmt_time(hold.expires),
                        "reason": hold.reason, "url": hold.post.url})
            for claim in a.claims:
                if claim.ended_by is None and claim.expires <= now:
                    notes = [] if claim.head == a.head else ["head moved since the claim"]
                    if claim.lease_too_long:
                        notes.append("lease longer than 45 minutes")
                    report["stale_claims"].append({
                        "number": a.number, "by": claim.by, "head": claim.head,
                        "until": gr.fmt_time(claim.expires), "url": claim.post.url, "notes": notes})
        if a.queued:
            continue
        active_hold_objs = [h for h in a.holds if h.state(now) == "active"]
        active_holds = [f"HOLD by `{h.owner}` until {gr.fmt_time(h.expires)}: {h.reason}"
                        for h in active_hold_objs]
        source_holds = [h for h in active_hold_objs if is_primary_source_hold(h)]
        if source_holds and not a.pr.get("draft") and not open_requests(a):
            latest_hold = source_holds[-1]
            source_hold_ids = {id(h) for h in source_holds}
            other_blockers = [
                f"HOLD by `{h.owner}` until {gr.fmt_time(h.expires)}: {h.reason}"
                for h in active_hold_objs if id(h) not in source_hold_ids
            ]
            other_blockers += list(waiting.get(a.number, []))
            base = a.pr["base"]["ref"]
            self_approval = (
                author_approval_reason(a.pr, a.approval)
                if a.at_head and a.approval is not None else ""
            )
            approved_at_head = bool(
                a.at_head and base == "main" and not a.retargeted and not self_approval
            )
            if base != "main":
                lower_num = open_heads.get(base)
                other_blockers.append(
                    f"stacked on open #{lower_num}" if lower_num is not None
                    else f"stacked on `{base}`"
                )
            elif a.approval and a.retargeted:
                other_blockers.append(
                    f"retargeted to `main` at {gr.fmt_time(a.retargeted)}, after the approval"
                )
            elif not a.at_head:
                other_blockers.append(
                    "head moved since approval" if a.approval else "not approved at current head"
                )
            elif self_approval:
                other_blockers.append(f"approval {self_approval}")
            report["source_check_needed"].append(row(
                a,
                author=pr_author,
                approved_at_head=approved_at_head,
                hold_owner=latest_hold.owner,
                hold_until=gr.fmt_time(latest_hold.expires),
                hold_url=latest_hold.post.url,
                reason=latest_hold.reason,
                other_blockers=other_blockers,
            ))
        if source_checks_only:
            continue
        review_intake(a, active_holds)
        if a.pr["base"]["ref"] != "main":
            if not a.approval:
                continue
            state, lower = lower_pr(gh, a.pr, open_heads)
            if state == "merged":
                restack(a, f"lower PR #{lower} merged")
            elif a.at_head:
                where = f"open #{lower}" if state == "open" else f"`{a.pr['base']['ref']}`"
                report["blocked"].append(row(a, reasons=[f"stacked on {where}"]))
            continue
        if a.approval and a.retargeted:
            restack(a, f"retargeted to `main` at {gr.fmt_time(a.retargeted)}, after the approval")
            continue
        if not (a.at_head or a.other_approval):
            if a.approval:
                report["restack"].append(row(
                    a, approved=a.approval.sha, situation="head moved since approval",
                    next=(f"scripts/check_restack.py {a.approval.sha} {a.head}; "
                          "review any differences")))
            continue
        if active_holds or waiting.get(a.number):
            report["blocked"].append(row(a, reasons=active_holds + waiting.get(a.number, [])))
            continue
        candidates.append(a)

    pin = None
    if candidates:
        # GitHub's PR record may retain the base SHA from an old check or merge. Every
        # candidate here targets main, so check once against the actual branch tip instead.
        main = gh.get(f"repos/{gh.repo}/git/ref/heads/main")["object"]["sha"]
        pin = latest_pin_change(main)

    def probe(a: Analysis) -> tuple[str, list[str], bool | None]:
        state, failed = ci_state(check_runs(gh, a.head))
        return state, failed, mergeable(gh, a.number, sleep)

    for a, (state, failed, clean) in zip(candidates, gr.parallel(probe, candidates, jobs)):
        reasons = []
        if a.pr.get("draft"):
            reasons.append("draft")
        if state == "failure":
            reasons.append("required checks failed: " + ", ".join(failed))
        elif state == "pending":
            reasons.append("required checks pending")
        if clean is False:
            reasons.append("conflicts with `main`")
        elif clean is None:
            reasons.append("GitHub has not computed mergeability yet")
        if reasons:
            report["blocked"].append(row(a, reasons=reasons))
            continue
        checks = [f"{link(post, 'possible free-text hold or sequencing note')}: {text}"
                  for post, text in a.free_text]
        checks += [f"{link(h.post, 'expired HOLD')} by `{h.owner}` "
                   f"(until {gr.fmt_time(h.expires)}, unswept): {h.reason}"
                   for h in a.holds if h.state(now) == "expired"]
        checks += a.notes
        checks += [f"{link(c.post, 'review CLAIM')} by `{c.by}` active until "
                   f"{gr.fmt_time(c.expires)}" for c in a.active_claims(now)]
        if not a.at_head:
            checks.append(f"{link(a.other_approval, 'approval of this head')} is not a verdict "
                          "line")
        if pin is not None and (stale := pre_pin_check(gh, a.head, pin)):
            checks.append(stale)
        entry = row(a, command=queue_command(a.number, a.head, gh.repo))
        if checks:
            report["needs_check"].append({**entry, "reasons": checks})
        else:
            report["ready"].append(entry)
    for pr_data, items in draft_items:
        pr_author = (pr_data.get("user") or {}).get("login", "")
        if release := gr.open_release(items, author=pr_author):
            report["released"].append(release_row(pr_data, release))
    report["released"].sort(key=lambda e: e["number"])
    report["needs_review"].sort(key=lambda e: (e["author_can_write"], e["number"]))
    report["source_check_needed"].sort(
        key=lambda e: (not (e["approved_at_head"] and not e["other_blockers"]),
                       not e["approved_at_head"],
                       e["number"])
    )
    if actions:
        report["actions"] = next_actions(gh, report, [a for a in analyses if not a.pr.get("draft")],
                                         scan_events, now)
    return report


def action_status(gh: gr.GitHub, analyses: list[Analysis]) -> dict[int, dict]:
    """Advisory snapshot. A missing, moved or incomplete result never certifies a head."""
    result = {}
    for start in range(0, len(analyses), 40):
        batch = analyses[start:start + 40]
        ids = [a.pr["node_id"] for a in batch]
        try:
            data = gh.graphql("""
              query { nodes(ids: %s) { ... on PullRequest {
                id state isDraft headRefOid baseRefName mergeable mergeQueueEntry { position }
                commits(last: 1) { nodes { commit { oid committedDate
                  statusCheckRollup { contexts(first: 50) {
                    pageInfo { hasNextPage }
                    nodes { ... on CheckRun {
                      name status conclusion startedAt checkSuite { app { databaseId } }
                    } }
                  } }
                } } }
              } } }""" % json.dumps(ids))
        except (gr.GitHubError, subprocess.TimeoutExpired) as error:
            print(f"tender_report: action status unavailable: {error}", file=sys.stderr)
            continue
        for a, node in zip(batch, (data.get("data") or {}).get("nodes") or []):
            if not node or node["id"] != a.pr["node_id"]:
                continue
            if (node["state"] != "OPEN" or node["isDraft"] != bool(a.pr.get("draft"))
                    or node["headRefOid"] != a.head or node["baseRefName"] != a.pr["base"]["ref"]):
                result[a.number] = {"changed": True}
                continue
            commits = node["commits"]["nodes"]
            if not commits or commits[0]["commit"]["oid"] != a.head:
                continue
            commit = commits[0]["commit"]
            contexts = (commit.get("statusCheckRollup") or {}).get("contexts")
            status = {"mergeable": node["mergeable"], "committed": commit["committedDate"],
                      "queued": node["mergeQueueEntry"] is not None}
            if contexts and not contexts["pageInfo"]["hasNextPage"]:
                status["ci"] = check_state(node)[0]
                status["failed_other"] = failed_other_checks(node)
            result[a.number] = status
    return result


def next_actions(gh: gr.GitHub, report: dict, analyses: list[Analysis],
                 events: dict[int, list[dict]], now: datetime) -> list[dict]:
    """Choose one assignment per head. Preserve the full report as evidence, never enqueue."""
    statuses = action_status(gh, analyses)
    groups = {key: {e["number"]: e for e in report[key]} for key in (
        "released", "restack", "source_check_needed", "review_deferred", "needs_review",
        "depends", "needs_check", "blocked", "ready")}
    rows = []
    for a in analyses:
        n = a.number
        status = statuses.get(n, {})
        ci = status.get("ci", "unknown")
        mergeable = status.get("mergeable", "UNKNOWN")
        claims = a.active_claims(now)
        holds = [h for h in a.holds if h.state(now) == "active"]
        waiting = groups["depends"].get(n, {}).get("waiting", [])
        requests = open_requests(a)
        unanswered = next((v for v in requests
                           if request_unanswered(a.pr, events[n], a.posts, v)), None)
        request = unanswered or (requests[-1] if requests else None)
        removed = a.at_head and any(
            event.get("event") == "removed_from_merge_queue" and event.get("created_at")
            and gr.parse_time(event["created_at"]) >= a.approval.post.when
            for event in events[n])
        flags = [*waiting, *status.get("failed_other", []), *a.notes]
        flags.extend(link(v.post, "Open request") for v in requests if v is not request)
        flags.extend(f"{h.owner} until {gr.fmt_time(h.expires)}" for h in holds)
        flags.extend(f"{c.by} until {gr.fmt_time(c.expires)}" for c in claims)
        for key in ("blocked", "review_deferred", "needs_check"):
            flags.extend(reason for reason in groups[key].get(n, {}).get("reasons", [])
                         if not reason.startswith("[expired HOLD]"))
        expired = {(h.owner, h.reason) for h in a.holds if h.state(now) == "expired"}
        flags.extend(f"Expired hold by {owner}: {reason}" for owner, reason in sorted(expired))
        author = next(post for post in a.posts if post.kind == "body")
        owner, url = author.author, a.pr["html_url"]
        if status.get("changed"):
            action, owner = "Refresh PR", "coordinator"
        elif a.queued or status.get("queued"):
            action, owner = "Monitor queue", "coordinator"
        elif claims:
            action, owner = "Await verdict", claims[0].by
        elif n in groups["released"]:
            action, owner = "Arrange takeover", "coordinator"
        elif request:
            url = request.post.url
            if unanswered:
                action = "Answer review"
            else:
                action, owner = "Check response", request.reviewer or request.post.author
        elif removed:
            action, owner = "Investigate queue removal", "coordinator"
        elif n in groups["source_check_needed"]:
            source = groups["source_check_needed"][n]
            action, owner, url = "Verify source", source["hold_owner"], source["hold_url"]
        elif holds or n in groups["review_deferred"]:
            action, owner = "Check hold or stack", holds[0].owner if holds else "coordinator"
        elif mergeable == "CONFLICTING":
            action = "Resolve conflict"
        elif ci == "failure" or status.get("failed_other"):
            action = "Inspect failed checks"
        elif n in groups["restack"]:
            action, owner = "Check replay", "coordinator"
        elif waiting or a.pr["base"]["ref"] != "main":
            action, owner = "Check dependency", "coordinator"
        elif a.other_approval and not a.at_head:
            action, owner = "Check review evidence", "coordinator"
        elif n in groups["needs_check"] or n in groups["blocked"]:
            action, owner = "Inspect discussion", "coordinator"
        elif ci != "success" or mergeable != "MERGEABLE":
            action, owner = "Recheck CI and base", "coordinator"
        elif n in groups["ready"]:
            action, owner = "Verify before queue", "non-author"
        elif expired:
            action, owner = "Sweep expired holds", "coordinator"
        elif n in groups["needs_review"]:
            action, owner = "Review", "non-author"
        else:
            action, owner = "Inspect discussion", "coordinator"
        since = (request.post.when if request else gr.parse_time(status["committed"])
                 if status.get("committed") else None)
        rows.append({"number": n, "head": a.head, "title": a.pr["title"], "url": url,
                     "action": action, "owner": owner, "author": author.author,
                     "author_can_write": author.writer, "ci": ci, "mergeable": mergeable,
                     "since": gr.fmt_time(since) if since else "",
                     "age": gr.fmt_age(now, since) if since else "?",
                     "flags": list(dict.fromkeys(flags))})
    return sorted(rows, key=lambda e: (e["action"], e["author_can_write"], e["since"], e["number"]))


def render_actions(report: dict) -> str:
    out = ["# Next actions at " + report["generated_at"], "",
           "Advisory only. Recheck the live head, claims, holds and notices before acting. "
           "Age is since the outstanding request or otherwise the head commit.", "",
           "| PR | Head | Next action | Owner | Author | Age | CI | Mergeability | Flags |",
           "|---|---|---|---|---|---|---|---|---|"]
    for e in report["actions"]:
        fields = [gr.short(e["head"]), e["action"], e["owner"], e["author"], e["age"],
                  e["ci"], e["mergeable"], gr.excerpt(" / ".join(e["flags"]), 160)]
        out.append(f"| {pr_cell(e)} | " + " | ".join(map(gr.markdown_cell, fields)) + " |")
    return "\n".join(out)


def pr_cell(entry: dict) -> str:
    title = gr.markdown_cell(gr.excerpt(entry["title"], 70))
    if not entry["url"]:
        return f"#{entry['number']}"
    return f"[#{entry['number']}]({entry['url']}) {title}"


def release_reason_cell(entry: dict) -> str:
    text = gr.markdown_cell(gr.excerpt(entry["reason"], 100))
    extra = entry.get("unverified_takeovers") or []
    if not extra:
        return text
    notes = ", ".join(
        f"[`{t['by']}`]({t['url']}) (`{t['author']}`)" if t.get("url")
        else f"`{t['by']}` (`{t['author']}`)"
        for t in extra
    )
    suffix = f"Unverified TAKEOVER: {notes}"
    return f"{text}; {suffix}" if text else suffix


def approval_cell(entry: dict) -> str:
    if not entry.get("approval_url"):
        return ""
    return f"[{entry['approval_age']} ago]({entry['approval_url']})"


def _source_check_status_cell(entry: dict) -> str:
    if entry.get("approved_at_head") and not entry.get("other_blockers"):
        return "only blocker"
    blockers = entry.get("other_blockers") or []
    return "; ".join(blockers) if blockers else "check status"


def _render_source_checks_section(rows: list[dict]) -> list[str]:
    out = [f"## Primary-source checks needed ({len(rows)})", ""]
    if rows:
        out += [
            "Outside-fleet reviewers: filter to `Author` != your login, verify the primary source "
            "and definitions, and record the check in the PR.",
            "",
            "| PR | Author | Head | Hold owner | Until | Status | Reason |",
            "|---|---|---|---|---|---|---|",
        ]
        for e in rows:
            until_cell = (f"[{e['hold_until']}]({e['hold_url']})" if e.get("hold_url")
                          else e["hold_until"])
            out.append(
                f"| {pr_cell(e)} | `{gr.markdown_cell(e['author'])}` | `{gr.short(e['head'])}` | "
                f"`{gr.markdown_cell(e['hold_owner'])}` | {until_cell} | "
                f"{gr.markdown_cell(_source_check_status_cell(e))} | "
                f"{gr.markdown_cell(gr.excerpt(e['reason'], 120))} |"
            )
        out.append("")
    return out


def render_source_checks(report: dict) -> str:
    out = [
        f"# Primary-source check queue for {report['repo']} at {report['generated_at']}",
        "",
        f"Scanned {report['scanned']} open PRs. Read-only: nothing was queued or posted. "
        "Reread each PR before acting.",
        "",
    ]
    out += _render_source_checks_section(report.get("source_check_needed", []))
    return "\n".join(out)


def render(report: dict) -> str:
    n_drafts = report.get("drafts_scanned", 0)
    drafts_note = (f" ({n_drafts} {'draft' if n_drafts == 1 else 'drafts'} checked for releases "
                   "only)" if n_drafts else "")
    out = [f"# Tender report for {report['repo']} at {report['generated_at']}", "",
           f"Scanned {report['scanned']} open PRs{drafts_note}"
           ". Read-only: nothing was queued or posted. Reread each PR before acting.", ""]

    if (bn := report.get("bump_next")) is not None:
        out += ["## bump/next health", ""]
        issue = bn.get("issue")
        if issue:
            issue_link = (f"[#{issue['number']}]({issue['url']})" if issue.get("url")
                          else f"#{issue['number']}")
            raw_marker = issue.get("marker")
            safe_marker = gr.markdown_cell(str(raw_marker).replace("`", "'")) if raw_marker else ""
            marker_note = f" (marker: `{safe_marker}`)" if safe_marker else ""
            out.append(f"- **Tracking issue:** {issue_link} open for {issue['age']}{marker_note}")
        else:
            out.append("- **Tracking issue:** none open")
        ci = bn.get("ci")
        if ci:
            head_note = f" at `{gr.short(ci['head'])}`" if ci.get("head") else ""
            run_note = (f" ([{ci['age']} ago]({ci['url']}))" if ci.get("url")
                        else f" ({ci['age']} ago)")
            out.append(f"- **Latest `lean_action_ci.yml`:** `{ci['status']}`{head_note}{run_note}")
        else:
            out.append("- **Latest `lean_action_ci.yml`:** none")
        if bn.get("failing_modules") is not None:
            out.append(f"- **Failing modules:** {bn['failing_modules']}")
        for err in bn.get("errors") or []:
            out.append(f"- **Note:** {gr.markdown_cell(err)}")
        out.append("")

    for key, title in (("needs_review", "Needs review"), ("review_deferred", "Review deferred")):
        rows = report[key]
        deferred = key == "review_deferred"
        out += [f"## {title} ({len(rows)})", ""]
        if rows:
            out += ["| PR | Head | Author | Base |" + (" Why |" if deferred else ""),
                    "|---|---|---|---|" + ("---|" if deferred else "")]
            for e in rows:
                row = (f"| {pr_cell(e)} | `{e['head']}` | `{e['author']}` | "
                       f"`{gr.markdown_cell(e['base'])}` |")
                if deferred:
                    row += " " + gr.markdown_cell("; ".join(e["reasons"])) + " |"
                out.append(row)
            out.append("")

    out += [f"## Ready to queue ({len(report['ready'])})", ""]
    if report["ready"]:
        out += ["| PR | Head | Approval |", "|---|---|---|"]
        out += [f"| {pr_cell(e)} | `{gr.short(e['head'])}` | {approval_cell(e)} |"
                for e in report["ready"]]
        out += ["", "Queue commands, for a non-author, from a trusted checkout of current `main`:",
                "", "```bash"] + [e["command"] for e in report["ready"]] + ["```"]
    out.append("")

    out += _render_source_checks_section(report.get("source_check_needed", []))

    out += [f"## Released to coordinators ({len(report['released'])})", ""]
    if report["released"]:
        out += ["| PR | Released by | Since | Reason |", "|---|---|---|---|"]
        out += [f"| {pr_cell(e)}{' (draft)' if e.get('draft') else ''} | `{e['by']}` | "
                f"[{e['since']} ago]({e['release_url']}) | {release_reason_cell(e)} |"
                for e in report["released"]]
        out.append("")

    sections = [("needs_check", "Needs a human-readable check", "reasons"),
                ("blocked", "Approved at the head, not ready", "reasons")]
    for key, title, field_name in sections:
        out += [f"## {title} ({len(report[key])})", ""]
        if report[key]:
            out += ["| PR | Head | Approval | Why |", "|---|---|---|---|"]
            out += [f"| {pr_cell(e)} | `{gr.short(e['head'])}` | {approval_cell(e)} | "
                    + gr.markdown_cell("; ".join(e[field_name])) + " |" for e in report[key]]
            out.append("")

    out += [f"## Restack candidates ({len(report['restack'])})", ""]
    if report["restack"]:
        out += ["| PR | Approved head | Current head | Situation | Next step |",
                "|---|---|---|---|---|"]
        out += [f"| {pr_cell(e)} | `{gr.short(e['approved'])}` | `{gr.short(e['head'])}` | "
                f"{gr.markdown_cell(e['situation'])} | `{gr.markdown_cell(e['next'])}` |"
                for e in report["restack"]]
        out.append("")

    depends = report.get("depends", [])
    out += [f"## Declared dependencies ({len(depends)})", ""]
    for title, rows in (("Dependencies all merged", [e for e in depends if not e["waiting"]]),
                        ("Waiting", [e for e in depends if e["waiting"]])):
        if not rows:
            continue
        out += [f"### {title} ({len(rows)})", "",
                "| PR | Depends on | " + ("Why |" if rows[0]["waiting"] else "Next step |"),
                "|---|---|---|"]
        for e in rows:
            names = ", ".join(f"#{n}" for n in e["depends"])
            last = ("; ".join(e["waiting"]) if e["waiting"] else
                    "queue it once it is listed under Ready to queue")
            out.append(f"| {pr_cell(e)}{' (draft)' if e.get('draft') else ''} | {names} | "
                       f"{gr.markdown_cell(last)} |")
        out.append("")

    out += [f"## Expired HOLD lines ({len(report['expired_holds'])})", ""]
    if report["expired_holds"]:
        out += ["| PR | Owner | Until | Reason |", "|---|---|---|---|"]
        out += [f"| #{e['number']} | `{e['owner']}` | [{e['until']}]({e['url']}) | "
                f"{gr.markdown_cell(gr.excerpt(e['reason'], 100))} |"
                for e in report["expired_holds"]]
        out.append("")

    out += [f"## Expired review CLAIMs with no verdict ({len(report['stale_claims'])})", ""]
    if report["stale_claims"]:
        out += ["| PR | Reviewer | Head | Until | Notes |", "|---|---|---|---|---|"]
        out += [f"| #{e['number']} | `{e['by']}` | `{gr.short(e['head'])}` | "
                f"[{e['until']}]({e['url']}) | {'; '.join(e['notes'])} |"
                for e in report["stale_claims"]]
        out.append("")
    return "\n".join(out)


def _validate_git_ref(ref: str) -> str:
    if not ref or ref.startswith("-") or any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in ref):
        raise ValueError(f"invalid git ref `{ref}`")
    return ref


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--pr", type=int, action="append", help="only these PRs (repeatable)")
    parser.add_argument("--actions", action="store_true",
                        help="show one advisory next action per non-draft head")
    parser.add_argument("--source-checks", action="store_true",
                        help="show only PRs waiting on active primary-source check HOLDs")
    parser.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    parser.add_argument("--jobs", type=int, default=4, help="concurrent API calls (default 4)")
    parser.add_argument("--repo", default=gr.REPO)
    parser.add_argument("--maintainer", default=gr.MAINTAINER,
                        help="login that `maintainer` names in HOLD lines")
    parser.add_argument("--min-remaining", type=int, default=gr.MIN_REMAINING,
                        help="refuse to start below this many REST calls left")
    parser.add_argument("--share", action="store_true",
                        help="print an advisory title-based per-author improvement-share proxy "
                             "from local Git history")
    parser.add_argument("--days", type=int, default=7, help="window for --share (default 7)")
    parser.add_argument("--ref", default="origin/main", help="history for --share")
    args = parser.parse_args(argv)
    if args.days < 0:
        parser.error("--days must be non-negative")
    if args.actions and (args.source_checks or args.share):
        parser.error("--actions cannot be combined with --source-checks or --share")
    if args.source_checks and args.share:
        parser.error("--source-checks cannot be combined with --share")
    if args.share:
        try:
            _validate_git_ref(args.ref)
            log = subprocess.run(
                ["git", "log", "--first-parent", f"--since={args.days} days ago",
                 "--format=%an%x09%s", "--end-of-options", args.ref, "--"],
                cwd=Path(__file__).resolve().parents[1], capture_output=True, text=True,
                check=True).stdout
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            print(f"tender_report: cannot read `{args.ref}`: {error}", file=sys.stderr)
            return 2
        rows = improvement_share(log)
        if args.json:
            payload = {
                "advisory": True,
                "basis": "title-based per-author proxy (combines fleets on a shared account; "
                         "does not verify improvement evidence)",
                "ref": args.ref,
                "days": args.days,
                "exempt_below": SHARE_EXEMPT_BELOW,
                "authors": rows,
            }
            print(json.dumps(payload, indent=2))
        else:
            print(render_share(rows, args.ref, args.days))
        return 0
    gh = gr.GitHub(args.repo)
    try:
        gh.require_budget(args.min_remaining)
        report = build_report(gh, gr.utcnow(), args.pr, max(1, args.jobs),
                              args.maintainer, source_checks_only=args.source_checks,
                              actions=args.actions)
    except gr.GitHubError as error:
        print(f"tender_report: {error}", file=sys.stderr)
        return 2
    report["api_calls"] = gh.calls
    if args.source_checks:
        if args.json:
            payload = {
                "repo": report["repo"],
                "generated_at": report["generated_at"],
                "scanned": report["scanned"],
                "source_check_needed": report["source_check_needed"],
                "api_calls": gh.calls,
            }
            print(json.dumps(payload, indent=2))
        else:
            print(render_source_checks(report) + f"\n_{gh.calls} REST calls._")
        return 0
    if args.actions and not args.json:
        print(render_actions(report) + f"\n\n_{gh.calls} API calls._")
        return 0
    print(json.dumps(report, indent=2) if args.json else render(report)
          + f"\n_{gh.calls} REST calls._")
    return 0


if __name__ == "__main__":
    sys.exit(main())
