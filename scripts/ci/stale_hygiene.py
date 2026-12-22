#!/usr/bin/env python3
"""Bounded daily hygiene sweep for stale PRs and inactive issues.

Aligned with `policy/workflow.md#workers` (item 6) and `policy/workflow.md#completion-and-scope`.

Usage: python3 -B scripts/ci/stale_hygiene.py [--repo OWNER/NAME] [--apply]
           [--changes-hours 48] [--conflicting-pr-days 14]
           [--draft-warn-days 7] [--draft-close-days 14] [--draft-notice-grace-days 7]
           [--merged-issue-days 14] [--dormant-issue-warn-days 14]
           [--dormant-issue-close-days 21] [--dormant-issue-grace-days 7]
           [--max-per-run 15]

Dry-run by default; pass `--apply` to execute actions.

PR cadence:
- Non-draft PRs are never closed directly: 48h+ unanswered `REQUEST_CHANGES` (from a write-access
  reviewer at the current head) or 14d+ conflicting PRs without code/author activity are converted
  to draft with a brief comment.
- Draft PRs idle >= 7d without a trusted post-activity check-in notice (from the GitHub Actions
  workflow bot or a write-access account) receive one polite check-in comment
  (`<!-- stale-hygiene:draft-warn -->`, also recognizing `stale_notices.py` markers) and the
  `stale` label.
- Draft PRs idle >= 14d total, >= 7d after a trusted marked check-in notice with no subsequent
  author activity, and with no active recent linked milestone issue are closed with a
  reopen-anytime comment (keeping the branch intact).
- PRs in the merge queue, carrying a protected label, or with an active `RELEASED`, live `CLAIM`,
  or active `HOLD` record are never auto-drafted or auto-closed.

Issue cadence:
- After 14 quiet days, ask whether anyone wants the issue kept open. A merged PR counts as
  activity, never proof of completion. Any reply resets the clock. After 21 quiet days and
  at least seven full days since a trusted check-in, close unanswered issues as `not_planned`.
- Hard permanent protections: `PROTECTED_LABELS` (`keep-open`, `pinned`, `queue-freeze`),
  `PROTECTED_ISSUE_AUTHORS` (`github-actions`, `github-actions[bot]`, `app/github-actions`),
  any open same-repo cross-referenced PR (deferred to the next run if that PR closes in this run),
  truncated GraphQL lists (fail-closed), and references in `AGENTS.md`, `CONTRIBUTING.md`,
  `README.md`, `ROADMAP.md`, `policy/*.md`, `results/*.md`, or `roadmap/*.md`.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPTS_DIR))

import gh_records as gr  # noqa: E402
import stale_notices as sn  # noqa: E402

DEFAULT_REPO = "cslib-community/cslib-frontier"
STALE_LABEL = "stale"
PROTECTED_LABELS: frozenset[str] = frozenset({"keep-open", "pinned", "queue-freeze"})
WORKFLOW_BOT_LOGINS: frozenset[str] = frozenset(
    {"github-actions", "github-actions[bot]", "app/github-actions"}
)
PROTECTED_ISSUE_AUTHORS: frozenset[str] = WORKFLOW_BOT_LOGINS
PERMANENT_DOC_FILES: tuple[str, ...] = ("AGENTS.md", "CONTRIBUTING.md", "README.md", "ROADMAP.md")
PERMANENT_DOC_DIRS: tuple[str, ...] = ("policy", "results", "roadmap")

HASH_ISSUE_REF_RE = re.compile(r"(?<![/\w])#(\d+)\b")
HYGIENE_MARKER = "stale-hygiene"
PR_TO_DRAFT_MARKER = f"<!-- {HYGIENE_MARKER}:to-draft -->"
PR_DRAFT_WARN_MARKER = f"<!-- {HYGIENE_MARKER}:draft-warn -->"
ISSUE_WARN_MARKER = f"<!-- {HYGIENE_MARKER}:issue-interest -->"
DRAFT_CHECKIN_MARKERS: frozenset[str] = frozenset({
    PR_DRAFT_WARN_MARKER,
    f"<!-- {sn.MARKER}:drafts -->",
})
ISSUE_WARN_MARKERS: frozenset[str] = frozenset({ISSUE_WARN_MARKER})

UPDATED_AT_WARN_GRACE_SEC = 120.0
NOTICE_COOLDOWN_HOURS = 24.0
CONFLICTING_HUMAN_GRACE_DAYS = 3.0
MAX_PER_RUN_DEFAULT = 15
MAX_PER_RUN_CEILING = 100
GH_READ_TIMEOUT_SEC = 60
GH_WRITE_TIMEOUT_SEC = 30

PR_TO_DRAFT_CHANGES_COMMENT = (
    "Changes were requested at `{sha}` over {hours}h ago with no subsequent push or author "
    "response. Converting this PR to draft per `policy/workflow.md` — push updates and mark it "
    "ready for review anytime, or post `RELEASED by=<id> reason=<text>` for coordinator "
    "takeover.\n\n" + PR_TO_DRAFT_MARKER
)
PR_TO_DRAFT_CONFLICTING_COMMENT = (
    "This conflicting PR has had no code or author activity for {days}+ days. Converting it to "
    "draft (rather than closing) — rebase/update and mark it ready for review anytime, or post "
    "`RELEASED by=<id> reason=<text>` for coordinator takeover.\n\n" + PR_TO_DRAFT_MARKER
)
PR_DRAFT_WARN_COMMENT = (
    "This draft PR has had no author activity for {days}+ days. A push or brief status comment "
    "keeps it active, or post `RELEASED by=<id> reason=<text>` for coordinator takeover. Without "
    "activity, it will be closed in {grace_days} days (at {close_days}+ days total inactivity), "
    "keeping the branch so it can be reopened anytime.\n\n" + PR_DRAFT_WARN_MARKER
)
PR_DRAFT_CLOSE_COMMENT = (
    "Closing this inactive draft PR after {days}+ days without author activity and "
    "{grace_days}+ days since the check-in notice (keeping the branch intact) — feel free to "
    "reopen anytime when ready to resume."
)
ISSUE_DORMANT_WARN_COMMENT = (
    "{mentions}Would anyone like to keep this issue open?{context} A quick “still interested” "
    "from anyone is enough. No progress report or commitment is needed.\n\n"
    "If nobody replies within {grace_days:g} days, we may close this during backlog cleanup. "
    "You can always ask us to reopen it.\n\n" + ISSUE_WARN_MARKER
)
ISSUE_DORMANT_CLOSE_COMMENT = (
    "Thanks for raising this. It’s been at least {grace_days:g} days since our "
    "check-in with no reply, so we’re closing this for now. We’d still welcome the work. "
    "Please reopen or reply here anytime and ask us to reopen it."
)


def parse_iso(ts: str | None) -> dt.datetime | None:
  if not ts or not isinstance(ts, str):
    return None
  try:
    parsed = dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
  except ValueError:
    return None
  if parsed.tzinfo is None:
    return None
  return parsed


def extract_issue_refs(text: str, repo: str = DEFAULT_REPO) -> set[int]:
  """Return issue numbers referenced by `#N`, `<repo>#N`, or `github.com/<repo>/issues/N`."""
  if not text:
    return set()
  refs: set[int] = set()
  repo_esc = re.escape(repo)
  repo_hash_re = re.compile(rf"(?<![/\w.-]){repo_esc}#(\d+)\b", re.IGNORECASE)
  url_re = re.compile(rf"https?://github\.com/{repo_esc}/issues/(\d+)\b", re.IGNORECASE)
  for m in HASH_ISSUE_REF_RE.finditer(text):
    refs.add(int(m.group(1)))
  for m in repo_hash_re.finditer(text):
    refs.add(int(m.group(1)))
  for m in url_re.finditer(text):
    refs.add(int(m.group(1)))
  return refs


def collect_doc_referenced_issues(repo_root: Path = ROOT, repo: str = DEFAULT_REPO) -> set[int]:
  """Return issue numbers referenced in protected governance, roadmap, policy, or results docs."""
  refs: set[int] = set()
  paths: list[Path] = [repo_root / name for name in PERMANENT_DOC_FILES]
  for sub in PERMANENT_DOC_DIRS:
    d = repo_root / sub
    if d.is_dir():
      paths.extend(sorted(d.rglob("*.md")))
  for p in paths:
    if not p.is_file():
      continue
    txt = p.read_text(encoding="utf-8", errors="ignore")
    refs.update(extract_issue_refs(txt, repo=repo))
  return refs


def _extract_labels(item: dict[str, Any]) -> tuple[set[str], bool]:
  """Return (lowercase label names, truncated_flag)."""
  lbl_conn = item.get("labels") or {}
  page = lbl_conn.get("pageInfo") or {}
  if page.get("hasNextPage"):
    return set(), True
  names: set[str] = set()
  for node in lbl_conn.get("nodes") or []:
    if isinstance(node, dict) and node.get("name"):
      names.add(str(node["name"]).lower())
  return names, False


def _author_login_and_bot(author_obj: object) -> tuple[str, bool]:
  if not isinstance(author_obj, dict):
    return "", False
  login = author_obj.get("login")
  login_str = login if isinstance(login, str) else ""
  is_bot = author_obj.get("__typename") == "Bot" or login_str.lower().endswith("[bot]")
  return login_str, is_bot


def _is_writer(author_obj: object, author_association: object) -> bool:
  login, is_bot = _author_login_and_bot(author_obj)
  if not login or is_bot:
    return False
  assoc = str(author_association or "").upper()
  return assoc in gr.COORDINATOR_ASSOCIATIONS


def _is_workflow_bot(author_obj: object) -> bool:
  if not isinstance(author_obj, dict):
    return False
  login, is_bot = _author_login_and_bot(author_obj)
  login_lower = login.strip().lower()
  if login_lower not in WORKFLOW_BOT_LOGINS:
    return False
  typename = author_obj.get("__typename")
  return (
      is_bot
      or typename is None
      or login_lower in ("github-actions[bot]", "app/github-actions")
  )


def _is_trusted_notice_author(author_obj: object, author_association: object) -> bool:
  """Return True if an author is a write-access human account or the workflow bot identity."""
  return _is_writer(author_obj, author_association) or _is_workflow_bot(author_obj)


def _is_trusted_notice_post(
    post: gr.Post, trusted_notice_seqs: set[int] | None = None
) -> bool:
  if trusted_notice_seqs is not None:
    return post.seq in trusted_notice_seqs
  return post.writer or post.author.strip().lower() in WORKFLOW_BOT_LOGINS


def _has_exact_marker(
    post: gr.Post,
    markers: frozenset[str],
    trusted_notice_seqs: set[int] | None = None,
) -> bool:
  if post.kind == "body" or not _is_trusted_notice_post(post, trusted_notice_seqs):
    return False
  return any(line.strip() in markers for _, line in post.unfenced_lines())


def _is_any_hygiene_notice(
    post: gr.Post,
    trusted_notice_seqs: set[int] | None = None,
) -> bool:
  if not _is_trusted_notice_post(post, trusted_notice_seqs):
    return False
  return sn.is_notice(post, HYGIENE_MARKER) or sn.is_notice(post, sn.MARKER)


def _build_pr_posts(pr: dict[str, Any]) -> tuple[list[gr.Post], set[int], bool]:
  """Build chronological `gh_records.Post` list and trusted-notice seqs from a GraphQL PR node."""
  comments_conn = pr.get("comments") or {}
  reviews_conn = pr.get("reviews") or {}
  if ((comments_conn.get("pageInfo") or {}).get("hasPreviousPage")
      or (reviews_conn.get("pageInfo") or {}).get("hasPreviousPage")):
    return [], set(), True

  found: list[tuple[gr.Post, bool]] = []
  created_dt = parse_iso(pr.get("createdAt"))
  if created_dt is not None:
    author_obj = pr.get("author")
    login, _ = _author_login_and_bot(author_obj)
    assoc = str(pr.get("authorAssociation") or "").upper()
    found.append((
        gr.Post(
            when=created_dt,
            author=login,
            body=str(pr.get("body") or ""),
            url=str(pr.get("url") or ""),
            kind="body",
            author_association=assoc,
            writer=_is_writer(author_obj, assoc),
        ),
        False,
    ))

  for node in comments_conn.get("nodes") or []:
    if not isinstance(node, dict):
      continue
    when = parse_iso(node.get("createdAt"))
    if when is None:
      continue
    author_obj = node.get("author")
    login, _ = _author_login_and_bot(author_obj)
    assoc = str(node.get("authorAssociation") or "").upper()
    found.append((
        gr.Post(
            when=when,
            author=login,
            body=str(node.get("body") or ""),
            url=str(node.get("url") or ""),
            kind="comment",
            author_association=assoc,
            writer=_is_writer(author_obj, assoc),
        ),
        _is_trusted_notice_author(author_obj, assoc),
    ))

  for node in reviews_conn.get("nodes") or []:
    if not isinstance(node, dict):
      continue
    state_raw = str(node.get("state") or "")
    if state_raw.upper() == "PENDING":
      continue
    when = parse_iso(node.get("submittedAt"))
    if when is None:
      continue
    author_obj = node.get("author")
    login, _ = _author_login_and_bot(author_obj)
    assoc = str(node.get("authorAssociation") or "").upper()
    commit_oid = str(((node.get("commit") or {}).get("oid")) or "")
    found.append((
        gr.Post(
            when=when,
            author=login,
            body=str(node.get("body") or ""),
            url=str(node.get("url") or ""),
            kind="review",
            state=state_raw.lower(),
            commit=commit_oid,
            author_association=assoc,
            writer=_is_writer(author_obj, assoc),
        ),
        _is_trusted_notice_author(author_obj, assoc),
    ))

  found.sort(key=lambda pair: pair[0].when)
  ordered: list[gr.Post] = []
  trusted_notice_seqs: set[int] = set()
  for idx, (p, trusted) in enumerate(found):
    ordered.append(
        gr.Post(
            p.when, p.author, p.body, p.url, p.kind, idx, p.state, p.commit,
            p.author_association, p.writer,
        )
    )
    if trusted:
      trusted_notice_seqs.add(idx)
  return ordered, trusted_notice_seqs, False


def _build_issue_comment_posts(issue: dict[str, Any]) -> tuple[list[gr.Post], set[int]]:
  """Build chronological `gh_records.Post` list and trusted-notice seqs for an issue's comments."""
  found: list[tuple[gr.Post, bool]] = []
  comments_conn = issue.get("comments") or {}
  for node in comments_conn.get("nodes") or []:
    if not isinstance(node, dict):
      continue
    when = parse_iso(node.get("createdAt"))
    if when is None:
      continue
    author_obj = node.get("author")
    login, _ = _author_login_and_bot(author_obj)
    assoc = str(node.get("authorAssociation") or "").upper()
    found.append((
        gr.Post(
            when=when,
            author=login,
            body=str(node.get("body") or ""),
            url=str(node.get("url") or ""),
            kind="comment",
            author_association=assoc,
            writer=_is_writer(author_obj, assoc),
        ),
        _is_trusted_notice_author(author_obj, assoc),
    ))
  found.sort(key=lambda pair: pair[0].when)
  ordered: list[gr.Post] = []
  trusted_notice_seqs: set[int] = set()
  for idx, (p, trusted) in enumerate(found):
    ordered.append(
        gr.Post(
            p.when, p.author, p.body, p.url, p.kind, idx, p.state, p.commit,
            p.author_association, p.writer,
        )
    )
    if trusted:
      trusted_notice_seqs.add(idx)
  return ordered, trusted_notice_seqs


def _authorized_takeover_posts(items: list[gr.Post], pr_author: str) -> list[gr.Post]:
  """Return posts containing an unfenced `TAKEOVER by=<id>` from the author or a coordinator."""
  owner_lower = pr_author.strip().lower()
  out: list[gr.Post] = []
  for post in items:
    if post.kind == "body":
      continue
    authorized = (
        (bool(owner_lower) and post.author.strip().lower() == owner_lower)
        or post.author_association.upper() in gr.COORDINATOR_ASSOCIATIONS
    )
    if not authorized:
      continue
    if any(gr.TAKEOVER.match(line) for _, line in post.unfenced_lines()):
      out.append(post)
  return out


def _pr_activity(
    pr: dict[str, Any],
    items: list[gr.Post],
    active_owners: set[str],
    takeover_posts: list[gr.Post],
    trusted_notice_seqs: set[int] | None = None,
) -> tuple[dt.datetime | None, dt.datetime | None, dt.datetime | None, list[dt.datetime]]:
  """Compute `(latest_code_dt, latest_author_dt, latest_human_dt, push_times)` for a PR."""
  created_dt = parse_iso(pr.get("createdAt"))
  push_times: list[dt.datetime] = []
  author_event_times: list[dt.datetime] = []

  for node in ((pr.get("commits") or {}).get("nodes") or []):
    if not isinstance(node, dict):
      continue
    c_obj = node.get("commit")
    if isinstance(c_obj, dict):
      cdt = parse_iso(c_obj.get("committedDate"))
      if cdt is not None:
        push_times.append(cdt)

  for node in ((pr.get("timelineItems") or {}).get("nodes") or []):
    if not isinstance(node, dict):
      continue
    typename = str(node.get("__typename") or "")
    if typename == "PullRequestCommit":
      c_obj = node.get("commit")
      if isinstance(c_obj, dict):
        cdt = parse_iso(c_obj.get("committedDate"))
        if cdt is not None:
          push_times.append(cdt)
    elif typename == "HeadRefForcePushedEvent":
      fdt = parse_iso(node.get("createdAt"))
      if fdt is not None:
        push_times.append(fdt)
    elif typename in ("ReadyForReviewEvent", "ConvertToDraftEvent", "ReopenedEvent"):
      actor_login, is_bot = _author_login_and_bot(node.get("actor"))
      if (not is_bot) and actor_login.lower() in active_owners:
        edt = parse_iso(node.get("createdAt"))
        if edt is not None:
          author_event_times.append(edt)

  code_times = ([created_dt] if created_dt is not None else []) + push_times
  author_times = list(code_times) + author_event_times
  human_times = list(author_times)

  takeover_seqs = {p.seq for p in takeover_posts}
  for post in items:
    if post.kind == "body":
      continue
    if post.seq in takeover_seqs:
      author_times.append(post.when)
      human_times.append(post.when)
      continue
    if _is_any_hygiene_notice(post, trusted_notice_seqs) or sn.is_record(post):
      continue
    login_lower = post.author.strip().lower()
    if login_lower and login_lower in active_owners:
      author_times.append(post.when)
      human_times.append(post.when)
    elif login_lower and not login_lower.endswith("[bot]"):
      human_times.append(post.when)

  latest_code = max(code_times) if code_times else None
  latest_author = max(author_times) if author_times else None
  latest_human = max(human_times) if human_times else None
  return latest_code, latest_author, latest_human, push_times


def _unanswered_change_request(
    head_oid: str,
    items: list[gr.Post],
    push_times: list[dt.datetime],
    active_owners: set[str],
    takeover_posts: list[gr.Post],
    trusted_notice_seqs: set[int] | None = None,
) -> gr.Verdict | None:
  """Return latest write-access `REQUEST_CHANGES` at current head if unanswered."""
  found = gr.verdicts(items)
  if not found or found[-1].decision != "REQUEST_CHANGES":
    return None
  request = found[-1]
  if not gr.sha_matches(request.sha, head_oid):
    return None
  after = request.post.when
  if any(t > after for t in push_times):
    return None
  takeover_seqs = {p.seq for p in takeover_posts}
  for post in items:
    if post.seq <= request.post.seq:
      continue
    if post.seq in takeover_seqs:
      return None
    if _is_any_hygiene_notice(post, trusted_notice_seqs) or sn.is_record(post):
      continue
    if post.author.strip().lower() in active_owners:
      return None
  return request


def _extract_issue_pr_refs(
    issue: dict[str, Any],
    repo_lower: str,
) -> tuple[list[dict[str, Any]], list[dt.datetime], bool]:
  """Return `(same_repo_pr_refs, cross_ref_event_times, truncated)` for an issue."""
  tl_conn = issue.get("timelineItems") or {}
  tl_page = tl_conn.get("pageInfo") or {}
  if tl_page.get("hasPreviousPage") or tl_page.get("hasNextPage"):
    return [], [], True
  refs: list[dict[str, Any]] = []
  event_times: list[dt.datetime] = []
  for node in tl_conn.get("nodes") or []:
    if not isinstance(node, dict):
      continue
    src = node.get("source")
    if not isinstance(src, dict) or src.get("__typename") != "PullRequest":
      continue
    src_repo = str(((src.get("repository") or {}).get("nameWithOwner")) or "").lower()
    if src_repo and src_repo != repo_lower:
      continue
    if src.get("number") is None:
      continue
    refs.append(src)
    ev_dt = parse_iso(node.get("createdAt"))
    if ev_dt is not None:
      event_times.append(ev_dt)
  return refs, event_times, False


def _issue_activity_and_warn(
    issue: dict[str, Any],
    cross_ref_times: list[dt.datetime],
    merged_times: list[dt.datetime],
) -> tuple[dt.datetime | None, dt.datetime | None, bool]:
  """Compute `(activity_dt, last_warn_dt, has_post_warn_activity)` excluding hygiene warnings."""
  comments_truncated = bool(((issue.get("comments") or {}).get("pageInfo") or {}).get("hasPreviousPage"))
  comment_posts, trusted_notice_seqs = _build_issue_comment_posts(issue)
  warn_times = [
      p.when for p in comment_posts
      if _has_exact_marker(p, ISSUE_WARN_MARKERS, trusted_notice_seqs)
  ]
  other_comment_times = [
      p.when for p in comment_posts
      if not _has_exact_marker(p, ISSUE_WARN_MARKERS, trusted_notice_seqs)
  ]
  last_warn_dt = max(warn_times) if warn_times else None
  if comments_truncated:
    return None, last_warn_dt, False

  created_dt = parse_iso(issue.get("createdAt"))
  updated_dt = parse_iso(issue.get("updatedAt"))
  edited_dt = parse_iso(issue.get("lastEditedAt"))

  if last_warn_dt is None:
    times = [
        t for t in [created_dt, updated_dt, edited_dt, *other_comment_times, *cross_ref_times]
        if t is not None
    ]
    return (max(times) if times else None), None, False

  post_warn_times: list[dt.datetime] = [t for t in other_comment_times if t >= last_warn_dt]
  if edited_dt is not None and edited_dt > last_warn_dt:
    post_warn_times.append(edited_dt)
  post_warn_times.extend(t for t in cross_ref_times if t > last_warn_dt)
  post_warn_times.extend(t for t in merged_times if t > last_warn_dt)
  if (updated_dt is not None
      and (updated_dt - last_warn_dt).total_seconds() > UPDATED_AT_WARN_GRACE_SEC):
    post_warn_times.append(updated_dt)

  if post_warn_times:
    return max(post_warn_times), last_warn_dt, True

  pre_warn_times = [
      t for t in [created_dt, edited_dt, *other_comment_times, *cross_ref_times]
      if t is not None and t <= last_warn_dt
  ]
  activity_dt = max(pre_warn_times) if pre_warn_times else created_dt
  return activity_dt, last_warn_dt, False


def collect_active_milestone_links(
    issues: list[dict[str, Any]],
    now: dt.datetime,
    *,
    repo: str = DEFAULT_REPO,
    active_window_days: float = 14.0,
) -> tuple[set[int], set[int], set[int]]:
  """Return `(active_open_issue_nums, all_open_issue_nums, prs_linked_to_active_issue)`."""
  repo_lower = repo.lower()
  active_issues: set[int] = set()
  all_open_issues: set[int] = set()
  prs_with_active_issue: set[int] = set()

  for it in issues:
    if not isinstance(it, dict) or it.get("number") is None:
      continue
    num = int(it["number"])
    all_open_issues.add(num)
    refs, cross_ref_times, truncated = _extract_issue_pr_refs(it, repo_lower)
    merged_times = [
        t for p in refs if p.get("merged") and (t := parse_iso(p.get("mergedAt"))) is not None
    ]
    activity_dt, _, _ = _issue_activity_and_warn(it, cross_ref_times, merged_times)
    is_active = (
        truncated
        or activity_dt is None
        or ((now - activity_dt).total_seconds() / 86400.0) < active_window_days
    )
    if is_active:
      active_issues.add(num)
      for p in refs:
        prs_with_active_issue.add(int(p["number"]))
  return active_issues, all_open_issues, prs_with_active_issue


def _has_active_milestone_issue(
    pr: dict[str, Any],
    now: dt.datetime,
    *,
    repo: str,
    active_open_issues: set[int],
    all_open_issues: set[int],
    prs_with_active_issue: set[int],
    active_window_days: float,
) -> bool:
  pr_num = int(pr["number"])
  if pr_num in prs_with_active_issue:
    return True

  repo_lower = repo.lower()
  cir_conn = pr.get("closingIssuesReferences") or {}
  if (cir_conn.get("pageInfo") or {}).get("hasNextPage"):
    return True
  for node in cir_conn.get("nodes") or []:
    if not isinstance(node, dict) or node.get("number") is None:
      continue
    node_repo = str(((node.get("repository") or {}).get("nameWithOwner")) or "").lower()
    if node_repo and node_repo != repo_lower:
      continue
    if str(node.get("state") or "").upper() != "OPEN":
      continue
    issue_num = int(node["number"])
    if issue_num in active_open_issues:
      return True
    if issue_num not in all_open_issues:
      upd = parse_iso(node.get("updatedAt"))
      if upd is None or ((now - upd).total_seconds() / 86400.0) < active_window_days:
        return True

  text_refs = (
      extract_issue_refs(str(pr.get("body") or ""), repo=repo)
      | extract_issue_refs(str(pr.get("title") or ""), repo=repo)
  )
  return bool(text_refs & active_open_issues)


def select_stale_prs(
    prs: list[dict[str, Any]],
    now: dt.datetime,
    *,
    repo: str = DEFAULT_REPO,
    issues: list[dict[str, Any]] | None = None,
    changes_hours: float = 48.0,
    conflicting_pr_days: float = 14.0,
    draft_warn_days: float = 7.0,
    draft_close_days: float = 14.0,
    draft_notice_grace_days: float = 7.0,
) -> list[dict[str, Any]]:
  """Select PR hygiene actions aligned with `policy/workflow.md#workers`."""
  active_open_issues, all_open_issues, prs_with_active_issue = collect_active_milestone_links(
      issues or [], now, repo=repo, active_window_days=draft_close_days
  )
  selected: list[dict[str, Any]] = []

  for p in prs:
    if not isinstance(p, dict) or p.get("number") is None:
      continue
    if p.get("isInMergeQueue"):
      continue
    labels, labels_truncated = _extract_labels(p)
    if labels_truncated or (labels & PROTECTED_LABELS):
      continue
    items, trusted_notice_seqs, items_truncated = _build_pr_posts(p)
    if items_truncated:
      continue

    pr_num = int(p["number"])
    pr_author, _ = _author_login_and_bot(p.get("author"))

    # Honor open author-posted RELEASED, live review CLAIMs, and active HOLDs.
    if gr.open_release(items, author=pr_author) is not None:
      continue
    if any(c.ended_by is None and c.expires > now for c in gr.claims(items)):
      continue
    if any(h.state(now) == "active" for h in gr.holds(items)):
      continue

    takeover_posts = _authorized_takeover_posts(items, pr_author)
    active_owners: set[str] = set()
    if pr_author:
      active_owners.add(pr_author.strip().lower())
    for tp in takeover_posts:
      if tp.author:
        active_owners.add(tp.author.strip().lower())

    latest_code_dt, latest_author_dt, latest_human_dt, push_times = _pr_activity(
        p, items, active_owners, takeover_posts, trusted_notice_seqs
    )
    if latest_author_dt is None:
      continue
    latest_code_dt = latest_code_dt or latest_author_dt
    latest_human_dt = latest_human_dt or latest_author_dt

    author_idle_days = (now - latest_author_dt).total_seconds() / 86400.0
    code_idle_days = (now - latest_code_dt).total_seconds() / 86400.0
    human_idle_days = (now - latest_human_dt).total_seconds() / 86400.0

    draft_warn_dt = max(
        (
            post.when for post in items
            if _has_exact_marker(post, DRAFT_CHECKIN_MARKERS, trusted_notice_seqs)
        ),
        default=None,
    )
    last_hygiene_dt = max(
        (post.when for post in items if _is_any_hygiene_notice(post, trusted_notice_seqs)),
        default=None,
    )
    has_stale_label = STALE_LABEL in labels
    is_draft = bool(p.get("isDraft"))

    if not is_draft:
      head_oid = str(p.get("headRefOid") or "")
      node_id = str(p.get("id") or "")
      req = _unanswered_change_request(
          head_oid, items, push_times, active_owners, takeover_posts, trusted_notice_seqs
      )
      if req is not None:
        req_hours = (now - req.post.when).total_seconds() / 3600.0
        if req_hours >= changes_hours and node_id:
          selected.append({
              "number": pr_num,
              "node_id": node_id,
              "action": "pr_convert_to_draft",
              "reason": "unanswered_request_changes",
              "days": int(req_hours // 24),
              "hours": int(req_hours),
              "comment": PR_TO_DRAFT_CHANGES_COMMENT.format(
                  sha=gr.short(req.sha), hours=int(changes_hours)
              ),
          })
          continue

      if (str(p.get("mergeable") or "").upper() == "CONFLICTING"
          and code_idle_days >= conflicting_pr_days
          and author_idle_days >= conflicting_pr_days
          and human_idle_days >= CONFLICTING_HUMAN_GRACE_DAYS
          and node_id):
        selected.append({
            "number": pr_num,
            "node_id": node_id,
            "action": "pr_convert_to_draft",
            "reason": "stale_conflicting_pr",
            "days": int(min(code_idle_days, author_idle_days)),
            "comment": PR_TO_DRAFT_CONFLICTING_COMMENT.format(days=int(conflicting_pr_days)),
        })
        continue

      if has_stale_label and draft_warn_dt is not None and latest_author_dt > draft_warn_dt:
        selected.append({
            "number": pr_num,
            "action": "pr_unmark_stale",
            "reason": "author_activity_resumed",
            "days": 0,
        })
      continue

    # Draft PRs: unmark if active again, warn at >= draft_warn_days, close at >= draft_close_days
    # only when a marked check-in notice is >= draft_notice_grace_days old and no active recent
    # milestone issue is linked.
    has_post_activity_notice = draft_warn_dt is not None and draft_warn_dt >= latest_author_dt
    if author_idle_days < draft_warn_days:
      if has_stale_label and draft_warn_dt is not None and latest_author_dt > draft_warn_dt:
        selected.append({
            "number": pr_num,
            "action": "pr_unmark_stale",
            "reason": "author_activity_resumed",
            "days": 0,
        })
      continue

    if not has_post_activity_notice:
      if (last_hygiene_dt is not None
          and ((now - last_hygiene_dt).total_seconds() / 3600.0) < NOTICE_COOLDOWN_HOURS):
        continue
      selected.append({
          "number": pr_num,
          "action": "pr_warn_draft",
          "reason": "stale_draft_checkin",
          "days": int(author_idle_days),
          "comment": PR_DRAFT_WARN_COMMENT.format(
              days=int(draft_warn_days),
              grace_days=int(draft_notice_grace_days),
              close_days=int(draft_close_days),
          ),
      })
      continue

    assert draft_warn_dt is not None
    notice_age_days = (now - draft_warn_dt).total_seconds() / 86400.0
    if author_idle_days >= draft_close_days and notice_age_days >= draft_notice_grace_days:
      if _has_active_milestone_issue(
          p,
          now,
          repo=repo,
          active_open_issues=active_open_issues,
          all_open_issues=all_open_issues,
          prs_with_active_issue=prs_with_active_issue,
          active_window_days=draft_close_days,
      ):
        continue
      selected.append({
          "number": pr_num,
          "action": "pr_close_draft",
          "reason": "stale_draft_close",
          "days": int(author_idle_days),
          "notice_days": int(notice_age_days),
          "comment": PR_DRAFT_CLOSE_COMMENT.format(
              days=int(draft_close_days), grace_days=int(draft_notice_grace_days)
          ),
      })

  selected.sort(key=lambda r: (0 if r["action"] == "pr_unmark_stale" else 1, -r["days"], r["number"]))
  return selected


def _format_pr_refs(pr_nums: list[int], limit: int = 5) -> str:
  unique = sorted(set(pr_nums))
  shown = ", ".join(f"#{n}" for n in unique[:limit])
  extra = len(unique) - limit
  return f"{shown} (and {extra} more)" if extra > 0 else shown


def _check_issue_windows(warn: float, close: float, grace: float) -> None:
  if not (warn >= 14 and close >= 21 and grace >= 7):
    raise ValueError("Issue check-ins require 14 quiet days, 21 before closure and 7 for replies")


def select_stale_issues(
    issues: list[dict[str, Any]],
    now: dt.datetime,
    *,
    doc_refs: set[int],
    repo: str = DEFAULT_REPO,
    merged_issue_days: float = 14.0,
    dormant_issue_warn_days: float = 14.0,
    dormant_issue_close_days: float = 21.0,
    dormant_issue_grace_days: float = 7.0,
) -> list[dict[str, Any]]:
  """Require a full reply window even when a cross-referenced PR has merged."""
  _check_issue_windows(dormant_issue_warn_days, dormant_issue_close_days, dormant_issue_grace_days)
  repo_lower = repo.lower()
  selected: list[dict[str, Any]] = []

  for it in issues:
    if not isinstance(it, dict) or it.get("number") is None:
      continue
    num = int(it["number"])
    # A manually linked PR need not appear in the cross-reference timeline.
    if num in doc_refs or (it.get("closedByPullRequestsReferences") or {}).get("totalCount") != 0:
      continue
    author_login, _ = _author_login_and_bot(it.get("author"))
    if author_login.lower() in PROTECTED_ISSUE_AUTHORS:
      continue
    labels, labels_truncated = _extract_labels(it)
    if labels_truncated or (labels & PROTECTED_LABELS):
      continue

    refs, cross_ref_times, tl_truncated = _extract_issue_pr_refs(it, repo_lower)
    # Fail safe: if cross-references are truncated, skip rather than risk missing an open PR.
    if tl_truncated:
      continue

    # Defer issues with any currently open same-repo PR to a later run (even if that PR closes now).
    if any(p.get("state") == "OPEN" for p in refs):
      continue

    merged_prs = [p for p in refs if p.get("merged")]
    merged_times = [t for p in merged_prs if (t := parse_iso(p.get("mergedAt"))) is not None]
    activity_dt, last_warn_dt, has_post_warn_activity = _issue_activity_and_warn(
        it, cross_ref_times, merged_times
    )
    if activity_dt is None or parse_iso(it.get("updatedAt")) is None:
      continue

    has_stale_label = STALE_LABEL in labels

    # A PR may implement just one milestone or merely mention this issue.
    if len(merged_times) != len(merged_prs):
      continue
    idle_days = (now - max([activity_dt, *merged_times])).total_seconds() / 86400.0
    warn_days = max(dormant_issue_warn_days, merged_issue_days) if merged_prs else dormant_issue_warn_days
    has_post_activity_warn = (
        last_warn_dt is not None and (not has_post_warn_activity) and last_warn_dt >= activity_dt
    )

    if idle_days < warn_days:
      if has_post_warn_activity and last_warn_dt is not None and has_stale_label:
        selected.append({
            "number": num,
            "action": "issue_unmark_stale",
            "reason": "activity_resumed",
            "days": 0,
        })
      continue

    if not has_post_activity_warn:
      assignees = it.get("assignees") or {}
      if (assignees.get("pageInfo") or {}).get("hasNextPage"):
        continue
      contacts = [it.get("author"), *(assignees.get("nodes") or [])]
      mentions = dict.fromkeys(
          f"@{login} " for login, bot in map(_author_login_and_bot, contacts) if login and not bot
      )
      context = ""
      if merged_prs:
        prs = _format_pr_refs([int(p["number"]) for p in merged_prs])
        context = f" Related work landed in {prs}. Is anything still missing?"
      selected.append({
          "number": num,
          "action": "issue_warn_dormant",
          "reason": "dormant_stale_warning",
          "days": int(idle_days),
          "comment": ISSUE_DORMANT_WARN_COMMENT.format(
              mentions="".join(mentions), context=context, grace_days=dormant_issue_grace_days
          ),
      })
      continue

    assert last_warn_dt is not None
    warn_age_days = (now - last_warn_dt).total_seconds() / 86400.0
    if idle_days >= dormant_issue_close_days and warn_age_days >= dormant_issue_grace_days:
      selected.append({
          "number": num,
          "action": "issue_close_dormant",
          "reason": "unanswered_issue_checkin",
          "updated_at": it["updatedAt"],
          "state_reason": "not_planned",
          "days": int(idle_days),
          "warn_days": int(warn_age_days),
          "comment": ISSUE_DORMANT_CLOSE_COMMENT.format(
              grace_days=dormant_issue_grace_days
          ),
      })

  selected.sort(
      key=lambda r: (0 if r["action"] == "issue_unmark_stale" else 1, -r["days"], r["number"])
  )
  return selected


def _graphql_paginate(
    owner: str,
    name: str,
    query: str,
    field: str,
    *,
    runner: Any = subprocess.run,
) -> list[dict[str, Any]]:
  items: list[dict[str, Any]] = []
  cursor: str | None = None
  seen_cursors: set[str] = set()
  while True:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}", "-f", f"owner={owner}", "-f", f"name={name}"]
    if cursor:
      cmd.extend(["-f", f"cursor={cursor}"])
    proc = runner(cmd, capture_output=True, text=True, timeout=GH_READ_TIMEOUT_SEC, check=False)
    if proc.returncode != 0:
      raise RuntimeError(
          f"gh api graphql failed (rc={proc.returncode}): {(proc.stderr or proc.stdout).strip()[:240]}"
      )
    payload = json.loads(proc.stdout)
    if payload.get("errors"):
      raise RuntimeError(f"GraphQL returned errors (fail-closed): {str(payload['errors'])[:240]}")
    block = (((payload.get("data") or {}).get("repository")) or {}).get(field)
    if not isinstance(block, dict):
      raise RuntimeError(f"GraphQL response missing repository.{field}")
    for node in block.get("nodes") or []:
      if isinstance(node, dict):
        items.append(node)
    page = block.get("pageInfo") or {}
    if not page.get("hasNextPage"):
      break
    next_cursor = page.get("endCursor")
    if not next_cursor or not isinstance(next_cursor, str) or next_cursor in seen_cursors:
      raise RuntimeError(f"GraphQL pagination cursor stalled/repeated for {field}: {next_cursor!r}")
    seen_cursors.add(next_cursor)
    cursor = next_cursor
  return items


def _post_comment(repo: str, num: int, body: str, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "-X", "POST", f"repos/{repo}/issues/{num}/comments", "--input", "-"],
        input=json.dumps({"body": body}),
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
  except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
    detail = getattr(exc, "stderr", None) or str(exc)
    print(f"stale_hygiene: failed to post comment on #{num}: {str(detail).strip()[:200]}", file=sys.stderr)
    return False
  if proc.returncode != 0:
    print(
        f"stale_hygiene: failed to post comment on #{num} (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  return True


def _add_label(repo: str, num: int, label: str, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "-X", "POST", f"repos/{repo}/issues/{num}/labels", "--input", "-"],
        input=json.dumps({"labels": [label]}),
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
  except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
    detail = getattr(exc, "stderr", None) or str(exc)
    print(f"stale_hygiene: failed to add label {label!r} on #{num}: {str(detail).strip()[:200]}", file=sys.stderr)
    return False
  if proc.returncode != 0:
    print(
        f"stale_hygiene: failed to add label {label!r} on #{num} (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  return True


def _remove_label(repo: str, num: int, label: str, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "-X", "DELETE", f"repos/{repo}/issues/{num}/labels/{label}"],
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=False,
    )
  except subprocess.TimeoutExpired as exc:
    print(f"stale_hygiene: timed out removing label {label!r} on #{num}: {exc}", file=sys.stderr)
    return False
  if proc.returncode != 0 and "404" not in (proc.stderr or ""):
    print(
        f"stale_hygiene: failed to remove label {label!r} on #{num} (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  return True


def _convert_pr_to_draft(node_id: str, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "graphql", "-f", f"query={sn.DRAFT_MUTATION}", "-f", f"id={node_id}"],
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
  except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
    detail = getattr(exc, "stderr", None) or str(exc)
    print(f"stale_hygiene: convertPullRequestToDraft failed: {str(detail).strip()[:200]}", file=sys.stderr)
    return False
  if proc.returncode != 0:
    print(
        f"stale_hygiene: convertPullRequestToDraft failed (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  try:
    payload = json.loads(proc.stdout)
  except json.JSONDecodeError:
    print("stale_hygiene: convertPullRequestToDraft returned invalid JSON", file=sys.stderr)
    return False
  if payload.get("errors"):
    print(
        f"stale_hygiene: convertPullRequestToDraft errors: {str(payload['errors'])[:200]}",
        file=sys.stderr,
    )
    return False
  return bool(
      (((payload.get("data") or {}).get("convertPullRequestToDraft") or {}).get("pullRequest") or {})
      .get("isDraft")
  )


def _close_pr(repo: str, num: int, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "-X", "PATCH", f"repos/{repo}/pulls/{num}", "--input", "-"],
        input=json.dumps({"state": "closed"}),
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
  except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
    detail = getattr(exc, "stderr", None) or str(exc)
    print(f"stale_hygiene: failed to close PR #{num}: {str(detail).strip()[:200]}", file=sys.stderr)
    return False
  if proc.returncode != 0:
    print(
        f"stale_hygiene: failed to close PR #{num} (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  return True


def _close_issue(repo: str, num: int, *, runner: Any = subprocess.run) -> bool:
  try:
    proc = runner(
        ["gh", "api", "-X", "PATCH", f"repos/{repo}/issues/{num}", "--input", "-"],
        input=json.dumps({"state": "closed", "state_reason": "not_planned"}),
        capture_output=True,
        text=True,
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
  except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
    detail = getattr(exc, "stderr", None) or str(exc)
    print(f"stale_hygiene: failed to close issue #{num}: {str(detail).strip()[:200]}", file=sys.stderr)
    return False
  if proc.returncode != 0:
    print(
        f"stale_hygiene: failed to close issue #{num} (rc={proc.returncode}): "
        f"{(proc.stderr or proc.stdout).strip()[:200]}",
        file=sys.stderr,
    )
    return False
  return True


def apply_actions(
    repo: str,
    pr_actions: list[dict[str, Any]],
    issue_actions: list[dict[str, Any]],
    *,
    runner: Any = subprocess.run,
    sleep: Any = time.sleep,
) -> int:
  """Execute selected PR and issue actions fail-closed; return count of failed items."""
  failures = 0

  for rec in pr_actions:
    num = int(rec["number"])
    action = rec["action"]
    if action == "pr_unmark_stale":
      if not _remove_label(repo, num, STALE_LABEL, runner=runner):
        failures += 1
      sleep(0.5)
    elif action == "pr_convert_to_draft":
      if not _convert_pr_to_draft(str(rec["node_id"]), runner=runner):
        failures += 1
        continue
      sleep(0.5)
      if not _post_comment(repo, num, rec["comment"], runner=runner):
        failures += 1
      sleep(0.8)
    elif action == "pr_warn_draft":
      if not _post_comment(repo, num, rec["comment"], runner=runner):
        failures += 1
        continue
      sleep(0.5)
      if not _add_label(repo, num, STALE_LABEL, runner=runner):
        failures += 1
      sleep(0.8)
    elif action == "pr_close_draft":
      # Fail-closed: never close without the explanatory comment succeeding first.
      if not _post_comment(repo, num, rec["comment"], runner=runner):
        failures += 1
        continue
      sleep(0.5)
      if not _close_pr(repo, num, runner=runner):
        failures += 1
      sleep(0.8)

  for rec in issue_actions:
    num = int(rec["number"])
    action = rec["action"]
    if action == "issue_unmark_stale":
      if not _remove_label(repo, num, STALE_LABEL, runner=runner):
        failures += 1
      sleep(0.5)
    elif action == "issue_warn_dormant":
      if not _post_comment(repo, num, rec["comment"], runner=runner):
        failures += 1
        continue
      sleep(0.5)
      if not _add_label(repo, num, STALE_LABEL, runner=runner):
        failures += 1
      sleep(0.8)
    elif action == "issue_close_dormant":
      # A reply may have arrived while we paginated or processed other actions.
      try:
        current = runner(
            ["gh", "api", f"repos/{repo}/issues/{num}"],
            capture_output=True, text=True, timeout=GH_READ_TIMEOUT_SEC, check=True,
        )
        live = json.loads(current.stdout)
      except (subprocess.SubprocessError, json.JSONDecodeError) as exc:
        print(f"Could not recheck issue #{num}: {exc}", file=sys.stderr)
        failures += 1
        continue
      if (live.get("state") != "open" or not rec.get("updated_at")
          or live.get("updated_at") != rec["updated_at"]):
        print(f"Skipping changed issue #{num}", file=sys.stderr)
        continue
      if not _post_comment(repo, num, rec["comment"], runner=runner):
        failures += 1
        continue
      sleep(0.5)
      if not _close_issue(repo, num, runner=runner):
        failures += 1
      sleep(0.8)

  return failures


PR_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 25, after: $cursor, orderBy: {field: UPDATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        id number title body url isDraft isInMergeQueue mergeable headRefOid
        createdAt updatedAt authorAssociation
        author { __typename login }
        labels(first: 50) { pageInfo { hasNextPage } nodes { name } }
        commits(last: 1) { nodes { commit { committedDate } } }
        comments(last: 100) {
          pageInfo { hasPreviousPage }
          nodes { createdAt body url authorAssociation author { __typename login } }
        }
        reviews(last: 100) {
          pageInfo { hasPreviousPage }
          nodes {
            submittedAt state body url authorAssociation
            commit { oid }
            author { __typename login }
          }
        }
        timelineItems(last: 50, itemTypes: [
          PULL_REQUEST_COMMIT,
          HEAD_REF_FORCE_PUSHED_EVENT,
          READY_FOR_REVIEW_EVENT,
          CONVERT_TO_DRAFT_EVENT,
          REOPENED_EVENT
        ]) {
          pageInfo { hasPreviousPage }
          nodes {
            __typename
            ... on PullRequestCommit { commit { oid committedDate } }
            ... on HeadRefForcePushedEvent { createdAt actor { __typename login } }
            ... on ReadyForReviewEvent { createdAt actor { __typename login } }
            ... on ConvertToDraftEvent { createdAt actor { __typename login } }
            ... on ReopenedEvent { createdAt actor { __typename login } }
          }
        }
        closingIssuesReferences(first: 20) {
          pageInfo { hasNextPage }
          nodes { number state updatedAt repository { nameWithOwner } }
        }
      }
    }
  }
}
"""

ISSUE_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    issues(states: OPEN, first: 30, after: $cursor, orderBy: {field: UPDATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number createdAt updatedAt lastEditedAt url
        closedByPullRequestsReferences(first: 1, includeClosedPrs: false) { totalCount }
        assignees(first: 50) { pageInfo { hasNextPage } nodes { __typename login } }
        author { __typename login }
        labels(first: 50) { pageInfo { hasNextPage } nodes { name } }
        comments(last: 100) {
          pageInfo { hasPreviousPage }
          nodes { createdAt body url authorAssociation author { __typename login } }
        }
        timelineItems(last: 100, itemTypes: [CROSS_REFERENCED_EVENT]) {
          pageInfo { hasPreviousPage }
          nodes {
            ... on CrossReferencedEvent {
              createdAt
              source {
                __typename
                ... on PullRequest { number state merged mergedAt updatedAt repository { nameWithOwner } }
              }
            }
          }
        }
      }
    }
  }
}
"""


def _validate_args(args: argparse.Namespace) -> None:
  if "/" not in args.repo or len(args.repo.split("/")) != 2 or not all(args.repo.split("/")):
    raise ValueError(f"--repo must be OWNER/NAME, got {args.repo!r}")
  for flag, val in (
      ("--changes-hours", args.changes_hours),
      ("--conflicting-pr-days", args.conflicting_pr_days),
      ("--draft-warn-days", args.draft_warn_days),
      ("--draft-close-days", args.draft_close_days),
      ("--draft-notice-grace-days", args.draft_notice_grace_days),
      ("--merged-issue-days", args.merged_issue_days),
      ("--dormant-issue-warn-days", args.dormant_issue_warn_days),
      ("--dormant-issue-close-days", args.dormant_issue_close_days),
      ("--dormant-issue-grace-days", args.dormant_issue_grace_days),
  ):
    if val < 1.0:
      raise ValueError(f"{flag} must be >= 1, got {val}")
  if args.draft_close_days < args.draft_warn_days:
    raise ValueError("--draft-close-days must be >= --draft-warn-days")
  if args.draft_close_days < args.draft_notice_grace_days:
    raise ValueError("--draft-close-days must be >= --draft-notice-grace-days")
  _check_issue_windows(
      args.dormant_issue_warn_days, args.dormant_issue_close_days, args.dormant_issue_grace_days
  )
  if args.dormant_issue_close_days < args.dormant_issue_warn_days:
    raise ValueError("--dormant-issue-close-days must be >= --dormant-issue-warn-days")
  if args.dormant_issue_close_days < args.dormant_issue_grace_days:
    raise ValueError("--dormant-issue-close-days must be >= --dormant-issue-grace-days")
  if not (0 <= args.max_per_run <= MAX_PER_RUN_CEILING):
    raise ValueError(f"--max-per-run must be in [0, {MAX_PER_RUN_CEILING}], got {args.max_per_run}")


def main(argv: list[str] | None = None) -> int:
  p = argparse.ArgumentParser(description="Bounded daily stale PR and inactive issue hygiene.")
  p.add_argument("--repo", default=DEFAULT_REPO)
  p.add_argument("--apply", action="store_true", help="Actually execute eligible actions (default: dry-run).")
  p.add_argument("--changes-hours", type=float, default=48.0)
  p.add_argument("--conflicting-pr-days", type=float, default=14.0)
  p.add_argument("--draft-warn-days", type=float, default=7.0)
  p.add_argument("--draft-close-days", type=float, default=14.0)
  p.add_argument("--draft-notice-grace-days", type=float, default=7.0)
  p.add_argument("--merged-issue-days", type=float, default=14.0,
                 help="Minimum quiet days before checking in after a related PR merges.")
  p.add_argument("--dormant-issue-warn-days", type=float, default=14.0)
  p.add_argument("--dormant-issue-close-days", type=float, default=21.0)
  p.add_argument("--dormant-issue-grace-days", type=float, default=7.0)
  p.add_argument("--max-per-run", type=int, default=MAX_PER_RUN_DEFAULT)
  args = p.parse_args(argv)
  _validate_args(args)

  owner, name = args.repo.split("/", 1)
  now = dt.datetime.now(dt.timezone.utc)
  doc_refs = collect_doc_referenced_issues(ROOT, repo=args.repo)
  prs = _graphql_paginate(owner, name, PR_QUERY, "pullRequests")
  issues = _graphql_paginate(owner, name, ISSUE_QUERY, "issues")

  stale_prs = select_stale_prs(
      prs,
      now,
      repo=args.repo,
      issues=issues,
      changes_hours=args.changes_hours,
      conflicting_pr_days=args.conflicting_pr_days,
      draft_warn_days=args.draft_warn_days,
      draft_close_days=args.draft_close_days,
      draft_notice_grace_days=args.draft_notice_grace_days,
  )[: args.max_per_run]
  stale_issues = select_stale_issues(
      issues,
      now,
      doc_refs=doc_refs,
      repo=args.repo,
      merged_issue_days=args.merged_issue_days,
      dormant_issue_warn_days=args.dormant_issue_warn_days,
      dormant_issue_close_days=args.dormant_issue_close_days,
      dormant_issue_grace_days=args.dormant_issue_grace_days,
  )[: args.max_per_run]

  summary = {
      "repo": args.repo,
      "apply": args.apply,
      "protected_doc_refs": len(doc_refs),
      "open_prs": len(prs),
      "open_issues": len(issues),
      "selected_prs": stale_prs,
      "selected_issues": stale_issues,
  }
  print(json.dumps(summary, indent=2))

  if not args.apply:
    return 0

  failures = apply_actions(args.repo, stale_prs, stale_issues)
  return 1 if failures else 0


if __name__ == "__main__":
  raise SystemExit(main())
