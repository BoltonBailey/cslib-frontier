#!/usr/bin/env python3
"""Report how the local copies of unmerged upstream work compare with upstream.

Usage:
    scripts/upstream_sync.py [--offline] [--impact] [--stale-days N] [--json]

Modules copied from work that has not yet merged into cslib carry one of these markers:

    -- upstream: submitted #N @SHA            a copy of an open cslib pull request at head SHA
    -- upstream: vendored <owner>:<branch> @SHA (unsubmitted)
                                              a copy of a branch of <owner>'s fork of cslib with
                                              no pull request yet; without `<owner>:`, the owner is
                                              the first component of the branch name

For every such module the script reports one of:

    MERGED    the pull request has merged: bump the cslib pin past it and replace the copy
              with a deprecated shim (file rule 3 of AGENTS.md)
    MOVED     the pull request or branch head moved since the copy: re-sync the copy
    CLOSED    the pull request was closed unmerged: decide whether to keep the copy
    CURRENT   the copy matches the current head (open PRs inactive for >= `--stale-days` are noted)
    UNTRACKED the marker records no SHA, so drift cannot be checked

Markers can also introduce copied blocks in otherwise candidate modules; each is checked.
With `--impact` (or `--json`), reports how many local `CslibFrontier` modules each `submitted`
PR or `vendored` branch directly unblocks and transitively supports once merged/adopted.
It also compares the cslib pin in `lakefile.toml` with upstream `main`. It needs `gh` and
`git` with network access; `--offline` only inspects local files.
The pin comparison reports CURRENT, DIFFERS or UNTRACKED; unequal hashes alone do not
establish whether the pin is behind upstream.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import datetime as dt
import json
import pathlib
import subprocess
import sys
import tomllib
from typing import Any

from upstream import SUBMITTED_RE, VENDORED_RE, upstream_markers

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "leanprover/cslib"
DEFAULT_STALE_DAYS = 30
IMPACT_KEYS = (
    "module_count",
    "block_module_count",
    "loc",
    "direct_importers",
    "direct_unblocks",
    "transitive_downstream",
    "transitive_downstream_with_blocks",
)


def run(*args: str) -> str:
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def markers(only_copies: bool = False) -> list[tuple[pathlib.Path, str]]:
    found = []
    for path in sorted((ROOT / "CslibFrontier").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        if (
            only_copies
            and "submitted" not in text
            and "vendored" not in text
            and "subset of" not in text
        ):
            continue
        for status in upstream_markers(text):
            found.append((path.relative_to(ROOT), status))
    return found


def same(recorded: str | None, head: str) -> bool:
    return recorded is not None and head.startswith(recorded)


def read_pinned_cslib_rev(root: pathlib.Path | None = None) -> str | None:
    base = ROOT if root is None else root
    lakefile = base / "lakefile.toml"
    if not lakefile.is_file():
        return None
    config = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    return next(
        (dep.get("rev") for dep in config.get("require", []) if dep.get("name") == "cslib"),
        None,
    )


def utc_now() -> dt.datetime:
    return dt.datetime.now(dt.timezone.utc)


def days_since(iso_timestamp: str | None, now: dt.datetime | None = None) -> int | None:
    """Parse an ISO-8601 GitHub timestamp (e.g. `2026-03-01T12:00:00Z`) and return elapsed days."""
    if not iso_timestamp or not isinstance(iso_timestamp, str):
        return None
    try:
        parsed = dt.datetime.fromisoformat(iso_timestamp.replace("Z", "+00:00"))
    except ValueError:
        return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=dt.timezone.utc)
    ref = utc_now() if now is None else now
    return max(0, (ref - parsed).days)


def _extract_impact(row: dict[str, Any]) -> dict[str, Any]:
    return {key: row[key] for key in IMPACT_KEYS}


def _empty_impact(file_count: int) -> dict[str, Any]:
    base = {key: 0 for key in IMPACT_KEYS}
    base["module_count"] = file_count
    return base


def compute_downstream_impacts(
    root: pathlib.Path | None = None,
) -> tuple[dict[int, dict[str, Any]], dict[tuple[str, str], dict[str, Any]]]:
    """Return `(pr_impacts, branch_impacts)` using `upstream_plan`'s DAG scanner."""
    script_dir = str(pathlib.Path(__file__).resolve().parent)
    if script_dir not in sys.path:
        sys.path.insert(0, script_dir)
    import upstream_plan  # noqa: PLC0415

    graph = upstream_plan.scan_repository(root=ROOT if root is None else root)
    sub_rows, vend_rows = graph.in_flight_impact()
    pr_map = {r["pr"]: _extract_impact(r) for r in sub_rows}
    branch_map = {(r["owner"], r["branch"]): _extract_impact(r) for r in vend_rows}
    return pr_map, branch_map


def _format_impact_suffix(imp: dict[str, Any]) -> str:
    extra_blk = ""
    if imp["block_module_count"]:
        extra_blk = f", {imp['block_module_count']} block copy(ies)"
        if imp["transitive_downstream_with_blocks"] > imp["transitive_downstream"]:
            extra_blk += (
                f", {imp['transitive_downstream_with_blocks']} downstream w/ blocks"
            )
    return (
        f"unblocks {imp['direct_unblocks']}, "
        f"{imp['transitive_downstream']} transitive downstream{extra_blk}"
    )


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--offline", action="store_true", help="list local markers without network")
    parser.add_argument(
        "--impact",
        action="store_true",
        help="include downstream DAG unblock and fan-out counts per PR and vendored branch",
    )
    parser.add_argument(
        "--stale-days",
        type=int,
        default=DEFAULT_STALE_DAYS,
        help=f"days without updates before flagging an open PR as stale (default: {DEFAULT_STALE_DAYS})",
    )
    parser.add_argument("--json", action="store_true", help="emit deterministic JSON report")
    opts = parser.parse_args(argv)

    prs: dict[int, list[tuple[pathlib.Path, str | None]]] = defaultdict(list)
    branches: dict[tuple[str, str], list[tuple[pathlib.Path, str | None]]] = defaultdict(list)
    for path, status in markers(only_copies=True):
        if m := SUBMITTED_RE.match(status):
            prs[int(m.group("pr"))].append((path, m.group("sha")))
        elif m := VENDORED_RE.match(status):
            branch = m.group("branch")
            owner = m.group("owner") or branch.split("/")[0]
            branches[(owner, branch)].append((path, m.group("sha")))

    need_impact = opts.impact or opts.json
    pr_impacts: dict[int, dict[str, Any]] = {}
    branch_impacts: dict[tuple[str, str], dict[str, Any]] = {}
    if need_impact and (prs or branches):
        pr_impacts, branch_impacts = compute_downstream_impacts(ROOT)

    if opts.offline:
        if opts.json:
            pinned = read_pinned_cslib_rev(ROOT)
            payload = {
                "mode": "offline",
                "pin": {"recorded": pinned, "upstream_main": None, "state": "OFFLINE"},
                "submitted_prs": [
                    {
                        "pr": pr,
                        "label": f"#{pr}",
                        "file_count": len(files),
                        "files": [
                            {"path": p.as_posix(), "recorded_sha": sha} for p, sha in files
                        ],
                        "impact": pr_impacts.get(pr, _empty_impact(len(files))),
                    }
                    for pr, files in sorted(prs.items())
                ],
                "vendored_branches": [
                    {
                        "owner": owner,
                        "branch": branch,
                        "label": f"{owner}:{branch}",
                        "file_count": len(files),
                        "files": [
                            {"path": p.as_posix(), "recorded_sha": sha} for p, sha in files
                        ],
                        "impact": branch_impacts.get((owner, branch), _empty_impact(len(files))),
                    }
                    for (owner, branch), files in sorted(branches.items())
                ],
            }
            print(json.dumps(payload, indent=2))
            return

        for pr, files in sorted(prs.items()):
            line = f"#{pr}: {len(files)} file(s)"
            if opts.impact:
                line += f" ({_format_impact_suffix(pr_impacts.get(pr, _empty_impact(len(files))))})"
            print(line)
        for (owner, branch), files in sorted(branches.items()):
            line = f"{owner}:{branch}: {len(files)} file(s)"
            if opts.impact:
                imp = branch_impacts.get((owner, branch), _empty_impact(len(files)))
                line += f" ({_format_impact_suffix(imp)})"
            print(line)
        return

    pinned = read_pinned_cslib_rev(ROOT)
    main_head = run("git", "ls-remote", f"https://github.com/{REPO}", "refs/heads/main").split()[0]
    pin_state = "UNTRACKED" if not pinned else "CURRENT" if same(pinned, main_head) else "DIFFERS"
    if not opts.json:
        print(f"cslib pin {(pinned or '?')[:8]}, upstream main {main_head[:8]}: {pin_state}")

    now = utc_now()
    pr_reports: list[dict[str, Any]] = []
    branch_reports: list[dict[str, Any]] = []
    attention: list[dict[str, Any]] = []

    def add_attention(target: str, kind: str, reason: str | None, imp: dict[str, Any] | None) -> None:
        if reason is None:
            return
        item: dict[str, Any] = {"target": target, "kind": kind, "reason": reason}
        if imp is not None:
            item["direct_unblocks"] = imp["direct_unblocks"]
            item["transitive_downstream"] = imp["transitive_downstream"]
        attention.append(item)

    for pr, files in sorted(prs.items()):
        info = json.loads(
            run(
                "gh",
                "pr",
                "view",
                str(pr),
                "--repo",
                REPO,
                "--json",
                "state,headRefOid,mergeCommit,title,updatedAt",
            )
        )
        head = info["headRefOid"]
        pr_state = info["state"]
        merge_oid = (info.get("mergeCommit") or {}).get("oid")
        updated_at = info.get("updatedAt")
        age_days = days_since(updated_at, now=now)
        is_stale = (
            pr_state == "OPEN"
            and opts.stale_days >= 0
            and age_days is not None
            and age_days >= opts.stale_days
        )

        file_rows: list[dict[str, Any]] = []
        verdicts_seen: set[str] = set()
        for path, sha in files:
            if pr_state == "MERGED":
                verdict = f"MERGED as {(merge_oid or '?')[:8]}"
                status_code = "MERGED"
            elif pr_state == "CLOSED":
                verdict = "CLOSED"
                status_code = "CLOSED"
            elif sha is None:
                verdict = "UNTRACKED"
                status_code = "UNTRACKED"
            elif same(sha, head):
                verdict = "CURRENT"
                status_code = "CURRENT"
            else:
                verdict = f"MOVED to {head[:8]}"
                status_code = "MOVED"
            verdicts_seen.add(status_code)
            file_rows.append({
                "path": path.as_posix(),
                "recorded_sha": sha,
                "status": status_code,
                "verdict": verdict,
            })
            if not opts.json:
                print(f"#{pr} {verdict:<22} {path}")

        imp = pr_impacts.get(pr, _empty_impact(len(files))) if need_impact else None
        if pr_state == "MERGED":
            action = "adopt_and_shim"
            reason = f"merged as {(merge_oid or '?')[:8]}: bump pin and replace copies with deprecated shims"
        elif pr_state == "CLOSED":
            action = "closed_unmerged"
            reason = "closed unmerged: decide whether to adopt locally, re-submit, or drop"
        elif "MOVED" in verdicts_seen:
            action = "resync_copy"
            reason = f"head moved to {head[:8]}: inspect diff and re-sync"
        elif "UNTRACKED" in verdicts_seen:
            action = "record_sha"
            reason = "marker lacks @SHA: record copied commit hash"
        elif is_stale:
            action = "stale_open_pr"
            reason = f"open PR inactive for {age_days}d (>= {opts.stale_days}d)"
        else:
            action = "none"
            reason = None

        add_attention(f"#{pr}", action, reason, imp)

        if not opts.json and (is_stale or pr_state == "CLOSED"):
            tag = f"STALE ({age_days}d inactive)" if is_stale else "CLOSED UNMERGED"
            title_s = f" {info['title']!r}" if info.get("title") else ""
            suffix = f" ({_format_impact_suffix(imp)})" if imp is not None else ""
            print(f"#{pr} note: {tag}{title_s}{suffix}")
        elif not opts.json and opts.impact and imp is not None:
            print(f"#{pr} impact: {_format_impact_suffix(imp)}")

        pr_entry: dict[str, Any] = {
            "pr": pr,
            "label": f"#{pr}",
            "title": info.get("title"),
            "state": pr_state,
            "head_sha": head,
            "merge_sha": merge_oid,
            "updated_at": updated_at,
            "days_since_update": age_days,
            "stale": is_stale,
            "action": action,
            "files": file_rows,
        }
        if imp is not None:
            pr_entry["impact"] = imp
        pr_reports.append(pr_entry)

    for (owner, branch), files in sorted(branches.items()):
        out = run("git", "ls-remote", f"https://github.com/{owner}/cslib", f"refs/heads/{branch}")
        head = out.split()[0] if out else None
        file_rows = []
        verdicts_seen = set()
        for path, sha in files:
            if head is None:
                verdict = "BRANCH GONE"
                status_code = "BRANCH_GONE"
            elif sha is None:
                verdict = "UNTRACKED"
                status_code = "UNTRACKED"
            elif same(sha, head):
                verdict = "CURRENT"
                status_code = "CURRENT"
            else:
                verdict = f"MOVED to {head[:8]}"
                status_code = "MOVED"
            verdicts_seen.add(status_code)
            file_rows.append({
                "path": path.as_posix(),
                "recorded_sha": sha,
                "status": status_code,
                "verdict": verdict,
            })
            if not opts.json:
                print(f"{owner}:{branch} {verdict:<22} {path}")

        imp = branch_impacts.get((owner, branch), _empty_impact(len(files))) if need_impact else None
        label = f"{owner}:{branch}"
        if "BRANCH_GONE" in verdicts_seen:
            action = "branch_gone"
            reason = "remote branch not found: check whether it merged, moved, or was deleted"
        elif "MOVED" in verdicts_seen:
            action = "resync_copy"
            reason = f"branch head differs ({(head or '?')[:8]}): inspect before re-syncing"
        elif "UNTRACKED" in verdicts_seen:
            action = "record_sha"
            reason = "marker lacks @SHA: record copied commit hash"
        else:
            action = "none"
            reason = None

        add_attention(label, action, reason, imp)

        if not opts.json and opts.impact and imp is not None:
            print(f"{label} impact: {_format_impact_suffix(imp)}")

        br_entry: dict[str, Any] = {
            "owner": owner,
            "branch": branch,
            "label": label,
            "head_sha": head,
            "action": action,
            "files": file_rows,
        }
        if imp is not None:
            br_entry["impact"] = imp
        branch_reports.append(br_entry)

    if opts.json:
        print(
            json.dumps(
                {
                    "mode": "online",
                    "stale_days_threshold": opts.stale_days,
                    "pin": {
                        "recorded": pinned,
                        "upstream_main": main_head,
                        "state": pin_state,
                    },
                    "submitted_prs": pr_reports,
                    "vendored_branches": branch_reports,
                    "attention": attention,
                },
                indent=2,
            )
        )


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        sys.exit(f"error: {' '.join(e.cmd)} failed:\n{e.stderr}")
