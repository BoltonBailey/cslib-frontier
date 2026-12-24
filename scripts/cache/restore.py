#!/usr/bin/env python3
"""Try ordered native Lake cache endpoints with a deadline per origin.

By default the candidates are ancestors of `HEAD` and the origins are the configured ones
(`origins`). `COMPLEXITYLIB_CACHE_EXTRA_URLS` puts further origins in front of that list; Lean CI
sets it to the `bump/next` bucket for runs on that branch and pull requests into it.
`COMPLEXITYLIB_CACHE_BASE_FIRST=true` marks a main-targeting or stacked pull request; the
first-parent chain of the merge commit's base parent is asked before the other ancestors
(`base_revisions`).

`--origin URL --from-branch NAME` asks the given origins instead for the newest first-parent
commits of `origin/NAME` that have exactly this checkout's pins (`same_pins`). The first build of
`main` on new pins uses it to read what CI on `bump/next` published: the commit that lands a bump
is a new revision, so no ancestor of it has a mapping on the new pins. See
scripts/cache/README.md, "The bump/next bucket".
"""

import argparse
from collections import deque
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
from urllib.parse import urlsplit

from bounded import UnsafeShutdown, interruptible, run, seconds

DEFAULT_URLS = (
    "https://storage.googleapis.com/complexitylib-lake-cache",
    "https://complexitycache.csail.mit.edu",
)
SCOPE = "cslib-community/complexitylib"
ROOT = Path(__file__).resolve().parents[2]
MAX_REVISIONS = 100
STALLED_FALLBACK_REVISIONS = 20
# The module-output format emitted by the pinned Lake and accepted by cache-origin.
MAPPING_VERSION = b'"2026-03-17"'
INPUT_HASH = re.compile(r"[0-9a-f]{16}")
ARCHIVE_NAME = re.compile(r"[0-9a-f]{16}\.ltar")
DEP_HASH_RE = re.compile(r'"depHash": *"([0-9a-f]+)"')
TOOLCHAIN_SCOPE = re.compile(r"\A[A-Za-z0-9_.+-]+\Z")
# Exit status of an origin attempt that found no ancestor worth asking any origin for.
NO_COMPATIBLE_ANCESTOR = 3
# Distinguish a transient mapping lookup failure from an unpublished revision.
TRANSIENT_LOOKUP = 75
# The files that fix the toolchain and every dependency revision.
PIN_FILES = ("lean-toolchain", "lake-manifest.json")
COMMIT_SHA = re.compile(r"\A[0-9a-f]{40}\Z")
_BRANCH_SEGMENT = (
    r"(?![A-Za-z0-9_.-]*\.lock(?:/|\Z))"
    r"[A-Za-z0-9](?:[A-Za-z0-9_-]|\.(?=[A-Za-z0-9_-]))*"
)
BRANCH_NAME = re.compile(rf"\A{_BRANCH_SEGMENT}(?:/{_BRANCH_SEGMENT})*\Z")
# How many first-parent commits of `--from-branch` are fetched and asked for.
BRANCH_DEPTH = 5


def origins(env, explicit=None):
    """The origins to try, in order. `explicit` (from `--origin`) replaces the configuration."""
    # The old single-URL override remains authoritative, including empty=disable.
    if explicit:
        values = list(explicit)
    elif "COMPLEXITYLIB_CACHE_URL" in env:
        values = [env["COMPLEXITYLIB_CACHE_URL"]] if env["COMPLEXITYLIB_CACHE_URL"] else []
    else:
        values = env.get("COMPLEXITYLIB_CACHE_URLS", "").split() or list(DEFAULT_URLS)
        values = env.get("COMPLEXITYLIB_CACHE_EXTRA_URLS", "").split() + values
    if len(values) > 8:
        raise ValueError("At most eight cache origins may be configured")
    for value in values:
        parsed = urlsplit(value)
        if (parsed.scheme not in ("https", "http") or not parsed.hostname or parsed.username
                or parsed.password or parsed.query or parsed.fragment or any(c.isspace() for c in value)):
            raise ValueError("Cache endpoints must be HTTP(S) URLs without credentials/query/fragment")
    return list(dict.fromkeys(value.rstrip("/") for value in values))


def disabled(env):
    return env.get("DISABLE_CACHE_RESTORE", "").lower() in ("1", "true")


def candidate_revisions(root, limit=MAX_REVISIONS, stalled_limit=STALLED_FALLBACK_REVISIONS):
    """Order ancestors of HEAD so descendants precede ancestors across merge parents.

    Uses wave-by-wave Kahn topological BFS over the reachable DAG of HEAD:
    - No ancestor is tried before any of its descendants (immune to timestamp skew and
      short-branch / long-main-streak diamonds).
    - Sibling lineages at a merge advance wave by wave in lockstep (so long feature
      branches do not crowd out a newly merged main parent in either parent order).
    - Within each wave, newer committer timestamps go first.
    - If a long (>limit) side branch still stalls an earlier merge base, append up to
      stalled_limit nearest stalled ancestors after the topological window.
    """
    if limit <= 0:
        return []
    raw = subprocess.check_output(
        ["git", "rev-list", "--parents", "--timestamp", "HEAD"],
        cwd=root, text=True,
    ).splitlines()
    if not raw:
        return []
    timestamps = {}
    parents = {}
    for line in raw:
        parts = line.split()
        ts = int(parts[0])
        rev = parts[1]
        timestamps[rev] = ts
        parents[rev] = list(dict.fromkeys(parts[2:]))

    indegree = {rev: 0 for rev in parents}
    for ps in parents.values():
        for parent in ps:
            if parent in indegree:
                indegree[parent] += 1

    # In the reachable DAG of HEAD, HEAD is the unique zero-indegree commit.
    wave = [rev for rev, deg in indegree.items() if deg == 0]
    wave.sort(key=lambda rev: timestamps[rev], reverse=True)

    ordered = []
    stalled = []
    stalled_seen = set()
    remaining_wave = []
    next_wave = []
    while wave and len(ordered) < limit:
        next_wave = []
        for idx, rev in enumerate(wave):
            ordered.append(rev)
            if len(ordered) >= limit:
                remaining_wave = wave[idx + 1:]
                break
            for parent in parents[rev]:
                if parent not in indegree:
                    continue
                indegree[parent] -= 1
                if indegree[parent] == 0:
                    next_wave.append(parent)
                elif parent not in stalled_seen:
                    stalled_seen.add(parent)
                    stalled.append(parent)
        else:
            next_wave.sort(key=lambda rev: timestamps[rev], reverse=True)
            wave = next_wave
            remaining_wave = []
            continue
        next_wave.sort(key=lambda rev: timestamps[rev], reverse=True)
        break

    if len(ordered) == limit and stalled_limit > 0:
        seen = set(ordered)
        stalled_roots = sorted((rev for rev in stalled if rev not in seen),
                               key=lambda rev: timestamps[rev], reverse=True)
        if stalled_roots:
            seeds = []
            for rev in (*remaining_wave, *next_wave, *stalled_roots):
                if rev not in seen:
                    seen.add(rev)
                    seeds.append(rev)
            fallback = deque(seeds)
            added = 0
            while fallback and added < stalled_limit:
                rev = fallback.popleft()
                ordered.append(rev)
                added += 1
                for parent in parents[rev]:
                    if parent in parents and parent not in seen:
                        seen.add(parent)
                        fallback.append(parent)
    return ordered


def base_revisions(root, limit=MAX_REVISIONS):
    """The first-parent chain of the base of a pull request merge commit, newest first.

    Only pushes to `main` publish, so the nearest published commit on this chain is the best
    candidate for a pull request into `main`. `candidate_revisions` finds it only while the
    branch's fork point is inside the fetched history: past that, the two parents of the merge
    commit have disconnected histories in the shallow clone, and the walk can reach an older
    published commit on the branch's side first (#13693).

    The chain starts at the first parent of `HEAD`, the tip of the base branch that the merge
    commit was built on. The base commit recorded in the event can be an older tip, so it is not
    used. A `HEAD` that is not a two-parent merge gives no revisions.
    """
    if limit <= 0:
        return []

    def rev_list(*args):
        listed = subprocess.run(["git", "rev-list", *args, "--"], cwd=root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        return listed.stdout.split() if listed.returncode == 0 else []

    parents = rev_list("--parents", "--max-count=1", "HEAD")[1:]
    if len(parents) != 2:
        return []
    return rev_list("--first-parent", f"--max-count={limit}", parents[0])


def mathlib_revision(manifest):
    """The Mathlib commit pinned by a `lake-manifest.json` text, or None if it cannot be read."""
    try:
        return next(package["rev"] for package in json.loads(manifest)["packages"]
                    if package["name"] == "mathlib")
    except (ValueError, KeyError, TypeError, StopIteration):
        return None


def same_mathlib(root, revisions):
    """Keep the revisions whose manifest pins the Mathlib commit this checkout pins.

    A module's input hash covers the outputs of everything it imports, so outputs built against
    another Mathlib commit match no module here: of the 3,880 to 10,469 modules published before
    each Mathlib bump up to November 2026, at most one was reusable after it. Restoring such a
    revision downloads a complete set and then compiles everything anyway. Bumps of cslib alone
    and other `lakefile.toml` changes kept 52% to 100% of outputs reusable, so only Mathlib's pin
    is compared. A revision whose pin cannot be read is kept.
    """
    try:
        current = mathlib_revision((root / "lake-manifest.json").read_text())
    except (OSError, UnicodeError):
        current = None
    if current is None or not revisions:
        return list(revisions)
    try:
        output = subprocess.run(
            ["git", "cat-file", "--batch"], cwd=root, check=True, stdout=subprocess.PIPE,
            input="".join(f"{revision}:lake-manifest.json\n" for revision in revisions).encode(),
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return list(revisions)
    kept = []
    position = 0
    for revision in revisions:
        end = output.find(b"\n", position)
        if end < 0:  # truncated answer: keep what could not be checked
            kept.append(revision)
            continue
        header = output[position:end].split()
        position = end + 1
        pinned = None
        if len(header) == 3 and header[1] == b"blob" and header[2].isdigit():
            size = int(header[2])
            pinned = mathlib_revision(output[position:position + size].decode(errors="replace"))
            position += size + 1
        if pinned is None or pinned == current:
            kept.append(revision)
    return kept


def same_pins(root, revisions):
    """Keep the revisions whose `PIN_FILES` are byte-identical to this checkout's.

    Stricter than `same_mathlib`, and a revision that cannot be read is dropped: the candidates of
    another branch are not ancestors, so only an exact match of the pins says that the branch is
    the one this checkout came from.
    """
    kept = []
    for revision in revisions:
        try:
            if all(subprocess.run(["git", "cat-file", "blob", f"{revision}:{name}"], cwd=root,
                                  check=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL).stdout
                   == (root / name).read_bytes() for name in PIN_FILES):
                kept.append(revision)
        except (OSError, subprocess.CalledProcessError):
            pass
    return kept


def pins_changed_from(root, base, env):
    """Whether `HEAD` differs from `base` in `PIN_FILES`, failing closed when unverifiable.

    Mirrors `cold_cache_gate.py:changes_pins`: only `git diff --quiet` exit status 1 counts as a
    verified pin change. Missing/invalid base commits, failed fetches, unchanged pins (exit 0),
    and diff errors (any exit status other than 0 or 1, including timeouts) print a diagnostic
    and return False so non-push runs never fall through to the bump bucket.
    """
    if not isinstance(base, str) or not COMMIT_SHA.fullmatch(base):
        print(f"note: skipping optional cache restoration: invalid or missing base commit "
              f"{base!r}; pin change could not be verified", flush=True)
        return False
    present = run(["git", "cat-file", "-e", f"{base}^{{commit}}"], timeout=10,
                  cwd=root, env=env, capture_output=True)
    if present.returncode != 0:
        fetched = run(["git", "fetch", "--quiet", "--no-tags", "--depth=1", "origin", base],
                      timeout=60, cwd=root, env=env)
        if fetched.returncode != 0:
            print(f"note: skipping optional cache restoration: could not fetch base commit "
                  f"{base} (git fetch exited {fetched.returncode}); pin change could not be "
                  "verified", flush=True)
            return False
        present = run(["git", "cat-file", "-e", f"{base}^{{commit}}"], timeout=10,
                      cwd=root, env=env, capture_output=True)
        if present.returncode != 0:
            print(f"note: skipping optional cache restoration: base commit {base} is unavailable; "
                  "pin change could not be verified", flush=True)
            return False
    diff = run(["git", "diff", "--quiet", base, "HEAD", "--", *PIN_FILES], timeout=60,
               cwd=root, env=env, capture_output=True)
    if diff.returncode == 1:
        return True
    if diff.returncode == 0:
        print(f"note: pins unchanged relative to {base}; skipping optional cache restoration",
              flush=True)
        return False
    print(f"note: skipping optional cache restoration: git diff against {base} exited "
          f"{diff.returncode}; pin change could not be verified", flush=True)
    return False


def branch_ref(branch):
    if not isinstance(branch, str) or not BRANCH_NAME.fullmatch(branch):
        raise ValueError(f"invalid branch name: {branch!r}")
    return f"refs/cache-candidates/{branch}"


def read_toolchain_scope(root):
    """Read and validate the encoded `lean-toolchain` cache path segment."""
    raw = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    toolchain = raw.replace("/", "--").replace(":", "---")
    if (not TOOLCHAIN_SCOPE.fullmatch(toolchain) or ".." in toolchain
            or toolchain == "." or toolchain.startswith("-")):
        raise ValueError("Unsupported toolchain scope")
    return toolchain


def branch_revisions(root, branch):
    """The newest first-parent commits of the fetched `branch`, newest first."""
    return subprocess.check_output(
        ["git", "rev-list", "--first-parent", f"--max-count={BRANCH_DEPTH}", branch_ref(branch)],
        cwd=root, text=True, stderr=subprocess.DEVNULL).split()


def read_output_mapping(path):
    """Validate the published module-output format before handing it to Lake."""
    with path.open("rb") as stream:
        header = stream.readline()
        if header.rstrip(b"\r\n") != MAPPING_VERSION:
            raise ValueError("missing or unsupported mapping version")
        entries = {}
        for number, line in enumerate(stream, 2):
            try:
                row = json.loads(line)
            except (ValueError, RecursionError) as error:
                raise ValueError(f"invalid mapping row {number}") from error
            if (not isinstance(row, list) or len(row) != 2
                    or not isinstance(row[0], str) or not INPUT_HASH.fullmatch(row[0])
                    or not isinstance(row[1], str) or not ARCHIVE_NAME.fullmatch(row[1])):
                raise ValueError(f"unsupported mapping row {number}")
            input_hash = row[0]
            if input_hash in entries:
                raise ValueError(f"duplicate input hash in mapping row {number}")
            entries[input_hash] = line
    if not entries:
        raise ValueError("empty mapping")
    return header, entries


# The HTTP answers that curl's `--retry` tries again.
RETRIED_HTTP = {"408", "429", "500", "502", "503", "504"}


def lookup_mapping(root, mapping, url):
    """Fetch one revision's output mapping, trying up to three times on the answers curl's
    `--retry` tries again.

    The retries are here rather than in curl: some curl builds (Apple's 8.14.1) exit 0, and
    report `%{exitcode}` 0, after `--fail --retry` meets an HTTP error or a truncated transfer,
    so a missing revision looked like a hit with no file and the origin was given up."""
    for attempt in range(3):
        if attempt:
            time.sleep(attempt)
        mapping.unlink(missing_ok=True)
        result = subprocess.run([
            "curl", "--disable", "--fail", "--silent",
            "--connect-timeout", "5", "--max-time", "20",
            "--max-filesize", str(8 * 1024 * 1024),
            "--output", str(mapping), "--write-out", "%{http_code}", url], cwd=root,
            stdout=subprocess.PIPE, text=True)
        if result.stdout.strip() not in RETRIED_HTTP:
            return result
    return result


def one_origin(root, origin, work, missing, branch=None):
    """This worker and all curl/Lake children share the parent's supervised group."""
    if work is None:
        raise ValueError("work directory is required")
    env = {**os.environ, "LAKE_CACHE_ARTIFACT_ENDPOINT": origin + "/a0",
           "LAKE_CACHE_REVISION_ENDPOINT": origin + "/r0"}
    try:
        toolchain = read_toolchain_scope(root)
    except (OSError, UnicodeError, ValueError) as error:
        print(f"Unsupported or unreadable lean-toolchain for {origin}: {error}", flush=True)
        return 1
    try:
        if branch:
            ancestors = branch_revisions(root, branch)
        else:
            base_first = os.environ.get("COMPLEXITYLIB_CACHE_BASE_FIRST", "").strip() == "true"
            ancestors = list(dict.fromkeys(
                (base_revisions(root) if base_first else []) + candidate_revisions(root)))
    except subprocess.CalledProcessError as error:
        print(f"Could not list candidate revisions for {origin}: {error}", flush=True)
        return 1
    if branch:
        revisions = same_pins(root, ancestors)
        if not revisions:
            print(f"None of the {len(ancestors)} newest commits of {branch} has this checkout's "
                  "pins: their outputs cannot match this checkout.", flush=True)
            return NO_COMPATIBLE_ANCESTOR
    else:
        revisions = same_mathlib(root, ancestors)
    if not branch and len(revisions) < len(ancestors):
        print(f"Skipping {len(ancestors) - len(revisions)} of {len(ancestors)} candidate ancestors "
              "that pin another Mathlib revision: their outputs cannot match this checkout.",
              flush=True)
        if not revisions:
            return NO_COMPATIBLE_ANCESTOR
    mapping = work / "map.jsonl"
    found = None
    checked = 0
    result = None
    for back, revision in enumerate(revisions):
        checked += 1
        result = lookup_mapping(root, mapping,
                                f"{origin}/r0/{SCOPE}/tc/{toolchain}/{revision}.jsonl")
        if result.returncode == 0:
            found = (back, revision)
            break
        # Both 404 and 403 are taken to mean an unpublished revision; the public GCS bucket
        # answered 404 for one on 2026-11-17, and 403 for everything while public read is revoked.
        # Fail fast only on transport errors, timeouts, or 5xx/other errors.
        if result.stdout.strip() not in ("403", "404"):
            break
    if found is None:
        detail = (f"last lookup HTTP {result.stdout.strip() or 'unknown'}, "
                  f"curl exit {result.returncode}") if result is not None else "no revisions to check"
        print(f"No usable cached mapping among {checked} revisions at {origin} "
              f"({detail})", flush=True)
        if result is not None:
            http = result.stdout.strip()
            # After response headers curl can report 200 even on a partial transfer,
            # timeout or stream error. Exclude local write errors and size limits.
            if (http in ("000", "429") or http.startswith("5")
                    or (http.startswith("2") and result.returncode in (16, 18, 28, 55, 56, 92))):
                return TRANSIENT_LOOKUP
        return 1
    back, revision = found
    # Native Lake can warn about a non-mapping HTTP response and still exit successfully.
    try:
        header, entries = read_output_mapping(mapping)
    except (OSError, ValueError) as error:
        print(f"Unusable cached mapping for {revision} at {origin}: {error}", flush=True)
        return 1
    total = len(entries)
    if missing:
        current = set()
        for trace in (root / ".lake/build").rglob("*.trace"):
            try:
                current.update(DEP_HASH_RE.findall(trace.read_text()))
            except (OSError, UnicodeError):
                pass
        needed = [line for input_hash, line in entries.items() if input_hash not in current]
        print(f"Remote cache: {revision} (candidate {back + 1}/{len(revisions)}) has outputs for "
              f"{total} modules; {len(needed)} of them are not current in .lake.", flush=True)
        if not needed:
            return 0
        mapping = work / "missing.jsonl"
        mapping.write_bytes(header + b"".join(needed))
    else:
        print(f"Remote cache: {revision} (candidate {back + 1}/{len(revisions)}) has outputs for "
              f"{total} modules.", flush=True)
    # Lake still owns mapping ingestion, artifact downloads, and cache hash checks.
    lake_mapping = str(mapping)
    if sys.platform == "cygwin":
        # Native Windows Lake cannot open a Cygwin absolute path.
        lake_mapping = subprocess.check_output(["cygpath", "-am", lake_mapping], text=True).strip()
    args = ["lake", "cache", "get", "--repo=" + SCOPE, lake_mapping]
    return subprocess.run(args, cwd=root, env=env).returncode


def restore(root, env, missing=False, explicit=None, branch=None, require_pin_change=None):
    if disabled(env):
        print("DISABLE_CACHE_RESTORE is set; skipping optional cache restoration.", flush=True)
        return False
    urls = origins(env, explicit)
    timeout = seconds(env, "COMPLEXITYLIB_CACHE_ORIGIN_TIMEOUT", 180)
    if not urls:
        print("COMPLEXITYLIB_CACHE_URL is empty; skipping the cslib-frontier cache.", flush=True)
        return False
    if require_pin_change is not None and not pins_changed_from(root, require_pin_change, env):
        return False
    # Reserve a minute of Lean CI's ten-minute restore step for cleanup and process startup.
    retry_deadline = time.monotonic() + 540
    shallow = run(["git", "rev-parse", "--is-shallow-repository"], timeout=10,
                  cwd=root, env=env, capture_output=True)
    if shallow.returncode == 0 and shallow.stdout.strip() == "true":
        head = run(["git", "rev-parse", "HEAD"], timeout=10, cwd=root, env=env, capture_output=True)
        if head.returncode == 0:
            deepened = run(["git", "fetch", "--quiet", "--no-tags", "--depth=100", "origin",
                            head.stdout.strip()], timeout=30, cwd=root, env=env)
            if deepened.returncode:
                print("warning: could not deepen clone; using available history", file=sys.stderr)
    if branch:
        # The branch's commits are not ancestors of this checkout, so fetch its newest ones.
        fetched = run(["git", "fetch", "--quiet", "--no-tags", f"--depth={BRANCH_DEPTH}", "origin",
                       f"+refs/heads/{branch}:{branch_ref(branch)}"], timeout=60, cwd=root, env=env)
        if fetched.returncode:
            print(f"note: could not fetch {branch}; lake build will compile missing outputs",
                  flush=True)
            return False

    def attempt(index, origin, timeout):
        print(f"cslib-frontier cache origin {index}/{len(urls)}: {origin}", flush=True)
        started = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="cslib-frontier-cache-") as temporary:
            args = [sys.executable, "-B", str(Path(__file__).resolve()), "--one", origin,
                    "--work", temporary, "--checkout", str(root)]
            if missing:
                args.append("--missing")
            if branch:
                args += ["--from-branch", branch]
            result = run(args, timeout=timeout, cwd=root, env=env)
        outcome = ("completed" if result.returncode == 0 else "timed out"
                   if result.returncode == 124 else "skipped"
                   if result.returncode == NO_COMPATIBLE_ANCESTOR
                   else f"failed (exit {result.returncode})")
        print(f"cslib-frontier cache origin {index}/{len(urls)}: {outcome} in "
              f"{time.monotonic() - started:.1f}s: {origin}", flush=True)
        return result.returncode

    retry = None
    for index, origin in enumerate(urls, 1):
        status = attempt(index, origin, timeout)
        if status == 0:
            return True
        if status == NO_COMPATIBLE_ANCESTOR:
            # The answer depends on the checkout alone, so no other origin can do better.
            print("note: no candidate ancestor shares this checkout's Mathlib revision; "
                  "lake build will compile missing outputs" if not branch else
                  f"note: {branch} is not on this checkout's pins; lake build will compile "
                  "missing outputs", flush=True)
            return False
        if retry is None and status in (TRANSIENT_LOOKUP, 124):
            retry = index, origin
    # One more chance before a multi-hour cold build (#13289). Keep the normal fallbacks
    # first, never retry a clean miss, and leave partial Lake downloads in place.
    if (retry and missing and not branch and explicit is None
            and env.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and env.get("GITHUB_EVENT_NAME") == "pull_request"
            and env.get("COMPLEXITYLIB_CACHE_BASE_FIRST") == "true"
            and not (root / ".lake/build/lib/lean/CslibFrontier").exists()):
        delay = random.uniform(10, 30)
        if time.monotonic() + delay + min(30, timeout) <= retry_deadline:
            print(f"Cold PR build: retrying origin {retry[0]} in {delay:.1f}s", flush=True)
            time.sleep(delay)
            remaining = retry_deadline - time.monotonic()
            if remaining > 0 and attempt(*retry, min(timeout, remaining)) == 0:
                return True
    print("note: no configured origin completed restoration; lake build will compile missing outputs",
          file=sys.stderr, flush=True)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--missing", action="store_true")
    parser.add_argument("--checkout", type=Path,
                        default=Path(os.environ.get("COMPLEXITYLIB_CACHE_CHECKOUT") or ROOT))
    parser.add_argument("--origin", action="append", metavar="URL",
                        help="ask this origin instead of the configured ones (repeatable)")
    parser.add_argument("--from-branch", metavar="NAME",
                        help="ask for the newest commits of origin/NAME that have this checkout's "
                             "pins, instead of ancestors of HEAD; needs --origin")
    parser.add_argument("--require-pin-change", metavar="BASE",
                        help="skip restoration unless HEAD differs from BASE in lean-toolchain or "
                             "lake-manifest.json (fails closed if BASE or git diff is unavailable)")
    parser.add_argument("--one", help=argparse.SUPPRESS)
    parser.add_argument("--work", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.from_branch is not None and not BRANCH_NAME.fullmatch(args.from_branch):
        parser.error("--from-branch must be a plain branch name")
    if args.one is not None:
        if args.work is None:
            parser.error("--one requires --work")
        return one_origin(args.checkout, args.one, args.work, args.missing, args.from_branch)
    if args.from_branch is not None and not args.origin:
        # Another branch's outputs come only from the origin the caller names for them.
        parser.error("--from-branch needs --origin")
    try:
        with interruptible():
            restored = restore(args.checkout, os.environ, args.missing, args.origin,
                               args.from_branch, args.require_pin_change)
    except UnsafeShutdown as error:
        print(f"error: {error}", file=sys.stderr)
        return 125
    except KeyboardInterrupt:
        return 124
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"note: cache restoration unavailable: {error}", file=sys.stderr)
        restored = False
    if (not restored and args.missing and not args.from_branch
            and os.environ.get("COMPLEXITYLIB_CACHE_BASE_FIRST") == "true"
            and os.environ.get("GITHUB_OUTPUT")):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            print("miss=true", file=output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
