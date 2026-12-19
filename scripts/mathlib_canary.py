#!/usr/bin/env python3
"""Read-only canary building `bump/next` (or `main`) against upstream `mathlib4` `master`.

Usage: scripts/mathlib_canary.py [--dry-run] [--repo OWNER/NAME] [--run-url URL]
                                 [--build-timeout SECONDS] [--keep-worktree]

Runs in a temporary detached worktree so the invoking checkout is untouched, never commits or
pushes, strips every GitHub token from Lake's environment, restores Mathlib's build cache, builds
`@cslib-frontier` and `CslibFrontierResults` (Lake builds all independent targets by default without
`--fail-fast` so one run reports every failing module), and maintains a single tracking issue titled
`ISSUE_TITLE`.

Exit status: 0 when the canary finished and updated (or would update) the tracking issue; 1 on an
internal script error.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bump_next  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
REPO = "cslib-community/cslib-frontier"
PRIMARY_BRANCH = "bump/next"
FALLBACK_BRANCH = "main"
MATHLIB_REPO = "leanprover-community/mathlib4"
MATHLIB_URL = f"https://github.com/{MATHLIB_REPO}"
ISSUE_TITLE = "ci: mathlib tip canary"
MARKER = re.compile(r"^<!-- mathlib-canary: ([A-Za-z0-9:._ -]+) -->$", re.M)
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
TOOLCHAIN_RE = re.compile(r"^[\w./-]+:[\w.+-]+$")
MAX_REPORTED_MODULES = 20
MAX_SUMMARY_MODULES = 500
DEFAULT_BUILD_TIMEOUT = 15000  # 250 minutes; leaves margin inside workflow timeout-minutes: 300.


@dataclass(frozen=True)
class CanaryOutcome:
    """Result of one read-only mathlib tip canary build."""

    base_branch: str
    base_sha: str
    mathlib_rev: str
    toolchain: str
    status: str  # "success", "failure", "timeout", or "setup_failure"
    failures: tuple[tuple[str, str], ...] = ()
    detail: str = ""
    truncated: bool = False
    reason: str = ""  # stable category for non-module failures (e.g. "cache-miss", "lake-update")

    @property
    def count(self) -> int:
        return len(self.failures)

    @property
    def fingerprint(self) -> str:
        if self.failures:
            payload = "\n".join(sorted(mod for mod, _ in self.failures))
        elif self.status == "setup_failure":
            payload = f"setup:{self.reason or 'unknown'}"
        else:
            payload = f"{self.status}:0:{self.toolchain}"
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:8]

    @property
    def marker(self) -> str:
        if self.status == "success":
            return "ok"
        if self.status == "setup_failure":
            key = re.sub(r"[^A-Za-z0-9._-]+", "-", self.reason).strip("-") or "unknown"
            return f"setup:{key}"
        prefix = "timeout" if self.status == "timeout" else "fail"
        if self.failures:
            return f"{prefix}:{self.count}:{self.fingerprint}"
        tc = re.sub(r"[^A-Za-z0-9._-]+", "-", self.toolchain.rsplit(":", 1)[-1]).strip("-")
        return f"{prefix}:0:{tc}" if tc else f"{prefix}:0"

    def format_markdown(self, run_url: str = "", limit: int = MAX_REPORTED_MODULES) -> str:
        lines = [
            f"Read-only canary against `{MATHLIB_REPO}` `master` at `{self.mathlib_rev[:12]}` "
            f"(`{self.toolchain}`), built on `{self.base_branch}` (`{self.base_sha[:12]}`).",
        ]
        if run_url:
            lines.append(f"Workflow run: {run_url}")
        if self.status == "success":
            lines.append("")
            lines.append("`lake build @cslib-frontier CslibFrontierResults` succeeded with 0 failing modules.")
        elif self.status == "setup_failure":
            lines.append("")
            lines.append("Canary setup failed before the build could complete:")
            if self.detail:
                lines.append("")
                lines.append("```")
                lines.append(bump_next.sanitize_code_block(self.detail))
                lines.append("```")
        else:
            heading = (
                "Build timed out" if self.status == "timeout" else "Build failed"
            )
            trunc = " (log truncated)" if self.truncated else ""
            lines.append("")
            if self.failures:
                noun = "module" if self.count == 1 else "modules"
                lines.append(f"{heading} with **{self.count} failing {noun}**{trunc}:")
                lines.append("")
                for mod, err in self.failures[:limit]:
                    safe_mod = bump_next.sanitize_error_excerpt(mod, limit=120)
                    safe_err = bump_next.sanitize_error_excerpt(err) if err else ""
                    if safe_err:
                        lines.append(f"- `{safe_mod}`: {safe_err}")
                    else:
                        lines.append(f"- `{safe_mod}`")
                if self.count > limit:
                    rest = self.count - limit
                    rest_noun = "module" if rest == 1 else "modules"
                    lines.append(f"- … and {rest} more failing {rest_noun}.")
            else:
                lines.append(f"{heading}{trunc} (no per-module build errors parsed).")
                if self.detail:
                    lines.append("")
                    lines.append("```")
                    lines.append(bump_next.sanitize_code_block(self.detail))
                    lines.append("```")
        lines.append("")
        lines.append(
            "This canary is read-only (never commits or pushes) and warns early of upcoming "
            "upstream Mathlib breaking changes before they reach `cslib`. The daily job closes "
            "this issue automatically when the canary builds cleanly."
        )
        lines.append("")
        lines.append(f"<!-- mathlib-canary: {self.marker} -->")
        return bump_next.redact("\n".join(lines))


def pin_mathlib_override(lakefile: str, rev: str) -> str:
    """Return `lakefile` with a direct `mathlib` requirement pointing at `MATHLIB_URL` @ `rev`.

    Lake 5 resolves dependency overrides by iterating `depConfigs.reverse`, so the direct
    `mathlib` `[[require]]` table MUST appear after `cslib` in `lakefile.toml` in order to
    override `cslib`'s transitive `mathlib` pin.
    """
    if not SHA_RE.fullmatch(rev):
        raise bump_next.Failure(f"mathlib rev must be a 40-char hex SHA, got {rev!r}")
    parsed = tomllib.loads(lakefile)
    has_mathlib = any(
        isinstance(req, dict) and req.get("name") == "mathlib"
        for req in parsed.get("require", [])
    )
    if has_mathlib:
        updated = bump_next.set_requirement_rev(lakefile, "mathlib", rev)
    else:
        suffix = "" if lakefile.endswith("\n") else "\n"
        updated = (
            lakefile + suffix
            + '\n[[require]]\nname = "mathlib"\n'
            + f'git = "{MATHLIB_URL}"\nrev = "{rev}"\n'
        )
    names = [
        req.get("name")
        for req in tomllib.loads(updated).get("require", [])
        if isinstance(req, dict)
    ]
    if "cslib" in names and names.index("mathlib") <= names.index("cslib"):
        raise bump_next.Failure(
            "direct `mathlib` requirement must appear after `cslib` in lakefile.toml "
            "(Lake 5 resolves overrides via `depConfigs.reverse`)"
        )
    return updated


def fetch_mathlib_tip(cwd: Path) -> tuple[str, str]:
    """Resolve `(rev, toolchain)` for upstream `leanprover-community/mathlib4` `master`."""
    raw_ref = bump_next.out(
        ["git", "ls-remote", MATHLIB_URL, "refs/heads/master"],
        cwd=cwd, env=bump_next.scrubbed_env(), timeout=120,
    )
    parts = raw_ref.split()
    if not parts or not SHA_RE.fullmatch(parts[0]):
        raise bump_next.Failure(f"could not read upstream {MATHLIB_REPO} master SHA")
    rev = parts[0]
    toolchain = bump_next.out(
        ["gh", "api", f"repos/{MATHLIB_REPO}/contents/lean-toolchain?ref={rev}",
         "-H", "Accept: application/vnd.github.raw+json"],
        cwd=cwd, timeout=120,
    ).strip()
    if not TOOLCHAIN_RE.fullmatch(toolchain):
        raise bump_next.Failure(f"upstream mathlib4 lean-toolchain at {rev} is {toolchain!r}")
    return rev, toolchain


def run_build(tree: Path, *, env: dict, timeout: int = DEFAULT_BUILD_TIMEOUT,
              max_bytes: int = bump_next.MAX_LOG_BYTES) -> tuple[int, str, bool, bool]:
    """Run `lake build --no-ansi @cslib-frontier CslibFrontierResults` with bounded log capture.

    Lake builds all independent targets by default (without `--fail-fast`), reporting every
    failing module in a single pass. Uses `terminate_on_truncate=False` so verbose builds keep
    running to completion while memory stays bounded at `max_bytes`, and `start_new_session=True`
    + process-group signaling so timeouts terminate all descendant `lean` workers cleanly.
    Returns `(returncode, redacted_log, truncated, timed_out)`.
    """
    proc = subprocess.Popen(
        ["lake", "build", "--no-ansi", "@cslib-frontier", "CslibFrontierResults"],
        cwd=tree, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    try:
        data, truncated, timed_out = bump_next.read_bounded_stream(
            proc, max_bytes, timeout,
            terminate_on_truncate=False, kill_process_group=True,
        )
    finally:
        if proc.stdout is not None:
            proc.stdout.close()
    text = bump_next.redact(data.decode("utf-8", errors="replace"))
    rc = 124 if timed_out else (proc.returncode if proc.returncode is not None else 1)
    return rc, text, truncated, timed_out


def tracking_issue(repo: str, *, cwd: Path) -> dict | None:
    """Return the open trusted canary tracking issue with its newest trusted marker, or `None`."""
    return bump_next.tracking_issue(repo, cwd=cwd, title=ISSUE_TITLE, marker=MARKER)


def report(repo: str, outcome: CanaryOutcome, *, run_url: str = "", cwd: Path = ROOT,
           dry_run: bool = False) -> str:
    """Open, update, or close the single canary tracking issue to match `outcome`."""
    issue = tracking_issue(repo, cwd=cwd)
    if outcome.status == "success":
        if issue is None:
            return "canary green; no open issue"
        comment = (
            f"Canary built cleanly against `{MATHLIB_REPO}` `master` at `{outcome.mathlib_rev[:12]}` "
            f"(`{outcome.toolchain}`) on `{outcome.base_branch}` (`{outcome.base_sha[:12]}`)."
            + (f" Run: {run_url}" if run_url else "")
        )
        if not dry_run:
            bump_next.out(
                ["gh", "issue", "close", str(issue["number"]), "--repo", repo, "--comment", comment],
                cwd=cwd, timeout=120,
            )
        return f"closed #{issue['number']}"
    if issue is not None and issue["marker"] == outcome.marker:
        return f"#{issue['number']} already reports {outcome.marker}"
    body = outcome.format_markdown(run_url=run_url)
    if dry_run:
        return "would report:\n" + body
    if issue is None:
        bump_next.out(
            ["gh", "issue", "create", "--repo", repo, "--title", ISSUE_TITLE, "--body", body],
            cwd=cwd, timeout=120,
        )
        return "opened the canary tracking issue"
    bump_next.out(
        ["gh", "issue", "comment", str(issue["number"]), "--repo", repo, "--body", body],
        cwd=cwd, timeout=120,
    )
    return f"commented on #{issue['number']}"


def select_base_branch(remote: str, *, cwd: Path) -> str:
    """Pick `bump/next` when present on `remote`, falling back to `main`."""
    has_bump = bool(bump_next.out(
        ["git", "ls-remote", "--heads", remote, PRIMARY_BRANCH], cwd=cwd, timeout=120
    ).strip())
    return PRIMARY_BRANCH if has_bump else FALLBACK_BRANCH


def execute_canary(repo: str, tree: Path, *, root: Path = ROOT,
                   build_timeout: int = DEFAULT_BUILD_TIMEOUT,
                   fetch_tip=fetch_mathlib_tip,
                   build_fn=run_build) -> CanaryOutcome:
    """Create detached worktree on `bump/next` (or `main`), override mathlib, and build."""
    remote = f"https://github.com/{repo}.git"
    branch = select_base_branch(remote, cwd=root)
    bump_next.out(
        ["git", "fetch", "--no-tags", "--depth=1", remote,
         f"+refs/heads/{branch}:refs/remotes/origin/{branch}"],
        cwd=root, timeout=1200,
    )
    bump_next.out(["git", "worktree", "add", "--detach", str(tree), f"origin/{branch}"],
                  cwd=root, timeout=1200)
    base_sha = bump_next.out(["git", "rev-parse", "HEAD"], cwd=tree).strip()
    mathlib_rev, toolchain = fetch_tip(root)
    env = bump_next.scrubbed_env()
    try:
        (tree / "lean-toolchain").write_text(toolchain + "\n")
        lakefile_path = tree / "lakefile.toml"
        lakefile_path.write_text(pin_mathlib_override(lakefile_path.read_text(), mathlib_rev))
        bump_next.out(["lake", "update", "mathlib"], cwd=tree, env=env, timeout=1800)
    except (bump_next.Failure, OSError, ValueError, subprocess.SubprocessError) as error:
        return CanaryOutcome(
            base_branch=branch, base_sha=base_sha, mathlib_rev=mathlib_rev,
            toolchain=toolchain, status="setup_failure", reason="lake-update", detail=str(error),
        )

    # Restore Mathlib's build cache with tokens scrubbed; fail fast if Mathlib's cache did not
    # restore cleanly (get_mathlib.py exits 0 even after all download retries fail, writing
    # `restored=true` to $GITHUB_OUTPUT only on success) to avoid a doomed 4+ hour cold compile.
    with tempfile.TemporaryDirectory(prefix="mathlib-cache-out-") as out_dir:
        cache_output = Path(out_dir) / "github_output"
        cache_env = {
            **env,
            "COMPLEXITYLIB_CACHE_CHECKOUT": str(tree),
            "GITHUB_OUTPUT": str(cache_output),
        }
        cache_env.pop("MATHLIB_NO_CACHE_ON_UPDATE", None)
        try:
            cache_res = bump_next.sh(
                [sys.executable, "-B", str(root / "scripts/cache/get_mathlib.py"),
                 "--lean-action"],
                cwd=tree, env=cache_env, timeout=600,
            )
        except bump_next.Failure as error:
            return CanaryOutcome(
                base_branch=branch, base_sha=base_sha, mathlib_rev=mathlib_rev,
                toolchain=toolchain, status="setup_failure", reason="cache-miss",
                detail=(
                    f"Mathlib cache restore failed for {MATHLIB_REPO} master "
                    f"{mathlib_rev[:12]} ({toolchain}); aborting before lake build to avoid a "
                    f"cold Mathlib compile.\n\n{error}"
                ),
            )
        cache_log = bump_next.redact(
            ((cache_res.stdout or "") + "\n" + (cache_res.stderr or "")).strip()
        )
        if cache_log:
            print(f"mathlib cache restore (exit {cache_res.returncode}):\n{cache_log[-1000:]}")
        restored = (
            cache_output.is_file()
            and "restored=true" in cache_output.read_text(errors="replace").splitlines()
        )
        if cache_res.returncode != 0 or not restored:
            detail = (
                f"Mathlib cache did not restore for {MATHLIB_REPO} master {mathlib_rev[:12]} "
                f"({toolchain}) (get_mathlib.py exit {cache_res.returncode}, "
                f"restored={restored}); aborting before lake build to avoid a cold Mathlib "
                "compile."
            )
            if cache_log:
                detail += "\n\n" + cache_log[-1000:]
            return CanaryOutcome(
                base_branch=branch, base_sha=base_sha, mathlib_rev=mathlib_rev,
                toolchain=toolchain, status="setup_failure", reason="cache-miss", detail=detail,
            )

    rc, log_text, truncated, timed_out = build_fn(tree, env=env, timeout=build_timeout)
    if rc == 0 and not timed_out:
        return CanaryOutcome(
            base_branch=branch, base_sha=base_sha, mathlib_rev=mathlib_rev,
            toolchain=toolchain, status="success",
        )
    failures = tuple(bump_next.parse_lake_failures(log_text))
    tail = log_text.strip()[-1500:] if not failures else ""
    return CanaryOutcome(
        base_branch=branch, base_sha=base_sha, mathlib_rev=mathlib_rev,
        toolchain=toolchain, status="timeout" if timed_out else "failure",
        failures=failures, detail=tail, truncated=truncated,
    )


def write_summary(outcome: CanaryOutcome, run_url: str = "",
                  limit: int = MAX_SUMMARY_MODULES) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path:
        return
    with Path(summary_path).open("a", encoding="utf-8") as handle:
        handle.write(f"## {ISSUE_TITLE}\n\n{outcome.format_markdown(run_url=run_url, limit=limit)}\n")


def print_failures(outcome: CanaryOutcome, *, limit: int = MAX_SUMMARY_MODULES) -> None:
    """Print redacted failing modules to stdout so job logs expose the full breakdown."""
    if not outcome.failures:
        return
    print(f"Failing modules ({outcome.count}):")
    for mod, err in outcome.failures[:limit]:
        safe_mod = bump_next.sanitize_error_excerpt(mod, limit=120)
        safe_err = bump_next.sanitize_error_excerpt(err) if err else ""
        print(f"  - {safe_mod}: {safe_err}" if safe_err else f"  - {safe_mod}")
    if outcome.count > limit:
        print(f"  - ... and {outcome.count - limit} more failing modules.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--dry-run", action="store_true",
                        help="run locally without creating, commenting on, or closing issues")
    parser.add_argument("--repo", default=REPO, help=f"OWNER/NAME (default {REPO})")
    parser.add_argument("--run-url", default="", help="workflow run URL to include in the report")
    parser.add_argument("--build-timeout", type=int, default=DEFAULT_BUILD_TIMEOUT,
                        help=f"seconds for `lake build` (default {DEFAULT_BUILD_TIMEOUT})")
    parser.add_argument("--keep-worktree", action="store_true",
                        help="keep the temporary worktree and print its path")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.build_timeout < 1:
        parser.error("--build-timeout must be positive")
    tree = Path(tempfile.mkdtemp(prefix="mathlib-canary-")) / "tree"
    try:
        outcome = execute_canary(args.repo, tree, root=ROOT, build_timeout=args.build_timeout)
        write_summary(outcome, run_url=args.run_url)
        print_failures(outcome)
        action = report(args.repo, outcome, run_url=args.run_url, cwd=ROOT, dry_run=args.dry_run)
        print(f"mathlib_canary: {outcome.status} ({outcome.count} failing modules, "
              f"marker={outcome.marker}); {action}")
    except bump_next.Failure as error:
        print(f"mathlib_canary: {error}", file=sys.stderr)
        return 1
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"mathlib_canary: {type(error).__name__}: {bump_next.redact(str(error))}",
              file=sys.stderr)
        return 1
    finally:
        if args.keep_worktree:
            print(f"worktree kept at {tree}")
        elif tree.exists():
            try:
                bump_next.sh(["git", "worktree", "remove", "--force", str(tree)], cwd=ROOT)
            except bump_next.Failure as error:
                print(f"mathlib_canary: {error}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
