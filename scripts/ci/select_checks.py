"""Select expensive CI jobs from the complete diff of the checked-out event revision.

Pull requests confined to allowlisted prose or non-Lean website/CI files skip `lean-checks`;
merge groups still run it. Origin and Lean-fixture tooling suites skip on PR and merge-group
diffs confined to unaffected paths. Unknown, empty, forced, or push/manual events fail closed.
"""

import json
import os
from pathlib import Path
import re
import subprocess

_WEB_ONLY_PATHS = frozenset({
    "docbuild/404.html",
    "docbuild/api-content.js",
    "scripts/check_docs.py",
    "scripts/test_check_docs.py",
    "scripts/site_pages.py",
    "scripts/site_search.py",
    "scripts/site_shell.py",
    "scripts/site_workflows.py",
    "scripts/test_site_shell.py",
    "scripts/check_site_browser.py",
    "scripts/test_check_site_browser.py",
    "scripts/test_packed_api_browser.py",
})
_WEB_TOOL_PATH_RE = re.compile(
    r"tools/(?:class_inclusions|maps|playground|stats|viz)"
    r"(?:/(?!\.\.?(?:/|\Z))[A-Za-z0-9._-]+)+"
)
_WEB_WORKFLOW_PATH_RE = re.compile(
    r"\.github/workflows/(?:class_inclusions|maps|playground|viz|stats|docs|site-smoke)\.yml"
)


_SUBTREE_AGENTS_RE = re.compile(r"CslibFrontier/(?:[A-Za-z_][A-Za-z0-9_]*/)+AGENTS\.md")


def is_subtree_agents_md(path: str) -> bool:
    """Whether `path` is a subtree `CslibFrontier/<Area>/.../AGENTS.md` guide."""
    return _SUBTREE_AGENTS_RE.fullmatch(path) is not None


def is_bib_path(path: str) -> bool:
    """Whether `path` is `references.bib` or a flat `bib/<name>.bib` shard."""
    if path == "references.bib":
        return True
    if not (path.startswith("bib/") and path.endswith(".bib")):
        return False
    name = path[4:]
    return "/" not in name and name not in {".bib", "..bib"} and not name.startswith(".")


def prose_path(path: str) -> bool:
    """Markdown maintained as prose, outside the compiled registries and Guide."""
    return (path in {"AGENTS.md", "README.md", "CONTRIBUTING.md", "ROADMAP.md"}
            or re.fullmatch(r"(policy|roadmap|results)/[^/]+\.md", path) is not None
            or is_subtree_agents_md(path))


def manual_markdown_path(path: str) -> bool:
    """Markdown pages under `manual/` (excluding `manual/**/data/*` code and fixtures)."""
    return re.fullmatch(
        r"manual/(?:(?!data/)[a-z][a-z0-9-]*/)?[A-Za-z0-9_-]+\.md", path) is not None


# A Lean source of the library or of a test or results library.
LEAN_SOURCE = re.compile(r"CslibFrontier(?:Tests|Results)?(?:/[^/]+)*\.lean")


def web_only_path(path: str) -> bool:
    """Non-Lean website, subsite tooling, and site-workflow files (never `*.lean` or `..`).

    Verified in `.github/workflows/lean_action_ci.yml` not to be executed or imported by
    `lean-checks`, `cache-origin-checks`, or any `outputs.tooling`-gated test step; `source-checks`
    still runs `scripts/test_*.py` and `scripts/check_docs.py --config-only` unconditionally.
    """
    if ".." in path or path.lower().endswith(".lean"):
        return False
    return (path in _WEB_ONLY_PATHS
            or _WEB_TOOL_PATH_RE.fullmatch(path) is not None
            or _WEB_WORKFLOW_PATH_RE.fullmatch(path) is not None)


def classify(event: str, paths: list[str]) -> tuple[bool, bool, bool]:
    """Return whether to run Lean, the origin suite, and Lean-side Python tooling unit tests.

    On `pull_request`, diffs confined to `prose_path` or `web_only_path` skip `lean`; `merge_group`
    still runs `lean`. Unknown, empty, forced, or push/manual changes enable all three
    (fail-closed).
    """
    if not paths or event not in {"pull_request", "merge_group"}:
        return True, True, True
    lean_unaffected = all(prose_path(path) or web_only_path(path) for path in paths)
    origin_unaffected = all(
        prose_path(path) or web_only_path(path) or is_bib_path(path)
        or manual_markdown_path(path) or LEAN_SOURCE.fullmatch(path)
        for path in paths)
    tooling_unaffected = origin_unaffected and "CslibFrontierResults/Registry.lean" not in paths
    return (event != "pull_request" or not lean_unaffected,
            not origin_unaffected,
            not tooling_unaffected)


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args])


def event_paths(event: str, payload: dict, sha: str) -> list[str]:
    if git("rev-parse", "HEAD").decode().strip() != sha:
        raise ValueError("checkout differs from event SHA")
    if event == "pull_request":
        parents = git("show", "-s", "--format=%P", sha).decode().split()
        if len(parents) != 2 or parents[1] != payload["pull_request"]["head"]["sha"]:
            raise ValueError("pull request merge parents do not match the event")
        base = parents[0]
    else:
        group = payload["merge_group"]
        base = group["base_sha"]
        if group["head_sha"] != sha or not re.fullmatch("[0-9a-f]{40}", base):
            raise ValueError("invalid merge group range")
        if subprocess.run(["git", "cat-file", "-e", f"{base}^{{commit}}"],
                          stderr=subprocess.DEVNULL).returncode:
            git("fetch", "--no-tags", "--depth=1", "origin", base)
    diff = git("diff", "--no-renames", "--name-only", "-z", base, sha, "--")
    return [os.fsdecode(path) for path in diff.split(b"\0") if path]


def main() -> None:
    event = os.environ["GITHUB_EVENT_NAME"]
    paths = []
    if event in {"pull_request", "merge_group"} and os.getenv("FORCE_FULL_CI") not in {"1", "true"}:
        try:
            payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
            paths = event_paths(event, payload, os.environ["GITHUB_SHA"])
        except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
            print(f"Full validation because the comparison is unavailable: {error}")
    lean, origin, tooling = classify(event, paths)
    print(f"{len(paths)} changed paths; Lean: {lean}; HTTP cache origin: {origin}; "
          f"Lean tooling tests: {tooling}")
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"lean={str(lean).lower()}\norigin={str(origin).lower()}\n"
              f"tooling={str(tooling).lower()}", file=output)


if __name__ == "__main__":
    main()
