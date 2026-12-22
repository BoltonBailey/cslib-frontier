"""Exercise the hosted-runner cleanup boundary without deleting real SDKs.

Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
"""

import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/ci/prepare-runner.sh"
_HARDENING_SPEC = importlib.util.spec_from_file_location(
    "_workflow_hardening_helpers", Path(__file__).with_name("test_workflow_hardening.py")
)
hardening = importlib.util.module_from_spec(_HARDENING_SPEC)
sys.modules[_HARDENING_SPEC.name] = hardening
_HARDENING_SPEC.loader.exec_module(hardening)
RUNS_ON_LINE_RE = re.compile(r"^(?:runs-on|'runs-on'|\"runs-on\")\s*:")
_GHA_CONTEXT_PATH_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
_GHA_STRING_RE = re.compile(r"^'(?:[^']|'')*'$")


def eval_gha_runs_on_expr(expr: str, ctx: dict[str, object]) -> object:
    """Evaluate a flat `${{ ... }}` `runs-on` expression with GHA case-insensitive `==`."""
    stripped = expr.strip()
    if not (stripped.startswith("${{") and stripped.endswith("}}")):
        raise ValueError(f"expected GitHub Actions expression, got {expr!r}")
    body = stripped[3:-2].strip()
    if any(ch in body for ch in "()!<>"):
        raise ValueError(f"unsupported expression syntax in {expr!r}")

    def eval_atom(token: str) -> object:
        token = token.strip()
        if _GHA_STRING_RE.match(token):
            return token[1:-1].replace("''", "'")
        if _GHA_CONTEXT_PATH_RE.match(token):
            cur: object = ctx
            for part in token.split("."):
                if not isinstance(cur, dict) or part not in cur:
                    return ""
                cur = cur[part]
            return cur
        raise ValueError(f"unsupported expression atom {token!r}")

    def eval_factor(factor: str) -> object:
        parts = factor.split("==")
        if len(parts) == 1:
            return eval_atom(parts[0])
        if len(parts) == 2:
            left, right = eval_atom(parts[0]), eval_atom(parts[1])
            if isinstance(left, str) and isinstance(right, str):
                return left.lower() == right.lower()
            return left == right
        raise ValueError(f"chained equality in {factor!r}")

    result: object = False
    for or_branch in body.split("||"):
        branch_val: object = True
        for and_factor in or_branch.split("&&"):
            branch_val = eval_factor(and_factor)
            if not branch_val:
                break
        result = branch_val
        if result:
            return result
    return result


def parse_job_runners_stdlib(text: str) -> dict[str, str]:
    """Parse `{job_name: runs_on}` from a workflow using stdlib only, failing closed."""
    runners: dict[str, str] = {}
    seen_jobs: set[str] = set()
    in_jobs = False
    job_indent: int | None = None
    prop_indent: int | None = None
    current_job: str | None = None
    in_block_scalar: int | None = None

    for line_no, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))
        if in_block_scalar is not None:
            if stripped and indent <= in_block_scalar:
                in_block_scalar = None
            else:
                continue
        if not stripped or stripped.startswith("#"):
            continue
        code = hardening.strip_inline_comment(stripped)
        if not code:
            continue
        if indent == 0:
            if RUNS_ON_LINE_RE.match(code):
                raise ValueError(f"line {line_no}: runs-on outside job")
            in_jobs = code == "jobs:"
            job_indent = None
            prop_indent = None
            current_job = None
        elif in_jobs:
            if job_indent is None:
                job_indent = indent
            if indent == job_indent and code.endswith(":") and not code.startswith("-"):
                current_job = hardening.unquote_yaml_key(code[:-1].strip())
                if current_job in seen_jobs:
                    raise ValueError(f"line {line_no}: duplicate job {current_job!r}")
                seen_jobs.add(current_job)
                prop_indent = None
            elif current_job is not None and indent > job_indent:
                if prop_indent is None:
                    prop_indent = indent
                if RUNS_ON_LINE_RE.match(code):
                    if indent != prop_indent or code.startswith("-"):
                        raise ValueError(f"line {line_no}: nested runs-on inside {current_job!r}")
                    if current_job in runners:
                        raise ValueError(f"line {line_no}: duplicate runs-on in {current_job!r}")
                    rhs = code.split(":", 1)[1].strip()
                    if not rhs or rhs[0] in "|>[{":
                        raise ValueError(f"line {line_no}: non-scalar runs-on in {current_job!r}")
                    runners[current_job] = hardening.unquote_yaml_key(rhs)
            elif RUNS_ON_LINE_RE.match(code):
                raise ValueError(f"line {line_no}: runs-on outside active job")
        elif RUNS_ON_LINE_RE.match(code):
            raise ValueError(f"line {line_no}: runs-on outside jobs mapping")

        scalar_indent = hardening.block_scalar_parent_indent(line)
        if scalar_indent is not None:
            in_block_scalar = scalar_indent
    if seen_jobs - set(runners):
        missing = ", ".join(sorted(seen_jobs - set(runners)))
        raise ValueError(f"job(s) missing runs-on: {missing}")
    return runners


class PrepareRunnerTests(unittest.TestCase):
    def run_cleanup(self, **overrides):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            log = root / "commands"
            for command in ("df", "sudo"):
                stub = root / command
                body = ('#!/bin/sh\nprintf "%s\\n" "' + command +
                        ' $*" >> "$CLEANUP_COMMAND_LOG"\n')
                if command == "sudo":
                    body += 'exit "${CLEANUP_TEST_EXIT:-0}"\n'
                else:
                    body += ('if [ "${CLEANUP_TEST_ALL_DF_EXIT:-0}" != 0 ]; then\n'
                             '  exit "$CLEANUP_TEST_ALL_DF_EXIT"\n'
                             'fi\n'
                             'if [ "$1" = "-Pk" ]; then\n'
                             '  printf "Filesystem 1024-blocks Used Available Capacity Mounted on\\n"\n'
                             '  printf "/dev/root 304087040 62914560 %s 21%% /\\n" '
                             '"${CLEANUP_TEST_FREE_KIB:-52428800}"\n'
                             '  exit "${CLEANUP_TEST_DF_EXIT:-0}"\n'
                             'fi\n')
                stub.write_text(body)
                stub.chmod(0o755)
            env = {**os.environ, "GITHUB_ACTIONS": "true",
                   "RUNNER_ENVIRONMENT": "github-hosted", "RUNNER_OS": "Linux",
                   "PATH": directory, "CLEANUP_COMMAND_LOG": str(log), **overrides}
            result = subprocess.run(["/bin/bash", str(SCRIPT)], env=env,
                                    text=True, capture_output=True, check=False)
            return result, log.read_text().splitlines() if log.exists() else []

    def test_no_cleanup_on_local_self_hosted_or_other_os(self):
        for override in ({"GITHUB_ACTIONS": ""}, {"RUNNER_ENVIRONMENT": ""},
                         {"RUNNER_ENVIRONMENT": "self-hosted"}, {"RUNNER_OS": "macOS"}):
            with self.subTest(override=override):
                result, commands = self.run_cleanup(**override)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(commands, [])
                self.assertIn("Skipping", result.stdout)

    def test_only_unused_sdks_between_disk_reports(self):
        result, commands = self.run_cleanup()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(commands, ["df -h /", "df -Pk /",
                                   "sudo rm -rf -- /usr/local/lib/android /usr/share/dotnet",
                                   "df -h /"])

    def test_free_space_threshold(self):
        threshold = 60 * 1024 * 1024
        for free_kib in (threshold - 1, threshold, 92274688, 231 * 1024 * 1024):
            with self.subTest(free_kib=free_kib):
                result, commands = self.run_cleanup(CLEANUP_TEST_FREE_KIB=str(free_kib))
                self.assertEqual(result.returncode, 0, result.stderr)
                if free_kib >= threshold:
                    self.assertEqual(commands, ["df -h /", "df -Pk /"])
                    self.assertIn("Skipping SDK cleanup", result.stdout)
                else:
                    self.assertTrue(any(command.startswith("sudo ") for command in commands))

    def test_operator_threshold_and_invalid_override(self):
        for override, skip in (("45", True), ("", False), ("0", False), ("07", False),
                               ("invalid", False)):
            with self.subTest(override=override):
                result, commands = self.run_cleanup(SDK_CLEANUP_MIN_GIB=override)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(any(cmd.startswith("sudo ") for cmd in commands), not skip)
        result, commands = self.run_cleanup(SDK_CLEANUP_MIN_GIB="100",
                                            CLEANUP_TEST_FREE_KIB="92274688")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(any(cmd.startswith("sudo ") for cmd in commands))

    def test_unavailable_space_measurement_keeps_cleanup(self):
        for override in ({"CLEANUP_TEST_FREE_KIB": "unknown"},
                         {"CLEANUP_TEST_FREE_KIB": "242221056", "CLEANUP_TEST_DF_EXIT": "1"},
                         {"CLEANUP_TEST_ALL_DF_EXIT": "1"}):
            with self.subTest(override=override):
                result, commands = self.run_cleanup(**override)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue(any(command.startswith("sudo ") for command in commands))

    def test_cleanup_failure_is_reported(self):
        result, commands = self.run_cleanup(CLEANUP_TEST_EXIT="23")
        self.assertEqual(result.returncode, 23)
        self.assertEqual(len(commands), 3)

    def test_workflow_reclaims_space_before_restoring_cache(self):
        workflow = (ROOT / ".github/workflows/lean_action_ci.yml").read_text()
        self.assertLess(workflow.index("scripts/ci/prepare-runner.sh"),
                        workflow.index("- name: Restore .lake/packages from the Actions cache"))

    def test_only_authorized_jobs_can_select_a_billed_runner(self):
        lean_selected = (
            "${{ github.event_name == 'push' && github.ref == 'refs/heads/main' && "
            "vars.MAIN_BUILD_RUNNER || github.event_name == 'merge_group' && "
            "vars.MERGE_GROUP_RUNNER || github.event_name == 'pull_request' && "
            "vars.PR_BUILD_RUNNER || github.event_name == 'workflow_dispatch' && "
            "github.ref == 'refs/heads/bump/next' && vars.BUMP_BUILD_RUNNER || 'ubuntu-24.04' }}"
        )
        control_shared_selected = (
            "${{ (github.event_name == 'push' && github.ref == 'refs/heads/main' || "
            "github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/bump/next' || "
            "github.event_name == 'merge_group' || github.event_name == 'pull_request') && "
            "vars.CONTROL_RUNNER || 'ubuntu-latest' }}"
        )
        control_main_selected = (
            "${{ github.event_name == 'push' && github.ref == 'refs/heads/main' && "
            "vars.CONTROL_RUNNER || 'ubuntu-latest' }}"
        )
        control_bump_selected = (
            "${{ github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/bump/next' && "
            "vars.CONTROL_RUNNER || 'ubuntu-latest' }}"
        )
        control_pr_selected = (
            "${{ github.event_name == 'pull_request' && vars.CONTROL_RUNNER || 'ubuntu-latest' }}"
        )
        control_cleanup_selected = (
            "${{ github.ref == 'refs/heads/main' && (github.event_name == 'push' || "
            "github.event_name == 'schedule') && vars.CONTROL_RUNNER || 'ubuntu-latest' }}"
        )
        docs_selected = (
            "${{ (github.event_name == 'schedule' || github.event_name == 'workflow_dispatch') && "
            "github.ref == 'refs/heads/main' && vars.DOCS_BUILD_RUNNER || 'ubuntu-24.04' }}"
        )
        expected_jobs = {
            "lean_action_ci.yml": {
                "select-checks": control_shared_selected,
                "cache-origin-checks": control_shared_selected,
                "source-checks": control_shared_selected,
                "cold-cache-gate": "ubuntu-latest",
                "lean-checks": lean_selected,
                "prune-lake-caches": control_main_selected,
                "ci-checks": control_shared_selected,
                "publish-gcs-cache": control_main_selected,
                "publish-bump-cache": control_bump_selected,
                "publish-mit-cache": control_main_selected,
                "pr-notices": control_pr_selected,
            },
            "merge-queue-cleanup.yml": {"cancel-stale-merge-groups": control_cleanup_selected},
            "pr-title.yml": {"check-title": control_pr_selected},
            "docs.yml": {
                "docs": docs_selected, "deploy": "ubuntu-latest", "report-status": "ubuntu-latest",
            },
        }
        workflows = hardening.workflow_paths()
        self.assertTrue(workflows)
        for path in workflows:
            text = path.read_text(encoding="utf-8")
            job_runners = parse_job_runners_stdlib(text)
            if hardening.yaml is not None:
                data = hardening.yaml.safe_load(text)
                self.assertIsInstance(data, dict, path.name)
                jobs = data.get("jobs")
                self.assertIsInstance(jobs, dict, path.name)
                yaml_runners = {}
                for job_name, job_cfg in jobs.items():
                    self.assertIsInstance(job_cfg, dict, f"{path.name}:{job_name}")
                    runner = job_cfg.get("runs-on")
                    self.assertIsInstance(runner, str, f"{path.name}:{job_name}")
                    yaml_runners[job_name] = runner
                self.assertEqual(job_runners, yaml_runners, path.name)
            if path.name in expected_jobs:
                self.assertEqual(job_runners, expected_jobs[path.name], path.name)
            else:
                for job_name, runner in job_runners.items():
                    with self.subTest(workflow=path.name, job=job_name, runner=runner):
                        self.assertIn(runner, {"ubuntu-latest", "ubuntu-24.04"})
        self.assertNotIn("pull_request", docs_selected)
        # Pull requests must stay off BUMP_BUILD_RUNNER because GitHub Actions compares strings
        # case-insensitively and no server-side runner restriction enforces exact `bump/next`
        # branch identity on `pull_request` jobs.
        self.assertEqual(lean_selected.count("vars.BUMP_BUILD_RUNNER"), 1)
        self.assertNotIn("head.ref", lean_selected)
        self.assertNotIn("head_ref", lean_selected)
        self.assertNotIn("startsWith(", lean_selected)

    def test_lean_checks_runner_selector_keeps_all_prs_off_bump_runner(self):
        workflow_text = (ROOT / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        lean_runs_on = parse_job_runners_stdlib(workflow_text)["lean-checks"]
        repo = "cslib-community/cslib-frontier"
        base_vars = {
            "MAIN_BUILD_RUNNER": "main-runner",
            "MERGE_GROUP_RUNNER": "mg-runner",
            "PR_BUILD_RUNNER": "pr-runner",
            "BUMP_BUILD_RUNNER": "bump-runner",
        }

        def pr_ctx(head_ref: str, *, head_repo: str = repo, vars_map: dict[str, str]):
            return {
                "github": {
                    "event_name": "pull_request",
                    "ref": "refs/pull/17849/merge",
                    "base_ref": "main",
                    "head_ref": head_ref,
                    "repository": repo,
                    "event": {"pull_request": {
                        "head": {"ref": head_ref, "repo": {"full_name": head_repo}},
                    }},
                },
                "vars": vars_map,
            }

        # Every pull_request — including `bump/next` and case-mismatched spellings such as
        # `BUMP/next`, `Bump/Next`, and `bump/NEXT` — must stay on PR_BUILD_RUNNER / ubuntu-24.04.
        no_pr_vars = {**base_vars, "PR_BUILD_RUNNER": ""}
        for head_ref in ("bump/next", "BUMP/next", "Bump/Next", "bump/NEXT", "bump/other", "feat"):
            with self.subTest(head_ref=head_ref, pr_runner="set"):
                self.assertEqual(
                    eval_gha_runs_on_expr(lean_runs_on, pr_ctx(head_ref, vars_map=base_vars)),
                    "pr-runner",
                )
            with self.subTest(head_ref=head_ref, pr_runner="unset"):
                self.assertEqual(
                    eval_gha_runs_on_expr(lean_runs_on, pr_ctx(head_ref, vars_map=no_pr_vars)),
                    "ubuntu-24.04",
                )
            with self.subTest(head_ref=head_ref, pr_runner="fork"):
                ctx = pr_ctx(head_ref, head_repo="someone/cslib-frontier", vars_map={})
                self.assertEqual(eval_gha_runs_on_expr(lean_runs_on, ctx), "ubuntu-24.04")

        # Non-PR events keep their existing runner routing.
        non_pr_cases = (
            ("push", "refs/heads/main", "main-runner"),
            ("push", "refs/heads/other", "ubuntu-24.04"),
            ("merge_group", "refs/heads/gh-readonly-queue/main/pr-1", "mg-runner"),
            ("workflow_dispatch", "refs/heads/bump/next", "bump-runner"),
            ("workflow_dispatch", "refs/heads/main", "ubuntu-24.04"),
        )
        for event_name, ref, expected in non_pr_cases:
            with self.subTest(event_name=event_name, ref=ref):
                ctx = {"github": {"event_name": event_name, "ref": ref}, "vars": base_vars}
                self.assertEqual(eval_gha_runs_on_expr(lean_runs_on, ctx), expected)

        # Demonstrate why a workflow-side `head.ref == 'bump/next'` PR check is unsafe under
        # GitHub Actions' case-insensitive string equality: case-mismatched refs match it.
        unsafe_pr_selector = (
            "${{ github.event_name == 'pull_request' && github.base_ref == 'main' && "
            "github.event.pull_request.head.repo.full_name == github.repository && "
            "github.event.pull_request.head.ref == 'bump/next' && vars.BUMP_BUILD_RUNNER || "
            "'ubuntu-24.04' }}"
        )
        for mismatched_ref in ("BUMP/next", "Bump/Next", "bump/NEXT"):
            with self.subTest(mismatched_ref=mismatched_ref):
                ctx = pr_ctx(mismatched_ref, vars_map=base_vars)
                self.assertEqual(eval_gha_runs_on_expr(unsafe_pr_selector, ctx), "bump-runner")

    def test_runner_parser_fails_closed_on_comments_block_scalars_and_anomalies(self):
        commented_and_block = "\n".join([
            "on: push",
            "jobs:",
            "  rogue: # commented job header",
            "    runs-on: billed-runner",
            "    steps:",
            "      - run: |",
            "          runs-on: ubuntu-latest",
            "  second:",
            "    runs-on: 'ubuntu-24.04' # inline comment",
        ])
        self.assertEqual(
            parse_job_runners_stdlib(commented_and_block),
            {"rogue": "billed-runner", "second": "ubuntu-24.04"},
        )
        for bad_yaml in (
            "on: push\nruns-on: billed\njobs:\n  a:\n    runs-on: ubuntu-latest\n",
            "jobs:\n  a:\n    steps:\n      - runs-on: ubuntu-latest\n",
            "jobs:\n  a:\n    runs-on: ubuntu-latest\n    runs-on: billed\n",
            "jobs:\n  a:\n    runs-on: ubuntu-latest\n  a:\n    runs-on: billed\n",
            "jobs:\n  a:\n    runs-on: [ubuntu-latest]\n",
            "jobs:\n  a:\n    uses: ./.github/workflows/other.yml\n",
        ):
            with self.subTest(bad_yaml=bad_yaml):
                with self.assertRaises(ValueError):
                    parse_job_runners_stdlib(bad_yaml)


if __name__ == "__main__":
    unittest.main()
