# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/ci/run_post_build.py."""

from __future__ import annotations

import io
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import Mock, call, patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scripts.ci import run_post_build as runner  # noqa: E402


class SelectChecksTests(unittest.TestCase):
    def test_event_selection_matches_ci_matrix(self) -> None:
        pr = [c.name for c, _ in runner.select_checks("pull_request", "deadbeef")]
        mg = [c.name for c, _ in runner.select_checks("merge_group", "deadbeef")]
        push = [c.name for c, _ in runner.select_checks("push", "")]
        dispatch = [c.name for c, _ in runner.select_checks("workflow_dispatch", "")]
        unknown = [c.name for c, _ in runner.select_checks("schedule", "")]
        local = [c.name for c, _ in runner.select_checks("local", "origin/main")]

        expected_pr_and_local = [
            "Tidy statement ratchet",
            "Security premise report (changed modules)",
            "Reduction witness ratchet (changed modules)",
            "Named assumptions (whole library)",
            "Result registry references",
            "Changed-file lints",
            "Dead code (changed files)",
            "Projection chain ratchet (changed modules)",
            "checkInitImports",
            "check_axioms",
        ]
        self.assertEqual(pr, expected_pr_and_local)
        self.assertEqual(local, expected_pr_and_local)
        self.assertEqual(
            mg,
            [
                "Tidy statement ratchet",
                "Named assumptions (whole library)",
                "Result registry references",
                "Changed-file lints",
                "Projection chain report",
                "checkInitImports",
                "check_axioms",
            ],
        )
        self.assertEqual(
            push,
            [
                "Tidy statement ratchet",
                "Result registry references",
                "Projection chain report",
                "checkInitImports",
                "check_axioms",
            ],
        )
        expected_dispatch = [
            "Tidy statement ratchet",
            "Named assumptions (whole library)",
            "Result registry references",
            "Projection chain report",
            "checkInitImports",
            "check_axioms",
        ]
        self.assertEqual(dispatch, expected_dispatch)
        self.assertEqual(unknown, expected_dispatch)

    def test_base_substitution_and_fail_closed_when_missing(self) -> None:
        selected = dict(
            (check.name, cmd)
            for check, cmd in runner.select_checks("pull_request", "abc1234")
        )
        self.assertIn("abc1234", selected["Security premise report (changed modules)"])
        self.assertIn("abc1234", selected["Reduction witness ratchet (changed modules)"])
        self.assertIn("abc1234", selected["Changed-file lints"])
        self.assertIn("abc1234", selected["Dead code (changed files)"])
        self.assertIn("abc1234", selected["Projection chain ratchet (changed modules)"])
        for cmd in selected.values():
            self.assertNotIn(runner.BASE_PLACEHOLDER, cmd)

        for event in ("pull_request", "merge_group", "local"):
            with self.subTest(event=event):
                with self.assertRaisesRegex(ValueError, "non-empty --base"):
                    runner.select_checks(event, "")

    def test_required_build_targets_and_lake_exe_isolation(self) -> None:
        pr_selected = runner.select_checks("pull_request", "abc1234")
        self.assertEqual(
            runner.required_build_targets(pr_selected),
            ("CslibFrontier", "CslibFrontierResults", "CslibFrontierTests"),
        )
        mg_selected = runner.select_checks("merge_group", "abc1234")
        self.assertEqual(
            runner.required_build_targets(mg_selected),
            ("CslibFrontier", "CslibFrontierResults", "CslibFrontierTests"),
        )
        push_selected = runner.select_checks("push", "")
        self.assertEqual(
            runner.required_build_targets(push_selected),
            ("CslibFrontier", "CslibFrontierResults"),
        )
        by_name = {c.name: c for c in runner.CHECKS}
        for name in (
            "Dead code (changed files)",
            "Projection chain ratchet (changed modules)",
            "Projection chain report",
            "checkInitImports",
        ):
            self.assertTrue(by_name[name].uses_lake_exe, name)

    def test_normalize_event_reads_environment_when_unspecified(self) -> None:
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(runner.normalize_event(None), "local")
        with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "merge_group"}, clear=True):
            self.assertEqual(runner.normalize_event(None), "merge_group")
        with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "repository_dispatch"}, clear=True):
            self.assertEqual(runner.normalize_event(None), "workflow_dispatch")


class BudgetAndConfigTests(unittest.TestCase):
    def test_detect_total_memory_and_default_budget(self) -> None:
        with tempfile.TemporaryDirectory(prefix="post-build-mem-") as tmp:
            mem16 = Path(tmp) / "mem16"
            mem16.write_text("MemTotal:       16384000 kB\nMemFree: 8000000 kB\n", encoding="utf-8")
            mem32 = Path(tmp) / "mem32"
            mem32.write_text("MemTotal:       32768000 kB\n", encoding="utf-8")
            with patch.dict(os.environ, {}, clear=True):
                self.assertEqual(runner.default_memory_budget_gib(mem16), 10)
                self.assertEqual(runner.default_memory_budget_gib(mem32), 20)
                self.assertEqual(runner.default_memory_budget_gib(Path(tmp) / "missing"), 10)
            with patch.dict(os.environ, {"POST_BUILD_MEMORY_BUDGET_GIB": "14"}, clear=True):
                self.assertEqual(runner.default_memory_budget_gib(mem16), 14)
            with patch.dict(os.environ, {"POST_BUILD_MEMORY_BUDGET_GIB": "0"}, clear=True):
                with self.assertRaises(ValueError):
                    runner.default_memory_budget_gib(mem16)

    def test_default_lean_workers_and_env_override(self) -> None:
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(runner.default_lean_workers(), 2)
        with patch.dict(os.environ, {"POST_BUILD_LEAN_WORKERS": "3"}, clear=True):
            self.assertEqual(runner.default_lean_workers(), 3)
        with patch.dict(os.environ, {"POST_BUILD_LEAN_WORKERS": "0"}, clear=True):
            with self.assertRaises(ValueError):
                runner.default_lean_workers()


class SharedScanPlanTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="post-build-plan-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "CslibFrontier/Crypto").mkdir(parents=True)
        (self.root / "CslibFrontier/Crypto/Sample.lean").write_text("-- sample\n", encoding="utf-8")
        (self.root / "scripts").mkdir()
        (self.root / "scripts/reduction_witnesses_baseline.json").write_text("{}\n", encoding="utf-8")
        self.tmp_dir = self.root / "tmp"
        self.tmp_dir.mkdir()

    def test_pull_request_plans_both_shared_producers_and_wires_consumers(self) -> None:
        selected = runner.select_checks("pull_request", "abc1234")
        tasks = runner._plan_tasks(selected, root=self.root, tmp_dir=self.tmp_dir)
        by_id = {t.task_id: t for t in tasks}
        self.assertIn(runner.SECURITY_BUNDLE_KEY, by_id)
        self.assertIn(runner.RESULTS_EXPORT_KEY, by_id)

        bundle = by_id[runner.SECURITY_BUNDLE_KEY]
        self.assertTrue(bundle.lean_heavy)
        self.assertEqual(runner.SCAN_WEIGHT_GIB, 4)
        self.assertEqual(bundle.memory_weight_gib, runner.SCAN_WEIGHT_GIB)
        self.assertIn("--bundle", bundle.command)
        # Without a compiled `.lake/build/bin/security_premises` in `self.root`, fall back cleanly.
        self.assertEqual(
            bundle.command[:5],
            ("lake", "env", "lean", "--run", runner.csp.TOOL),
        )
        bundle_idx = bundle.command.index("--bundle")
        prem_arg, assump_arg, red_arg = bundle.command[bundle_idx + 1 : bundle_idx + 4]
        self.assertNotIn("-", (prem_arg, assump_arg, red_arg))
        self.assertIn("CslibFrontier.Crypto.Sample", bundle.stdin_text or "")

        by_name = {t.name: t for t in tasks if not t.is_producer}
        prem = by_name["Security premise report (changed modules)"]
        red = by_name["Reduction witness ratchet (changed modules)"]
        assump = by_name["Named assumptions (whole library)"]
        reg = by_name["Result registry references"]

        self.assertEqual(prem.deps, frozenset({runner.SECURITY_BUNDLE_KEY}))
        self.assertFalse(prem.lean_heavy)
        self.assertEqual(prem.memory_weight_gib, 1)
        self.assertIn("--scan-output", prem.command)
        self.assertIn(prem_arg, prem.command)

        self.assertEqual(red.deps, frozenset({runner.SECURITY_BUNDLE_KEY}))
        self.assertFalse(red.lean_heavy)
        self.assertIn("--scan-output", red.command)
        self.assertIn(red_arg, red.command)

        self.assertEqual(
            assump.deps, frozenset({runner.SECURITY_BUNDLE_KEY, runner.RESULTS_EXPORT_KEY})
        )
        self.assertFalse(assump.lean_heavy)
        self.assertIn("--scan-output", assump.command)
        self.assertIn(assump_arg, assump.command)
        self.assertIn("--results-export", assump.command)

        self.assertEqual(reg.deps, frozenset({runner.RESULTS_EXPORT_KEY}))
        self.assertTrue(reg.lean_heavy)
        self.assertIn("--no-build-check", reg.command)
        self.assertIn("--results-export", reg.command)

    def test_merge_group_and_push_only_enable_needed_shared_producers(self) -> None:
        mg_tasks = runner._plan_tasks(
            runner.select_checks("merge_group", "abc1234"), root=self.root, tmp_dir=self.tmp_dir
        )
        mg_ids = {t.task_id for t in mg_tasks}
        self.assertNotIn(runner.SECURITY_BUNDLE_KEY, mg_ids)
        self.assertIn(runner.RESULTS_EXPORT_KEY, mg_ids)
        mg_by_name = {t.name: t for t in mg_tasks if not t.is_producer}
        # Only one security scan on merge_group, so Named assumptions stays lean-heavy and unbundled.
        self.assertTrue(mg_by_name["Named assumptions (whole library)"].lean_heavy)
        self.assertNotIn("--scan-output", mg_by_name["Named assumptions (whole library)"].command)
        self.assertIn("--results-export", mg_by_name["Named assumptions (whole library)"].command)
        self.assertIn("--results-export", mg_by_name["Result registry references"].command)

        push_tasks = runner._plan_tasks(
            runner.select_checks("push", ""), root=self.root, tmp_dir=self.tmp_dir
        )
        push_ids = {t.task_id for t in push_tasks}
        self.assertNotIn(runner.SECURITY_BUNDLE_KEY, push_ids)
        self.assertNotIn(runner.RESULTS_EXPORT_KEY, push_ids)

    def test_malformed_reduction_baseline_unbundles_only_reductions(self) -> None:
        (self.root / "scripts/reduction_witnesses_baseline.json").write_text(
            "{not valid json", encoding="utf-8"
        )
        selected = runner.select_checks("pull_request", "abc1234")
        tasks = runner._plan_tasks(selected, root=self.root, tmp_dir=self.tmp_dir)
        by_id = {t.task_id: t for t in tasks}
        bundle = by_id[runner.SECURITY_BUNDLE_KEY]
        bundle_idx = bundle.command.index("--bundle")
        prem_arg, assump_arg, red_arg = bundle.command[bundle_idx + 1 : bundle_idx + 4]
        self.assertNotEqual(prem_arg, "-")
        self.assertNotEqual(assump_arg, "-")
        self.assertEqual(red_arg, "-")

        by_name = {t.name: t for t in tasks if not t.is_producer}
        self.assertEqual(by_name["Reduction witness ratchet (changed modules)"].deps, frozenset())
        self.assertNotIn(
            "--scan-output", by_name["Reduction witness ratchet (changed modules)"].command
        )
        self.assertIn("--scan-output", by_name["Security premise report (changed modules)"].command)
        self.assertIn("--scan-output", by_name["Named assumptions (whole library)"].command)

    def test_security_bundle_uses_fresh_native_binary_and_falls_back_when_stale(self) -> None:
        src = self.root / runner.csp.TOOL
        binary = self.root / runner.csp.BINARY_REL
        src.parent.mkdir(parents=True, exist_ok=True)
        binary.parent.mkdir(parents=True, exist_ok=True)
        src.write_text("-- SecurityPremises.lean\n", encoding="utf-8")
        binary.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        binary.chmod(0o755)
        src_mtime = src.stat().st_mtime
        os.utime(binary, (src_mtime + 10.0, src_mtime + 10.0))

        selected = runner.select_checks("pull_request", "abc1234")
        tasks = runner._plan_tasks(selected, root=self.root, tmp_dir=self.tmp_dir)
        bundle = next(t for t in tasks if t.task_id == runner.SECURITY_BUNDLE_KEY)
        self.assertEqual(bundle.command[0], str(binary))
        self.assertFalse(bundle.uses_lake_exe)

        # Make binary older than `scripts/SecurityPremises.lean` -> falls back to `lake env lean --run`.
        os.utime(binary, (src_mtime - 10.0, src_mtime - 10.0))
        stale_tasks = runner._plan_tasks(selected, root=self.root, tmp_dir=self.tmp_dir)
        stale_bundle = next(t for t in stale_tasks if t.task_id == runner.SECURITY_BUNDLE_KEY)
        self.assertEqual(
            stale_bundle.command[:5],
            ("lake", "env", "lean", "--run", runner.csp.TOOL),
        )


class IncrementalAxiomGatingTests(unittest.TestCase):
    def setUp(self) -> None:
        env_patch = patch.dict(os.environ, {"FORCE_FULL_CI": ""}, clear=False)
        env_patch.start()
        self.addCleanup(env_patch.stop)
        tmp = tempfile.TemporaryDirectory(prefix="post-build-axioms-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "CslibFrontier/Complexity").mkdir(parents=True)
        (self.root / "CslibFrontier/Complexity/Sample.lean").write_text(
            "module\npublic theorem sample_ok : True := trivial\n", encoding="utf-8"
        )
        (self.root / "scripts").mkdir()
        (self.root / "scripts/reduction_witnesses_baseline.json").write_text("{}\n", encoding="utf-8")
        self.tmp_dir = self.root / "tmp"
        self.tmp_dir.mkdir()

    def test_pull_request_uses_incremental_check_axioms_and_keeps_security_checks(self) -> None:
        changed = ("CslibFrontier/Complexity/Sample.lean",)
        self.assertFalse(runner.needs_full_axiom_scan(changed, root=self.root))
        mods = runner.changed_axiom_modules(changed, root=self.root)
        self.assertEqual(mods, ("CslibFrontier.Complexity.Sample",))

        selected = runner.select_checks(
            "pull_request", "abc1234", changed_files=changed, root=self.root
        )
        names = [c.name for c, _ in selected]
        self.assertIn("Security premise report (changed modules)", names)
        self.assertIn("Reduction witness ratchet (changed modules)", names)
        self.assertIn("Named assumptions (whole library)", names)
        self.assertIn("check_axioms", names)

        tasks = runner._plan_tasks(
            selected, root=self.root, tmp_dir=self.tmp_dir, axiom_modules=mods
        )
        task_ids = {t.task_id for t in tasks}
        self.assertIn(runner.SECURITY_BUNDLE_KEY, task_ids)
        ax_task = next(t for t in tasks if t.name == "check_axioms")
        self.assertIn("--modules-file", ax_task.command)
        mods_file = Path(ax_task.command[ax_task.command.index("--modules-file") + 1])
        self.assertEqual(mods_file.read_text(encoding="utf-8").splitlines(), list(mods))

    def test_docs_only_pr_skips_only_check_axioms(self) -> None:
        changed = ("README.md",)
        selected = runner.select_checks(
            "pull_request", "abc1234", changed_files=changed, root=self.root
        )
        names = [c.name for c, _ in selected]
        self.assertIn("Security premise report (changed modules)", names)
        self.assertNotIn("check_axioms", names)

    def test_metaprogram_syntax_simproc_notation_in_prefix_meta_and_attrs_force_full_scan(self) -> None:
        samples = {
            "macro": 'module\nmacro "m" : tactic => `(tactic| trivial)\n',
            "simproc": "module\nsimproc myProc (_) := fun _ => pure .continue\n",
            "dsimproc": "module\ndsimproc myDProc (_) := fun _ => pure .continue\n",
            "builtin_simproc": "module\nbuiltin_simproc myBProc (_) := fun _ => pure .continue\n",
            "simproc_decl": "module\nsimproc_decl myDecl (_)\n",
            "notation": 'module\nnotation "foo" => True\n',
            "notation3": 'module\nnotation3 "foo" => True\n',
            "infixl": 'module\ninfixl:65 " +++ " => Nat.add\n',
            "prefix": 'module\nprefix:75 "~~~" => Not\n',
            "postfix": 'module\npostfix:max "!!!" => id\n',
            "open_in_macro": 'module\nopen Nat in macro "m" : tactic => `(tactic| trivial)\n',
            "open_in_elab": 'module\nopen Lean in elab "e" : tactic => pure ()\n',
            "open_in_syntax": 'module\nopen Lean in syntax "s" : tactic\n',
            "open_in_initialize": "module\nopen Lean in initialize pure ()\n",
            "meta_protected": "module\nmeta protected def f : Nat := 0\n",
            "meta_noncomputable": "module\nmeta noncomputable def f : Nat := 0\n",
            "meta_scoped": "module\nmeta scoped def f : Nat := 0\n",
            "meta_local": "module\nmeta local def f : Nat := 0\n",
            "meta_class": "module\nmeta class C where\n",
            "meta_mutual": "module\nmeta mutual\ndef f : Nat := 0\nend\n",
            "meta_newline": "module\nmeta\n  def f : Nat := 0\n",
            "attr_term_elab": "module\n@[term_elab foo] def myElab := 0\n",
            "attr_builtin_term_elab": "module\n@[builtin_term_elab foo] def myElab := 0\n",
            "attr_tactic": "module\n@[tactic foo] def myTac := 0\n",
            "attr_builtin_tactic": "module\n@[builtin_tactic foo] def myTac := 0\n",
            "attr_command_elab": "module\n@[command_elab foo] def myCmd := 0\n",
            "attr_builtin_command_elab": "module\n@[builtin_command_elab foo] def myCmd := 0\n",
            "attr_macro": "module\n@[macro foo] def myMac := 0\n",
            "attr_builtin_macro": "module\n@[builtin_macro foo] def myMac := 0\n",
            "attr_simproc": "module\n@[simproc] def mySp := 0\n",
            "attr_dsimproc": "module\n@[dsimproc] def myDsp := 0\n",
            "attr_app_delab": "module\n@[app_delab foo] def myDelab := 0\n",
            "attr_builtin_app_delab": "module\n@[builtin_app_delab foo] def myDelab := 0\n",
            "attr_delab": "module\n@[delab app.foo] def myDelab := 0\n",
            "attr_builtin_delab": "module\n@[builtin_delab app.foo] def myDelab := 0\n",
            "attr_app_unexpander": "module\n@[app_unexpander foo] def myUnexp := 0\n",
            "attr_builtin_app_unexpander": "module\n@[builtin_app_unexpander foo] def myUnexp := 0\n",
            "command_attr_simproc": "module\nattribute [simproc] foo\n",
        }
        for label, content in samples.items():
            with self.subTest(label=label):
                rel = f"CslibFrontier/Complexity/Meta_{label}.lean"
                (self.root / rel).write_text(content, encoding="utf-8")
                self.assertTrue(runner.needs_full_axiom_scan((rel,), root=self.root), label)

    def test_comments_docstrings_and_strings_do_not_trigger_false_positive_metaprogram(self) -> None:
        rel = "CslibFrontier/Complexity/DocProse.lean"
        (self.root / rel).write_text(
            "module\n"
            "/-! Discusses prefix notation, postfix syntax, macro expansion, and meta theory. -/\n"
            "-- initialize and simproc mentioned in a line comment\n"
            'public def label : String := "notation prefix macro syntax"\n'
            "public theorem prose_ok : True := trivial\n",
            encoding="utf-8",
        )
        self.assertFalse(runner.needs_full_axiom_scan((rel,), root=self.root))

    def test_full_axiom_scan_triggers_force_full_ci_and_non_pr_events_never_skip(self) -> None:
        for trigger in (
            ".github/workflows/lean_action_ci.yml",
            "scripts/CheckAxioms.lean",
            "scripts/ci/comparison_base.sh",
            "scripts/ci/run_post_build.py",
            "CslibFrontierTests/Axioms.lean",
            "CslibFrontier/Tactic/PolyTime.lean",
            "lakefile.lean",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ):
            with self.subTest(trigger=trigger):
                self.assertTrue(runner.needs_full_axiom_scan((trigger,), root=self.root))
                selected = runner.select_checks(
                    "pull_request", "abc1234", changed_files=(trigger,), root=self.root
                )
                self.assertIn("check_axioms", [c.name for c, _ in selected])

        for val in ("1", "true", "TRUE"):
            with self.subTest(FORCE_FULL_CI=val):
                with patch.dict(os.environ, {"FORCE_FULL_CI": val}, clear=False):
                    self.assertTrue(
                        runner.needs_full_axiom_scan(
                            ("CslibFrontier/Complexity/Sample.lean",), root=self.root
                        )
                    )
                    selected = runner.select_checks(
                        "pull_request", "abc1234", changed_files=("README.md",), root=self.root
                    )
                    self.assertIn("check_axioms", [c.name for c, _ in selected])
                    direct_skip = runner.select_checks(
                        "pull_request", "abc1234", skip_check_axioms=True
                    )
                    self.assertIn("check_axioms", [c.name for c, _ in direct_skip])

        for event, base in (
            ("merge_group", "abc1234"),
            ("push", ""),
            ("workflow_dispatch", ""),
            ("local", "origin/main"),
        ):
            with self.subTest(event=event):
                selected = runner.select_checks(
                    event, base, changed_files=("README.md",), root=self.root
                )
                self.assertIn("check_axioms", [c.name for c, _ in selected])

    def test_workflow_exposes_force_full_ci_to_post_build_audits(self) -> None:
        wf = (runner.ROOT / ".github/workflows/lean_action_ci.yml").read_text(encoding="utf-8")
        # Top-level workflow `env:` must expose `FORCE_FULL_CI: ${{ vars.FORCE_FULL_CI }}`
        # so both `Post-build audits` and `Post-build audits (SigSnapshot fast-lane)` inherit it.
        jobs_idx = wf.index("\njobs:\n")
        top_header = wf[:jobs_idx]
        self.assertIn("  FORCE_FULL_CI: ${{ vars.FORCE_FULL_CI }}\n", top_header)
        self.assertIn('name: "Post-build audits"', wf)
        self.assertIn('name: "Post-build audits (SigSnapshot fast-lane)"', wf)

    def test_fail_closed_on_missing_or_empty_changed_files_and_bad_git_ref(self) -> None:
        for changed in (None, ()):
            with self.subTest(changed=changed):
                self.assertTrue(runner.needs_full_axiom_scan(changed, root=self.root))
                selected = runner.select_checks(
                    "pull_request", "abc1234", changed_files=changed, root=self.root
                )
                self.assertIn("check_axioms", [c.name for c, _ in selected])
        self.assertIsNone(runner.detect_changed_files(self.root, "not-a-git-repo"))
        self.assertIsNone(runner.detect_changed_files(self.root, ""))

    def test_detect_changed_files_in_git_repo_includes_added_modified_deleted_and_untracked(self) -> None:
        repo = self.root / "gitrepo"
        repo.mkdir()
        git_env = {
            **os.environ,
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        }
        subprocess.run(["git", "init", "-q"], cwd=repo, check=True, env=git_env)
        (repo / "keep.txt").write_text("v1\n", encoding="utf-8")
        (repo / "remove.txt").write_text("bye\n", encoding="utf-8")
        subprocess.run(["git", "add", "keep.txt", "remove.txt"], cwd=repo, check=True, env=git_env)
        subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, check=True, env=git_env)
        base_sha = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=repo, check=True, capture_output=True, text=True
        ).stdout.strip()
        (repo / "keep.txt").write_text("v2\n", encoding="utf-8")
        (repo / "remove.txt").unlink()
        (repo / "added.txt").write_text("new\n", encoding="utf-8")
        subprocess.run(["git", "add", "added.txt"], cwd=repo, check=True, env=git_env)
        (repo / "untracked.txt").write_text("u\n", encoding="utf-8")
        self.assertEqual(
            runner.detect_changed_files(repo, base_sha),
            ("added.txt", "keep.txt", "remove.txt", "untracked.txt"),
        )
        self.assertIsNone(runner.detect_changed_files(repo, "0" * 40))


class SchedulerTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-post-build-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def _py(self, code: str) -> tuple[str, ...]:
        return ("python3", "-c", code)

    def test_parallel_execution_preserves_canonical_order_and_annotations(self) -> None:
        # Use a file barrier so both checks can complete only if they run concurrently.
        barrier_a = self.root / "first.ready"
        barrier_b = self.root / "second.ready"
        barrier_script = (
            "import pathlib, sys, time\n"
            "mine, peer, msg = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]\n"
            "mine.write_text('ready')\n"
            "deadline = time.monotonic() + 5.0\n"
            "while not peer.exists():\n"
            "    if time.monotonic() > deadline:\n"
            "        raise TimeoutError(f'peer {peer} never started concurrently')\n"
            "    time.sleep(0.01)\n"
            "print(msg)\n"
            "if len(sys.argv) > 4:\n"
            "    print(sys.argv[4])\n"
        )
        checks = (
            (
                runner.Check("first", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                (
                    "python3", "-c", barrier_script,
                    str(barrier_a), str(barrier_b), "first-ok", "::notice title=First::found",
                ),
            ),
            (
                runner.Check("second", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=20),
                ("python3", "-c", barrier_script, str(barrier_b), str(barrier_a), "second-ok"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=4, root=self.root,
            github_actions=True, out=out, err=err,
        )
        self.assertEqual(code, 0, err.getvalue())
        self.assertEqual(err.getvalue(), "")
        stdout = out.getvalue()
        # Both ran concurrently (barrier succeeded); canonical replay emits `first` before `second`.
        self.assertIn("::group::first (", stdout)
        self.assertIn("::notice title=First::found\n", stdout)
        self.assertIn("::group::second (", stdout)
        self.assertLess(stdout.index("::group::first ("), stdout.index("::group::second ("))
        self.assertIn("2 ok, 0 failed.", stdout)

    def test_memory_budget_prevents_overcommitting_heavy_checks(self) -> None:
        log = self.root / "events.log"
        heavy_ready = self.root / "heavy_a.ready"
        light_ready = self.root / "light.ready"
        # Two 3 GiB checks cannot overlap under a 4 GiB budget; `light` (1 GiB) synchronizes via
        # barrier with `heavy-a` to deterministically verify overlap without timing flakiness.
        script = (
            "import fcntl, pathlib, sys, time\n"
            "name, log_path, mine, peer = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'start {name}\\n')\n"
            "    fh.flush()\n"
            "if mine:\n"
            "    pathlib.Path(mine).write_text('ready')\n"
            "if peer:\n"
            "    deadline = time.monotonic() + 5.0\n"
            "    while not pathlib.Path(peer).exists():\n"
            "        if time.monotonic() > deadline:\n"
            "            raise TimeoutError(f'peer {peer} never overlapped {name}')\n"
            "        time.sleep(0.01)\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'end {name}\\n')\n"
            "    fh.flush()\n"
        )
        checks = (
            (
                runner.Check("heavy-a", (), runner.ALL_EVENTS, memory_weight_gib=3, est_seconds=30),
                ("python3", "-c", script, "heavy-a", str(log), str(heavy_ready), str(light_ready)),
            ),
            (
                runner.Check("heavy-b", (), runner.ALL_EVENTS, memory_weight_gib=3, est_seconds=25),
                ("python3", "-c", script, "heavy-b", str(log), "", ""),
            ),
            (
                runner.Check("light", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                ("python3", "-c", script, "light", str(log), str(light_ready), str(heavy_ready)),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=3, memory_budget_gib=4, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0, err.getvalue())
        events = log.read_text(encoding="utf-8").splitlines()
        # `heavy-a` and `heavy-b` must never be active concurrently.
        active: set[str] = set()
        saw_heavy_and_light = False
        for line in events:
            action, name = line.split(" ", 1)
            if action == "start":
                active.add(name)
                self.assertFalse({"heavy-a", "heavy-b"}.issubset(active), events)
                if "light" in active and ("heavy-a" in active or "heavy-b" in active):
                    saw_heavy_and_light = True
            else:
                active.remove(name)
        self.assertTrue(saw_heavy_and_light, events)

    def test_single_oversized_check_still_makes_progress(self) -> None:
        checks = (
            (
                runner.Check("giant", (), runner.ALL_EVENTS, memory_weight_gib=12, est_seconds=10),
                self._py("print('ran-giant')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=3, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0)
        self.assertIn("ran-giant", out.getvalue())

    def test_failure_runs_all_checks_and_surfaces_annotations_and_stderr(self) -> None:
        checks = (
            (
                runner.Check("failing", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=20),
                self._py(
                    "import sys; print('::notice title=Elsewhere::1 diff'); "
                    "print('boom-err', file=sys.stderr); sys.exit(2)"
                ),
            ),
            (
                runner.Check("passing", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10),
                self._py("print('still-ran')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=4, root=self.root,
            github_actions=True, out=out, err=err,
        )
        self.assertEqual(code, 1)
        stdout, stderr = out.getvalue(), err.getvalue()
        self.assertIn("FAIL", stdout)
        self.assertIn("ok   ", stdout)
        self.assertIn("1 ok, 1 failed.", stdout)
        self.assertEqual((stdout + stderr).count("::notice title=Elsewhere::1 diff\n"), 1)
        self.assertIn("::error title=failing failed::", stdout)
        self.assertIn("still-ran", stdout)
        self.assertIn("=== FAIL: failing (exit 2,", stderr)
        self.assertIn("boom-err", stderr)

    def test_main_rejects_missing_base_on_pull_request(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(runner.ROOT / "scripts/ci/run_post_build.py"),
             "--event", "pull_request", "--base", ""],
            capture_output=True, text=True,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertIn("non-empty --base", proc.stderr)

    def test_upfront_build_check_runs_once_and_fails_closed_when_stale(self) -> None:
        checks = (
            (
                runner.Check(
                    "check-a", (), runner.ALL_EVENTS, build_targets=("CslibFrontier",)
                ),
                self._py("print('a-ok')"),
            ),
            (
                runner.Check(
                    "check-b", (), runner.ALL_EVENTS,
                    build_targets=("CslibFrontier", "CslibFrontierResults"),
                ),
                self._py("print('b-ok')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        with patch.object(runner, "build_outputs_current", return_value=True) as probe:
            code = runner.run_checks(
                checks, workers=2, root=self.root, github_actions=False,
                check_build=True, out=out, err=err,
            )
        self.assertEqual(code, 0, err.getvalue())
        probe.assert_called_once_with(("CslibFrontier", "CslibFrontierResults"), self.root)
        self.assertIn("Build freshness check (CslibFrontier CslibFrontierResults)", out.getvalue())

        # Stale outputs fail immediately without running any check.
        out2, err2 = io.StringIO(), io.StringIO()
        with patch.object(runner, "build_outputs_current", return_value=False) as stale_probe:
            code2 = runner.run_checks(
                checks, workers=2, root=self.root, github_actions=False,
                check_build=True, out=out2, err=err2,
            )
        self.assertEqual(code2, 1)
        stale_probe.assert_called_once_with(("CslibFrontier", "CslibFrontierResults"), self.root)
        self.assertIn("build outputs are missing or stale", err2.getvalue())
        self.assertNotIn("a-ok", out2.getvalue())

        # `--no-build-check` (`check_build=False`) skips the upfront probe entirely.
        out3, err3 = io.StringIO(), io.StringIO()
        with patch.object(runner, "build_outputs_current", side_effect=AssertionError("probed")):
            code3 = runner.run_checks(
                checks, workers=2, root=self.root, github_actions=False,
                check_build=False, out=out3, err=err3,
            )
        self.assertEqual(code3, 0, err3.getvalue())

    def test_lean_worker_cap_prevents_lean_thrashing_while_non_lean_overlaps(self) -> None:
        log = self.root / "lean-events.log"
        r1 = self.root / "lean1.ready"
        r2 = self.root / "lean2.ready"
        rp = self.root / "py1.ready"
        script = (
            "import fcntl, pathlib, sys, time\n"
            "name, log_path, mine, peers = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'start {name}\\n')\n"
            "    fh.flush()\n"
            "if mine:\n"
            "    pathlib.Path(mine).write_text('ready')\n"
            "deadline = time.monotonic() + 5.0\n"
            "for peer in peers:\n"
            "    while not pathlib.Path(peer).exists():\n"
            "        if time.monotonic() > deadline:\n"
            "            raise TimeoutError(f'peer {peer} never overlapped {name}')\n"
            "        time.sleep(0.01)\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'end {name}\\n')\n"
            "    fh.flush()\n"
        )
        checks = (
            (
                runner.Check("lean-1", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=30,
                             lean_heavy=True),
                ("python3", "-c", script, "lean-1", str(log), str(r1), str(r2), str(rp)),
            ),
            (
                runner.Check("lean-2", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=25,
                             lean_heavy=True),
                ("python3", "-c", script, "lean-2", str(log), str(r2), str(r1), str(rp)),
            ),
            (
                runner.Check("lean-3", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=20,
                             lean_heavy=True),
                ("python3", "-c", script, "lean-3", str(log), ""),
            ),
            (
                runner.Check("py-1", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10,
                             lean_heavy=False),
                ("python3", "-c", script, "py-1", str(log), str(rp), str(r1), str(r2)),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=4, lean_workers=2, memory_budget_gib=16, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0, err.getvalue())
        active: set[str] = set()
        max_lean_active = 0
        saw_py_with_two_lean = False
        for line in log.read_text(encoding="utf-8").splitlines():
            action, name = line.split(" ", 1)
            if action == "start":
                active.add(name)
                lean_now = sum(1 for item in active if item.startswith("lean-"))
                max_lean_active = max(max_lean_active, lean_now)
                if "py-1" in active and lean_now == 2:
                    saw_py_with_two_lean = True
            else:
                active.remove(name)
        self.assertLessEqual(max_lean_active, 2)
        self.assertTrue(saw_py_with_two_lean)

    def test_lake_exe_checks_are_serialized_while_other_checks_overlap(self) -> None:
        log = self.root / "lake-exe-events.log"
        exe1_ready = self.root / "exe1.ready"
        other_ready = self.root / "other.ready"
        script = (
            "import fcntl, pathlib, sys, time\n"
            "name, log_path, mine, peer = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'start {name}\\n')\n"
            "    fh.flush()\n"
            "if mine:\n"
            "    pathlib.Path(mine).write_text('ready')\n"
            "if peer:\n"
            "    deadline = time.monotonic() + 5.0\n"
            "    while not pathlib.Path(peer).exists():\n"
            "        if time.monotonic() > deadline:\n"
            "            raise TimeoutError(f'peer {peer} never overlapped {name}')\n"
            "        time.sleep(0.01)\n"
            "with open(log_path, 'a') as fh:\n"
            "    fcntl.flock(fh, fcntl.LOCK_EX)\n"
            "    fh.write(f'end {name}\\n')\n"
            "    fh.flush()\n"
        )
        checks = (
            (
                runner.Check("exe-1", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=30,
                             uses_lake_exe=True),
                ("python3", "-c", script, "exe-1", str(log), str(exe1_ready), str(other_ready)),
            ),
            (
                runner.Check("exe-2", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=25,
                             uses_lake_exe=True),
                ("python3", "-c", script, "exe-2", str(log), "", ""),
            ),
            (
                runner.Check("other", (), runner.ALL_EVENTS, memory_weight_gib=1, est_seconds=10,
                             uses_lake_exe=False),
                ("python3", "-c", script, "other", str(log), str(other_ready), str(exe1_ready)),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=3, lean_workers=3, memory_budget_gib=16, root=self.root,
            github_actions=False, out=out, err=err,
        )
        self.assertEqual(code, 0, err.getvalue())
        active: set[str] = set()
        saw_exe_and_other = False
        for line in log.read_text(encoding="utf-8").splitlines():
            action, name = line.split(" ", 1)
            if action == "start":
                active.add(name)
                self.assertFalse({"exe-1", "exe-2"}.issubset(active))
                if "other" in active and ("exe-1" in active or "exe-2" in active):
                    saw_exe_and_other = True
            else:
                active.remove(name)
        self.assertTrue(saw_exe_and_other)

    def test_spawn_oserror_returns_failed_result_without_aborting_siblings(self) -> None:
        missing_bin = str(self.root / "definitely-nonexistent-binary")
        checks = (
            (
                runner.Check("broken-cmd", (), runner.ALL_EVENTS, est_seconds=20),
                (missing_bin, "--flag"),
            ),
            (
                runner.Check("healthy-cmd", (), runner.ALL_EVENTS, est_seconds=10),
                self._py("print('sibling-ok')"),
            ),
        )
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_checks(
            checks, workers=2, memory_budget_gib=4, root=self.root,
            github_actions=True, out=out, err=err,
        )
        self.assertEqual(code, 1)
        self.assertIn("sibling-ok", out.getvalue())
        self.assertIn("1 ok, 1 failed.", out.getvalue())
        self.assertIn("exit 127", err.getvalue())
        self.assertIn("failed to launch", err.getvalue())

    def test_keyboard_interrupt_terminates_active_children_before_shutdown(self) -> None:
        pid_file = self.root / "child.pid"
        sleeper = (
            "import os, pathlib, sys, time\n"
            "tmp = pathlib.Path(sys.argv[1]).with_suffix('.tmp')\n"
            "tmp.write_text(str(os.getpid()))\n"
            "tmp.replace(sys.argv[1])\n"
            "time.sleep(30)\n"
        )
        checks = (
            (
                runner.Check("slow", (), runner.ALL_EVENTS, est_seconds=30),
                (sys.executable, "-c", sleeper, str(pid_file)),
            ),
        )

        def interrupt_once_started(futures, **_kwargs):
            deadline = time.monotonic() + 5.0
            while not pid_file.exists():
                if time.monotonic() > deadline:
                    raise TimeoutError("child process never wrote pid file")
                time.sleep(0.01)
            raise KeyboardInterrupt("simulated interrupt")

        out, err = io.StringIO(), io.StringIO()
        started = time.monotonic()
        with patch.object(runner, "wait", side_effect=interrupt_once_started):
            with self.assertRaises(KeyboardInterrupt):
                runner.run_checks(
                    checks, workers=1, memory_budget_gib=4, root=self.root,
                    github_actions=False, out=out, err=err,
                )
        elapsed = time.monotonic() - started
        self.assertLess(elapsed, 5.0)
        child_pid = int(pid_file.read_text(encoding="utf-8").strip())
        with self.assertRaises(ProcessLookupError):
            os.kill(child_pid, 0)

    @unittest.skipUnless(os.name == "posix", "needs POSIX process groups")
    def test_exiting_group_can_deny_a_probe_before_disappearing(self) -> None:
        proc = Mock(pid=123)
        proc.poll.side_effect = [None, -signal.SIGTERM]
        responses = [None, PermissionError(), ProcessLookupError()]
        with patch.object(os, "killpg", side_effect=responses) as kill:
            runner._terminate_process_group(proc)
        self.assertEqual(kill.call_args_list, [call(123, signal.SIGTERM), call(123, 0), call(123, 0)])

    @unittest.skipUnless(os.name == "posix", "needs POSIX process groups")
    def test_denied_probe_does_not_mask_signal_errors_or_extend_grace(self) -> None:
        denied = PermissionError("cannot kill group")
        with patch.object(time, "monotonic", side_effect=[0, 1, 2]), \
             patch.object(os, "killpg", side_effect=[None, PermissionError(), denied]) as kill:
            with self.assertRaisesRegex(PermissionError, "cannot kill group"):
                runner._terminate_process_group(Mock(pid=123))
        self.assertEqual(kill.call_args_list,
                         [call(123, signal.SIGTERM), call(123, 0), call(123, signal.SIGKILL)])

    @unittest.skipUnless(os.name == "posix", "needs POSIX process groups")
    def test_cleanup_closes_pipe_held_by_grandchild_after_leader_exits(self) -> None:
        child = (
            "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); "
            "print('ready', flush=True); time.sleep(10)"
        )
        launcher = "import subprocess, sys; subprocess.Popen([sys.executable, '-c', sys.argv[1]])"
        with subprocess.Popen([sys.executable, "-c", launcher, child], start_new_session=True,
                              stdout=subprocess.PIPE, text=True) as proc:
            try:
                self.assertEqual(proc.wait(timeout=5), 0)
                self.assertEqual(proc.stdout.readline(), "ready\n")
                runner._terminate_process_group(proc)
                # communicate waits for EOF even though the launcher has already exited.
                proc.communicate(timeout=1)
            finally:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    def test_shared_producer_feeds_dependents_and_propagates_failure(self) -> None:
        checks = (
            (runner.Check("consumer-a", (), runner.ALL_EVENTS), ()),
            (runner.Check("consumer-b", (), runner.ALL_EVENTS), ()),
            (runner.Check("independent", (), runner.ALL_EVENTS), ()),
        )

        def plan_ok(_selected, *, root, tmp_dir, use_shared_scans):
            shared = tmp_dir / "export.json"
            return [
                runner._Task(
                    task_id=runner.RESULTS_EXPORT_KEY,
                    name="[shared] ExportResults",
                    command=self._py('print(\'{"ok": true}\')'),
                    memory_weight_gib=1,
                    est_seconds=5,
                    lean_heavy=True,
                    is_producer=True,
                    write_stdout_to=shared,
                ),
                runner._Task(
                    task_id="check:0",
                    name="consumer-a",
                    command=self._py(
                        f"import json, pathlib; assert json.loads(pathlib.Path({str(shared)!r}).read_text())['ok']; print('a-read')"
                    ),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=0,
                    deps=frozenset({runner.RESULTS_EXPORT_KEY}),
                ),
                runner._Task(
                    task_id="check:1",
                    name="consumer-b",
                    command=self._py(
                        f"import json, pathlib; assert json.loads(pathlib.Path({str(shared)!r}).read_text())['ok']; print('b-read')"
                    ),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=1,
                    deps=frozenset({runner.RESULTS_EXPORT_KEY}),
                ),
                runner._Task(
                    task_id="check:2",
                    name="independent",
                    command=self._py("print('indep-ok')"),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=2,
                ),
            ]

        out, err = io.StringIO(), io.StringIO()
        with patch.object(runner, "_plan_tasks", side_effect=plan_ok):
            code = runner.run_checks(
                checks, workers=3, lean_workers=2, memory_budget_gib=8,
                root=self.root, github_actions=False, out=out, err=err,
            )
        self.assertEqual(code, 0, err.getvalue())
        self.assertIn("[shared] ExportResults", out.getvalue())
        self.assertIn("a-read", out.getvalue())
        self.assertIn("b-read", out.getvalue())
        self.assertIn("indep-ok", out.getvalue())
        self.assertIn("1 shared scan(s)", out.getvalue())
        self.assertIn("3 ok, 0 failed.", out.getvalue())

        # When the shared producer fails, dependents fail cleanly while independent checks run.
        def plan_fail(_selected, *, root, tmp_dir, use_shared_scans):
            return [
                runner._Task(
                    task_id=runner.SECURITY_BUNDLE_KEY,
                    name="[shared] SecurityPremises --bundle",
                    command=self._py("import sys; print('bundle-boom', file=sys.stderr); sys.exit(3)"),
                    memory_weight_gib=1,
                    est_seconds=5,
                    lean_heavy=True,
                    is_producer=True,
                ),
                runner._Task(
                    task_id="check:0",
                    name="consumer-a",
                    command=self._py("raise AssertionError('must not run')"),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=0,
                    deps=frozenset({runner.SECURITY_BUNDLE_KEY}),
                ),
                runner._Task(
                    task_id="check:1",
                    name="consumer-b",
                    command=self._py("raise AssertionError('must not run')"),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=1,
                    deps=frozenset({runner.SECURITY_BUNDLE_KEY}),
                ),
                runner._Task(
                    task_id="check:2",
                    name="independent",
                    command=self._py("print('indep-ran')"),
                    memory_weight_gib=1,
                    est_seconds=1,
                    lean_heavy=False,
                    check_index=2,
                ),
            ]

        out2, err2 = io.StringIO(), io.StringIO()
        with patch.object(runner, "_plan_tasks", side_effect=plan_fail):
            code2 = runner.run_checks(
                checks, workers=3, lean_workers=2, memory_budget_gib=8,
                root=self.root, github_actions=True, out=out2, err=err2,
            )
        self.assertEqual(code2, 1)
        self.assertIn("indep-ran", out2.getvalue())
        self.assertIn("1 ok, 2 failed.", out2.getvalue())
        self.assertIn("::error title=[shared] SecurityPremises --bundle failed::", out2.getvalue())
        self.assertIn("bundle-boom", err2.getvalue())
        self.assertIn("skipped because shared producer [shared] SecurityPremises --bundle failed",
                      err2.getvalue())


if __name__ == "__main__":
    unittest.main()
