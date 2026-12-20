"""Quick-plan safety and command dispatch, with a real broken importing-client fixture."""

from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quick_check as quick  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
# The audit of affected files restored from the artifact cache, run after the build (#4523).
RESTORES = [sys.executable, "-B", "scripts/check_cache_restores.py", "--progress"]


class QuickCheckTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git("init", "-q")
        # Detached Git maintenance can still be writing .git/objects at teardown (#15740).
        self.git("config", "maintenance.auto", "false")
        self.git("config", "gc.auto", "0")
        self.git("config", "user.name", "Quick fixture")
        self.git("config", "user.email", "quick@example.invalid")
        self.write(".gitignore", ".lake/\n")
        self.write("lakefile.toml", 'name = "quickfixture"\n[[lean_lib]]\nname = "Demo"\n'
                   '[[lean_lib]]\nname = "DemoTests"\n')
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\n")
        self.write("Demo/Base.lean", "def value : Nat := 1\n")
        self.write("Demo/Middle.lean", "import Demo.Base\ndef middle := value\n")
        self.write("DemoTests.lean", "import DemoTests.Client\nimport DemoTests.AllClient\n")
        self.write("DemoTests/Client.lean", "import Demo.Middle\nexample : Nat := middle\n")
        self.write("DemoTests/AllClient.lean", "import Demo\nexample : Nat := value\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, *args):
        # Ignore the user's Git configuration: `tag.gpgsign`, for one, makes `git tag` open an
        # editor for a message.
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        return subprocess.check_output(["git", *args], cwd=self.root, env=env, text=True).strip()

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    @staticmethod
    def simple_headers(root, paths):
        # Deliberately only for graph fixtures; production and parser tests use Lean's parser.
        return {p: re.findall(r"^import ([\w.]+)", (root / p).read_text(), re.M) for p in paths}

    def plan(self, base="origin/main"):
        return quick.make_plan(self.root, base, parser=self.simple_headers)

    def test_transitive_clients_and_clients_importing_aggregate(self):
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        self.assertEqual(plan.targets,
                         ["Demo.Base", "Demo.Middle", "DemoTests.AllClient", "DemoTests.Client"])
        self.assertEqual(plan.restore_files,
                         ["Demo/Base.lean", "Demo/Middle.lean", "DemoTests/AllClient.lean",
                          "DemoTests/Client.lean"])
        self.assertEqual(plan.restore_built, ["Demo.lean"])

    def test_focused_defers_only_unedited_global_test_leaves(self):
        with (self.root / "lakefile.toml").open("a") as stream:
            stream.write('[[lean_lib]]\nname = "CslibFrontierTests"\nroots = []\nglobs = ["CslibFrontierTests.+"]\n')
        self.write("CslibFrontierTests/Axioms.lean", "import Demo\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value := 2\n")
        def focused():
            return quick.make_plan(self.root, parser=self.simple_headers, focused=True)

        plan = focused()
        self.assertEqual(plan.deferred, ["CslibFrontierTests.Axioms"])
        self.assertEqual(set(self.plan().targets) - set(plan.targets), set(plan.deferred))
        self.assertIn("DemoTests.AllClient", plan.targets)
        self.assertNotIn("CslibFrontierTests/Axioms.lean", plan.restore_files)
        self.write("CslibFrontierTests/Axioms.lean", "import Demo\n-- changed\n")
        self.assertEqual(focused().deferred, [])
        self.assertIn("CslibFrontierTests.Axioms", focused().targets)
        self.write("CslibFrontierTests/Axioms.lean", "import Demo\n")
        self.write("CslibFrontierTests/Client.lean", "import CslibFrontierTests.Axioms\n")
        self.assertEqual(focused().deferred, [])
        self.assertIn("CslibFrontierTests.Axioms", focused().targets)

    def test_mixed_prose_and_new_bibliography_entries_keep_lean_clients(self):
        self.write("references.bib", "@book{Existing,\n}\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value := 2\n")
        self.write("results/topic.md", "Source mapping.\n")
        self.write("manual/workflows/operation.md", "Procedure.\n")
        self.write("roadmap/topic.md", "Topics.\n")
        self.write("CslibFrontier/Crypto/AGENTS.md", "# Crypto instructions\n")
        self.write("references.bib", "@book{Added,\n}\n@book{Existing,\n}\n")
        plan = self.plan()
        self.assertIn("DemoTests.Client", plan.targets)
        self.assertTrue(any("--config-only" in command for _, command in plan.checks))
        self.assertTrue(any("--check-metadata" in command for _, command in plan.checks))
        self.write("references.bib", "@book{Removed,\n}\n")
        with self.assertRaisesRegex(quick.FullCheck, "existing bibliography"):
            self.plan()
        self.write("references.bib", "@book{Existing,\n}\n")
        self.write("bib/crypto.bib", "@article{ShardAdded,\n}\n")
        shard_plan = self.plan()
        self.assertTrue(any("--config-only" in command for _, command in shard_plan.checks))
        self.assertTrue(any("--check-metadata" in command for _, command in shard_plan.checks))
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value := 3\n")
        self.write("bib/crypto.bib", "@article{ShardEdited,\n}\n")
        with self.assertRaisesRegex(quick.FullCheck, "existing bibliography"):
            self.plan()
        self.write("bib/crypto.bib", "@article{ShardAdded,\n}\n")
        (self.root / "results/link.md").symlink_to(self.root / "Demo/Base.lean")
        with self.assertRaisesRegex(quick.FullCheck, "symlinked"):
            self.plan()
        (self.root / "results/link.md").unlink()
        self.write("manual/programs-crypto-and-probability/assumptions.md", "Inventory\n")
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change"):
            self.plan()

    def test_subtree_agents_only_triggers_metadata_and_keeps_lean_clients(self):
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        control = self.plan()
        self.assertFalse(any("--check-metadata" in command for _, command in control.checks))
        self.write("policy/AGENTS.md", "# Stray non-library AGENTS file\n")
        stray_plan = self.plan()
        self.assertFalse(any("--check-metadata" in command for _, command in stray_plan.checks))
        self.write("CslibFrontier/Crypto/AGENTS.md", "# Crypto instructions\n")
        plan = self.plan()
        self.assertIn("DemoTests.Client", plan.targets)
        self.assertTrue(any("--check-metadata" in command for _, command in plan.checks))

    def test_root_agents_only_triggers_metadata(self):
        self.write("AGENTS.md", "# Repository instructions\n")
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change"):
            self.plan()
        lint_plan = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(lint_plan.targets, [])
        self.assertTrue(any("--check-metadata" in command for _, command in lint_plan.checks))
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        self.assertIn("DemoTests.Client", plan.targets)
        self.assertTrue(any("--check-metadata" in command for _, command in plan.checks))

    def test_unused_aggregate_is_not_audited_or_built(self):
        (self.root / "DemoTests/AllClient.lean").unlink()
        self.write("DemoTests.lean", "import DemoTests.Client\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.write(".lake/build/lib/lean/Demo.trace", '{"synthetic": true}')
        self.assertEqual(self.plan().restore_built, [])

    def record_command(self, command, plan):
        """Read the audit's temporary manifest while it exists, then normalize its random path."""
        if command[:4] == RESTORES:
            self.assertEqual(command[4], "--files-from")
            self.assertEqual(json.loads(Path(command[5]).read_text()), plan.restore_files)
            self.assertEqual(command[6:], [part for path in plan.restore_built
                                          for part in ("--built-under", path)])
            return RESTORES
        return command

    def use_glob_test_library(self, globs='["DemoTests.+"]'):
        """Switch the fixture's test library to the repository's glob layout: no aggregator."""
        self.write("lakefile.toml", 'name = "quickfixture"\n[[lean_lib]]\nname = "Demo"\n'
                   f'[[lean_lib]]\nname = "DemoTests"\nroots = []\nglobs = {globs}\n')
        (self.root / "DemoTests.lean").unlink()
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_glob_test_library_plans_affected_tests(self):
        self.use_glob_test_library()
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertEqual(self.plan().targets,
                         ["Demo.Base", "Demo.Middle", "DemoTests.AllClient", "DemoTests.Client"])

    def test_other_glob_layouts_fall_back(self):
        self.use_glob_test_library('["DemoTests.*"]')
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def test_glob_library_with_aggregator_falls_back(self):
        self.use_glob_test_library()
        self.write("DemoTests.lean", "import DemoTests.Client\n")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def test_nondefault_domain_slice_libraries_preserve_quick_plan(self):
        self.write("Demo/Sub/Leaf.lean", "import Demo.Base\ndef leaf := value\n")
        self.write("Demo/Umbrella.lean", "import Demo.Base\n")
        self.write("Demo/Umbrella/Part.lean", "import Demo.Umbrella\n")
        self.write("Demo.lean",
                   "import Demo.Base\nimport Demo.Middle\nimport Demo.Sub.Leaf\n"
                   "import Demo.Umbrella\nimport Demo.Umbrella.Part\n")
        self.write("lakefile.toml",
                   'name = "quickfixture"\n'
                   'defaultTargets = ["Demo"]\n'
                   '[[lean_lib]]\nname = "Demo"\n'
                   '[[lean_lib]]\nname = "DemoTests"\n'
                   '[[lean_lib]]\nname = "DemoSlice"\nroots = []\n'
                   'globs = ["Demo.Sub.+", "Demo.Umbrella.*"]\n')
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Sub/Leaf.lean", "import Demo.Base\ndef leaf := value + 1\n")
        plan = self.plan()
        self.assertEqual(plan.targets, ["Demo.Sub.Leaf", "DemoTests.AllClient"])

    def test_unsafe_slice_library_variants_fall_back(self):
        self.write("Demo/Sub/Leaf.lean", "import Demo.Base\n")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\nimport Demo.Sub.Leaf\n")
        base_libs = '[[lean_lib]]\nname = "Demo"\n[[lean_lib]]\nname = "DemoTests"\n'
        cases = [
            ("in defaultTargets",
             'defaultTargets = ["Demo", "DemoSlice"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n'),
            ("missing defaultTargets",
             base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n'),
            ("declared before covering root",
             'defaultTargets = ["Demo"]\n'
             '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n' + base_libs),
            ("custom leanOptions",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n'
             'leanOptions = {autoImplicit = true}\n'),
            ("allowNonModules override",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n'
             'allowNonModules = true\n'),
            ("nondefault covering root",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["DemoTests.+"]\n'),
            ("star glob without umbrella file",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.*"]\n'),
            ("missing slice subdirectory",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Missing.+"]\n'),
            # Lake rebuilds a library needing an input file by its own modules, which a slice
            # does not have under its name (`library_inputs`).
            ("slice needing an input file",
             'defaultTargets = ["Demo"]\n' + base_libs
             + '[[lean_lib]]\nname = "DemoSlice"\nroots = []\nglobs = ["Demo.Sub.+"]\n'
             'needs = ["@/fixture"]\n'
             '[[input_file]]\nname = "fixture"\npath = "DemoTests/Data/f.txt"\ntext = true\n'),
        ]
        self.write("DemoTests/Data/f.txt", "first\n")
        for label, body in cases:
            with self.subTest(label=label):
                self.write("lakefile.toml", 'name = "quickfixture"\n' + body)
                with self.assertRaises(quick.FullCheck):
                    quick.source_modules(self.root)

    def test_test_helper_and_diamond(self):
        self.write("DemoTests/Helper.lean", "import Demo.Middle\n")
        self.write("DemoTests/Client.lean", "import Demo.Base\nimport DemoTests.Helper\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertEqual(self.plan().targets.count("DemoTests.Client"), 1)
        self.assertIn("DemoTests.Helper", self.plan().targets)

    def test_all_git_change_layers(self):
        self.write("Demo/Committed.lean", "def committed := 1\n")
        self.commit()
        self.write("Demo/Staged.lean", "def staged := 1\n")
        self.git("add", "Demo/Staged.lean")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.write("Demo/Untracked.lean", "def untracked := 1\n")
        selected = set(self.plan().targets)
        self.assertTrue({"Demo.Committed", "Demo.Staged", "Demo.Base", "Demo.Untracked"} <= selected)

    def test_relocated_source_directory(self):
        with (self.root / "lakefile.toml").open("a") as f:
            f.write('[[lean_lib]]\nname = "Relocated"\nsrcDir = "relocated"\n')
        self.write("relocated/Relocated.lean", "import Relocated.Topic\n")
        self.write("relocated/Relocated/Topic.lean", "import Demo.Base\n")
        self.write("DemoTests/Client.lean", "import Relocated\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertIn("Relocated.Topic", self.plan().targets)
        self.assertIn("DemoTests.Client", self.plan().targets)

    def test_explicit_base_uses_merge_base(self):
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.commit()
        self.assertEqual(self.plan("origin/main").base, self.git("rev-parse", "origin/main"))

    def test_clean_checkout_is_valid_empty_plan(self):
        self.assertEqual(self.plan().targets, [])

    def test_missing_base_is_not_empty_success(self):
        with self.assertRaises(quick.FullCheck):
            self.plan("missing-reference")

    def test_ambiguous_base_falls_back(self):
        self.git("branch", "shared-name")
        self.git("tag", "shared-name")
        with self.assertRaises(quick.FullCheck):
            self.plan("shared-name")

    def test_unmerged_entries_fall_back(self):
        original = quick.git
        with patch.object(quick, "git", side_effect=lambda r, *a: "unmerged" if a[0] == "ls-files"
                          else original(r, *a)):
            with self.assertRaises(quick.FullCheck):
                self.plan()

    def test_nonlean_pin_config_and_aggregate_changes_fall_back(self):
        for path in ["README.md", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "Demo.lean"]:
            with self.subTest(path=path):
                old = (self.root / path).read_text() if (self.root / path).exists() else None
                self.write(path, (old or "") + "\n-- changed\n")
                with self.assertRaises(quick.FullCheck):
                    self.plan()
                if old is None:
                    (self.root / path).unlink()
                else:
                    self.write(path, old)

    def test_aggregate_importing_only_added_modules_keeps_the_quick_plan(self):
        self.write("Demo/Added.lean", "import Demo.Base\ndef added := value\n")
        # The aggregate's own importing client is built; the aggregate is audited, not targeted.
        for text in ("import Demo.Added\nimport Demo.Base\nimport Demo.Middle\n",
                     # What `lake exe mk_all` writes, as in `CslibFrontier.lean`.
                     "import Demo.Base\nimport Demo.Middle\npublic import Demo.Added\n"):
            with self.subTest(text=text):
                self.write("Demo.lean", text)
                plan = self.plan()
                self.assertEqual(plan.targets, ["Demo.Added", "DemoTests.AllClient"])
                self.assertEqual(plan.restore_built, ["Demo.lean"])

    def test_aggregate_edit_beyond_added_imports_falls_back(self):
        self.write("Demo/Added.lean", "def added := 1\n")
        cases = {
            # A module that exists at the base is not one this change adds.
            "an existing module": "import Demo.Base\nimport Demo.Middle\nimport Demo.Middle\n",
            "a removed import": "import Demo.Base\nimport Demo.Added\n",
            "a reordered import": "import Demo.Middle\nimport Demo.Base\nimport Demo.Added\n",
            "a trailing comment": "import Demo.Base\nimport Demo.Middle\nimport Demo.Added -- new\n",
            "other text": "import Demo.Base\nimport Demo.Middle\nimport Demo.Added\n-- note\n",
            "no added import": "import Demo.Base\nimport Demo.Middle\n\n",
        }
        for name, text in cases.items():
            with self.subTest(name):
                self.write("Demo.lean", text)
                with self.assertRaisesRegex(quick.FullCheck, "aggregate Demo changed beyond"):
                    self.plan()

    def test_encoding_baseline_change_runs_its_lint_instead_of_falling_back(self):
        baseline = "scripts/encoding_readability_baseline.json"
        self.write(baseline, "{}\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        base = self.git("rev-parse", "HEAD")
        lint = ("encoding readability ratchet",
                [sys.executable, "-B", "scripts/check_encoding_readability.py", "--base", base])
        self.write(baseline, '{"Demo/Base.lean": {}}\n')
        plan = self.plan()
        self.assertEqual((plan.targets, plan.checks), ([], [lint]))
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        self.assertEqual(plan.checks, [lint])
        self.assertIn("DemoTests.Client", plan.targets)
        # Code under `scripts/`, other data files and a deleted baseline still fall back.
        for path in ("scripts/check_encoding_readability.py", "scripts/tidy_surface_baseline.json"):
            with self.subTest(path=path):
                self.write(path, "changed\n")
                with self.assertRaisesRegex(quick.FullCheck, "non-Lean change"):
                    self.plan()
                (self.root / path).unlink()
        (self.root / baseline).unlink()
        with self.assertRaisesRegex(quick.FullCheck, "deleted"):
            self.plan()

    def test_projection_baseline_change_runs_its_ratchet_instead_of_falling_back(self):
        baseline = "scripts/projection_chains_baseline.json"
        self.write(baseline, '{"Demo/Base.lean": ["Base.f:.1.2"]}\n')
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        base = self.git("rev-parse", "HEAD")
        ratchet = ("projection chain ratchet",
                   [sys.executable, "-B", "scripts/frontier_lint.py", "projections", "--base", base])
        # A migration lowers the entry together with the Lean change that removes the chains.
        self.write(baseline, "{}\n")
        plan = self.plan()
        self.assertEqual((plan.targets, plan.checks, plan.post_build_checks), ([], [], [ratchet]))
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        self.assertEqual(plan.checks, [])
        self.assertEqual(plan.post_build_checks, [ratchet])
        self.assertIn("DemoTests.Client", plan.targets)
        (self.root / baseline).unlink()
        with self.assertRaisesRegex(quick.FullCheck, "deleted"):
            self.plan()

    def test_data_checks_run_before_the_build_and_stop_it_on_failure(self):
        plan = quick.Plan("base", ["Demo.Base"], [("lint", ["lint", "--base", "base"])])
        for lint_status, expected in ((0, [["lint", "--base", "base"],
                                           ["lake", "build", "--wfail", "--iofail", "Demo.Base"],
                                           RESTORES,
                                           ["lake", "exe", "mk_all", "--check"]]),
                                      (3, [["lint", "--base", "base"]])):
            with self.subTest(lint_status=lint_status):
                calls = []

                def run(root, command, label, **kwargs):
                    calls.append(self.record_command(command, plan))
                    return lint_status if command[0] == "lint" else 0

                with patch.object(quick, "make_plan", return_value=plan), \
                     patch.object(quick, "run_check", side_effect=run):
                    self.assertEqual(quick.main([], self.root), lint_status)
                self.assertEqual(calls, expected)

    def use_lint_driver(self, extra=""):
        """Configure runLinter for the default `Demo` and `Other` libraries; tests stay unlinted.

        `Demo.Side` is a second importer of `Demo.Base`, and `Other.Use` one in another package.
        """
        self.write("lakefile.toml", 'name = "quickfixture"\nlintDriver = "batteries/runLinter"\n'
                   'defaultTargets = ["Demo", "Other"]\n' + extra + '[[lean_lib]]\nname = "Demo"\n'
                   '[[lean_lib]]\nname = "DemoTests"\n[[lean_lib]]\nname = "Other"\n')
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\nimport Demo.Side\n")
        self.write("Demo/Side.lean", "import Demo.Base\ndef side := value\n")
        self.write("Other.lean", "import Other.Use\n")
        self.write("Other/Use.lean", "import Demo.Middle\ndef use := middle\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_lint_lists_affected_library_modules_and_lints_each_package_through_its_clients(self):
        self.use_lint_driver()
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        # `Demo.Base` is checked once, through one of its two importers in `Demo`. `Other.Use`
        # imports it too, but linting `Other.Use` covers only package `Other`.
        self.assertEqual(plan.lint, {"Demo.Middle": ["Demo.Base", "Demo.Middle"],
                                     "Demo.Side": ["Demo.Side"], "Other.Use": ["Other.Use"]})
        self.assertIn("DemoTests.Client", plan.targets)

    def test_lint_scope_without_driver_or_library_changes(self):
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertEqual(self.plan().lint, {})
        self.use_lint_driver()
        self.write("DemoTests/Client.lean", "import Demo.Middle\nexample : Nat := middle + 1\n")
        self.assertEqual(self.plan().lint, {})

    def test_other_lint_driver_or_changed_linter_falls_back(self):
        self.write("lakefile.toml", 'lintDriver = "other/driver"\n'
                   + (self.root / "lakefile.toml").read_text())
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        with self.assertRaisesRegex(quick.FullCheck, "lint driver"):
            self.plan()
        self.use_lint_driver()
        self.write("Demo/Base.lean", "@[env_linter] def value : Nat := 2\n")
        with self.assertRaisesRegex(quick.FullCheck, "linter"):
            self.plan()

    def test_lint_runs_one_process_per_target_after_the_build(self):
        lint = {"Demo.Middle": ["Demo.Base", "Demo.Middle"], "Demo.Side": ["Demo.Side"]}
        plan = quick.Plan("base", ["Demo.Base", "Demo.Middle", "Demo.Side"], [], lint)
        for lint_status in (0, 5):
            with self.subTest(lint_status=lint_status):
                calls, listings = [], []

                def run(root, command, label, **kwargs):
                    calls.append(self.record_command(command, plan))
                    if command[:2] == ["lake", "lint"]:
                        listing = Path(command[4].removeprefix("--only-modules="))
                        listings.append(listing)
                        self.assertEqual(listing.read_text().split(), lint[command[5]])
                        # The first target fails; the second still runs, reporting all failures.
                        return lint_status if len(listings) == 1 else 0
                    return 0

                with patch.object(quick, "make_plan", return_value=plan), \
                     patch.object(quick, "run_check", side_effect=run):
                    self.assertEqual(quick.main([], self.root), lint_status)
                expected = [["lake", "build", "--wfail", "--iofail", *plan.targets], RESTORES,
                            *(["lake", "lint", "--", "--no-build", f"--only-modules={listing}",
                               target] for listing, target in zip(listings, lint))]
                if not lint_status:
                    expected.append(["lake", "exe", "mk_all", "--check"])
                self.assertEqual(calls, expected)
                self.assertEqual(len(listings), 2)
                self.assertFalse(any(listing.exists() for listing in listings))

    def test_cache_restore_audit_follows_the_build_and_stops_on_failure(self):
        for targets, audit_status, expected in (
                (["Demo.Base"], 4, [["lake", "build", "--wfail", "--iofail", "Demo.Base"],
                                    RESTORES]),
                # Without Lean changes nothing was built, so there is nothing to audit.
                ([], 4, [["lake", "exe", "mk_all", "--check"]])):
            with self.subTest(targets=targets):
                calls = []
                plan = quick.Plan("base", targets, [], restore_files=["Demo/Base.lean"])

                def run(root, command, label, **kwargs):
                    command = self.record_command(command, plan)
                    if command == RESTORES:
                        self.assertEqual(kwargs, {"progress": True})
                    calls.append(command)
                    return audit_status if command == RESTORES else 0

                with patch.object(quick, "make_plan", return_value=plan), \
                     patch.object(quick, "run_check", side_effect=run):
                    self.assertEqual(quick.main([], self.root), audit_status if targets else 0)
                self.assertEqual(calls, expected)

    def test_deleted_or_renamed_module_falls_back(self):
        (self.root / "Demo/Base.lean").rename(self.root / "Demo/Renamed.lean")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def test_unknown_library_options_fall_back(self):
        with (self.root / "lakefile.toml").open("a") as f:
            f.write('roots = ["Other"]\n')
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def need_input_file(self, library="DemoTests", needs='["@/fixture"]',
                        declaration='name = "fixture"\npath = "DemoTests/Data/f.txt"\ntext = true\n'):
        # A file read with `include_str`, which Lake tracks only through `needs` (#9371).
        self.write("DemoTests/Data/f.txt", "first\n")
        config = (self.root / "lakefile.toml").read_text()
        header = f'[[lean_lib]]\nname = "{library}"\n'
        self.assertIn(header, config)
        self.write("lakefile.toml", config.replace(header, f"{header}needs = {needs}\n")
                   + f"[[input_file]]\n{declaration}")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_library_needing_declared_input_files_stays_in_quick_scope(self):
        self.need_input_file()
        self.assertEqual(quick.library_inputs(self.root), {"DemoTests": ["DemoTests/Data/f.txt"]})
        self.assertIn("DemoTests.Client", quick.source_modules(self.root)[0])
        self.assertEqual(self.plan().targets, [])
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertEqual(self.plan().targets,
                         ["Demo.Base", "Demo.Middle", "DemoTests.AllClient", "DemoTests.Client"])

    def test_changed_input_file_rebuilds_every_module_of_the_library_needing_it(self):
        # Lake rebuilds each module of a library when a file it needs changes, and then their
        # importing clients; the input file itself is not a source for the hygiene checks.
        for library, targets in (
                ("DemoTests", ["DemoTests.AllClient", "DemoTests.Client"]),
                ("Demo", ["Demo.Base", "Demo.Middle", "DemoTests.AllClient", "DemoTests.Client"])):
            with self.subTest(library=library):
                self.setUp()
                self.need_input_file(library)
                self.write("DemoTests/Data/f.txt", "second\n")
                with patch.object(quick, "HYGIENE_ROOTS", ("Demo/", "DemoTests/")):
                    plan = self.plan()
                self.assertEqual(plan.targets, targets)
                self.assertEqual(plan.checks, [])
                self.assertIn("DemoTests/Client.lean", plan.restore_files)
                focused = quick.make_plan(self.root, parser=self.simple_headers, focused=True)
                self.assertEqual(focused.targets, targets)

    def test_needs_other_than_declared_input_files_fall_back(self):
        fixture = 'name = "fixture"\npath = "DemoTests/Data/f.txt"\n'
        for needs, declaration in (
                ('["fixture"]', fixture),
                ('["@/other"]', fixture),
                ('["@/fixture", "Demo:olean"]', fixture),
                ('["@/demo"]', 'name = "fixture"\npath = "DemoTests/Data/f.txt"\n'
                               '[[lean_exe]]\nname = "demo"\nroot = "Demo.Base"\n'),
                ('["@/fixture"]', 'name = "fixture"\npath = "DemoTests/Data/f.txt"\n'
                                  'text = true\nsomething = 1\n'),
                ('["@/fixture"]', 'name = "fixture"\npath = "./DemoTests/Data/f.txt"\n'),
                ('["@/fixture"]', 'name = "fixture"\npath = "DemoTests/../DemoTests/Data/f.txt"\n'),
                ('["@/fixture"]', 'name = "fixture"\npath = "DemoTests/Data/missing.txt"\n'),
                # A Lean module declared as an input file would leave the module selection.
                ('["@/fixture"]', 'name = "fixture"\npath = "Demo/Base.lean"\n'),
                ('[]', fixture)):
            with self.subTest(needs=needs, declaration=declaration):
                self.setUp()
                self.need_input_file(needs=needs, declaration=declaration)
                with self.assertRaises(quick.FullCheck):
                    quick.source_modules(self.root)
                with self.assertRaises(quick.FullCheck):
                    self.plan()

    def test_unneeded_ignored_or_symlinked_input_files_fall_back(self):
        self.need_input_file()
        # An input file no library needs is an ordinary non-Lean change.
        self.write("DemoTests/Data/g.txt", "unneeded\n")
        with (self.root / "lakefile.toml").open("a") as f:
            f.write('[[input_file]]\nname = "unneeded"\npath = "DemoTests/Data/g.txt"\n')
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("DemoTests/Data/g.txt", "changed\n")
        with self.assertRaises(quick.FullCheck):
            self.plan()
        self.git("checkout", "--", "DemoTests/Data/g.txt")
        # A needed file Git ignores has no change record.
        self.write(".gitignore", ".lake/\nDemoTests/Data/f.txt\n")
        self.git("rm", "-q", "--cached", "DemoTests/Data/f.txt")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        with self.assertRaises(quick.FullCheck):
            self.plan()
        # A symlinked needed file falls back before any plan is made.
        self.write(".gitignore", ".lake/\n")
        (self.root / "DemoTests/Data/f.txt").unlink()
        self.write("DemoTests/Data/real.txt", "real\n")
        (self.root / "DemoTests/Data/f.txt").symlink_to("real.txt")
        with self.assertRaises(quick.FullCheck):
            quick.source_modules(self.root)

    def test_missing_local_import_falls_back(self):
        self.write("Demo/Middle.lean", "import Demo.Missing\n")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def add_executable(self, imports, name="demoTool"):
        with (self.root / "lakefile.toml").open("a") as config:
            config.write(f'[[lean_exe]]\nname = "{name}"\nroot = "Tool"\nsrcDir = "tools"\n')
        self.write("tools/Tool.lean", imports + "\ndef main : IO Unit := pure ()\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_executable_importing_changed_library_is_built_explicitly(self):
        self.add_executable("import Demo.Base")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        self.assertIn("@/demoTool", self.plan().targets)

    def test_executable_importing_unrelated_library_module_is_omitted_and_keeps_focused_deferral(self):
        with (self.root / "lakefile.toml").open("a") as stream:
            stream.write('[[lean_lib]]\nname = "CslibFrontierTests"\nroots = []\nglobs = ["CslibFrontierTests.+"]\n')
        self.write("Demo/Unchanged.lean", "import Init\ndef stable : Nat := 7\n")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\nimport Demo.Unchanged\n")
        self.write("CslibFrontierTests/Axioms.lean", "import Demo\n")
        self.add_executable("import Demo.Unchanged")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        plan = self.plan()
        self.assertNotIn("@/demoTool", plan.targets)
        self.assertNotIn("tools/Tool.lean", plan.restore_files)
        focused = quick.make_plan(self.root, parser=self.simple_headers, focused=True)
        self.assertNotIn("@/demoTool", focused.targets)
        self.assertEqual(focused.deferred, ["CslibFrontierTests.Axioms"])
        self.assertNotIn("CslibFrontierTests.Axioms", focused.targets)
        # Even when an executable with only indexed library imports is itself affected,
        # unedited global test leaves not imported by the executable remain deferred.
        self.write("Demo/Unchanged.lean", "import Init\ndef stable : Nat := 8\n")
        focused_with_exe = quick.make_plan(self.root, parser=self.simple_headers, focused=True)
        self.assertIn("@/demoTool", focused_with_exe.targets)
        self.assertEqual(focused_with_exe.deferred, ["CslibFrontierTests.Axioms"])

    def test_executable_local_helper_cannot_hide_an_importing_client(self):
        self.write("tools/Helper.lean", "import Demo.Base\ndef result : Nat := value\n")
        self.add_executable("import Helper")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        plan = self.plan()
        self.assertIn("@/demoTool", plan.targets)
        self.assertIn("tools/Tool.lean", plan.restore_files)
        self.assertEqual(plan.restore_built, ["Demo.lean", "DemoTests.lean", "tools"])

    def test_hyphenated_executable_name_is_built_explicitly(self):
        self.add_executable("import Demo.Base", "demo-tool")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        self.assertIn("@/demo-tool", self.plan().targets)

    def test_shared_executable_root_uses_normalized_source_identity(self):
        (self.root / "tools").mkdir()
        with (self.root / "lakefile.toml").open("a") as config:
            config.write('[[lean_exe]]\nname = "demoTool"\nroot = "Demo.Base"\n'
                         'srcDir = "tools/.."\n')
        self.write("Demo/Base.lean", "import Init\ndef value : Nat := 1\n"
                   "def main : IO Unit := pure ()\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "import Init\ndef value : Nat := 2\n"
                   "def main : IO Unit := pure ()\n")
        self.assertIn("@/demoTool", self.plan().targets)

    def test_dependency_only_executables_preserve_quick_plan(self):
        self.add_executable("import Lean\nimport Mathlib.Lean.CoreM")
        self.write("Demo/Base.lean", "def value : Nat := 2\n")
        self.assertEqual(self.plan().targets,
                         ["Demo.Base", "Demo.Middle", "DemoTests.AllClient", "DemoTests.Client"])

    def test_clean_checkout_with_local_executable_still_has_empty_plan(self):
        self.add_executable("import Demo.Base")
        self.assertEqual(self.plan().targets, [])

    def test_ignored_source_falls_back(self):
        self.write(".gitignore", ".lake/\nDemo/Hidden.lean\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Hidden.lean", "def hidden := 1\n")
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def test_source_symlink_cannot_escape_checkout(self):
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        target = Path(outside.name) / "outside.lean"
        target.write_text("def outside := 1\n")
        (self.root / "Demo/Linked.lean").symlink_to(target)
        with self.assertRaises(quick.FullCheck):
            self.plan()

    def test_parser_failure_falls_back(self):
        with self.assertRaises(quick.FullCheck):
            quick.make_plan(self.root, parser=lambda *_: (_ for _ in ()).throw(quick.FullCheck("bad header")))

    def test_tracked_nested_directory_symlink_falls_back(self):
        self.write("Outside/Client.lean", "import Demo.Base\nexample : Nat := value\n")
        (self.root / "Demo/Linked").symlink_to("../Outside", target_is_directory=True)
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        with self.assertRaisesRegex(quick.FullCheck, "symlinked source"):
            self.plan()

    def test_library_root_directory_symlink_falls_back(self):
        (self.root / "Demo").rename(self.root / "ActualDemo")
        (self.root / "Demo").symlink_to("ActualDemo", target_is_directory=True)
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        with self.assertRaisesRegex(quick.FullCheck, "symlinked source"):
            self.plan()

    def test_overlapping_source_module_identities_fall_back(self):
        with (self.root / "lakefile.toml").open("a") as f:
            f.write('[[lean_lib]]\nname = "Base"\nsrcDir = "Demo"\n')
        self.write("Demo/Base/Extra.lean", "def extra : Nat := 1\n")
        self.write("DemoTests/Client.lean", "import Demo.Base.Extra\nexample : Nat := extra\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base/Extra.lean", "def extra : Bool := true\n")
        with self.assertRaisesRegex(quick.FullCheck, "overlapping library source"):
            self.plan()

    def test_fallback_runs_full_check_with_the_same_base(self):
        with patch.object(quick, "make_plan", side_effect=quick.FullCheck("unsafe")), \
             patch.object(quick.subprocess, "run") as run:
            run.return_value.returncode = 7
            self.assertEqual(quick.main([], self.root), 7)
            self.assertEqual(run.call_args.args[0],
                             [str(self.root / "scripts/check.sh"), "--base", "origin/main"])
            self.assertEqual(quick.main(["--base", "example-base"], self.root), 7)
            self.assertEqual(run.call_args.args[0],
                             [str(self.root / "scripts/check.sh"), "--base", "example-base"])

    def test_no_full_fallback_reports_the_reason_without_running_the_full_check(self):
        with patch.object(quick, "make_plan", side_effect=quick.FullCheck("unsafe")), \
             patch.object(quick.subprocess, "run") as run, \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            for flag in ("--no-full-fallback", "--focused"):
                self.assertEqual(quick.main([flag], self.root), quick.NO_FALLBACK_STATUS)
        run.assert_not_called()
        self.assertIn("cannot plan this change: unsafe", out.getvalue())

    def test_changed_library_and_test_files_get_source_checks(self):
        base = self.git("rev-parse", "HEAD")
        hygiene = [sys.executable, "-B", "scripts/check_hygiene.py", "--check-simp", "--"]
        encoding = ("encoding readability ratchet",
                    [sys.executable, "-B", "scripts/check_encoding_readability.py", "--base", base])
        root_ns = ("root namespace ratchet",
                   [sys.executable, "-B", "scripts/check_root_namespaces.py", "--base", base])
        projection = ("projection chain ratchet",
                      [sys.executable, "-B", "scripts/frontier_lint.py", "projections", "--base", base])
        source_lints = ("changed-file source lints (doc-name lint skipped)",
                        [sys.executable, "-B", "scripts/check_changed_files.py", "--base", base,
                         "--source-only"])
        dead_code = ("dead code (changed files)",
                     [sys.executable, "-B", "scripts/frontier_lint.py", "dead-code", "--base", base])
        pre_labels = ["source hygiene (changed files)", source_lints[0],
                      "encoding readability ratchet", "root namespace ratchet"]
        post_labels = [dead_code[0], projection[0]]
        with patch.object(quick, "HYGIENE_ROOTS", ("Demo/", "DemoTests/")), \
             patch.object(quick, "RATCHET_ROOT", "Demo/"):
            self.write("DemoTests/Client.lean", "import Demo.Middle\nexample : Nat := middle + 0\n")
            plan = self.plan()
            self.assertEqual(plan.checks, [
                ("source hygiene (changed files)", [*hygiene, "DemoTests/Client.lean"]),
                source_lints])
            self.assertEqual(plan.post_build_checks, [dead_code])
            self.write("Demo/Base.lean", "def value : Nat := 2\n")
            plan = self.plan()
            self.assertEqual(plan.checks, [
                ("source hygiene (changed files)",
                 [*hygiene, "Demo/Base.lean", "DemoTests/Client.lean"]), source_lints,
                encoding, root_ns])
            self.assertEqual(plan.post_build_checks, [dead_code, projection])
            # A changed baseline already selects its ratchet; each ratchet runs once.
            for baseline in ("scripts/encoding_readability_baseline.json",
                             "scripts/projection_chains_baseline.json"):
                with self.subTest(baseline=baseline):
                    self.write(baseline, "{}\n")
                    p = self.plan()
                    self.assertEqual(sorted(label for label, _ in p.checks), sorted(pre_labels))
                    self.assertEqual(sorted(label for label, _ in p.post_build_checks), sorted(post_labels))
        # The aggregates sit outside both roots, as `CslibFrontier.lean` does.
        self.assertEqual(quick.HYGIENE_ROOTS,
                         ("CslibFrontier/", "CslibFrontierTests/"))

    def test_post_build_checks_run_after_build_and_lint_and_stop_on_failure(self):
        dead_cmd = [sys.executable, "-B", "scripts/frontier_lint.py", "dead-code", "--base", "base"]
        plan = quick.Plan("base", ["Demo.Base"], [], {}, post_build_checks=[("dead code", dead_cmd)])
        for dead_status, expected in (
            (0, [["lake", "build", "--wfail", "--iofail", "Demo.Base"], RESTORES,
                 dead_cmd, ["lake", "exe", "mk_all", "--check"]]),
            (1, [["lake", "build", "--wfail", "--iofail", "Demo.Base"], RESTORES, dead_cmd]),
        ):
            with self.subTest(dead_status=dead_status):
                calls = []

                def run(root, command, label, **kwargs):
                    calls.append(self.record_command(command, plan))
                    return dead_status if command == dead_cmd else 0

                with patch.object(quick, "make_plan", return_value=plan), \
                     patch.object(quick, "run_check", side_effect=run):
                    self.assertEqual(quick.main([], self.root), dead_status)
                self.assertEqual(calls, expected)

    def test_quick_failure_from_importing_client_is_not_dropped(self):
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        original = quick.make_plan
        calls = []

        def run(root, command, label, **kwargs):
            calls.append(command)
            return 1 if "DemoTests.Client" in command else 0

        with patch.object(quick, "make_plan", side_effect=lambda r, b, **kw: original(r, b, parser=self.simple_headers, **kw)), \
             patch.object(quick, "run_check", side_effect=run):
            self.assertEqual(quick.main([], self.root), 1)
        self.assertIn("DemoTests.Client", calls[0])
        self.assertEqual(calls[0][1:4], ["build", "--wfail", "--iofail"])

    def _enable_batteries_linter(self):
        self.write(
            "lakefile.toml",
            'name = "quickfixture"\ndefaultTargets = ["Demo"]\n'
            'lintDriver = "batteries/runLinter"\n'
            '[[lean_lib]]\nname = "Demo"\n[[lean_lib]]\nname = "DemoTests"\n',
        )
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_lint_only_runs_scoped_linter_on_affected_library_modules(self):
        self._enable_batteries_linter()
        self.write("Demo/Middle.lean", "import Demo.Base\ndef middle : Nat := value + 2\n")
        commands = []
        with patch.object(quick, "run_check",
                          side_effect=lambda _root, cmd, label, **_kw: (commands.append((label, cmd)), 0)[1]), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(len(commands), 1)
        self.assertEqual(commands[0][0], "lint Demo.Middle")
        self.assertIn("--no-build", commands[0][1])
        self.assertIn("1 affected library module(s)", out.getvalue())

    def test_lint_only_skips_prose_only_and_test_only_changes(self):
        self._enable_batteries_linter()
        real_run = subprocess.run
        lake_calls = []

        def fake_run(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                lake_calls.append(cmd)
                return subprocess.CompletedProcess(cmd, 0)
            return real_run(cmd, *args, **kwargs)

        self.write("ROADMAP.md", "updated docs\n")
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(self.root, "origin/main",
                                     parser=lambda *_: self.fail("should skip QuickImports on prose"))
        self.assertEqual(rc, 0)
        lint_mock.assert_not_called()
        self.assertEqual(lake_calls, [])

        self.write("DemoTests/Client.lean", "import Demo.Middle\nexample : Nat := middle + 1\n")
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        lint_mock.assert_not_called()
        self.assertEqual(lake_calls, [])

    def test_lint_only_falls_back_on_unsupported_changes_and_thresholds(self):
        self._enable_batteries_linter()
        real_run = subprocess.run
        lake_calls = []
        lake_rc = [0]

        def fake_run(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                lake_calls.append((list(cmd), kwargs.get("cwd")))
                return subprocess.CompletedProcess(cmd, lake_rc[0])
            return real_run(cmd, *args, **kwargs)

        self.write("Demo/Base.lean", "def value : Nat := 99\n")
        with patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            # Two affected library modules (Demo.Base, Demo.Middle) exceed max_modules=1.
            rc = quick.run_lint_only(self.root, "origin/main", max_modules=1,
                                     parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(lake_calls, [(["lake", "lint"], self.root)])
        self.assertIn("falls back to whole-library `lake lint`", out.getvalue())

        # With --no-full-fallback, returns exit code 3 without running `lake lint`.
        lake_calls.clear()
        with patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(self.root, "origin/main", max_modules=1,
                                     no_full_fallback=True, parser=self.simple_headers)
        self.assertEqual(rc, quick.NO_FALLBACK_STATUS)
        self.assertEqual(lake_calls, [])

        # Unsupported configuration/linter-input edits fall back to `lake lint` and propagate exit code.
        lake_rc[0] = 5
        self.write("lean-toolchain", "leanprover/lean4:v4.99.0\n")
        with patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 5)
        self.assertEqual(lake_calls, [(["lake", "lint"], self.root)])

    def test_lint_only_skips_workflow_and_script_only_changes(self):
        self._enable_batteries_linter()
        self.write(".github/workflows/old.yml", "name: Old\n")
        self.write("scripts/old_helper.py", "x = 1\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        real_run = subprocess.run
        lake_calls = []

        def fake_run(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                lake_calls.append(cmd)
                return subprocess.CompletedProcess(cmd, 0)
            return real_run(cmd, *args, **kwargs)

        cases = [
            ("workflow add/edit", lambda: self.write(".github/workflows/ci.yml", "name: CI\n")),
            ("script add/edit", lambda: self.write("scripts/ci/helper.py", "print(1)\n")),
            # `scripts/nolints-style.txt` is read only by `lake exe lint-style`, not `lake lint`.
            ("lint-style nolints", lambda: self.write("scripts/nolints-style.txt", "line\n")),
            ("workflow and script deletion", lambda: (
                (self.root / ".github/workflows/old.yml").unlink(),
                (self.root / "scripts/old_helper.py").unlink(),
            )),
        ]
        for label, mutate in cases:
            with self.subTest(label=label):
                self.git("reset", "--hard", "origin/main")
                self.git("clean", "-fd")
                lake_calls.clear()
                mutate()
                with patch.object(quick, "run_lint") as lint_mock, \
                     patch.object(quick.subprocess, "run", side_effect=fake_run), \
                     patch("sys.stdout", new_callable=io.StringIO) as out:
                    rc = quick.run_lint_only(
                        self.root, "origin/main",
                        parser=lambda *_: self.fail("should skip QuickImports on workflow/script-only diff"))
                self.assertEqual(rc, 0)
                lint_mock.assert_not_called()
                self.assertEqual(lake_calls, [])
                self.assertIn("no affected library modules to lint", out.getvalue())

    def test_lint_only_mixed_script_and_lean_change_lints_only_affected_modules(self):
        self._enable_batteries_linter()
        self.write(".github/workflows/ci.yml", "name: CI\n")
        self.write("scripts/helper.py", "print(1)\n")
        self.write("Demo/Middle.lean", "import Demo.Base\ndef middle : Nat := value + 2\n")
        commands = []
        with patch.object(quick, "run_check",
                          side_effect=lambda _root, cmd, label, **_kw: (commands.append((label, cmd)), 0)[1]), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(len(commands), 1)
        self.assertEqual(commands[0][0], "lint Demo.Middle")
        self.assertIn("--no-build", commands[0][1])
        self.assertIn("1 affected library module(s)", out.getvalue())

    def test_lint_only_keeps_fallback_for_config_lint_inputs_and_script_lean(self):
        self._enable_batteries_linter()
        real_run = subprocess.run
        lake_calls = []

        def fake_run(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                lake_calls.append(list(cmd))
                return subprocess.CompletedProcess(cmd, 0)
            return real_run(cmd, *args, **kwargs)

        # Adding `scripts/nolints.json` when none exists at base must fall back.
        self.write("scripts/nolints.json", "[]\n")
        with patch.object(quick.subprocess, "run", side_effect=fake_run), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(lake_calls, [["lake", "lint"]])
        self.assertIn("falls back to whole-library `lake lint`", out.getvalue())

        self.write("lake-manifest.json", "{}\n")
        self.write("lean-toolchain", "leanprover/lean4:v4.0.0\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        fallback_cases = [
            ("lakefile.toml leanOptions", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text() + "\n[leanOptions]\nautoImplicit = true\n")),
            ("lakefile.toml lintDriver", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text().replace(
                    'lintDriver = "batteries/runLinter"', 'lintDriver = "custom/lint"'))),
            ("lakefile.toml require", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text()
                + '\n[[require]]\nname = "cslib"\nrev = "abc"\n')),
            ("lakefile.toml default lib", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text().replace(
                    '[[lean_lib]]\nname = "Demo"\n',
                    '[[lean_lib]]\nname = "Demo"\nallowNonModules = true\n'))),
            ("lakefile.toml moreLeanArgs", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text() + 'moreLeanArgs = ["-Dpp.all=true"]\n')),
            ("lakefile.toml defaultTargets", lambda: self.write(
                "lakefile.toml",
                (self.root / "lakefile.toml").read_text().replace(
                    'defaultTargets = ["Demo"]', 'defaultTargets = ["Demo", "DemoTests"]'))),
            ("lakefile.toml invalid TOML", lambda: self.write("lakefile.toml", "not = [toml\n")),
            ("lakefile.toml symlink", lambda: (
                self.write("other.toml", (self.root / "lakefile.toml").read_text()),
                (self.root / "lakefile.toml").unlink(),
                (self.root / "lakefile.toml").symlink_to("other.toml"),
            )),
            ("lake-manifest.json", lambda: self.write("lake-manifest.json", '{"version": 1}\n')),
            ("lean-toolchain", lambda: self.write("lean-toolchain", "leanprover/lean4:v4.1.0\n")),
            ("scripts/nolints.json edit", lambda: self.write("scripts/nolints.json", '[["a", "b"]]\n')),
            ("scripts/nolints.json delete", lambda: (self.root / "scripts/nolints.json").unlink()),
            ("scripts/QuickImports.lean planner", lambda: self.write("scripts/QuickImports.lean", "def main : IO Unit := pure ()\n")),
            ("unlisted Lean directory", lambda: self.write("misc/Tool.lean", "def main : IO Unit := pure ()\n")),
            ("uppercase scripts Lean ext", lambda: self.write("scripts/Tool.LEAN", "def main : IO Unit := pure ()\n")),
            ("symlink under scripts", lambda: (self.root / "scripts/link.py").symlink_to(self.root / "Demo/Base.lean")),
            ("symlink scripts Lean source", lambda: (self.root / "scripts/Tool.lean").symlink_to(self.root / "Demo/Base.lean")),
            ("symlink under guide", lambda: self.root.joinpath("guide").mkdir(exist_ok=True) or (
                self.root / "guide/link.lean").symlink_to(self.root / "Demo/Base.lean")),
        ]
        for label, mutate in fallback_cases:
            with self.subTest(label=label):
                self.git("reset", "--hard", "origin/main")
                self.git("clean", "-fd")
                lake_calls.clear()
                mutate()
                with patch.object(quick.subprocess, "run", side_effect=fake_run), \
                     patch("sys.stdout", new_callable=io.StringIO) as out:
                    rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
                self.assertEqual(rc, 0)
                self.assertEqual(lake_calls, [["lake", "lint"]])
                self.assertIn("falls back to whole-library `lake lint`", out.getvalue())

    def test_lint_only_still_lints_library_needing_input_file_even_under_scripts(self):
        self._enable_batteries_linter()
        self.write("scripts/data.txt", "first\n")
        config = (self.root / "lakefile.toml").read_text()
        self.write("lakefile.toml",
                   config.replace('[[lean_lib]]\nname = "Demo"\n',
                                  '[[lean_lib]]\nname = "Demo"\nneeds = ["@/scriptData"]\n')
                   + '[[input_file]]\nname = "scriptData"\npath = "scripts/data.txt"\ntext = true\n')
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        self.write("scripts/data.txt", "second\n")
        plan = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(plan.lint, {"Demo.Middle": ["Demo.Base", "Demo.Middle"]})

    def test_lint_only_handles_deleted_library_modules_and_aggregate_removals(self):
        self._enable_batteries_linter()
        self.write("Demo/Unused.lean", "def unused : Nat := 7\n")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\nimport Demo.Unused\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        # Pure deletion + aggregate cleanup runs zero `lake lint` calls.
        (self.root / "Demo/Unused.lean").unlink()
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\n")
        real_run = subprocess.run

        def fail_on_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                raise AssertionError("must not fall back")
            return real_run(cmd, *args, **kwargs)

        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        lint_mock.assert_not_called()
        self.assertIn("no affected library modules to lint", out.getvalue())

        # Deletion + aggregate removal + surviving module edit lints only the surviving target.
        self.write("Demo/Middle.lean", "import Demo.Base\ndef middle : Nat := value + 5\n")
        commands = []
        with patch.object(quick, "run_check",
                          side_effect=lambda _root, cmd, label, **_kw: (commands.append((label, cmd)), 0)[1]), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(len(commands), 1)
        self.assertEqual(commands[0][0], "lint Demo.Middle")

        # Rename/move (delete + add + aggregate update) stays scoped.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        (self.root / "Demo/Unused.lean").unlink()
        self.write("Demo/Moved.lean", "def moved : Nat := 7\n")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\nimport Demo.Moved\n")
        plan = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(plan.lint, {"Demo.Moved": ["Demo.Moved"]})

        # Local non-lint-only quick plan remains conservative on deleted Lean files.
        with self.assertRaisesRegex(quick.FullCheck, "deleted, renamed or unusual change"):
            self.plan()

        # Negative controls: fail closed when aggregate removes live module, edits prose/comments,
        # surviving module still imports deleted module, or non-library `.lean` file is deleted.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\n")
        with self.assertRaisesRegex(quick.FullCheck, "library import aggregate Demo"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        (self.root / "Demo/Unused.lean").unlink()
        self.write("Demo.lean", "-- edited\nimport Demo.Base\nimport Demo.Middle\n")
        with self.assertRaisesRegex(quick.FullCheck, "library import aggregate Demo"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        self.write("Demo.lean", "import Demo.Base\nimport Demo.Middle\n")
        self.write("Demo/Middle.lean", "import Demo.Base\nimport Demo.Unused\n")
        with self.assertRaisesRegex(quick.FullCheck, "missing local import Demo.Unused"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write("tools/Helper.lean", "def helper : Nat := 1\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        (self.root / "tools/Helper.lean").unlink()
        with self.assertRaisesRegex(quick.FullCheck, "deleted, renamed or unusual change"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

    def test_lint_only_wide_target_plan_stays_scoped_beyond_eight_targets(self):
        self._enable_batteries_linter()
        imports = ["import Demo.Base", "import Demo.Middle"]
        for idx in range(12):
            self.write(f"Demo/Leaf{idx}.lean", f"def leaf{idx} : Nat := {idx}\n")
            imports.append(f"import Demo.Leaf{idx}")
        self.write("Demo.lean", "\n".join(imports) + "\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        for idx in range(12):
            self.write(f"Demo/Leaf{idx}.lean", f"def leaf{idx} : Nat := {idx + 1}\n")
        commands = []
        real_run = subprocess.run

        def fail_on_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                raise AssertionError("must not fall back")
            return real_run(cmd, *args, **kwargs)

        with patch.object(quick, "run_check",
                          side_effect=lambda _root, cmd, label, **_kw: (commands.append((label, cmd)), 0)[1]), \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(len(commands), 12)
        self.assertIn("12 affected library module(s) across 12 target(s)", out.getvalue())

    def test_lint_only_wide_fanout_beyond_256_targets_and_1000_modules_stays_scoped(self):
        self._enable_batteries_linter()
        agg_imports = ["import Demo.Base", "import Demo.Middle"]
        for t in range(270):
            self.write(f"Demo/Chain{t}_0.lean", "import Demo.Base\n")
            self.write(f"Demo/Chain{t}_1.lean", f"import Demo.Chain{t}_0\n")
            self.write(f"Demo/Chain{t}_2.lean", f"import Demo.Chain{t}_1\n")
            self.write(f"Demo/Chain{t}_3.lean", f"import Demo.Chain{t}_2\ndef ch{t} : Nat := {t}\n")
            agg_imports.append(f"import Demo.Chain{t}_3")
        self.write("Demo.lean", "\n".join(agg_imports) + "\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        # Editing Demo.Base affects >256 targets (271) and >1000 distinct modules (1082);
        # defaults must stay scoped rather than falling back to whole-library `lake lint`.
        self.write("Demo/Base.lean", "def value : Nat := 101\n")
        commands = []
        real_run = subprocess.run

        def fail_on_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                raise AssertionError("must not fall back to lake lint")
            return real_run(cmd, *args, **kwargs)

        with patch.object(quick, "run_check",
                          side_effect=lambda _root, cmd, label, **_kw: (commands.append((label, cmd)), 0)[1]), \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        self.assertEqual(len(commands), 271)
        stdout = out.getvalue()
        self.assertIn("1082 affected library module(s) across 271 target(s)", stdout)

        # Explicit caps still trigger fallback and format `None` as `unbounded`.
        seen_lake = []

        def record_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                seen_lake.append(list(cmd))
                return subprocess.CompletedProcess(cmd, 0)
            return real_run(cmd, *args, **kwargs)

        with patch.object(quick.subprocess, "run", side_effect=record_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as capped_out:
            rc_capped = quick.run_lint_only(
                self.root, "origin/main", max_targets=None, max_modules=1000,
                parser=self.simple_headers)
        self.assertEqual(rc_capped, 0)
        self.assertEqual(seen_lake, [["lake", "lint"]])
        self.assertIn("thresholds: unbounded targets, 1000 modules", capped_out.getvalue())

    def test_host_memory_gib_cgroup_and_sysconf(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meminfo = root / "meminfo"
            cg_v2 = root / "memory.max"
            cg_v1 = root / "memory.limit_in_bytes"
            meminfo.write_text(f"MemTotal:       {128 * 1024 * 1024} kB\n", encoding="utf-8")

            # Cgroup v2 limit caps large host physical RAM.
            cg_v2.write_text(str(16 * 1024 ** 3) + "\n", encoding="utf-8")
            self.assertEqual(quick._host_memory_gib(meminfo, (cg_v2, cg_v1)), 16)
            with patch.object(quick, "_host_memory_gib", return_value=16), \
                 patch.object(quick.os, "cpu_count", return_value=8):
                self.assertEqual(quick._lint_workers(100), 3)

            # Cgroup v2 "max" falls through to cgroup v1 numeric limit if smaller than host RAM.
            cg_v2.write_text("max\n", encoding="utf-8")
            cg_v1.write_text(str(24 * 1024 ** 3) + "\n", encoding="utf-8")
            self.assertEqual(quick._host_memory_gib(meminfo, (cg_v2, cg_v1)), 24)

            # Indeterminate sysconf (-1) + missing meminfo falls back cleanly to 8 GiB.
            missing = root / "missing_meminfo"
            with patch.object(quick.os, "sysconf", return_value=-1):
                self.assertEqual(quick._host_memory_gib(missing, (root / "no_cg",)), 8)

    def test_run_lint_resolves_direct_run_linter_and_bounds_workers(self):
        with patch.object(quick, "_host_memory_gib", return_value=16), \
             patch.object(quick.os, "cpu_count", return_value=8):
            self.assertEqual(quick._lint_workers(100), 3)
        with patch.object(quick, "_host_memory_gib", return_value=32), \
             patch.object(quick.os, "cpu_count", return_value=8):
            self.assertEqual(quick._lint_workers(100), 6)
        with patch.object(quick, "_host_memory_gib", return_value=8), \
             patch.object(quick.os, "cpu_count", return_value=8):
            self.assertEqual(quick._lint_workers(100), 1)

        self._enable_batteries_linter()
        (self.root / ".lake/packages/batteries").mkdir(parents=True)
        fake_bin = self.root / ".lake/packages/batteries/.lake/build/bin/runLinter"
        fake_bin.parent.mkdir(parents=True)
        fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")

        lake_calls = []
        resolved_env = {
            "PATH": "/fake/toolchain/bin",
            "LEAN_PATH": "/fake/lean/path",
            "LEAN_SYSROOT": "/fake/sysroot",
            "LEAN_SRC_PATH": "/fake/src",
            "LD_LIBRARY_PATH": "/fake/lib",
        }

        def fake_subproc(cmd, *args, **kwargs):
            lake_calls.append(list(cmd))
            if cmd == ["lake", "build", f"@{quick.LINT_DRIVER}"]:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if cmd[:3] == ["lake", "env", sys.executable]:
                payload = json.dumps({"binary": str(fake_bin), "env": resolved_env})
                return subprocess.CompletedProcess(cmd, 0, payload + "\n", "")
            raise AssertionError(f"unexpected subprocess.run: {cmd}")

        plan = quick.Plan("base", [], lint={"Demo.A": ["Demo.A"], "Demo.B": ["Demo.B"]})
        calls = []

        def fake_check(_root, cmd, label, **kwargs):
            calls.append((cmd, label, kwargs.get("env"), kwargs.get("output_lock")))
            return 0

        with patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
             patch.object(quick, "_lint_workers", return_value=2), \
             patch.object(quick.os, "cpu_count", return_value=8), \
             patch.object(quick, "run_check", side_effect=fake_check), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint(self.root, plan)
        self.assertEqual(rc, 0)
        self.assertEqual(len(lake_calls), 2)  # once each for build and single `lake env` probe
        self.assertEqual(len(calls), 2)
        for cmd, _label, env, lock in calls:
            self.assertEqual(cmd[0], str(fake_bin))
            self.assertIn("--no-build", cmd)
            self.assertIsNotNone(lock)
            for key, val in resolved_env.items():
                self.assertEqual(env[key], val)
            self.assertEqual(env["LEAN_NUM_THREADS"], "4")
        self.assertIn("(2 worker(s))", out.getvalue())

        # Caller-set LEAN_NUM_THREADS is preserved across workers.
        resolved_env["LEAN_NUM_THREADS"] = "2"
        calls.clear()
        with patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
             patch.object(quick, "_lint_workers", return_value=2), \
             patch.object(quick, "run_check", side_effect=fake_check), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc_preset = quick.run_lint(self.root, plan)
        self.assertEqual(rc_preset, 0)
        for _cmd, _label, env, _lock in calls:
            self.assertEqual(env["LEAN_NUM_THREADS"], "2")

    def test_run_lint_parallel_failure_propagation_and_synchronized_output(self):
        plan = quick.Plan("base", [], lint={
            "Demo.A": ["Demo.A"],
            "Demo.B": ["Demo.B"],
            "Demo.C": ["Demo.C"],
        })
        executed = []

        def fake_logged(cmd, *, cwd=None, log=None, progress=None, env=None):
            target = cmd[-1]
            executed.append(target)
            if target == "Demo.B":
                log.write(b"error in Demo.B\n")
                return subprocess.CompletedProcess(cmd, 2)
            return subprocess.CompletedProcess(cmd, 0)

        with patch.object(quick, "_resolve_run_linter", return_value=("/bin/true", {"PATH": "/bin"})), \
             patch.object(quick, "_lint_workers", return_value=2), \
             patch.object(quick, "run_logged", side_effect=fake_logged), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint(self.root, plan)
        self.assertEqual(rc, 2)
        self.assertEqual(sorted(executed), ["Demo.A", "Demo.B", "Demo.C"])
        output = out.getvalue()
        # Cleanup any temp failure log created by run_check while verifying single-block failure format.
        for line in output.splitlines():
            if line.startswith("Full log: "):
                Path(line.split("Full log: ", 1)[1]).unlink(missing_ok=True)
        self.assertRegex(output, r"FAIL  lint Demo\.B\nerror in Demo\.B\nFull log: ")

    def test_resolve_run_linter_fallbacks(self):
        (self.root / ".lake/packages/batteries").mkdir(parents=True)
        fake_bin = self.root / ".lake/packages/batteries/.lake/build/bin/runLinter"
        fake_bin.parent.mkdir(parents=True)
        fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")

        # Build failure, OSError, missing binary, and malformed probe JSON all fall back cleanly.
        cases = [
            ("build fails", lambda cmd, **_kw: subprocess.CompletedProcess(cmd, 1, "", "")),
            ("OSError", OSError("no lake")),
            ("missing binary", lambda cmd, **_kw: (
                subprocess.CompletedProcess(cmd, 0, "", "") if cmd[1] == "build"
                else subprocess.CompletedProcess(
                    cmd, 0, json.dumps({"binary": str(self.root / "missing"), "env": {}}), ""))),
            ("bad json", lambda cmd, **_kw: (
                subprocess.CompletedProcess(cmd, 0, "", "") if cmd[1] == "build"
                else subprocess.CompletedProcess(cmd, 0, "not-json\n", ""))),
        ]
        for label, effect in cases:
            with self.subTest(label=label):
                with patch.object(quick.subprocess, "run", side_effect=effect):
                    self.assertIsNone(quick._resolve_run_linter(self.root))

        plan = quick.Plan("base", [], lint={"Demo.A": ["Demo.A"], "Demo.B": ["Demo.B"]})
        seen = []
        with patch.object(quick.subprocess, "run", side_effect=OSError("no lake")), \
             patch.object(quick, "run_check",
                          side_effect=lambda _r, cmd, lbl, **kw: (seen.append((cmd, lbl, kw)), 0)[1]), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint(self.root, plan)
        self.assertEqual(rc, 0)
        self.assertIn("(1 worker(s))", out.getvalue())
        self.assertEqual([cmd[:4] for cmd, _lbl, _kw in seen],
                         [["lake", "lint", "--", "--no-build"],
                          ["lake", "lint", "--", "--no-build"]])

    def test_lint_only_ignores_guide_docs_and_test_only_lakefile_moves(self):
        self._enable_batteries_linter()
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_lib]]\nname = "DemoExtraTests"\nroots = []\n'
            + 'globs = ["DemoExtraTests.+"]\n'
            + 'needs = ["@/fx"]\n'
            + '[[input_file]]\nname = "fx"\npath = "DemoExtraTests/Data/ex.cir"\ntext = true\n',
        )
        self.write("DemoExtraTests/Data/ex.cir", "* cir\n")
        self.write("DemoExtraTests/Sub.lean", "import Demo.Base\ndef sub : Nat := value\n")
        self.write("DemoTests/OldShim.lean", "import DemoExtraTests.Sub\n")
        self.write("guide/CslibFrontierGuide/Intro.lean", "def intro : Nat := 1\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        real_run = subprocess.run

        def fail_on_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                raise AssertionError(f"must not fall back to lake lint: {cmd}")
            return real_run(cmd, *args, **kwargs)

        # 1. Guide `.lean`/non-Lean + docs (`assumptions.md`, `roadmap/`, `docbuild/`) stay skipped.
        self.write("guide/CslibFrontierGuide/Intro.lean", "def intro : Nat := 2\n")
        self.write("guide/lakefile.toml", 'name = "guide"\n')
        self.write("manual/programs-crypto-and-probability/assumptions.md", "# Assumptions\n")
        self.write("roadmap/area/plan.md", "# Plan\n")
        self.write("docbuild/index.html", "<html></html>\n")
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO):
            rc = quick.run_lint_only(
                self.root, "origin/main",
                parser=lambda *_: self.fail("should skip QuickImports on guide/doc-only diff"))
        self.assertEqual(rc, 0)
        lint_mock.assert_not_called()

        # Local non-lint-only mode still falls back on guide/ changes.
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean|outside known libraries"):
            self.plan()

        # 2. Mixed guide + library edit lints only the affected library targets.
        self.write("Demo/Base.lean", "def value : Nat := 42\n")
        commands = []
        with patch.object(quick, "run_check",
                          side_effect=lambda _r, cmd, lbl, **_kw: (commands.append((lbl, cmd)), 0)[1]), \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc_mixed = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc_mixed, 0)
        self.assertEqual([lbl for lbl, _ in commands], ["lint Demo.Middle"])
        self.assertIn("2 affected library module(s) across 1 target(s)", out.getvalue())

        # 3. Removing non-default test library + deleting fixtures/modules + updating lakefile.toml
        #    without touching `defaultTargets` config stays scoped with 0 `lake lint` calls.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        (self.root / "DemoExtraTests/Data/ex.cir").unlink()
        (self.root / "DemoExtraTests/Sub.lean").unlink()
        (self.root / "DemoTests/OldShim.lean").unlink()
        self.write("DemoTests/Data/ex.cir", "* cir\n")
        self.write("DemoTests/Sub.lean", "import Demo.Base\ndef sub : Nat := value\n")
        self.write(
            "lakefile.toml",
            'name = "quickfixture"\n# harmless comment\ndefaultTargets = ["Demo"]\n'
            'lintDriver = "batteries/runLinter"\n'
            '[[lean_lib]]\nname = "Demo"\n[[lean_lib]]\nname = "DemoTests"\nallowNonModules = true\n'
            '[[lean_exe]]\nname = "helper"\nroot = "Demo.Base"\n',
        )
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc_move = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc_move, 0)
        lint_mock.assert_not_called()
        self.assertIn("no affected library modules to lint", out.getvalue())

        # Local non-lint-only mode still falls back on lakefile/test deletion moves.
        with self.assertRaises(quick.FullCheck):
            self.plan()

        # 4. Adding/editing a standalone `[[lean_exe]]` in `scripts/` (outside all `[[lean_lib]]`
        #    `srcDir` trees and prefixes) stays scoped with 0 `lake lint` calls in `--lint-only`,
        #    while local non-lint-only mode still falls back and symlinks / shared-srcDir exes do not bypass.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_exe]]\nname = "frontier_lint"\nsrcDir = "scripts"\nroot = "FrontierLint"\n',
        )
        self.write("scripts/FrontierLint.lean", "def main : IO Unit := pure ()\n")
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc_exe = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc_exe, 0)
        lint_mock.assert_not_called()
        self.assertIn("no affected library modules to lint", out.getvalue())

        # Local non-lint-only mode still falls back on standalone lean_exe additions.
        with self.assertRaises(quick.FullCheck):
            self.plan()

        # Symlinked standalone lean_exe root still falls back.
        (self.root / "scripts/FrontierLint.lean").unlink()
        (self.root / "scripts/FrontierLint.lean").symlink_to(self.root / "Demo/Base.lean")
        with self.assertRaisesRegex(quick.FullCheck, "symlinked or missing non-Lean input"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # A `[[lean_exe]]` sharing `srcDir = "."` with a `[[lean_lib]]` is never lint-ignored.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_exe]]\nname = "root_tool"\nroot = "RootTool"\n',
        )
        self.write("RootTool.lean", "def main : IO Unit := pure ()\n")
        with self.assertRaisesRegex(quick.FullCheck, "outside known libraries: RootTool.lean"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # Mixed edit touching standalone `scripts/FrontierLint.lean` + library `Demo/Base.lean`
        # still lints `Demo.Base` and `Demo.Middle`.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_exe]]\nname = "frontier_lint"\nsrcDir = "scripts"\nroot = "FrontierLint"\n',
        )
        self.write("scripts/FrontierLint.lean", "def main : IO Unit := pure ()\n")
        self.write("Demo/Base.lean", "def value : Nat := 99\n")
        plan_mixed = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(plan_mixed.lint, {"Demo.Middle": ["Demo.Base", "Demo.Middle"]})

        # Standalone `lake env lean --run` script under `scripts/` stays scoped alongside library edits.
        self.write("scripts/SecurityPremises.lean", "def main : IO Unit := pure ()\n")
        plan_script_mixed = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(plan_script_mixed.lint, {"Demo.Middle": ["Demo.Base", "Demo.Middle"]})

        # Undeclared Lean source outside `scripts/` still raises FullCheck.
        self.write("misc/Other.lean", "def other : Nat := 1\n")
        with self.assertRaisesRegex(quick.FullCheck, "outside known libraries: misc/Other.lean"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # A `[[lean_exe]]` whose `srcDir` overlaps a `[[lean_lib]]` prefix (`Demo/Tool.lean`)
        # is never lint-ignored.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_exe]]\nname = "demo_tool"\nsrcDir = "Demo"\nroot = "Tool"\n',
        )
        self.write("Demo/Tool.lean", "def main : IO Unit := pure ()\n")
        plan_overlap = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertIn("Demo.Tool", plan_overlap.targets)
        self.assertEqual(plan_overlap.lint, {"Demo.Tool": ["Demo.Tool"]})

        # A `[[lean_exe]]` listed in `defaultTargets` must NOT bypass `lake lint` when edited alone.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text().replace(
                'defaultTargets = ["Demo"]',
                'defaultTargets = ["Demo", "my_exe"]',
            )
            + '[[lean_exe]]\nname = "my_exe"\nsrcDir = "scripts"\nroot = "MyExe"\n',
        )
        self.write("scripts/MyExe.lean", "def main : IO Unit := pure ()\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("scripts/MyExe.lean", "def main : IO Unit := pure () -- edited\n")
        with self.assertRaisesRegex(quick.FullCheck, "outside known libraries: scripts/MyExe.lean"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # Malformed `[[lean_lib]]` `globs` fails closed (returns empty standalone exe set).
        self.assertEqual(
            quick._standalone_lean_exe_paths(
                'defaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\nglobs = ["bad!glob"]\n'
                '[[lean_exe]]\nname = "t"\nsrcDir = "scripts"\nroot = "T"\n',
                'defaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\n',
            ),
            frozenset(),
        )

    def test_lint_only_skips_standalone_script_lean_files(self):
        self._enable_batteries_linter()
        self.write("scripts/OldBench.lean", "def main : IO Unit := pure ()\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        real_run = subprocess.run

        def fail_on_lake(cmd, *args, **kwargs):
            if cmd and cmd[0] == "lake":
                raise AssertionError(f"unexpected lake invocation: {cmd}")
            return real_run(cmd, *args, **kwargs)

        # Adding/editing/deleting standalone `scripts/*.lean` skips `lake lint` in `--lint-only`
        # mode, while local non-`--lint-only` mode still falls back conservatively.
        self.write("scripts/SecurityPremises.lean", "def main : IO Unit := pure ()\n")
        (self.root / "scripts/OldBench.lean").unlink()
        with patch.object(quick, "run_lint") as lint_mock, \
             patch.object(quick.subprocess, "run", side_effect=fail_on_lake), \
             patch("sys.stdout", new_callable=io.StringIO) as out:
            rc = quick.run_lint_only(self.root, "origin/main", parser=self.simple_headers)
        self.assertEqual(rc, 0)
        lint_mock.assert_not_called()
        self.assertIn("no affected library modules to lint", out.getvalue())

        with self.assertRaises(quick.FullCheck):
            self.plan()

        # `scripts/QuickImports.lean` (used by `--lint-only` itself) never bypasses even as a `lean_exe`.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_exe]]\nname = "quick_imports"\nsrcDir = "scripts"\nroot = "QuickImports"\n',
        )
        self.write("scripts/QuickImports.lean", "def main : IO Unit := pure ()\n")
        with self.assertRaisesRegex(quick.FullCheck, "outside known libraries: scripts/QuickImports.lean"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # Overlapping `[[lean_lib]]` excludes `scripts/` (including case-insensitive matches and
        # base-only overlaps) and fails closed on malformed configs or `[[lean_exe]]` defaultTargets.
        base_ok = 'defaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\n'
        self.assertEqual(quick._standalone_script_lean_prefixes(base_ok, base_ok), ("scripts/",))
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                base_ok + '[[lean_lib]]\nname = "scripts"\nroots = []\nglobs = ["scripts.+"]\n',
                base_ok,
            ),
            (),
        )
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                base_ok + '[[lean_lib]]\nname = "Helper"\nsrcDir = "Scripts"\n',
                base_ok,
            ),
            (),
        )
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                base_ok + '[[lean_lib]]\nname = "Helper"\nsrcDir = "scripts/sub"\n',
                base_ok,
            ),
            (),
        )
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                base_ok,
                base_ok + '[[lean_lib]]\nname = "ScriptsHelper"\nsrcDir = "scripts"\n',
            ),
            (),
        )
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                'defaultTargets = ["Demo", "my_exe"]\n[[lean_lib]]\nname = "Demo"\n'
                '[[lean_exe]]\nname = "my_exe"\nsrcDir = "scripts"\nroot = "MyExe"\n',
                base_ok,
            ),
            (),
        )
        self.assertEqual(
            quick._standalone_script_lean_prefixes(
                'defaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\nglobs = ["bad!glob"]\n',
                base_ok,
            ),
            (),
        )

    def test_lint_only_blocks_bypass_on_nolints_modified_non_default_import_and_prefix_overlap(self):
        self._enable_batteries_linter()
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text().replace(
                'defaultTargets = ["Demo"]',
                'defaultTargets = ["Demo", "CslibFrontierResults"]',
            )
            + '[[lean_lib]]\nname = "Helper"\n'
            + '[[lean_lib]]\nname = "Extra"\nsrcDir = "other"\n'
            + '[[lean_lib]]\nname = "CslibFrontierResults"\n',
        )
        self.write("Helper.lean", "import Helper.Util\n")
        self.write("Helper/Util.lean", "def helperUtil : Nat := 3\n")
        self.write("other/Extra.lean", "import Extra.Sub\n")
        self.write("other/Extra/Sub.lean", "def extraSub : Nat := 1\n")
        self.write("Extra/Stray.lean", "def stray : Nat := 9\n")
        self.write("CslibFrontierResults.lean", "import CslibFrontierResults.Res\n")
        self.write("CslibFrontierResults/Res.lean", "def res : Nat := 0\n")
        self.write("Demo/Base.lean", "import Helper.Util\ndef value : Nat := helperUtil\n")
        self.write("scripts/nolints.json", "[]\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

        # 1. Non-default `scripts` lib cannot mask `scripts/nolints.json` (`LINT_READ_PATHS`).
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_lib]]\nname = "scripts"\nroots = []\nglobs = ["scripts.+"]\n',
        )
        self.write("scripts/nolints.json", '[["a", "b"]]\n')
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change: scripts/nolints.json"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # 2. Editing a non-default library's options lints `defaultTargets` consumers importing it.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text().replace(
                '[[lean_lib]]\nname = "Helper"\n',
                '[[lean_lib]]\nname = "Helper"\nallowNonModules = true\n'),
        )
        plan = quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)
        self.assertEqual(plan.lint, {"Demo.Middle": ["Demo.Base", "Demo.Middle"]})

        # 3a. Non-default library with `srcDir != "."` cannot license deleting root `Extra/Stray.lean`.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        (self.root / "Extra/Stray.lean").unlink()
        with self.assertRaisesRegex(quick.FullCheck, "deleted, renamed or unusual change: Extra/Stray.lean"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # 3b. Non-default library overlapping default prefix `Demo.Sub` cannot ignore `Demo/Sub/` files.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text()
            + '[[lean_lib]]\nname = "Demo.Sub"\nroots = []\nglobs = ["Demo.Sub.+"]\n',
        )
        self.write("Demo/Sub/data.txt", "secret\n")
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change: Demo/Sub/data.txt"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # 3c. `CslibFrontierResults/` non-Lean files are not confused with `results/` prose dir.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write("CslibFrontierResults/data.txt", "not results/\n")
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change: CslibFrontierResults/data.txt"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

        # 4. Default-library `[[input_file]]` change in `lakefile.toml` still falls back.
        self.git("reset", "--hard", "origin/main")
        self.git("clean", "-fd")
        self.write("Demo/data.txt", "v1\n")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text().replace(
                '[[lean_lib]]\nname = "Demo"\n',
                '[[lean_lib]]\nname = "Demo"\nneeds = ["@/d"]\n')
            + '[[input_file]]\nname = "d"\npath = "Demo/data.txt"\ntext = true\n',
        )
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write(
            "lakefile.toml",
            (self.root / "lakefile.toml").read_text().replace(
                'text = true', 'text = false'),
        )
        with self.assertRaisesRegex(quick.FullCheck, "non-Lean change: lakefile.toml"):
            quick.make_plan(self.root, "origin/main", parser=self.simple_headers, lint_only=True)

    def test_local_quick_plan_still_falls_back_on_workflow_and_script_changes(self):
        self._enable_batteries_linter()
        for path in (".github/workflows/ci.yml", "scripts/tool.py", "scripts/nolints-style.txt"):
            with self.subTest(path=path):
                self.write(path, "changed\n")
                with self.assertRaisesRegex(quick.FullCheck, "non-Lean change"):
                    self.plan()
                (self.root / path).unlink()

    def test_lint_unaffected_path_rejects_sensitive_and_unnormalized_paths(self):
        for path in (".github/workflows/lean_action_ci.yml", "scripts/quick_check.py",
                     "scripts/ci/select_checks.py", "scripts/nolints-style.txt",
                     "guide/CslibFrontierGuide/NPCompleteness.lean", "guide/lakefile.toml",
                     "manual/programs-crypto-and-probability/assumptions.md",
                     "roadmap/area/plan.md", "docbuild/404.html", "policy/taste.md",
                     "review/rubrics/reuse-and-scope.md", "NOTICE", "LICENSE", "CLAUDE.md",
                     ".gitignore", ".gitattributes", "tools/viz/audits.py",
                     "tools/hw/ctr-drbg8/build.sh", ".agents/notes.md", "sources/index.txt"):
            self.assertTrue(quick.lint_unaffected_path(path), path)
        for path in ("scripts/nolints.json", "scripts/NoLints.json", "scripts/QuickImports.lean",
                     "scripts/Foo.LEAN", ".github/Foo.lean", "manual/Data.lean",
                     "review/Foo.lean", "tools/Helper.lean", ".agents/Foo.lean",
                     "CslibFrontierResults/data.txt", "lakefile.toml",
                     "lake-manifest.json", "lean-toolchain", "scripts/../lakefile.toml",
                     "scripts/./nolints.json", "/scripts/tool.py", "scripts//tool.py",
                     "guide/../scripts/nolints.json"):
            self.assertFalse(quick.lint_unaffected_path(path), path)

    def test_lint_only_flag_rejects_focused_and_negative_bounds(self):
        with self.assertRaises(SystemExit) as err:
            with patch("sys.stderr", new_callable=io.StringIO):
                quick.main(["--lint-only", "--focused"], self.root)
        self.assertEqual(err.exception.code, 2)
        with self.assertRaises(SystemExit) as err:
            with patch("sys.stderr", new_callable=io.StringIO):
                quick.main(["--lint-only", "--lint-max-modules", "-1"], self.root)
        self.assertEqual(err.exception.code, 2)

    def test_shallow_merge_commit_resolves_direct_first_parent(self):
        self._enable_batteries_linter()
        base_sha = self.git("rev-parse", "origin/main").strip()
        self.git("checkout", "-qb", "pr")
        self.write("Demo/Middle.lean", "import Demo.Base\ndef middle : Nat := value + 7\n")
        self.commit()
        self.git("checkout", "-qb", "merged", base_sha)
        self.git("merge", "--no-ff", "-qm", "merge pr", "pr")
        with tempfile.TemporaryDirectory(prefix="quick-shallow-") as box:
            bare = Path(box) / "bare.git"
            bare.mkdir()
            env = {**os.environ, "GIT_ALLOW_PROTOCOL": "file"}
            subprocess.run(["git", "init", "--bare", "-q", str(bare)], env=env, check=True)
            self.git("push", "-q", bare.as_uri(), "merged:refs/heads/merged")
            self.git("push", "-q", bare.as_uri(), f"{base_sha}:refs/heads/base_tip")
            shallow = Path(box) / "co"
            shallow.mkdir()
            for args in (
                ["init", "-q"],
                ["remote", "add", "origin", bare.as_uri()],
                ["fetch", "-q", "--depth=1", "origin", "merged"],
                ["checkout", "-q", "--detach", "FETCH_HEAD"],
                ["fetch", "-q", "--no-tags", "--depth=1", "origin", base_sha],
            ):
                subprocess.run(["git", "-C", str(shallow), *args], env=env, check=True)
            plan = quick.make_plan(shallow, base_sha, parser=self.simple_headers)
            self.assertEqual(plan.base, base_sha)
            self.assertEqual(plan.lint, {"Demo.Middle": ["Demo.Middle"]})


class LocalManualGateTests(unittest.TestCase):
    """Exercise the shell entry point with a real checker and no Lean or publishing tools."""

    write = QuickCheckTests.write

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="cslib-frontier-manual-gates-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for source in ("scripts/check.sh", "scripts/check_operator_manual.py",
                       "scripts/sources_format.py", "manual/data/build_latex.py",
                       "manual/data/visuals.py"):
            self.write(source, (REPO / source).read_text())
        self.write("manual/README.md", "# Manual\n\n[Drivers](AGENT_OPERATORS.md)\n"
                   "[Example](workflows/example.md)\n")
        self.write("manual/AGENT_OPERATORS.md", "# Directing agents\n")
        self.write("Client.lean", "example : True := .intro\n")
        self.write("manual/workflows/example.md", "# First client\n\n[Source](../../Client.lean)\n\n"
                   "<!-- excerpt: first -->\n```lean\nexample : True := .intro\n```\n")
        self.write("manual/workflows/data/test-excerpts.json", json.dumps([{
            "id": "first", "document": "workflows/example.md", "source_path": "Client.lean"}]))
        # The production controls run separately in this suite. This small test script lets us
        # force their nonzero status and check that the shell does not discard it.
        self.write("scripts/test_operator_manual.py", "import os, unittest\n"
                   "class Controls(unittest.TestCase):\n"
                   " def test_control(self):\n"
                   "  self.assertNotEqual(os.environ.get('MANUAL_TEST_FAILURE'), '1')\n"
                   "unittest.main()\n")
        self.write("scripts/check_vm_map_count.py", "raise SystemExit(0)\n")
        recorder = ('#!/usr/bin/env python3\nimport json,os,sys\n'
                    'with open(os.environ["QUICK_COMMAND_LOG"], "a") as f:\n'
                    ' f.write(json.dumps([sys.argv[0].split("/")[-1], *sys.argv[1:]])+"\\n")\n')
        for path in ("bin/lake", "scripts/cache/ensure.sh", "scripts/quick_check.py",
                     "scripts/full_check.py"):
            self.write(path, recorder)
            (self.root / path).chmod(0o755)
        self.log = self.root / "commands.jsonl"
        self.env = {**os.environ, "PATH": str(self.root / "bin") + os.pathsep + os.environ["PATH"],
                    "TMPDIR": str(self.root), "QUICK_COMMAND_LOG": str(self.log)}
        self.env.pop("COMPLEXITYLIB_CACHE_CHECK_STARTED", None)
        self.env.pop("MANUAL_TEST_FAILURE", None)

    def run_gate(self, *args):
        return subprocess.run(["bash", str(self.root / "scripts/check.sh"), *args],
                              cwd=self.root, env=self.env, capture_output=True, text=True)

    def test_full_and_quick_routes_run_manual_checks_before_lean(self):
        for args in ((), ("--quick", "--base", "example-base")):
            with self.subTest(args=args):
                result = self.run_gate(*args)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("ok    operator manual links and excerpts", result.stdout)
                self.assertIn("ok    operator manual tooling tests", result.stdout)
                commands = [json.loads(x) for x in self.log.read_text().splitlines()]
                self.assertEqual(commands[0], ["ensure.sh"])
                expected = [["quick_check.py", "--base", "example-base"]] if args else [
                    ["full_check.py", "--base", "origin/main"]]
                self.assertEqual(commands[1:], expected)
                self.assertFalse(list(self.root.glob("cslib-frontier-check.*")))
                self.log.unlink()
        bad = self.run_gate("--not-an-option")
        self.assertEqual(bad.returncode, 2)
        self.assertFalse(self.log.exists())

    def test_no_full_fallback_reaches_quick_mode_only(self):
        result = self.run_gate("--quick", "--no-full-fallback")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        commands = [json.loads(x) for x in self.log.read_text().splitlines()]
        self.assertEqual(commands[1:], [["quick_check.py", "--base", "origin/main",
                                         "--no-full-fallback"]])
        self.log.unlink()
        self.assertEqual(self.run_gate("--focused").returncode, 0)
        commands = [json.loads(x) for x in self.log.read_text().splitlines()]
        self.assertEqual(commands[-1], ["quick_check.py", "--base", "origin/main", "--focused"])
        self.log.unlink()
        bad = self.run_gate("--no-full-fallback")
        self.assertEqual(bad.returncode, 2)
        self.assertFalse(self.log.exists())

    def test_broken_link_blocks_full_and_quick_routes_before_cache(self):
        with (self.root / "manual/README.md").open("a") as stream:
            stream.write("\n[Missing](missing.md)\n")
        for args in ((), ("--quick",)):
            with self.subTest(args=args):
                result = self.run_gate(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("missing local link: missing.md", result.stdout)
                self.assertFalse(self.log.exists())

    def test_failed_controls_block_full_and_quick_routes_before_cache(self):
        self.env["MANUAL_TEST_FAILURE"] = "1"
        for args in ((), ("--quick",)):
            with self.subTest(args=args):
                result = self.run_gate(*args)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("FAIL  operator manual tooling tests", result.stdout)
                self.assertFalse(self.log.exists())


class RepositoryLayoutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.modules, cls.aggregates, cls.roots = quick.source_modules(REPO)

    def test_repository_libraries_are_in_quick_scope(self):
        # A layout regression silently forced the full check in #1729.
        self.assertEqual(self.aggregates, set())
        self.assertEqual(self.roots, {"CslibFrontier", "CslibFrontierResults", "CslibFrontierTests"})
        for name in ("CslibFrontierResults.Registry", "CslibFrontierTests.Axioms",
                     "CslibFrontier.Languages.SQL.Query", "CslibFrontierTests.KiCad.NetlistSubckt"):
            self.assertIn(name, self.modules)
        self.assertEqual(quick.library_inputs(REPO), {})

    def test_kicad_inputs_match_the_cache_key(self):
        # Without library-wide needs, the table in this Lean source invalidates its cached build.
        tests = REPO / "CslibFrontierTests"
        text = (tests / "KiCad/NetlistSubckt.lean").read_text()
        files = re.findall(r'include_str\s+"\.\./Data/KiCad/([^"]+)"', text)
        self.assertTrue(files)
        digests = [(name, sha256((tests / "Data/KiCad" / name).read_bytes()).hexdigest()) for name in files]
        self.assertCountEqual(re.findall(r"^\| `([^`]+)` \| `([a-f0-9]{64})` \|$", text, re.M), digests)

    def test_repository_lint_driver_is_in_quick_scope(self):
        # Lint the default library and registry, excluding entries and tests as in CI.
        registry = "CslibFrontierResults.Registry"
        names = {"CslibFrontier.A", registry, "CslibFrontierResults.B", "CslibFrontierTests.C"}
        lint = quick.lint_scope(REPO, {"CslibFrontier"}, names, quick.defaultdict(set))
        self.assertEqual(lint, {"CslibFrontier.A": ["CslibFrontier.A"], registry: [registry]})
        with patch.object(quick.subprocess, "run") as run:
            run.return_value.returncode = 0
            self.assertEqual(quick._run_full_lake_lint(REPO), 0)
        self.assertEqual(
            [c.args[0] for c in run.call_args_list],
            [[quick.sys.executable, "-B", str(REPO / "scripts" / "run_linter.py")]],
        )

    def test_repository_executables_have_no_unindexed_local_helpers(self):
        # An unindexed local helper in a repository executable disables `--focused` deferral of
        # `Axioms` and builds that executable on every library edit.
        for exe in quick.executable_sources(REPO):
            for dependency in QuickCheckTests.simple_headers(REPO, [exe.path])[exe.path]:
                if any(dependency == r or dependency.startswith(r + ".") for r in self.roots):
                    self.assertIn(dependency, self.modules)
                else:
                    for directory in (exe.source, REPO):
                        self.assertFalse(
                            (directory / Path(*dependency.split(".")).with_suffix(".lean")).exists(),
                            f"{exe.path} imports unindexed local helper {dependency}")


class NativeLeanTests(unittest.TestCase):
    write = QuickCheckTests.write
    git = QuickCheckTests.git
    commit = QuickCheckTests.commit
    add_executable = QuickCheckTests.add_executable

    def setUp(self):
        # CI runs Python tests before installing Lean; always run planner/dispatch tests above.
        if not shutil.which("elan"):
            self.skipTest("installed Lean toolchain unavailable")
        toolchain = (REPO / "lean-toolchain").read_text().strip()
        check = subprocess.run(["elan", "toolchain", "list"], capture_output=True, text=True)
        if toolchain not in check.stdout:
            self.skipTest("repository Lean toolchain not installed")
        QuickCheckTests.setUp(self)
        self.write("lean-toolchain", toolchain + "\n")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def test_native_public_meta_and_nested_comment_headers(self):
        self.write("Demo/Base.lean", '/- outer /- inner -/ comment -/\nmodule\n'
                   'public import Init\npublic meta import Lean\n\ndef value := 1\n')
        parsed = quick.imports_from_lean(self.root, ["Demo/Base.lean"])
        self.assertIn("Init", parsed["Demo/Base.lean"])
        self.assertIn("Lean", parsed["Demo/Base.lean"])

    def test_native_header_error_cannot_be_an_empty_graph(self):
        self.write("Demo/Base.lean", "/- unterminated comment")
        with self.assertRaises(quick.FullCheck):
            quick.make_plan(self.root)

    def test_real_broken_importing_client_fails_selected_build(self):
        # No project build: a tiny dependency-free Lake fixture catches omitted consumers.
        baseline = subprocess.run(["lake", "build", "DemoTests.Client"], cwd=self.root,
                                  capture_output=True, text=True)
        self.assertEqual(baseline.returncode, 0, baseline.stdout + baseline.stderr)
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        plan = quick.make_plan(self.root)
        self.assertIn("DemoTests.Client", plan.targets)
        broken = subprocess.run(["lake", "build", "--wfail", "--iofail", *plan.targets],
                                cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(broken.returncode, 0)
        self.assertIn("DemoTests/Client.lean", broken.stdout + broken.stderr)

    def test_nondefault_executable_client_is_not_omitted(self):
        self.add_executable("import Demo.Base")
        self.write("tools/Tool.lean", "import Demo.Base\ndef main : IO Unit := IO.println (value : Nat)\n")
        baseline = subprocess.run(["lake", "build", "@/demoTool"], cwd=self.root,
                                  capture_output=True, text=True)
        self.assertEqual(baseline.returncode, 0, baseline.stdout + baseline.stderr)
        self.commit()
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.write("Demo/Base.lean", "def value : Bool := true\n")
        plan = quick.make_plan(self.root)
        self.assertIn("@/demoTool", plan.targets)
        broken = subprocess.run(["lake", "build", "--wfail", "--iofail", *plan.targets],
                                cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(broken.returncode, 0)
        self.assertIn("tools/Tool.lean", broken.stdout + broken.stderr)


class PrePrTests(unittest.TestCase):
    _git_env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

    def _git(self, root: Path, *args: str) -> str:
        return subprocess.run(
            ["git", *args], cwd=root, env=self._git_env, check=True, capture_output=True, text=True,
        ).stdout

    def _init_repo(self, root: Path) -> str:
        self._git(root, "init", "-q")
        self._git(root, "config", "user.email", "t@example.com")
        self._git(root, "config", "user.name", "t")
        (root / "CslibFrontier").mkdir(parents=True)
        (root / "CslibFrontier/Mod.lean").write_text("theorem t : True := trivial\n")
        self._git(root, "add", ".")
        self._git(root, "commit", "-q", "-m", "base")
        self._git(root, "update-ref", "refs/remotes/origin/main", "HEAD")
        return self._git(root, "rev-parse", "HEAD").strip()

    @staticmethod
    def _write_tool(path: Path, mtime: float) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\n")
        path.chmod(0o755)
        os.utime(path, (mtime, mtime))
        return path

    @staticmethod
    def _write_build_outputs(
        root: Path,
        rel: str,
        mtime: float,
        *,
        ilean: bool = True,
        split_server: float | None = None,
        split_private: float | None = None,
    ) -> None:
        stem = root / ".lake/build/lib/lean" / Path(rel)
        stem.parent.mkdir(parents=True, exist_ok=True)
        for ext in ((".olean", ".ilean") if ilean else (".olean",)):
            out = stem.with_suffix(ext)
            out.write_bytes(b"")
            os.utime(out, (mtime, mtime))
        olean = stem.with_suffix(".olean")
        for suffix, ts in ((".server", split_server), (".private", split_private)):
            part = olean.with_name(olean.name + suffix)
            if ts is None:
                if part.exists():
                    part.unlink()
            else:
                part.write_bytes(b"")
                os.utime(part, (ts, ts))

    def test_pre_pr_rejects_incompatible_flags(self):
        for flag in ("--lint-only", "--focused", "--no-full-fallback"):
            with self.subTest(flag=flag), patch("sys.stderr", io.StringIO()), \
                    self.assertRaises(SystemExit) as raised:
                quick.main(["--pre-pr", flag], root=Path("."))
            self.assertEqual(raised.exception.code, 2)

    def test_pre_pr_orchestrates_blocking_skips_and_advisories(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base_sha = self._init_repo(root)
            (root / "CslibFrontier/Mod.lean").write_text("theorem t : True := trivial\n-- edit\n")
            (root / "CslibFrontier/New.lean").write_text("theorem n : True := trivial\n")
            (root / "AGENTS.md").write_text("# Instructions\n")

            seen_checks: list[tuple[str, list[str]]] = []
            seen_advisories: list[tuple[str, list[str]]] = []
            real_run = subprocess.run

            def fake_run_check(_root, command, label, **_kwargs):
                seen_checks.append((label, command))
                return 0

            def fake_subproc(command, **kwargs):
                if command and command[0] == "git":
                    return real_run(command, env=self._git_env, **{k: v for k, v in kwargs.items() if k != "env"})
                seen_advisories.append((command[2], command))
                return subprocess.CompletedProcess(command, 0, stdout="Long proof notice\n", stderr="")

            # Unbuilt tree: source-only changed_files + hygiene, skips built tools, warns on untracked file.
            buf = io.StringIO()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", buf):
                rc = quick.run_pre_pr(root, "origin/main")
            self.assertEqual(rc, 0)
            out = buf.getvalue()
            self.assertIn(f"Pre-PR check against merge base {base_sha}; 2 changed Lean file(s).", out)
            self.assertIn("note  proof_lengths.py --base omits 1 untracked CslibFrontier/ file(s)", out)
            self.assertIn("CslibFrontier/New.lean", out)
            self.assertIn("Long proof notice", out)
            self.assertIn("skip  dead code", out)
            self.assertIn("skip  mk_all --check", out)
            self.assertIn("skip  parallel definitions", out)
            self.assertEqual(
                [lbl for lbl, _ in seen_checks],
                ["source hygiene (changed files)", "changed-file lints (--source-only)"],
            )
            self.assertIn("--check-metadata", seen_checks[0][1])
            self.assertIn("CslibFrontier/Mod.lean", seen_checks[0][1])
            self.assertEqual([s for s, _ in seen_advisories], ["scripts/proof_lengths.py"])

            # Fresh packages + binaries, but missing `.ilean` on New.lean: parallel_defs runs, dead-code skips.
            (root / ".lake/packages").mkdir(parents=True)
            (root / "scripts").mkdir(parents=True)
            (root / "scripts/FrontierLint.lean").write_text("-- src\n")
            (root / "scripts/MkAll.lean").write_text("-- src\n")
            future = max(
                (root / "CslibFrontier/Mod.lean").stat().st_mtime,
                (root / "scripts/FrontierLint.lean").stat().st_mtime,
            ) + 10
            fl_bin = self._write_tool(root / ".lake/build/bin/frontier_lint", future)
            mk_bin = self._write_tool(root / ".lake/build/bin/mk_all", future)
            self._write_build_outputs(root, "CslibFrontier/Mod.lean", future, ilean=True)
            self._write_build_outputs(root, "CslibFrontier/New.lean", future, ilean=False)

            seen_checks.clear()
            seen_advisories.clear()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", io.StringIO()):
                rc = quick.run_pre_pr(root, "origin/main")
            self.assertEqual(rc, 0)
            self.assertEqual(
                [lbl for lbl, _ in seen_checks],
                ["source hygiene (changed files)", "mk_all --check", "changed-file lints (--source-only)"],
            )
            self.assertEqual(seen_checks[1][1], ["lake", "env", str(mk_bin.resolve()), "--check"])
            self.assertEqual([s for s, _ in seen_advisories], ["scripts/proof_lengths.py", "scripts/parallel_defs.py"])

            # Stale `.olean` on Mod.lean skips both dead-code and parallel_defs; stale mk_all skips mk_all.
            stale = (root / "CslibFrontier/Mod.lean").stat().st_mtime - 10
            self._write_build_outputs(root, "CslibFrontier/New.lean", future, ilean=True)
            self._write_build_outputs(root, "CslibFrontier/Mod.lean", stale, ilean=True)
            os.utime(fl_bin, (stale, stale))
            os.utime(mk_bin, (stale, stale))
            seen_checks.clear()
            seen_advisories.clear()
            buf = io.StringIO()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", buf):
                rc = quick.run_pre_pr(root, "origin/main")
            self.assertEqual(rc, 0)
            self.assertEqual(
                [lbl for lbl, _ in seen_checks],
                ["source hygiene (changed files)", "changed-file lints (--source-only)"],
            )
            self.assertIn("skip  mk_all --check", buf.getvalue())
            self.assertIn("skip  dead code", buf.getvalue())
            self.assertIn("skip  parallel definitions", buf.getvalue())

            # Fresh outputs + fresh tools run dead-code (blocking) + pure-imports & parallel_defs (advisory).
            self._write_build_outputs(root, "CslibFrontier/Mod.lean", future, ilean=True)
            os.utime(fl_bin, (future, future))
            os.utime(mk_bin, (future, future))
            seen_checks.clear()
            seen_advisories.clear()

            def fail_dead_code(_root, command, label, **_kwargs):
                seen_checks.append((label, command))
                return 1 if "dead-code" in command else 0

            with patch.object(quick, "run_check", side_effect=fail_dead_code), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", io.StringIO()):
                rc = quick.run_pre_pr(root, "origin/main")
            self.assertEqual(rc, 1)
            self.assertEqual(
                [lbl for lbl, _ in seen_checks],
                ["source hygiene (changed files)", "mk_all --check", "changed-file lints (--source-only)", "dead code (changed files)"],
            )
            self.assertEqual(
                [s for s, _ in seen_advisories],
                ["scripts/frontier_lint.py", "scripts/proof_lengths.py", "scripts/parallel_defs.py"],
            )

            # Orphan or stale split outputs (`.olean.server` / `.olean.private`) skip dead-code & parallel_defs.
            self._write_build_outputs(root, "CslibFrontier/Mod.lean", future, ilean=True, split_server=future)
            seen_checks.clear()
            seen_advisories.clear()
            buf = io.StringIO()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", buf):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertIn("skip  dead code", buf.getvalue())
            self.assertIn("skip  parallel definitions", buf.getvalue())

            self._write_build_outputs(
                root, "CslibFrontier/Mod.lean", future, ilean=True, split_server=future, split_private=stale
            )
            seen_checks.clear()
            seen_advisories.clear()
            buf = io.StringIO()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", buf):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertIn("skip  dead code", buf.getvalue())
            self.assertIn("skip  parallel definitions", buf.getvalue())

            # Fresh split `.olean.server` + `.olean.private` satisfy freshness and run both checks.
            self._write_build_outputs(
                root, "CslibFrontier/Mod.lean", future, ilean=True, split_server=future, split_private=future
            )
            seen_checks.clear()
            seen_advisories.clear()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", io.StringIO()):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertEqual(
                [lbl for lbl, _ in seen_checks],
                ["source hygiene (changed files)", "mk_all --check", "changed-file lints (--source-only)", "dead code (changed files)"],
            )
            self.assertEqual(
                [s for s, _ in seen_advisories],
                ["scripts/frontier_lint.py", "scripts/proof_lengths.py", "scripts/parallel_defs.py"],
            )

            # Relative `root` still resolves tool paths cleanly for `run_check(..., cwd=root)`.
            seen_checks.clear()
            seen_advisories.clear()
            prev_cwd = os.getcwd()
            try:
                os.chdir(root.parent)
                with patch.object(quick, "run_check", side_effect=fake_run_check), \
                     patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                     patch("sys.stdout", io.StringIO()):
                    self.assertEqual(quick.run_pre_pr(Path(root.name), "origin/main"), 0)
            finally:
                os.chdir(prev_cwd)
            self.assertEqual(seen_checks[1][1], ["lake", "env", str(mk_bin.resolve()), "--check"])

            # Fresh `.olean` without `.lake/packages` skips `parallel_defs.py` so `lake env lean` cannot fetch deps.
            shutil.rmtree(root / ".lake/packages")
            seen_checks.clear()
            seen_advisories.clear()
            buf = io.StringIO()
            with patch.object(quick, "run_check", side_effect=fake_run_check), \
                 patch.object(quick.subprocess, "run", side_effect=fake_subproc), \
                 patch("sys.stdout", buf):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertIn("skip  parallel definitions", buf.getvalue())
            self.assertEqual([s for s, _ in seen_advisories], ["scripts/frontier_lint.py", "scripts/proof_lengths.py"])

    def test_pre_pr_edge_cases_deletions_empty_metadata_advisory_and_base_errors(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._init_repo(root)
            (root / ".lake/packages").mkdir(parents=True)
            mk_bin = self._write_tool(root / ".lake/build/bin/mk_all", (root / "CslibFrontier/Mod.lean").stat().st_mtime + 5)

            # Empty diff skips everything cleanly.
            buf = io.StringIO()
            with patch("sys.stdout", buf):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertIn("0 changed Lean file(s)", buf.getvalue())
            self.assertIn("skip  mk_all --check (no changed .lean files)", buf.getvalue())

            # Metadata-only diff runs check_hygiene with --check-metadata and skips Lean checks.
            (root / "AGENTS.md").write_text("# Instructions\n")
            seen: list[list[str]] = []
            with patch.object(quick, "run_check", side_effect=lambda _r, cmd, _lbl, **_k: seen.append(cmd) or 0), \
                 patch("sys.stdout", io.StringIO()):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 0)
            self.assertEqual(len(seen), 1)
            self.assertIn("--check-metadata", seen[0])
            (root / "AGENTS.md").unlink()

            # Deletion-only .lean PR still runs mk_all --check and propagates non-zero exit.
            (root / "CslibFrontier/Mod.lean").unlink()
            seen.clear()
            with patch.object(quick, "run_check", side_effect=lambda _r, cmd, _lbl, **_k: seen.append(cmd) or 1), \
                 patch("sys.stdout", io.StringIO()):
                self.assertEqual(quick.run_pre_pr(root, "origin/main"), 1)
            self.assertEqual(seen, [["lake", "env", str(mk_bin.resolve()), "--check"]])

            # _run_advisory warns on non-zero exit and OSError without failing run_pre_pr.
            buf = io.StringIO()
            with patch.object(quick.subprocess, "run", return_value=subprocess.CompletedProcess(["x"], 2, stdout="", stderr="boom")), \
                 patch("sys.stdout", buf):
                quick._run_advisory(root, ["x"], "demo advisory")
            self.assertIn("warn  demo advisory exited 2:\nboom", buf.getvalue())
            buf = io.StringIO()
            with patch.object(quick.subprocess, "run", side_effect=OSError("missing bin")), \
                 patch("sys.stdout", buf):
                quick._run_advisory(root, ["x"], "demo advisory")
            self.assertIn("warn  demo advisory: missing bin", buf.getvalue())

            # _resolve_merge_base failure returns 1 cleanly.
            with patch("sys.stderr", io.StringIO()):
                self.assertEqual(quick.run_pre_pr(root, "refs/heads/does-not-exist"), 1)


if __name__ == "__main__":
    unittest.main()
