# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and regression tests for `scripts/pr_coach.py` (`--check` and `--fix`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pr_coach as pc  # noqa: E402


def _write(root: Path, rel: str, text: str) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _git_env() -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": "Samuel Schlesinger",
        "GIT_AUTHOR_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Samuel Schlesinger",
        "GIT_COMMITTER_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
    }


def _init_git_repo(repo: Path) -> None:
    env = _git_env()
    for args in (
        ("init", "-q", "-b", "main"),
        ("config", "gc.auto", "0"),
        ("config", "maintenance.auto", "false"),
    ):
        subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, env=env)


def _git_commit(repo: Path, msg: str) -> None:
    env = _git_env()
    subprocess.run(["git", "-C", str(repo), "add", "."], check=True, env=env)
    subprocess.run(
        ["git", "-C", str(repo), "commit", "-q", "-m", msg],
        check=True,
        capture_output=True,
        env=env,
    )


class DeadLocalSimpTests(unittest.TestCase):
    def test_removes_standalone_and_composite_dead_local_simp(self) -> None:
        src = (
            "@[local simp]\n"
            "private theorem h1 (n : Nat) : n + 0 = n := by omega\n"
            "@[local simp, local grind =] private theorem h2 (n : Nat) : 0 + n = n := by omega\n"
            "theorem main (n : Nat) : n + 0 = n := by\n"
            "  simp only [h1]\n"
        )
        out_check, f_check = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=False
        )
        self.assertEqual(out_check, src)
        self.assertEqual(len(f_check), 2)
        self.assertTrue(all(f.rule == "dead-local-simp" and not f.fixed for f in f_check))

        out_fix, f_fix = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
        )
        self.assertEqual(len(f_fix), 2)
        self.assertTrue(all(f.fixed for f in f_fix))
        self.assertNotIn("@[local simp]\n", out_fix)
        self.assertIn("@[local grind =] private theorem h2", out_fix)
        # Idempotent.
        out_again, f_again = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", out_fix, scope_lines=None, apply_fix=True
        )
        self.assertEqual(out_again, out_fix)
        self.assertEqual(f_again, [])

    def test_preserves_live_simp_variants_macros_and_inline_comment_commas(self) -> None:
        for tactic in ("simp", "simp!", "simpa!", "dsimp!", "simp_all!", "field_simp", "simp_arith", "fo_wf"):
            src = (
                "@[local simp] private theorem h1 (n : Nat) : n + 0 = n := by omega\n"
                f"theorem use_it (n : Nat) : n + 0 = n := by\n  {tactic}\n"
            )
            out, findings = pc.check_and_fix_dead_local_simp(
                "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
            )
            self.assertEqual(out, src, f"should keep live local simp for {tactic}")
            self.assertEqual(findings, [])

        # Comment with comma inside `@[...]` must not be split or corrupted.
        commented = (
            "@[local simp, /- keep, comma -/ local grind =]\n"
            "private theorem h : True := trivial\n"
        )
        out_c, f_c = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", commented, scope_lines=None, apply_fix=True
        )
        self.assertEqual(len(f_c), 1)
        self.assertIn("/- keep, comma -/ local grind =", out_c)


class DeprecatedCondLemmaTests(unittest.TestCase):
    def test_replaces_lemmas_and_preserves_fields_binders_records_and_guillemets(self) -> None:
        src = (
            "-- Keep dif_pos and if_pos in comments\n"
            'def note : String := "if_neg inside string"\n'
            "structure S where\n"
            "  if_pos : Nat\n"
            "def mkS : S := { if_pos := 1 }\n"
            "def callNamed := f (if_pos := 1)\n"
            "theorem\n"
            "  if_pos : True := trivial\n"
            "def «if_pos» : Nat := 0\n"
            "theorem binders (P : Prop) [Decidable P] : True := by\n"
            "  by_cases if_pos : P\n"
            "  · have if_neg := if_pos\n"
            "    trivial\n"
            "  · trivial\n"
            "theorem use_them (h : True) : True := by\n"
            "  rw [dif_pos h, dif_neg h, if_pos h, if_neg h, Foo.if_pos h]\n"
        )
        out, findings = pc.check_and_fix_deprecated_conds(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
        )
        self.assertEqual(len(findings), 4)
        self.assertIn("  if_pos : Nat\n", out)
        self.assertIn("def mkS : S := { if_pos := 1 }\n", out)
        self.assertIn("def callNamed := f (if_pos := 1)\n", out)
        self.assertIn("theorem\n  if_pos : True := trivial\n", out)
        self.assertIn("def «if_pos» : Nat := 0\n", out)
        self.assertIn("by_cases if_pos : P\n", out)
        self.assertIn("have if_neg := if_pos\n", out)
        self.assertIn(
            "rw [dite_eq_left h, dite_eq_right h, ite_eq_left h, ite_eq_right h, Foo.if_pos h]",
            out,
        )
        out2, f2 = pc.check_and_fix_deprecated_conds(
            "CslibFrontier/Demo.lean", out, scope_lines=None, apply_fix=True
        )
        self.assertEqual(out2, out)
        self.assertEqual(f2, [])


class PublicImportTests(unittest.TestCase):
    def test_downgrades_proof_only_and_handles_unused_public_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Demo/Types.lean",
                "module\npublic structure MyType where\n  val : Nat\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Helper.lean",
                "module\npublic theorem helper_fact (n : Nat) : n = n := rfl\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Unused.lean",
                "module\npublic theorem completely_unused : True := trivial\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Instances.lean",
                "module\npublic instance : Inhabited Unit := ⟨()⟩\n",
            )
            target = (
                "module\n"
                "public import CslibFrontier.Demo.Types\n"
                "public import CslibFrontier.Demo.Helper\n"
                "public import CslibFrontier.Demo.Unused\n"
                "public import CslibFrontier.Demo.Instances\n"
                "\n"
                "public theorem uses_types (x : MyType) : x.val = x.val := by\n"
                "  exact helper_fact x.val\n"
            )
            _write(repo, "CslibFrontier/Demo/Main.lean", target)

            out, findings = pc.check_and_fix_public_imports(
                repo, "CslibFrontier/Demo/Main.lean", target, scope_lines=None, apply_fix=True
            )
            rules = {f.rule for f in findings}
            self.assertEqual(rules, {"proof-only-public-import", "unused-public-import"})
            self.assertIn("public import CslibFrontier.Demo.Types\n", out)
            self.assertIn("public import CslibFrontier.Demo.Instances\n", out)
            self.assertIn("\nimport CslibFrontier.Demo.Helper\n", out)
            self.assertIn("\nimport CslibFrontier.Demo.Unused\n", out)

            out_rm, _ = pc.check_and_fix_public_imports(
                repo,
                "CslibFrontier/Demo/Main.lean",
                target,
                scope_lines=None,
                apply_fix=True,
                remove_unused_imports=True,
            )
            self.assertNotIn("CslibFrontier.Demo.Unused", out_rm)
            self.assertIn("\nimport CslibFrontier.Demo.Helper\n", out_rm)

    def test_preserves_transitive_reexports_multiline_expose_nested_ns_abbrev_and_default_args(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            # Transitive public re-export module (must stay conservative).
            _write(
                repo,
                "CslibFrontier/Demo/Transitive.lean",
                "module\npublic import Mathlib.Data.Nat.Basic\npublic def ceilFoo (n : Nat) : Nat := n\n",
            )
            # Leaf module with field/def used via multi-line @[expose], nested namespace, abbrev,
            # and after a default argument `:= 0` in a signature.
            _write(
                repo,
                "CslibFrontier/Demo/Leaf1.lean",
                "module\npublic def treewidth (n : Nat) : Nat := n\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Leaf2.lean",
                "module\npublic def afterNs (n : Nat) : Nat := n\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Leaf3.lean",
                "module\npublic def abbrevTarget (n : Nat) : Nat := n\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Leaf4.lean",
                "module\npublic def afterDefault (n : Nat) : Nat := n\n",
            )
            src = (
                "module\n"
                "public import CslibFrontier.Demo.Transitive\n"
                "public import CslibFrontier.Demo.Leaf1\n"
                "public import CslibFrontier.Demo.Leaf2\n"
                "public import CslibFrontier.Demo.Leaf3\n"
                "public import CslibFrontier.Demo.Leaf4\n"
                "\n"
                "@[expose] public section\n"
                "namespace Inner\n"
                "def x : Nat := 0\n"
                "end Inner\n"
                "def usesAfterNs (n : Nat) : Nat := afterNs n\n"
                "end\n"
                "\n"
                "@[expose]\n"
                "public noncomputable def usesMultilineExpose (n : Nat) : Nat := treewidth n\n"
                "public abbrev usesAbbrev (n : Nat) : Nat := abbrevTarget n\n"
                "public theorem usesAfterDefault (k : Nat := 0) : afterDefault k = afterDefault k := rfl\n"
            )
            _write(repo, "CslibFrontier/Demo/AllSafe.lean", src)
            out, findings = pc.check_and_fix_public_imports(
                repo, "CslibFrontier/Demo/AllSafe.lean", src, scope_lines=None, apply_fix=True
            )
            self.assertEqual(out, src)
            self.assertEqual(findings, [])


class TitleDiffAndMainResultsTests(unittest.TestCase):
    def test_pr_title_validation_and_suggestions_always_valid(self) -> None:
        self.assertEqual(pc.check_pr_title("feat(scripts): add pr_coach auto-fixer"), [])
        for raw in (
            "docs(scripts): Add pr_coach auto-fixer.",
            "Fix typo in proof.",
            "feat: a",
            "a",
            "feat(x): a.",
            "feat!: breaking change.",
            "   ",
        ):
            suggested = pc.suggest_pr_title_fix(raw)
            self.assertTrue(pc.PR_TITLE_RE.match(suggested), f"{raw!r} -> {suggested!r}")

    def test_pr_body_accepts_plain_disclosure(self) -> None:
        self.assertEqual(
            pc.check_pr_body(
                "## Main results\n- `foo`\n\n## AI assistance\nGemini.\n",
                touches_library=True,
            ),
            [],
        )
        self.assertEqual(pc.check_pr_body("I used AI to draft tests.", touches_library=True), [])
        missing = pc.check_pr_body("Plain summary only.", touches_library=True)
        self.assertEqual(
            {f.rule for f in missing},
            {"pr-body-ai-assistance"},
        )

    def test_diff_hunk_parser_handles_lean_plus_plus_lines(self) -> None:
        diff = (
            "diff --git a/Foo.lean b/Foo.lean\n"
            "--- a/Foo.lean\n"
            "+++ b/Foo.lean\n"
            "@@ -10,0 +11,3 @@\n"
            "+def s := \"a\"\n"
            "+++ \"b\"\n"
            "+theorem t : True := trivial\n"
        )
        self.assertEqual(pc.parse_unified_added_lines(diff), {11, 12, 13})

    def test_main_results_preservation_drift_and_barrel_exemption(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_git_repo(repo)
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n\n## Main results\n\n* `demo_thm`: core theorem.\n-/\n"
                "namespace Demo\n"
                "section Helpers\n"
                "end Helpers\n"
                "theorem demo_thm : True := trivial\n"
                "end Demo\n",
            )
            _git_commit(repo, "feat(Demo): add Mod")

            base_sha = pc._resolve_merge_base(repo, "main")
            # Clean module with nested section must produce 0 warnings.
            self.assertEqual(
                pc.check_main_results_preservation(
                    repo,
                    "CslibFrontier/Demo/Mod.lean",
                    (repo / "CslibFrontier/Demo/Mod.lean").read_text(encoding="utf-8"),
                    base_sha=base_sha,
                ),
                [],
            )

            # Dropping `## Main results` is caught.
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n-/\ntheorem demo_thm : True := trivial\n",
            )
            f_drop = pc.check_main_results_preservation(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                (repo / "CslibFrontier/Demo/Mod.lean").read_text(encoding="utf-8"),
                base_sha=base_sha,
            )
            self.assertTrue(any(f.rule == "main-results-dropped" for f in f_drop))

            # Renaming theorem without updating colon-headed bullet is caught.
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n\n## Main results\n\n* `demo_thm`: core theorem.\n-/\n"
                "theorem demo_thm_renamed : True := trivial\n",
            )
            f_drift = pc.check_main_results_preservation(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                (repo / "CslibFrontier/Demo/Mod.lean").read_text(encoding="utf-8"),
                base_sha=base_sha,
            )
            self.assertTrue(any(f.rule == "main-results-missing-decl" for f in f_drift))

            # Barrel/umbrella file with 0 local declarations must not trigger missing-decl.
            barrel = (
                "module\npublic import CslibFrontier.Demo.Mod\n"
                "/-!\n# Umbrella\n\n## Main results\n\n* `Demo.demo_thm`: re-exported.\n-/\n"
            )
            self.assertEqual(
                pc.check_main_results_preservation(
                    repo, "CslibFrontier/Demo.lean", barrel, base_sha=None
                ),
                [],
            )


class EndToEndCLITests(unittest.TestCase):
    def test_git_diff_hunk_scoping_and_cli_check_then_fix(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_git_repo(repo)
            _write(
                repo,
                "CslibFrontier/Demo/Dep.lean",
                "module\npublic theorem dep_ok : True := trivial\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/OldDep.lean",
                "module\npublic theorem old_dep : True := trivial\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Target.lean",
                "module\n"
                "public import CslibFrontier.Demo.OldDep\n"
                "/-!\n# Target\n\n## Main results\n\n* `legacy`: old lemma.\n-/\n"
                "theorem legacy (h : True) : True := by rw [if_pos h]\n",
            )
            _git_commit(repo, "feat(Demo): seed base")

            # Add new proof-only `public import`, dead `@[local simp]`, and `dif_pos` while
            # leaving untouched pre-existing `OldDep` public import and `if_pos` untouched!
            _write(
                repo,
                "CslibFrontier/Demo/Target.lean",
                "module\n"
                "public import CslibFrontier.Demo.OldDep\n"
                "public import CslibFrontier.Demo.Dep\n"
                "/-!\n# Target\n\n## Main results\n\n* `legacy`: old lemma.\n* `added`: new lemma.\n-/\n"
                "theorem legacy (h : True) : True := by rw [if_pos h]\n"
                "@[local simp]\n"
                "private theorem dead_helper : True := dep_ok\n"
                "theorem added (h : True) : True := by rw [dif_pos h]\n",
            )

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_check = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--check",
                    "--diff",
                    "--json",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_check, 1)
            payload = json.loads(buf.getvalue())
            rules = {f["rule"] for f in payload["findings"]}
            self.assertEqual(
                rules,
                {"dead-local-simp", "deprecated-if-lemma", "proof-only-public-import"},
            )
            # Untouched pre-existing `OldDep` and `if_pos` must NOT be touched in diff-hunk mode.
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc_fix = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--fix",
                    "--json",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_fix, 0)
            fixed_text = (repo / "CslibFrontier/Demo/Target.lean").read_text(encoding="utf-8")
            self.assertIn("public import CslibFrontier.Demo.OldDep\n", fixed_text)
            self.assertIn("\nimport CslibFrontier.Demo.Dep\n", fixed_text)
            self.assertIn("theorem legacy (h : True) : True := by rw [if_pos h]", fixed_text)
            self.assertIn("theorem added (h : True) : True := by rw [dite_eq_left h]", fixed_text)
            self.assertNotIn("@[local simp]", fixed_text)

            buf3 = io.StringIO()
            with redirect_stdout(buf3):
                rc_clean = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--check",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_clean, 0)

    def test_files_outside_root_exits_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            repo.mkdir()
            rc = pc.main(["--root", str(repo), "--files", "/etc/hosts"])
            self.assertEqual(rc, 2)


if __name__ == "__main__":
    unittest.main()
