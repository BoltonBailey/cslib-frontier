#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for scripts/pr_preflight.py."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pr_preflight as pf  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "pr_preflight.py"

VALID_QPASS = """\
Quality pass:
- Q1 Reuse: checked — searched Mathlib and CslibFrontier siblings; no duplicate found.
- Q2 Shipped tactics & combinators: checked — used `simp` and `omega`.
- Q3 Hypotheses, generality & boundary values: checked — verified `n = 0` boundary.
- Q4 Proof structure, symmetry, length & imports: checked — 12-line proof, private imports.
- Q5 Public surface, callers & faithfulness: checked — single public theorem with caller.
"""


def _git_env(
    name: str = "Ada Lovelace",
    email: str = "adalovelace@users.noreply.github.com",
) -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": name,
        "GIT_AUTHOR_EMAIL": email,
        "GIT_COMMITTER_NAME": name,
        "GIT_COMMITTER_EMAIL": email,
    }


class TempRepoTestCase(unittest.TestCase):
    """Helper base creating an isolated temporary git repository."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pr-preflight-test-")
        self.addCleanup(self._tmp.cleanup)
        self.repo = Path(self._tmp.name) / "repo"
        self.repo.mkdir()
        self._git("init", "-b", "main")
        self._git("config", "user.name", "Ada Lovelace")
        self._git("config", "user.email", "adalovelace@users.noreply.github.com")
        self._write("README.md", "# Demo\n")
        self._commit("initial commit")

    def _git(
        self,
        *args: str,
        name: str = "Ada Lovelace",
        email: str = "adalovelace@users.noreply.github.com",
    ) -> str:
        proc = subprocess.run(
            ["git", "-c", "commit.gpgsign=false", *args],
            cwd=self.repo,
            env=_git_env(name, email),
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout

    def _write(self, rel: str, text: str) -> Path:
        target = self.repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        return target

    def _write_bytes(self, rel: str, data: bytes) -> Path:
        target = self.repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        return target

    def _commit(
        self,
        msg: str,
        *,
        name: str = "Ada Lovelace",
        email: str = "adalovelace@users.noreply.github.com",
    ) -> None:
        self._git("add", "-A", name=name, email=email)
        self._git("commit", "-m", msg, name=name, email=email)

    def _run_raw_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--root",
                str(self.repo),
                "--base",
                "main",
                "--skip-repo-checks",
                *args,
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    def _run_cli(self, *args: str) -> tuple[int, dict]:
        proc = self._run_raw_cli("--json", *args)
        self.assertIn(
            proc.returncode, (0, 1), f"unexpected rc={proc.returncode}:\n{proc.stderr}"
        )
        return proc.returncode, json.loads(proc.stdout)

    @staticmethod
    def _check_map(payload: dict) -> dict[str, dict]:
        return {c["name"]: c for c in payload["checks"]}


class BranchAndAlignmentTests(TempRepoTestCase):
    def test_empty_diff_fails_branch_sanity(self) -> None:
        self._git("checkout", "-b", "feat/empty")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        checks = self._check_map(payload)
        self.assertEqual(checks["branch-sanity"]["status"], "FAIL")

    def test_clean_library_pr_passes_all_local_checks(self) -> None:
        self._git("checkout", "-b", "feat/mceliece-keygen")
        self._write(
            "CslibFrontier/Crypto/Protocols/McEliece/WordEquivalence.lean",
            "module\n"
            "-- upstream: candidate\n"
            "public section\n"
            "structure SampledWordCode where\n"
            "  bits : Nat\n"
            "theorem mcElieceWordPKE_correct (c : SampledWordCode) : "
            "c.bits = c.bits := rfl\n"
            "end\n",
        )
        self._commit("feat(Crypto/McEliece): add SampledWordCode")
        body = self._write(
            "../body.md",
            "## Summary\n\n"
            "Adds `SampledWordCode` and `mcElieceWordPKE_correct` in "
            "`CslibFrontier/Crypto/Protocols/McEliece/WordEquivalence.lean`.\n\n"
            + VALID_QPASS
            + "\n## Validation\n\n- `check_hygiene.py` passed.\n",
        )
        rc, payload = self._run_cli(
            "--title",
            "feat(Crypto/McEliece): add `SampledWordCode` and `mcElieceWordPKE_correct`",
            "--body-file",
            str(body),
            "--require-noreply",
            "--require-clean",
            "--require-body",
        )
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        checks = self._check_map(payload)
        for name in (
            "branch-sanity",
            "title-diff-alignment",
            "body-diff-alignment",
            "quality-pass",
            "scope-coherence",
            "identity-hygiene",
            "conflict-and-forbidden-markers",
        ):
            self.assertEqual(checks[name]["status"], "PASS", f"{name}: {checks[name]}")

    def test_mispushed_wrong_branch_fails_title_and_body_alignment(self) -> None:
        """Reproduces the #17869 failure mode: McEliece title/body against SplayTree diff."""
        self._git("checkout", "-b", "fix/mceliece-mispushed")
        self._write(
            "CslibFrontier/DataStructure/SplayTree/Deque/Greedy.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem greedy_row_empty : True := trivial\nend\n",
        )
        self._commit("fix(DataStructure/SplayTree): prune dead popped keys")
        body = self._write(
            "../wrong_body.md",
            "## Summary\n\n"
            "Generalizes `WordCodeParams` (`CslibFrontier/Crypto/Protocols/McEliece/"
            "WordEquivalence.lean`) with `SampledWordCode`, `mcElieceWordKeyGen`, and "
            "`niederreiterWordPKE_correct`, plus `CslibFrontierTests/Crypto/McEliece.lean`.\n",
        )
        rc, payload = self._run_cli(
            "--title",
            "fix(Crypto/McEliece): generalize WordCodeParams to sample secret codes",
            "--body-file",
            str(body),
        )
        self.assertEqual(rc, 1)
        checks = self._check_map(payload)
        self.assertEqual(checks["title-diff-alignment"]["status"], "FAIL")
        self.assertEqual(checks["body-diff-alignment"]["status"], "FAIL")
        self.assertEqual(checks["quality-pass"]["status"], "FAIL")

    def test_dirty_tree_warns_by_default_and_fails_with_require_clean(self) -> None:
        self._git("checkout", "-b", "feat/dirty")
        self._write("scripts/tool.py", "print('ok')\n")
        rc_warn, payload_warn = self._run_cli()
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["branch-sanity"]["status"], "WARN")

        rc_fail, payload_fail = self._run_cli("--require-clean")
        self.assertEqual(rc_fail, 1)
        self.assertEqual(self._check_map(payload_fail)["branch-sanity"]["status"], "FAIL")

    def test_reused_imported_file_in_body_passes_while_unreferenced_file_warns(self) -> None:
        self._git("checkout", "-b", "feat/reuse-check")
        self._write(
            "CslibFrontier/Crypto/Client.lean",
            "module\nimport CslibFrontier.Foundations.SharedBase\n"
            "public section\ntheorem client_ok : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): use SharedBase")

        ok_body = self._write(
            "../ok_reuse.md",
            "Reuses `CslibFrontier/Foundations/SharedBase.lean` from "
            "`CslibFrontier/Crypto/Client.lean` to prove `client_ok`.\n\n" + VALID_QPASS,
        )
        rc_ok, payload_ok = self._run_cli("--body-file", str(ok_body))
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(self._check_map(payload_ok)["body-diff-alignment"]["status"], "PASS")

        warn_body = self._write(
            "../warn_forgot.md",
            "Updates `CslibFrontier/Crypto/Client.lean` and adds "
            "`CslibFrontierTests/Crypto/ForgottenTest.lean` covering `client_ok`.\n\n"
            + VALID_QPASS,
        )
        rc_warn, payload_warn = self._run_cli("--body-file", str(warn_body))
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["body-diff-alignment"]["status"], "WARN")

    def test_boilerplate_docs_config_hypotheses_and_caps_not_misclassified(self) -> None:
        self._git("checkout", "-b", "feat/unicode-sym")
        self._write(
            "CslibFrontier/Crypto/Foo.lean",
            "module\npublic section\ntheorem foo₀_bar : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): add foo₀_bar")
        body = self._write(
            "../boilerplate_body.md",
            "## Validation\n\n- `nonexistent_validation_helper` skipped here.\n\n"
            "## Summary\n\n"
            "Adds `foo₀_bar` in `CslibFrontier/Crypto/Foo.lean` following `AGENTS.md`, "
            "`CONTRIBUTING.md`, `README.md`, `policy/review.md`, `review.md`, `taste.md`, "
            "`workflow.md`, `lakefile.toml`, and `nolints.json` "
            "(with hypotheses `h_le`, `h_pos`, `h_1`, `hFoo`, options `linter.flexible`, "
            "fragment `_aux_le`, and constants `GITHUB_EVENT_PATH`, `FORCE_FULL_CI`, "
            "`REQUEST_CHANGES`).\n\n"
            + VALID_QPASS,
        )
        rc, payload = self._run_cli("--body-file", str(body))
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        align = self._check_map(payload)["body-diff-alignment"]
        self.assertEqual(align["status"], "PASS", align)
        self.assertIn("1/1 referenced files and 1/1 symbols", align["summary"])

    def test_ci_title_format_and_subscope_alignment(self) -> None:
        self._git("checkout", "-b", "feat/other-crypto")
        self._write(
            "CslibFrontier/Crypto/Other.lean",
            "module\npublic section\ntheorem other_ok : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): add other_ok")

        rc_docs, payload_docs = self._run_cli("--title", "docs(Crypto): add other_ok")
        self.assertEqual(rc_docs, 1)
        self.assertEqual(
            self._check_map(payload_docs)["title-diff-alignment"]["status"], "FAIL"
        )

        rc_dot, payload_dot = self._run_cli("--title", "feat(Crypto): add other_ok.")
        self.assertEqual(rc_dot, 1)
        self.assertEqual(
            self._check_map(payload_dot)["title-diff-alignment"]["status"], "FAIL"
        )

        rc_sub, payload_sub = self._run_cli("--title", "feat(Crypto/McEliece): add other_ok")
        self.assertEqual(rc_sub, 0)
        self.assertEqual(
            self._check_map(payload_sub)["title-diff-alignment"]["status"], "WARN"
        )


class HeadRefTests(TempRepoTestCase):
    def test_head_ref_inspects_commit_blobs_not_working_tree(self) -> None:
        self._git("checkout", "-b", "feat/bad-commit")
        self._write(
            "CslibFrontier/Crypto/Bad.lean",
            "module\npublic section\ntheorem bad : True := by sorry\nend\n",
        )
        self._write(
            "notes.md",
            "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> main\n",
        )
        self._commit("feat(Crypto): add broken commit")
        bad_sha = self._git("rev-parse", "HEAD").strip()

        # Switch back to clean main where neither file exists in the working tree.
        self._git("checkout", "main")
        rc, payload = self._run_cli("--head", "feat/bad-commit")
        self.assertEqual(rc, 1, json.dumps(payload, indent=2))
        self.assertEqual(payload["head_ref"], "feat/bad-commit")
        self.assertEqual(payload["head_sha"], bad_sha)
        self.assertEqual(payload["branch"], "feat/bad-commit")
        markers = self._check_map(payload)["conflict-and-forbidden-markers"]
        self.assertEqual(markers["status"], "FAIL")
        joined = "\n".join(markers["details"])
        self.assertIn("sorry", joined)
        self.assertIn("conflict marker", joined)

    def test_head_ref_scope_coherence_reads_commit_imports(self) -> None:
        self._git("checkout", "-b", "feat/connected-head")
        self._write(
            "CslibFrontier/Foundations/H.lean",
            "module\npublic section\ntheorem h : True := trivial\nend\n",
        )
        self._write(
            "CslibFrontier/Crypto/Client.lean",
            "module\nimport CslibFrontier.Foundations.H\n"
            "public section\ntheorem c : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): connected cross-area commit")
        self._git("checkout", "main")

        rc, payload = self._run_cli("--head", "feat/connected-head", "--strict-scope")
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        self.assertEqual(self._check_map(payload)["scope-coherence"]["status"], "PASS")


class QualityPassTests(TempRepoTestCase):
    def test_placeholder_qpass_fails_on_library_pr(self) -> None:
        self._git("checkout", "-b", "feat/qpass-fail")
        self._write(
            "CslibFrontier/Demo/A.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem demo_a : True := trivial\nend\n",
        )
        self._commit("feat(Demo): add demo_a")
        body = self._write(
            "../qpass_bad.md",
            "Adds `demo_a` in `CslibFrontier/Demo/A.lean`.\n\n"
            "Quality pass:\n"
            "- Q1 Reuse: checked — searched siblings.\n"
            "- Q2 Tactics: TODO\n"
            "- Q3 Hypotheses: checked — boundary ok.\n"
            "- Q4 Proofs: checked — 1 line.\n"
            "- Q5 Public surface: …\n",
        )
        rc, payload = self._run_cli("--body-file", str(body))
        self.assertEqual(rc, 1)
        qp = self._check_map(payload)["quality-pass"]
        self.assertEqual(qp["status"], "FAIL")
        self.assertTrue(any("Q2" in d and "Q5" in d for d in qp["details"]))

    def test_library_non_template_quality_pass_reports_skipped_item_checks(self) -> None:
        self._git("checkout", "-b", "feat/qpass-nontemplate")
        self._write(
            "CslibFrontier/Demo/B.lean",
            "module\npublic section\ntheorem demo_b : True := trivial\nend\n",
        )
        self._commit("feat(Demo): add demo_b")
        body = self._write(
            "../qpass_nontemplate.md",
            "Adds `demo_b` in `CslibFrontier/Demo/B.lean`.\n\n"
            "Will add a quality pass later.\n",
        )
        rc, payload = self._run_cli("--body-file", str(body))
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        qp = self._check_map(payload)["quality-pass"]
        self.assertEqual(qp["status"], "WARN")
        self.assertIn("skipped", qp["summary"].lower())
        self.assertNotIn("Q1–Q5 present", qp["summary"])

    def test_non_library_pr_exempt_from_quality_pass_template_and_mentions(self) -> None:
        self._git("checkout", "-b", "chore/script-only")
        self._write("scripts/helper.py", "def helper_fn():\n    return 1\n")
        self._commit("chore(scripts): add helper_fn")

        body_omitted = self._write("../nonlib.md", "Adds `helper_fn` in `scripts/helper.py`.\n")
        rc, payload = self._run_cli(
            "--title", "chore(scripts): add helper", "--body-file", str(body_omitted)
        )
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        self.assertEqual(self._check_map(payload)["quality-pass"]["status"], "PASS")

        template_body = self._write(
            "../nonlib_template.md",
            "Adds `helper_fn` in `scripts/helper.py`.\n\n"
            "Quality pass:\n"
            "- Q1 Reuse: …\n- Q2 Tactics: …\n- Q3 Hypotheses: …\n"
            "- Q4 Proofs: …\n- Q5 Public surface: …\n",
        )
        rc_tpl, payload_tpl = self._run_cli("--body-file", str(template_body))
        self.assertEqual(rc_tpl, 0, json.dumps(payload_tpl, indent=2))
        self.assertEqual(self._check_map(payload_tpl)["quality-pass"]["status"], "PASS")

        mention_body = self._write(
            "../nonlib_mention.md",
            "Fixes quality pass docs alongside `scripts/helper.py`.\n",
        )
        rc_m, payload_m = self._run_cli("--body-file", str(mention_body))
        self.assertEqual(rc_m, 0, json.dumps(payload_m, indent=2))
        self.assertEqual(self._check_map(payload_m)["quality-pass"]["status"], "PASS")


class ScopeAndStackTests(TempRepoTestCase):
    def test_unrelated_top_level_areas_warn_and_strict_scope_fails(self) -> None:
        self._git("checkout", "-b", "feat/unrelated-areas")
        self._write("CslibFrontier/Crypto/A.lean", "module\npublic section\nend\n")
        self._write("CslibFrontier/GameTheory/B.lean", "module\npublic section\nend\n")
        self._commit("feat: touch two unrelated areas")

        rc_warn, payload_warn = self._run_cli()
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["scope-coherence"]["status"], "WARN")

        rc_fail, payload_fail = self._run_cli("--strict-scope")
        self.assertEqual(rc_fail, 1)
        self.assertEqual(self._check_map(payload_fail)["scope-coherence"]["status"], "FAIL")

    def test_connected_areas_via_import_pass_strict_scope(self) -> None:
        self._git("checkout", "-b", "feat/connected-areas")
        self._write(
            "CslibFrontier/Foundations/Helper.lean",
            "module\npublic section\ntheorem helper : True := trivial\nend\n",
        )
        self._write(
            "CslibFrontier/Crypto/Client.lean",
            "module\nimport CslibFrontier.Foundations.Helper\n"
            "public section\ntheorem client : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): extract Foundations helper and update client")
        rc, payload = self._run_cli("--strict-scope")
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        self.assertEqual(self._check_map(payload)["scope-coherence"]["status"], "PASS")

    def test_malformed_depends_on_and_stack_depth_limit(self) -> None:
        self._git("checkout", "-b", "feat/stack-check")
        self._write("scripts/x.py", "x = 1\n")
        self._commit("chore(scripts): x")

        bad_dep = self._write("../bad_dep.md", "Depends-on: PR 123\n")
        rc_bad, payload_bad = self._run_cli("--body-file", str(bad_dep))
        self.assertEqual(rc_bad, 1)
        self.assertEqual(self._check_map(payload_bad)["scope-coherence"]["status"], "FAIL")

        rc_deep, payload_deep = self._run_cli("--stack-depth", "4")
        self.assertEqual(rc_deep, 1)
        self.assertEqual(self._check_map(payload_deep)["scope-coherence"]["status"], "FAIL")

        # Multiple Depends-on entries are landing-order deps, not open stacked layers.
        many_deps = self._write("../many_dep.md", "Depends-on: #123, #124, #125, #126\n")
        rc_ok, payload_ok = self._run_cli(
            "--body-file", str(many_deps), "--stack-depth", "3", "--strict-scope"
        )
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(self._check_map(payload_ok)["scope-coherence"]["status"], "PASS")


class IdentityAndMarkerTests(TempRepoTestCase):
    def test_identity_hygiene_domain_boundaries_and_anchored_noreply(self) -> None:
        # Valid domains containing disallowed substrings must PASS.
        for addr in (
            "alice@myexample.com",
            "alice@mail.localnews.org",
            "alice@foo.internalmedicine.org",
            "alice@mylocalhost.org",
            "alice@corporate.org",
        ):
            self.assertEqual(
                pf._validate_identity("test", "Alice", addr, require_noreply=False),
                [],
                f"unexpected failure for valid email {addr}",
            )

        # Disallowed domains must FAIL.
        for bad in (
            "dev@localhost.local",
            "dev@sub.example.com",
            "dev@example.org",
            "dev@host.internal",
            "dev@host.invalid",
            "dev@eng.corp.net",
        ):
            self.assertTrue(
                pf._validate_identity("test", "Dev", bad, require_noreply=False),
                f"expected failure for disallowed email {bad}",
            )

        # Anchored --require-noreply must reject spoofing suffixes.
        self.assertTrue(
            pf._validate_identity(
                "test", "Alice", "alice@evilusers.noreply.github.com", require_noreply=True
            )
        )
        self.assertTrue(
            pf._validate_identity(
                "test", "Alice", "alice@sub.users.noreply.github.com", require_noreply=True
            )
        )
        self.assertEqual(
            pf._validate_identity(
                "test", "Alice", "alice@users.noreply.github.com", require_noreply=True
            ),
            [],
        )
        # GitHub web-flow committer is allowed only on committer role, not author.
        self.assertEqual(
            pf._validate_identity(
                "committer",
                "GitHub",
                "noreply@github.com",
                require_noreply=True,
                allow_github_webflow=True,
            ),
            [],
        )
        self.assertTrue(
            pf._validate_identity(
                "author",
                "GitHub",
                "noreply@github.com",
                require_noreply=True,
                allow_github_webflow=False,
            )
        )

    def test_identity_hygiene_cli_rejects_local_and_enforces_noreply(self) -> None:
        self._git("checkout", "-b", "feat/bad-email")
        self._write("scripts/a.py", "a = 1\n")
        self._commit("chore: local email", name="Dev", email="dev@localhost.local")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        self.assertEqual(self._check_map(payload)["identity-hygiene"]["status"], "FAIL")

        self._git("checkout", "main")
        self._git("checkout", "-b", "feat/regular-email")
        self._write("scripts/b.py", "b = 1\n")
        self._commit("chore: regular email", name="Ada", email="ada@math.org")
        rc_ok, _ = self._run_cli()
        self.assertEqual(rc_ok, 0)
        rc_nr, payload_nr = self._run_cli("--require-noreply")
        self.assertEqual(rc_nr, 1)
        self.assertEqual(self._check_map(payload_nr)["identity-hygiene"]["status"], "FAIL")

    def test_conflict_markers_and_forbidden_lean_constructs(self) -> None:
        self._git("checkout", "-b", "feat/markers")
        # Markdown setext underline, docstring `=======`, string literals containing `sorry`,
        # `admit` identifiers, indented `opaque` fields, and `opaque'` must NOT false-positive.
        self._write("docs.md", "Title\n=======\nBody text.\n")
        self._write("scripts/doc_eq.py", '"""Heading\n=======\nBody."""\n')
        self._write(
            "CslibFrontier/Clean.lean",
            "module\n/-! Proved with zero sorry or axiom bypasses. -/\n"
            "-- no native_decide here\n"
            "public section\n"
            'def msg : String := "growth proof contains sorry and native_decide"\n'
            'def raw : String := r#"sorry"#\n'
            "def admit : Nat := 1\n"
            "structure Fields where\n"
            "  opaque : Nat\n"
            "def opaque' : Nat := 0\n"
            "theorem clean_ok : True := trivial\n"
            "end\n",
        )
        self._commit("feat: clean comments, strings, admit, and setext markdown")
        rc_ok, payload_ok = self._run_cli()
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(
            self._check_map(payload_ok)["conflict-and-forbidden-markers"]["status"], "PASS"
        )

        # Now add real forbidden constructs (including check_hygiene opaque variants) & conflicts.
        self._write(
            "CslibFrontier/Bad.lean",
            "module\npublic section\n"
            "axiom bad_ax : False\n"
            "meta opaque bad_op1 : Nat := 0\n"
            "open Nat in opaque bad_op2 : Nat := 0\n"
            "@[simp\n  ]\nopaque bad_op3 : Nat := 0\n"
            "theorem bad_s : True := by sorry\n"
            "theorem bad_nd : 1 = 1 := by native_decide\n"
            "end\n",
        )
        self._write(
            "notes.md",
            "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> main\n",
        )
        self._commit("bad: markers and forbidden lean")
        rc_bad, payload_bad = self._run_cli()
        self.assertEqual(rc_bad, 1)
        m = self._check_map(payload_bad)["conflict-and-forbidden-markers"]
        self.assertEqual(m["status"], "FAIL")
        joined = "\n".join(m["details"])
        for expected in ("conflict marker", "sorry", "native_decide", "axiom", "opaque"):
            self.assertIn(expected, joined)
        self.assertEqual(sum(1 for d in m["details"] if "opaque" in d), 3)

    def test_unterminated_comment_reports_fail_without_crashing(self) -> None:
        self._git("checkout", "-b", "feat/unterminated")
        self._write(
            "CslibFrontier/Broken.lean",
            "<<<<<<< HEAD\n/- unclosed comment\n=======\n>>>>>>> main\n",
        )
        self._commit("bad: conflict splitting comment")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        m = self._check_map(payload)["conflict-and-forbidden-markers"]
        self.assertEqual(m["status"], "FAIL")
        joined = "\n".join(m["details"])
        self.assertIn("conflict marker", joined)
        self.assertIn("unterminated comment or string", joined)

    def test_diff_parsing_under_mnemonic_prefix_quotepath_and_plus_plus_lines(self) -> None:
        self._git("config", "diff.mnemonicPrefix", "true")
        self._git("config", "core.quotepath", "true")
        self._git("checkout", "-b", "feat/unicode-diff")
        self._write(
            "CslibFrontier/Café.lean",
            "module\n-- ++ b/Fake.lean\npublic section\n"
            "theorem bad : True := by sorry\nend\n",
        )
        self._commit("feat: non-ASCII path under mnemonicPrefix")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1, json.dumps(payload, indent=2))
        m = self._check_map(payload)["conflict-and-forbidden-markers"]
        self.assertEqual(m["status"], "FAIL")
        self.assertTrue(any("sorry" in d for d in m["details"]))

    def test_operational_errors_exit_2_and_non_utf8_diff_does_not_crash(self) -> None:
        self._git("checkout", "-b", "feat/binary-bytes")
        self._write_bytes("data.bin", b"hello \xff world\n")
        self._commit("chore: non-UTF-8 byte in tracked file")

        rc_ok, payload = self._run_cli()
        self.assertEqual(rc_ok, 0, json.dumps(payload, indent=2))

        bad_body = self._write_bytes("../bad_utf8.md", b"\xff\xfe invalid utf-8")
        proc_body = self._run_raw_cli("--body-file", str(bad_body))
        self.assertEqual(proc_body.returncode, 2)
        self.assertIn("pr_preflight: error:", proc_body.stderr)

        proc_out = self._run_raw_cli("--output", str(self.repo))
        self.assertEqual(proc_out.returncode, 2)
        self.assertIn("pr_preflight: error:", proc_out.stderr)

        proc_depth = self._run_raw_cli("--stack-depth", "0")
        self.assertEqual(proc_depth.returncode, 2)


class DiffAndAdvisoryUnitTests(unittest.TestCase):
    def test_added_line_numbers_handles_plus_plus_lines_and_deleted_files(self) -> None:
        diff = (
            "diff --git a/CslibFrontier/A.lean b/CslibFrontier/A.lean\n"
            "--- /dev/null\n"
            "+++ b/CslibFrontier/A.lean\n"
            "@@ -0,0 +1,4 @@\n"
            "+line1\n"
            "+++ line2\n"
            "+++ b/Fake.lean\n"
            "+theorem t : True := trivial\n"
            "diff --git a/CslibFrontier/Old.lean b/CslibFrontier/Old.lean\n"
            "--- a/CslibFrontier/Old.lean\n"
            "+++ /dev/null\n"
            "@@ -1,2 +0,0 @@\n"
            "-old1\n"
            "-old2\n"
            "diff --git a/scripts/b.py b/scripts/b.py\n"
            "--- /dev/null\n"
            "+++ b/scripts/b.py\n"
            "@@ -0,0 +1,1 @@\n"
            "+x = 1\n"
        )
        parsed = pf._added_line_numbers_by_file(diff)
        self.assertEqual(parsed["CslibFrontier/A.lean"], {1, 2, 3, 4})
        self.assertNotIn("Fake.lean", parsed)
        self.assertNotIn("CslibFrontier/Old.lean", parsed)
        self.assertEqual(parsed["scripts/b.py"], {1})
        self.assertEqual(pf._count_added_lean_lines(diff, ROOT, ()), 4)

    def test_advisory_has_findings_multiples_of_10_and_hub_impact(self) -> None:
        self.assertFalse(
            pf._advisory_has_findings(
                "proof-lengths",
                "### Long-proof notice (advisory)\n\n"
                "0 added or lengthened proofs over 60 lines.\n",
            )
        )
        for n in (1, 10, 20, 30, 100):
            self.assertTrue(
                pf._advisory_has_findings(
                    "proof-lengths",
                    f"### Long-proof notice (advisory)\n\n"
                    f"{n} added or lengthened proofs over 60 lines.\n",
                ),
                f"expected WARN for {n} long proofs",
            )
        per_file_out = (
            "### Long-proof notice (advisory)\n\n"
            "0 added or lengthened proofs over 60 lines.\n\n"
            "### Per-file proof-body summary (advisory)\n\n"
            "Net proof-body lines across 1 changed file(s): 0 -> 120 (+120)\n"
        )
        self.assertTrue(pf._advisory_has_findings("proof-lengths", per_file_out))
        self.assertIn(
            "Net proof-body lines",
            pf._advisory_summary_line("proof-lengths", per_file_out),
        )

        self.assertFalse(
            pf._advisory_has_findings(
                "hub-impact",
                "No modified library modules exceed 50 transitive importers.\n",
            )
        )
        self.assertTrue(
            pf._advisory_has_findings(
                "hub-impact",
                "hub-impact: CslibFrontier/Foo.lean has 80 transitive importers.\n",
            )
        )
        self.assertTrue(
            pf._advisory_has_findings(
                "hub-impact",
                "heavy-leaf-import: CslibFrontier/Foo.lean adds cross-topic public import.\n",
            )
        )


class RepoCheckPlanningAndRenderingTests(unittest.TestCase):
    def test_plan_repo_checks_triggers_operator_manual_only_when_manual_changes(self) -> None:
        snap_lib = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="0" * 40,
            head_ref=None,
            branch="feat/demo",
            is_dirty=False,
            commits=(),
            added=("CslibFrontier/Demo/X.lean",),
            modified=(),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        specs_lib = pf.plan_repo_checks(ROOT, snap_lib)
        names_lib = [s.name for s in specs_lib]
        self.assertIn("hygiene-added-lines", names_lib)
        self.assertIn("root-namespaces", names_lib)
        self.assertIn("changed-files", names_lib)
        self.assertIn("encoding-readability", names_lib)
        self.assertIn("hub-impact", names_lib)
        self.assertIn("proof-lengths", names_lib)
        self.assertIn("results-registry", names_lib)
        self.assertIn("bib-sources", names_lib)
        self.assertNotIn("operator-manual", names_lib)
        self.assertNotIn("foundations-layering", names_lib)
        # Child --base flags receive resolved merge_base SHA.
        by_name = {s.name: s for s in specs_lib}
        self.assertIn("0" * 40, by_name["root-namespaces"].cmd)

        snap_manual = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="0" * 40,
            head_ref=None,
            branch="doc/manual",
            is_dirty=False,
            commits=(),
            added=(),
            modified=("manual/index.md",),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        names_manual = [s.name for s in pf.plan_repo_checks(ROOT, snap_manual)]
        self.assertEqual(names_manual, ["operator-manual"])

    def test_plan_repo_checks_under_head_forwards_ref_and_skips_wt_only_scripts(self) -> None:
        snap_head = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="1" * 40,
            head_ref="feat/demo",
            branch="feat/demo",
            is_dirty=False,
            commits=(),
            added=("CslibFrontier/Demo/X.lean",),
            modified=(),
            deleted=(),
            untracked=(),
            diff_text="",
            head_sha="2" * 40,
        )
        specs = {s.name: s for s in pf.plan_repo_checks(ROOT, snap_head)}
        self.assertIn("hygiene-changed", specs)
        self.assertIsNotNone(specs["hygiene-changed"].skip_reason)
        self.assertIsNotNone(specs["root-namespaces"].skip_reason)
        for ref_check in ("hub-impact", "proof-lengths"):
            self.assertIsNone(specs[ref_check].skip_reason)
            self.assertIn("--ref", specs[ref_check].cmd)
            self.assertIn("2" * 40, specs[ref_check].cmd)
        results = pf.run_repo_checks(ROOT, [specs["hygiene-changed"]], jobs=1)
        self.assertEqual(results[0].status, "SKIP")

    def test_markdown_and_json_rendering_include_table_findings_and_disclaimer(self) -> None:
        snap = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="abcdef1234567890",
            head_ref=None,
            branch="feat/test",
            is_dirty=False,
            commits=(),
            added=("scripts/pr_preflight.py",),
            modified=(),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        results = [
            pf.CheckResult("branch-sanity", "PASS", 0.02, "1 commit, 1 file"),
            pf.CheckResult("identity-hygiene", "FAIL", 0.01, "1 issue", ("bad email",)),
        ]
        md = pf.render_markdown(snap, results, 0.03)
        self.assertIn("PR Preflight Check: **FAIL**", md)
        self.assertIn("| `branch-sanity` | **PASS** |", md)
        self.assertIn("#### Findings", md)
        self.assertIn("bad email", md)
        self.assertIn("lake build", md)
        self.assertIn("lake lint", md)

        payload = pf.render_json_payload(snap, results, 0.03)
        self.assertIn("lake build", payload["disclaimer"])
        self.assertIn("lake lint", payload["disclaimer"])

        help_text = pf.build_parser().format_help()
        self.assertIn("lake build", help_text)
        self.assertIn("lake lint", help_text)
        self.assertFalse(hasattr(pf, "resolve_merge_base"))

    def test_json_errors_and_silent_failure_reporting(self) -> None:
        json_spec = pf.RepoCheckSpec(
            name="operator-manual",
            cmd=(
                sys.executable,
                "-c",
                'import json, sys; '
                'print(json.dumps({"status": "fail", "excerpts": list(range(30)), '
                '"errors": ["Broken anchor #L99"]})); sys.exit(1)',
            ),
        )
        res_json = pf._run_repo_check(ROOT, json_spec)
        self.assertEqual(res_json.status, "FAIL")
        self.assertIn("Broken anchor #L99", res_json.summary)
        self.assertIn("Broken anchor #L99", res_json.details)

        silent_spec = pf.RepoCheckSpec(
            name="silent-fail",
            cmd=(sys.executable, "-c", "import sys; sys.exit(3)"),
        )
        res_silent = pf._run_repo_check(ROOT, silent_spec)
        self.assertEqual(res_silent.status, "FAIL")
        self.assertEqual(res_silent.summary, "exited with status 3")


class RoundTwoRegressionTests(TempRepoTestCase):
    def test_diff_parsing_under_color_always_configs(self) -> None:
        self._git("config", "color.diff", "always")
        self._git("config", "color.ui", "always")
        self._git("checkout", "-b", "feat/colored-diff")
        self._write(
            "CslibFrontier/BadColor.lean",
            "module\npublic section\ntheorem bad : True := by sorry\nend\n",
        )
        self._write(
            "notes.md",
            "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> main\n",
        )
        self._commit("feat: colored diff regression")
        snap = pf.collect_diff_snapshot(self.repo, "main")
        self.assertGreater(pf._count_added_lean_lines(snap.diff_text, self.repo, ()), 0)
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1, json.dumps(payload, indent=2))
        m = self._check_map(payload)["conflict-and-forbidden-markers"]
        self.assertEqual(m["status"], "FAIL")
        joined = "\n".join(m["details"])
        self.assertIn("sorry", joined)
        self.assertIn("conflict marker", joined)

    def test_working_tree_symlinks_outside_root_are_ignored(self) -> None:
        ext = Path(self._tmp.name) / "outside_secret.lean"
        ext.write_text(
            "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> main\n"
            "theorem leak : True := by sorry\n",
            encoding="utf-8",
        )
        self._git("checkout", "-b", "feat/symlinks")
        tracked_link = self.repo / "CslibFrontier" / "TrackedLink.lean"
        tracked_link.parent.mkdir(parents=True, exist_ok=True)
        os.symlink(ext, tracked_link)
        self._commit("chore: add tracked symlink")
        untracked_link = self.repo / "CslibFrontier" / "UntrackedLink.lean"
        os.symlink(ext, untracked_link)

        snap = pf.collect_diff_snapshot(self.repo, "main")
        corpus = pf._searchable_diff_corpus(self.repo, snap)
        self.assertNotIn("theorem leak", corpus)
        self.assertEqual(
            pf._count_added_lean_lines(snap.diff_text, self.repo, snap.untracked), 1
        )
        markers = pf.check_conflict_and_forbidden_markers(self.repo, snap)
        self.assertEqual(markers.status, "PASS", markers)

        specs = {s.name: s for s in pf.plan_repo_checks(self.repo, snap)}
        self.assertNotIn("hygiene-changed", specs)

    def test_changed_doc_and_config_files_retained_and_basenames_deduplicated(self) -> None:
        cases = (
            ("policy/review.md", "policy/review.md"),
            ("CslibFrontierTests/Axioms.lean", "CslibFrontierTests/Axioms.lean"),
            ("ROADMAP.md", "ROADMAP.md"),
            ("lakefile.toml", "lakefile.toml"),
        )
        for idx, (rel, mention) in enumerate(cases):
            self._git("checkout", "main")
            self._git("checkout", "-b", f"doc/changed-{idx}")
            self._write(
                rel,
                "See CslibFrontier/Crypto/A.lean and CslibFrontier/Crypto/B.lean.\n",
            )
            self._commit(f"doc: update {rel}")
            body = self._write(
                f"../body_{idx}.md",
                f"Updates `{mention}` to reference `CslibFrontier/Crypto/A.lean` "
                f"and `CslibFrontier/Crypto/B.lean`.\n",
            )
            rc, payload = self._run_cli("--body-file", str(body))
            self.assertEqual(rc, 0, f"{rel}: {json.dumps(payload, indent=2)}")
            align = self._check_map(payload)["body-diff-alignment"]
            self.assertEqual(align["status"], "PASS", f"{rel}: {align}")

        # Citing one absent file by both full path and bare basename must not double-count.
        self._git("checkout", "main")
        self._git("checkout", "-b", "feat/dedup-basename")
        self._write("scripts/ok.py", "x = 1\n")
        self._commit("chore(scripts): add ok")
        dup_body = self._write(
            "../dup_body.md",
            "Mentions `CslibFrontier/Crypto/Absent.lean` (`Absent.lean`).\n",
        )
        rc_dup, payload_dup = self._run_cli("--body-file", str(dup_body))
        self.assertEqual(rc_dup, 0, json.dumps(payload_dup, indent=2))
        align_dup = self._check_map(payload_dup)["body-diff-alignment"]
        self.assertEqual(align_dup["status"], "WARN", align_dup)
        self.assertIn("0/1 referenced files", align_dup["summary"])

    def test_non_toplevel_root_and_empty_head_exit_2(self) -> None:
        self._git("checkout", "-b", "feat/subdir-check")
        self._write(
            "CslibFrontier/Bad.lean",
            "module\npublic section\ntheorem bad : True := by sorry\nend\n",
        )
        subdir = self.repo / "sub"
        subdir.mkdir()
        (subdir / "keep.txt").write_text("hi\n", encoding="utf-8")
        self._commit("feat: bad lean + sub")

        proc_sub = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--root",
                str(subdir),
                "--base",
                "main",
                "--skip-repo-checks",
                "--json",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_sub.returncode, 2)
        self.assertIn("pr_preflight: error:", proc_sub.stderr)

        proc_empty_head = self._run_raw_cli("--head", "")
        self.assertEqual(proc_empty_head.returncode, 2)
        self.assertIn("pr_preflight: error:", proc_empty_head.stderr)

    def test_nested_qpass_stripping_trailing_dot_email_and_us_in_subject(self) -> None:
        body = (
            "## Summary\n\nAdds `foo_bar`.\n\n"
            "## Validation\n\n"
            "Quality pass:\n\n"
            "### Nested Validation Subsection\n\n"
            "Mentions `never_in_diff_sym`.\n\n"
            "**Quality pass**:\n"
            "- Q1: mentions `also_ignored_sym`.\n"
        )
        stripped = pf._strip_boilerplate_sections(body)
        self.assertIn("foo_bar", stripped)
        self.assertNotIn("never_in_diff_sym", stripped)
        self.assertNotIn("also_ignored_sym", stripped)

        for bad_dot in (
            "alice@example.com.",
            "alice@host.internal.",
            "alice@a..b",
            "alice@.example.org",
        ):
            self.assertTrue(
                pf._validate_identity("test", "Alice", bad_dot, require_noreply=False),
                f"expected failure for malformed domain {bad_dot}",
            )

        self._git("checkout", "-b", "feat/us-subject")
        self._write("scripts/us.py", "x = 1\n")
        self._commit(
            "chore: subject\x1fwith unit separator",
            name="Dev",
            email="dev@localhost.local",
        )
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        self.assertEqual(self._check_map(payload)["identity-hygiene"]["status"], "FAIL")

        # 0-commit --head identity check must not claim it verified git config.
        snap_zero = pf.collect_diff_snapshot(self.repo, "main", head_ref="main")
        id_res = pf.check_identity_hygiene(self.repo, snap_zero)
        self.assertNotIn("git config", id_res.summary)


if __name__ == "__main__":
    unittest.main()
