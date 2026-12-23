#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for scripts/pr_preflight.py."""

from __future__ import annotations

import dataclasses
import json
import os
from pathlib import Path
import re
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
        self.assertEqual(checks["quality-pass"]["status"], "SKIP")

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
    def test_placeholder_qpass_warns_on_library_pr(self) -> None:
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
        self.assertEqual(rc, 0)
        qp = self._check_map(payload)["quality-pass"]
        self.assertEqual(qp["status"], "WARN")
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
        for path in ("results/README.md", "CslibFrontier/Crypto/AGENTS.md"):
            snap = dataclasses.replace(snap_manual, modified=(path,))
            self.assertIn("operator-manual",
                          [s.name for s in pf.plan_repo_checks(ROOT, snap)], path)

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


class ConsolidatedPreflightFeatureTests(TempRepoTestCase):
    def test_proof_lengths_highlights_over_100_and_untracked_advisory(self) -> None:
        sample_stdout = (
            "### Long-proof notice (advisory)\n\n"
            "2 added or lengthened proofs over 60 lines.\n\n"
            "- 145 lines: `Cslib.Demo.hugeThm` (CslibFrontier/Demo.lean:42)\n"
            "- 78 lines: `Cslib.Demo.midThm` (CslibFrontier/Demo.lean:210)\n\n"
            "### Single-use private proof-split notice (advisory)\n\n"
            "- 55 lines (122 combined with 2 single-use `private` helpers: "
            "`p1` 34L, `p2` 33L; crosses >60, >100): "
            "`Cslib.Demo.splitHeavy` (CslibFrontier/Demo.lean:310)\n"
        )
        hl = pf.parse_proof_lengths_highlights(sample_stdout)
        self.assertEqual(len(hl["standalone_over_100"]), 1)
        self.assertEqual(hl["standalone_over_100"][0]["lines"], 145)
        self.assertEqual(len(hl["private_splits_over_100"]), 1)
        self.assertEqual(hl["private_splits_over_100"][0]["combined_lines"], 122)

        spec = pf.RepoCheckSpec(
            name="proof-lengths",
            cmd=(sys.executable, "-c", f"print({sample_stdout!r})"),
            advisory=True,
            extra_advisories=("Untracked Lean file(s) ignored; run `git add -N`.",),
        )
        res = pf._run_repo_check(ROOT, spec)
        self.assertEqual(res.status, "WARN")
        self.assertIn("1 standalone >100L", res.summary)
        self.assertIn("1 private-split >100L", res.summary)
        self.assertTrue(res.details[0].startswith("[>100L standalone] "))
        self.assertTrue(res.details[1].startswith("[>100L private-split] "))
        self.assertTrue(any("git add -N" in d for d in res.details))

        snap = pf.DiffSnapshot(
            "main", "0" * 40, None, "feat/demo", False, (), (), (), (), (), ""
        )
        payload = pf.render_json_payload(snap, [res], 0.1, strict=True)
        self.assertFalse(payload["passed"])
        self.assertTrue(payload["strict"])
        self.assertEqual(len(payload["highlights"]["standalone_proofs_over_100"]), 1)
        self.assertEqual(len(payload["highlights"]["private_split_chains_over_100"]), 1)

    def test_proof_lengths_preserves_secondary_notices_with_mid_and_untracked(self) -> None:
        combined_stdout = (
            "### Compression-pass target (> 100 lines, advisory)\n\n"
            "1 added or lengthened proofs over 100 lines.\n\n"
            "- 102 lines: `Cslib.Demo.crossed100` (CslibFrontier/Demo.lean:15) "
            "[file proof lines: 99 -> 102, +3]\n\n"
            "### Long-proof notice (advisory)\n\n"
            "1 added or lengthened proofs over 60 lines.\n\n"
            "- 75 lines: `Cslib.Demo.midThm` (CslibFrontier/Demo.lean:140)\n\n"
            "### Long unnamed example proofs (advisory)\n\n"
            "1 added or lengthened unnamed `example` proof(s) over 60 lines.\n\n"
            "- 68 lines: `example` (CslibFrontier/Demo.lean:240)\n\n"
            "### Semicolon-packing notice (advisory)\n\n"
            "1 added or modified proof(s) use sequential `;`-packing.\n\n"
            "- 48 lines (~72 unpacked, packed `;`: 24; crosses >60): "
            "`Cslib.Demo.packedThm` (CslibFrontier/Demo.lean:320)\n\n"
            "### Per-file proof-body summary (advisory)\n\n"
            "Net proof-body lines across 1 changed file(s): 0 -> 210 (+210); "
            "1 file(s) adding > 150 lines.\n\n"
            "| File | Proof lines (before -> after) | Delta |\n"
            "|---|---|---|\n"
            "| `CslibFrontier/Demo.lean` | 0 -> 210 | +210 |\n"
        )
        spec = pf.RepoCheckSpec(
            name="proof-lengths",
            cmd=(sys.executable, "-c", f"print({combined_stdout!r})"),
            advisory=True,
            extra_advisories=("Untracked Lean file(s) ignored; run `git add -N`.",),
        )
        res = pf._run_repo_check(ROOT, spec)
        self.assertEqual(res.status, "WARN")
        for expected in (
            "1 standalone >100L",
            "1 proof(s) 61-100L",
            "1 semicolon-packed proof(s)",
            "1 long unnamed example(s)",
            "per-file proof-body summary",
            "untracked Lean file(s) ignored",
        ):
            self.assertIn(expected, res.summary)
        joined = "\n".join(res.details)
        for marker in (
            "[>100L standalone]",
            "[61-100L]",
            "[semicolon-packing]",
            "[long-example]",
            "[per-file summary]",
            "git add -N",
        ):
            self.assertIn(marker, joined)

        # Also verify secondary notices survive when Long-proof notice is 0 and untracked exists.
        zero_plus_semi = (
            "### Long-proof notice (advisory)\n\n"
            "0 added or lengthened proofs over 60 lines.\n\n"
            "### Semicolon-packing notice (advisory)\n\n"
            "- 45 lines (~70 unpacked, packed `;`: 25; crosses >60): "
            "`Cslib.Demo.onlyPacked` (CslibFrontier/Demo.lean:10)\n"
        )
        spec2 = pf.RepoCheckSpec(
            name="proof-lengths",
            cmd=(sys.executable, "-c", f"print({zero_plus_semi!r})"),
            advisory=True,
            extra_advisories=("Untracked Lean file(s) ignored; run `git add -N`.",),
        )
        res2 = pf._run_repo_check(ROOT, spec2)
        self.assertEqual(res2.status, "WARN")
        self.assertIn("1 semicolon-packed proof(s)", res2.summary)
        self.assertIn("untracked Lean file(s) ignored", res2.summary)
        self.assertTrue(any("[semicolon-packing]" in d for d in res2.details))
        self.assertTrue(any("git add -N" in d for d in res2.details))

    def test_entries_split_advisory_and_strict_mode(self) -> None:
        self._git("checkout", "-b", "feat/mixed-entries")
        self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\ntheorem demo_ok : True := trivial\nend\n",
        )
        self._write("CslibFrontierResults/Entries/Demo.lean", "-- entry\n")
        self._commit("feat: mix library and entries")
        body = self._write(
            "../body_entries.md",
            "Adds `demo_ok` in `CslibFrontier/Demo.lean` and "
            "`CslibFrontierResults/Entries/Demo.lean`.\n\n" + VALID_QPASS,
        )

        # Optional splitting advice is non-blocking: PASS even under --strict.
        rc_strict_ok, data_ok = self._run_cli("--body-file", str(body), "--strict")
        self.assertEqual(rc_strict_ok, 0, json.dumps(data_ok, indent=2))
        self.assertTrue(data_ok["passed"])
        scope = self._check_map(data_ok)["scope-coherence"]
        self.assertEqual(scope["status"], "PASS")
        self.assertIn("CslibFrontierResults/Entries/", scope["summary"])
        self.assertTrue(any("CslibFrontierResults/Entries/" in d for d in scope["details"]))
        self.assertTrue(data_ok["highlights"]["mixed_entries_advisory"])

        md_proc = self._run_raw_cli("--body-file", str(body), "--strict")
        self.assertEqual(md_proc.returncode, 0, md_proc.stdout + md_proc.stderr)
        self.assertIn("#### Advisory notes (non-blocking)", md_proc.stdout)
        self.assertIn("CslibFrontierResults/Entries/", md_proc.stdout)

        # A genuine WARN (dirty working tree) still fails under --strict.
        self._write("notes.md", "wip\n")
        rc_warn, data_warn = self._run_cli("--body-file", str(body))
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(data_warn)["branch-sanity"]["status"], "WARN")
        rc_strict_fail, data_strict = self._run_cli("--body-file", str(body), "--strict")
        self.assertEqual(rc_strict_fail, 1)
        self.assertFalse(data_strict["passed"])

    def test_uncommitted_library_file_accepts_plain_prose(self) -> None:
        self._git("checkout", "-b", "feat/uncommitted-lib")
        self._write(
            "CslibFrontier/Uncommitted.lean",
            "module\npublic section\ntheorem wip : True := trivial\nend\n",
        )
        body = self._write("../no_qpass.md", "Adds `wip` in `CslibFrontier/Uncommitted.lean`.\n")
        rc, payload = self._run_cli("--body-file", str(body))
        self.assertEqual(rc, 0)
        self.assertEqual(self._check_map(payload)["quality-pass"]["status"], "SKIP")
        rc, payload = self._run_cli("--require-body")
        self.assertEqual(rc, 1)
        self.assertEqual(self._check_map(payload)["quality-pass"]["status"], "FAIL")

    def test_pr_names_planned_with_body_file_and_stdin(self) -> None:
        self._git("checkout", "-b", "feat/pr-names")
        self._write(
            "scripts/check_pr_names.py",
            "#!/usr/bin/env python3\nimport sys\nfrom pathlib import Path\n"
            "assert '--strict' not in sys.argv and '--file' in sys.argv\n"
            "body = Path(sys.argv[sys.argv.index('--file') + 1]).read_text()\n"
            "if 'bogus_thm' in body:\n"
            "    print('### PR description names (advisory)\\n\\n"
            "Checked 2 backticked names against `abc`; 1 is not declared there:\\n\\n"
            "- `bogus_thm`: not found in any source file\\n')\n"
            "elif 'removed_thm' in body:\n"
            "    print('### PR description names (advisory)\\n\\n"
            "Checked 1 backticked names against `abc`; 1 is not declared there:\\n\\n"
            "- `removed_thm`: declared at the base `abc`, not at the head "
            "(removed or renamed here)\\n')\n"
            "else:\n"
            "    print('### PR description names (advisory)\\n\\n"
            "All 1 backticked names in the description are declared at `abc`.\\n')\n",
        )
        self._write("notes.md", "Mentions `demo`.\n")
        self._commit("chore: stub check_pr_names")

        # 1. Without `.lake/packages`, pr-names skips cleanly (fast, no false FAIL).
        proc_skip = subprocess.run(
            [
                sys.executable, "-B", str(SCRIPT),
                "--root", str(self.repo), "--base", "main", "--body-file", "-", "--json",
            ],
            input="Updates `notes.md` and mentions `bogus_thm`.\n",
            capture_output=True, text=True,
        )
        self.assertEqual(proc_skip.returncode, 0, proc_skip.stdout + proc_skip.stderr)
        skip_check = self._check_map(json.loads(proc_skip.stdout))["pr-names"]
        self.assertEqual(skip_check["status"], "SKIP")
        self.assertIn(".lake/packages", skip_check["summary"])

        # 2. With `.lake/packages`, runs as advisory check: PASS on clean & removed-only,
        #    WARN in default mode on unexplained names, FAIL under --strict.
        (self.repo / ".lake/packages").mkdir(parents=True)
        for text, expected_status in (
            ("Updates `notes.md`.\n", "PASS"),
            ("Removes `removed_thm` in `notes.md`.\n", "PASS"),
        ):
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--root", str(self.repo), "--base", "main", "--body-file", "-", "--json",
                ],
                input=text, capture_output=True, text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertEqual(
                self._check_map(json.loads(proc.stdout))["pr-names"]["status"],
                expected_status,
            )

        body_bad = self._write("../bad_names.md", "Mentions `bogus_thm` in `notes.md`.\n")
        for extra_flags, exp_rc, exp_passed in (([], 0, True), (["--strict"], 1, False)):
            proc_bad = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT),
                    "--root", str(self.repo), "--base", "main",
                    "--body-file", str(body_bad), "--json", *extra_flags,
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(proc_bad.returncode, exp_rc, proc_bad.stdout + proc_bad.stderr)
            payload_bad = json.loads(proc_bad.stdout)
            self.assertEqual(payload_bad["passed"], exp_passed)
            self.assertEqual(self._check_map(payload_bad)["pr-names"]["status"], "WARN")

    def test_with_lean_freshness_gating_and_skip_classification(self) -> None:
        self._git("checkout", "-b", "feat/with-lean")
        lean_file = self._write(
            "CslibFrontier/Demo.lean",
            "module\npublic section\ntheorem ok : True := trivial\nend\n",
        )
        for name in (
            "proof_lengths.py",
            "proof_copies.py",
            "parallel_defs.py",
            "frontier_lint.py",
            "FrontierLint.lean",
        ):
            self._write(f"scripts/{name}", "# stub\n")
        self._commit("feat: add demo")

        # Mutually exclusive with --skip-repo-checks.
        bad = self._run_raw_cli("--with-lean")
        self.assertEqual(bad.returncode, 2)

        snap = pf.collect_diff_snapshot(self.repo, "main")
        # 1. Missing .lake/build => compiled checks skip cleanly; proof-copies stays runnable.
        specs_missing = {
            s.name: s for s in pf.plan_repo_checks(self.repo, snap, with_lean=True)
        }
        self.assertIsNone(specs_missing["proof-copies"].skip_reason)
        for name in (
            "parallel-defs",
            "parallel-theorems",
            "frontier-lint-tactics",
            "frontier-lint-dead-code",
            "frontier-lint-pure-imports",
            "frontier-lint-projections",
        ):
            self.assertIsNotNone(specs_missing[name].skip_reason, name)

        # 2. Stale .olean older than edited .lean => still skipped (never audits stale outputs).
        (self.repo / ".lake/packages").mkdir(parents=True)
        olean = self.repo / ".lake/build/lib/lean/CslibFrontier/Demo.olean"
        ilean = self.repo / ".lake/build/lib/lean/CslibFrontier/Demo.ilean"
        fl_bin = self.repo / ".lake/build/bin/frontier_lint"
        olean.parent.mkdir(parents=True)
        fl_bin.parent.mkdir(parents=True)
        olean.write_bytes(b"old")
        ilean.write_bytes(b"old")
        fl_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        os.chmod(fl_bin, 0o755)
        old_ts = lean_file.stat().st_mtime - 60
        os.utime(olean, (old_ts, old_ts))
        os.utime(ilean, (old_ts, old_ts))

        specs_stale = {s.name: s for s in pf.plan_repo_checks(self.repo, snap, with_lean=True)}
        self.assertIn("stale", specs_stale["parallel-defs"].skip_reason or "")
        self.assertIn("stale", specs_stale["frontier-lint-dead-code"].skip_reason or "")

        # 3. Fresh outputs + fresh executable frontier_lint => all 7 checks runnable.
        fresh_ts = max(
            lean_file.stat().st_mtime,
            (self.repo / "scripts/FrontierLint.lean").stat().st_mtime,
        ) + 10
        os.utime(olean, (fresh_ts, fresh_ts))
        os.utime(ilean, (fresh_ts, fresh_ts))
        os.utime(fl_bin, (fresh_ts, fresh_ts))

        specs_fresh = {s.name: s for s in pf.plan_repo_checks(self.repo, snap, with_lean=True)}
        self.assertIsNone(specs_fresh["parallel-defs"].skip_reason)
        self.assertIn("--no-build-check", specs_fresh["parallel-defs"].cmd)
        self.assertIn("--theorems", specs_fresh["parallel-theorems"].cmd)
        self.assertIn("--no-build-check", specs_fresh["parallel-theorems"].cmd)
        for fl_name in (
            "frontier-lint-tactics",
            "frontier-lint-dead-code",
            "frontier-lint-pure-imports",
            "frontier-lint-projections",
        ):
            self.assertIsNone(specs_fresh[fl_name].skip_reason, fl_name)

        # 4. Untracked Lean file without fresh .olean (or with stale .olean.server sidecar)
        #    triggers freshness skip.
        untracked_lean = self._write("CslibFrontier/Untracked.lean", "module\n")
        snap_untracked = pf.collect_diff_snapshot(self.repo, "main")
        specs_untracked = {
            s.name: s for s in pf.plan_repo_checks(self.repo, snap_untracked, with_lean=True)
        }
        self.assertIn("untracked", specs_untracked["parallel-defs"].skip_reason or "")
        self.assertTrue(specs_untracked["proof-lengths"].extra_advisories)

        u_olean = self.repo / ".lake/build/lib/lean/CslibFrontier/Untracked.olean"
        u_server = Path(f"{u_olean}.server")
        u_private = Path(f"{u_olean}.private")
        u_olean.write_bytes(b"ok")
        u_server.write_bytes(b"stale")
        u_private.write_bytes(b"ok")
        u_fresh = untracked_lean.stat().st_mtime + 10
        u_old = untracked_lean.stat().st_mtime - 60
        os.utime(u_olean, (u_fresh, u_fresh))
        os.utime(u_server, (u_old, u_old))
        os.utime(u_private, (u_fresh, u_fresh))
        specs_sidecar = {
            s.name: s for s in pf.plan_repo_checks(self.repo, snap_untracked, with_lean=True)
        }
        self.assertIn("untracked", specs_sidecar["parallel-defs"].skip_reason or "")
        os.utime(u_server, (u_fresh, u_fresh))
        specs_sidecar_ok = {
            s.name: s for s in pf.plan_repo_checks(self.repo, snap_untracked, with_lean=True)
        }
        self.assertIsNone(specs_sidecar_ok["parallel-defs"].skip_reason)

        # 5. Anchored skip detection distinguishes real skip banners from stray `skipped:` text,
        #    and disclaimer adjusts when with_lean=True.
        skip_spec = pf.RepoCheckSpec(
            name="parallel-theorems",
            cmd=(sys.executable, "-c", "print('Duplicate-statement notice skipped: stale.')"),
            advisory=True,
        )
        self.assertEqual(pf._run_repo_check(ROOT, skip_spec).status, "SKIP")
        finding_with_word = pf.RepoCheckSpec(
            name="frontier-lint-tactics",
            cmd=(sys.executable, "-c", "print('### Finding\\n- note: skipped: 1 line')"),
            advisory=True,
        )
        self.assertEqual(pf._run_repo_check(ROOT, finding_with_word).status, "WARN")
        md_lean = pf.render_markdown(snap, [], 0.1, with_lean=True)
        self.assertIn("freshness-gated compiled checks", md_lean)
        js_lean = pf.render_json_payload(snap, [], 0.1, with_lean=True)
        self.assertEqual(js_lean["disclaimer"], pf.PREFLIGHT_WITH_LEAN_DISCLAIMER)
        js_src = pf.render_json_payload(snap, [], 0.1, with_lean=False)
        self.assertEqual(js_src["disclaimer"], pf.PREFLIGHT_DISCLAIMER)


class LeanSurfaceMetaAndLinkTests(TempRepoTestCase):
    def test_timem_forbidden_tokens_blocked_on_added_lines_only(self) -> None:
        self._write(
            "CslibFrontier/Algorithms/Cost.lean",
            "module\n-- TimeM in a comment is fine\npublic section\n"
            "theorem ok : True := trivial\nend\n",
        )
        self._commit("feat: base cost")
        self._git("checkout", "-b", "feat/timem-check")
        self._write(
            "CslibFrontier/Algorithms/Cost.lean",
            "module\n-- TimeM in a comment is fine\npublic section\n"
            "theorem ok : True := trivial\n"
            "def bad : Nat := TimeM.pure 0\n"
            "end\n",
        )
        self._commit("feat: add TimeM use")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        chk = self._check_map(payload)["conflict-and-forbidden-markers"]
        self.assertEqual(chk["status"], "FAIL")
        self.assertTrue(any("TimeM" in d for d in chk["details"]), chk["details"])

    def test_public_tactic_import_and_undocumented_import_all_warn(self) -> None:
        self._git("checkout", "-b", "feat/tactic-import")
        self._write(
            "CslibFrontier/Algorithms/Demo.lean",
            "module\n"
            "public import Mathlib.Tactic.Ring\n"
            "public import CslibFrontier.Tactic.WramOmega\n"
            "public import Mathlib.Tactic.Linarith -- shake: keep\n"
            "import all CslibFrontier.Foundations.Internal\n"
            "-- needs private helper for bridge\n"
            "import all CslibFrontier.Foundations.Documented\n"
            "public section\ntheorem demo : True := trivial\nend\n",
        )
        # Files under CslibFrontier/Tactic/ are exempt from pure-tactic import checks.
        self._write(
            "CslibFrontier/Tactic/Helper.lean",
            "module\npublic import Mathlib.Tactic.Ring\n"
            "public section\ntheorem ok : True := trivial\nend\n",
        )
        self._commit("feat: imports test")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 0)
        chk = self._check_map(payload)["lean-surface-hygiene"]
        self.assertEqual(chk["status"], "WARN")
        joined = "\n".join(chk["details"])
        self.assertIn("Mathlib.Tactic.Ring", joined)
        self.assertIn("CslibFrontier.Tactic.WramOmega.Init", joined)
        self.assertIn("import all CslibFrontier.Foundations.Internal", joined)
        self.assertNotIn("Mathlib.Tactic.Linarith", joined)
        self.assertNotIn("CslibFrontier.Foundations.Documented", joined)
        self.assertNotIn("CslibFrontier/Tactic/Helper.lean", joined)

    def test_dropped_attrs_visibility_downgrade_and_stripped_moddoc(self) -> None:
        self._write(
            "CslibFrontier/Crypto/Base.lean",
            "module\n"
            "/-!\n# Base\n\n## Main definitions\n- `f`\n\n## Main results\n- `foo`\n-/\n"
            "public section\n"
            "def f (x : Nat) : Nat := x\n"
            "@[simp, scoped grind =] theorem foo : True := trivial\n"
            "@[fun_prop] theorem bar : True := trivial\n"
            "theorem kept_public : True := trivial\n"
            "@[scoped simp] theorem upgraded : True := trivial\n"
            "end\n",
        )
        self._commit("feat(Crypto): base module")
        self._git("checkout", "-b", "refactor/regressions")
        self._write(
            "CslibFrontier/Crypto/Base.lean",
            "module\n"
            "/-!\n# Base\n\nShortened doc.\n-/\n"
            "public section\n"
            "def f (x : Nat) : Nat := x\n"
            "theorem foo : True := trivial\n"
            "@[fun_prop] theorem bar : True := trivial\n"
            "private theorem kept_public : True := trivial\n"
            "@[simp] theorem upgraded : True := trivial\n"
            "end\n",
        )
        self._commit("refactor(Crypto): accidental regressions")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 0)
        chk = self._check_map(payload)["lean-surface-hygiene"]
        self.assertEqual(chk["status"], "WARN")
        joined = "\n".join(chk["details"])
        self.assertIn("[dropped-attr]", joined)
        self.assertIn("`foo`", joined)
        self.assertIn("[visibility-downgrade]", joined)
        self.assertIn("`kept_public`", joined)
        self.assertIn("## Main results", joined)
        self.assertIn("## Main definitions", joined)
        # Upgrading `scoped simp` -> `simp` and untouched `@[fun_prop]` must not trigger.
        self.assertNotIn("`upgraded`", joined)
        self.assertNotIn("`bar`", joined)

    def test_def_by_and_unexercised_scoped_grind_with_clean_counterexamples(self) -> None:
        self._git("checkout", "-b", "feat/def-by-and-grind")
        self._write(
            "CslibFrontier/Algorithms/Widget.lean",
            "module\npublic section\n"
            "def badDef (n : Nat) : Nat := by\n  exact n\n"
            "def goodSubtype (n : Nat) : { m : Nat // m = n } := ⟨n, by rfl⟩\n"
            "meta def metaOk (n : Nat) : Nat := by\n  exact n\n"
            "@[scoped grind =] theorem step_eq (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "scoped grind_pattern step_eq => n + 0\n"
            "end\n",
        )
        self._commit("feat(Algorithms): widget")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 0)
        chk = self._check_map(payload)["lean-surface-hygiene"]
        self.assertEqual(chk["status"], "WARN")
        joined = "\n".join(chk["details"])
        self.assertIn("[def-by]", joined)
        self.assertIn("badDef", joined)
        self.assertNotIn("goodSubtype", joined)
        self.assertNotIn("metaOk", joined)
        self.assertIn("[unexercised-grind]", joined)

        # Adding a genuine `grind` tactic caller clears `[unexercised-grind]`.
        self._write(
            "CslibFrontierTests/WidgetTest.lean",
            "module\ntheorem use_it (n : Nat) : n + 0 = n := by\n  grind\n",
        )
        self._commit("test: exercise grind")
        _, payload2 = self._run_cli()
        joined2 = "\n".join(self._check_map(payload2)["lean-surface-hygiene"]["details"])
        self.assertNotIn("[unexercised-grind]", joined2)
        self.assertIn("[def-by]", joined2)

    def test_meta_dir_guard_distinguishes_net_positive_and_net_negative(self) -> None:
        self._write("scripts/helper.py", "a = 1\nb = 2\nc = 3\nd = 4\n")
        self._commit("chore: seed scripts helper")

        self._git("checkout", "-b", "feat/meta-positive")
        self._write("scripts/helper.py", "a = 1\nb = 2\nc = 3\nd = 4\ne = 5\nf = 6\n")
        self._commit("feat(scripts): grow helper")
        rc_pos, payload_pos = self._run_cli("--strict")
        self.assertEqual(rc_pos, 0, json.dumps(payload_pos, indent=2))
        meta_pos = self._check_map(payload_pos)["meta-dir-guard"]
        self.assertEqual(meta_pos["status"], "PASS")
        self.assertIn("net +2", meta_pos["summary"])
        self.assertTrue(payload_pos["highlights"]["meta_dir_signoff_required"])

        self._git("checkout", "main")
        self._git("checkout", "-b", "refactor/meta-negative")
        self._write("scripts/helper.py", "a = 1\n")
        self._commit("refactor(scripts): shrink helper")
        rc_neg, payload_neg = self._run_cli("--strict")
        self.assertEqual(rc_neg, 0)
        meta_neg = self._check_map(payload_neg)["meta-dir-guard"]
        self.assertEqual(meta_neg["status"], "PASS")
        self.assertIn("net-zero/net-negative", meta_neg["summary"])
        self.assertFalse(payload_neg["highlights"]["meta_dir_signoff_required"])

    def test_markdown_local_links_catches_broken_and_ignores_fences_and_urls(self) -> None:
        self._write("policy/review.md", "# Review\n")
        self._commit("doc: add review policy")
        self._git("checkout", "-b", "doc/readme-links")
        self._write(
            "README.md",
            "# Demo\n\n"
            "See [policy](policy/review.md#top) and [web](https://example.com/x).\n"
            "Inline code `[ignored](missing/in-code.md)` is ignored.\n\n"
            "```md\n[fenced](missing/in-fence.md)\n```\n\n"
            "Broken [guide](policy/does-not-exist.md).\n",
        )
        self._commit("doc: add links")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        chk = self._check_map(payload)["markdown-local-links"]
        self.assertEqual(chk["status"], "FAIL")
        self.assertEqual(len(chk["details"]), 1, chk["details"])
        self.assertIn("policy/does-not-exist.md", chk["details"][0])

        self._write(
            "README.md",
            "# Demo\n\n"
            "See [policy](policy/review.md#top) and [web](https://example.com/x).\n",
        )
        self._commit("doc: fix link")
        rc_ok, payload_ok = self._run_cli("--strict")
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(self._check_map(payload_ok)["markdown-local-links"]["status"], "PASS")

    def test_markdown_links_commonmark_math_fences_and_head_symlink_isolation(self) -> None:
        self._write("policy/review.md", "# Review\n")
        self._commit("doc: base policy")
        self._git("checkout", "-b", "doc/commonmark-edges")
        self._write(
            "results/libkin-like.md",
            "# Notes\n\n"
            "Normal form [trcl φ](min, max) for posTrCl.\n"
            "Math span $[a,b](missing.md)$ and escaped \\[label\\](missing.md).\n"
            "Valid with title: [Review](policy/review.md \"Title\") and "
            "[Relative](../policy/review.md).\n\n"
            "```md\n"
            "```not-a-closing-fence\n"
            "[still-inside-fence](missing/still-fenced.md)\n"
            "```\n",
        )
        self._commit("doc: commonmark cases")
        # Note: `policy/review.md` relative to `results/libkin-like.md` does NOT exist
        # (`../policy/review.md` does); verify exact broken link detection without false hits on
        # math, escaped brackets, or premature fences!
        rc_one, payload_one = self._run_cli()
        self.assertEqual(rc_one, 1)
        details = self._check_map(payload_one)["markdown-local-links"]["details"]
        self.assertEqual(len(details), 1, details)
        self.assertIn("policy/review.md", details[0])

        # Replace with valid ../policy/review.md and verify PASS in both working-tree and --head
        # mode even when a working-tree symlink exists outside the commit!
        self._write(
            "results/libkin-like.md",
            "# Notes\n\n"
            "Normal form [trcl φ](min, max) for posTrCl.\n"
            "Math span $[a,b](missing.md)$ and escaped \\[label\\](missing.md).\n"
            "Valid with title: [Review](../policy/review.md \"Title\").\n\n"
            "```md\n"
            "```not-a-closing-fence\n"
            "[still-inside-fence](missing/still-fenced.md)\n"
            "```\n",
        )
        self._commit("doc: fix relative path")
        rc_wt, p_wt = self._run_cli("--strict")
        self.assertEqual(rc_wt, 0, json.dumps(p_wt, indent=2))

        # Add a symlink in the working tree that is NOT committed; --head must ignore it.
        self._write("results/symlink-case.md", "See [link](sym/review.md).\n")
        self._commit("doc: link through uncommitted symlink")
        (self.repo / "results" / "sym").symlink_to(self.repo / "policy")
        rc_head, p_head = self._run_cli("--head", "HEAD")
        self.assertEqual(rc_head, 1)
        self.assertEqual(self._check_map(p_head)["markdown-local-links"]["status"], "FAIL")

    def test_lean_scope_unicode_in_prefix_standalone_attrs_and_preexisting_grind(self) -> None:
        self._write(
            "CslibFrontier/Foundations/EdgeCases.lean",
            "module\n"
            "/-!\n# Edge\n\n## Main definitions\n- `f`\n\n## Main results\n- `isPacking_yao₁`\n-/\n"
            "public section\n"
            "namespace Cslib.ωLanguage\n"
            "mutual\n"
            "  def ping (n : Nat) : Nat := n\n"
            "  def pong (n : Nat) : Nat := n\n"
            "end\n"
            "meta section\n"
            "def metaHelper (n : Nat) : Nat := by; exact n\n"
            "end\n"
            "open Nat in\n"
            "@[simp, scoped grind =] theorem isPacking_yao₁.{u} (α : Type u) : True := trivial\n"
            "@[scoped fun_prop] theorem fp_keep : True := trivial\n"
            "@[simp] theorem moved_to_attr : True := trivial\n"
            "theorem _root_.Cslib.RootOk : True := trivial\n"
            "end ωLanguage\n"
            "end\n",
        )
        self._commit("feat: base edge cases")

        self._git("checkout", "-b", "refactor/edge-cases")
        # 1. Edit binder name on pre-existing `@[scoped grind =]` (must NOT warn unexercised!),
        #    move `@[simp]` to standalone `attribute [simp]` (must NOT warn dropped-attr!),
        #    keep `mutual` + `meta section` + `def ... := by;` inside `meta section` (must NOT warn!),
        #    combine headings into `## Main definitions and results` (must NOT warn!),
        #    stack 2 `import all` lines under a shared comment (must NOT warn!),
        #    add `set_option grind.warning false` (must NOT count as grind caller if we add a new tag).
        self._write(
            "CslibFrontier/Foundations/EdgeCases.lean",
            "module\n"
            "-- Shared reason for both internal bridges\n"
            "import all CslibFrontier.Foundations.InternalA\n"
            "import all CslibFrontier.Foundations.InternalB\n"
            "/-!\n# Edge\n\n## Main definitions and results\n- `f`\n- `isPacking_yao₁`\n-/\n"
            "public section\n"
            "namespace Cslib.ωLanguage\n"
            "mutual\n"
            "  def ping (n : Nat) : Nat := n\n"
            "  def pong (n : Nat) : Nat := n\n"
            "end\n"
            "meta section\n"
            "def metaHelper (n : Nat) : Nat := by; exact n\n"
            "def metaNew (n : Nat) : Nat := by; exact n\n"
            "end\n"
            "open Nat in\n"
            "@[simp, scoped grind =] theorem isPacking_yao₁.{u} (β : Type u) : True := trivial\n"
            "@[fun_prop] theorem fp_keep : True := trivial\n"
            "theorem moved_to_attr : True := trivial\n"
            "attribute [simp] moved_to_attr\n"
            "theorem _root_.Cslib.RootOk : True := trivial\n"
            "end ωLanguage\n"
            "end\n",
        )
        self._commit("refactor: preserve surface across edge cases")
        ok_body = self._write(
            "../edge_body.md",
            "Refactors `CslibFrontier/Foundations/EdgeCases.lean` (`isPacking_yao₁`, `fp_keep`).\n\n"
            + VALID_QPASS,
        )
        rc_clean, p_clean = self._run_cli("--body-file", str(ok_body), "--strict")
        self.assertEqual(rc_clean, 0, json.dumps(p_clean, indent=2))
        self.assertEqual(self._check_map(p_clean)["lean-surface-hygiene"]["status"], "PASS")

        # 2. Downgrading `@[fun_prop]` -> `@[scoped fun_prop]` IS flagged, and `set_option
        #    grind.warning false` + `attribute [scoped grind =]` do NOT count as a `grind` caller.
        self._write(
            "CslibFrontier/Foundations/EdgeCases.lean",
            "module\n"
            "set_option grind.warning false\n"
            "/-!\n# Edge\n\n## Main definitions and results\n- `f`\n-/\n"
            "public section\n"
            "namespace Cslib.ωLanguage\n"
            "@[simp,\n  scoped grind =] theorem isPacking_yao₁.{u} (β : Type u) : True := trivial\n"
            "@[scoped fun_prop] theorem fp_keep : True := trivial\n"
            "theorem moved_to_attr : True := trivial\n"
            "attribute [simp] moved_to_attr\n"
            "theorem brand_new : True := trivial\n"
            "attribute [scoped grind =] brand_new\n"
            "theorem _root_.Cslib.RootOk : True := trivial\n"
            "end ωLanguage\n"
            "end\n",
        )
        self._commit("refactor: test downgrade and non-caller grind")
        # Compare against the previous commit (where `fp_keep` had `@[fun_prop]`).
        rc_down, p_down = self._run_cli("--base", "HEAD~1", "--head", "HEAD")
        self.assertEqual(rc_down, 0)
        chk_down = self._check_map(p_down)["lean-surface-hygiene"]
        self.assertEqual(chk_down["status"], "WARN")
        joined_down = "\n".join(chk_down["details"])
        self.assertIn("[dropped-attr]", joined_down)
        self.assertIn("fp_keep", joined_down)
        self.assertIn("[unexercised-grind]", joined_down)
        self.assertNotIn("isPacking_yao₁", joined_down)

        # 3. Private-only remaining file omitting `## Main results` must NOT warn `[stripped-moddoc]`.
        self._write(
            "CslibFrontier/Foundations/EdgeCases.lean",
            "module\n/-!\n# Private helper module\n-/\n"
            "private theorem internal_only : True := trivial\n",
        )
        self._commit("refactor: move all public decls out")
        rc_priv, p_priv = self._run_cli("--base", "HEAD~1", "--head", "HEAD")
        self.assertEqual(rc_priv, 0)
        joined_priv = "\n".join(self._check_map(p_priv)["lean-surface-hygiene"]["details"])
        self.assertNotIn("[stripped-moddoc]", joined_priv)

    def test_pure_tactic_tables_match_frontier_lint_lean(self) -> None:
        fl_path = ROOT / "scripts" / "FrontierLint.lean"
        text = fl_path.read_text(encoding="utf-8")

        m_mathlib = re.search(
            r"def mathlibPureTactics\s*:\s*List Name\s*:=\s*\[(.*?)\]\.map", text, re.S
        )
        self.assertIsNotNone(m_mathlib)
        fl_mathlib = {
            f"Mathlib.Tactic.{tok}" for tok in re.findall(r'"([^"]+)"', m_mathlib.group(1))
        }
        self.assertEqual(pf.MATHLIB_PURE_TACTICS, fl_mathlib)

        m_cslib = re.search(
            r"def cslibPureTactics\s*:\s*List Name\s*:=\s*\(\[(.*?)\]\.map[^\[]*\[(.*?)\]",
            text,
            re.S,
        )
        self.assertIsNotNone(m_cslib)
        fl_cslib = {
            f"CslibFrontier.Tactic.{tok}"
            for tok in re.findall(r'"([^"]+)"', m_cslib.group(1))
        } | set(re.findall(r"`(CslibFrontier\.Tactic\.[A-Za-z0-9_.]+)", m_cslib.group(2)))
        self.assertEqual(pf.CSLIB_PURE_TACTICS, fl_cslib)

        m_comp = re.search(
            r"def cslibTacticInitCompanion\s*:\s*List \(Name × String\)\s*:=\s*\[(.*?)\]",
            text,
            re.S,
        )
        self.assertIsNotNone(m_comp)
        fl_comp = dict(
            re.findall(
                r"\(`(CslibFrontier\.Tactic\.[A-Za-z0-9_.]+),\s*\"([^\"]+)\"\)",
                m_comp.group(1),
            )
        )
        self.assertEqual(pf.CSLIB_TACTIC_INIT_COMPANION, fl_comp)

    def test_scoped_grind_pattern_only_and_attr_target_boundary(self) -> None:
        # 1. A module adding ONLY `scoped grind_pattern` (no `@[scoped grind]` attribute) MUST
        #    trigger `[unexercised-grind]` and clear once a `grind` caller is added.
        self._git("checkout", "-b", "feat/grind-pattern-only")
        self._write(
            "CslibFrontier/Algorithms/GrindPatOnly.lean",
            "module\npublic section\n"
            "theorem helper_bound (n : Nat) : n ≤ n := le_rfl\n"
            "scoped grind_pattern helper_bound => n + 0\n"
            "end\n",
        )
        self._commit("feat(Algorithms): add scoped grind_pattern only")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 0)
        chk = self._check_map(payload)["lean-surface-hygiene"]
        self.assertEqual(chk["status"], "WARN")
        joined = "\n".join(chk["details"])
        self.assertIn("[unexercised-grind]", joined)
        self.assertIn("`scoped grind_pattern`", joined)

        # Adding a genuine `grind` caller clears `[unexercised-grind]`.
        self._write(
            "CslibFrontierTests/GrindPatOnlyTest.lean",
            "module\ntheorem check_gp (n : Nat) : n ≤ n := by\n  grind\n",
        )
        self._commit("test: exercise scoped grind_pattern")
        _, payload2 = self._run_cli()
        joined2 = "\n".join(self._check_map(payload2)["lean-surface-hygiene"]["details"])
        self.assertNotIn("[unexercised-grind]", joined2)

        # 2. Standalone `attribute [scoped grind =]` followed by `scoped grind_pattern` lines must
        #    NOT leak `scoped grind` onto declarations named only in the `grind_pattern` lines,
        #    while still capturing legitimate indented multi-line targets.
        self._git("checkout", "main")
        self._write(
            "CslibFrontier/Crypto/LayoutAttrBoundary.lean",
            "module\npublic section\nnamespace Demo\n"
            "theorem real_a : True := trivial\n"
            "theorem real_b : True := trivial\n"
            "theorem pat_only_thm : True := trivial\n"
            "attribute [scoped grind =] real_a\n"
            "  real_b\n\n"
            "scoped grind_pattern pat_only_thm => real_a\n"
            "end Demo\nend\n",
        )
        self._commit("feat: seed attribute + grind_pattern boundary")

        self._git("checkout", "-b", "refactor/edit-grind-pattern")
        # Editing/removing the `scoped grind_pattern` line must NOT cause `[dropped-attr]` on
        # `pat_only_thm`, and `_scan_lean_decls` must attach `scoped grind` ONLY to `real_a`/`real_b`.
        base_text = (self.repo / "CslibFrontier/Crypto/LayoutAttrBoundary.lean").read_text(
            encoding="utf-8"
        )
        decls, gps, sa_grinds, _, _ = pf._scan_lean_decls(base_text)
        by_short = {d.short_name: d for d in decls}
        self.assertIn("scoped grind", by_short["real_a"].attrs)
        self.assertIn("scoped grind", by_short["real_b"].attrs)
        self.assertNotIn("scoped grind", by_short["pat_only_thm"].attrs)
        self.assertEqual(len(gps), 1)
        self.assertEqual(gps[0][0], 10)
        self.assertEqual(len(sa_grinds), 1)
        self.assertNotIn("pat_only_thm", sa_grinds[0][1])

        self._write(
            "CslibFrontier/Crypto/LayoutAttrBoundary.lean",
            "module\npublic section\nnamespace Demo\n"
            "theorem real_a : True := trivial\n"
            "theorem real_b : True := trivial\n"
            "theorem pat_only_thm : True := trivial\n"
            "attribute [scoped grind =] real_a\n"
            "  real_b\n"
            "end Demo\nend\n",
        )
        self._commit("refactor: drop grind_pattern without touching attr targets")
        body = self._write(
            "../gp_body.md",
            "Refactors `CslibFrontier/Crypto/LayoutAttrBoundary.lean` (`pat_only_thm`).\n\n"
            + VALID_QPASS,
        )
        rc_b, payload_b = self._run_cli("--body-file", str(body), "--strict")
        self.assertEqual(rc_b, 0, json.dumps(payload_b, indent=2))
        self.assertEqual(self._check_map(payload_b)["lean-surface-hygiene"]["status"], "PASS")

    def test_scope_keywords_do_not_cross_newlines_and_extended_in_prefixes(self) -> None:
        text = (
            "module\n"
            "public section\n"
            "assert_not_exists Mathlib.Foo.Bar\n"
            "namespace Outer\n"
            "section\n"
            "register_simp_attr my_simps\n"
            "theorem inside_anon : True := trivial\n"
            "end\n"
            "assert_not_exists Another.Mod\n"
            "scoped attribute [simp] inside_anon in\n"
            "theorem after_scoped_attr_in : True := trivial\n"
            "unseal inside_anon in\n"
            "theorem after_unseal_in : True := trivial\n"
            "#guard_msgs in\n"
            "theorem after_guard_msgs_in : True := trivial\n"
            "#check let x := 1 in x\n"
            "end Outer\n"
            "end\n"
        )
        decls, _, _, _, _ = pf._scan_lean_decls(text)
        by_short = {d.short_name: d for d in decls}
        self.assertEqual(by_short["inside_anon"].qname, "Outer.inside_anon")
        self.assertFalse(by_short["inside_anon"].is_private)
        self.assertEqual(by_short["after_scoped_attr_in"].qname, "Outer.after_scoped_attr_in")
        self.assertFalse(by_short["after_scoped_attr_in"].is_private)
        self.assertEqual(by_short["after_unseal_in"].qname, "Outer.after_unseal_in")
        self.assertEqual(by_short["after_guard_msgs_in"].qname, "Outer.after_guard_msgs_in")

    def test_markdown_backtick_inline_code_does_not_open_fence(self) -> None:
        self._git("checkout", "-b", "doc/backtick-inline-fence")
        self._write(
            "results/inline-fence.md",
            "# Inline code line\n\n"
            "```inline_code_not_a_fence```\n\n"
            "See [missing](results/does-not-exist.md).\n",
        )
        self._commit("doc: add markdown with triple-backtick inline code")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        chk = self._check_map(payload)["markdown-local-links"]
        self.assertEqual(chk["status"], "FAIL")
        self.assertIn("does-not-exist.md", "\n".join(chk["details"]))


if __name__ == "__main__":
    unittest.main()
