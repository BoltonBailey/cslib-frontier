#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/cslib_check.py."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import cslib_check  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _write_stub(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!/usr/bin/env python3\n{body}\n", encoding="utf-8")


class SelectionTests(unittest.TestCase):
    def test_default_selection_excludes_lean_checks(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=None, skip=None, with_lean=False)]
        self.assertEqual(
            selected,
            ["hygiene", "axioms", "docstrings", "changed-files", "encoding", "ratchets", "preflight"],
        )

    def test_with_lean_includes_compiled_checks(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=None, skip=None, with_lean=True)]
        self.assertIn("frontier-lint", selected)
        self.assertIn("parallel-defs", selected)
        self.assertIn("mk-all", selected)

    def test_only_and_skip_preserve_canonical_order(self) -> None:
        selected = [
            s.name
            for s in cslib_check.select_checks(
                only=["preflight,hygiene", "encoding"],
                skip=["encoding"],
                with_lean=False,
            )
        ]
        self.assertEqual(selected, ["hygiene", "preflight"])

    def test_only_can_select_lean_check_explicitly(self) -> None:
        selected = [s.name for s in cslib_check.select_checks(only=["mk-all"], skip=None, with_lean=False)]
        self.assertEqual(selected, ["mk-all"])

    def test_unknown_check_raises(self) -> None:
        with self.assertRaises(cslib_check.CheckError):
            cslib_check.select_checks(only=["nonexistent"], skip=None, with_lean=False)
        with self.assertRaises(cslib_check.CheckError):
            cslib_check.select_checks(only=None, skip=["bogus"], with_lean=False)


class EndToEndStubRepoTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        _git(self.root, "init", "-b", "main")
        _git(self.root, "config", "user.name", "Test User")
        _git(self.root, "config", "user.email", "test@users.noreply.github.com")

        self.log_dir = self.root / ".stub_logs"
        self.log_dir.mkdir()
        stub_common = (
            "import json, pathlib, sys\n"
            "log = pathlib.Path('.stub_logs') / (pathlib.Path(__file__).stem + '.jsonl')\n"
            "with log.open('a', encoding='utf-8') as fh:\n"
            "    fh.write(json.dumps(sys.argv[1:]) + '\\n')\n"
        )
        for name in (
            "check_hygiene.py",
            "check_timem.py",
            "check_bib_sources.py",
            "check_operator_manual.py",
            "check_changed_files.py",
            "check_encoding_readability.py",
            "check_root_namespaces.py",
            "check_foundations_layering.py",
            "check_hardness_assumptions.py",
            "check_reduction_witnesses.py",
            "frontier_lint.py",
        ):
            _write_stub(self.root / "scripts" / name, stub_common + "print('ok')\n")

        _write_stub(
            self.root / "scripts" / "check_docs.py",
            stub_common
            + (
                "if '--pr-chatter' in sys.argv:\n"
                "    print('0 `-- upstream: candidate` module docstring hit(s)')\n"
                "else:\n"
                "    print('Documentation configuration is consistent.')\n"
            ),
        )
        _write_stub(
            self.root / "scripts" / "proof_lengths.py",
            stub_common + "print('0 added or lengthened proofs over 60 lines.')\n",
        )
        _write_stub(
            self.root / "scripts" / "parallel_defs.py",
            stub_common + "print('No candidate parallel definitions among the 0 examined declarations.')\n",
        )
        _write_stub(
            self.root / "scripts" / "pr_preflight.py",
            stub_common
            + (
                "payload = {'checks': [{'name': 'branch-sanity', 'status': 'PASS', 'summary': 'ok'}]}\n"
                "print(json.dumps(payload))\n"
            ),
        )

        (self.root / "README.md").write_text("hello\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "initial")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = cslib_check.main(["--root", str(self.root), "--base", "main", *argv])
        return rc, out.getvalue(), err.getvalue()

    def test_list_prints_checks_and_exits_zero(self) -> None:
        rc, out, err = self._run_cli("--list")
        self.assertEqual(rc, 0, err)
        self.assertIn("hygiene", out)
        self.assertIn("preflight", out)
        self.assertIn("[with-lean]", out)

    def test_clean_tree_skips_preflight_and_passes(self) -> None:
        rc, out, err = self._run_cli("--json")
        self.assertEqual(rc, 0, err)
        data = json.loads(out)
        self.assertTrue(data["passed"])
        self.assertEqual(data["changed_count"], 0)
        by_name = {c["name"]: c for c in data["checks"]}
        self.assertEqual(by_name["preflight"]["status"], "SKIP")
        for key in ("hygiene", "axioms", "docstrings", "changed-files", "encoding", "ratchets"):
            self.assertEqual(by_name[key]["status"], "PASS")
        # check_bib_sources is run as part of docstrings
        self.assertTrue((self.log_dir / "check_bib_sources.jsonl").is_file())

    def test_changed_lean_file_forwards_to_hygiene_and_scans_axioms_cleanly(self) -> None:
        lean_file = self.root / "CslibFrontier" / "Demo.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\ntheorem demo : True := trivial\n", encoding="utf-8")

        rc, out, err = self._run_cli("--json", "--title", "feat(Demo): add demo")
        self.assertEqual(rc, 0, err)
        data = json.loads(out)
        self.assertTrue(data["passed"])
        self.assertEqual(data["changed_count"], 1)

        hygiene_calls = [
            json.loads(line)
            for line in (self.log_dir / "check_hygiene.jsonl").read_text().splitlines()
        ]
        # Hygiene receives the changed Lean file; axioms uses in-process bypass scan (not check_hygiene).
        self.assertTrue(
            any("--check-simp" in c and "CslibFrontier/Demo.lean" in c for c in hygiene_calls),
            hygiene_calls,
        )
        self.assertFalse(any("--no-check-simp" in c for c in hygiene_calls), hygiene_calls)

    def test_axioms_detects_sorry_axiom_and_library_opaque_only(self) -> None:
        bad_lib = self.root / "CslibFrontier" / "Bad.lean"
        bad_lib.parent.mkdir(parents=True, exist_ok=True)
        bad_lib.write_text(
            'module\n/-- sorry in comment is fine -/\n'
            'def okMsg : String := "growth proof contains sorry"\n'
            'axiom bogus : False\n'
            'opaque hidden : Nat := 0\n'
            'def interpBad : String := s!"{sorry}"\n'
            'theorem t : True := by sorry\n',
            encoding="utf-8",
        )
        rc, out, _ = self._run_cli("--only", "axioms")
        self.assertEqual(rc, 1)
        self.assertIn("forbidden custom `axiom`", out)
        self.assertIn("forbidden `opaque`", out)
        self.assertIn("Bad.lean:6: forbidden `sorry`", out)
        self.assertIn("Bad.lean:7: forbidden `sorry`", out)
        self.assertNotIn("Bad.lean:3:", out)

        # String literals mentioning `sorry` must not trigger false positives.
        bad_lib.write_text(
            'module\ndef okMsg : String := "growth proof contains sorry"\n',
            encoding="utf-8",
        )
        rc_str, out_str, err_str = self._run_cli("--only", "axioms")
        self.assertEqual(rc_str, 0, out_str + err_str)

        # In CslibFrontierTests/, `opaque` is allowed while `sorry` is still blocked.
        bad_lib.unlink()
        ok_test = self.root / "CslibFrontierTests" / "OpaqueOk.lean"
        ok_test.parent.mkdir(parents=True, exist_ok=True)
        ok_test.write_text("module\nopaque stuck : Nat\n", encoding="utf-8")
        rc2, out2, err2 = self._run_cli("--only", "axioms")
        self.assertEqual(rc2, 0, out2 + err2)

    def test_axioms_all_flag_scans_committed_files(self) -> None:
        bad = self.root / "CslibFrontier" / "CommittedBad.lean"
        bad.parent.mkdir(parents=True, exist_ok=True)
        bad.write_text("module\ntheorem bad : False := by sorry\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "commit bad file")
        # Default (changed-only against HEAD=main) sees no diff; --all catches it.
        rc_all, out_all, _ = self._run_cli("--only", "axioms", "--all")
        self.assertEqual(rc_all, 1)
        self.assertIn("CommittedBad.lean:2: forbidden `sorry`", out_all)

    def test_advisory_exit_zero_findings_escalate_to_warn_and_fail_under_strict(self) -> None:
        _write_stub(
            self.root / "scripts" / "proof_lengths.py",
            "print('1 added or lengthened proofs over 60 lines.\\n- `Foo.bar` (120 lines)')\n",
        )
        rc_lax, out_lax, _ = self._run_cli("--only", "ratchets")
        self.assertEqual(rc_lax, 0)
        self.assertIn("WARN", out_lax)
        self.assertIn("Foo.bar", out_lax)

        rc_strict, out_strict, _ = self._run_cli("--only", "ratchets", "--strict")
        self.assertEqual(rc_strict, 1)
        self.assertIn("Overall: FAIL", out_strict)

        _write_stub(
            self.root / "scripts" / "parallel_defs.py",
            "print('### Parallel-definition notice (advisory)\\n\\nParallel-definition notice skipped: stale outputs.')\n",
        )
        rc_pd, out_pd, _ = self._run_cli("--only", "parallel-defs", "--strict")
        self.assertEqual(rc_pd, 1)
        self.assertIn("WARN", out_pd)
        self.assertIn("stale outputs", out_pd)

        # Clean real parallel_defs.py banners (theorems + non-library) pass under --strict,
        # while Incomplete comparison warns.
        self.assertTrue(
            cslib_check._is_parallel_defs_clean(
                "### Duplicate-statement notice (advisory)\n\n"
                "No theorem among the 5 examined has the statement of another library or dependency theorem.\n"
            )
        )
        self.assertTrue(
            cslib_check._is_parallel_defs_clean(
                "### Parallel-definition notice (advisory)\n\n"
                "Parallel-definition notice: no `CslibFrontier/` definitions added or modified.\n"
            )
        )
        self.assertTrue(
            cslib_check._is_parallel_defs_clean(
                "### Duplicate-statement notice (advisory)\n\n"
                "Duplicate-statement notice: no `CslibFrontier/` theorems added or modified.\n"
            )
        )
        self.assertFalse(
            cslib_check._is_parallel_defs_clean(
                "### Parallel-definition notice (advisory)\n\n"
                "No candidate parallel definitions among the 3 examined declarations.\n\n"
                "**Incomplete comparison:** 2 library module(s) have no build outputs.\n"
            )
        )
        # Extra proof_lengths.py advisory headings warn even with 0 long proofs.
        self.assertFalse(
            cslib_check._is_proof_lengths_clean(
                "### Long-proof notice (advisory)\n\n0 added or lengthened proofs over 60 lines.\n\n"
                "### Single-use private proof-split notice (advisory)\n\n1 hit\n"
            )
        )
        self.assertFalse(
            cslib_check._is_proof_lengths_clean(
                "### Long-proof notice (advisory)\n\n0 added or lengthened proofs over 60 lines.\n\n"
                "### Per-file proof-body summary (advisory)\n\n| File | Delta |\n"
            )
        )

    def test_preflight_surfaces_details_and_honors_forwarded_flags_on_clean_tree(self) -> None:
        _write_stub(
            self.root / "scripts" / "pr_preflight.py",
            (
                "import json, sys\n"
                "payload = {'checks': [{'name': 'scope-coherence', 'status': 'FAIL', "
                "'summary': 'stack depth 4 exceeds max 3', "
                "'details': ['Declared stack depth 4 > 3 (policy/review.md#stacked-chains).']}]}\n"
                "print(json.dumps(payload))\n"
                "sys.exit(1)\n"
            ),
        )
        # Clean tree + --stack-depth 4 must NOT skip preflight.
        rc, out, _ = self._run_cli("--stack-depth", "4")
        self.assertEqual(rc, 1)
        self.assertIn("scope-coherence", out)
        self.assertIn("Declared stack depth 4 > 3", out)

    def test_preflight_always_uses_skip_repo_checks_consistently(self) -> None:
        (self.root / "README.md").write_text("changed\n", encoding="utf-8")
        rc, _, err = self._run_cli("--only", "preflight", "--with-lean", "--json")
        self.assertEqual(rc, 0, err)
        pf_calls = [
            json.loads(line)
            for line in (self.log_dir / "pr_preflight.jsonl").read_text().splitlines()
        ]
        self.assertEqual(len(pf_calls), 1)
        self.assertIn("--skip-repo-checks", pf_calls[0])
        self.assertNotIn("--with-lean", pf_calls[0])

    def test_with_lean_runs_lake_checks_sequentially_in_order(self) -> None:
        seen_order: list[str] = []
        active = 0
        max_concurrent = 0

        def fake_execute(spec, args, *, root, all_changed, hygiene_lean):
            nonlocal active, max_concurrent
            if cslib_check._uses_lake_outputs(spec, with_lean=args.with_lean):
                active += 1
                max_concurrent = max(max_concurrent, active)
                seen_order.append(spec.name)
                active -= 1
            return cslib_check.CheckResult(
                name=spec.name, status="PASS", duration_s=0.0, summary="ok", commands=[]
            )

        with mock.patch.object(cslib_check, "execute_check", side_effect=fake_execute):
            rc, out, err = self._run_cli("--with-lean", "--json")
        self.assertEqual(rc, 0, err)
        self.assertEqual(max_concurrent, 1)
        self.assertEqual(
            seen_order,
            ["mk-all", "axioms", "changed-files", "frontier-lint", "parallel-defs"],
        )
        data = json.loads(out)
        self.assertTrue(data["passed"])

    def test_short_circuit_records_only_executed_commands(self) -> None:
        _write_stub(
            self.root / "scripts" / "check_docs.py",
            "import sys\nprint('config broken', file=sys.stderr)\nsys.exit(1)\n",
        )
        rc, out, _ = self._run_cli("--only", "docstrings", "--json")
        self.assertEqual(rc, 1)
        data = json.loads(out)
        self.assertEqual(len(data["checks"][0]["commands"]), 1)

    def test_invalid_base_or_unknown_check_exits_two(self) -> None:
        rc_bad_check, _, err1 = self._run_cli("--only", "nope")
        self.assertEqual(rc_bad_check, 2)
        self.assertIn("unknown check name", err1)

        rc_empty, _, err2 = self._run_cli("--only", "hygiene", "--skip", "hygiene")
        self.assertEqual(rc_empty, 2)
        self.assertIn("no checks selected", err2)

        out, err3 = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err3):
            rc_bad_base = cslib_check.main(
                ["--root", str(self.root), "--base", "refs/heads/does-not-exist", "--only", "hygiene"]
            )
        self.assertEqual(rc_bad_base, 2)
        self.assertIn("git diff", err3.getvalue())


if __name__ == "__main__":
    unittest.main()
