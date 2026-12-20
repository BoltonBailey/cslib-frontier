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

import check_quality_pass as cqp  # noqa: E402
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
        self.assertNotIn("mk-all", selected)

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
        selected = [s.name for s in cslib_check.select_checks(only=["frontier-lint"], skip=None, with_lean=False)]
        self.assertEqual(selected, ["frontier-lint"])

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
        (self.root / ".gitignore").write_text(".stub_logs/\n", encoding="utf-8")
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
            stub_common
            + (
                "import os\n"
                "if '--file-totals' in sys.argv:\n"
                "    print('File\\tProofs (before -> after)\\tBody lines (before -> after)\\tDelta')\n"
                "    print('TOTAL\\t2 -> 2\\t120 -> 78\\t-42')\n"
                "elif os.environ.get('STUB_PROOF_LEN_WARN') == '1':\n"
                "    print('1 added or lengthened proofs over 60 lines.\\n- `Demo.demo` (78 lines)')\n"
                "else:\n"
                "    print('0 added or lengthened proofs over 60 lines.')\n"
            ),
        )
        _write_stub(
            self.root / "scripts" / "check_sig_unchanged.py",
            stub_common
            + (
                "import os\n"
                "if os.environ.get('STUB_SIG_FAIL') == '1':\n"
                "    print(json.dumps({'certified': False, 'mode': 'strict', 'modules': ['CslibFrontier.Snap'], "
                "'counts': {'modified': 1, 'unchanged': 0}}))\n"
                "    sys.exit(1)\n"
                "mode = 'allow-added-lemmas' if '--allow-added-lemmas' in sys.argv else 'strict'\n"
                "print(json.dumps({\n"
                "    'certified': True,\n"
                "    'mode': mode,\n"
                "    'modules': ['CslibFrontier.Demo'],\n"
                "    'ignore_exposed_bodies': False,\n"
                "    'counts': {'before': 4, 'after': 4, 'unchanged': 4, 'added_allowed': 0},\n"
                "}))\n"
            ),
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
            ["axioms", "changed-files", "frontier-lint", "parallel-defs"],
        )
        data = json.loads(out)
        self.assertTrue(data["passed"])

    def test_axioms_with_lean_runs_both_guards_and_check_axioms(self) -> None:
        seen_cmds: list[list[str]] = []

        def fake_run_cmd(cmd, *, cwd, timeout_s):
            seen_cmds.append(list(cmd))
            return 0, "ok\n", ""

        with mock.patch.object(cslib_check, "_run_cmd", side_effect=fake_run_cmd):
            rc, out, err = self._run_cli("--only", "axioms", "--with-lean", "--json")
        self.assertEqual(rc, 0, out + err)
        self.assertIn(["lake", "build", "--wfail", "--iofail", "CslibFrontierTests.Axioms"], seen_cmds)
        self.assertIn(["lake", "exe", "check_axioms"], seen_cmds)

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

    def test_pr_receipt_round_trips_strict_with_check_quality_pass(self) -> None:
        # Commit a real library refactor on a feature branch so tree is clean and changed=1.
        _git(self.root, "checkout", "-b", "refactor/demo")
        lean_file = self.root / "CslibFrontier" / "Demo.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\ntheorem demo : True := trivial\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "refactor demo")
        head_sha = _git(self.root, "rev-parse", "HEAD")

        with tempfile.TemporaryDirectory() as ext_tmp:
            before_lib = Path(ext_tmp) / "before_lib"
            before_lib.mkdir()

            rc, out, err = self._run_cli("--pr-receipt", "--sig-before-lib-dir", str(before_lib))
            self.assertEqual(rc, 0, out + err)
            lines = out.strip().splitlines()
            self.assertEqual(len(lines), 3, out)
            self.assertTrue(
                lines[0].startswith(f"cslib-check receipt: head={head_sha[:12]} "), lines[0]
            )
            self.assertIn("changed=1", lines[0])
            self.assertIn("sig_unchanged: PASS (strict, 1 module(s), 4 decl(s) unchanged)", lines[1])
            self.assertIn("proof_lengths: PASS (120 -> 78 (-42L), 0 >60L)", lines[2])
            self.assertIn(
                "lint: PASS (hygiene, changed-files, encoding, ratchets, docstrings)", lines[2]
            )

            # Exact round-trip into check_quality_pass.py accepts the strict receipt cleanly.
            rep = cqp.check_body(out, expected_head=head_sha)
            self.assertTrue(rep.pr_receipt, rep)
            self.assertFalse(rep.needs_notice, rep)
            self.assertFalse(rep.has_findings, rep)

            # Verify no unsafe bypass flags were ever passed to check_sig_unchanged.py.
            sig_calls = [
                json.loads(line)
                for line in (self.log_dir / "check_sig_unchanged.jsonl").read_text().splitlines()
            ]
            self.assertEqual(len(sig_calls), 1)
            self.assertNotIn("--ignore-exposed-bodies", sig_calls[0])
            self.assertNotIn("--no-build-check", sig_calls[0])
            self.assertIn("--base", sig_calls[0])

            # Advisory WARN in proof_lengths keeps lint=PASS and still passes check_quality_pass.
            with mock.patch.dict("os.environ", {"STUB_PROOF_LEN_WARN": "1"}):
                rc_w, out_w, err_w = self._run_cli(
                    "--pr-receipt", "--sig-before-lib-dir", str(before_lib)
                )
            self.assertEqual(rc_w, 0, out_w + err_w)
            self.assertIn(
                "proof_lengths: WARN (120 -> 78 (-42L), advisory >60L/split/packing)", out_w
            )
            self.assertIn("lint: PASS (", out_w)
            rep_w = cqp.check_body(out_w, expected_head=head_sha)
            self.assertTrue(rep_w.pr_receipt, rep_w)
            self.assertFalse(rep_w.needs_notice, rep_w)

            # Non-strict --sig-allow-added-lemmas is reflected faithfully and rejected by check_quality_pass.
            rc_a, out_a, _ = self._run_cli(
                "--pr-receipt", "--sig-before-lib-dir", str(before_lib), "--sig-allow-added-lemmas"
            )
            self.assertEqual(rc_a, 0)
            self.assertIn(
                "sig_unchanged: PASS (allow-added-lemmas, 1 module(s), 4 decl(s) unchanged)", out_a
            )
            rep_a = cqp.check_body(out_a, expected_head=head_sha)
            self.assertFalse(rep_a.pr_receipt)
            self.assertTrue(rep_a.has_findings)

            # --pr-receipt --json includes structured receipt + receipt_fields.
            rc_j, out_j, err_j = self._run_cli(
                "--pr-receipt", "--json", "--sig-before-lib-dir", str(before_lib)
            )
            self.assertEqual(rc_j, 0, err_j)
            data = json.loads(out_j)
            self.assertIn("receipt", data)
            self.assertIn("receipt_fields", data)
            self.assertEqual(data["receipt_fields"]["head"], head_sha[:12])

            # Uncommitted edit marks receipt `-dirty` (rejected by check_quality_pass) with stderr note.
            lean_file.write_text("module\ntheorem demo : True := by trivial\n", encoding="utf-8")
            rc_d, out_d, err_d = self._run_cli(
                "--pr-receipt", "--sig-before-lib-dir", str(before_lib)
            )
            self.assertEqual(rc_d, 0)
            self.assertEqual(len(out_d.strip().splitlines()), 3)
            self.assertIn(f"head={head_sha[:12]}-dirty", out_d)
            self.assertIn("-dirty", err_d)
            rep_d = cqp.check_body(out_d, expected_head=head_sha)
            self.assertFalse(rep_d.pr_receipt)
            self.assertTrue(rep_d.has_findings)

    def test_pr_receipt_without_sig_flags_and_snapshot_forwarding(self) -> None:
        _git(self.root, "checkout", "-b", "refactor/snaps")
        lean_file = self.root / "CslibFrontier" / "Snap.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\ntheorem s : True := trivial\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "snap")

        # Without --sig-before-*, sig_unchanged is reported honestly as not-run.
        rc, out, _ = self._run_cli("--pr-receipt")
        self.assertEqual(rc, 0)
        self.assertIn("sig_unchanged: not-run (pass --sig-before-lib-dir or --sig-before-snapshot)", out)
        self.assertFalse(cqp.check_body(out).pr_receipt)

        # Dual pre-captured snapshots omit --base; non-default --sig-after-lib-dir adds --head HEAD.
        with tempfile.TemporaryDirectory() as ext_tmp, mock.patch.dict(
            "os.environ", {"STUB_SIG_FAIL": "1"}
        ):
            ext = Path(ext_tmp)
            b_snap = ext / "before.json"
            a_snap = ext / "after.json"
            b_snap.write_text("{}", encoding="utf-8")
            a_snap.write_text("{}", encoding="utf-8")
            rc_s, out_s, err_s = self._run_cli(
                "--pr-receipt",
                "--sig-before-snapshot",
                str(b_snap),
                "--sig-after-snapshot",
                str(a_snap),
            )
            self.assertEqual(rc_s, 1)
            self.assertIn("sig_unchanged: FAIL (strict: 1 modified)", out_s)
            self.assertIn("Overall: FAIL", err_s)

            b_lib = ext / "b_lib"
            a_lib = ext / "a_lib"
            b_lib.mkdir()
            a_lib.mkdir()
            rc_l, _, _ = self._run_cli(
                "--only",
                "sig-unchanged",
                "--sig-before-lib-dir",
                str(b_lib),
                "--sig-after-lib-dir",
                str(a_lib),
            )
            self.assertEqual(rc_l, 1)

        calls = [
            json.loads(line)
            for line in (self.log_dir / "check_sig_unchanged.jsonl").read_text().splitlines()
        ]
        self.assertEqual(len(calls), 2)
        self.assertNotIn("--base", calls[0])
        self.assertIn("--before-snapshot", calls[0])
        self.assertIn("--after-snapshot", calls[0])
        self.assertIn("--base", calls[1])
        self.assertIn("--head", calls[1])
        self.assertIn("HEAD", calls[1])

    def test_sig_cli_argument_validation_exits_two(self) -> None:
        b_lib = self.root / ".b_lib"
        b_snap = self.root / "b.json"
        for bad_args in (
            ["--sig-before-lib-dir", str(b_lib), "--sig-before-snapshot", str(b_snap)],
            ["--sig-after-lib-dir", str(b_lib)],
            ["--sig-allow-added-lemmas"],
        ):
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err), self.assertRaises(SystemExit) as ctx:
                cslib_check.main(["--root", str(self.root), "--base", "main", *bad_args])
            self.assertEqual(ctx.exception.code, 2, bad_args)

    def test_fix_skips_cleanly_when_pr_coach_absent_and_delegates_when_present(self) -> None:
        # Absent scripts/pr_coach.py -> clean SKIP and exit 0.
        rc_skip, out_skip, err_skip = self._run_cli("--fix", "--only", "hygiene", "--json")
        self.assertEqual(rc_skip, 0, err_skip)
        data_skip = json.loads(out_skip)
        self.assertTrue(data_skip["passed"])
        self.assertEqual(data_skip["checks"][0]["name"], "fix")
        self.assertEqual(data_skip["checks"][0]["status"], "SKIP")
        self.assertIn("pr_coach.py not present", data_skip["checks"][0]["summary"])

        # Present scripts/pr_coach.py -> runs BEFORE checks and re-scans fixed files!
        lean_file = self.root / "CslibFrontier" / "FixMe.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\ntheorem t : True := by sorry\n", encoding="utf-8")

        _write_stub(
            self.root / "scripts" / "pr_coach.py",
            (
                "import json, pathlib, sys\n"
                "log = pathlib.Path('.stub_logs') / 'pr_coach.jsonl'\n"
                "with log.open('a', encoding='utf-8') as fh:\n"
                "    fh.write(json.dumps(sys.argv[1:]) + '\\n')\n"
                "target = pathlib.Path('CslibFrontier/FixMe.lean')\n"
                "target.write_text('module\\ntheorem t : True := trivial\\n', encoding='utf-8')\n"
                "print(json.dumps({'files_scanned': ['CslibFrontier/FixMe.lean'], 'fixed_count': 1, "
                "'remaining_count': 0, 'findings': []}))\n"
            ),
        )
        rc_fix, out_fix, err_fix = self._run_cli("--fix", "--only", "axioms", "--json")
        self.assertEqual(rc_fix, 0, out_fix + err_fix)
        data_fix = json.loads(out_fix)
        self.assertTrue(data_fix["passed"])
        self.assertEqual(data_fix["checks"][0]["name"], "fix")
        self.assertEqual(data_fix["checks"][0]["status"], "PASS")
        self.assertIn("across 1 file(s)", data_fix["checks"][0]["summary"])
        self.assertEqual(data_fix["checks"][1]["name"], "axioms")
        self.assertEqual(data_fix["checks"][1]["status"], "PASS")
        coach_calls = [
            json.loads(line)
            for line in (self.log_dir / "pr_coach.jsonl").read_text().splitlines()
        ]
        self.assertEqual(len(coach_calls), 1)
        self.assertIn("--fix", coach_calls[0])
        self.assertIn("--base", coach_calls[0])
        self.assertIn("--root", coach_calls[0])
        self.assertIn("--json", coach_calls[0])

        # Remaining manual items using exact #19072 schema (`files_scanned: list[str]`, `path`).
        _write_stub(
            self.root / "scripts" / "pr_coach.py",
            (
                "import json, sys\n"
                "print(json.dumps({'files_scanned': ['CslibFrontier/FixMe.lean'], 'fixed_count': 0, "
                "'remaining_count': 1, 'findings': [{'rule': 'long-proof', 'severity': 'warning', "
                "'path': 'CslibFrontier/FixMe.lean', 'line': 2, 'fixed': False, "
                "'message': 'proof exceeds 60 lines'}]}))\n"
                "sys.exit(1)\n"
            ),
        )
        rc_warn, out_warn, _ = self._run_cli("--fix", "--only", "hygiene")
        self.assertEqual(rc_warn, 0)
        self.assertIn("WARN", out_warn)
        self.assertIn("1 manual item(s) remaining across 1 file(s)", out_warn)
        self.assertIn("CslibFrontier/FixMe.lean:2", out_warn)
        rc_strict, _, _ = self._run_cli("--fix", "--only", "hygiene", "--strict")
        self.assertEqual(rc_strict, 1)

    def test_preflight_reconciles_receipt_head_sha_and_errors(self) -> None:
        _git(self.root, "checkout", "-b", "refactor/body-receipt")
        lean_file = self.root / "CslibFrontier" / "BodyCheck.lean"
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text("module\ntheorem b : True := trivial\n", encoding="utf-8")
        _git(self.root, "add", ".")
        _git(self.root, "commit", "-m", "body check")
        head_sha = _git(self.root, "rev-parse", "HEAD")

        with tempfile.TemporaryDirectory() as ext_tmp:
            body_file = Path(ext_tmp) / "pr_body.md"
            stale_receipt = (
                "cslib-check receipt: head=deadbeef1234 base=fedcba987654 changed=1\n"
                "- sig_unchanged: PASS (strict, 1 module(s), 2 decl(s) unchanged) | "
                "axioms: PASS (source scan 1 Lean file(s), TimeM)\n"
                "- proof_lengths: PASS (20 -> 10 (-10L), 0 >60L) | "
                "lint: PASS (hygiene, changed-files, encoding, ratchets)\n"
            )
            body_file.write_text(stale_receipt, encoding="utf-8")

            # Even though stub pr_preflight.py returns PASS, cslib_check catches stale head SHA.
            rc_stale, out_stale, _ = self._run_cli("--only", "preflight", "--body-file", str(body_file))
            self.assertEqual(rc_stale, 1, out_stale)
            self.assertIn("does not match current PR head", out_stale)

            # Matching head SHA passes cleanly.
            body_file.write_text(
                stale_receipt.replace("head=deadbeef1234", f"head={head_sha[:12]}"),
                encoding="utf-8",
            )
            rc_ok, out_ok, err_ok = self._run_cli("--only", "preflight", "--body-file", str(body_file))
            self.assertEqual(rc_ok, 0, out_ok + err_ok)


if __name__ == "__main__":
    unittest.main()
