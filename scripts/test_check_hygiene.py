"""Unit tests for scripts/check_hygiene.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_hygiene  # noqa: E402
import proof_lengths  # noqa: E402


class CheckHygieneTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name)
        (self.root / "CslibFrontier").mkdir()
        (self.root / "CslibFrontierTests").mkdir()

    def write(self, rel: str, content: str) -> pathlib.Path:
        p = self.root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
        return p

    def test_clean_candidate_module_passes(self) -> None:
        p = self.write(
            "CslibFrontier/Clean.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "-- Justified heartbeat bump for large polynomial ring normalizer.\n"
            "set_option maxHeartbeats 400000 in\n"
            "theorem demo : True := by\n"
            "  simp only [and_self]\n"
            "  simp +decide only [and_self]\n"
            "  simp (config := { decide := true }) only [and_self]\n"
            "  simp\n",
        )
        self.assertEqual(check_hygiene.check_file(p, root=self.root, check_simp=True), [])

    def test_missing_upstream_marker_fails(self) -> None:
        p = self.write("CslibFrontier/NoMarker.lean", "module\ntheorem demo : True := trivial\n")
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1)
        self.assertIn("missing or invalid `-- upstream:` marker", errors[0])

    def test_upstream_marker_must_be_a_standalone_line_comment(self) -> None:
        examples = (
            '/- Example:\n-- upstream: candidate\n-/\n',
            '/- Outer /- nested -/\n-- upstream: candidate\n-/\n',
            'def text := "\n-- upstream: candidate\n"\n',
            'def text := r##"\n-- upstream: candidate\n"##\n',
            'def value := 0 -- upstream: candidate\n',
        )
        for example in examples:
            with self.subTest(example=example):
                p = self.write("CslibFrontier/NoMarker.lean", "module\n" + example)
                self.assertEqual(check_hygiene.check_file(p, root=self.root),
                                 ["CslibFrontier/NoMarker.lean: missing or invalid `-- upstream:` marker"])

    def test_standalone_upstream_status_forms_pass(self) -> None:
        statuses = ("candidate", "submitted #123 @deadbeef",
                    "vendored contributor:feature/api @deadbeef (unsubmitted)",
                    "merged @deadbeef", "local-only (test scaffolding)")
        for status in statuses:
            for indent in ("", "  "):
                with self.subTest(status=status, indent=indent):
                    p = self.write("CslibFrontier/Marker.lean",
                                   f"module\n{indent}-- upstream: {status}\n")
                    self.assertEqual(check_hygiene.check_file(p, root=self.root), [])

    def test_candidate_marker_examples_do_not_enable_simp_check(self) -> None:
        for example in ('/-\n-- upstream: candidate\n-/\n',
                        'def text := r#"\n-- upstream: candidate\n"#\n'):
            with self.subTest(example=example):
                p = self.write(
                    "CslibFrontier/Local.lean",
                    "module\n-- upstream: local-only (test scaffolding)\n" + example
                    + "theorem demo : True := by\n  simp\n  trivial\n",
                )
                self.assertEqual(check_hygiene.check_file(p, root=self.root, check_simp=True), [])

    OPTION_CASES = (
        (check_hygiene.HEARTBEAT_LIMIT, "heartbeat_caps", 400000, 100000, 300000, 500000,
         "400_000", "0x61A80", check_hygiene.load_heartbeat_allowlist,
         check_hygiene.check_heartbeat_allowlist_stale),
        (check_hygiene.REC_DEPTH_LIMIT, "rec_depth_caps", 2048, 256, 1024, 4096,
         "2_048", "0x800", check_hygiene.load_rec_depth_allowlist,
         check_hygiene.check_rec_depth_allowlist_stale),
    )

    def option_module(self, option: str, rel: str, value: int | str) -> pathlib.Path:
        return self.write(
            rel,
            "module\n"
            "-- upstream: candidate\n\n"
            "-- Justified: a large closed certificate.\n"
            f"set_option {option} {value} in\n"
            "theorem demo : True := trivial\n",
        )

    def test_option_above_default_requires_allowlist(self) -> None:
        for spec, kw, above, small, *_ in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                p = self.option_module(spec.option, "CslibFrontier/Big.lean", above)
                errors = check_hygiene.check_file(p, root=self.root, **{kw: {}})
                self.assertEqual(len(errors), 1)
                self.assertIn(f"exceeds the {spec.default} default", errors[0])
                self.assertIn(spec.allowlist_rel, errors[0])
                # The default itself, and smaller budgets, need no entry.
                for ok_val in (spec.default, small):
                    q = self.option_module(spec.option, "CslibFrontier/Default.lean", ok_val)
                    self.assertEqual(check_hygiene.check_file(q, root=self.root, **{kw: {}}), [])

    def test_option_allowlist_cap_is_enforced(self) -> None:
        for spec, kw, above, _, low, *_ in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                p = self.option_module(spec.option, "CslibFrontier/Big.lean", above)
                # Budget check is off without caps.
                self.assertEqual(check_hygiene.check_file(p, root=self.root), [])
                ok = {"CslibFrontier/Big.lean": above}
                self.assertEqual(check_hygiene.check_file(p, root=self.root, **{kw: ok}), [])
                errors = check_hygiene.check_file(
                    p, root=self.root, **{kw: {"CslibFrontier/Big.lean": low}})
                self.assertEqual(len(errors), 1)
                self.assertIn(f"exceeds its allowlisted cap {low}", errors[0])

    def test_quoted_or_commented_budgets_cannot_justify_caps(self) -> None:
        for spec, kw, above, *_, check_stale in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                example = f"set_option {spec.option} {above} in"
                rel = "CslibFrontier/Quoted.lean"
                p = self.write(
                    rel, "module\n-- upstream: candidate\n\n"
                    f'-- An earlier version used {example} here.\n'
                    f'def line := "{example}"\n'
                    f'def raw := r#""{example}""#\n'
                    f'def fmt := s!"\\{{ {example} {{1}}"\n'
                    f'def braced := "{{(by {example} exact 0 : Nat)}}"\n'
                    f'def nested := s!"{{"{example}"}}"\n',
                )
                self.assertEqual(check_hygiene.check_file(p, root=self.root, **{kw: {}}), [])
                self.assertIn("has no budget above", check_stale({rel: above}, self.root)[0])

    def test_stale_option_allowlist_entries_are_reported(self) -> None:
        for spec, _, above, small, _, excess, _, _, _, check_stale in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                self.option_module(spec.option, "CslibFrontier/Big.lean", above)
                self.option_module(spec.option, "CslibFrontier/Small.lean", small)
                caps = {"CslibFrontier/Big.lean": excess, "CslibFrontier/Small.lean": above,
                        "CslibFrontier/Gone.lean": above}
                errors = check_stale(caps, root=self.root)
                self.assertEqual(len(errors), 3, errors)
                self.assertTrue(any(f"cap {excess} exceeds its largest budget {above}" in e
                                    for e in errors))
                self.assertTrue(any(f"`CslibFrontier/Small.lean` has no budget above {spec.default}"
                                    in e for e in errors))
                self.assertTrue(any("`CslibFrontier/Gone.lean` does not exist" in e
                                    for e in errors))
                self.assertEqual(check_stale({"CslibFrontier/Big.lean": above}, root=self.root), [])

    def test_option_alternate_forms_are_checked(self) -> None:
        for spec, kw, above, _, _, _, alt_under, alt_hex, *_ in self.OPTION_CASES:
            settings = [
                f"set_option {spec.option} {alt_under} in\ntheorem demo : True := trivial",
                f"set_option {spec.option} {alt_hex} in\ntheorem demo : True := trivial",
                f"set_option {spec.option}\n  {above} in\ntheorem demo : True := trivial",
                f"theorem demo : True := by set_option {spec.option} {above} in trivial",
                f"example : True := by\n  skip; set_option {spec.option} {above} in trivial",
            ]
            for setting in settings:
                with self.subTest(option=spec.option, setting=setting):
                    p = self.write("CslibFrontier/Big.lean", "module\n-- upstream: candidate\n\n"
                                   "-- Justified: closed certificate.\n" + setting + "\n")
                    errors = check_hygiene.check_file(p, root=self.root, **{kw: {}})
                    self.assertTrue(any(f"exceeds the {spec.default} default" in e for e in errors),
                                    errors)
                    self.assertEqual(check_hygiene.check_file(
                        p, root=self.root, **{kw: {"CslibFrontier/Big.lean": above}}), [])

    def test_zero_budget_requires_explicit_unlimited_cap(self) -> None:
        for spec, kw, above, _, _, excess, _, _, _, check_stale in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                p = self.option_module(spec.option, "CslibFrontier/Big.lean", 0)
                for caps in ({}, {"CslibFrontier/Big.lean": excess * 10}):
                    self.assertTrue(check_hygiene.check_file(p, root=self.root, **{kw: caps}))
                caps = {"CslibFrontier/Big.lean": 0}
                self.assertEqual(check_hygiene.check_file(p, root=self.root, **{kw: caps}), [])
                self.assertEqual(check_stale(caps, self.root), [])
                self.option_module(spec.option, "CslibFrontier/Big.lean", above)
                self.assertTrue(check_stale(caps, self.root))

    def test_unparsed_option_budget_fails_closed(self) -> None:
        for spec, kw, above, *_ in self.OPTION_CASES:
            for token in ("unlimited", "-1", f"{above}oops"):
                with self.subTest(option=spec.option, token=token):
                    p = self.option_module(spec.option, "CslibFrontier/Big.lean", token)
                    errors = check_hygiene.check_file(
                        p, root=self.root, **{kw: {"CslibFrontier/Big.lean": 0}})
                    self.assertTrue(any("cannot parse" in e for e in errors), errors)

    def test_inline_and_multiline_options_require_justification(self) -> None:
        for setting in ("example : True := by set_option maxHeartbeats 400000 in trivial",
                        "set_option maxRecDepth\n  1000 in\nexample : True := trivial"):
            with self.subTest(setting=setting):
                p = self.write("CslibFrontier/Big.lean", "module\n-- upstream: candidate\n"
                               "/-- Routine declaration documentation. -/\n"
                               + setting + "\n")
                errors = check_hygiene.check_file(p, root=self.root)
                self.assertTrue(any("justifying comment" in e for e in errors), errors)

    def test_options_in_interpolated_terms_are_checked(self) -> None:
        # Interpolation braces contain executable Lean terms, including tactic proofs.
        for spec, _, value, *_, check_stale in self.OPTION_CASES:
            budget = f"set_option {spec.option} {value} in exact 0"
            term = f"{{(by {budget} : Nat)}}"
            for expr in (
                f's! "{term}"',
                f'dbg_trace "{term}"; 0',
                's!"{{fst := (by ' + budget + '), snd := 1 : Nat × Nat}}"',
                's!"{(by let _ := "}"; ' + budget + ' : Nat)}"',
                f'(throwError "{term}" : Lean.CoreM Unit)',
                f'(do trace[Meta.debug] "{term}" : Lean.CoreM Unit)',
            ):
                with self.subTest(option=spec.option, expr=expr):
                    rel = "CslibFrontier/Interpolation.lean"
                    p = self.write(rel, "module\n-- upstream: candidate\nimport Lean\n"
                                   + "\n" * 4 + f"def text := {expr}\n")
                    errors = check_hygiene.check_file(p, root=self.root, heartbeat_caps={},
                                                      rec_depth_caps={})
                    self.assertEqual(len(errors), 2, errors)
                    self.assertTrue(all(e.startswith(f"{rel}:8:") for e in errors), errors)
                    self.assertIn("requires a justifying comment", errors[0])
                    self.assertIn(f"exceeds the {spec.default} default", errors[1])
                    self.assertEqual(check_stale({rel: value}, self.root), [])

    def test_option_allowlist_parsing_and_defaults(self) -> None:
        for spec, _, above, _, _, _, _, _, load_fn, check_stale in self.OPTION_CASES:
            with self.subTest(option=spec.option):
                path = self.write(spec.allowlist_rel,
                                  f"# header\n\nCslibFrontier/Big.lean {above}  # note\n")
                self.assertEqual(load_fn(path), {"CslibFrontier/Big.lean": above})
                self.assertEqual(load_fn(self.root / "missing.txt"), {})
                bad = self.write("scripts/bad.txt", "CslibFrontier/Big.lean lots\n")
                with self.assertRaises(ValueError):
                    load_fn(bad)
                # Exercise the default-path loader and stale checker on the repository allowlist.
                repo_caps = load_fn()
                self.assertIsInstance(repo_caps, dict)
                self.assertEqual(check_stale(repo_caps), [])

    def test_unjustified_set_option_fails(self) -> None:
        p = self.write(
            "CslibFrontier/UnjustifiedOption.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "\n\n\n"
            "set_option maxHeartbeats 400000 in\n"
            "theorem demo : True := trivial\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1)
        self.assertIn("requires a justifying comment", errors[0])

    def test_set_option_justified_on_the_next_line_passes(self) -> None:
        p = self.write(
            "CslibFrontier/MathlibStyleOption.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "\n\n\n"
            "set_option maxHeartbeats 400000 in\n"
            "-- Mathlib's maxHeartbeats linter expects the reason on this line.\n"
            "theorem demo : True := trivial\n",
        )
        self.assertEqual(check_hygiene.check_file(p, root=self.root), [])

    def test_forbidden_tokens_and_nonterminal_simp(self) -> None:
        p = self.write(
            "CslibFrontier/BadProof.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "axiom bad_ax : False\n"
            "theorem t1 : True := by\n"
            "  simp\n"
            "  exact trivial\n"
            "theorem t2 : True := by sorry\n",
        )
        errors = check_hygiene.check_file(p, root=self.root, check_simp=True)
        self.assertEqual(len(errors), 3)
        self.assertTrue(any("forbidden custom `axiom`" in e for e in errors))
        self.assertTrue(any("non-terminal bare `simp`" in e for e in errors))
        self.assertTrue(any("forbidden `sorry`" in e for e in errors))

    def test_opaque_forbidden_in_library_but_allowed_in_tests(self) -> None:
        lib = self.write(
            "CslibFrontier/HasOpaque.lean",
            "module\n"
            "-- upstream: candidate\n"
            "opaque secret : Nat := 0\n"
            "@[inline]\n"
            "public noncomputable opaque secret2 : Nat := 1\n"
            "open Nat in opaque secret3 : Nat := 2\n"
            "set_option linter.unusedVariables false in opaque secret4 : Nat := 3\n"
            'macro "mk" : command => `(\n'
            "  opaque quoted : Nat := 0)\n",
        )
        self.assertEqual(
            check_hygiene.check_file(lib, root=self.root),
            [
                "CslibFrontier/HasOpaque.lean:3: forbidden `opaque` declaration",
                "CslibFrontier/HasOpaque.lean:5: forbidden `opaque` declaration",
                "CslibFrontier/HasOpaque.lean:6: forbidden `opaque` declaration",
                "CslibFrontier/HasOpaque.lean:7: forbidden `opaque` declaration",
            ],
        )
        test_file = self.write(
            "CslibFrontierTests/StuckTerm.lean",
            "module\n"
            "opaque unknownNat : Nat := 0\n",
        )
        self.assertEqual(check_hygiene.check_file(test_file, root=self.root), [])

    def test_unsafe_and_implemented_by_forbidden_in_library_but_allowed_in_tests(self) -> None:
        lib = self.write(
            "CslibFrontier/HasUnsafe.lean",
            "module\n"
            "-- upstream: candidate\n"
            "unsafe def rawCast (x : Nat) : Nat := x\n"
            "@[inline]\n"
            "public unsafe inductive RawBox where\n"
            "open Nat in unsafe def rawCast2 (x : Nat) : Nat := x\n"
            "@[implemented_by rawCast]\n"
            "def spec1 (x : Nat) : Nat := x\n"
            "@[\n"
            "  inline,\n"
            "  implemented_by rawCast\n"
            "]\n"
            "def spec2 (x : Nat) : Nat := x\n"
            "attribute [implemented_by rawCast] spec1\n"
            "-- unsafe def inComment : Nat := 0\n"
            "/-- Mentioning `unsafe` and `@[implemented_by]` in docs is fine. -/\n"
            "@[aesop unsafe 90% apply (rule_sets := [PolyTime])]\n"
            "theorem aesopRule : True := trivial\n"
            "attribute [aesop unsafe 75% apply] aesopRule\n"
            'macro "mk" : command => `(\n'
            "  unsafe def quoted : Nat := 0)\n",
        )
        self.assertEqual(
            check_hygiene.check_file(lib, root=self.root),
            [
                "CslibFrontier/HasUnsafe.lean:3: forbidden `unsafe` declaration",
                "CslibFrontier/HasUnsafe.lean:5: forbidden `unsafe` declaration",
                "CslibFrontier/HasUnsafe.lean:6: forbidden `unsafe` declaration",
                "CslibFrontier/HasUnsafe.lean:7: forbidden `implemented_by` attribute",
                "CslibFrontier/HasUnsafe.lean:9: forbidden `implemented_by` attribute",
                "CslibFrontier/HasUnsafe.lean:14: forbidden `implemented_by` attribute",
            ],
        )
        test_file = self.write(
            "CslibFrontierTests/UnsafeFixture.lean",
            "module\n"
            "unsafe def testImpl (x : Nat) : Nat := x\n"
            "@[implemented_by testImpl]\n"
            "def testSpec (x : Nat) : Nat := x\n",
        )
        self.assertEqual(check_hygiene.check_file(test_file, root=self.root), [])

    def test_added_only_max_lines_checks_new_files_and_skips_existing_or_renamed(self) -> None:
        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=self.root, text=True)

        long_body = "module\n-- upstream: candidate\n" + "".join(f"-- line {i}\n" for i in range(10))
        self.write("CslibFrontier/ExistingLong.lean", long_body)
        git("init", "-q", "-b", "main")
        git("config", "user.name", "Fixture")
        git("config", "user.email", "fixture@example.invalid")
        git("add", ".")
        git("commit", "-qm", "base")
        base = git("rev-parse", "HEAD").strip()

        def run(*argv: str) -> tuple[int, str, str]:
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = check_hygiene.main(list(argv), root=self.root)
            return code, out.getvalue(), err.getvalue()

        # No added files: passes without requiring references.bib, AGENTS.md, or ROADMAP.md.
        code, _, err = run("--added-only", "--base", base, "--max-lines", "5", "--lines-only")
        self.assertEqual((code, err), (0, ""))

        # Renaming an existing long file is excluded by -M.
        git("mv", "CslibFrontier/ExistingLong.lean", "CslibFrontier/RenamedLong.lean")
        code, _, err = run("--added-only", "--base", base, "--max-lines", "5", "--lines-only")
        self.assertEqual((code, err), (0, ""))

        # --lines-only reports only line-count errors (no duplicate missing-upstream diagnostic).
        new_long_body = "module\n" + "".join(f"-- distinct new line {i}\n" for i in range(11))
        self.write("CslibFrontier/NewLong.lean", new_long_body)
        code, _, err = run("--added-only", "--base", base, "--max-lines", "5", "--lines-only")
        self.assertEqual(code, 1)
        self.assertEqual(
            err.strip(),
            "ERROR: CslibFrontier/NewLong.lean: file has 12 lines (exceeds limit of 5)",
        )
        git("add", "CslibFrontier/NewLong.lean")
        git("commit", "-qm", "add long file")
        code, _, err = run("--added-only", "--base", base, "--max-lines", "5", "--lines-only")
        self.assertEqual(code, 1)
        self.assertIn("CslibFrontier/NewLong.lean: file has 12 lines (exceeds limit of 5)", err)
        self.assertNotIn("RenamedLong.lean", err)

        # Flag conflicts fail with argparse status 2.
        for bad_argv in (
            ["--base", base],
            ["--added-only", "CslibFrontier/NewLong.lean"],
            ["--lines-only"],
        ):
            with self.assertRaises(SystemExit) as raised:
                with contextlib.redirect_stderr(io.StringIO()):
                    check_hygiene.parse_args(bad_argv)
            self.assertEqual(raised.exception.code, 2)

    def test_simp_closed_by_finishing_tactic_is_terminal(self) -> None:
        p = self.write(
            "CslibFrontier/FinishingSimp.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "theorem t1 (n : Nat) (h : n < 3) : n < 4 := by\n"
            "  simp [Nat.lt_succ_iff] at h\n"
            "  omega\n"
            "theorem t2 (n : Nat) : n < 4 ∨ True := by\n"
            "  constructor\n"
            "  · simp\n"
            "    omega\n"
            "  · trivial\n"
            "theorem t3 (n : Nat) (h : n < 3) : n < 4 := by\n"
            "  simp at h\n"
            "  omega\n"
            "  done\n"
            "theorem t4 (n : Nat) (h : n < 3) : n < 4 := by\n"
            "  simp at h\n"
            "  rw [h]\n",
        )
        errors = check_hygiene.check_file(p, root=self.root, check_simp=True)
        self.assertEqual(sorted(int(e.split(":")[1]) for e in errors), [13, 17])

    def test_simp_closed_by_lrat_tauto_variants(self) -> None:
        # `check_hygiene.py` accepts CDCL-mode `lrat_tauto` after `simp`; note that Mathlib's
        # `linter.flexible` still rejects bare `simp` on the goal or on a hypothesis named in
        # `lrat_tauto [...]`, so `t2`/`t3` pass an unrelated `other` term.
        p = self.write(
            "CslibFrontier/FinishingLrat.lean",
            "module\n"
            "-- upstream: candidate\n\n"
            "theorem t1 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto\n"
            "theorem t2 (P : Prop) (h : P ∧ True) (other : P) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto -hyps [other]\n"
            "theorem t3 (P : Prop) (h : P ∧ True) (other : P) : P ∨ True := by\n"
            "  constructor\n"
            "  · simp at h\n"
            "    lrat_tauto [other]\n"
            "  · trivial\n"
            "theorem t4 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto\n"
            "  done\n"
            "theorem t5 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto?\n"
            "theorem t6 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto!\n"
            "theorem t7 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto'\n"
            "theorem t8 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto using cert\n"
            "theorem t9 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  lrat_tauto [h] using cert\n"
            "theorem t10 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  finset_card\n"
            "theorem t11 (P : Prop) (h : P ∧ True) : P := by\n"
            "  simp at h\n"
            "  wram_omega\n",
        )
        errors = check_hygiene.check_file(p, root=self.root, check_simp=True)
        self.assertEqual(sorted(int(e.split(":")[1]) for e in errors),
                         [16, 20, 23, 26, 29, 32, 35, 38])

    def test_quote_characters_do_not_hide_forbidden_theorem(self) -> None:
        for literal in ("'\"'", r"'\"'"):
            with self.subTest(literal=literal):
                p = self.write(
                    "CslibFrontier/Quote.lean",
                    "module\n-- upstream: candidate\n"
                    f"def quote : Char := {literal}\n"
                    "theorem hole : True := by sorry\n"
                    f"def quoteAgain : Char := {literal}\n",
                )
                self.assertEqual(check_hygiene.check_file(p, root=self.root),
                                 ["CslibFrontier/Quote.lean:4: forbidden `sorry`"])

    def test_character_masks_preserve_offsets_and_count_literal_proofs(self) -> None:
        literals = ("'a'", "'é'", "'😊'", "'('", "')'", "'['", "']'", "'{'", "'}'",
                    r"'\''", r"'\\'", r"'\n'", r"'\r'",
                    r"'\t'", r"'\x22'", r"'\u0022'")
        for literal in literals:
            with self.subTest(literal=literal):
                text = f"theorem quoted : {literal} = {literal} := by\n  rfl\n"
                code, syntax = proof_lengths.masks(text)
                self.assertEqual(code, text)
                self.assertEqual(len(syntax), len(text))
                self.assertEqual([i for i, c in enumerate(syntax) if c == "\n"],
                                 [i for i, c in enumerate(text) if c == "\n"])
                self.assertEqual(syntax.count("'"), 0)
                rows = proof_lengths.scan(text, "CslibFrontier/Quote.lean")
                self.assertEqual([(row["name"], row["body_lines"]) for row in rows],
                                 [("quoted", 1)])

    def test_primed_identifiers_are_not_character_literals(self) -> None:
        names = ("lemma'a'", "lemma!'a'", "lemma?'a'", "α'a'")
        text = "\n".join(f"theorem {name} : True := True.intro" for name in names)
        code, syntax = proof_lengths.masks(text)
        self.assertEqual((code, syntax), (text, text))
        self.assertEqual([row["name"] for row in proof_lengths.scan(text, "CslibFrontier/Prime.lean")],
                         list(names))

    def test_character_literal_text_in_strings_and_comments_is_ignored(self) -> None:
        p = self.write(
            "CslibFrontier/QuotedText.lean",
            "module\n-- upstream: candidate\n"
            r'''def text := "'\"' sorry"''' + "\n"
            "-- '\"' sorry\n"
            "/- outer '\"' /- sorry -/ comment -/\n"
            "def quote : Char := '\"'\n"
            "theorem hole : True := by native_decide\n",
        )
        self.assertEqual(check_hygiene.check_file(p, root=self.root),
                         ["CslibFrontier/QuotedText.lean:7: forbidden `native_decide`"])

    def test_docstring_markdown_links_and_module_paths_from_1358_and_1367(self) -> None:
        self.write(
            "CslibFrontier/Computability/Circuit/Monotone/Clique/LogarithmicPetals.lean",
            "module\n-- upstream: candidate\n",
        )
        self.write(
            "CslibFrontier/Computability/Circuit/Monotone/Clique/Asymptotic.lean",
            "module\n-- upstream: candidate\n",
        )
        self.write(
            "CslibFrontier/Logics/Propositional/ClauseSet/Sparsification/Tree.lean",
            "module\n-- upstream: candidate\n",
        )

        # Before #1358: bare sibling `.html` link, root-relative `.lean` code spans, and brace-expanded paths.
        broken_1358 = self.write(
            "CslibFrontier/Broken1358.lean",
            "module\n-- upstream: candidate\n"
            "/-!\n"
            "[LogarithmicPetals](LogarithmicPetals.html) gives stronger bounds.\n"
            "See `Monotone/Clique/Asymptotic.lean` and `Sparsification/Tree.lean`.\n"
            "Adapted from `LeanTrominoes/SAT/Planar/PlanarThreeSATGadgets.lean` and\n"
            "`SAT/ThreeSAT/PeriodicThreeSATThree{,Correctness,ExactSize}.lean`.\n"
            "-/\n",
        )
        errors_1358 = check_hygiene.check_file(broken_1358, root=self.root)
        self.assertEqual(len(errors_1358), 5, errors_1358)
        self.assertIn("CslibFrontier/Broken1358.lean:4: invalid docstring Markdown link target `LogarithmicPetals.html`",
                      errors_1358[0])
        self.assertIn("CslibFrontier/Broken1358.lean:5: invalid docstring module path `Monotone/Clique/Asymptotic.lean`",
                      errors_1358[1])
        self.assertIn("CslibFrontier/Broken1358.lean:5: invalid docstring module path `Sparsification/Tree.lean`",
                      errors_1358[2])
        self.assertIn("CslibFrontier/Broken1358.lean:6: invalid docstring module path `LeanTrominoes/SAT/Planar/PlanarThreeSATGadgets.lean`",
                      errors_1358[3])
        self.assertIn("CslibFrontier/Broken1358.lean:7: invalid docstring module path `SAT/ThreeSAT/PeriodicThreeSATThree{,Correctness,ExactSize}.lean`",
                      errors_1358[4])

        # After #1358: root-qualified `CslibFrontier/...` paths, external URLs, bare filenames without `/`, and dependency paths.
        fixed_1358 = self.write(
            "CslibFrontier/Fixed1358.lean",
            "module\n-- upstream: candidate\n"
            "/-!\n"
            "[LogarithmicPetals](CslibFrontier/Computability/Circuit/Monotone/Clique/LogarithmicPetals.html)\n"
            "gives stronger bounds than `CslibFrontier/Computability/Circuit/Monotone/Clique/Asymptotic.lean`\n"
            "and `CslibFrontier/Logics/Propositional/ClauseSet/Sparsification/Tree.lean` (`Game.lean`).\n"
            "Also see `Cslib/Foundations/Data/BitString.lean`, `Mathlib/Data/Nat/Log.lean`,\n"
            "[#anchor](#section-anchor), [decl](##SomeDecl), and\n"
            "[PlanarThreeSATGadgets.lean](https://github.com/edemaine/lean-trominoes/blob/6d5b36c15cec6cb18d30137b7f1c7fb92ea24332/LeanTrominoes/SAT/Planar/PlanarThreeSATGadgets.lean).\n"
            "-/\n",
        )
        self.assertEqual(check_hygiene.check_file(fixed_1358, root=self.root), [])

        # Before #1367: unescaped bracketed notation `MCSP-C[s](y)` parsed as a Markdown link.
        broken_1367 = self.write(
            "CslibFrontier/Broken1367.lean",
            "module\n-- upstream: candidate\n"
            "/-!\n"
            "> • D is never incorrect. For each y, D(y) ∈ {MCSP-C[s](y), \"?\"}.\n"
            "-/\n",
        )
        errors_1367 = check_hygiene.check_file(broken_1367, root=self.root)
        self.assertEqual(len(errors_1367), 1, errors_1367)
        self.assertIn("CslibFrontier/Broken1367.lean:4: invalid docstring Markdown link target `y`",
                      errors_1367[0])

        # After #1367: escaped `MCSP-C\[s\](y)`, math spans `$...[A, H](\lambda)$`, and inline code `` `MCSP-C[s](y)` ``.
        fixed_1367 = self.write(
            "CslibFrontier/Fixed1367.lean",
            "module\n-- upstream: candidate\n"
            "-- Ordinary comment `Foo/Bar.lean` and MCSP-C[s](y) are not docstrings.\n"
            "/- Non-doc block comment `Foo/Bar.lean` and MCSP-C[s](y) -/\n"
            "/-!\n"
            "> • D is never incorrect. For each y, D(y) ∈ {MCSP-C\\[s\\](y), \"?\"}.\n"
            "Math span $\\mathsf{Adv}^{\\text{cr}}[\\mathcal{A}, H](\\lambda)$ and code `MCSP-C[s](y)`.\n"
            "Link with code label [`LeanTrominoes/SAT/Planar/PlanarThreeSATGadgets.lean`](https://example.com/file.lean).\n"
            "-/\n",
        )
        self.assertEqual(check_hygiene.check_file(fixed_1367, root=self.root), [])

    def test_docstring_reference_link_targets(self) -> None:
        self.write("CslibFrontier/Init.lean", "module\n-- upstream: candidate\n")
        bad_targets = (
            "/CslibFrontier/Init.lean",  # The reference-link gap reported in #1616.
            "CslibFrontier/Init.lean",
            "Init.html",
            "CslibFrontier/Missing.html#result",
            "CslibFrontier/../Init.html",
            "mailto:example@example.com",
        )
        for target in bad_targets:
            for destination in (target, f"<{target}>"):
                with self.subTest(destination=destination):
                    p = self.write(
                        "CslibFrontier/Reference.lean",
                        "module\n-- upstream: candidate\n/-!\nSee [consumer][adjacency].\n\n"
                        f"[adjacency]: {destination} 'Consumer'\n-/\n",
                    )
                    errors = check_hygiene.check_file(p, root=self.root)
                    self.assertEqual(len(errors), 1, errors)
                    self.assertIn(
                        f"CslibFrontier/Reference.lean:6: invalid docstring Markdown link target `{target}`",
                        errors[0],
                    )

        good = self.write(
            "CslibFrontier/Reference.lean",
            "module\n-- upstream: candidate\n/-!\n"
            "See [consumer][module], [external] and [anchor][].\n\n"
            "[module]: CslibFrontier/Init.html#result \"Init\"\n"
            " [external]: <https://example.com/paper.pdf> (Paper)\n"
            "   [anchor]: #result\n"
            "[dependency]: Mathlib/Data/Nat/Basic.html\n"
            "[next-line]:\n  <CslibFrontier/Init.html>\n"
            "-/\n",
        )
        self.assertEqual(check_hygiene.check_file(good, root=self.root), [])

    def test_reference_definitions_ignore_code_math_escapes_and_citation_prose(self) -> None:
        p = self.write(
            "CslibFrontier/ReferenceExamples.lean",
            "module\n-- upstream: candidate\n/-!\n"
            "```markdown\n[example]: Missing.html\n```\n"
            "`[inline]: Missing.html`\n"
            "`multiline\n[code]: Missing.html\n`\n"
            "$$\n[math]: Missing.html\n$$\n"
            "\\[escaped]: Missing.html\n"
            "    [indented]: Missing.html\n"
            "`x`[not-a-definition]: Missing.html\n"
            "[AroraBarak09]: for each input, the theorem applies.\n"
            "[real]: Missing.html\n-/\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("invalid docstring Markdown link target `Missing.html`", errors[0])
        self.assertIn(":18:", errors[0])

    def test_wrapped_citation_prose_is_not_a_reference_destination(self) -> None:
        p = self.write(
            "CslibFrontier/CitationProse.lean",
            "module\n-- upstream: candidate\n/-!\n"
            "[AroraBarak09, Theorem 1]: if\n"
            "the hypothesis holds, the conclusion follows.\n\n"
            "[AroraBarak09]: the\n"
            "first part of the result.\n\n"
            "[AroraBarak09]: /CslibFrontier/Init.lean\n"
            "[AroraBarak09]: <Missing>\n"
            "[ordinary-label]: Missing\n-/\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 3, errors)
        self.assertIn("`/CslibFrontier/Init.lean`", errors[0])
        self.assertIn("`Missing`", errors[1])
        self.assertIn("`Missing`", errors[2])

    def test_unmatched_backtick_does_not_hide_links_or_citations_in_later_paragraphs(self) -> None:
        doc = "Literal unmatched ` in prose.\n\n[broken]: Missing.html\n\n[Unknown2026]\n\nLater `code`."
        p = self.write(
            "CslibFrontier/Paragraphs.lean",
            "module\n-- upstream: candidate\n/-!\n" + doc + "\n-/\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("`Missing.html`", errors[0])
        self.assertEqual([key for _, key in check_hygiene.docstring_citations(doc)],
                         ["Unknown2026"])

    def test_reference_definition_next_line_and_dependency_existence(self) -> None:
        self.write(".lake/packages/mathlib/Mathlib/Existing.lean", "module\n")
        p = self.write(
            "CslibFrontier/Reference.lean",
            "module\n-- upstream: candidate\n/-!\n"
            "[missing]:\n   <Mathlib/Missing.html>\n"
            "[existing]: Mathlib/Existing.html\n-/\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("CslibFrontier/Reference.lean:4:", errors[0])
        self.assertIn("target dependency module `Mathlib/Missing.lean` does not exist", errors[0])

    def test_docstring_nonexistent_complexity_module_or_fenced_code_path_fails(self) -> None:
        p = self.write(
            "CslibFrontier/MissingTarget.lean",
            "module\n-- upstream: candidate\n"
            "/--\n"
            "Broken HTML target [Missing](CslibFrontier/DoesNotExist.html#sec) and\n"
            "missing module `CslibFrontier/AlsoMissing.lean`.\n"
            "```lean\n"
            "-- see Monotone/Clique/Asymptotic.lean\n"
            "```\n"
            "-/\n"
            "theorem demo : True := trivial\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 3, errors)
        self.assertIn("CslibFrontier/MissingTarget.lean:7: invalid docstring module path `Monotone/Clique/Asymptotic.lean`",
                      errors[0])
        self.assertIn("CslibFrontier/MissingTarget.lean:4: invalid docstring Markdown link target `CslibFrontier/DoesNotExist.html#sec`",
                      errors[1])
        self.assertIn("CslibFrontier/MissingTarget.lean:5: invalid docstring module path `CslibFrontier/AlsoMissing.lean`",
                      errors[2])

    def test_docstring_link_schemes_titles_and_angles(self) -> None:
        self.write("CslibFrontier/Init.lean", "module\n-- upstream: candidate\n")

        # doc-gen4's `extendLink` prefixes `getRoot` to `mailto:` and `//`, so both must fail;
        # single-quoted/parenthesized titles with bad targets must also fail.
        bad = self.write(
            "CslibFrontier/BadSchemesAndTitles.lean",
            "module\n-- upstream: candidate\n"
            "/-!\n"
            "Bad schemes: [me](mailto:a@b.c) and [proto](//example.com/y).\n"
            "Bad titled links: [s](Foo.html 'single') and [p](Bar.html (parens)).\n"
            "-/\n",
        )
        errors = check_hygiene.check_file(bad, root=self.root)
        self.assertEqual(len(errors), 4, errors)
        self.assertIn("CslibFrontier/BadSchemesAndTitles.lean:4: invalid docstring Markdown link target `mailto:a@b.c`",
                      errors[0])
        self.assertIn("CslibFrontier/BadSchemesAndTitles.lean:4: invalid docstring Markdown link target `//example.com/y`",
                      errors[1])
        self.assertIn("CslibFrontier/BadSchemesAndTitles.lean:5: invalid docstring Markdown link target `Foo.html`",
                      errors[2])
        self.assertIn("CslibFrontier/BadSchemesAndTitles.lean:5: invalid docstring Markdown link target `Bar.html`",
                      errors[3])

        # Angle-bracket targets and titled valid links pass.
        good = self.write(
            "CslibFrontier/GoodAnglesAndTitles.lean",
            "module\n-- upstream: candidate\n"
            "/-!\n"
            "Angle target [init](<CslibFrontier/Init.html>) and [titled](CslibFrontier/Init.html 'Init').\n"
            "-/\n",
        )
        self.assertEqual(check_hygiene.check_file(good, root=self.root), [])

    def test_umbrella_mathlib_imports_rejected_across_modifiers_and_comments(self) -> None:
        variants = (
            ("import Mathlib", "Mathlib"),
            ("public import Mathlib", "Mathlib"),
            ("private import Mathlib", "Mathlib"),
            ("meta import Mathlib", "Mathlib"),
            ("public meta import Mathlib", "Mathlib"),
            ("import all Mathlib", "Mathlib"),
            ("public import all Mathlib", "Mathlib"),
            ("public meta import all Mathlib", "Mathlib"),
            ("import Mathlib -- trailing comment", "Mathlib"),
            ("import Mathlib /- block comment -/", "Mathlib"),
            ("import /- inline -/ Mathlib", "Mathlib"),
            ("import «Mathlib»", "Mathlib"),
            ("import Mathlib.Tactic", "Mathlib.Tactic"),
            ("public import Mathlib.Tactic", "Mathlib.Tactic"),
            ("private import Mathlib.Tactic", "Mathlib.Tactic"),
            ("meta import Mathlib.Tactic", "Mathlib.Tactic"),
            ("public meta import Mathlib.Tactic", "Mathlib.Tactic"),
            ("import all Mathlib.Tactic", "Mathlib.Tactic"),
            ("public import all Mathlib.Tactic", "Mathlib.Tactic"),
            ("import Mathlib.Tactic -- shake: keep", "Mathlib.Tactic"),
            ("import Mathlib.Tactic/- block comment -/", "Mathlib.Tactic"),
            ("import Mathlib.«Tactic»", "Mathlib.Tactic"),
            ("import\n  Mathlib.Tactic", "Mathlib.Tactic"),
        )
        for stmt, mod in variants:
            with self.subTest(stmt=stmt):
                p = self.write(
                    "CslibFrontier/Umbrella.lean",
                    "module\n-- upstream: candidate\n\n"
                    f"{stmt}\n"
                    "theorem demo : True := trivial\n",
                )
                errors = check_hygiene.check_file(p, root=self.root)
                self.assertEqual(len(errors), 1, errors)
                self.assertIn(f"CslibFrontier/Umbrella.lean:4: forbidden umbrella import `{mod}`",
                              errors[0])

    def test_specific_mathlib_imports_and_commented_umbrella_imports_pass(self) -> None:
        p = self.write(
            "CslibFrontier/SpecificImports.lean",
            "module\n-- upstream: candidate\n\n"
            "-- import Mathlib\n"
            "-- import Mathlib.Tactic\n"
            "/- import Mathlib -/\n"
            "/- outer /- import Mathlib.Tactic -/ -/\n"
            "public import Mathlib.Data.Nat.Basic\n"
            "import Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.Linarith\n"
            "import Mathlib.TacticCore\n"
            "import CslibFrontier.Mathlib\n"
            "/-!\n"
            "Do not use `import Mathlib` or `import Mathlib.Tactic`.\n"
            "-/\n"
            'def note := "import Mathlib\\nimport Mathlib.Tactic"\n'
            'def rawNote := r#"import Mathlib.Tactic"#\n'
            "theorem demo : True := trivial\n",
        )
        self.assertEqual(check_hygiene.check_file(p, root=self.root), [])

    def test_ambiguous_header_with_mathlib_import_fails_closed(self) -> None:
        p = self.write(
            "CslibFrontier/TabUmbrella.lean",
            "module\n-- upstream: candidate\n\n"
            "import\tMathlib\n"
            "theorem demo : True := trivial\n",
        )
        errors = check_hygiene.check_file(p, root=self.root)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("cannot parse module header for umbrella import check", errors[0])


class BibliographyTests(unittest.TestCase):
    def test_sorted_unique_keys_pass(self) -> None:
        text = ("@article{arora2010,\n}\n\n@book{ AroraBarak09,\n  title = {A}\n}\n\n"
                "@misc{Sipser2013,\n  note = {@inline is not an entry}\n}\n")
        self.assertEqual(check_hygiene.check_bibliography(text), [])

    def test_unsorted_and_duplicate_keys_fail(self) -> None:
        text = "@book{Zed,\n}\n@book{alpha,\n}\n@misc{ZED,\n}\n"
        self.assertEqual(check_hygiene.check_bibliography(text), [
            "references.bib:5: duplicate key `ZED` (first at line 1)",
            "references.bib:3: entry `alpha` comes after `Zed`; keep entries sorted by key",
        ])

    def test_repository_bibliography_is_sorted(self) -> None:
        text = (check_hygiene.ROOT / "references.bib").read_text(encoding="utf-8")
        self.assertEqual(check_hygiene.check_bibliography(text), [])


class RoadmapTests(unittest.TestCase):
    URL = "https://github.com/cslib-community/cslib-frontier/issues/"

    def errors(self, text: str) -> list[str]:
        return check_hygiene.check_roadmap(text)

    def test_inline_links_and_short_entries_pass(self) -> None:
        text = (f"# Roadmap\n\n- **Direction** ([#585]({self.URL}585)): Prove the theorem.\n"
                f"  A second sentence, [with a link]({self.URL}1).\n\n| Program | [#2]({self.URL}2) |\n"
                "\nIndependent of that order:\n\n1. **Ordered**: short.\n")
        self.assertEqual(self.errors(text), [])

    def test_reference_definitions_fail(self) -> None:
        text = f"- **Direction**\n\n[#585]: {self.URL}585\n   [archive]: {self.URL}1\n"
        self.assertEqual(self.errors(text), [
            "ROADMAP.md:3: reference definition `[#585]:`; write the link inline instead, since "
            "definitions collected at the end of the file conflict across queued PRs "
            "(CONTRIBUTING.md, Documentation)",
            "ROADMAP.md:4: reference definition `[archive]:`; write the link inline instead, "
            "since definitions collected at the end of the file conflict across queued PRs "
            "(CONTRIBUTING.md, Documentation)",
        ])

    def test_continuation_line_is_not_a_definition(self) -> None:
        self.assertEqual(self.errors("- **D**: scope\n  [Lemma 3]: the key step.\n"), [])

    def test_issue_references_must_be_inline(self) -> None:
        text = "- **Direction** ([#9999]); see [the issue][#9998] and [#7][] or [#12]: text\n"
        self.assertEqual(self.errors(text), [
            f"ROADMAP.md:1: `[#9999]` is not an inline link; write it as `[#9999]({self.URL}9999)`",
            f"ROADMAP.md:1: `[#9998]` is not an inline link; write it as `[#9998]({self.URL}9998)`",
            f"ROADMAP.md:1: `[#7]` is not an inline link; write it as `[#7]({self.URL}7)`",
            f"ROADMAP.md:1: `[#12]` is not an inline link; write it as `[#12]({self.URL}12)`",
        ])

    def test_nested_items_fail_also_after_a_blank_line(self) -> None:
        for text in ("- **D**: scope.\n  - a sub-point\n",
                     "- **D**: scope.\n  1. another\n",
                     "- **D**: scope.\n\n  - Progress: did X.\n  - Remaining: Y.\n"):
            errors = self.errors(text)
            self.assertEqual(len(errors), 1, text)
            self.assertTrue(errors[0].startswith("ROADMAP.md:1: nested list item"), errors[0])

    def test_long_entry_fails_and_links_count_as_their_text(self) -> None:
        limit = check_hygiene.ROADMAP_ENTRY_MAX
        url = self.URL + "1" * 300
        fits = f"- [x]({url}) " + "a" * (limit - len("- x "))
        self.assertEqual(self.errors(fits + "\n"), [])
        over = "- **D**: " + "b" * limit + "\n  continued.\n"
        errors = self.errors(over)
        self.assertEqual(len(errors), 1)
        self.assertIn(f"ROADMAP.md:1: entry has {len('- **D**: ') + limit + len(' continued.')} "
                      f"characters of Markdown, counting links as their text (limit {limit})",
                      errors[0])

    def test_length_counts_loose_lazy_and_ordered_items(self) -> None:
        long = "x" * check_hygiene.ROADMAP_ENTRY_MAX
        for text in (f"- **D**: s.\n\n  {long}\n",
                     f"- **D**: s.\n{long}\n",
                     f"1. **D**: {long}\n"):
            errors = self.errors(text)
            self.assertEqual(len(errors), 1, text[:30])
            self.assertIn("characters of Markdown", errors[0])

    def test_entry_ends_at_blocks_and_unindented_paragraphs(self) -> None:
        long = "y" * check_hygiene.ROADMAP_ENTRY_MAX
        for text in (f"- **D**: s.\n| {long} |\n", f"- **D**: s.\n# {long}\n",
                     f"- **D**: s.\n\n{long}\n"):
            self.assertEqual(self.errors(text), [], text[:30])

    def test_repository_roadmap_passes(self) -> None:
        files = check_hygiene.roadmap_files()
        self.assertGreater(len(files), 1, "expected ROADMAP.md and per-area files under roadmap/")
        for path in files:
            rel = path.relative_to(check_hygiene.ROOT).as_posix()
            text = path.read_text(encoding="utf-8")
            self.assertEqual(check_hygiene.check_roadmap(text, rel), [], rel)


class CitationTests(unittest.TestCase):
    keys = frozenset({"AroraBarak09", "Ilango2020FOCS", "Sipser2013"})

    def citations(self, doc: str) -> list[str]:
        return [key for _, key in check_hygiene.docstring_citations(doc)]

    def test_citation_forms(self) -> None:
        doc = ("See [Sipser2013], [AroraBarak09, Theorem 2.1], [Ilango2020FOCS; Sipser2013] and\n"
               "[Arora and Barak, Section 3][AroraBarak09] or [*Title*, Section 4]\n"
               "  [Khrapchenko1971b]; [NISTFIPS203].")
        self.assertEqual(self.citations(doc), [
            "Sipser2013", "AroraBarak09", "Ilango2020FOCS", "Sipser2013", "AroraBarak09",
            "Khrapchenko1971b", "NISTFIPS203",
        ])

    def test_text_that_is_not_a_citation(self) -> None:
        doc = ("MCSP[s], [Section 4], [n], [x1], `xs[Foo2020]`, $v[Foo2020]$, \\[Foo2020\\],\n"
               "[Foo2020](https://example.com), ![Foo2020](image.png) and AC[2].\n"
               "> **Definition 43** (Average-case MCSP [HS17]). Quoted from the source.\n"
               "```lean\nexample := xs[Foo2020]\n```\n")
        self.assertEqual(self.citations(doc), [])

    def test_brackets_after_a_word_character_are_not_citations(self) -> None:
        # Indexing and subscripts written outside backticks; a bracket after `)` still counts.
        doc = ("xs[i10], H[SHA256], A_n[Foo2020], α[x10] and f(x)[Bar2021].\n[Sipser2013] (see\n"
               "[AroraBarak09]), \"[Ilango2020FOCS]\" and —[Baz2022].")
        self.assertEqual(self.citations(doc),
                         ["Bar2021", "Sipser2013", "AroraBarak09", "Ilango2020FOCS", "Baz2022"])

    def test_unknown_key_reports_file_line_and_key(self) -> None:
        # #1415 cited `[BussHay1991]` without a bibliography entry.
        raw = ("/-! # Title\n\nSee [Sipser2013].\n-/\n\n"
               "/-- Shown in [BussHay1991, Theorem 3] and [AroraBarak09]. -/\n"
               "theorem t : True := trivial\n"
               "-- [Comment2020] is not a docstring.\n")
        self.assertEqual(
            check_hygiene.check_docstring_citations(raw, pathlib.Path("CslibFrontier/X.lean"),
                                                    self.keys),
            ["CslibFrontier/X.lean:6: docstring cites `BussHay1991`, which is not a key in "
             "references.bib (add the entry, or escape the brackets `\\[...\\]` if it is not a "
             "citation)"])

    def test_check_file_checks_citations_only_with_keys(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            path = root / "CslibFrontierTests/X.lean"
            path.parent.mkdir()
            path.write_text("/-- [Missing2024] -/\ntheorem t : True := trivial\n",
                            encoding="utf-8")
            self.assertEqual(check_hygiene.check_file(path, root=root), [])
            errors = check_hygiene.check_file(path, root=root, bib_keys=self.keys)
            self.assertEqual(len(errors), 1)
            self.assertTrue(errors[0].startswith(
                "CslibFrontierTests/X.lean:1: docstring cites `Missing2024`"), errors)

    def test_bibliography_keys(self) -> None:
        text = "@book{ AroraBarak09,\n}\n@misc{Sipser2013,\n  note = {@inline{Not, a key}}\n}\n"
        self.assertEqual(check_hygiene.bibliography_keys(text),
                         frozenset({"AroraBarak09", "Sipser2013"}))


class CheckHygieneCLITests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name).resolve()
        self.empty = self.root / "empty"
        self.empty.mkdir()
        self.clean = self.root / "Clean.lean"
        self.clean.write_text("theorem clean : True := trivial\n", encoding="utf-8")
        self.bad = self.root / "Bad.lean"
        self.bad.write_text("theorem bad : True := by sorry\n", encoding="utf-8")
        self.missing = self.root / "missing"

    def run_checker(self, *paths: pathlib.Path) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", str(pathlib.Path(check_hygiene.__file__)),
             *map(str, paths)],
            cwd=self.root, capture_output=True, text=True, check=False,
        )

    def test_simp_check_is_on_by_default_like_ci(self) -> None:
        # CI runs `--check-simp`; a bare local run must report the same failures.
        self.assertTrue(check_hygiene.parse_args([]).check_simp)
        self.assertTrue(check_hygiene.parse_args(["--check-simp"]).check_simp)
        self.assertFalse(check_hygiene.parse_args(["--no-check-simp"]).check_simp)

    def test_empty_directory_fails_without_success_message(self) -> None:
        result = self.run_checker(self.empty)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertEqual(result.stderr, "ERROR: no source files found in selected paths\n")

    def test_missing_path_fails_without_traceback(self) -> None:
        result = self.run_checker(self.missing)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"ERROR: {self.missing}: input path does not exist\n", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_empty_directory_does_not_hide_clean_file(self) -> None:
        for paths in ((self.clean,), (self.empty, self.clean)):
            with self.subTest(paths=paths):
                result = self.run_checker(*paths)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "All hygiene checks passed.\n")
                self.assertEqual(result.stderr, "")

    def test_mixed_selection_reports_both_missing_path_and_violation(self) -> None:
        result = self.run_checker(self.empty, self.missing, self.bad)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn(f"ERROR: {self.missing}: input path does not exist\n", result.stderr)
        self.assertIn(f"ERROR: {self.bad}:1: forbidden `sorry`\n", result.stderr)
        self.assertNotIn("no source files", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_explicit_path_checks_citations_against_the_repository_bibliography(self) -> None:
        cited = self.root / "Cited.lean"
        cited.write_text("/-- [Sipser2013], [MissingBibSentinel9999] -/\ntheorem t : True := trivial\n",
                         encoding="utf-8")
        result = self.run_checker(cited)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn(f"ERROR: {cited}:1: docstring cites `MissingBibSentinel9999`", result.stderr)
        self.assertNotIn("Sipser2013", result.stderr)

    def test_cli_from_outside_repo_cwd_rejects_umbrella_mathlib_import(self) -> None:
        for name, imp, mod in (
            ("Umbrella.lean", "import Mathlib\n", "Mathlib"),
            ("UmbrellaTactic.lean", "import Mathlib.Tactic\n", "Mathlib.Tactic"),
        ):
            with self.subTest(imp=mod):
                umbrella = self.root / name
                umbrella.write_text(f"{imp}theorem t : True := trivial\n", encoding="utf-8")
                result = self.run_checker(umbrella)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, "")
                self.assertIn(
                    f"ERROR: {umbrella}:1: forbidden umbrella import `{mod}`",
                    result.stderr,
                )
                self.assertNotIn("Traceback", result.stderr)

        specific = self.root / "SpecificTactic.lean"
        specific.write_text(
            "import Mathlib.Tactic.Ring\ntheorem t : True := trivial\n",
            encoding="utf-8",
        )
        result = self.run_checker(specific)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "All hygiene checks passed.\n")
        self.assertEqual(result.stderr, "")

    def _make_minimal_repo(self) -> pathlib.Path:
        repo = self.root / "repo"
        for rel, content in (
            ("references.bib", "@book{Sipser2013,\n  title = {Intro}\n}\n"),
            ("AGENTS.md", "# Instructions\n"),
            ("ROADMAP.md", "# Roadmap\n"),
            ("CslibFrontier/Control.lean",
             "module\n-- upstream: candidate\n\n"
             "import Mathlib.Tactic.Ring\n"
             "theorem ok : True := trivial\n"),
            ("CslibFrontierTests/Control.lean",
             "import Mathlib.Tactic.Linarith\n"
             "theorem ok : True := trivial\n"),
            ("CslibFrontierResults/Entries/Ok.lean", "import CslibFrontier.Control\n"),
            ("guide/CslibFrontierGuide/Ok.lean", "import CslibFrontier.Control\n"),
        ):
            p = repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")
        (repo / "roadmap").mkdir(parents=True, exist_ok=True)
        return repo

    def _run_main(
        self,
        repo: pathlib.Path,
        argv: list[str],
    ) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = check_hygiene.main(argv, root=repo)
        return code, out.getvalue(), err.getvalue()

    def test_default_ci_entrypoint_covers_all_maintained_lean_source_sets(self) -> None:
        repo = self._make_minimal_repo()
        # Non-umbrella issues in Results/Guide do not fail because other hygiene checks keep their
        # current scope, and `.lake/` under `guide/` is skipped.
        (repo / "CslibFrontierResults/Entries/Ok.lean").write_text(
            "import CslibFrontier.Control\ntheorem example_only : True := by sorry\n",
            encoding="utf-8",
        )
        (repo / "guide/CslibFrontierGuide/Ok.lean").write_text(
            "import CslibFrontier.Control\ntheorem guide_example : True := by sorry\n",
            encoding="utf-8",
        )
        lake_file = repo / "guide/.lake/packages/mathlib/Mathlib.lean"
        lake_file.parent.mkdir(parents=True, exist_ok=True)
        lake_file.write_text("import Mathlib\n", encoding="utf-8")

        code, out, err = self._run_main(repo, ["--check-simp"])
        self.assertEqual(code, 0, err)
        self.assertIn("All hygiene checks passed.", out)

        # Bare `import Mathlib` / `import Mathlib.Tactic` in CslibFrontier, tests, Results, Guide,
        # scripts, tools, and root aggregates must all be caught by the default `--check-simp` CI
        # entry point.
        bad_cases = (
            (
                "CslibFrontier/BadTactic.lean",
                "module\n-- upstream: candidate\nimport Mathlib.Tactic\n",
                3,
                "Mathlib.Tactic",
            ),
            ("CslibFrontierTests/BadTactic.lean", "import Mathlib.Tactic\n", 1, "Mathlib.Tactic"),
            ("CslibFrontierResults/Entries/Bad.lean", "import Mathlib\n", 1, "Mathlib"),
            ("guide/CslibFrontierGuide/Bad.lean", "import Mathlib\n", 1, "Mathlib"),
            ("guide/CslibFrontierGuide.lean", "import Mathlib.Tactic\n", 1, "Mathlib.Tactic"),
            ("scripts/Tool.lean", "import Mathlib\n", 1, "Mathlib"),
            ("tools/viz/Tool.lean", "import Mathlib.Tactic\n", 1, "Mathlib.Tactic"),
        )
        for rel, content, _, _ in bad_cases:
            p = repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")

        code, out, err = self._run_main(repo, ["--check-simp"])
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        for rel, _, line_no, mod in bad_cases:
            self.assertIn(f"ERROR: {rel}:{line_no}: forbidden umbrella import `{mod}`", err)

    def test_parallel_and_sequential_jobs_produce_identical_errors(self) -> None:
        files = []
        for idx in range(260):
            p = self.root / "CslibFrontier" / f"M{idx:03d}.lean"
            p.parent.mkdir(parents=True, exist_ok=True)
            if idx == 12:
                p.write_text("module\n-- upstream: candidate\ntheorem a : True := by sorry\n",
                             encoding="utf-8")
            elif idx == 50:
                p.write_text("module\n-- upstream: candidate\n-- justified\n"
                             "set_option maxHeartbeats 400000 in\ntheorem b : True := trivial\n",
                             encoding="utf-8")
            elif idx == 100:
                p.write_text("module\n-- upstream: candidate\n-- justified\n"
                             "set_option maxRecDepth 2048 in\ntheorem c : True := trivial\n",
                             encoding="utf-8")
            elif idx == 200:
                p.write_text("module\n-- upstream: candidate\n/-! [bad](Missing.html) -/\n",
                             encoding="utf-8")
            elif idx == 220:
                p.write_text("module\n-- upstream: candidate\nimport Mathlib.Tactic\n",
                             encoding="utf-8")
            elif idx == 240:
                p.write_text("module\n-- upstream: candidate\nimport Mathlib\n",
                             encoding="utf-8")
            elif idx == 241:
                p.write_text("module\n-- upstream: candidate\nimport Mathlib.Tactic.Ring\n",
                             encoding="utf-8")
            else:
                p.write_text("module\n-- upstream: candidate\ntheorem ok : True := trivial\n",
                             encoding="utf-8")
            files.append(p)
        seq = check_hygiene.check_paths(files, check_simp=True, root=self.root,
                                        heartbeat_caps={}, rec_depth_caps={}, jobs=1)
        par = check_hygiene.check_paths(files, check_simp=True, root=self.root,
                                        heartbeat_caps={}, rec_depth_caps={}, jobs=2)
        self.assertEqual(par, seq)
        self.assertEqual(len(seq), 6)

    def test_absolute_path_in_external_checkout_still_runs_complexity_and_simp_checks(self) -> None:
        repo = self._make_minimal_repo()
        (repo / "CslibFrontier/WorktreeOnlyDep.lean").write_text(
            "module\n-- upstream: candidate\ntheorem dep : True := trivial\n",
            encoding="utf-8",
        )
        bad = repo / "CslibFrontier/BadCandidate.lean"
        bad.write_text(
            "module\n"
            "/-- Broken [missing](CslibFrontier/MissingOnlyHere.html) and valid [dep](CslibFrontier/WorktreeOnlyDep.html) -/\n"
            "-- upstream: candidate\n"
            "theorem t (n : Nat) : n = n := by\n"
            "  simp\n"
            "  rfl\n",
            encoding="utf-8",
        )
        no_upstream = repo / "CslibFrontier/MissingUpstream.lean"
        no_upstream.write_text("module\ntheorem u : True := trivial\n", encoding="utf-8")

        # Running from main ROOT against absolute paths in an external worktree must still enforce
        # `-- upstream:`, docstring link resolution against that worktree, and `--check-simp`.
        result = self.run_checker(bad, no_upstream)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn(
            "ERROR: CslibFrontier/BadCandidate.lean:2: invalid docstring Markdown link target `CslibFrontier/MissingOnlyHere.html`",
            result.stderr,
        )
        self.assertNotIn("WorktreeOnlyDep.html", result.stderr)
        self.assertIn(
            "ERROR: CslibFrontier/BadCandidate.lean:5: non-terminal bare `simp`",
            result.stderr,
        )
        self.assertIn(
            "ERROR: CslibFrontier/MissingUpstream.lean: missing or invalid `-- upstream:` marker",
            result.stderr,
        )

        # Direct `check_file` against standalone `CslibFrontier/` paths without an enclosing
        # checkout still enforces `-- upstream:` and candidate `--check-simp`, without misclassifying
        # sibling `DEFAULT_TARGETS` directories under an ancestor named `CslibFrontier`.
        scratch_simp = self.root / "scratch/CslibFrontier/CandidateSimp.lean"
        scratch_simp.parent.mkdir(parents=True, exist_ok=True)
        scratch_simp.write_text(
            "module\n-- upstream: candidate\n"
            "theorem t (n : Nat) : n = n := by\n"
            "  simp\n"
            "  rfl\n",
            encoding="utf-8",
        )
        scratch_missing = self.root / "scratch/CslibFrontier/MissingUpstream.lean"
        scratch_missing.write_text("module\ntheorem u : True := trivial\n", encoding="utf-8")
        scratch_test = self.root / "scratch/CslibFrontier/CslibFrontierTests/Test.lean"
        scratch_test.parent.mkdir(parents=True, exist_ok=True)
        scratch_test.write_text("theorem ok : True := trivial\n", encoding="utf-8")

        self.assertEqual(
            check_hygiene.check_file(scratch_simp, check_simp=True),
            ["CslibFrontier/CandidateSimp.lean:4: non-terminal bare `simp` (use `simp only`)"],
        )
        self.assertEqual(
            check_hygiene.check_file(scratch_missing, check_simp=True),
            ["CslibFrontier/MissingUpstream.lean: missing or invalid `-- upstream:` marker"],
        )
        self.assertEqual(check_hygiene.check_file(scratch_test, check_simp=True), [])

    def test_external_checkout_loads_its_own_bibliography_and_allowlist(self) -> None:
        repo = self._make_minimal_repo()
        (repo / "references.bib").write_text("@book{LocalKey2026,\n  title = {Local}\n}\n",
                                            encoding="utf-8")
        (repo / "scripts").mkdir(parents=True, exist_ok=True)
        (repo / "scripts/heartbeat_allowlist.txt").write_text(
            "CslibFrontier/Allow.lean 400000\n", encoding="utf-8"
        )
        (repo / "CslibFrontier/LocalDep.lean").write_text(
            "module\n-- upstream: candidate\ntheorem dep : True := trivial\n",
            encoding="utf-8",
        )
        mod = repo / "CslibFrontier/Allow.lean"
        mod.write_text(
            "module\n-- upstream: candidate\n"
            "/-- [LocalKey2026], [dep](CslibFrontier/LocalDep.html) -/\n"
            "-- justified\n"
            "set_option maxHeartbeats 400000 in\n"
            "theorem ok : True := trivial\n",
            encoding="utf-8",
        )
        result = self.run_checker(mod)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "All hygiene checks passed.\n")

    def test_nested_and_symlinked_worktrees_inside_root_use_inner_checkout(self) -> None:
        outer = self._make_minimal_repo()
        for rel_wt in (".worktrees/feat", ".claude/worktrees/feat"):
            inner = outer / rel_wt
            for rel, content in (
                ("references.bib", "@book{InnerBib2026,\n  title = {Inner}\n}\n"),
                ("AGENTS.md", "# Inner\n"),
                ("ROADMAP.md", "# Inner\n"),
                ("scripts/heartbeat_allowlist.txt", "CslibFrontier/Ok.lean 400000\n"),
                (
                    "CslibFrontier/InnerOnly.lean",
                    "module\n-- upstream: candidate\ntheorem inner_dep : True := trivial\n",
                ),
                (
                    "CslibFrontier/Ok.lean",
                    "module\n-- upstream: candidate\n"
                    "/-- [InnerBib2026], [dep](CslibFrontier/InnerOnly.html) -/\n"
                    "-- justified\n"
                    "set_option maxHeartbeats 400000 in\n"
                    "theorem ok : True := trivial\n",
                ),
                (
                    "CslibFrontier/Bad.lean",
                    "module\n"
                    "/-- [broken](CslibFrontier/MissingInner.html) -/\n"
                    "-- upstream: candidate\n"
                    "theorem bad (n : Nat) : n = n := by\n"
                    "  simp\n"
                    "  rfl\n",
                ),
                (
                    "CslibFrontier/MissingUpstream.lean",
                    "module\ntheorem u : True := trivial\n",
                ),
            ):
                p = inner / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(content, encoding="utf-8")

            for arg in (f"{rel_wt}/CslibFrontier/Ok.lean", str(inner / "CslibFrontier/Ok.lean")):
                ok_path = outer / arg if not os.path.isabs(arg) else pathlib.Path(arg)
                prev_cwd = os.getcwd()
                try:
                    os.chdir(outer)
                    code, out, err = self._run_main(outer, ["--check-simp", arg])
                finally:
                    os.chdir(prev_cwd)
                self.assertEqual(code, 0, (arg, err))
                self.assertIn("All hygiene checks passed.", out)
                self.assertEqual(check_hygiene.check_file(ok_path, root=outer, check_simp=True), [])

            for arg in (
                f"{rel_wt}/CslibFrontier/Bad.lean",
                str(inner / "CslibFrontier/Bad.lean"),
            ):
                prev_cwd = os.getcwd()
                try:
                    os.chdir(outer)
                    code, _, err = self._run_main(outer, ["--check-simp", arg])
                finally:
                    os.chdir(prev_cwd)
                self.assertEqual(code, 1)
                self.assertIn(
                    "CslibFrontier/Bad.lean:2: invalid docstring Markdown link target `CslibFrontier/MissingInner.html`",
                    err,
                )
                self.assertIn("CslibFrontier/Bad.lean:5: non-terminal bare `simp`", err)

            prev_cwd = os.getcwd()
            try:
                os.chdir(outer)
                code, _, err = self._run_main(outer, [f"{rel_wt}/CslibFrontier/MissingUpstream.lean"])
            finally:
                os.chdir(prev_cwd)
            self.assertEqual(code, 1)
            self.assertIn("CslibFrontier/MissingUpstream.lean: missing or invalid `-- upstream:` marker", err)

        ext = self.root / "ext-symlink-repo"
        for rel, content in (
            ("references.bib", "@book{ExtSym2026,\n  title = {Ext}\n}\n"),
            ("CslibFrontier/ExtBad.lean", "module\n-- upstream: candidate\ntheorem b (n : Nat) : n = n := by\n  simp\n  rfl\n"),
        ):
            p = ext / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")
        sym_wt = outer / ".worktrees/link-wt"
        sym_wt.symlink_to(ext)
        direct_sym_errors = check_hygiene.check_file(
            sym_wt / "CslibFrontier/ExtBad.lean", root=outer, check_simp=True
        )
        self.assertEqual(
            direct_sym_errors,
            ["CslibFrontier/ExtBad.lean:4: non-terminal bare `simp` (use `simp only`)"],
        )

        # Synthetic `root` inside an outer checkout must not escape upward past `root`.
        synthetic = outer / "synthetic-tmp"
        (synthetic / "CslibFrontier").mkdir(parents=True)
        (outer / "CslibFrontier/OuterOnlyDep.lean").write_text(
            "module\n-- upstream: candidate\ntheorem dep : True := trivial\n",
            encoding="utf-8",
        )
        syn_mod = synthetic / "CslibFrontier/Syn.lean"
        syn_mod.write_text(
            "module\n-- upstream: candidate\n/-- [outer](CslibFrontier/OuterOnlyDep.html) -/\n",
            encoding="utf-8",
        )
        syn_errors = check_hygiene.check_file(syn_mod, root=synthetic, check_simp=True)
        self.assertEqual(
            syn_errors,
            ["CslibFrontier/Syn.lean:3: invalid docstring Markdown link target "
             "`CslibFrontier/OuterOnlyDep.html` (target module `CslibFrontier/OuterOnlyDep.lean` "
             "does not exist)"],
        )


class AgentsSizeTests(unittest.TestCase):
    def test_agents_md_limit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "AGENTS.md"
            path.write_bytes(b"x" * check_hygiene.AGENTS_MAX_BYTES)
            self.assertEqual(check_hygiene.check_agents_size(path), [])
            path.write_bytes(b"x" * (check_hygiene.AGENTS_MAX_BYTES + 1))
            self.assertIn("exceeds", check_hygiene.check_agents_size(path)[0])
        self.assertEqual(check_hygiene.check_agents_size(), [])

    def test_agents_md_limit_normalizes_crlf_checkouts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "AGENTS.md"
            # Exactly AGENTS_MAX_BYTES in LF across 320 lines, but 20,800 raw bytes with CRLF.
            lf_at_limit = (b"a" * 63 + b"\n") * (check_hygiene.AGENTS_MAX_BYTES // 64)
            self.assertEqual(len(lf_at_limit), check_hygiene.AGENTS_MAX_BYTES)
            crlf_at_limit = lf_at_limit.replace(b"\n", b"\r\n")
            self.assertGreater(len(crlf_at_limit), check_hygiene.AGENTS_MAX_BYTES)
            path.write_bytes(crlf_at_limit)
            self.assertEqual(check_hygiene.check_agents_size(path), [])

            # One byte past the LF limit still fails under CRLF.
            path.write_bytes(crlf_at_limit + b"x")
            self.assertIn("exceeds", check_hygiene.check_agents_size(path)[0])

            # A CRLF checkout of the repository's own AGENTS.md also passes; the synthetic
            # fixture above pins the `len(crlf) > AGENTS_MAX_BYTES >= len(lf)` boundary so
            # future shortening of AGENTS.md never breaks this test.
            repo_lf = (check_hygiene.ROOT / "AGENTS.md").read_bytes().replace(b"\r\n", b"\n")
            path.write_bytes(repo_lf.replace(b"\n", b"\r\n"))
            self.assertEqual(check_hygiene.check_agents_size(path), [])

    def test_subtree_agents_md_limit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            sub = root / "CslibFrontier" / "Crypto" / "AGENTS.md"
            sub.parent.mkdir(parents=True)
            # Non-matching paths under CslibFrontier/ are ignored by the shared predicate.
            (root / "CslibFrontier" / "AGENTS.md").write_bytes(b"x" * (check_hygiene.SUBTREE_AGENTS_MAX_BYTES + 1))
            bad_dir = root / "CslibFrontier" / "bad-dir" / "AGENTS.md"
            bad_dir.parent.mkdir(parents=True)
            bad_dir.write_bytes(b"x" * (check_hygiene.SUBTREE_AGENTS_MAX_BYTES + 1))
            lf_at_limit = (b"a" * 63 + b"\n") * (check_hygiene.SUBTREE_AGENTS_MAX_BYTES // 64)
            self.assertEqual(len(lf_at_limit), check_hygiene.SUBTREE_AGENTS_MAX_BYTES)
            sub.write_bytes(lf_at_limit.replace(b"\n", b"\r\n"))
            self.assertEqual(check_hygiene.subtree_agents_files(root), [sub])
            self.assertEqual(check_hygiene.check_subtree_agents_sizes(root), [])
            sub.write_bytes(lf_at_limit + b"x")
            errs = check_hygiene.check_subtree_agents_sizes(root)
            self.assertEqual(len(errs), 1)
            self.assertIn("CslibFrontier/Crypto/AGENTS.md", errs[0])
            self.assertIn("exceeds", errs[0])
        self.assertEqual(check_hygiene.check_subtree_agents_sizes(), [])

    def test_sharded_bib_validation_and_loaders(self) -> None:
        import bib_loader

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "references.bib").write_text("@book{Base2020,\n  title = {B}\n}\n")
            (root / "bib").mkdir()
            (root / "bib" / "crypto.bib").write_text(
                "@article{Alpha2024,\n  title = {A}\n}\n\n@article{Zeta2025,\n  title = {Z}\n}\n"
            )
            self.assertEqual(bib_loader.check_bibliography_files(root), [])
            self.assertEqual(bib_loader.load_bibliography_keys(root), frozenset({"Base2020", "Alpha2024", "Zeta2025"}))
            links = bib_loader.load_bibliography_links(root, "https://example.invalid/")
            self.assertEqual(links["Zeta2025"], "https://example.invalid/bib/crypto.bib#L5")
            keys, blocks = bib_loader.load_bibliography_blocks(root)
            self.assertIn("Alpha2024", keys)
            self.assertIn("title = {A}", blocks["Alpha2024"])
            (root / "bib" / "dup.bib").write_text("@book{base2020,\n  title = {D}\n}\n")
            self.assertTrue(any("conflicts with `Base2020`" in e for e in bib_loader.check_bibliography_files(root)))
            (root / "bib" / "dup.bib").unlink()
            (root / "bib" / "unsorted.bib").write_text("@book{Z2020,\n}\n@book{A2020,\n}\n")
            self.assertTrue(any("comes after" in e for e in bib_loader.check_bibliography_files(root)))
            (root / "bib" / "unsorted.bib").unlink()
            (root / "bib" / "sub").mkdir()
            (root / "bib" / "sub" / "nested.bib").write_text("@book{N2020,\n}\n")
            self.assertTrue(any("nested bibliography shards" in e for e in bib_loader.check_bibliography_files(root)))
            (root / "bib" / "sub" / "nested.bib").unlink()
            (root / "bib" / "link.bib").symlink_to(root / "references.bib")
            self.assertTrue(any("must not be a symlink" in e for e in bib_loader.check_bibliography_files(root)))
            (root / "bib" / "link.bib").unlink()
            # Hidden dotfiles under bib/ are rejected and never loaded (matching select_checks.is_bib_path).
            for dot in (".hidden.bib", "..bib"):
                dot_path = root / "bib" / dot
                dot_path.write_text("@book{Hidden2026,\n  title = {H}\n}\n")
                self.assertNotIn("Hidden2026", bib_loader.load_bibliography_keys(root))
                self.assertTrue(any("hidden bibliography shard" in e for e in bib_loader.check_bibliography_files(root)))
                dot_path.unlink()
            # Missing bibliography fails closed (no silent pass on empty repo).
            with tempfile.TemporaryDirectory() as empty_tmp:
                empty_root = pathlib.Path(empty_tmp)
                errs = bib_loader.check_bibliography_files(empty_root)
                self.assertTrue(any("bibliography file not found" in e for e in errs), errs)
            # Malformed key containing `}` still preserves fields via `m.end()` scan start.
            parsed = bib_loader.iter_raw_entries_text("@misc{Bad}Key,\n  title = {T}\n}\n")
            self.assertEqual(len(parsed), 1)
            self.assertEqual(bib_loader.parse_bib_fields(parsed[0].body), {"title": "T"})


if __name__ == "__main__":
    unittest.main()
