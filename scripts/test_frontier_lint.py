"""Unit tests for `scripts/frontier_lint.py` and compiled `frontier_lint` (`scripts/FrontierLint.lean`)."""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import frontier_lint as fl  # noqa: E402


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        rc = fl.main(argv)
    return rc, out.getvalue(), err.getvalue()


class WrapperUnitTests(unittest.TestCase):
    """Pure-Python tests that always run in `source-checks` without Lean."""

    def test_parse_added_diff_handles_hunks_deletions_and_quotes(self) -> None:
        diff = "\n".join([
            "diff --git a/CslibFrontier/A.lean b/CslibFrontier/A.lean",
            "--- a/CslibFrontier/A.lean",
            "+++ b/CslibFrontier/A.lean",
            "@@ -10,0 +11,3 @@",
            "+line 11",
            "+diff --git a/Fake.lean b/Fake.lean",
            "+line 13",
            "@@ -20,2 +23,0 @@",
            "-deleted only",
            "@@ -30 +31 @@",
            "-old",
            "+new",
            "diff --git \"a/CslibFrontier/B.lean\" \"b/CslibFrontier/B.lean\"",
            "--- \"a/CslibFrontier/B.lean\"",
            "+++ \"b/CslibFrontier/B.lean\"\r",
            "@@ -1,0 +5,2 @@",
            "+x",
            "+y",
            "diff --git a/CslibFrontier/Deleted.lean b/CslibFrontier/Deleted.lean",
            "--- a/CslibFrontier/Deleted.lean",
            "+++ /dev/null",
            "@@ -1,2 +0,0 @@",
            "-gone",
            "diff --git a/CslibFrontier/Timed.lean b/CslibFrontier/Timed.lean",
            "--- a/CslibFrontier/Timed.lean\t2026-12-09 00:00:00",
            "+++ b/CslibFrontier/Timed.lean\t2026-12-10 00:00:00",
            "@@ -1,0 +2,1 @@",
            "+ok",
            "diff --git \"a/CslibFrontier/\\316\\261.lean\" \"b/CslibFrontier/\\316\\261.lean\"",
            "--- \"a/CslibFrontier/\\316\\261.lean\"",
            "+++ \"b/CslibFrontier/\\316\\261.lean\"\t2026-12-10 00:00:00",
            "@@ -1,0 +3,1 @@",
            "+alpha",
        ])
        self.assertEqual(
            fl.parse_added_diff(diff),
            {
                "CslibFrontier/A.lean": [(11, 13), (31, 31)],
                "CslibFrontier/B.lean": [(5, 6)],
                "CslibFrontier/Timed.lean": [(2, 2)],
                "CslibFrontier/α.lean": [(3, 3)],
            },
        )

    def test_run_binary_parses_jsonl_ignoring_lake_chatter(self) -> None:
        fake_stdout = "\n".join([
            "info: building frontier_lint...",
            json.dumps({"rule": "tactic-mode-def", "path": "CslibFrontier/A.lean", "line": 4, "message": "m"}),
            "Build completed successfully.",
            json.dumps({"summary": True, "scanned": 1, "extraModUses": 0, "missing": [], "incomplete": []}),
        ]) + "\n"
        fake_proc = subprocess.CompletedProcess(["frontier_lint"], 0, stdout=fake_stdout, stderr="")
        with mock.patch.object(fl.subprocess, "run", return_value=fake_proc):
            rows = fl.run_binary(fl.ROOT, "tactics", fl.ROOT / ".lake/build/lib/lean", scan_all=True, stdin_text="")
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]["rule"], "tactic-mode-def")
        self.assertTrue(rows[1]["summary"])

    def test_format_stdin_sorts_and_encodes_ranges(self) -> None:
        text = fl.format_stdin({
            "CslibFrontier/B/C.lean": [(4, 6), (10, 10)],
            "CslibFrontier/A.lean": None,
        })
        self.assertEqual(
            text,
            "CslibFrontier.A\t*\nCslibFrontier.B.C\t4-6,10-10\n",
        )

    def test_format_markdown_and_annotations(self) -> None:
        empty = fl.format_markdown([], 3, 20)
        self.assertIn("No tactic-adoption or hygiene findings across 3 file(s) scanned.", empty)

        fs = [
            fl.Finding("polytime-bypass", "CslibFrontier/A.lean", 12, "msg 1"),
            fl.Finding("polytime-bypass", "CslibFrontier/A.lean", 30, "msg 2"),
            fl.Finding("tactic-mode-def", "CslibFrontier/B.lean", 5, "msg\n3"),
        ]
        md = fl.format_markdown(fs, 2, 2, report_mode=True, incomplete=["CslibFrontier.C: missing"])
        self.assertIn("3 advisory finding(s) across 2 file(s) scanned", md)
        self.assertIn("Showing first 2.", md)
        self.assertIn("| `polytime-bypass` | 2 |", md)
        self.assertIn("| `tactic-mode-def` | 1 |", md)
        self.assertIn("Incomplete coverage (1 file(s) not fully scanned)", md)

        anns = fl.format_annotations(fs, 2, incomplete=["CslibFrontier.C: missing"])
        self.assertEqual(len(anns), 3)
        self.assertTrue(anns[0].startswith("::notice file=CslibFrontier/A.lean,line=12,"))
        self.assertTrue(anns[2].startswith("::warning title=Tactic adoption (incomplete coverage)::"))
        self.assertEqual(fl.format_annotations(fs, 0, incomplete=["x"]), [])

    def test_publish_deduplicates_and_main_is_advisory_on_missing_build(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-unit-") as tmp:
            root = pathlib.Path(tmp)
            summary = root / "summary.md"
            buf = io.StringIO()
            old_env = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary)
            try:
                with contextlib.redirect_stdout(buf):
                    rc = fl.main([
                        "tactics", "--all", "--github",
                        "--root", str(root), "--lib-dir", str(root / "missing-lib"),
                        "--summary-file", str(summary),
                    ])
            finally:
                if old_env is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_env
            self.assertEqual(rc, 0)
            written = summary.read_text(encoding="utf-8")
            self.assertEqual(written.count("skipped: no build outputs"), 1)
            for subcmd in ("tactics", "dead-code", "projections"):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        fl.build_parser().parse_args([subcmd, "--summary-out", str(summary)])
                    self.assertEqual(ctx.exception.code, 2)

    def test_cslib_tactic_modules_classified_in_frontier_lint(self) -> None:
        """Every `CslibFrontier/Tactic/**/*.lean` module is classified in `FrontierLint.lean`."""
        tactic_dir = fl.ROOT / "CslibFrontier" / "Tactic"
        if not tactic_dir.is_dir():
            return
        lean_src = (fl.ROOT / "scripts" / "FrontierLint.lean").read_text(encoding="utf-8")
        # Extract quoted tactic names from `def cslibPureTactics` and `++ [\`CslibFrontier.Tactic.*]`.
        start = lean_src.index("def cslibPureTactics")
        end = lean_src.index("def cslibTacticInitCompanion", start)
        block = lean_src[start:end]
        import re
        list_part = block[:block.index("].map")]
        pure = set(re.findall(r'"([A-Za-z0-9_.]+)"', list_part))
        pure.update(re.findall(r"`CslibFrontier\.Tactic\.([A-Za-z0-9_.]+)", block))
        non_pure = {
            "BindChain", "CertificatePreparation", "CheckNatIntervals", "FailureNote",
            "Fits.Core", "Fits.Dominance", "Fits.Nonlinear",
            "KernelExplain", "NatFarkas.Core",
            "PolyTime.CertificateRules", "PolyTime.ControlFlow", "PolyTime.PlainBoundary",
            "PolyTime.Simp", "PositivityLemma",
            "Realize.Call", "Realize.Core", "Realize.Engine", "Realize.Glue", "Realize.Normalize",
            "StrideOmega.Atoms", "StrideOmega.Facts",
            "UpdateSimp.Peel", "UpdateSimp.Safety",
            "ValidProg.Core", "ValidProg.Walk",
            "WramOmega.Arith", "WramOmega.Prove",
        }
        self.assertEqual(pure & non_pure, set())
        for tac in pure | non_pure:
            self.assertTrue((tactic_dir / (tac.replace(".", "/") + ".lean")).is_file(), tac)
        disk = {
            str(p.relative_to(tactic_dir).with_suffix("")).replace("/", ".")
            for p in tactic_dir.rglob("*.lean")
        }
        unclassified = sorted(m for m in disk if not m.endswith(".Init") and m not in pure and m not in non_pure)
        self.assertEqual(
            unclassified, [],
            "Unclassified CslibFrontier/Tactic/ module(s); add pure proof tactics to "
            "`cslibPureTactics` in scripts/FrontierLint.lean (or non-pure helpers to non_pure here).",
        )

    def test_dead_code_baseline_schema(self) -> None:
        baseline = fl.load_dead_code_baseline(fl.DEFAULT_DEAD_CODE_BASELINE)
        self.assertIsInstance(baseline, dict)
        for path, keys in baseline.items():
            self.assertTrue(path.startswith(fl.CHECKED_ROOTS), path)
            for k in keys:
                self.assertIn(":", k, (path, k))
                self.assertIn(k.split(":", 1)[0], {"private", "import", "duplicate_import"}, (path, k))

    def test_find_import_all_targets_ignores_comments(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-ia-") as tmp:
            root = pathlib.Path(tmp)
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier" / "Client.lean").write_text(
                "module\n"
                "-- import all CslibFrontier.CommentedOut\n"
                "import all CslibFrontier.RealTarget\n"
                "public import CslibFrontier.Init\n",
                encoding="utf-8",
            )
            self.assertEqual(fl.find_import_all_targets(root), {"CslibFrontier.RealTarget"})

    @staticmethod
    def _git(cwd: pathlib.Path, *args: str) -> str:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        return subprocess.check_output(["git", *args], cwd=cwd, env=env, text=True).strip()

    @classmethod
    def _init_repo(cls, root: pathlib.Path, files: dict[str, str]) -> str:
        cls._git(root, "init", "-q", "-b", "main")
        cls._git(root, "config", "user.name", "Test")
        cls._git(root, "config", "user.email", "test@example.invalid")
        for rel, content in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")
        cls._git(root, "add", "-A")
        cls._git(root, "commit", "-qm", "base")
        return cls._git(root, "rev-parse", "HEAD")

    def test_dead_code_classify_added_refactored_and_preexisting(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-dc-git-") as tmp:
            root = pathlib.Path(tmp)
            f_mod = root / "CslibFrontier" / "Mod.lean"
            base = self._init_repo(root, {
                "CslibFrontier/Mod.lean": (
                    "module\n"
                    "import Mathlib.Tactic.Ring\n"
                    "import Mathlib.Tactic.Ring\n"
                    "import Mathlib.Tactic.Linarith\n"
                    "private theorem old_dead : True := trivial\n"
                    "private theorem will_orphan : True := trivial\n"
                    "@[simp]\n"
                    "private theorem lost_attr : True := trivial\n"
                    "theorem live : True := will_orphan\n"
                ),
            })

            # Edit Mod.lean: keep old_dead & dup Ring, orphan will_orphan, remove @[simp] on lost_attr,
            # add new_dead, add duplicate Linarith, and add a brand new file Added.lean.
            f_mod.write_text(
                "module\n"
                "import Mathlib.Tactic.Ring\n"
                "import Mathlib.Tactic.Ring\n"
                "import Mathlib.Tactic.Linarith\n"
                "import Mathlib.Tactic.Linarith\n"
                "private theorem old_dead : True := trivial\n"
                "private theorem will_orphan : True := trivial\n"
                "private theorem lost_attr : True := trivial\n"
                "private theorem new_dead : True := trivial\n"
                "theorem live : True := trivial\n",
                encoding="utf-8",
            )
            (root / "CslibFrontier" / "Added.lean").write_text("module\n", encoding="utf-8")

            _, added, mod_map = fl.changed_dead_code_files(root, base)
            self.assertEqual(added, ["CslibFrontier/Added.lean"])
            self.assertEqual(mod_map, {"CslibFrontier/Mod.lean": "CslibFrontier/Mod.lean"})

            findings = [
                fl.Finding("duplicate_import", "CslibFrontier/Mod.lean", 3, "dup ring", "Mathlib.Tactic.Ring"),
                fl.Finding("duplicate_import", "CslibFrontier/Mod.lean", 5, "dup lin", "Mathlib.Tactic.Linarith"),
                fl.Finding("import", "CslibFrontier/Mod.lean", 2, "unused ring", "Mathlib.Tactic.Ring"),
                fl.Finding("import", "CslibFrontier/Mod.lean", 4, "unused lin", "Mathlib.Tactic.Linarith"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 6, "old dead", "old_dead"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 7, "orphaned", "will_orphan"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 8, "lost attr", "lost_attr"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 9, "new dead", "new_dead"),
                fl.Finding("private", "CslibFrontier/Added.lean", 2, "added dead", "added_dead"),
            ]
            baseline = {"CslibFrontier/Mod.lean": ["import:Mathlib.Tactic.Ring"]}
            new_fs, pre_fs = fl.classify_dead_code_findings(
                root, base, findings, set(added), mod_map, baseline,
                pure_imports=False, whole_file=False,
            )
            self.assertEqual(
                {(f.path, f.rule, f.name) for f in pre_fs},
                {
                    ("CslibFrontier/Mod.lean", "duplicate_import", "Mathlib.Tactic.Ring"),
                    ("CslibFrontier/Mod.lean", "import", "Mathlib.Tactic.Ring"),
                    ("CslibFrontier/Mod.lean", "private", "old_dead"),
                },
            )
            self.assertEqual(
                {(f.path, f.rule, f.name) for f in new_fs},
                {
                    ("CslibFrontier/Mod.lean", "duplicate_import", "Mathlib.Tactic.Linarith"),
                    ("CslibFrontier/Mod.lean", "import", "Mathlib.Tactic.Linarith"),
                    ("CslibFrontier/Mod.lean", "private", "will_orphan"),
                    ("CslibFrontier/Mod.lean", "private", "lost_attr"),
                    ("CslibFrontier/Mod.lean", "private", "new_dead"),
                    ("CslibFrontier/Added.lean", "private", "added_dead"),
                },
            )

    def test_dead_code_missing_build_fails_gate_and_skips_advisory(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-dc-miss-") as tmp:
            root = pathlib.Path(tmp)
            rc_gate, _, err = _run_main(["dead-code", "--all", "--root", str(root), "--lib-dir", str(root / "missing-lib")])
            self.assertEqual(rc_gate, 1)
            self.assertIn("requires compiled `.olean` outputs", err)
            rc_adv, out, _ = _run_main([
                "dead-code", "--pure-imports", "--all", "--root", str(root), "--lib-dir", str(root / "missing-lib"),
            ])
            self.assertEqual(rc_adv, 0)
            self.assertIn("skipped: no build outputs", out)

    def test_dead_code_baseline_ratchet_only_shrinks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-dc-ratchet-") as tmp:
            root = pathlib.Path(tmp)
            bl = root / "scripts/dead_code_baseline.json"
            base = self._init_repo(root, {
                "scripts/dead_code_baseline.json": '{"CslibFrontier/A.lean": ["import:Mathlib.Tactic.Ring"]}\n',
            })

            # Increasing the baseline fails even with zero changed Lean files.
            bl.write_text('{"CslibFrontier/A.lean": ["import:Mathlib.Tactic.Ring", "private:foo"]}\n', encoding="utf-8")
            rc_bad, _, err = _run_main(["dead-code", "--base", base, "--root", str(root)])
            self.assertEqual(rc_bad, 1)
            self.assertIn("ratchet violation", err)

            # Shrinking the baseline passes.
            bl.write_text("{}\n", encoding="utf-8")
            self.assertEqual(_run_main(["dead-code", "--base", base, "--root", str(root)])[0], 0)

    def test_dead_code_stale_baseline_does_not_mask_new_findings(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-dc-stale-bl-") as tmp:
            root = pathlib.Path(tmp)
            f_mod = root / "CslibFrontier" / "Mod.lean"
            base = self._init_repo(root, {
                "CslibFrontier/Mod.lean": (
                    "module\n"
                    "import Mathlib.Tactic.Positivity\n"
                    "import Mathlib.Tactic.NormNum\n"
                    "import Mathlib.Tactic.NormNum\n"
                    "private theorem existing_dead : True := trivial\n"
                    "theorem live : True := trivial\n"
                ),
            })

            # Introduce: (1) a brand-new unused import (`Ring`, absent at base),
            # (2) a brand-new duplicate import (`Positivity`, base_dups == 0),
            # (3) a second duplicate import (`NormNum`, base_dups == 1, head dups == 2),
            # (4) a brand-new orphaned private decl (`gone_dead`, leaf absent from base_text),
            # while modifying a body line so `deleted_body` is non-empty.
            f_mod.write_text(
                "module\n"
                "import Mathlib.Tactic.Positivity\n"
                "import Mathlib.Tactic.Positivity\n"
                "import Mathlib.Tactic.NormNum\n"
                "import Mathlib.Tactic.NormNum\n"
                "import Mathlib.Tactic.NormNum\n"
                "import Mathlib.Tactic.Ring\n"
                "private theorem existing_dead : True := by trivial\n"
                "private theorem gone_dead : True := trivial\n"
                "theorem live : True := by trivial\n",
                encoding="utf-8",
            )
            _, added, mod_map = fl.changed_dead_code_files(root, base)
            findings = [
                fl.Finding("import", "CslibFrontier/Mod.lean", 7, "unused ring", "Mathlib.Tactic.Ring"),
                fl.Finding("import", "CslibFrontier/Mod.lean", 2, "unused pos", "Mathlib.Tactic.Positivity"),
                fl.Finding("duplicate_import", "CslibFrontier/Mod.lean", 3, "dup pos", "Mathlib.Tactic.Positivity"),
                fl.Finding("duplicate_import", "CslibFrontier/Mod.lean", 5, "dup norm 1", "Mathlib.Tactic.NormNum"),
                fl.Finding("duplicate_import", "CslibFrontier/Mod.lean", 6, "dup norm 2", "Mathlib.Tactic.NormNum"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 8, "existing dead", "Cslib.existing_dead"),
                fl.Finding("private", "CslibFrontier/Mod.lean", 9, "gone dead", "Cslib.gone_dead"),
            ]
            # Stale baseline entries for Ring, Positivity duplicate, extra NormNum duplicate,
            # and deleted `gone_dead` must NOT mask newly introduced dead code; valid baseline
            # entries for pre-existing `Positivity` import and `existing_dead` still apply.
            baseline = {
                "CslibFrontier/Mod.lean": [
                    "import:Mathlib.Tactic.Ring",
                    "import:Mathlib.Tactic.Positivity",
                    "duplicate_import:Mathlib.Tactic.Positivity",
                    "duplicate_import:Mathlib.Tactic.NormNum",
                    "duplicate_import:Mathlib.Tactic.NormNum",
                    "private:Cslib.existing_dead",
                    "private:Cslib.gone_dead",
                ],
            }
            new_fs, pre_fs = fl.classify_dead_code_findings(
                root, base, findings, set(added), mod_map, baseline,
                pure_imports=False, whole_file=False,
            )
            self.assertEqual(
                [(f.rule, f.name, f.line) for f in pre_fs],
                [
                    ("import", "Mathlib.Tactic.Positivity", 2),
                    ("duplicate_import", "Mathlib.Tactic.NormNum", 5),
                    ("private", "Cslib.existing_dead", 8),
                ],
            )
            self.assertEqual(
                [(f.rule, f.name, f.line) for f in new_fs],
                [
                    ("import", "Mathlib.Tactic.Ring", 7),
                    ("duplicate_import", "Mathlib.Tactic.Positivity", 3),
                    ("duplicate_import", "Mathlib.Tactic.NormNum", 6),
                    ("private", "Cslib.gone_dead", 9),
                ],
            )

    def test_resolve_binary_stale_mtime_and_run_binary_exit_2_fallback(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-bin-") as tmp:
            root = pathlib.Path(tmp)
            binary = root / ".lake/build/bin/frontier_lint"
            src = root / "scripts/FrontierLint.lean"
            binary.parent.mkdir(parents=True)
            src.parent.mkdir(parents=True)
            binary.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            binary.chmod(0o755)
            src.write_text("-- frontier lint\n", encoding="utf-8")

            # Stale binary (mtime < scripts/FrontierLint.lean) falls back to `lake exe frontier_lint`.
            os.utime(binary, (1_700_000_000, 1_700_000_000))
            os.utime(src, (1_700_000_100, 1_700_000_100))
            self.assertEqual(fl.resolve_binary(root), ["lake", "exe", "frontier_lint"])

            # Fresh binary (mtime >= scripts/FrontierLint.lean) is used directly.
            os.utime(binary, (1_700_000_200, 1_700_000_200))
            self.assertEqual(fl.resolve_binary(root), [str(binary)])

            # Direct prebuilt binary exiting with status 2 retries once via `lake exe frontier_lint`.
            ok_out = json.dumps({"summary": True, "scanned": 1, "missing": [], "incomplete": []}) + "\n"
            calls: list[list[str]] = []

            def fake_run(cmd: list[str], **kwargs) -> subprocess.CompletedProcess[str]:
                calls.append(list(cmd))
                if len(calls) == 1:
                    return subprocess.CompletedProcess(cmd, 2, stdout="", stderr="usage: frontier_lint tactics ...")
                return subprocess.CompletedProcess(cmd, 0, stdout=ok_out, stderr="")

            with mock.patch.object(fl.subprocess, "run", side_effect=fake_run):
                rows = fl.run_binary(
                    root, "dead-code", root / "lib", scan_all=False,
                    stdin_text="CslibFrontier.A\n", extra_args=["--pure-imports"],
                )
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[0][0], str(binary))
            self.assertEqual(calls[1][:3], ["lake", "exe", "frontier_lint"])
            self.assertEqual(calls[0][1:], calls[1][3:])
            self.assertEqual(rows, [{"summary": True, "scanned": 1, "missing": [], "incomplete": []}])

            # Already running via `lake` does not retry on exit 2; direct binary does not retry on exit 1.
            os.utime(binary, (1_700_000_000, 1_700_000_000))
            lake_err = subprocess.CompletedProcess(["lake"], 2, stdout="", stderr="bad flag")
            with mock.patch.object(fl.subprocess, "run", return_value=lake_err) as m_lake:
                with self.assertRaises(RuntimeError):
                    fl.run_binary(root, "dead-code", root / "lib", scan_all=False, stdin_text="")
            self.assertEqual(m_lake.call_count, 1)

            os.utime(binary, (1_700_000_200, 1_700_000_200))
            exit1_err = subprocess.CompletedProcess([str(binary)], 1, stdout="", stderr="boom")
            with mock.patch.object(fl.subprocess, "run", return_value=exit1_err) as m_e1:
                with self.assertRaises(RuntimeError):
                    fl.run_binary(root, "dead-code", root / "lib", scan_all=False, stdin_text="")
            self.assertEqual(m_e1.call_count, 1)

    def test_dead_code_missing_ilean_fails_gate_and_warns_advisory(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-dc-ilean-") as tmp:
            root = pathlib.Path(tmp)
            base = self._init_repo(root, {"README.md": "base\n"})

            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier" / "A.lean").write_text("module\n", encoding="utf-8")
            lib_dir = root / "lib"
            lib_dir.mkdir()

            fake_rows = [{
                "summary": True, "scanned": 1, "extraModUses": 0,
                "missing": [], "incomplete": ["CslibFrontier/A.lean: missing `.ilean` output"],
            }]
            with mock.patch.object(fl, "run_binary", return_value=fake_rows):
                rc_base, _, err_base = _run_main(["dead-code", "--base", base, "--root", str(root), "--lib-dir", str(lib_dir)])
                self.assertEqual(rc_base, 1)
                self.assertIn("missing `.ilean` output", err_base)
                self.assertIn("lake build", err_base)

                rc_all, _, err_all = _run_main(["dead-code", "--all", "--root", str(root), "--lib-dir", str(lib_dir)])
                self.assertEqual(rc_all, 1)
                self.assertIn("missing `.ilean` output", err_all)
                self.assertIn("lake build", err_all)

                summary_file = root / "pi-summary.md"
                rc_adv, out_adv, _ = _run_main([
                    "dead-code", "--pure-imports", "--base", base, "--github",
                    "--root", str(root), "--lib-dir", str(lib_dir), "--summary-file", str(summary_file),
                ])
                self.assertEqual(rc_adv, 0)
                written = summary_file.read_text(encoding="utf-8")
                self.assertIn("Incomplete coverage (1 file(s) not fully scanned)", written)
                self.assertIn("CslibFrontier/A.lean: missing `.ilean` output", written)
                self.assertIn("::warning title=Unused imports (incomplete coverage)::", out_adv)

    def test_projection_baseline_schema_and_formatting(self) -> None:
        baseline = fl.load_projection_baseline(fl.DEFAULT_PROJECTIONS_BASELINE)
        self.assertEqual(
            fl.DEFAULT_PROJECTIONS_BASELINE.read_text(encoding="utf-8"),
            fl.projection_baseline_text(baseline),
        )
        for path, keys in baseline.items():
            self.assertTrue(path.startswith("CslibFrontier/") and path.endswith(".lean"), path)
            self.assertTrue((fl.ROOT / path).is_file(), f"missing baselined file: {path}")
            self.assertTrue(keys and all(":" in k for k in keys), (path, keys))

    def test_projection_baseline_ratchet_shrink_rename_and_reject(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-ratchet-") as tmp:
            root = pathlib.Path(tmp)
            bl = root / "scripts/projection_chains_baseline.json"
            base = self._init_repo(root, {
                "CslibFrontier/B.lean": "module\npublic section\ndef ok : Nat := 1\nend\n",
                "scripts/projection_chains_baseline.json": fl.projection_baseline_text({
                    "CslibFrontier/A.lean": ["A.f:.1.2", "A.g:.2.1"],
                    "CslibFrontier/B.lean": ["B.h:.1.2"],
                }),
            })

            # Increasing a key, swapping a key, or adding a new file fails even with 0 changed Lean files.
            for bad_data in (
                {"CslibFrontier/A.lean": ["A.f:.1.2", "A.f:.1.2", "A.g:.2.1"], "CslibFrontier/B.lean": ["B.h:.1.2"]},
                {"CslibFrontier/A.lean": ["A.f:.1.2", "A.new:.2.1"], "CslibFrontier/B.lean": ["B.h:.1.2"]},
                {"CslibFrontier/A.lean": ["A.f:.1.2", "A.g:.2.1"], "CslibFrontier/B.lean": ["B.h:.1.2"], "CslibFrontier/New.lean": ["N.x:.1.2"]},
            ):
                bl.write_text(fl.projection_baseline_text(bad_data), encoding="utf-8")
                rc, _, err = _run_main(["projections", "--base", base, "--root", str(root)])
                self.assertEqual(rc, 1, bad_data)
                self.assertIn("ratchet violation", err)

            # Shrinking the baseline passes with 0 changed Lean files.
            bl.write_text(fl.projection_baseline_text({"CslibFrontier/A.lean": ["A.f:.1.2"]}), encoding="utf-8")
            self.assertEqual(_run_main(["projections", "--base", base, "--root", str(root)])[0], 0)

            # Rename preserves old keys without allowing increase, swap, or split increase.
            self.assertEqual(fl.check_projection_baseline_ratchet(
                "scripts/projection_chains_baseline.json",
                {"CslibFrontier/A.lean": ["A.f:.1.2"], "CslibFrontier/C.lean": ["B.h:.1.2"]},
                {"CslibFrontier/A.lean": ["A.f:.1.2", "A.g:.2.1"], "CslibFrontier/B.lean": ["B.h:.1.2"]},
                {"CslibFrontier/C.lean": "CslibFrontier/B.lean"},
            ), [])
            errs_bad = fl.check_projection_baseline_ratchet(
                "scripts/projection_chains_baseline.json",
                {"CslibFrontier/B.lean": ["B.h:.1.2"], "CslibFrontier/C.lean": ["B.h:.1.2"]},
                {"CslibFrontier/B.lean": ["B.h:.1.2"]},
                {"CslibFrontier/C.lean": "CslibFrontier/B.lean"},
            )
            self.assertEqual(len(errs_bad), 1)
            self.assertIn("ratchet violation", errs_bad[0])

            # Legacy `{path: int}` allows one-time schema-migration seeding; empty `{}` still rejects additions.
            self.assertEqual(fl.check_projection_baseline_ratchet(
                "scripts/projection_chains_baseline.json",
                {"CslibFrontier/A.lean": ["A.f:.1.2"], "CslibFrontier/Seeded.lean": ["S.g:.2.1"]},
                {"CslibFrontier/A.lean": 1}, {},
            ), [])
            self.assertEqual(len(fl.check_projection_baseline_ratchet(
                "scripts/projection_chains_baseline.json", {"CslibFrontier/Seeded.lean": ["S.g:.2.1"]}, {}, {},
            )), 1)

    def test_projection_stale_baseline_and_base_guard_edges(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-stale-") as tmp:
            root = pathlib.Path(tmp)
            mod = root / "CslibFrontier/Mod.lean"
            base = self._init_repo(root, {
                "CslibFrontier/Mod.lean": (
                    "module\n"
                    "def keep (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                    "def old (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                    "def cleaned (p : (Nat × Nat) × Nat) : Nat := p.2\n"
                    "def dup (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                    "def benign (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                    "instance myInst (p : (Nat × Nat) × Nat) : Inhabited Nat := ⟨p.1.2⟩\n"
                    "def proofMask (p : (Nat × Nat) × Nat) : { n // n = 0 } := ⟨0, by have _ := p.1.2; rfl⟩\n"
                    "theorem prefixOk (p q : Nat × (Nat × Nat)) : Prod.fst (Prod.snd p) = 0 → True := fun _ => trivial\n"
                    "theorem prefixStale (q r : Nat × Nat) : Prod.fst q + Prod.snd r = 0 → True := fun _ => trivial\n"
                    "def pipeOk (p : Nat × (Nat × Nat)) : Nat := p |> Prod.snd |> Prod.fst\n"
                    "def termMask (p : (Nat × Nat) × Nat) : Nat := 0\ntermination_by p.1.2\n"
                ),
            })
            mod.write_text(
                "module\n"
                "def keep (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "def brandNew (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "def gone (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "def cleaned (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "def dup (p : (Nat × Nat) × Nat) : Nat := p.1.2 + p.1.2\n"
                "def benign (p : (Nat × Nat) × Nat) : Nat := p.1.2 + p.2\n"
                "instance myInst (p : (Nat × Nat) × Nat) : Inhabited Nat := ⟨p.1.2 + p.2⟩\n"
                "def proofMask (p : (Nat × Nat) × Nat) : { n // n = p.1.2 } := ⟨p.1.2, by have _ := p.1.2; rfl⟩\n"
                "theorem prefixOk (p q : Nat × (Nat × Nat)) : Prod.fst (Prod.snd p) + Prod.fst q = 0 → True := fun _ => trivial\n"
                "theorem prefixStale (p : Nat × (Nat × Nat)) : Prod.fst (Prod.snd p) = 0 → True := fun _ => trivial\n"
                "def pipeOk (p : Nat × (Nat × Nat)) : Nat := (p |> Prod.snd |> Prod.fst) + Prod.fst p\n"
                "def termMask (p : (Nat × Nat) × Nat) : Nat := p.1.2\ntermination_by p.1.2\n",
                encoding="utf-8",
            )
            baseline = {"CslibFrontier/Mod.lean": [
                "keep:.1.2", "old:.1.2", "gone:.1.2", "cleaned:.1.2", "dup:.1.2", "dup:.1.2", "benign:.1.2",
                "myInst:.1.2", "proofMask:.1.2", "prefixOk:.2.1", "prefixStale:.2.1", "pipeOk:.2.1", "termMask:.1.2",
            ]}
            found = {"CslibFrontier/Mod.lean": [
                fl.ProjChain(d, ln, ch, ln, ln + (1 if d == "termMask" else 0))
                for d, ln, ch in (
                    ("keep", 2, ".1.2"), ("brandNew", 3, ".1.2"), ("gone", 4, ".1.2"), ("cleaned", 5, ".1.2"),
                    ("dup", 6, ".1.2"), ("dup", 6, ".1.2"), ("benign", 7, ".1.2"), ("myInst", 8, ".1.2"),
                    ("proofMask", 9, ".1.2"), ("prefixOk", 10, ".2.1"), ("prefixStale", 11, ".2.1"),
                    ("pipeOk", 12, ".2.1"), ("termMask", 13, ".1.2"),
                )
            ]}
            blocked, waived, _ = fl.classify_projection_findings(
                root, base, found, baseline, baseline, ["CslibFrontier/Mod.lean"], {},
            )
            self.assertEqual(
                sorted(r.declaration for r in waived.get("CslibFrontier/Mod.lean", [])),
                ["benign", "dup", "keep", "myInst", "pipeOk", "prefixOk"],
            )
            self.assertEqual(
                sorted(r.declaration for r in blocked.get("CslibFrontier/Mod.lean", [])),
                ["brandNew", "cleaned", "dup", "gone", "prefixStale", "proofMask", "termMask"],
            )
            self.assertEqual(fl._base_chain_capacity("PProd.fst (PProd.snd p) + Sigma.fst (q).1", ".2.1"), 1)
            self.assertEqual(fl._base_chain_capacity("PProd.fst (PProd.snd p) + Sigma.fst (q).1", ".1.1"), 1)
            self.assertIn("p.1.2", fl._mask_tactics("⟨by simp, p.1.2⟩"))
            self.assertEqual(fl._base_chain_capacity("let rest' := p.2\nrest' |> Prod.fst", "rest'.1 (via let rest' := ….2)"), 1)
            self.assertEqual(fl._extract_chains("(f x |> Prod.snd) |> Prod.fst"), [["2", "1"]])
            self.assertEqual(fl._extract_chains("(f x |> Prod.snd).1 + a.1 + b.2 |> Prod.fst"), [["2", "1"]])

    def test_projection_visibility_flip_blocks_unbaselined_chains(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-vis-") as tmp:
            root = pathlib.Path(tmp)
            mod = root / "CslibFrontier/Vis.lean"
            base = self._init_repo(root, {"CslibFrontier/Vis.lean": (
                "module\npublic section\ndef baselined (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "end\ndef hidden (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
            )})
            # Removing `end` exposes `hidden` without touching its lines: must block, never waive!
            mod.write_text(
                "module\npublic section\ndef baselined (p : (Nat × Nat) × Nat) : Nat := p.1.2\n"
                "def hidden (p : (Nat × Nat) × Nat) : Nat := p.1.2\nend\n", encoding="utf-8",
            )
            bl = {"CslibFrontier/Vis.lean": ["baselined:.1.2"]}
            found = {"CslibFrontier/Vis.lean": [fl.ProjChain("baselined", 3, ".1.2", 3, 3), fl.ProjChain("hidden", 4, ".1.2", 4, 4)]}
            blocked, waived, _ = fl.classify_projection_findings(root, base, found, bl, bl, ["CslibFrontier/Vis.lean"], {})
            self.assertEqual([r.declaration for r in waived["CslibFrontier/Vis.lean"]], ["baselined"])
            self.assertEqual([r.declaration for r in blocked["CslibFrontier/Vis.lean"]], ["hidden"])

    def test_projection_missing_olean_fails_closed_in_gate_modes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-missing-olean-") as tmp:
            root = pathlib.Path(tmp)
            base = self._init_repo(root, {"README.md": "base\n"})
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text("module\n", encoding="utf-8")
            lib_dir = root / "lib"; lib_dir.mkdir()
            fake_rows = [{"summary": True, "scanned": 0, "missing": ["CslibFrontier.A"], "incomplete": []}]
            with mock.patch.object(fl, "run_binary", return_value=fake_rows):
                for argv in (
                    ["projections", "--base", base, "--root", str(root), "--lib-dir", str(lib_dir)],
                    ["projections", "--all", "--root", str(root), "--lib-dir", str(lib_dir)],
                ):
                    rc, _, err = _run_main(argv)
                    self.assertEqual(rc, 1, argv)
                    self.assertIn("missing compiled `.olean` output for `CslibFrontier.A`", err)
                rc_rep, out_rep, _ = _run_main(["projections", "--report", "--root", str(root), "--lib-dir", str(lib_dir)])
                self.assertEqual(rc_rep, 0)
                self.assertIn("CslibFrontier.A: missing `.olean` output", out_rep)

    def test_projection_missing_build_and_flag_validation(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-miss-") as tmp:
            root = pathlib.Path(tmp)
            for argv in (
                ["projections", "--all", "--root", str(root), "--lib-dir", str(root / "missing")],
                ["projections", "--list", "--root", str(root), "--lib-dir", str(root / "missing")],
                ["projections", "--allow-increase", "--root", str(root)],
                ["projections", "--report", "--update-baseline", "--root", str(root)],
            ):
                self.assertEqual(_run_main(argv)[0], 1, argv)

    def test_projection_formatting_and_comparison_helpers(self) -> None:
        found = {
            "CslibFrontier/A.lean": [
                fl.ProjChain("Ns1.f", 8, ".1.2"),
                fl.ProjChain("Ns2.f", 12, ".2.1"),
            ],
            "CslibFrontier/B.lean": [fl.ProjChain("B.g", 5, ".1.2")],
        }
        baseline = {
            "CslibFrontier/A.lean": ["Ns1.f:.1.2"],
            "CslibFrontier/B.lean": ["B.g:.1.2", "B.old:.2.1"],
        }
        blocked, under = fl.compare_projection_entries(
            found, baseline, ["CslibFrontier/A.lean", "CslibFrontier/B.lean"],
        )
        self.assertEqual([r.key for r in blocked["CslibFrontier/A.lean"]], ["Ns2.f:.2.1"])
        self.assertEqual(under, [("CslibFrontier/B.lean", 1, 2)])
        over_txt = fl.format_projection_over(blocked, found, baseline)
        self.assertIn("CslibFrontier/A.lean: 1 unbaselined chain(s) (2 total, baseline 1):", over_txt)
        self.assertIn("CslibFrontier/A.lean:12: Ns2.f: `.2.1`", over_txt)
        listing_txt = fl.format_projection_listing(found)
        self.assertTrue(listing_txt.startswith("3 counted projection chain(s) in 2 module(s)."))
        self.assertIn("CslibFrontier/A.lean:8: Ns1.f: `.1.2`", listing_txt)
        self.assertIn("CslibFrontier/A.lean:12: Ns2.f: `.2.1`", listing_txt)


@unittest.skipUnless(
    shutil.which("lake") and (fl.ROOT / ".lake/packages").is_dir(),
    "needs Lean and the repository's packages (CI runs this after the build)",
)
class CompiledFixtureTests(unittest.TestCase):
    """End-to-end tests compiling real Lean `module` fixtures and running `frontier_lint`."""

    @classmethod
    def setUpClass(cls) -> None:
        binary = fl.ROOT / ".lake/build/bin/frontier_lint"
        if not (binary.is_file() and os.access(binary, os.X_OK)):
            raise unittest.SkipTest("needs built `.lake/build/bin/frontier_lint` (`lake build @/frontier_lint`)")
        cls.binary = binary
        cls._tmp = tempfile.TemporaryDirectory(prefix="frontier-lint-fixtures-")
        cls.root = pathlib.Path(cls._tmp.name)
        cls.build = cls.root / "build"
        cls.lean_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=fl.ROOT, text=True
        ).strip()
        cls.env = {**os.environ, "LEAN_PATH": f"{cls.build}{os.pathsep}{cls.lean_path}"}
        cls._compile_fixtures()

    @classmethod
    def tearDownClass(cls) -> None:
        if hasattr(cls, "_tmp"):
            cls._tmp.cleanup()

    @classmethod
    def _compile(cls, rel_mod: str, source: str) -> None:
        src = cls.root / f"{rel_mod}.lean"
        out = cls.build / f"{rel_mod}.olean"
        ilean = cls.build / f"{rel_mod}.ilean"
        src.parent.mkdir(parents=True, exist_ok=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source, encoding="utf-8")
        proc = subprocess.run(
            ["lean", f"--root={cls.root}", "-o", str(out), "-i", str(ilean), str(src)],
            cwd=fl.ROOT, env=cls.env, capture_output=True, text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"lean failed on {rel_mod}:\n{proc.stdout}\n{proc.stderr}")

    @classmethod
    def _compile_fixtures(cls) -> None:
        # Fixture 1: Tier A (`foundations-mono-type`, `function-extend-handroll`, `eqvgen-induction`)
        # + Tier C (`tactic-mode-def`, `long-inline-def-by`).
        long_by_lines = "\n".join(f"    let v{i} := {i}" for i in range(31))
        cls._compile("CslibFrontier/Foundations/TierAFixture", f"""\
module
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic

public section

def badMono (X : Type) (x : X) : X := x

def goodPoly (X : Type*) (x : X) : X := x

-- mono-type: intentional fixture check
def annotatedMono (X : Type) (x : X) : X := x

private def privateMono (X : Type) (x : X) : X := x

def badTacticDef (n : Nat) : Nat := by
  exact n

def badClassicalDef (n : Nat) : Nat :=
  by
    classical
    exact n

abbrev okAbbrev (n : Nat) : Nat := by
  exact n

def okWhere (n : Nat) : Nat × Nat where
  fst := by exact n
  snd := n

def badDefaultParamDef (x : Nat := 0) : Nat := by
  exact x

def okAutoParamDef (n : Nat) (_h : n = n := by rfl) : Nat := n

def badLongHeaderDef
  (a0 : Nat)
  (a1 : Nat)
  (a2 : Nat)
  (a3 : Nat)
  (a4 : Nat)
  (a5 : Nat)
  (a6 : Nat)
  (a7 : Nat)
  (a8 : Nat)
  (a9 : Nat)
  (a10 : Nat) : Nat := by
  exact a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10

def isDoubleQuote (c : Char) : Bool := c == '"'

def badAfterQuoteChar (n : Nat) : Nat := by
  exact n

def longInlineDef (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a

meta section
def metaLongInline (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a
end

def longInlineAfterMeta (n : Nat) : Nat :=
  let a := (by
{long_by_lines}
    exact n + v0)
  a

open Classical in
noncomputable def badExtend {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) : γ :=
  if h : ∃ x, f x = y then g (Classical.choose h) else d

open Classical in
noncomputable def badExtendDot {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) : γ :=
  if h : ∃ x, f x = y then g h.choose else d

theorem goodExtend {{α β γ : Type*}} (f : α → β) (g : α → γ) (d : γ) (y : β) :
    Function.extend f g (fun _ => d) y = Function.extend f g (fun _ => d) y := by
  classical
  simp only [Function.extend_def]

theorem badEqvGen {{α : Type*}} {{r : α → α → Prop}} {{a b : α}}
    (h : Relation.EqvGen r a b) (hr : ∀ x y, r x y → x = y) : a = b :=
  Relation.EqvGen.rec hr (fun _ => rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ i1 i2 => i1.trans i2) h

end
""")

        # Fixture 2: Tier A (`public-tactic-import`, `junk-boundary-lemma`)
        # + Tier B (`finset-card-bypass`, `update-simp-bypass`, `compute-degree-bypass`, `polytime-bypass`)
        # + Tier C (`added-import-all`, `cast-linarith-bypass`).
        cls._compile("CslibFrontier/Demo/Stubs", """\
module
public import Init

public section

namespace Turing.MultiTapeTM
structure ComputableInPolyTime (n : Nat) : Prop where
  ok : True
theorem ComputableInPolyTime.comp (h : ComputableInPolyTime n) : ComputableInPolyTime n := h
theorem ComputableInPolyTime.prod (h : ComputableInPolyTime n) : ComputableInPolyTime n := h
theorem ComputableInPolyTime.fst : ComputableInPolyTime 0 := ⟨trivial⟩
structure PolyBounded (n : Nat) : Prop where
  ok : True
theorem PolyBounded.const : PolyBounded 0 := ⟨trivial⟩
theorem PolyBounded.self (h : PolyBounded n) : PolyBounded n := h
end Turing.MultiTapeTM

syntax "polytime" : tactic
macro_rules | `(tactic| polytime) => `(tactic| exact Turing.MultiTapeTM.ComputableInPolyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst))
syntax "growth_poly" : tactic
macro_rules | `(tactic| growth_poly) => `(tactic| trivial)

end
""")
        cls._compile("CslibFrontier/Demo/MixedFixture", """\
module
public import CslibFrontier.Demo.Stubs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Basic
import all Init.Data.Nat.Basic

public section

theorem useLinarith (x : Nat) : x ≤ x := by linarith

theorem badPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst)

theorem goodPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by polytime

theorem badJunkDiv (x : Rat) : x / 0 = 0 := by
  rw [div_zero]

theorem okZeroNamed (x : Rat) : x / 0 = 0 := by
  rw [div_zero]

theorem badCastLinarith (n : Nat) : ((n + 1 : Nat) : Rat) ≤ (n : Rat) + 2 := by
  push_cast; linarith

theorem okCastLinarithArgs (n : Nat) : ((n + 1 : Nat) : Rat) ≤ (n : Rat) + 2 := by
  push_cast [Nat.cast_add]; linarith

theorem badFinsetCard {α : Type*} [DecidableEq α] (s t : Finset α) (h : Disjoint s t)
    (hs : s.card = 2) (ht : t.card = 3) : (s ∪ t).card ≤ 5 := by
  have h1 := Finset.card_union_of_disjoint h
  have h2 := Finset.card_le_card (Finset.subset_union_left (s₁ := s) (s₂ := t))
  omega

theorem badUpdateSimp (f : Nat → Nat) (a : Nat) (h1 : a ≠ 0) (h2 : a ≠ 1) (h3 : a ≠ 2) :
    Function.update (Function.update (Function.update f 0 10) 1 20) 2 30 a = f a := by
  rw [Function.update_of_ne h3]
  rw [Function.update_of_ne h2]
  rw [Function.update_of_ne h1]

end
""")

        # Fixture 3: Clean `import` + documented `import all` + `shake: keep`.
        cls._compile("CslibFrontier/Demo/CleanImports", """\
module
public import Mathlib.Tactic.Linarith -- shake: keep
-- Need private Nat helper for fixture.
import all Init.Data.Nat.Basic

public section
theorem okLin (x : Nat) : x ≤ x := by linarith
end
""")

        # Fixture 4: Verifies `Lean.extraModUses` decoding in `.olean.private` — using `ℕ` notation
        # provided transitively only by `public import Mathlib.Tactic.Linarith` records an exported
        # `extraModUse` (`Mathlib.Data.Nat.Notation`), suppressing `public-tactic-import`.
        cls._compile("CslibFrontier/Demo/ExtraModUseFixture", """\
module
public import Mathlib.Tactic.Linarith

public section
theorem okExtraUse (x : ℕ) : x ≤ x := by linarith
end
""")

        # Fixture 5: Prefix-sharing imports before flagged imports (exact token matching).
        cls._compile("CslibFrontier/Demo/PrefixImports", """\
module
public import Mathlib.Tactic.Linarith.Datatypes -- shake: keep
public import Mathlib.Tactic.Linarith
import all Init.Data.Nat.Basic -- reason for Basic
import all Init.Data.Nat

public section
theorem okPrefixLin (x : Nat) : x ≤ x := by linarith
end
""")

        # Fixture 6: One-line `theorem ... := by <tactic>` recognition vs `foo_by` non-match.
        cls._compile("CslibFrontier/Demo/OneLineTactics", """\
module
public import CslibFrontier.Demo.Stubs

public section
theorem oneLineGrowth : True := by growth_poly

theorem manualGrowthAfterOneLine : Turing.MultiTapeTM.PolyBounded 0 := by
  exact Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.const

theorem oneLineSemiPolytime : Turing.MultiTapeTM.ComputableInPolyTime 0 := by have _ := Turing.MultiTapeTM.ComputableInPolyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod Turing.MultiTapeTM.ComputableInPolyTime.fst); polytime
end
""")
        cls._compile("CslibFrontier/Demo/FooByNonMatch", """\
module
public import CslibFrontier.Demo.Stubs

public section
def foo_by (n : Nat) : Nat := n
def growth_poly : Nat := 0
theorem usesFooBy : foo_by growth_poly = foo_by growth_poly := rfl

theorem manualGrowthStillFlagged : Turing.MultiTapeTM.PolyBounded 0 := by
  exact Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.const
end
""")

        # DeadCode fixtures:
        # 7a. Pure-lemma leaves for `--pure-imports` tests.
        cls._compile("CslibFrontier/Demo/PureUnused", """\
module
public import Init

public section
theorem pure_unused_thm : 1 + 1 = 2 := rfl
end
""")
        cls._compile("CslibFrontier/Demo/PureUsed", """\
module
public import Init

public section
theorem pure_used_thm : 2 + 2 = 4 := rfl
end
""")
        cls._compile("CslibFrontier/Demo/PureProofOnly", """\
module
public import Init

public section
theorem pure_proof_only_thm : 3 + 3 = 6 := rfl
end
""")
        # 7b. Target of `import all` (private decl must be exempt).
        cls._compile("CslibFrontier/Demo/ImportAllTarget", """\
module
public import Init

private theorem hidden_for_import_all : True := trivial

public section
theorem pub_stub : True := trivial
end
""")
        # 7c. Main dead-code fixture: orphaned privates, exemptions (`example`, `@[simp]`, `@[fun_prop]`,
        # `@[ext]`, `attribute [local simp]`, `local macro`, `## Main`, `-- shake: keep`, mutual rec),
        # duplicate/subsumed imports, unused/used tactic imports (`Ring` facade!), `--pure-imports`.
        cls._compile("CslibFrontier/Demo/DeadCodeFixture", """\
module
public import Init
public import CslibFrontier.Demo.PureUsed
public import CslibFrontier.Demo.PureUnused
public import CslibFrontier.Demo.PureProofOnly
public import Mathlib.Tactic.FunProp
import all CslibFrontier.Demo.ImportAllTarget
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto -- shake: keep
import CslibFrontier.Demo.PureUsed
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.Abel

/-!
# Dead-code fixture

## Main results

* `listed_private_thm`: intentionally listed in module docstring.
-/

-- Unmarked declarations outside `public section` in a `module` file have `isPrivateName` in the
-- kernel, but are NOT source-level `private` declarations and must not be flagged as orphaned `private`.
theorem unmarked_module_local_thm : True := trivial
def unmarked_module_local_def : Nat := 99
/-- Docstring mentioning `private` must not trigger the `private` modifier check. -/
noncomputable def unmarked_doc_noncomp_def : Nat := Classical.choice ⟨0⟩
namespace DemoNS
protected def unmarked_protected_def : Nat := 88
end DemoNS

public section

private theorem orphan_thm : True := trivial
private lemma orphan_lem : True := trivial
private def orphan_def : Nat := 1
private abbrev orphan_abbrev := Nat
private noncomputable def orphan_noncomp_def : Nat := Classical.choice ⟨0⟩
private
  def multiline_orphan : Nat := 3

private def self_rec_orphan : Nat → Nat
  | 0 => 0
  | n + 1 => self_rec_orphan n

mutual
private def mutEven : Nat → Bool
  | 0 => true
  | n + 1 => mutOdd n
private def mutOdd : Nat → Bool
  | 0 => false
  | n + 1 => mutEven n
end

private theorem used_by_other : True := trivial
private theorem used_by_example : True := trivial
private def used_by_guard : Nat := 42
@[simp] private theorem simp_attr_thm : 1 + 0 = 1 := rfl
@[fun_prop] def DemoProp (_f : Nat → Nat) : Prop := True
@[fun_prop] private theorem fun_prop_attr_thm : DemoProp id := trivial
@[ext] private structure ExtBox where
  x : Nat
private theorem later_attr_thm : 2 + 0 = 2 := rfl
attribute [local simp] later_attr_thm
private theorem macro_quoted_thm : True := trivial
local macro "use_quoted" : tactic => `(tactic| exact macro_quoted_thm)
private theorem listed_private_thm : True := trivial
-- shake: keep
private theorem keep_private_thm : True := trivial
private def keep_after_quote_char (c : Char) : Bool := c == '"' -- shake: keep

theorem caller_thm (a b : Nat) : a + b = b + a := by
  have _ := used_by_other
  have _ := pure_proof_only_thm
  have _ := pure_used_thm
  ring

theorem caller_linarith (x : Nat) : x ≤ x := by linarith

example : True := used_by_example
#guard used_by_guard == 42

end
""")
        # 7d. `shake: keep-all` suppresses unused imports.
        cls._compile("CslibFrontier/Demo/KeepAllFixture", """\
module -- shake: keep-all
public import Init
import Mathlib.Tactic.Ring
import CslibFrontier.Demo.PureUnused

public section
theorem ka_ok : True := trivial
end
""")
        # 7e. Private unused vs used imports for `--pure-imports`.
        cls._compile("CslibFrontier/Demo/PureImportsFixture", """\
module
public import Init
import CslibFrontier.Demo.PureUnused
import CslibFrontier.Demo.PureUsed
import CslibFrontier.Demo.PureProofOnly -- shake: keep

public section
theorem use_pure : 2 + 2 = 4 := pure_used_thm
end
""")
        # 7f. Test-root fixture (`CslibFrontierTests/`): `private theorem`, `: Unit`, `: PUnit`,
        # documented parameterless `where` witness, and `-- shake: keep` exempt; orphaned `def`/`abbrev` caught.
        cls._compile("CslibFrontierTests/DeadCodeTestFixture", """\
module
public import Init

structure SampleWit where
  v : Nat

-- Unmarked top-level test `def` in a `module` file (not `private`) must not be flagged.
def unmarked_test_def : Nat := 99

private theorem test_assertion_ok : True := trivial
private def unit_check : Unit := ()
private def punit_check : PUnit := PUnit.unit
/-- Documented parameterless structure witness. -/
private def doc_witness : SampleWit where
  v := 7
-- shake: keep
private def kept_test_def : Nat := 1
private def orphan_test_def : Nat := 2
private abbrev orphan_test_abbrev := Nat
""")
        # 8. Projections fixture: positive chains (dotted, Prod.fst/snd, pipe, Sigma, PProd,
        # let-alias, structure, instance, subtype, outside efficiency predicate, Internal)
        # and exemptions (single proj, composition, destructuring/shadowed let, do let-mut,
        # proofs, term-mode Prop field, termination_by, private, named accessors, @[fun_prop],
        # efficiency predicates, section variable).
        cls._compile("CslibFrontier/Demo/ProjectionFixture", """\
module
public import Init
public import Mathlib.Tactic.FunProp

public section
def ComputableInPolyTimeFn {α β : Type} (_f : α → β) : Prop := True
def IsPPTOnFn {α β : Type} (_f : α → β) : Prop := True
@[fun_prop] def DemoProjProp {α β : Type} (_f : α → β) : Prop := True
structure CertBox where
  tag : Nat
  handle : IsPPTOnFn (fun x : (Nat × Nat) × Nat => x.1.2)
structure Wrap where
  field : Nat × (Nat × Nat)
abbrev PairInner := Nat × Nat
abbrev innerPred (q : PairInner) : Prop := q.2 = 0
abbrev outerPred (p : Nat × PairInner) : Prop := innerPred p.2
def opaquePred (p : Nat × (Nat × Nat)) : Prop := p.2.2 = 0

-- Positive cases (must be flagged):
theorem badDottedThm (c : (Nat × Nat) × Nat) : c.1.2 = c.1.2 := rfl
def badDefBody (c : (Nat × Nat) × Nat) : Nat := c.1.2 + c.2
theorem badProdPrefix (p : Nat × (Nat × Nat)) : Prod.fst (Prod.snd p) = 0 → True := fun _ => trivial
def badPipeChain (p : Nat × (Nat × Nat)) : Nat := (p |> Prod.snd |> Prod.fst) + 1
theorem badSigmaChain (p : (Σ _ : Nat, Nat) × Nat) : Sigma.fst p.1 = 0 → True := fun _ => trivial
def badPProdChain (p : PProd (PProd Nat Nat) Nat) : Nat := p.1.2 + 1
def badLetAlias (p : Nat × (Nat × Nat)) : Nat :=
  let rest := p.2
  rest.1 + rest.2
def badLetMultiHop (p : Nat × (Nat × (Nat × Nat))) : Nat :=
  let r := p.2
  let s := r.2
  s.1
structure BadStruct where
  f : (Nat × Nat) × Nat
  h : f.1.2 = 0
instance : Inhabited ((Nat × Nat) × Nat → Nat) := ⟨fun c => c.1.1⟩
theorem badOutsideEff (c : (Nat × Nat) × Nat) (_h : c.1.2 = 0) :
    ComputableInPolyTimeFn (fun p : (Nat × Nat) × Nat => p.1.1) := trivial
def badAccessorSig (c : (Nat × Nat) × Nat) (_h : c.1.2 = 0) : Nat := c.1.1
def badSubtypeData (c : (Nat × Nat) × Nat) : { n // n = c.1.1 } := ⟨c.1.1, by simp⟩
instance badInferInstanceAsChain (p : Nat × (Nat × Nat)) : Decidable (opaquePred p) :=
  inferInstanceAs (Decidable (p.2.2 = 0))
theorem badThmAfterHave (c : (Nat × Nat) × Nat) :
    have _h : 0 ≤ c.2 := Nat.zero_le _
    c.1.2 = c.1.2 := by
  rfl
theorem badLetTypeAnn (c : (Nat × Nat) × Nat) :
    let x : Fin (c.1.2 + 1) := ⟨0, Nat.succ_pos _⟩
    x = x := rfl
namespace Internal
theorem badInternal (c : (Nat × Nat) × Nat) : c.1.2 = 0 → True := fun _ => trivial
end Internal

-- Recursive/partial definitions (compiler-extracted helpers: _unsafe_rec, _sunfold/_f, _unary, _mutual, .mutual):
def badStructRec : Nat → (Nat × Nat) × Nat → Nat
  | 0, _ => 0 | n + 1, p => badStructRec n p + p.1.2
noncomputable def badNcStructRec : Nat → (Nat × Nat) × Nat → Nat
  | 0, _ => 0 | 1, p => p.2 | m + 2, p => badNcStructRec (m + 1) p + p.1.2
noncomputable def badNcWfRec (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.1.2 else badNcWfRec (n - 1) ((p.2, p.2), p.2)
termination_by n
partial def badPartialRec (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.1.2 else badPartialRec (n - 1) p
mutual
noncomputable def badMutWfA (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.1.2 else okMutWfB (n - 1) p
termination_by n
noncomputable def okMutWfB (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.2 else badMutWfA (n - 1) p
termination_by n
end
mutual
noncomputable def badMutPfA (n : Nat) (p : (Nat × Nat) × Nat) : Option Nat :=
  if n = 0 then some p.1.2 else okMutPfB (n - 1) p
partial_fixpoint
noncomputable def okMutPfB (n : Nat) (p : (Nat × Nat) × Nat) : Option Nat :=
  if n = 0 then some p.2 else badMutPfA (n - 1) p
partial_fixpoint
end

-- Exemptions (must produce 0 chains):
theorem okSingleProj (p : Nat × Nat) : p.1 + p.2 = p.2 + p.1 := Nat.add_comm _ _
def okComp : (Nat × (Nat × Nat)) → Nat := Prod.fst ∘ Prod.snd
def okHigherOrder (xs : List (Nat × Nat)) : List Nat := xs.map Prod.fst
def okDestructLet (p : Nat × ((Nat × Nat) × Nat)) : Nat := let (a, _b) := p.2; a.1
set_option linter.unusedVariables false in
def okShadowedLet (p : Nat × (Nat × Nat)) (q : Nat × Nat) : Nat := let r := p.2; let r := q; r.1
def okDoLetMut (n : Nat) : Id Nat := do
  let mut a := 0; let mut b := 1
  for _ in [0:n] do a := a + b; b := b + 1
  return a + b
theorem okProofOnly (c : (Nat × Nat) × Nat) : True := by have _ := c.1.2; trivial
def okPropField : CertBox where
  tag := 0
  handle := (by have _ : (Nat × Nat) × Nat → Nat := fun x => x.1.2; trivial)
def okTermPropField (c : (Nat × Nat) × Nat) : CertBox where
  tag := 0
  handle := (fun _ : Nat => trivial) c.1.2
def okTermBy : (Nat × Nat) × Nat → Nat
  | ((0, _), _) => 0 | ((n + 1, a), b) => okTermBy ((n, a), b)
termination_by p => p.1.1
def okStructRec : Nat → (Nat × Nat) × Nat → Nat
  | 0, _ => 0 | 1, p => p.2 | m + 2, p => okStructRec m p + okStructRec (m + 1) p
noncomputable def okNcStructRec : Nat → (Nat × Nat) × Nat → Nat
  | 0, _ => 0 | 1, p => p.2 | m + 2, p => okNcStructRec m p + okNcStructRec (m + 1) p
noncomputable def okNcWfRec (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.2 else okNcWfRec (n - 1) ((p.2, p.2), p.2)
termination_by n
partial def okPartialRec (n : Nat) (p : (Nat × Nat) × Nat) : Nat :=
  if n = 0 then p.2 else okPartialRec (n - 1) p
private def okPrivate (c : (Nat × Nat) × Nat) : Nat := c.1.2 + 1
abbrev okAccAbbrev (c : (Nat × Nat) × Nat) : Nat := c.1.2
abbrev okAccStructField (v : Wrap) : Nat := v.field.2.1
def okAccFun : (Nat × Nat) × Nat → Nat := fun c => c.1.2
instance okInferInstanceAsAbbrev (p : Nat × PairInner) : Decidable (outerPred p) :=
  inferInstanceAs (Decidable (innerPred p.2))
def okFinProofSubterm (c : Nat × (Fin 5 × Nat)) : Fin 5 := ⟨0, by have _ := c.2.1.isLt; omega⟩
@[fun_prop] theorem okFunProp : DemoProjProp (fun c : (Nat × Nat) × Nat => c.1.2) := trivial
@[local
  fun_prop] theorem okLocalMultilineFunProp : DemoProjProp (fun c : (Nat × Nat) × Nat => c.1.2) := trivial
theorem okEffConclusion : ComputableInPolyTimeFn (fun c : (Nat × Nat) × Nat => c.1.2) := trivial
theorem okEffIsPPT : IsPPTOnFn (fun c : Nat × (Nat × Nat) => Prod.fst (Prod.snd c)) := trivial

section
variable (hv : ∀ c : (Nat × Nat) × Nat, c.1.2 = 0)
include hv in
theorem okSectionVar : True := trivial
theorem okSectionVarUsed (c : (Nat × Nat) × Nat) : hv c = hv c := rfl
theorem badSectionVarLocalShadow (c : (Nat × Nat) × Nat) (hv : c.1.2 = 0) : hv = hv := rfl
theorem badOpenConclForall (c : (Nat × Nat) × Nat) : ∀ (hv : c.1.2 = 0), True := fun _ => trivial
end
theorem badClosedSectionConcl (c : (Nat × Nat) × Nat) : ∀ (hv : c.1.2 = 0), True := fun _ => trivial

section
variable (c : (Nat × Nat) × Nat) (h0 : c.1.2 = 0)
theorem okOpenZeroHdrUsed : h0 = h0 := rfl
theorem badOpenZeroHdrForall : ∀ (h0 : c.1.2 = 0), True := fun _ => trivial
end

section
variable (hn : ∀ xs : List Nat, xs.length = 0)
theorem badNonProjSecVar (c : (Nat × Nat) × Nat) : ∀ (hn : c.1.2 = 0), True := fun _ => trivial
end

end
""")

    def _run(self, stdin_lines: list[str], subcmd: str = "tactics", extra_args: list[str] = ()) -> tuple[list[dict], dict]:
        rows = fl.run_binary(
            self.root, subcmd, self.build, scan_all=False,
            stdin_text="\n".join(stdin_lines) + "\n",
            extra_args=extra_args,
        )
        summary = next(r for r in rows if r.get("summary"))
        findings = [r for r in rows if "rule" in r]
        return findings, summary

    def test_tier_a_and_c_rules(self) -> None:
        findings, summary = self._run(["CslibFrontier.Foundations.TierAFixture\t*"])
        self.assertEqual(summary["scanned"], 1)
        self.assertEqual(summary["incomplete"], [])
        by_rule: dict[str, list[dict]] = {}
        for f in findings:
            by_rule.setdefault(f["rule"], []).append(f)

        # `foundations-mono-type`: ONLY `badMono` fires (not `goodPoly`, `annotatedMono`, `privateMono`).
        mono = by_rule.get("foundations-mono-type", [])
        self.assertEqual(len(mono), 1, mono)
        self.assertIn("badMono", mono[0]["message"])

        # `tactic-mode-def`: `badTacticDef`, `badClassicalDef`, `badDefaultParamDef`,
        # `badLongHeaderDef`, and `badAfterQuoteChar` fire (not `okAbbrev`, `okWhere`, `okAutoParamDef`).
        tdefs = by_rule.get("tactic-mode-def", [])
        self.assertEqual(len(tdefs), 5, tdefs)
        for expected in ("badTacticDef", "badClassicalDef", "badDefaultParamDef", "badLongHeaderDef", "badAfterQuoteChar"):
            self.assertTrue(any(expected in f["message"] for f in tdefs), (expected, tdefs))
        self.assertTrue(any("badClassicalDef" in f["message"] and "open Classical in" in f["message"] for f in tdefs))

        # `long-inline-def-by`: `longInlineDef` and `longInlineAfterMeta` fire (not `metaLongInline`).
        long_inline = by_rule.get("long-inline-def-by", [])
        self.assertEqual(len(long_inline), 2, long_inline)
        self.assertTrue(any("longInlineDef" in f["message"] for f in long_inline))
        self.assertTrue(any("longInlineAfterMeta" in f["message"] for f in long_inline))
        self.assertFalse(any("metaLongInline" in f["message"] for f in long_inline))

        # `function-extend-handroll`: BOTH `badExtend` (`Classical.choose h`) and `badExtendDot` (`h.choose`) fire.
        extends = by_rule.get("function-extend-handroll", [])
        self.assertEqual(len(extends), 2, extends)
        src_lines = (self.root / "CslibFrontier/Foundations/TierAFixture.lean").read_text(encoding="utf-8").splitlines()
        dot_line = next(i + 1 for i, ln in enumerate(src_lines) if "g h.choose" in ln)
        self.assertTrue(any(f["line"] == dot_line for f in extends), (dot_line, extends))

        # `eqvgen-induction`: `badEqvGen` fires.
        self.assertEqual(len(by_rule.get("eqvgen-induction", [])), 1, by_rule)

    def test_tier_b_imports_and_zero_fp_on_tactic_invocation(self) -> None:
        findings, summary = self._run([
            "CslibFrontier.Demo.MixedFixture\t*",
            "CslibFrontier.Demo.CleanImports\t*",
            "CslibFrontier.Demo.ExtraModUseFixture\t*",
        ])
        self.assertEqual(summary["scanned"], 3)
        self.assertEqual(summary["incomplete"], [])
        self.assertGreater(summary["extraModUses"], 0, "Lean.extraModUses decoding returned 0 entries")

        # CleanImports (`shake: keep` + commented `import all`) and ExtraModUseFixture
        # (exported `Lean.extraModUses` entry for `Mathlib.Tactic.Linarith`) must produce 0 findings.
        clean_fs = [f for f in findings if f["path"].endswith("CleanImports.lean")]
        self.assertEqual(clean_fs, [])
        extra_fs = [f for f in findings if f["path"].endswith("ExtraModUseFixture.lean")]
        self.assertEqual(extra_fs, [])

        mixed = [f for f in findings if f["path"].endswith("MixedFixture.lean")]
        rules = {f["rule"] for f in mixed}
        self.assertTrue({
            "public-tactic-import",
            "added-import-all",
            "polytime-bypass",
            "junk-boundary-lemma",
            "cast-linarith-bypass",
            "finset-card-bypass",
            "update-simp-bypass",
        }.issubset(rules), mixed)

        # `goodPolytime` invokes `by polytime` -> only `badPolytime` is flagged!
        pt = [f for f in mixed if f["rule"] == "polytime-bypass"]
        self.assertEqual(len(pt), 1, pt)
        self.assertIn("badPolytime", pt[0]["message"])

        # `okZeroNamed` is exempt -> only `badJunkDiv` is flagged!
        junk = [f for f in mixed if f["rule"] == "junk-boundary-lemma"]
        self.assertEqual(len(junk), 1, junk)
        self.assertIn("badJunkDiv", junk[0]["message"])

        # `okCastLinarithArgs` uses `push_cast [...]` -> only `badCastLinarith` is flagged!
        cast = [f for f in mixed if f["rule"] == "cast-linarith-bypass"]
        self.assertEqual(len(cast), 1, cast)

    def test_line_range_filtering_scopes_findings(self) -> None:
        # Line 1..2 only covers `module` and `public import CslibFrontier.Demo.Stubs`.
        findings, _ = self._run(["CslibFrontier.Demo.MixedFixture\t1-2"])
        self.assertEqual(findings, [])

    def test_prefix_sharing_imports_match_exact_module_line(self) -> None:
        findings, summary = self._run(["CslibFrontier.Demo.PrefixImports\t*"])
        self.assertEqual(summary["scanned"], 1)
        self.assertEqual(summary["incomplete"], [])
        by_rule = {f["rule"]: f for f in findings}
        self.assertEqual(len(findings), 2, findings)
        self.assertEqual(by_rule["public-tactic-import"]["line"], 3)
        self.assertEqual(by_rule["added-import-all"]["line"], 5)
        # Filtering to the commented prefix lines (2 and 4) yields 0 findings.
        scoped_empty, _ = self._run(["CslibFrontier.Demo.PrefixImports\t2-2,4-4"])
        self.assertEqual(scoped_empty, [])

    def test_one_line_tactic_proofs_and_keyword_word_boundary(self) -> None:
        findings, summary = self._run([
            "CslibFrontier.Demo.OneLineTactics\t*",
            "CslibFrontier.Demo.FooByNonMatch\t*",
        ])
        self.assertEqual(summary["scanned"], 2)
        self.assertEqual(summary["incomplete"], [])
        one_line = [f for f in findings if f["path"].endswith("OneLineTactics.lean")]
        self.assertEqual(one_line, [], one_line)
        foo_by = [f for f in findings if f["path"].endswith("FooByNonMatch.lean")]
        self.assertEqual([f["rule"] for f in foo_by], ["growth-poly-bypass"], foo_by)

    def test_wrapper_run_binary_and_main_end_to_end(self) -> None:
        rows = fl.run_binary(self.root, "tactics", self.build, scan_all=True, stdin_text="")
        summary = next(r for r in rows if r.get("summary"))
        self.assertGreaterEqual(summary["scanned"], 7)
        self.assertEqual(summary["incomplete"], [])
        self.assertGreater(summary["extraModUses"], 0)
        rules = {r["rule"] for r in rows if "rule" in r}
        self.assertTrue({"foundations-mono-type", "function-extend-handroll", "public-tactic-import"}.issubset(rules))

        summary_file = self.root / "e2e-summary.md"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = fl.main([
                "tactics", "--all", "--github",
                "--root", str(self.root), "--lib-dir", str(self.build),
                "--summary-file", str(summary_file),
            ])
        self.assertEqual(rc, 0)
        written = summary_file.read_text(encoding="utf-8")
        self.assertIn("### Tactic adoption and hygiene notice (advisory)", written)
        self.assertNotIn("skipped: the tool failed", written)
        self.assertIn("`function-extend-handroll`", written)
        self.assertIn("::notice file=", buf.getvalue())

        rep_buf = io.StringIO()
        with contextlib.redirect_stdout(rep_buf):
            rc2 = fl.main(["tactics", "--report", "--root", str(self.root), "--lib-dir", str(self.build)])
        self.assertEqual(rc2, 0)
        self.assertIn("| Rule | Count |", rep_buf.getvalue())

    def test_corrupt_olean_recorded_as_incomplete_without_aborting(self) -> None:
        corrupt = self.build / "CslibFrontier/Demo/CorruptFixture.olean"
        corrupt.write_bytes(b"not a valid olean")
        try:
            for subcmd, stdin_text in (
                ("tactics", "CslibFrontier.Demo.CorruptFixture\t*\nCslibFrontier.Demo.CleanImports\t*\n"),
                ("dead-code", "CslibFrontier.Demo.CorruptFixture\nCslibFrontier.Demo.KeepAllFixture\n"),
                ("projections", "CslibFrontier.Demo.CorruptFixture\nCslibFrontier.Demo.CleanImports\n"),
            ):
                rows = fl.run_binary(
                    self.root, subcmd, self.build, scan_all=False,
                    stdin_text=stdin_text,
                )
                summary = next(r for r in rows if r.get("summary"))
                self.assertEqual(summary["scanned"], 1, subcmd)
                self.assertEqual(len(summary["incomplete"]), 1, (subcmd, summary["incomplete"]))
                self.assertIn("CorruptFixture.lean", summary["incomplete"][0])

            # Blocking `dead-code --all` and `projections --all` fail closed on a corrupt `.olean`.
            for subcmd in ("dead-code", "projections"):
                rc, _, err = _run_main([subcmd, "--all", "--root", str(self.root), "--lib-dir", str(self.build)])
                self.assertEqual(rc, 1, subcmd)
                self.assertIn("CorruptFixture.lean", err, subcmd)
        finally:
            corrupt.unlink(missing_ok=True)

    def test_missing_ilean_fails_gate_and_warns_advisory_end_to_end(self) -> None:
        ilean = self.build / "CslibFrontier/Demo/KeepAllFixture.ilean"
        backup = ilean.with_suffix(".ilean.bak")
        ilean.rename(backup)
        try:
            rc_all, _, err_all = _run_main(["dead-code", "--all", "--root", str(self.root), "--lib-dir", str(self.build)])
            self.assertEqual(rc_all, 1)
            self.assertIn("KeepAllFixture.lean: missing `.ilean` output", err_all)
            self.assertIn("lake build", err_all)

            with tempfile.TemporaryDirectory(prefix="fl-dc-ilean-e2e-") as tmp:
                repo = pathlib.Path(tmp)
                base = WrapperUnitTests._init_repo(repo, {"README.md": "base\n"})
                dst = repo / "CslibFrontier/Demo/KeepAllFixture.lean"
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(self.root / "CslibFrontier/Demo/KeepAllFixture.lean", dst)

                rc_gate, _, gate_err = _run_main(["dead-code", "--base", base, "--root", str(repo), "--lib-dir", str(self.build)])
                self.assertEqual(rc_gate, 1)
                self.assertIn("KeepAllFixture.lean: missing `.ilean` output", gate_err)
                self.assertIn("lake build", gate_err)

                rc_adv, adv_out, _ = _run_main([
                    "dead-code", "--pure-imports", "--base", base, "--root", str(repo), "--lib-dir", str(self.build),
                ])
                self.assertEqual(rc_adv, 0)
                self.assertIn("Incomplete coverage (1 file(s) not fully scanned)", adv_out)
                self.assertIn("KeepAllFixture.lean: missing `.ilean` output", adv_out)
        finally:
            backup.rename(ilean)

    def test_dead_code_gate_orphans_duplicates_and_tactic_imports(self) -> None:
        findings, summary = self._run(
            [
                "CslibFrontier.Demo.ImportAllTarget",
                "CslibFrontier.Demo.DeadCodeFixture",
                "CslibFrontier.Demo.KeepAllFixture",
                "CslibFrontierTests.DeadCodeTestFixture",
            ],
            subcmd="dead-code",
        )
        self.assertEqual(summary["scanned"], 4)
        self.assertEqual(summary["incomplete"], [])
        self.assertGreater(summary["extraModUses"], 0)

        # `ImportAllTarget` (target of `import all`) and `KeepAllFixture` (`shake: keep-all`) must be clean.
        self.assertEqual([f for f in findings if f["path"].endswith("ImportAllTarget.lean")], [])
        self.assertEqual([f for f in findings if f["path"].endswith("KeepAllFixture.lean")], [])

        # `DeadCodeFixture`: exact orphaned privates, duplicate/subsumed imports, unused tactic imports.
        dc = [f for f in findings if f["path"].endswith("DeadCodeFixture.lean")]
        self.assertEqual(
            {(f["rule"], f["name"]) for f in dc},
            {
                ("private", "orphan_thm"),
                ("private", "orphan_lem"),
                ("private", "orphan_def"),
                ("private", "orphan_abbrev"),
                ("private", "orphan_noncomp_def"),
                ("private", "multiline_orphan"),
                ("private", "self_rec_orphan"),
                ("duplicate_import", "CslibFrontier.Demo.PureUsed"),
                ("duplicate_import", "Mathlib.Tactic.SplitIfs"),
                ("import", "Mathlib.Tactic.SplitIfs"),
                ("import", "Mathlib.Tactic.Abel"),
            },
            dc,
        )
        # Note: `Mathlib.Tactic.Ring` (used via `by ring` -> `Ring.Basic`), `Mathlib.Tactic.Linarith`,
        # `Mathlib.Tactic.Tauto` (`shake: keep`), `keep_after_quote_char` (`'"'` before `-- shake: keep`),
        # and `meta import Mathlib.Tactic.Abel` are NOT flagged!

        # `DeadCodeTestFixture`: only `orphan_test_def` and `orphan_test_abbrev` flagged.
        tc = [f for f in findings if f["path"].endswith("DeadCodeTestFixture.lean")]
        self.assertEqual(
            {(f["rule"], f["name"]) for f in tc},
            {
                ("private", "orphan_test_def"),
                ("private", "orphan_test_abbrev"),
            },
            tc,
        )

    def test_dead_code_pure_imports_advisory(self) -> None:
        findings, summary = self._run(
            [
                "CslibFrontier.Demo.DeadCodeFixture",
                "CslibFrontier.Demo.KeepAllFixture",
                "CslibFrontier.Demo.PureImportsFixture",
            ],
            subcmd="dead-code",
            extra_args=["--pure-imports"],
        )
        self.assertEqual(summary["scanned"], 3)
        self.assertEqual([f for f in findings if f["path"].endswith("KeepAllFixture.lean")], [])

        pi = [f for f in findings if f["path"].endswith("PureImportsFixture.lean")]
        self.assertEqual(
            {(f["rule"], f["name"]) for f in pi},
            {("pure_import", "CslibFrontier.Demo.PureUnused")},
            pi,
        )

        dc = [f for f in findings if f["path"].endswith("DeadCodeFixture.lean")]
        pub_hits = {(f["rule"], f["name"]) for f in dc if f["rule"] == "public_pure_import"}
        self.assertTrue(
            {
                ("public_pure_import", "CslibFrontier.Demo.PureUnused"),
                ("public_pure_import", "CslibFrontier.Demo.PureProofOnly"),
                ("public_pure_import", "CslibFrontier.Demo.PureUsed"),
            }.issubset(pub_hits),
            dc,
        )

    def test_dead_code_wrapper_run_binary_and_main_end_to_end(self) -> None:
        rows = fl.run_binary(self.root, "dead-code", self.build, scan_all=True, stdin_text="")
        summary = next(r for r in rows if r.get("summary"))
        self.assertGreaterEqual(summary["scanned"], 10)
        self.assertEqual(summary["incomplete"], [])

        # `--all` fails with exit 1 on unbaselined dead-code fixtures; `--report` exits 0.
        rc_all, out_all, err_all = _run_main(["dead-code", "--all", "--root", str(self.root), "--lib-dir", str(self.build)])
        self.assertEqual(rc_all, 1)
        self.assertIn("orphan_thm", out_all)
        self.assertEqual(err_all, "")

        rc_rep, rep_out, _ = _run_main(["dead-code", "--report", "--root", str(self.root), "--lib-dir", str(self.build)])
        self.assertEqual(rc_rep, 0)
        self.assertIn("orphaned private declaration(s)", rep_out)

        # End-to-end `fl.main(["dead-code", "--base", ...])` and `--pure-imports --github --summary-file`
        # on a real git checkout backed by the compiled fixture `.olean`/`.ilean` outputs.
        with tempfile.TemporaryDirectory(prefix="fl-dc-e2e-") as tmp:
            repo = pathlib.Path(tmp)
            base = WrapperUnitTests._init_repo(repo, {"README.md": "base\n"})
            for rel in ("CslibFrontier/Demo/DeadCodeFixture.lean", "CslibFrontier/Demo/PureImportsFixture.lean"):
                dst = repo / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(self.root / rel, dst)

            rc_gate, _, gate_err = _run_main(["dead-code", "--base", base, "--root", str(repo), "--lib-dir", str(self.build)])
            self.assertEqual(rc_gate, 1)
            self.assertIn("ERROR: CslibFrontier/Demo/DeadCodeFixture.lean:", gate_err)

            pi_summary = repo / "pure-imports-summary.md"
            rc_pi, pi_out, _ = _run_main([
                "dead-code", "--pure-imports", "--base", base, "--github",
                "--root", str(repo), "--lib-dir", str(self.build), "--summary-file", str(pi_summary),
            ])
            self.assertEqual(rc_pi, 0)
            written = pi_summary.read_text(encoding="utf-8")
            self.assertIn("### Unused private and pure-lemma imports (advisory)", written)
            self.assertNotIn("skipped: the tool failed", written)
            self.assertIn("`CslibFrontier.Demo.PureUnused`", written)
            self.assertIn("::notice file=CslibFrontier/Demo/PureImportsFixture.lean,", pi_out)

    def test_projections_positive_chains_and_exemptions(self) -> None:
        findings, summary = self._run(["CslibFrontier.Demo.ProjectionFixture"], subcmd="projections")
        self.assertEqual((summary["scanned"], summary["missing"], summary["incomplete"]), (1, [], []))
        self.assertTrue(all(f["startLine"] > 0 and f["endLine"] >= f["startLine"] for f in findings), findings)

        from collections import Counter
        self.assertEqual(dict(Counter(f["decl"] for f in findings)), {
            "badDottedThm": 2, "badDefBody": 1, "badProdPrefix": 1, "badPipeChain": 1,
            "badSigmaChain": 1, "badPProdChain": 1, "badLetAlias": 2, "badLetMultiHop": 2,
            "BadStruct": 1, "instInhabitedForallProdNat_cslibFrontier": 1, "badOutsideEff": 1,
            "badAccessorSig": 1, "badSubtypeData": 2, "badInferInstanceAsChain": 1,
            "badThmAfterHave": 2, "badLetTypeAnn": 1, "opaquePred": 1, "Internal.badInternal": 1,
            "badStructRec": 1, "badNcStructRec": 1, "badNcWfRec": 1, "badPartialRec": 1,
            "badMutWfA": 1, "badMutPfA": 1, "badSectionVarLocalShadow": 1,
            "badOpenConclForall": 1, "badClosedSectionConcl": 1, "badOpenZeroHdrForall": 1,
            "badNonProjSecVar": 1,
        }, findings)
        have_hits = [f for f in findings if f["decl"] == "badThmAfterHave"]
        self.assertTrue(all(f["endLine"] > f["line"] + 1 for f in have_hits), have_hits)
        self.assertEqual(
            sorted(f["chain"] for f in findings if f["decl"] == "badLetAlias"),
            ["rest.1 (via let rest := ….2)", "rest.2 (via let rest := ….2)"],
        )

        # Also verify `fl.run_binary` end-to-end in `--all` mode.
        all_rows = fl.run_binary(self.root, "projections", self.build, scan_all=True, stdin_text="")
        all_summary = next(r for r in all_rows if r.get("summary"))
        self.assertGreaterEqual(all_summary["scanned"], 10)
        self.assertEqual(all_summary["incomplete"], [])
        self.assertEqual(sum(1 for r in all_rows if r.get("path") == "CslibFrontier/Demo/ProjectionFixture.lean"), 34)

    def test_projections_cli_ratchet_report_list_update_and_missing_olean_e2e(self) -> None:
        with tempfile.TemporaryDirectory(prefix="fl-proj-cli-") as tmp:
            repo = pathlib.Path(tmp)
            src_rel = "CslibFrontier/Demo/ProjectionFixture.lean"
            bl_path = repo / "scripts/projection_chains_baseline.json"
            base = WrapperUnitTests._init_repo(repo, {src_rel: "module\n", "scripts/projection_chains_baseline.json": "{}\n"})
            shutil.copy2(self.root / src_rel, repo / src_rel)
            tail = ["--root", str(repo), "--lib-dir", str(self.build)]

            rc, _, err = _run_main(["projections", "--base", base, *tail])
            self.assertEqual(rc, 1)
            self.assertIn(f"{src_rel}: 34 unbaselined chain(s) (34 total, baseline 0):", err)

            rc, out, _ = _run_main(["projections", "--report", *tail])
            self.assertEqual(rc, 0)
            self.assertIn("report only, nothing is enforced.", out)

            rc, out, _ = _run_main(["projections", "--list", src_rel, *tail])
            self.assertEqual(rc, 0)
            self.assertIn("34 counted projection chain(s) in 1 module(s).", out)

            rc, _, err = _run_main(["projections", "--base", base, "--update-baseline", *tail])
            self.assertEqual(rc, 1)
            self.assertIn("--allow-increase", err)

            rc, _, _ = _run_main(["projections", "--base", base, "--update-baseline", "--allow-increase", *tail])
            self.assertEqual(rc, 0)
            written_bl = json.loads(bl_path.read_text(encoding="utf-8"))
            self.assertEqual((list(written_bl.keys()), len(written_bl[src_rel])), ([src_rel], 34))

            # Unbuilt `.lean` file: `--base`/`--all` fail closed; `--report` flags Incomplete coverage
            # and does NOT falsely report a baselined unbuilt module as stale.
            unbuilt_rel = "CslibFrontier/Demo/UnbuiltMod.lean"
            bl_path.write_text(fl.projection_baseline_text({unbuilt_rel: ["UnbuiltMod.f:.1.2"]}), encoding="utf-8")
            (repo / unbuilt_rel).write_text("module\n", encoding="utf-8")
            rc_rep, rep_out, _ = _run_main(["projections", "--report", *tail])
            self.assertEqual(rc_rep, 0)
            self.assertIn("Incomplete coverage:", rep_out)
            self.assertIn("CslibFrontier.Demo.UnbuiltMod: missing `.olean` output", rep_out)
            self.assertNotIn("Entries above the current count:", rep_out)

            bl_path.write_text("{}\n", encoding="utf-8")
            for argv in (["projections", "--base", base, *tail], ["projections", "--all", *tail]):
                rc, _, err = _run_main(argv)
                self.assertEqual(rc, 1, argv)
                self.assertIn("missing compiled `.olean` output for `CslibFrontier.Demo.UnbuiltMod`", err)


if __name__ == "__main__":
    unittest.main()
