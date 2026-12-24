"""Unit tests for scripts/check_security_premises.py, on synthetic reader output and, when Lean is
available, on a compiled module (`CompiledFixtureTests`) read by scripts/SecurityPremises.lean."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_security_premises as c  # noqa: E402

SCHNORR = "Cslib.Crypto.Schnorr.negligible_eufCma"
HELPER = "Cslib.Crypto.Garbling.advantage_le_mul"
SCHNORR_PATH = "CslibFrontier/Crypto/Schnorr.lean"
HELPER_PATH = "CslibFrontier/Crypto/Garbling.lean"


def row(name: str, module: str, line: int, *premises: tuple[str, str, str]) -> str:
    """A line of the reader's output: premises as `(binder, kind, constructed constant)`."""
    return json.dumps({"n": name, "m": module, "l": line,
                       "h": [{"b": b, "k": [k], "c": [const]} for b, k, const in premises]})


OUTPUT = "\n".join([
    row(SCHNORR, "CslibFrontier.Crypto.Schnorr", 10,
        ("hDL", "negligible", "Cslib.Crypto.Schnorr.reduction")),
    row(HELPER, "CslibFrontier.Crypto.Garbling", 20,
        ("hε", "advantage", "Cslib.Crypto.Garbling.reduction"),
        ("hε", "member", "Cslib.Crypto.Garbling.reduction")),
    json.dumps({"theorems": 2, "modules": 2, "missing": []}),
])


def entry(path: str, premises: list[str], why: str = "justified") -> dict:
    return {"module": path, "premises": premises, "why": why}


class ParseTests(unittest.TestCase):
    def test_rows_and_summary(self) -> None:
        hits, summary = c.parse(OUTPUT)
        self.assertEqual(summary["theorems"], 2)
        self.assertEqual(hits[SCHNORR].path, SCHNORR_PATH)
        self.assertEqual(hits[SCHNORR].line, 10)
        # Two findings for one binder merge their kinds.
        self.assertEqual(hits[HELPER].premises["hε"],
                         (("advantage", "member"), ("Cslib.Crypto.Garbling.reduction",)))


class CompareTests(unittest.TestCase):
    def setUp(self) -> None:
        self.hits, _ = c.parse(OUTPUT)

    def test_recorded_premises_pass(self) -> None:
        baseline = {SCHNORR: entry(SCHNORR_PATH, ["hDL"]), HELPER: entry(HELPER_PATH, ["hε"])}
        self.assertFalse(c.compare(self.hits, baseline, None))

    def test_unrecorded_premise_fails_only_in_scope(self) -> None:
        baseline = {HELPER: entry(HELPER_PATH, ["hε"])}
        problems = c.compare(self.hits, baseline, {SCHNORR_PATH})
        self.assertEqual([(h.name, b) for h, b in problems.new], [(SCHNORR, ["hDL"])])
        self.assertFalse(c.compare(self.hits, baseline, {HELPER_PATH}))

    def test_a_new_premise_of_a_recorded_theorem_fails(self) -> None:
        hits = dict(self.hits)
        hits[SCHNORR] = c.Hit(SCHNORR, SCHNORR_PATH, 10, {
            **self.hits[SCHNORR].premises, "hKey": (("efficiency",), ("keyGen",))})
        problems = c.compare(hits, {SCHNORR: entry(SCHNORR_PATH, ["hDL"])}, {SCHNORR_PATH})
        self.assertEqual([b for _, b in problems.new], [["hKey"]])

    def test_stale_entries_fail_in_their_module(self) -> None:
        baseline = {HELPER: entry(HELPER_PATH, ["hε"]), SCHNORR: entry(SCHNORR_PATH, ["hDL"]),
                    "Cslib.Crypto.Gone.thm": entry("CslibFrontier/Crypto/Gone.lean", ["h"])}
        del self.hits[SCHNORR]
        problems = c.compare(self.hits, baseline, {SCHNORR_PATH})
        self.assertEqual([name for name, _, _ in problems.stale], [SCHNORR])
        everywhere = c.compare(self.hits, baseline, None)
        self.assertEqual([name for name, _, _ in everywhere.stale],
                         ["Cslib.Crypto.Gone.thm", SCHNORR])
        self.assertIn("no longer flagged: hDL", c.report(problems))

    def test_moved_theorem_needs_its_entry_updated(self) -> None:
        baseline = {SCHNORR: entry("CslibFrontier/Crypto/Old.lean", ["hDL"])}
        problems = c.compare(self.hits, baseline, {SCHNORR_PATH})
        self.assertEqual([gone for _, _, gone in problems.stale], [[]])
        self.assertIn("module moved", c.report(problems))

    def test_entries_need_a_justification(self) -> None:
        baseline = {SCHNORR: entry(SCHNORR_PATH, ["hDL"], why=" ")}
        problems = c.compare(self.hits, baseline, {SCHNORR_PATH})
        self.assertEqual(problems.unjustified, [SCHNORR])

    def test_empty_premises_entry_is_always_stale(self) -> None:
        gone = "Cslib.Crypto.Gone.thm"
        baseline = {
            gone: entry(SCHNORR_PATH, [], "stale empty entry"),
            SCHNORR: entry(SCHNORR_PATH, [], "empty on live hit"),
        }
        problems = c.compare(self.hits, baseline, {SCHNORR_PATH})
        self.assertEqual([name for name, _, _ in problems.stale], [gone, SCHNORR])
        self.assertEqual([(h.name, b) for h, b in problems.new], [(SCHNORR, ["hDL"])])
        rendered = c.report(problems)
        self.assertIn(f"{SCHNORR_PATH}: {gone} (no recorded premises)", rendered)
        self.assertNotIn("module moved", rendered)
        summary = c.summary_data(self.hits, baseline, problems)
        self.assertEqual(summary["stale_baseline_count"], 2)
        self.assertEqual(
            [row["reason"] for row in summary["stale_baseline"]],
            ["no recorded premises", "no recorded premises"],
        )


class BaselineTests(unittest.TestCase):
    def test_text_round_trips_one_entry_per_line(self) -> None:
        baseline = {HELPER: entry(HELPER_PATH, ["hε"]), SCHNORR: entry(SCHNORR_PATH, ["hDL"])}
        text = c.baseline_text(baseline)
        self.assertEqual(json.loads(text), baseline)
        self.assertEqual(len(text.splitlines()), 4)
        # Grouped by module: Garbling before Schnorr.
        self.assertLess(text.index(HELPER), text.index(SCHNORR))
        self.assertEqual(c.baseline_text({}), "{\n}\n")

    def test_update_keeps_justifications_and_drops_stale_entries(self) -> None:
        hits, _ = c.parse(OUTPUT)
        baseline = {SCHNORR: entry(SCHNORR_PATH, ["hDL"], "kept"),
                    "Cslib.Crypto.Gone.thm": entry("CslibFrontier/Crypto/Gone.lean", ["h"])}
        updated = c.update(hits, baseline, {SCHNORR_PATH, HELPER_PATH})
        self.assertEqual(updated[SCHNORR]["why"], "kept")
        self.assertEqual(updated[HELPER], entry(HELPER_PATH, ["hε"], ""))
        # Out of scope: kept as it is.
        self.assertIn("Cslib.Crypto.Gone.thm", updated)
        self.assertNotIn("Cslib.Crypto.Gone.thm", c.update(hits, baseline, None))

    def test_load_baseline_rejects_empty_premises(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "baseline.json"
            for bad in (
                {SCHNORR: entry(SCHNORR_PATH, [], "empty list")},
                {SCHNORR: entry(SCHNORR_PATH, [""], "empty binder")},
            ):
                path.write_text(json.dumps(bad), encoding="utf-8")
                with self.assertRaises(SystemExit) as raised:
                    c.load_baseline(path)
                self.assertIn("expected a JSON object", str(raised.exception.code))


class CheckerChangedTests(unittest.TestCase):
    def test_only_the_checker_and_its_baseline_count(self) -> None:
        for changed, expected in ((["scripts/security_premises_baseline.json"], True),
                                  (["scripts/SecurityPremises.lean"], True),
                                  (["CslibFrontier/Crypto/Schnorr.lean", "AGENTS.md"], False)):
            with mock.patch.object(c.cer.ccf, "changed_files", return_value=(changed, [])):
                self.assertEqual(c.checker_changed(c.ROOT, "origin/main"), expected, changed)


class MainTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.baseline = pathlib.Path(tmp.name) / "baseline.json"
        hits, _ = c.parse(OUTPUT)
        self.checker_changed = mock.patch.object(c, "checker_changed", return_value=False)
        for patcher in (mock.patch.object(c, "scan", return_value=hits),
                        mock.patch.object(c.cer, "touched_modules", return_value={SCHNORR_PATH}),
                        self.checker_changed):
            patcher.start()
            self.addCleanup(patcher.stop)

    def run_main(self, baseline: dict | None, *args: str) -> tuple[int, str, str]:
        if baseline is not None:
            self.baseline.write_text(c.baseline_text(baseline))
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main(["--no-build-check", "--baseline", str(self.baseline), *args])
        return code, out.getvalue(), err.getvalue()

    def test_pull_request_mode_fails_on_a_new_premise(self) -> None:
        code, _, err = self.run_main({})
        self.assertEqual(code, 1)
        self.assertIn(f"{SCHNORR_PATH}:10: {SCHNORR}", err)
        self.assertIn("premise hDL: negligible about `Cslib.Crypto.Schnorr.reduction`", err)
        self.assertNotIn(HELPER, err)

    def test_pull_request_mode_reports_untouched_modules(self) -> None:
        code, out, err = self.run_main({SCHNORR: entry(SCHNORR_PATH, ["hDL"])})
        self.assertEqual(code, 0)
        self.assertIn("Not enforced", out)
        self.assertIn(f"{HELPER_PATH}:20: {HELPER}", out)
        self.assertEqual(err, "")
        with mock.patch.dict(c.os.environ, {"GITHUB_ACTIONS": "true"}):
            out = self.run_main(None)[1]
        self.assertIn("::notice title=Security premises::1 difference(s)", out)

    def test_a_change_to_the_checker_enforces_every_module(self) -> None:
        with mock.patch.object(c, "checker_changed", return_value=True):
            code, out, err = self.run_main({SCHNORR: entry(SCHNORR_PATH, ["hDL"])})
        self.assertEqual(code, 1)
        self.assertIn("every module is enforced", out)
        self.assertIn(f"{HELPER_PATH}:20: {HELPER}", err)

    def test_advisory_mode_prints_a_new_premise_and_succeeds(self) -> None:
        # Outside GitHub Actions there is no workflow notice, whatever the caller's environment.
        with mock.patch.dict(c.os.environ, {"GITHUB_ACTIONS": "false"}):
            code, out, err = self.run_main({}, "--advisory")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("prompt to open the statement, not a failure", out)
        self.assertIn(f"{SCHNORR_PATH}:10: {SCHNORR}", out)
        self.assertIn("premise hDL: negligible about `Cslib.Crypto.Schnorr.reduction`", out)
        # The untouched module is counted, not listed.
        self.assertNotIn(HELPER, out)
        self.assertIn("advisory, nothing is enforced. 1 more difference(s) in modules this "
                      "change does not touch", out)
        self.assertNotIn("::notice", out)
        with mock.patch.dict(c.os.environ, {"GITHUB_ACTIONS": "true"}):
            code, out, _ = self.run_main(None, "--advisory")
        self.assertEqual(code, 0)
        self.assertIn("::notice title=Security premises (advisory)::1 difference(s)", out)

    def test_advisory_mode_prints_stale_and_unjustified_entries_and_succeeds(self) -> None:
        gone = "Cslib.Crypto.Schnorr.gone"
        code, out, err = self.run_main({SCHNORR: entry(SCHNORR_PATH, ["hDL"], why=""),
                                        gone: entry(SCHNORR_PATH, ["h"])}, "--advisory")
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"{SCHNORR_PATH}: {gone} (no longer flagged: h)", out)
        self.assertIn("without a justification", out)

    def test_advisory_mode_is_quiet_without_differences(self) -> None:
        with mock.patch.dict(c.os.environ, {"GITHUB_ACTIONS": "true"}):
            code, out, err = self.run_main({SCHNORR: entry(SCHNORR_PATH, ["hDL"]),
                                            HELPER: entry(HELPER_PATH, ["hε"])}, "--advisory")
        self.assertEqual((code, err), (0, ""))
        self.assertNotIn("::notice", out)
        self.assertIn("checking 1 changed module(s); advisory, nothing is enforced.\n", out)

    def test_advisory_mode_reports_every_module_when_the_checker_changes(self) -> None:
        with mock.patch.object(c, "checker_changed", return_value=True):
            code, out, _ = self.run_main({}, "--advisory")
        self.assertEqual(code, 0)
        self.assertIn("every module is reported", out)
        self.assertIn(f"{HELPER_PATH}:20: {HELPER}", out)

    def test_advisory_mode_still_fails_on_a_broken_tool(self) -> None:
        # A malformed baseline and a crashed scan are errors, not findings.
        self.baseline.write_text('{"Cslib.Crypto.Schnorr.thm": {"module": 1}}')
        with self.assertRaises(SystemExit) as raised:
            self.run_main(None, "--advisory")
        self.assertIn("expected a JSON object", str(raised.exception.code))
        self.baseline.write_text(json.dumps({SCHNORR: entry(SCHNORR_PATH, [], "empty")}))
        with self.assertRaises(SystemExit) as raised:
            self.run_main(None, "--advisory")
        self.assertIn("expected a JSON object", str(raised.exception.code))
        self.baseline.write_text("{not json")
        with self.assertRaises(json.JSONDecodeError):
            self.run_main(None, "--advisory")
        with mock.patch.object(c, "scan", side_effect=SystemExit("the reader failed")), \
                self.assertRaises(SystemExit) as raised:
            self.run_main({}, "--advisory")
        self.assertEqual(raised.exception.code, "the reader failed")

    def test_advisory_mode_does_not_write_the_baseline(self) -> None:
        with self.assertRaises(SystemExit) as raised:
            self.run_main({}, "--advisory", "--update-baseline")
        self.assertEqual(raised.exception.code, 2)

    def test_report_mode_succeeds(self) -> None:
        code, out, _ = self.run_main({}, "--report")
        self.assertEqual(code, 0)
        self.assertIn(HELPER, out)
        self.assertIn("report only", out)

    def test_scan_output_reads_precomputed_file_and_checks_missing(self) -> None:
        scan_file = self.baseline.parent / "precomputed.jsonl"
        scan_file.write_text(OUTPUT + "\n", encoding="utf-8")
        with mock.patch.object(c, "scan", side_effect=AssertionError("Lean scan must not run")):
            code, out, err = self.run_main(
                {SCHNORR: entry(SCHNORR_PATH, ["hDL"]), HELPER: entry(HELPER_PATH, ["hε"])},
                "--scan-output", str(scan_file),
            )
        self.assertEqual((code, err), (0, ""))
        self.assertIn("2 flagged theorem(s)", out)

        missing_file = self.baseline.parent / "missing.jsonl"
        missing_file.write_text(
            json.dumps({"theorems": 0, "modules": 0, "missing": ["CslibFrontier.Missing"]}) + "\n",
            encoding="utf-8",
        )
        with mock.patch.object(c, "scan", side_effect=AssertionError("Lean scan must not run")), \
                self.assertRaises(SystemExit) as raised:
            self.run_main({}, "--scan-output", str(missing_file))
        self.assertIn("build outputs are missing", str(raised.exception.code))

        truncated = self.baseline.parent / "truncated.jsonl"
        truncated.write_text("", encoding="utf-8")
        with mock.patch.object(c, "scan", side_effect=AssertionError("Lean scan must not run")), \
                self.assertRaises(SystemExit) as raised:
            self.run_main({}, "--scan-output", str(truncated))
        self.assertIn("missing summary row", str(raised.exception.code))

        wrong_mode = self.baseline.parent / "assumptions.jsonl"
        wrong_mode.write_text(
            json.dumps({"a": "Cslib.Crypto.DDH", "m": "CslibFrontier.Crypto.X", "l": 1, "doc": ""})
            + "\n"
            + json.dumps({"theorems": 1, "modules": 1, "missing": []}) + "\n",
            encoding="utf-8",
        )
        with mock.patch.object(c, "scan", side_effect=AssertionError("Lean scan must not run")), \
                self.assertRaises(SystemExit) as raised:
            self.run_main({}, "--scan-output", str(wrong_mode))
        self.assertIn("invalid SecurityPremises scan output", str(raised.exception.code))

    def test_run_lean_scan_forwards_args_and_fails_closed(self) -> None:
        ok = subprocess.CompletedProcess([], 0, stdout=OUTPUT + "\n", stderr="")
        with mock.patch.object(c, "resolve_security_premises",
                               return_value=["lake", "env", "lean", "--run", c.TOOL]), \
                mock.patch.object(c.subprocess, "run", return_value=ok) as run_mock:
            got = c.run_lean_scan(c.ROOT, pathlib.Path("b"), ["M"], "--reductions")
            self.assertEqual(got, OUTPUT + "\n")
        self.assertEqual(
            run_mock.call_args.args[0],
            ["lake", "env", "lean", "--run", c.TOOL, "b", "--reductions"],
        )
        self.assertEqual(run_mock.call_args.kwargs["input"], "M\n")
        with mock.patch.object(c, "resolve_security_premises",
                               return_value=["/repo/.lake/build/bin/security_premises"]), \
                mock.patch.object(c.subprocess, "run", return_value=ok) as native_mock:
            self.assertEqual(c.run_lean_scan(c.ROOT, pathlib.Path("b"), ["M"], "--assumptions"),
                             OUTPUT + "\n")
        self.assertEqual(
            native_mock.call_args.args[0],
            ["/repo/.lake/build/bin/security_premises", "b", "--assumptions"],
        )
        bad = subprocess.CompletedProcess([], 1, stdout="", stderr="boom")
        with mock.patch.object(c.subprocess, "run", return_value=bad), \
                self.assertRaises(SystemExit) as raised:
            c.run_lean_scan(c.ROOT, pathlib.Path("b"), ["M"])
        self.assertIn("boom", str(raised.exception.code))

    def test_resolve_security_premises_prefers_fresh_native_binary_and_falls_back(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            src = root / c.TOOL
            binary = root / c.BINARY_REL
            src.parent.mkdir(parents=True)
            binary.parent.mkdir(parents=True)
            src.write_text("-- source\n", encoding="utf-8")
            # Missing binary -> interpreted fallback.
            self.assertEqual(
                c.resolve_security_premises(root),
                ["lake", "env", "lean", "--run", c.TOOL],
            )
            # Non-executable binary -> interpreted fallback.
            binary.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            binary.chmod(0o644)
            self.assertEqual(
                c.resolve_security_premises(root),
                ["lake", "env", "lean", "--run", c.TOOL],
            )
            # Fresh executable binary -> native path.
            binary.chmod(0o755)
            src_mtime = src.stat().st_mtime
            c.os.utime(binary, (src_mtime + 10.0, src_mtime + 10.0))
            self.assertEqual(c.resolve_security_premises(root), [str(binary)])
            # Stale binary (older than scripts/SecurityPremises.lean) -> interpreted fallback.
            c.os.utime(binary, (src_mtime - 10.0, src_mtime - 10.0))
            self.assertEqual(
                c.resolve_security_premises(root),
                ["lake", "env", "lean", "--run", c.TOOL],
            )

    def test_update_then_justify(self) -> None:
        self.assertEqual(self.run_main({}, "--update-baseline")[0], 0)
        written = json.loads(self.baseline.read_text())
        self.assertEqual(written, {SCHNORR: entry(SCHNORR_PATH, ["hDL"], "")})
        code, _, err = self.run_main(None)
        self.assertEqual(code, 1)
        self.assertIn("without a justification", err)
        written[SCHNORR]["why"] = "#5293 §1: to be removed under #5293"
        self.assertEqual(self.run_main(written)[0], 0)

    def test_json_and_summary_json_separate_compiler_aux_and_stale_entries(self) -> None:
        aux_name = "Cslib.Crypto.Schnorr.step.match_1.congr_eq_1"
        hits, _ = c.parse("\n".join([
            row(aux_name, "CslibFrontier.Crypto.Schnorr", 0, ("h_1", "member", "Cslib.Crypto.X")),
            OUTPUT,
        ]))
        gone = "Cslib.Crypto.Schnorr.fixedHelper"
        base = {
            SCHNORR: entry(SCHNORR_PATH, ["hDL"]),
            HELPER: entry(HELPER_PATH, ["hε"]),
            gone: entry(SCHNORR_PATH, ["hOld"], "already proved"),
        }
        json_path = self.baseline.parent / "premises.json"
        with mock.patch.object(c, "scan", return_value=hits):
            code, out, err = self.run_main(
                base, "--report", "--json", str(json_path), "--summary-json"
            )
        self.assertEqual((code, err), (0, ""))
        summary = json.loads(out)
        self.assertEqual(summary["flagged_theorems"], 3)
        self.assertEqual(summary["user_flagged_theorems"], 2)
        self.assertEqual(summary["compiler_aux_flagged_theorems"], 1)
        self.assertEqual(summary["new_count"], 1)
        self.assertEqual(summary["new_user_count"], 0)
        self.assertEqual(summary["new_compiler_aux_count"], 1)
        self.assertEqual(summary["stale_baseline_count"], 1)
        self.assertEqual(summary["stale_baseline"][0]["name"], gone)
        self.assertFalse(summary["ok"])

        full = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(full["schema_version"], 1)
        by_name = {h["name"]: h for h in full["hits"]}
        self.assertTrue(by_name[aux_name]["compiler_aux"])
        self.assertFalse(by_name[SCHNORR]["compiler_aux"])
        self.assertTrue(by_name[SCHNORR]["baselined"])
        with self.assertRaises(SystemExit) as raised:
            self.run_main(base, "--json", "-", "--summary-json")
        self.assertEqual(raised.exception.code, 2)


# A compiled module for `CompiledFixtureTests`, under `CslibFrontier/Crypto` so that it is scanned.
FIXTURE = """module
public import Init
public section

/-- Stands in for Mathlib's `PMF`: an infrastructure type by name. -/
structure PMF (α : Type) where
  weight : α → Nat

/-- Stands in for Mathlib's `Filter.Eventually`, written `∀ᶠ`. -/
def Filter.Eventually {α : Type} (p : α → Prop) (_f : Nat) : Prop := ∀ a, p a

/-- Stands in for Mathlib's `Function.Embedding`. -/
structure Function.Embedding (α β : Type) where
  toFun : α → β

namespace Cslib.Crypto

/-- Stands in for `Game`: an infrastructure type by name. -/
abbrev Game := Nat → Nat

namespace Fixture

def Negligible (f : Nat → Nat) : Prop := ∀ n, f n = 0

structure Adversary where
  run : Nat → Bool

def Adversary.IsPPT (_A : Adversary) : Prop := True
def IsPPTOn (_f : Nat → List Bool) : Prop := True
def IsPPTOnWithEnc (_enc : Function.Embedding Nat (List Bool)) (_f : Nat → List Bool) : Prop := True

/-- A class of adversaries, for memberships. -/
structure Class where
  admits : Adversary → Prop

instance : Membership Adversary Class := ⟨fun C A => C.admits A⟩

def advantage (_A : Adversary) (n : Nat) : Nat := n
def securityGame (A : Adversary) : Game := advantage A
def reduction (A : Adversary) : Adversary := A
def reductionWith (A : Adversary) (_m : Nat) : Adversary := A
def distinguisher (A : Adversary) : Nat → List Bool := fun n => [A.run n]
def keyLaw (_n : Nat) : Nat := 0
def isValid (_n : Nat) : Bool := true
def simulatorView (_A : Adversary) (_n : Nat) : PMF Bool := ⟨fun _ => 0⟩
def realView (_A : Adversary) (_n : Nat) : PMF Bool := ⟨fun _ => 1⟩
def generatorLaw (_generator : Nat → Nat) (_n : Nat) : PMF Bool := ⟨fun _ => 0⟩
def keyLawOf (_k _n : Nat) : PMF Bool := ⟨fun _ => 0⟩
def idealKeys (_n : Nat) : PMF Bool := ⟨fun _ => 1⟩
def forgeExperiment (_A : Adversary) (n : Nat) : Nat := n
def ComputationallyIndistinguishable (_X _Y : Nat → PMF Bool) : Prop := True

/-- A group description, and one that the library fixes. -/
structure Group where
  order : Nat
def concreteGroup : Group := ⟨5⟩
def encWithGroup (_G : Group) : Function.Embedding Nat (List Bool) := ⟨fun _ => []⟩
/-- Pure encoding bundle: all non-parameter fields are sorts or encodings. -/
structure EncBundle (_G : Group) where
  carrier : Type
  enc : Nat → Function.Embedding Nat (List Bool)
def concreteEncBundle (G : Group) : EncBundle G := ⟨Nat, fun _ => encWithGroup G⟩
def Adversary.IsPPTWithEnc {G : Group} (_E : EncBundle G) (_A : Adversary) : Prop := True
/-- Mixed bundle carrying a computational field: NOT an encoding structure. -/
structure MixedBundle (_G : Group) where
  enc : Function.Embedding Nat (List Bool)
  run : Nat → Bool
def concreteMixedBundle (G : Group) : MixedBundle G := ⟨encWithGroup G, fun _ => false⟩
def Adversary.IsPPTWithMixed {G : Group} (_M : MixedBundle G) (_A : Adversary) : Prop := True
def groupAdvantage (G : Group) (_A : Adversary) (n : Nat) : Nat := G.order + n
/-- A named assumption relative to a group. -/
def GroupHard (G : Group) : Prop := ∀ A : Adversary, Negligible (groupAdvantage G A)

/-- A named assumption about bound adversaries only. -/
def Hard : Prop := ∀ A : Adversary, A.IsPPT → Negligible (advantage A)
/-- A notion applied to its argument. -/
def Secure (A : Adversary) : Prop := Negligible (advantage A)
/-- A premise that hides the constructed object in its own body. -/
def ReductionSecure (A : Adversary) : Prop := Negligible (advantage (reduction A))

theorem negligiblePremise (A : Adversary) (_h : Negligible (advantage (reduction A))) : True :=
  trivial
theorem boundPremise (A : Adversary) (ε : Nat) (_h : advantage (reduction A) 0 ≤ ε) : True :=
  trivial
theorem reversedBoundPremise (A : Adversary) (ε : Nat) (_h : ε ≥ advantage (reduction A) 0) :
    True := trivial
theorem memberPremise (A : Adversary) (C : Class) (_h : reduction A ∈ C) : True := trivial
theorem admissiblePremise (Admissible : Adversary → Prop)
    (_h : ∀ A, Admissible A → Admissible (reduction A)) : True := trivial
theorem efficiencyPremise (A : Adversary) (_h : (reduction A).IsPPT) : True := trivial
theorem encodingBundleReduction (A : Adversary)
    (_h : (reduction A).IsPPTWithEnc (concreteEncBundle concreteGroup)) : True := trivial
theorem encodingArgDistinguisher (A : Adversary)
    (_h : IsPPTOnWithEnc (encWithGroup concreteGroup) (distinguisher A)) : True := trivial
theorem mixedBundlePremise (A : Adversary)
    (_h : A.IsPPTWithMixed (concreteMixedBundle concreteGroup)) : True := trivial
theorem quantifiedPremise
    (_h : ∀ A : Adversary, A.IsPPT → advantage (reduction A) 0 ≤ 1 ∧ True) : True := trivial
theorem functionPremise (A : Adversary)
    (_h : Negligible (fun n => (distinguisher A n).length)) : True := trivial
theorem notionPremise (A : Adversary) (_h : Secure (reduction A)) : True := trivial
theorem existentialConclusion (A : Adversary) :
    ∃ m : Nat, advantage A 0 ≤ advantage (reductionWith A m) 0 := ⟨0, Nat.le_refl _⟩
theorem simulatorPremise (A : Adversary)
    (_h : ComputationallyIndistinguishable (realView A) (simulatorView A)) : True := trivial
theorem arrowPremise (A : Adversary) : Negligible (advantage (reduction A)) → True :=
  fun _ => trivial
/-- Flagged by design: a named assumption at a library object goes in the baseline. -/
theorem instantiatedAssumption (_h : GroupHard concreteGroup) : True := trivial

/-- The reduction is taken from the caller as `D`, with a premise that it realizes the constructed
one. -/
theorem realizationPremise (A D : Adversary) (_hD : D.IsPPT)
    (_h : ∀ n, D.run n = (reduction A).run n) : True := trivial
theorem eventualRealization (A D : Adversary) (_hD : D.IsPPT)
    (_h : Filter.Eventually (fun n => D.run n = (reduction A).run n) 0) : True := trivial
theorem testRealization (A : Adversary) (test : Nat → List Bool) (_htest : IsPPTOn test)
    (_h : ∀ n, distinguisher A n = test n) : True := trivial
theorem memberRealization (A D : Adversary) (C : Class) (_hD : D ∈ C) (_h : D = reduction A) :
    True := trivial
/-- The input adversary is certified too; that does not hide the realization, in either
direction. -/
theorem bothCertifiedRealization (A D : Adversary) (_hA : A.IsPPT) (_hD : D.IsPPT)
    (_h : ∀ n, D.run n = (reduction A).run n) : True := trivial
theorem reversedBothCertifiedRealization (A D : Adversary) (_hA : A.IsPPT) (_hD : D.IsPPT)
    (_h : ∀ n, (reduction A).run n = D.run n) : True := trivial

theorem adversaryPremise (A : Adversary) (_hA : A.IsPPT) (_h : Negligible (advantage A)) :
    True := trivial
theorem encodingBundleAdversary (A : Adversary)
    (_hA : A.IsPPTWithEnc (concreteEncBundle concreteGroup)) : True := trivial
theorem encodingArgBoundFun (f : Nat → List Bool)
    (_hf : IsPPTOnWithEnc (encWithGroup concreteGroup) f) : True := trivial
theorem listMapMemberPremise (xs : List Adversary) (A : Adversary)
    (_h : reduction A ∈ xs.map id) : True := trivial
theorem admissibleAdversary (Admissible : Adversary → Prop) (A : Adversary) (_h : Admissible A) :
    True := trivial
theorem assumptionPremise (_h : Hard) : True := trivial
theorem infrastructurePremise (A : Adversary) (_h : Negligible (securityGame A))
    (_h' : Negligible keyLaw) (_h'' : Negligible (fun n => if isValid n then 0 else 1)) : True :=
  trivial
theorem existentialWitness : ∃ B : Adversary, advantage B 0 ≤ 1 := ⟨⟨fun _ => true⟩, by decide⟩
theorem hiddenPremise (A : Adversary) (_h : ReductionSecure A) : True := trivial
theorem generatorPremise (generator : Nat → Nat)
    (_h : ComputationallyIndistinguishable (generatorLaw generator) idealKeys) : True := trivial
theorem fixedKeyLawPremise (_h : ComputationallyIndistinguishable (keyLawOf 3) idealKeys) : True :=
  trivial
theorem unnamedBoundPremise (A : Adversary) (ε : Nat) (_h : forgeExperiment (reduction A) 0 ≤ ε) :
    True := trivial
/-- An equation between variables, as when a word program certifies a caller's typed program. -/
theorem variableRealization (D E : Adversary) (_hD : D.IsPPT) (_h : ∀ n, D.run n = E.run n) :
    True := trivial
theorem bothCertifiedVariables (A D : Adversary) (_hA : A.IsPPT) (_hD : D.IsPPT)
    (_h : ∀ n, D.run n = A.run n) : True := trivial
/-- No premise certifies `D`. -/
theorem uncertifiedEquation (A D : Adversary) (_h : D = reduction A) : True := trivial
theorem inequalityRealization (A D : Adversary) (_hD : D.IsPPT)
    (_h : ∀ n, forgeExperiment D n ≤ forgeExperiment (reduction A) n) : True := trivial
private theorem privatePremise (A : Adversary) (_h : Negligible (advantage (reduction A))) :
    True := trivial

end Fixture
end Cslib.Crypto
"""


@unittest.skipUnless(shutil.which("lake") and (c.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (CI runs this after the build)")
class CompiledFixtureTests(unittest.TestCase):
    """What `scripts/SecurityPremises.lean` flags in a compiled module."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        source = root / "src/CslibFrontier/Crypto/Fixture.lean"
        olean = root / "build/CslibFrontier/Crypto/Fixture.olean"
        source.parent.mkdir(parents=True)
        olean.parent.mkdir(parents=True)
        source.write_text(FIXTURE)
        subprocess.run(["lake", "env", "lean", f"--root={root / 'src'}", "-o", str(olean),
                        str(source)], cwd=c.ROOT, check=True, capture_output=True)
        cls.build = root / "build"
        out = subprocess.run(c.security_premises_command(c.ROOT, str(cls.build)),
                             cwd=c.ROOT, input="CslibFrontier.Crypto.Fixture\n",
                             capture_output=True, text=True, check=True).stdout
        hits, cls.summary = c.parse(out)
        cls.flagged = {name.removeprefix("Cslib.Crypto.Fixture."): hit.premises
                       for name, hit in hits.items()}

    def kinds(self, name: str, binder: str = "_h") -> tuple[str, ...]:
        return self.flagged[name][binder][0]

    def test_premises_about_constructed_objects_are_flagged(self) -> None:
        self.assertEqual(self.kinds("negligiblePremise"), ("negligible",))
        self.assertEqual(self.kinds("boundPremise"), ("advantage",))
        self.assertEqual(self.kinds("reversedBoundPremise"), ("advantage",))
        self.assertEqual(self.kinds("memberPremise"), ("member",))
        self.assertEqual(self.kinds("admissiblePremise"), ("member",))
        self.assertEqual(self.kinds("efficiencyPremise"), ("efficiency",))
        self.assertEqual(self.kinds("encodingBundleReduction"), ("efficiency",))
        self.assertEqual(self.flagged["encodingBundleReduction"]["_h"][1],
                         ("Cslib.Crypto.Fixture.reduction",))
        self.assertEqual(self.kinds("encodingArgDistinguisher"), ("efficiency",))
        self.assertEqual(self.flagged["encodingArgDistinguisher"]["_h"][1],
                         ("Cslib.Crypto.Fixture.distinguisher",))
        self.assertEqual(self.kinds("mixedBundlePremise"), ("efficiency",))
        self.assertEqual(set(self.flagged["mixedBundlePremise"]["_h"][1]),
                         {"Cslib.Crypto.Fixture.concreteGroup",
                          "Cslib.Crypto.Fixture.concreteMixedBundle"})
        self.assertEqual(self.kinds("quantifiedPremise"), ("advantage",))
        self.assertEqual(self.kinds("functionPremise"), ("negligible",))
        self.assertEqual(self.flagged["functionPremise"]["_h"][1],
                         ("Cslib.Crypto.Fixture.distinguisher",))
        self.assertEqual(self.kinds("notionPremise"), ("unfolded negligible",))
        self.assertEqual(self.kinds("existentialConclusion", c.CONCLUSION), ("exists advantage",))
        self.assertEqual(self.kinds("simulatorPremise"), ("indistinguishable",))
        self.assertEqual(self.flagged["simulatorPremise"]["_h"][1],
                         ("Cslib.Crypto.Fixture.realView", "Cslib.Crypto.Fixture.simulatorView"))
        # A premise written with an arrow is reported by its position.
        self.assertEqual(self.kinds("arrowPremise", "#2"), ("negligible",))

    def test_realizations_are_flagged(self) -> None:
        # A variable with an efficiency or membership premise, and an equation saying that it
        # realizes a constructed object applied to another variable.
        for name in ("realizationPremise", "eventualRealization", "testRealization",
                     "memberRealization", "bothCertifiedRealization",
                     "reversedBothCertifiedRealization"):
            self.assertEqual(self.kinds(name), ("realization",), name)
            self.assertNotIn("_hD", self.flagged[name], name)
        self.assertEqual(self.flagged["realizationPremise"]["_h"][1],
                         ("Cslib.Crypto.Fixture.reduction",))
        self.assertEqual(self.flagged["testRealization"]["_h"][1],
                         ("Cslib.Crypto.Fixture.distinguisher",))

    def test_a_certified_input_adversary_does_not_hide_a_realization(self) -> None:
        # With `_hA : A.IsPPT` beside `_hD : D.IsPPT`, the equation still says that `D` realizes
        # `reduction A`, whichever side `D` is on; only the realizing variable is excluded.
        for name in ("bothCertifiedRealization", "reversedBothCertifiedRealization"):
            self.assertEqual(self.flagged[name],
                             {"_h": (("realization",), ("Cslib.Crypto.Fixture.reduction",))},
                             name)
        # Two certified variables equated, with no constructed constant, are not a realization.
        self.assertNotIn("bothCertifiedVariables", self.flagged)

    def test_named_assumptions_at_library_objects_are_flagged(self) -> None:
        # Allowed by the rule, so such a premise needs a baseline entry with its justification.
        self.assertEqual(self.kinds("instantiatedAssumption"), ("unfolded negligible",))
        self.assertEqual(self.flagged["instantiatedAssumption"]["_h"][1],
                         ("Cslib.Crypto.Fixture.concreteGroup",))

    def test_bound_variables_assumptions_and_infrastructure_are_not(self) -> None:
        for name in ("adversaryPremise", "encodingBundleAdversary", "encodingArgBoundFun",
                     "listMapMemberPremise", "admissibleAdversary", "assumptionPremise",
                     "infrastructurePremise", "existentialWitness", "generatorPremise",
                     "variableRealization", "bothCertifiedVariables", "uncertifiedEquation"):
            self.assertNotIn(name, self.flagged)

    def test_private_theorems_are_not_scanned(self) -> None:
        self.assertFalse([n for n in self.flagged if "privatePremise" in n])

    def test_known_limitations(self) -> None:
        # Review covers these cases (the reader's docstring, "Known gaps").
        # `ReductionSecure A` builds `reduction A` inside its own body; only constructed objects
        # passed as arguments are followed into an unfolded definition.
        self.assertNotIn("hiddenPremise", self.flagged)
        # A distribution applied only to numbers counts as an ideal law.
        self.assertNotIn("fixedKeyLawPremise", self.flagged)
        # A bound without an advantage-named constant is not a security claim.
        self.assertNotIn("unnamedBoundPremise", self.flagged)
        # A realization stated as an inequality rather than an equation.
        self.assertNotIn("inequalityRealization", self.flagged)

    def test_exactly_the_expected_theorems(self) -> None:
        self.assertEqual(len(self.flagged), 22)
        self.assertEqual(self.summary["missing"], [])

    def test_incomplete_split_outputs_fail_closed_across_all_modes(self) -> None:
        # Dropping `.olean.private`, `.olean.server`, or both must fail closed rather than
        # silently reading the exported `.olean` (where theorems appear as axioms) with 0 hits.
        src_dir = self.build / "CslibFrontier/Crypto"
        for drop in ((".private",), (".server",), (".server", ".private")):
            with tempfile.TemporaryDirectory() as inc_dir:
                inc = pathlib.Path(inc_dir)
                dst_dir = inc / "CslibFrontier/Crypto"
                dst_dir.mkdir(parents=True)
                for path in src_dir.glob("Fixture.*"):
                    if not any(path.name.endswith(suffix) for suffix in drop):
                        shutil.copy2(path, dst_dir / path.name)
                for mode_args in ([], ["--assumptions"], ["--reductions"]):
                    with self.subTest(drop=drop, mode=mode_args):
                        proc = subprocess.run(
                            c.security_premises_command(c.ROOT, str(inc), *mode_args),
                            cwd=c.ROOT, input="CslibFrontier.Crypto.Fixture\n",
                            capture_output=True, text=True,
                        )
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn("incomplete split module outputs", proc.stderr)
        # Control: a classic non-`module` `.olean` (no `.server`/`.private`) still succeeds.
        with tempfile.TemporaryDirectory() as classic_dir:
            root = pathlib.Path(classic_dir)
            src = root / "src/CslibFrontier/Crypto/Classic.lean"
            olean = root / "build/CslibFrontier/Crypto/Classic.olean"
            src.parent.mkdir(parents=True)
            olean.parent.mkdir(parents=True)
            src.write_text("namespace Cslib.Crypto\ntheorem ok : True := trivial\nend Cslib.Crypto\n")
            subprocess.run(["lake", "env", "lean", f"--root={root / 'src'}", "-o", str(olean),
                            str(src)], cwd=c.ROOT, check=True, capture_output=True)
            proc = subprocess.run(
                c.security_premises_command(c.ROOT, str(root / "build")),
                cwd=c.ROOT, input="CslibFrontier.Crypto.Classic\n",
                capture_output=True, text=True, check=True,
            )
            _, summary = c.parse(proc.stdout)
            self.assertEqual(summary, {"theorems": 1, "modules": 1, "missing": []})

    def test_precomputed_referrers_handles_private_chains_and_import_scope(self) -> None:
        base_src = """module
public import Init
public section
structure PMF (α : Type) where
  weight : α → Nat
namespace Cslib.Crypto.RefChain
def Negligible (f : Nat → Nat) : Prop := ∀ n, f n = 0
def IsPPT (_p : PMF Bool) : Prop := True
def advantage (_p : PMF Bool) (_n : Nat) : Nat := 0
def step : PMF Bool := ⟨fun _ => 0⟩
def prog : PMF Bool := ⟨fun _ => 0⟩
theorem isPPT_prog : IsPPT prog := by trivial
theorem eval_step : prog = step := by rfl
theorem headline : Negligible (advantage prog) := by intro _; rfl
end Cslib.Crypto.RefChain
"""
        mid_src = """module
public import CslibFrontier.Crypto.RefBase
public section
namespace Cslib.Crypto.RefChain
private def priv1 : PMF Bool := step
private def priv2 : PMF Bool := priv1
theorem midViaPrivate : True := by
  have _ : priv2 = priv2 := rfl
  trivial
def midPublicWrapper : PMF Bool := step
theorem midThroughPublic : midPublicWrapper = midPublicWrapper := rfl
end Cslib.Crypto.RefChain
"""
        top_src = """module
public import CslibFrontier.Crypto.RefMid
public section
namespace Cslib.Crypto.RefChain
theorem topDirect : step = step := rfl
end Cslib.Crypto.RefChain
"""
        side_src = """module
public import Init
public section
namespace Cslib.Crypto.RefChain
theorem sideUnrelated : True := trivial
end Cslib.Crypto.RefChain
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            build = root / "build"
            lean = ["lake", "env", "sh", "-c", 'LEAN_PATH="$0:$LEAN_PATH" exec lean "$@"',
                    str(build)]
            mods = (
                ("CslibFrontier.Crypto.RefBase", base_src),
                ("CslibFrontier.Crypto.RefMid", mid_src),
                ("CslibFrontier.Crypto.RefTop", top_src),
                ("CslibFrontier.Crypto.RefSide", side_src),
            )
            for mod, text in mods:
                src = root / "src" / c.module_path(mod)
                olean = (build / c.module_path(mod)).with_suffix(".olean")
                src.parent.mkdir(parents=True, exist_ok=True)
                olean.parent.mkdir(parents=True, exist_ok=True)
                src.write_text(text)
                subprocess.run([*lean, f"--root={root / 'src'}", "-o", str(olean), str(src)],
                               cwd=c.ROOT, check=True, capture_output=True)
            prefix = "Cslib.Crypto.RefChain."
            via = "\t".join([
                "via", prefix + "step", "CslibFrontier.Crypto.RefBase",
                prefix + "prog", prefix + "isPPT_prog",
                prefix + "eval_step", "CslibFrontier.Crypto.RefBase",
                prefix + "headline", "instance",
                "concrete:" + prefix + "midViaPrivate",
                "reduction:" + prefix + "midPublicWrapper",
                "concrete:" + prefix + "topDirect",
            ])
            stdin = "\n".join([*(m for m, _ in mods), via]) + "\n"
            proc = subprocess.run(
                c.security_premises_command(c.ROOT, str(build), "--reductions"),
                cwd=c.ROOT, input=stdin, capture_output=True, text=True, check=True,
            )
            verdicts = [json.loads(line) for line in proc.stdout.splitlines() if '"v"' in line]
            self.assertEqual(len(verdicts), 1)
            v = verdicts[0]
            self.assertEqual(v["p"], [])
            self.assertEqual(set(v["refs"]), {
                prefix + "midViaPrivate",
                prefix + "midPublicWrapper",
                prefix + "topDirect",
            })
            self.assertEqual(v["defs"], [{
                "n": prefix + "midPublicWrapper",
                "m": "CslibFrontier.Crypto.RefMid",
            }])


class CommittedFilesTests(unittest.TestCase):
    """These run on every event, merge groups included, so they check only the baseline file
    itself. Whether its entries match the library (a moved or deleted module, say) is for the
    advisory reports to show."""

    def test_baseline_is_canonical_and_justified(self) -> None:
        baseline = c.load_baseline(c.BASELINE)
        self.assertEqual(c.BASELINE.read_text(encoding="utf-8"), c.baseline_text(baseline))
        for name, value in baseline.items():
            self.assertTrue(value["why"].strip(), name)
            self.assertTrue(value["premises"], name)


if __name__ == "__main__":
    unittest.main()
