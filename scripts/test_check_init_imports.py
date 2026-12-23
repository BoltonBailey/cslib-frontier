#!/usr/bin/env python3
"""Check public-import reachability against fixtures and the previous closure algorithm."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CLOSURE = ROOT / ".lake/packages/importGraph/ImportGraph/Graph/TransitiveClosure.lean"

FIXTURE = r'''
import Lean
import ImportGraph.Graph.TransitiveClosure
import CheckInitImports

/-! Regression tests for the required public-import path to `Cslib.Init`. -/

open Lean

private def pub (name : Name) : Import := { module := name, isExported := true }
private def priv (name : Name) : Import := { module := name, isExported := false }
private def ordered (names : List Name) : List Name := (NameSet.ofList names).toList

-- Direct, transitive and diamond paths work even when dependencies come later in the input.
#guard missingInitImports #[
  (`CslibFrontier.Top, #[pub `CslibFrontier.Left, pub `CslibFrontier.Right]),
  (`CslibFrontier.Right, #[pub `CslibFrontier.Base]),
  (`CslibFrontier.Left, #[pub `CslibFrontier.Base]),
  (`CslibFrontier.Base, #[pub `Cslib.Init])] == []

-- A private edge anywhere in a path breaks it; one public alternative is sufficient.
#guard missingInitImports #[
  (`CslibFrontier.Private, #[priv `Cslib.Init]),
  (`CslibFrontier.Blocked, #[pub `CslibFrontier.Private]),
  (`CslibFrontier.Mixed, #[priv `CslibFrontier.Private, pub `Cslib.Init]),
  (`CslibFrontier, #[priv `CslibFrontier.Private]),
  (`Dependency.Bad, #[])] == ordered [`CslibFrontier.Blocked, `CslibFrontier.Private]

-- Exceptions exempt only the named module, not its importers. Publicly referenced leaves count.
#guard missingInitImports #[
  (`CslibFrontier.Child, #[pub `CslibFrontier.Exception]),
  (`CslibFrontier.Exception, #[]),
  (`CslibFrontier.Ref, #[pub `CslibFrontier.Missing])]
    [`CslibFrontier.Exception] ==
  ordered [`CslibFrontier.Child, `CslibFrontier.Missing, `CslibFrontier.Ref]

-- Cycles are harmless to the traversal; only a cycle with a public exit to Init is accepted.
#guard missingInitImports #[
  (`CslibFrontier.GoodA, #[pub `CslibFrontier.GoodB]),
  (`CslibFrontier.GoodB, #[pub `CslibFrontier.GoodA, pub `Cslib.Init]),
  (`CslibFrontier.BadA, #[pub `CslibFrontier.BadB]),
  (`CslibFrontier.BadB, #[pub `CslibFrontier.BadA])] ==
  ordered [`CslibFrontier.BadA, `CslibFrontier.BadB]

#guard missingInitImports #[] == []

-- Compare with the previous algorithm on every four-vertex DAG whose six possible edges are
-- absent, private or public. Reverse the module order too; no topological-order assumption is used.
private def oldMissing (modules : Array (Name × Array Import)) : List Name :=
  let graph := modules.foldl (init := ({} : NameMap (Array Name))) fun graph (name, imports) =>
    graph.insert name (imports.filter (·.isExported) |>.map (·.module))
  (graph.transitiveClosure.filter fun name imports =>
    name.getRoot == `CslibFrontier && name != `CslibFrontier &&
      !imports.contains `Cslib.Init).keys

private def dag (code : Nat) : Array (Name × Array Import) := Id.run do
  let names := #[`Cslib.Init, `CslibFrontier.A, `CslibFrontier.B, `CslibFrontier.C]
  let mut remaining := code
  let mut modules := #[]
  for i in [:names.size] do
    let mut imports := #[]
    for j in [:i] do
      match remaining % 3 with
      | 1 => imports := imports.push (priv names[j]!)
      | 2 => imports := imports.push (pub names[j]!)
      | _ => pure ()
      remaining := remaining / 3
    modules := modules.push (names[i]!, imports)
  return modules

#guard (List.range (3 ^ 6)).all fun code =>
  let modules := dag code
  missingInitImports modules == oldMissing modules &&
    missingInitImports modules.reverse == oldMissing modules
'''


@unittest.skipUnless(shutil.which("lean"), "needs Lean")
class PublicImportTests(unittest.TestCase):
    def test_public_paths_exceptions_and_small_graph_equivalence(self):
        self.assertTrue(CLOSURE.is_file(), "Missing pinned import-graph reference source")
        with tempfile.TemporaryDirectory() as temporary:
            build = Path(temporary)
            closure = build / "ImportGraph/Graph/TransitiveClosure.olean"
            closure.parent.mkdir(parents=True)
            fixture = build / "Fixture.lean"
            fixture.write_text(FIXTURE)
            env = {**os.environ, "LEAN_PATH": str(build)}
            # Compile only the checker and the tiny, pinned reference implementation. No Lake
            # build, shared outputs or library compilation is needed for these graph fixtures.
            commands = [
                ["lean", "-DwarningAsError=true", f"--root={ROOT / 'scripts'}",
                 "-o", str(build / "CheckInitImports.olean"),
                 "scripts/CheckInitImports.lean"],
                ["lean", "-DwarningAsError=true", f"--root={CLOSURE.parents[2]}",
                 "-o", str(closure), str(CLOSURE)],
                ["lean", "-DwarningAsError=true", str(fixture)],
            ]
            for command in commands:
                result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                        capture_output=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_exit_code_does_not_wrap_at_256_missing_modules(self):
        with tempfile.TemporaryDirectory() as temporary:
            build = Path(temporary)
            env = {**os.environ, "LEAN_PATH": str(build)}
            compiled = subprocess.run(
                ["lean", "-DwarningAsError=true", f"--root={ROOT / 'scripts'}",
                 "-o", str(build / "CheckInitImports.olean"),
                 "scripts/CheckInitImports.lean"],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=60,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            for count, expected_code in ((0, 0), (1, 1), (256, 1), (512, 1)):
                with self.subTest(missing_count=count):
                    driver_path = build / f"ExitDriver_{count}.lean"
                    driver_path.write_text(f"""import Lean
import CheckInitImports

open Lean

#eval show IO Unit from do
  let mut modules : Array (Name × Array Import) := #[(`Cslib.Init, #[])]
  for i in [:{count}] do
    modules := modules.push (Name.mkSimple "CslibFrontier" |>.str s!"M{{i}}", #[])
  let (out, code) ← IO.FS.withIsolatedStreams (checkModules modules)
  let expected : UInt32 := {expected_code}
  unless code == expected do
    throw <| IO.userError s!"expected exit code {{expected}}, got {{code}}"
  let msg := "error: the following modules do not publicly import `Cslib.Init`:"
  if expected == 0 then
    unless out.isEmpty do
      throw <| IO.userError s!"expected no stderr output, got: {{out}}"
  else
    unless (out.splitOn msg).length > 1 do
      throw <| IO.userError s!"missing error diagnostic in output: {{out}}"
  IO.Process.exit code.toUInt8
""")
                    result = subprocess.run(
                        ["lean", str(driver_path)],
                        cwd=ROOT, env=env, text=True, capture_output=True, timeout=60,
                    )
                    self.assertEqual(result.returncode, expected_code,
                                     result.stdout + result.stderr)

    def test_main_end_to_end_exit_code_and_stderr(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            src = root / "src"
            build = root / "build"
            for rel, body in (
                ("Cslib/Init.lean", "module\n"),
                ("CslibFrontier/Good.lean", "module\npublic import Cslib.Init\n"),
            ):
                p = src / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body)
            env = {**os.environ, "LEAN_PATH": str(build)}

            def compile_mod(rel: str) -> None:
                olean = (build / rel).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                res = subprocess.run(
                    ["lean", f"--root={src}", "-o", str(olean), str(src / rel)],
                    cwd=ROOT, env=env, text=True, capture_output=True, timeout=60,
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            for rel in ("Cslib/Init.lean", "CslibFrontier/Good.lean"):
                compile_mod(rel)

            ok = subprocess.run(
                ["lean", "--run", "scripts/CheckInitImports.lean", "--src-dir", str(src)],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=60,
            )
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertEqual(ok.stderr, "")

            (src / "CslibFrontier/Bad.lean").write_text("module\n")
            compile_mod("CslibFrontier/Bad.lean")
            bad = subprocess.run(
                ["lean", "--run", "scripts/CheckInitImports.lean", "--src-dir", str(src)],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=60,
            )
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            self.assertIn(
                "error: the following modules do not publicly import `Cslib.Init`: "
                "[CslibFrontier.Bad]",
                bad.stderr,
            )


if __name__ == "__main__":
    unittest.main()
