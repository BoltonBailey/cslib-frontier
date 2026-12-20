/-
Copyright (c) 2025 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Chris Henson, Samuel Schlesinger
-/

module

public import Lean.Setup
import Lean

/-!
# Check Init Imports

This script checks that all `CslibFrontier` modules (transitively) publicly import `Cslib.Init`,
exactly as cslib's own `CheckInitImports` requires of `Cslib` modules. Every module here is an
upstream candidate, so it must satisfy cslib's invariant already.
-/

public section

open Lean

/-- Modules with technical constraints preventing a `Cslib.Init` import. -/
def exceptions : List Name := []

/-- Find modules without a public-import path to `Cslib.Init`.

Walk backwards from the one required module instead of constructing the transitive closure
for every module. The visited set also makes the traversal independent of input order.
-/
def missingInitImports (modules : Array (Name × Array Import))
    (except : List Name := exceptions) : List Name := Id.run do
  let mut importers : NameMap (Array Name) := {}
  let mut names : NameSet := {}
  for (name, imports) in modules do
    names := names.insert name
    for imp in imports do
      if imp.isExported then
        names := names.insert imp.module
        importers := importers.insert imp.module <|
          ((importers.find? imp.module).getD #[]).push name
  let mut visited : NameSet := {}
  let mut pending := #[`Cslib.Init]
  while let some name := pending.back? do
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      pending := pending ++ (importers.find? name).getD #[]
  return names.toList.filter fun name =>
    name.getRoot == `CslibFrontier && name != `CslibFrontier &&
      !visited.contains name && !except.contains name

/-- Report any modules missing a public-import path to `Cslib.Init` and return a POSIX-safe exit
code (`0` when all modules pass, `1` when any fail, avoiding 8-bit exit-code wraparound when the
count is a multiple of 256). -/
def checkModules (modules : Array (Name × Array Import))
    (except : List Name := exceptions) : IO UInt32 := do
  let diff := missingInitImports modules except
  unless diff.isEmpty do
    IO.eprintln s!"error: the following modules do not publicly import `Cslib.Init`: {diff}"
  return if diff.isEmpty then 0 else 1

/-- Discover all Lean module names under `<libDir>/` matching `Lake.Glob.submodules`. -/
def discoverFrontierModules (libDir : System.FilePath) : IO (Array Name) := do
  unless ← libDir.isDir do
    return #[]
  let modsRef ← IO.mkRef (#[] : Array Name)
  let root := `CslibFrontier
  Lean.forEachModuleInDir libDir fun mod =>
    modsRef.modify (·.push (root ++ mod))
  return (← modsRef.get).qsort Name.lt

/-- Parse optional `--src-dir DIR` CLI arguments. -/
private def parseArgs (args : List String) : IO System.FilePath := do
  let rec go (srcDir : System.FilePath) : List String → IO System.FilePath
    | [] => pure srcDir
    | "--src-dir" :: dir :: rest => go dir rest
    | ["--src-dir"] => throw <| IO.userError "missing directory after --src-dir"
    | arg :: _ => throw <| IO.userError s!"unknown argument: {arg}"
  go "." args

unsafe def main (args : List String) : IO UInt32 := do
  let srcDir ← parseArgs args
  let searchPath ← addSearchPathFromEnv (← getBuiltinSearchPath (← findSysroot))
  searchPathRef.set searchPath
  let libDir := srcDir / "CslibFrontier"
  let mods ← discoverFrontierModules libDir
  if mods.isEmpty then
    IO.eprintln s!"error: no Lean modules found under {libDir}"
    return 1
  let imports := mods.map fun m => ({ module := m } : Import)
  withImportModules imports {} (trustLevel := 1024) fun env => do
    let modules := env.header.moduleNames.zip env.header.moduleData
      |>.map fun (name, data) => (name, data.imports)
    checkModules modules
