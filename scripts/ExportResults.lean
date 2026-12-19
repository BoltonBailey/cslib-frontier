/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

-- upstream: local-only (result registry export tooling)
import CslibFrontierResults.Registry

/-!
# Export records stored by the compiled canonical Lean registry

Prints the combined `CslibFrontierResults` inventory as single-line JSON (schema version 1),
including resolved theorem and corollary names, originality flags, explicit review provenance,
and declaring registry file/line positions.

Because `CslibFrontierResults` is built from a Lake `.submodules` glob without a checked-in
aggregator barrel, this exporter discovers every `.lean` module under `CslibFrontierResults/`
relative to the workspace root (or `--src-dir DIR`) via `Lean.forEachModuleInDir` (matching
`Lake.Glob.submodules`) in deterministic sorted order and imports their compiled `.olean`
outputs directly.
-/

open Lean CslibFrontierResults

private def discoverLeanModules (resultsDir : System.FilePath) : IO (Array Name) := do
  unless ← resultsDir.isDir do
    return #[]
  let modsRef ← IO.mkRef (#[] : Array Name)
  let root := `CslibFrontierResults
  Lean.forEachModuleInDir resultsDir fun mod =>
    modsRef.modify (·.push (root ++ mod))
  return (← modsRef.get).qsort Name.lt

private def parseArgs (args : List String) : IO (Bool × System.FilePath) := do
  let rec go (pretty : Bool) (srcDir : System.FilePath) : List String → IO (Bool × System.FilePath)
    | [] => pure (pretty, srcDir)
    | "--pretty" :: rest => go true srcDir rest
    | "--src-dir" :: dir :: rest => go pretty dir rest
    | ["--src-dir"] => throw <| IO.userError "missing directory after --src-dir"
    | arg :: _ => throw <| IO.userError s!"unknown argument: {arg}"
  go false "." args

unsafe def main (args : List String) : IO Unit := do
  let (pretty, srcDir) ← parseArgs args
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let resultsDir := srcDir / "CslibFrontierResults"
  let mods ← discoverLeanModules resultsDir
  if mods.isEmpty then
    throw <| IO.userError s!"no Lean modules found under {resultsDir}"
  let imports := mods.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (loadExts := true)
  let records := entries.getState env
  let payload := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("results", Json.arr (records.map Entry.json))]
  IO.println (if pretty then payload.pretty else payload.compress)
