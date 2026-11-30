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
-/

open Lean CslibFrontierResults

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `CslibFrontierResults }] {} (loadExts := true)
  let records := entries.getState env
  let payload := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("results", Json.arr (records.map Entry.json))]
  IO.println (if args.contains "--pretty" then payload.pretty else payload.compress)
