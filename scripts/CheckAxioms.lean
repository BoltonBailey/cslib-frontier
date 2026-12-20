/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (whole-library axiom audit executable)
import Lean

/-!
# Whole-library axiom audit (`check_axioms`)

Audits every declaration stored in compiled `CslibFrontier` modules, including private and
generated declarations and extensions in other namespaces. Transitive axiom dependencies must
be among `propext`, `Classical.choice`, and `Quot.sound`.

Because `CslibFrontier` is built from a Lake `.submodules` glob (`roots = []`,
`globs = ["CslibFrontier.+"]`) without a checked-in root barrel, this executable discovers every
`.lean` module under `CslibFrontier/` relative to the workspace root (or `--src-dir DIR`) via
`Lean.forEachModuleInDir` (matching `Lake.Glob.submodules` and `scripts/ExportResults.lean`) in
deterministic sorted order and loads their compiled `.olean` outputs directly.

Traversal walks `kenv.find?` directly across all 8 `ConstantInfo` cases with `env.setExporting
false` and a single shared `verifiedClean : NameHashSet` memoizing every closed clean subgraph,
visiting each constant in the environment at most once (`O(V + E)` time without `loadExts`).

The audit trusts compiled Lean artifacts; it is not an independent kernel checker. Allowing
`Classical.choice` does not establish computability. Examples and commands that leave no stored
declaration are outside its scope, as are the test modules themselves.
-/

namespace CslibFrontierScripts.CheckAxioms

open Lean

/-- Worklist and visited set for a single declaration's transitive axiom reachability search. -/
private structure ReachState where
  queue : Array Name
  inQueue : NameHashSet

/-- Enqueue `c` unless it is already proven clean or queued in the active search. -/
@[inline] private def pushConst (verifiedClean : @& NameHashSet) (c : Name) (st : ReachState) :
    ReachState :=
  if verifiedClean.contains c || st.inQueue.contains c then
    st
  else
    { queue := st.queue.push c, inQueue := st.inQueue.insert c }

/-- Enqueue every constant occurring in `e` that still needs checking. -/
@[inline] private def pushExpr (verifiedClean : @& NameHashSet) (e : Expr) (st : ReachState) :
    ReachState := Id.run do
  let mut st := st
  for c in e.getUsedConstants do
    st := pushConst verifiedClean c st
  return st

/-- Check that every axiom transitively reachable from `root` in `kenv` belongs to `allowed`.

Walks both public and private declarations directly in `kenv` (matching all 8 `ConstantInfo`
cases of `Lean.CollectAxioms.collect`) and memoizes every closed clean subgraph in `verifiedClean`,
so every constant in the imported environment is visited at most once (`O(V + E)` total). -/
private def checkDeclarationAxioms (kenv : @& Kernel.Environment) (allowed : @& List Name)
    (verifiedClean : NameHashSet) (root : Name) : NameHashSet × Array Name := Id.run do
  if verifiedClean.contains root then
    return (verifiedClean, #[])
  let mut st : ReachState := { queue := #[root], inQueue := ({} : NameHashSet).insert root }
  let mut disallowed : NameSet := {}
  let mut idx : Nat := 0
  while h : idx < st.queue.size do
    let c := st.queue[idx]
    idx := idx + 1
    match kenv.find? c with
    | some (.axiomInfo v) =>
      if !allowed.contains c then
        disallowed := disallowed.insert c
      st := pushExpr verifiedClean v.type st
    | some (.defnInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.thmInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.opaqueInfo v) =>
      st := pushExpr verifiedClean v.value (pushExpr verifiedClean v.type st)
    | some (.quotInfo _) => pure ()
    | some (.ctorInfo v) =>
      st := pushExpr verifiedClean v.type st
    | some (.recInfo v) =>
      st := pushExpr verifiedClean v.type st
    | some (.inductInfo v) =>
      st := v.ctors.foldl (fun st ctor => pushConst verifiedClean ctor st)
        (pushExpr verifiedClean v.type st)
    | none => pure ()
  if disallowed.isEmpty then
    let mut verifiedClean := verifiedClean
    for u in st.queue do
      verifiedClean := verifiedClean.insert u
    return (verifiedClean, #[])
  else
    return (verifiedClean, disallowed.toArray.qsort Name.lt)

/-- Discover all Lean module names under `<rootDir>/` matching `Lake.Glob.submodules`. -/
private def discoverLeanModules (rootName : Name) (rootDir : System.FilePath) : IO (Array Name) := do
  unless ← rootDir.isDir do
    return #[]
  let modsRef ← IO.mkRef (#[] : Array Name)
  Lean.forEachModuleInDir rootDir fun mod =>
    modsRef.modify (·.push (rootName ++ mod))
  return (← modsRef.get).qsort Name.lt

/-- Parse `--src-dir DIR` and optional `--root-name NAME` CLI flags. -/
private def parseArgs (args : List String) : IO (System.FilePath × Name) := do
  let rec go (srcDir : System.FilePath) (rootName : Name) : List String → IO (System.FilePath × Name)
    | [] => pure (srcDir, rootName)
    | "--src-dir" :: dir :: rest => go dir rootName rest
    | ["--src-dir"] => throw <| IO.userError "missing directory after --src-dir"
    | "--root-name" :: name :: rest => go srcDir name.toName rest
    | ["--root-name"] => throw <| IO.userError "missing module name after --root-name"
    | arg :: _ => throw <| IO.userError s!"unknown argument: {arg}"
  go "." `CslibFrontier args

/-- Audit every declaration in `env` belonging to modules under `rootName`. -/
private def auditEnvironment (env : Environment) (rootName : Name) (expectedModules : Nat) :
    IO UInt32 := do
  let env := env.setExporting false
  let kenv := env.toKernelEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut moduleCount := 0
  let mut declarationCount := 0
  let mut verifiedClean : NameHashSet := {}
  let mut failures : Array String := #[]
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if rootName.isPrefixOf moduleName then
      moduleCount := moduleCount + 1
      unless data.constNames.size == data.constants.size do
        failures := failures.push s!"axiom audit: malformed declaration table for {moduleName}"
        continue
      for name in data.constNames do
        declarationCount := declarationCount + 1
        unless (kenv.find? name).isSome do
          failures := failures.push s!"axiom audit: declaration {name} from {moduleName} is unavailable"
          continue
        let (clean', disallowed) := checkDeclarationAxioms kenv allowed verifiedClean name
        verifiedClean := clean'
        unless disallowed.isEmpty do
          failures := failures.push s!"axiom audit: {name} from {moduleName} depends on {disallowed}"
  if moduleCount != expectedModules then
    IO.eprintln s!"error: axiom audit: expected {expectedModules} {rootName} module(s), audited {moduleCount}"
    return 1
  if moduleCount == 0 || declarationCount == 0 then
    IO.eprintln s!"error: axiom audit: no {rootName} declarations found"
    return 1
  if !failures.isEmpty then
    for msg in failures do
      IO.eprintln s!"error: {msg}"
    return 1
  IO.println s!"Axiom audit passed: {declarationCount} declarations across {moduleCount} {rootName} modules."
  return 0

end CslibFrontierScripts.CheckAxioms

/-- Entrypoint for `lake exe check_axioms`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let (srcDir, rootName) ← CslibFrontierScripts.CheckAxioms.parseArgs args
  let searchPath ← Lean.addSearchPathFromEnv (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.searchPathRef.set searchPath
  let libDir := rootName.components.foldl (fun p c => p / c.toString) srcDir
  let mods ← CslibFrontierScripts.CheckAxioms.discoverLeanModules rootName libDir
  if mods.isEmpty then
    IO.eprintln s!"error: axiom audit: no Lean modules found under {libDir}"
    return 1
  let imports := mods.map fun m => ({ module := m } : Lean.Import)
  Lean.withImportModules imports {} (trustLevel := 1024) fun env =>
    CslibFrontierScripts.CheckAxioms.auditEnvironment env rootName mods.size
