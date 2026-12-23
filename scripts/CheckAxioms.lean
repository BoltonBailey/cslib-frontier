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

Traversal collects all cross-module duplicate declarations across every loaded module via
`Lean.ImportedConsts.collectDuplicates` (with a `data.constNames`/`data.constants` fallback when
`constTrie?` is absent), seeds each in-root declaration directly from its module's `data.constants`
entry, and expands every duplicate `ConstantInfo` on transitive lookups (preventing in-root,
out-of-root, and cyclic private-`import` `subsumesInfo` shadowing). Transitive dependencies are
walked via `kenv.find?` across all 8 `ConstantInfo` cases with `env.setExporting false` and a
shared `CleanCache` memoizing every closed clean subgraph, visiting each constant in the
environment at most once per mode (`O(V + E)` time without `loadExts`). Traversal also follows
bidirectional `._unsafe_rec` links (`f` <-> `f._unsafe_rec`, including chains) on both `.defnInfo`
and `.opaqueInfo`, mutual inductive siblings (`v.all`), and typed `getModuleEntries` on
`Lean.Compiler.implementedByAttr`, `Lean.regularInitAttr`, `Lean.builtinInitAttr`, and
`Lean.Compiler.CSimp.ext`.

The audit trusts compiled Lean artifacts; it is not an independent kernel checker. Allowing
`Classical.choice` does not establish computability. Examples and commands that leave no stored
declaration are outside its scope, as are the test modules themselves. Unpersisted `local csimp`
(`attribute [local csimp]` / `@[local csimp]` entries are not persisted into `.olean.private`),
`@[extern]` and `@[export]` bindings (both in-root and external), unreferenced external `@[init]`
and `@[builtin_init]` hooks (named or anonymous `initialize` hooks never referenced from the
audited root), compiler-hook extensions `@[cpass]` (`Lean.Compiler.LCNF.passManagerExt`) and
`Lean.Compiler.LCNF.Simp.ConstantFold.folderExt`, and `noncomputable partial def` (which Lean
marks noncomputable rather than compiling via `._unsafe_rec`) remain outside this audit's scope.
-/

namespace CslibFrontierScripts.CheckAxioms

open Lean

/-- Memoized closed clean subgraphs for strict (kernel / in-root) and external-`@[implemented_by]`
reachability. A constant `c` enters `strict` only when every loaded `ConstantInfo` for `c` (all
entries in `dupInfos[c]` if duplicated, or `kenv.find? c` otherwise) and its transitive closure
verified clean in strict mode; any constant proven clean in `strict` is also clean in `extImpl`. -/
private structure CleanCache where
  strict : NameHashSet := {}
  extImpl : NameHashSet := {}

/-- Runtime redirect edges extracted via typed `getModuleEntries` without enabling `loadExts`. -/
private structure RuntimeDeps where
  /-- Redirects audited under the strict axiom set (even if reached through an external
  `@[implemented_by]` body): in-root `@[implemented_by]`, non-anonymous `@[init fn]` and
  `@[builtin_init fn]` hooks, and `@[csimp]` theorem/replacement targets. -/
  strict : Std.HashMap Name (List Name) := {}
  /-- External `@[implemented_by]` redirects declared outside `rootName`, whose `unsafe` runtime
  overrides (e.g. `Init`/`Std`/`Mathlib` `unsafeCast` implementations) may legitimately use
  `lcProof`, while still rejecting `sorryAx`, compiler-eval axioms, and custom axioms. -/
  extImpl : Std.HashMap Name (List Name) := {}

/-- Worklists and visited sets for a single declaration's transitive axiom reachability search. -/
private structure ReachState where
  strictQueue : Array Name := #[]
  strictSeen : NameHashSet := {}
  extImplQueue : Array Name := #[]
  extImplSeen : NameHashSet := {}

/-- Enqueue `c` for strict checking unless already proven clean or queued in `strictSeen`. -/
@[inline] private def pushStrict (cache : @& CleanCache) (c : Name) (st : ReachState) :
    ReachState :=
  if cache.strict.contains c || st.strictSeen.contains c then
    st
  else
    { st with strictQueue := st.strictQueue.push c, strictSeen := st.strictSeen.insert c }

/-- Enqueue `c` for external-`@[implemented_by]` checking unless already proven clean or queued. -/
@[inline] private def pushExtImpl (cache : @& CleanCache) (c : Name) (st : ReachState) :
    ReachState :=
  if cache.strict.contains c || cache.extImpl.contains c ||
      st.strictSeen.contains c || st.extImplSeen.contains c then
    st
  else
    { st with extImplQueue := st.extImplQueue.push c, extImplSeen := st.extImplSeen.insert c }

/-- Enqueue `c` in either strict or external-`@[implemented_by]` mode. -/
@[inline] private def pushConst (cache : @& CleanCache) (inExtImpl : Bool) (c : Name)
    (st : ReachState) : ReachState :=
  if inExtImpl then pushExtImpl cache c st else pushStrict cache c st

/-- Enqueue every constant occurring in `e` that still needs checking. -/
@[inline] private def pushExpr (cache : @& CleanCache) (inExtImpl : Bool) (e : Expr)
    (st : ReachState) : ReachState := Id.run do
  let mut st := st
  for c in e.getUsedConstants do
    st := pushConst cache inExtImpl c st
  return st

/-- Collect all constant names declared in more than one loaded module along with every
`ConstantInfo` for each duplicate name, across both in-root and external modules. Uses
`Lean.ImportedConsts.collectDuplicates` over `data.constTrie?` when available, falling back to
scanning `data.constNames`/`data.constants` otherwise. -/
private def collectDupInfos (env : Environment) :
    Std.HashMap Name (Array ConstantInfo) := Id.run do
  let moduleData := env.header.moduleData
  let mut trees : Array (Nat × ConstTrie ConstantInfo) := .mkEmpty moduleData.size
  let mut allHaveTries := true
  for h : modIdx in *...moduleData.size do
    match moduleData[modIdx].constTrie? with
    | some t => trees := trees.push (modIdx, t)
    | none =>
      allHaveTries := false
      break
  if allHaveTries then
    let dups := Lean.ImportedConsts.collectDuplicates trees #[]
    let mut dupInfos : Std.HashMap Name (Array ConstantInfo) := .emptyWithCapacity dups.size
    for dup in dups do
      dupInfos := dupInfos.insert dup.name (dup.entries.map (·.1))
    return dupInfos
  let mut first : Std.HashMap Name ConstantInfo := {}
  let mut dupInfos : Std.HashMap Name (Array ConstantInfo) := {}
  for data in moduleData do
    if hEq : data.constNames.size = data.constants.size then
      let mut i : Nat := 0
      while h : i < data.constNames.size do
        let name := data.constNames[i]
        let cinfo := data.constants[i]'(hEq ▸ h)
        i := i + 1
        if let some infos := dupInfos[name]? then
          dupInfos := dupInfos.insert name (infos.push cinfo)
        else if let some prev := first[name]? then
          dupInfos := dupInfos.insert name #[prev, cinfo]
        else
          first := first.insert name cinfo
    else
      for cinfo in data.constants do
        let name := cinfo.name
        if let some infos := dupInfos[name]? then
          dupInfos := dupInfos.insert name (infos.push cinfo)
        else if let some prev := first[name]? then
          dupInfos := dupInfos.insert name #[prev, cinfo]
        else
          first := first.insert name cinfo
  return dupInfos

/-- Collect `(declName, target)` runtime redirect edges from typed `getModuleEntries` on
`Lean.Compiler.implementedByAttr`, `Lean.regularInitAttr`, `Lean.builtinInitAttr`, and
`Lean.Compiler.CSimp.ext` across all loaded modules without enabling `loadExts`. -/
private def collectRuntimeDeps (env : Environment) (rootName : Name) : RuntimeDeps := Id.run do
  let mut strict : Std.HashMap Name (List Name) := {}
  let mut extImpl : Std.HashMap Name (List Name) := {}
  let addEdge (m : Std.HashMap Name (List Name)) (src dst : Name) :
      Std.HashMap Name (List Name) :=
    match m[src]? with
    | none => m.insert src [dst]
    | some dsts => if dsts.contains dst then m else m.insert src (dst :: dsts)
  let moduleNames := env.header.moduleNames
  for h : modIdx in *...moduleNames.size do
    unless modIdx < env.header.moduleData.size do
      continue
    let inRoot := rootName.isPrefixOf moduleNames[modIdx]
    for (declName, implName) in Lean.Compiler.implementedByAttr.ext.getModuleEntries env modIdx do
      if inRoot then
        strict := addEdge strict declName implName
      else
        extImpl := addEdge extImpl declName implName
    for (declName, initFn) in Lean.regularInitAttr.ext.getModuleEntries env modIdx do
      if !initFn.isAnonymous then
        strict := addEdge strict declName initFn
    for (declName, initFn) in Lean.builtinInitAttr.ext.getModuleEntries env modIdx do
      if !initFn.isAnonymous then
        strict := addEdge strict declName initFn
    for entry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env modIdx do
      let e := match entry with
        | .global e => e
        | .scoped _ e => e
      strict := addEdge strict e.fromDeclName e.thmName
      strict := addEdge strict e.fromDeclName e.toDeclName
  return { strict, extImpl }

/-- Expand one `ConstantInfo` into `st` and `disallowed`, covering all 8 `ConstantInfo` cases,
bidirectional `._unsafe_rec` links on `.defnInfo` and `.opaqueInfo`, mutual inductive siblings
(`v.all`), and runtime redirects. -/
@[inline] private def expandConstInfo (kenv : @& Kernel.Environment)
    (runtimeDeps : @& RuntimeDeps) (allowedStrict allowedExtImpl : @& List Name)
    (cache : @& CleanCache) (inExtImpl : Bool) (c : Name) (ci : ConstantInfo)
    (st : ReachState) (disallowed : NameSet) : ReachState × NameSet := Id.run do
  let mut st := st
  let mut disallowed := disallowed
  if let some deps := runtimeDeps.strict[c]? then
    for dep in deps do
      st := pushStrict cache dep st
  if let some deps := runtimeDeps.extImpl[c]? then
    for dep in deps do
      st := pushExtImpl cache dep st
  match ci with
  | .axiomInfo v =>
    let allowed := if inExtImpl then allowedExtImpl else allowedStrict
    if !allowed.contains c then
      disallowed := disallowed.insert c
    st := pushExpr cache inExtImpl v.type st
  | .defnInfo v =>
    st := pushExpr cache inExtImpl v.value (pushExpr cache inExtImpl v.type st)
    let unsafeRec := Lean.Compiler.mkUnsafeRecName c
    if (kenv.find? unsafeRec).isSome then
      st := pushConst cache inExtImpl unsafeRec st
    if let some safeName := Lean.Compiler.isUnsafeRecName? c then
      if (kenv.find? safeName).isSome then
        st := pushConst cache inExtImpl safeName st
  | .thmInfo v =>
    st := pushExpr cache inExtImpl v.value (pushExpr cache inExtImpl v.type st)
  | .opaqueInfo v =>
    st := pushExpr cache inExtImpl v.value (pushExpr cache inExtImpl v.type st)
    let unsafeRec := Lean.Compiler.mkUnsafeRecName c
    if (kenv.find? unsafeRec).isSome then
      st := pushConst cache inExtImpl unsafeRec st
    if let some safeName := Lean.Compiler.isUnsafeRecName? c then
      if (kenv.find? safeName).isSome then
        st := pushConst cache inExtImpl safeName st
  | .quotInfo _ => pure ()
  | .ctorInfo v =>
    st := pushExpr cache inExtImpl v.type st
  | .recInfo v =>
    st := v.rules.foldl (fun st r => pushExpr cache inExtImpl r.rhs st)
      (pushExpr cache inExtImpl v.type st)
  | .inductInfo v =>
    st := pushExpr cache inExtImpl v.type st
    st := v.ctors.foldl (fun st ctor => pushConst cache inExtImpl ctor st) st
    st := v.all.foldl (fun st ind => if ind == c then st else pushConst cache inExtImpl ind st) st
  return (st, disallowed)

/-- Drain both the strict and external-`@[implemented_by]` worklists until both are empty,
expanding every loaded `ConstantInfo` for cross-module duplicates and failing closed on any
missing constant. -/
private def drainReachQueues (kenv : @& Kernel.Environment)
    (dupInfos : @& Std.HashMap Name (Array ConstantInfo))
    (runtimeDeps : @& RuntimeDeps) (allowedStrict allowedExtImpl : @& List Name)
    (cache : @& CleanCache) (st : ReachState) (disallowed : NameSet) :
    ReachState × NameSet := Id.run do
  let mut st := st
  let mut disallowed := disallowed
  let mut strictIdx : Nat := 0
  let mut extIdx : Nat := 0
  while strictIdx < st.strictQueue.size || extIdx < st.extImplQueue.size do
    while h : strictIdx < st.strictQueue.size do
      let c := st.strictQueue[strictIdx]
      strictIdx := strictIdx + 1
      match kenv.find? c with
      | some ci =>
        match dupInfos[c]? with
        | some infos =>
          for dci in infos do
            (st, disallowed) :=
              expandConstInfo kenv runtimeDeps allowedStrict allowedExtImpl cache false c dci st
                disallowed
        | none =>
          (st, disallowed) :=
            expandConstInfo kenv runtimeDeps allowedStrict allowedExtImpl cache false c ci st
              disallowed
      | none =>
        disallowed := disallowed.insert (`missingConstant ++ c)
    while h : extIdx < st.extImplQueue.size do
      let c := st.extImplQueue[extIdx]
      extIdx := extIdx + 1
      if st.strictSeen.contains c then
        continue
      match kenv.find? c with
      | some ci =>
        match dupInfos[c]? with
        | some infos =>
          for dci in infos do
            (st, disallowed) :=
              expandConstInfo kenv runtimeDeps allowedStrict allowedExtImpl cache true c dci st
                disallowed
        | none =>
          (st, disallowed) :=
            expandConstInfo kenv runtimeDeps allowedStrict allowedExtImpl cache true c ci st
              disallowed
      | none =>
        disallowed := disallowed.insert (`missingConstant ++ c)
  return (st, disallowed)

/-- Record newly verified clean constants into `cache`. -/
@[inline] private def commitClean (cache : CleanCache) (st : ReachState) : CleanCache := Id.run do
  let mut strict := cache.strict
  for u in st.strictQueue do
    strict := strict.insert u
  let mut extImpl := cache.extImpl
  for u in st.extImplQueue do
    if !strict.contains u then
      extImpl := extImpl.insert u
  return { strict, extImpl }

/-- Check that every axiom transitively reachable from a module's own `(rootName, rootInfo)`
belongs to `allowedStrict` (with `lcProof` permitted only inside external `@[implemented_by]`
implementations).

Non-duplicate declarations short-circuit on and commit to `cache.strict`; cross-module duplicates
seed directly from `rootInfo` without short-circuiting or adding `rootName` to `cache.strict`
unless `drainReachQueues` expands every entry in `dupInfos[rootName]`. -/
private def checkConstInfoAxioms (kenv : @& Kernel.Environment)
    (dupInfos : @& Std.HashMap Name (Array ConstantInfo))
    (runtimeDeps : @& RuntimeDeps) (allowedStrict allowedExtImpl : @& List Name)
    (cache : CleanCache) (rootName : Name) (rootInfo : ConstantInfo) :
    CleanCache × Array Name := Id.run do
  let isDup := dupInfos.contains rootName
  if !isDup && cache.strict.contains rootName then
    return (cache, #[])
  let st0 : ReachState :=
    if isDup then {}
    else { strictSeen := ({} : NameHashSet).insert rootName }
  let (st, disallowed) :=
    expandConstInfo kenv runtimeDeps allowedStrict allowedExtImpl cache false rootName rootInfo
      st0 {}
  let (st, disallowed) :=
    drainReachQueues kenv dupInfos runtimeDeps allowedStrict allowedExtImpl cache st disallowed
  if disallowed.isEmpty then
    let cache := commitClean cache st
    let cache := if isDup then cache else { cache with strict := cache.strict.insert rootName }
    return (cache, #[])
  else
    return (cache, disallowed.toArray.qsort Name.lt)

/-- Check that every axiom transitively reachable from `root` in `kenv` belongs to the allowed
set. -/
private def checkDeclarationAxioms (kenv : @& Kernel.Environment)
    (dupInfos : @& Std.HashMap Name (Array ConstantInfo))
    (runtimeDeps : @& RuntimeDeps) (allowedStrict allowedExtImpl : @& List Name)
    (cache : CleanCache) (root : Name) : CleanCache × Array Name := Id.run do
  if cache.strict.contains root then
    return (cache, #[])
  let st : ReachState := {
    strictQueue := #[root]
    strictSeen := ({} : NameHashSet).insert root
  }
  let (st, disallowed) :=
    drainReachQueues kenv dupInfos runtimeDeps allowedStrict allowedExtImpl cache st {}
  if disallowed.isEmpty then
    return (commitClean cache st, #[])
  else
    return (cache, disallowed.toArray.qsort Name.lt)

/-- Discover all Lean module names under `<rootDir>/` matching `Lake.Glob.submodules`. -/
private def discoverLeanModules (rootName : Name) (rootDir : System.FilePath) : IO (Array Name) := do
  unless ← rootDir.isDir do
    return #[]
  let modsRef ← IO.mkRef (#[] : Array Name)
  Lean.forEachModuleInDir rootDir fun mod =>
    modsRef.modify (·.push (rootName ++ mod))
  return (← modsRef.get).qsort Name.lt

/-- Parsed CLI options for `check_axioms`. -/
private structure Config where
  srcDir : System.FilePath := "."
  rootName : Name := `CslibFrontier
  modules : Array Name := #[]
  modulesFiles : Array System.FilePath := #[]
  explicitMode : Bool := false

/-- Parse `--src-dir DIR`, `--root-name NAME`, and incremental `--module`/`--modules`/`--modules-file` flags. -/
private def parseArgs (args : List String) : IO Config := do
  let mut cfg : Config := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--src-dir" :: dir :: tail =>
      cfg := { cfg with srcDir := dir }
      rest := tail
    | ["--src-dir"] => throw <| IO.userError "missing directory after --src-dir"
    | "--root-name" :: name :: tail =>
      let root := name.toName
      if root.isAnonymous then
        throw <| IO.userError "invalid empty module name after --root-name"
      cfg := { cfg with rootName := root }
      rest := tail
    | ["--root-name"] => throw <| IO.userError "missing module name after --root-name"
    | "--module" :: name :: tail =>
      cfg := { cfg with modules := cfg.modules.push name.toName, explicitMode := true }
      rest := tail
    | ["--module"] => throw <| IO.userError "missing module name after --module"
    | "--modules" :: tail =>
      let mut mods : Array Name := #[]
      let mut cur := tail
      while !cur.isEmpty do
        match cur with
        | arg :: more =>
          if arg.startsWith "--" then
            break
          mods := mods.push arg.toName
          cur := more
        | [] => break
      if mods.isEmpty then
        throw <| IO.userError "missing module name(s) after --modules"
      cfg := { cfg with modules := cfg.modules ++ mods, explicitMode := true }
      rest := cur
    | "--modules-file" :: path :: tail =>
      cfg := { cfg with modulesFiles := cfg.modulesFiles.push path, explicitMode := true }
      rest := tail
    | ["--modules-file"] => throw <| IO.userError "missing file path after --modules-file"
    | arg :: _ => throw <| IO.userError s!"unknown argument: {arg}"
    | [] => break
  return cfg

/-- Load, validate, and deterministically sort explicitly requested modules. -/
private def loadExplicitModules (cfg : Config) : IO (Array Name) := do
  let mut seen : NameHashSet := {}
  let addMod (seen : NameHashSet) (raw : String) : IO NameHashSet := do
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      return seen
    let mod := trimmed.toName
    if mod.isAnonymous then
      throw <| IO.userError s!"axiom audit: invalid module name {repr trimmed}"
    unless cfg.rootName.isPrefixOf mod do
      throw <| IO.userError s!"axiom audit: module {mod} is outside {cfg.rootName}"
    return seen.insert mod
  for mod in cfg.modules do
    if mod.isAnonymous then
      throw <| IO.userError "axiom audit: empty module name"
    unless cfg.rootName.isPrefixOf mod do
      throw <| IO.userError s!"axiom audit: module {mod} is outside {cfg.rootName}"
    seen := seen.insert mod
  for path in cfg.modulesFiles do
    let content ← IO.FS.readFile path
    for line in content.splitOn "\n" do
      seen ← addMod seen line
  let mods := seen.toArray.qsort Name.lt
  if mods.isEmpty then
    throw <| IO.userError "axiom audit: no modules specified"
  return mods

/-- Audit every declaration in `env` belonging to modules under `rootName`. -/
private def auditEnvironment (env : Environment) (rootName : Name) (expectedModules : Nat)
    (requiredModules : Option (Array Name) := none) : IO UInt32 := do
  let env := env.setExporting false
  let kenv := env.toKernelEnv
  let dupInfos := collectDupInfos env
  let runtimeDeps := collectRuntimeDeps env rootName
  let allowedStrict : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let allowedExtImpl : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``lcProof]
  let mut moduleCount := 0
  let mut declarationCount := 0
  let mut auditedModules : NameHashSet := {}
  let mut cache : CleanCache := {}
  let mut failures : Array String := #[]
  let moduleNames := env.header.moduleNames
  let moduleData := env.header.moduleData
  for hMod : modIdx in *...moduleNames.size do
    let moduleName := moduleNames[modIdx]
    if rootName.isPrefixOf moduleName then
      moduleCount := moduleCount + 1
      auditedModules := auditedModules.insert moduleName
      if hData : modIdx < moduleData.size then
        let data := moduleData[modIdx]
        if hEq : data.constNames.size = data.constants.size then
          let mut i : Nat := 0
          while h : i < data.constNames.size do
            let name := data.constNames[i]
            let cinfo := data.constants[i]'(hEq ▸ h)
            i := i + 1
            declarationCount := declarationCount + 1
            unless cinfo.name == name do
              failures := failures.push s!"axiom audit: mismatched declaration entry {name} ({cinfo.name}) in {moduleName}"
              continue
            unless (kenv.find? name).isSome do
              failures := failures.push s!"axiom audit: declaration {name} from {moduleName} is unavailable"
              continue
            let (cache', disallowed) :=
              checkConstInfoAxioms kenv dupInfos runtimeDeps allowedStrict allowedExtImpl cache name
                cinfo
            cache := cache'
            unless disallowed.isEmpty do
              failures := failures.push s!"axiom audit: {name} from {moduleName} depends on {disallowed}"
          let initAttrs : Array (String × Array (Name × Name)) := #[
            ("init", Lean.regularInitAttr.ext.getModuleEntries env modIdx),
            ("builtin_init", Lean.builtinInitAttr.ext.getModuleEntries env modIdx)
          ]
          for (attrLabel, initEntries) in initAttrs do
            for (initDecl, initFn) in initEntries do
              let target := if initFn.isAnonymous then initDecl else initFn
              unless data.constNames.contains initDecl do
                unless (kenv.find? target).isSome do
                  failures := failures.push s!"axiom audit: {attrLabel} target {target} (for {initDecl}) from {moduleName} is unavailable"
                  continue
                let (cache', disallowed) :=
                  checkDeclarationAxioms kenv dupInfos runtimeDeps allowedStrict allowedExtImpl
                    cache target
                cache := cache'
                unless disallowed.isEmpty do
                  failures := failures.push s!"axiom audit: {initDecl} [{attrLabel} {target}] from {moduleName} depends on {disallowed}"
          for entry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env modIdx do
            let e := match entry with
              | .global e => e
              | .scoped _ e => e
            unless data.constNames.contains e.thmName do
              unless (kenv.find? e.thmName).isSome do
                failures := failures.push s!"axiom audit: csimp theorem {e.thmName} (for {e.fromDeclName}) from {moduleName} is unavailable"
                continue
              let (cache', disallowed) :=
                checkDeclarationAxioms kenv dupInfos runtimeDeps allowedStrict allowedExtImpl
                  cache e.thmName
              cache := cache'
              unless disallowed.isEmpty do
                failures := failures.push s!"axiom audit: {e.fromDeclName} [csimp {e.thmName}] from {moduleName} depends on {disallowed}"
              unless (kenv.find? e.toDeclName).isSome do
                failures := failures.push s!"axiom audit: csimp target {e.toDeclName} (for {e.fromDeclName}) from {moduleName} is unavailable"
                continue
              let (cache', disallowed) :=
                checkDeclarationAxioms kenv dupInfos runtimeDeps allowedStrict allowedExtImpl
                  cache e.toDeclName
              cache := cache'
              unless disallowed.isEmpty do
                failures := failures.push s!"axiom audit: {e.fromDeclName} [csimp -> {e.toDeclName}] from {moduleName} depends on {disallowed}"
        else
          failures := failures.push s!"axiom audit: malformed declaration table for {moduleName}"
          continue
      else
        failures := failures.push s!"axiom audit: missing module data for {moduleName}"
        continue
  match requiredModules with
  | none =>
    if moduleCount != expectedModules then
      IO.eprintln s!"error: axiom audit: expected {expectedModules} {rootName} module(s), audited {moduleCount}"
      return 1
    if moduleCount == 0 || declarationCount == 0 then
      IO.eprintln s!"error: axiom audit: no {rootName} declarations found"
      return 1
  | some req =>
    for m in req do
      unless auditedModules.contains m do
        IO.eprintln s!"error: axiom audit: requested module {m} was not loaded"
        return 1
    if moduleCount == 0 then
      IO.eprintln s!"error: axiom audit: no {rootName} modules loaded"
      return 1
  if !failures.isEmpty then
    for msg in failures do
      IO.eprintln s!"error: {msg}"
    return 1
  match requiredModules with
  | none =>
    IO.println s!"Axiom audit passed: {declarationCount} declarations across {moduleCount} {rootName} modules."
  | some req =>
    IO.println s!"Axiom audit passed (incremental, {req.size} requested): {declarationCount} declarations across {moduleCount} {rootName} modules."
  return 0

end CslibFrontierScripts.CheckAxioms

/-- Entrypoint for `lake exe check_axioms`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← CslibFrontierScripts.CheckAxioms.parseArgs args
  let searchPath ← Lean.addSearchPathFromEnv (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.searchPathRef.set searchPath
  let (mods, requiredModules) ←
    if cfg.explicitMode then
      let mods ← CslibFrontierScripts.CheckAxioms.loadExplicitModules cfg
      pure (mods, some mods)
    else
      let libDir := cfg.rootName.components.foldl (fun p c => p / c.toString) cfg.srcDir
      let mods ← CslibFrontierScripts.CheckAxioms.discoverLeanModules cfg.rootName libDir
      if mods.isEmpty then
        IO.eprintln s!"error: axiom audit: no Lean modules found under {libDir}"
        return 1
      pure (mods, none)
  let imports := mods.map fun m => ({ module := m } : Lean.Import)
  Lean.withImportModules imports {} (trustLevel := 1024) fun env =>
    CslibFrontierScripts.CheckAxioms.auditEnvironment env cfg.rootName mods.size requiredModules
