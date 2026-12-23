/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public meta import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public meta import CslibFrontier.Tactic.PolyTime.CertificateRules
public meta import CslibFrontier.Tactic.CertificatePreparation

/-!
# Plain-boundary filtering, caching, and local-call helpers for `polytime`

Isolates the plain-calculus boundary shared by `polytime`, `ppt`, and `realize_ppt`:
classifying and caching rules that mention internal tidy-calculus predicates, filtering
`fun_prop` tables and Aesop rule sets so plain search never starts raw tidy search, folding
certified non-upstream program definitions during search, memoizing local-call applicability
checks, and collecting backend failure hints.

## Main definitions

* `Cslib.Tactic.PolyTime.Internal.withProgramInputAndBody` / `withProgramBody`: inspect a program's
  input binders and top-level body without eager full-term beta reduction.
* `Cslib.Tactic.PolyTime.Internal.patchUniqueRuleTac`: replace the `RuleTac` of one uniquely
  matched rule in an `Aesop.Index`.
* `Cslib.Tactic.PolyTime.Internal.applyLocalCertificates`: local-hypothesis Aesop rule excluding
  rules with raw tidy premises.
* `Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo` / `withPlainRuleCache`: cache global
  raw-premise classifications and apply the plain boundary to certificate and builtin tables.
* `Cslib.Tactic.PolyTime.Internal.certifiedProgramConstants`: collect certified non-upstream
  program constants to keep folded during search.
* `Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundaryCore` / `funPropWithPlainBoundary`:
  bounded `fun_prop` backend under the plain raw-premise boundary with optional cache reuse.
* `Cslib.Tactic.PolyTime.Internal.isUncertifiedProjOfCondOrCtor`: detect unreduced projections of
  conditionals or constructors that should simplify before `fun_prop`.
* `Cslib.Tactic.PolyTime.Internal.withFailureHint` / `withFunPropFastPath`: failure-hint isolation
  and pre-Aesop compositional fast path.
-/

public meta section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM Lean Meta Elab Tactic

/-- Reuse the shared efficiency-statement parser for plain `ComputableInPolyTime` goals. -/
def Internal.parsePolyTimeStatement? (target : Expr) :
    Option Cslib.Tactic.EfficiencyStatement := do
  let stmt ← Cslib.Tactic.parseEfficiencyStatement? target
  guard (stmt.predicate == ``ComputableInPolyTime)
  return stmt

/-- Composition metadata for applying supplied local `ComputableInPolyTime` certificates. -/
def Internal.polytimeCallSpec : Cslib.Tactic.KnownCallSpec := {
  predicate := ``ComputableInPolyTime
  compositionRule := `Turing.MultiTapeTM.ComputableInPolyTime.comp
  argumentBinder := `g
  certificateBinder := `hf
}

/-- Select the certificate family before searching, keeping plain goals in the plain calculus. -/
def Internal.polytimePredicate (target : Expr) : MetaM Name := do
  let target := (← instantiateMVars target).consumeMData
  if target.isAppOf ``ComputableInPolyTime then return ``ComputableInPolyTime
  throwError "expected a polynomial-time goal"

/-- Inspect a program's input binder(s) and top-level body without traversing the whole term with
`Core.betaReduce` when the program is already a non-redex lambda. -/
def Internal.withProgramInputAndBody {α : Type} (program : Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  match program.consumeMData with
  | .lam n d b bi =>
    withLocalDecl n bi d fun x => do
      let body := (b.instantiate1 x).consumeMData
      if body.isHeadBetaTarget then
        k #[x] (← Core.betaReduce body).consumeMData
      else
        k #[x] body
  | _ =>
    let program ← Core.betaReduce (← etaExpand program)
    lambdaTelescope program fun xs body => k xs body.consumeMData

/-- Inspect a program's top-level body under its single input lambda. -/
def Internal.withProgramBody {α : Type} (program : Expr) (k : Expr → MetaM α) : MetaM α :=
  Internal.withProgramInputAndBody program fun _ => k

/-- Whether a constant name is in the raw family: its component after `Turing.MultiTapeTM` starts
with `ComputableTidily` or `ComputesTidily`. -/
private def isRawFamilyName : Name → Bool
  | .str (.str (.str (.str .anonymous "Turing") "MultiTapeTM") "Internal") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str (.str (.str .anonymous "Turing") "MultiTapeTM") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str parent _ | .num parent _ => isRawFamilyName parent
  | .anonymous => false

/-- Whether a module name belongs to an upstream library root that never declares
`Turing.MultiTapeTM` raw-family constants, allowing `rawImportClosure` to skip scanning its
exported symbol list and `certifiedProgramConstants` to leave upstream definitions unfoldable. -/
private def isUpstreamModule : Name → Bool
  | .str .anonymous s =>
    s == "Init" || s == "Std" || s == "Lean" || s == "Mathlib" || s == "Batteries" ||
      s == "Aesop" || s == "Qq" || s == "ProofWidgets" || s == "ImportGraph" ||
      s == "Plausible" || s == "LeanSearchClient" || s == "Cli"
  | .str parent _ | .num parent _ => isUpstreamModule parent
  | .anonymous => false

/-- For each imported module, whether its import closure declares a raw-family constant. -/
private def rawImportClosure (header : EnvironmentHeader) : Std.HashMap Name Bool := Id.run do
  -- Imports are dependency-first. A theorem in a module with no raw-family declaration in
  -- its import closure cannot hide one behind an alias: aliases cannot refer to later modules.
  let mut rawModules : Std.HashMap Name Bool := {}
  for i in [:header.moduleNames.size] do
    let moduleName := header.moduleNames[i]!
    let data := header.moduleData[i]!
    let importsRaw := data.imports.any fun imported => rawModules.getD imported.module true
    let isRaw := importsRaw ||
      (!isUpstreamModule moduleName && data.constNames.any isRawFamilyName)
    rawModules := rawModules.insert moduleName isRaw
  return rawModules

/-- `rawImportClosure` of the imports, which are fixed for the whole file. Importing only creates
the thunk: the first tactic invocation scans the imported constants, and every later one,
including proofs elaborated in parallel, reuses the result. The extension stores no entries. -/
initialize rawImportClosureExt :
    PersistentEnvExtension Empty Empty (Thunk (Std.HashMap Name Bool)) ←
  registerPersistentEnvExtension {
    mkInitial := pure (.pure {})
    addImportedFn := fun _ => do
      let header := (← read).env.header
      return .mk fun _ => rawImportClosure header
    addEntryFn := fun rawModules _ => rawModules
    exportEntriesFn := fun _ => #[] }

/-- Whether the module declaring `name` may reference raw-family constants (always `true` for
current-module declarations or unknown module metadata). -/
private def mayUseRaw (env : Environment) (rawModules : Std.HashMap Name Bool)
    (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => rawModules.getD env.header.moduleNames[i.toNat]! true
  | none => true

/-- Whether `type` contains any unassigned metavariable, local `let` variable, or reducible
constant from the current module or a raw-importing module that `whnfR` could unfold to a
raw-family predicate. -/
private def mayHideRawAlias (type : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  if (type.find? fun e => match e with
      | .mvar _ => true
      | .fvar fid => match lctx.find? fid with
        | some decl => decl.isLet
        | none => false
      | _ => false).isSome then
    return true
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let candidates := type.foldConsts ({} : Std.HashSet Name) fun n acc =>
    if mayUseRaw env rawModules n then acc.insert n else acc
  for n in candidates do
    if ← isReducible n then return true
  return false

/-- Inspect proposition aliases with the same reducible transparency used by `fun_prop`.
`Meta.transform` maintains binder context, including dependent and quantified premises; data and
proof implementations are not unfolded merely to classify a transition's proposition. -/
private def rawTransitionPremise (type : Expr) : MetaM Bool := do
  if (type.find? fun e => match e with
      | .const n _ => isRawFamilyName n
      | _ => false).isSome then
    return true
  unless ← mayHideRawAlias type do return false
  let inspect : StateRefT Bool MetaM Unit := do
    discard <| Meta.transform type (pre := fun e => do
      if ← get then return .done e
      let reduced ← if ← isProp e then whnfR e else pure e
      if let .const name _ := reduced.getAppFn then
        if isRawFamilyName name then
          set true
          return .done reduced
      return .continue (some reduced))
  return (← inspect.run false).2

/-- Classifications of imported declarations, shared by every invocation in a file. -/
structure ImportedRuleCache where
  /-- Cached `hasRawPremise` answers keyed by theorem name. -/
  premises : Std.HashMap Name Bool := {}
  /-- Cached `isRawProperty` answers keyed by predicate name. -/
  properties : Std.HashMap Name Bool := {}

open Mathlib.Meta.FunProp in
/-- Snapshot of environment declaration and `fun_prop` extension metadata used to detect
mid-tactic changes that invalidate cached filtered `fun_prop` tables. `funPropDeclsExt` entry
counts are omitted because `Mathlib.Meta.FunProp.addFunPropDecl` always uses global `addEntry`
(bumping `declsNewEntries`) and `DiscrTree`'s `PersistentHashMap` has no `O(1)` size. -/
structure PlainFunPropKey where
  /-- Whether the environment is in export mode. -/
  isExporting : Bool
  /-- Constant generation counter of the environment. -/
  constGen : Nat
  /-- Number of new entries in `morTheoremsExt`. -/
  morNewEntries : Nat
  /-- Scope stack depth of `morTheoremsExt`. -/
  morStackDepth : Nat
  /-- Active scope count on top of `morTheoremsExt`. -/
  morActiveScopes : Nat
  /-- Number of discrimination tries in `morTheoremsExt`. -/
  morTriesSize : Nat
  /-- Total value and pending entry count in `morTheoremsExt`. -/
  morEntryCount : Nat
  /-- Number of new entries in `funPropDeclsExt`. -/
  declsNewEntries : Nat
  /-- Scope stack depth of `funPropDeclsExt`. -/
  declsStackDepth : Nat
  /-- Active scope count on top of `funPropDeclsExt`. -/
  declsActiveScopes : Nat
  deriving BEq

open Mathlib.Meta.FunProp in
/-- Per-invocation cached filtered `fun_prop` tables for plain search. -/
structure CachedPlainFunProp where
  /-- Environment snapshot key for which these filtered tables are valid. -/
  key : PlainFunPropKey
  /-- Filtered morphism theorems excluding rules with raw tidy premises. -/
  morTheorems : GeneralTheorems
  /-- Filtered `funPropDeclsExt` state when at least one raw property was removed; `none` when
  the active `funPropDeclsExt` state already contains no raw properties. -/
  funPropDecls? : Option FunPropDecls

/-- Per-invocation plain-boundary classification and table cache state. -/
structure PlainRuleCache where
  /-- The file's shared classifications of imported declarations, when this invocation may use
  them; see `importedRuleCacheExt`. -/
  shared : Option (IO.Ref ImportedRuleCache) := none
  /-- Lazy per-invocation classifications for current-module declarations (and imported rules
  when `shared` is `none`). -/
  localRules : Option (IO.Ref ImportedRuleCache) := none
  /-- Per-invocation cache of filtered `fun_prop` tables, populated lazily on first
  `funPropWithPlainBoundary` call and reused across constructor leaves and Aesop search nodes. -/
  funPropTables : Option (IO.Ref (Option CachedPlainFunProp)) := none
  /-- Per-invocation memo of `hasKnownCall` answers for mvar-free `(goal, target, candidateTypes)`
  so complementary safe and unsafe decomposition rules do not repeat the same local-call probe. -/
  localCalls : Option (IO.Ref (Std.HashMap (MVarId × Expr × Array Expr) Bool)) := none
  /-- Whether `certifiedProgramConstants` should fold certified non-upstream program definitions
  during this attempt; enabled only by callers that pair folding with a completeness retry. -/
  guardCertifiedPrograms : Bool := false
  /-- Set to `true` whenever `certifiedProgramConstants` folds at least one program definition,
  so `evalPolytime` retries without program folding only when the guard actually took effect. -/
  blockedAnyProgram : Option (IO.Ref Bool) := none

/-- Empty per-invocation classification state. -/
instance : Inhabited PlainRuleCache := ⟨{}⟩

/-- Per-invocation environment extension holding the active `PlainRuleCache`, if any. -/
initialize rawPremiseCache : EnvExtension (Option PlainRuleCache) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Test whether any local routine certificate applies to the current goal, reusing the
per-invocation `PlainRuleCache.localCalls` memo when the goal and matching local certificates
contain no unassigned metavariables. -/
def Internal.hasLocalCall (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let mut candidateTypes : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let declType := decl.type.consumeMData
    if declType.isAppOf ``ComputableInPolyTime then
      candidateTypes := candidateTypes.push (← instantiateMVars declType)
  if candidateTypes.isEmpty then return false
  let env ← getEnv
  if !target.hasExprMVar && candidateTypes.all (!·.hasExprMVar) then
    if let some cacheRef := (rawPremiseCache.getState env).bind (·.localCalls) then
      let key := (goal, target, candidateTypes)
      if let some cached := (← cacheRef.get).get? key then
        return cached
      let result ← Cslib.Tactic.hasKnownCall Internal.polytimeCallSpec goal
      cacheRef.modify (·.insert key result)
      return result
  Cslib.Tactic.hasKnownCall Internal.polytimeCallSpec goal

/-- Commit to decomposition only when no local certificate supplies an alternative. The matcher
restores the caller's state and leaves argument preparation open, so this tests applicability
without choosing an intermediate encoding. -/
def Internal.withoutLocalCall (tactic : TacticM Unit) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  discard <| Internal.polytimePredicate (← goal.getType)
  if ← Internal.hasLocalCall goal then
    throwError "a local certificate is an alternative to decomposition"
  tactic

/-- Retain decomposition as an alternative when a local certificate competes with it. -/
def Internal.withLocalCall (tactic : TacticM Unit) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  discard <| Internal.polytimePredicate (← goal.getType)
  unless ← Internal.hasLocalCall goal do throwError "no competing local certificate"
  tactic

/-- Classifications of imported declarations, filled on first use and shared by every later
invocation in the file, including proofs elaborated in parallel. Each entry is a function of the
declaration's type and of imported constants' definitions and reducibility, which are fixed for
the file except for the reducibility changes checked by `importedClassificationsStable`. Parallel
proofs may classify the same declaration concurrently; they compute and insert the same value, so
the race is benign and the cache contents are deterministic. The extension stores no entries. -/
private initialize importedRuleCacheExt :
    PersistentEnvExtension Empty Empty (Option (IO.Ref ImportedRuleCache)) ←
  registerPersistentEnvExtension {
    mkInitial := pure none
    addImportedFn := fun _ => some <$> IO.mkRef {}
    addEntryFn := fun cache _ => cache
    exportEntriesFn := fun _ => #[] }

/-- Whether the current module's reducibility changes leave every classification of an imported
declaration unchanged. Classification unfolds only `@[reducible]` constants, and otherwise only
looks for a universe in the type of a term, which unfolding a `Prop`-valued constant never
produces. A module cannot change the reducible status of an imported constant without
`allowUnsafeReducibility`; a change to that status, or to a constant that is not `Prop`-valued,
makes the invocation classify imported declarations itself. -/
private def importedClassificationsStable : MetaM Bool := do
  let env ← getEnv
  let state := reducibilityExtraExt.getState env
  state.map₂.foldlM (init := true) fun stable name status => do
    unless stable do return false
    -- A current-module constant cannot occur in an imported declaration.
    let some i := env.getModuleIdxFor? name | return true
    let imported := state.map₁.get? name |>.getD <|
      match (reducibilityCoreExt.getModuleEntries env i).binSearch (name, .semireducible)
          (fun a b => Name.quickLt a.1 b.1) with
      | some (_, status) => status
      | none => .semireducible
    if status == .reducible || imported == .reducible then return false
    let some info := env.find? name | return false
    forallTelescopeReducing info.type fun _ body => return body.isProp

/-- Classify a declaration, reusing the invocation's `localRules` cache and, for an imported
declaration, the file's shared classifications. A declaration from a module whose import closure
declares no raw-family constant needs no inspection. -/
private def classifyRule (name : Name)
    (lookup : ImportedRuleCache → Std.HashMap Name Bool)
    (record : ImportedRuleCache → Bool → ImportedRuleCache) (classify : MetaM Bool) :
    MetaM Bool := do
  let env ← getEnv
  let some state := rawPremiseCache.getState env | classify
  let modIdx? := env.getModuleIdxFor? name
  let cache? := match state.shared, modIdx? with
    | some cache, some _ => some cache
    | _, _ => state.localRules
  let some cache := cache? | classify
  if let some result := (lookup (← cache.get)).get? name then return result
  let rawModules := (rawImportClosureExt.getState env).get
  let result ← if mayUseRaw env rawModules name then classify else pure false
  cache.modify (record · result)
  return result

/-- Inspect premises under their data parameters; a complete certificate has no raw premise. -/
def typeHasRawPremise (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ =>
    xs.anyM fun x => do
      let premise ← inferType x
      if ← isProp premise then rawTransitionPremise premise else pure false

/-- Inspect a registered rule's hypotheses, including reducible proposition aliases. -/
private def hasRawPremise (name : Name) : MetaM Bool := do
  let some info := (← getEnv).find? name | return true
  classifyRule name (·.premises)
    (fun cache result => { cache with premises := cache.premises.insert name result })
    (typeHasRawPremise info.type)

/-- Recognize raw properties themselves, including full-arity reducible aliases. -/
private def isRawProperty (name : Name) : MetaM Bool := do
  let some info := (← getEnv).find? name | return true
  classifyRule name (·.properties)
    (fun cache result => { cache with properties := cache.properties.insert name result })
    (forallTelescope info.type fun xs _ => do
      rawTransitionPremise (mkAppN (← mkConstWithLevelParams name) xs))

open Mathlib.Meta.FunProp in
/-- Remove raw function properties from `decls`, returning `none` when no property is raw so
callers can skip modifying `funPropDeclsExt`. Ordinary theorem descriptors remain: raw premises can
use complete local evidence through the discharger, while missing property metadata prevents
recursive raw function-property proof search. -/
def plainFunPropDecls? (decls : FunPropDecls) : MetaM (Option FunPropDecls) := do
  let rawProperties ← decls.decls.foldValuesM
    (init := ({} : Std.HashSet Name)) fun names decl => do
      return if ← isRawProperty decl.funPropName then names.insert decl.funPropName else names
  if rawProperties.isEmpty then return none
  -- Local implications are enumerated independently of the theorem tables. Their raw premises
  -- may use supplied assumptions, but cannot initiate raw function-property proof search.
  return some { decls with decls := decls.decls.fold (init := {}) fun tree _ decl =>
    if rawProperties.contains decl.funPropName then tree
    else tree.insertKeyValue decl.path decl }

open Mathlib.Meta.FunProp in
/-- Retain ordinary general rules while excluding raw construction premises.
Both evaluated entries and lazy entries must be removed from this per-search tree. -/
def plainGeneralTheorems (thms : GeneralTheorems) : MetaM GeneralTheorems := do
  let mut seen : Std.HashSet Name := {}
  let mut blocked : Std.HashSet Name := {}
  for node in thms.theorems.tries do
    for rule in node.values do
      if !seen.contains rule.thmName then
        seen := seen.insert rule.thmName
        if ← hasRawPremise rule.thmName then blocked := blocked.insert rule.thmName
    for (_, rule) in node.pending do
      if !seen.contains rule.thmName then
        seen := seen.insert rule.thmName
        if ← hasRawPremise rule.thmName then blocked := blocked.insert rule.thmName
  if blocked.isEmpty then return thms
  return { thms with theorems := { thms.theorems with
    tries := thms.theorems.tries.map fun node =>
      { node with
        values := node.values.filter fun rule => !blocked.contains rule.thmName
        pending := node.pending.filter fun entry => !blocked.contains entry.2.thmName } } }

open Mathlib.Meta.FunProp in
/-- Capture declaration and `fun_prop` extension metadata for `PlainRuleCache.funPropTables`. -/
def plainFunPropKey (env : Environment) : PlainFunPropKey :=
  let morExt := morTheoremsExt.ext.getState env
  let (mor, morActiveScopes) := match morExt.stateStack with
    | top :: _ => (top.state, top.activeScopes.size)
    | [] => ({}, 0)
  let morEntryCount := mor.theorems.tries.foldl (init := 0) fun acc node =>
    acc + node.values.size + node.pending.size
  let declsExt := funPropDeclsExt.ext.getState env
  let declsActiveScopes := match declsExt.stateStack with
    | top :: _ => top.activeScopes.size
    | [] => 0
  { isExporting := env.isExporting
    constGen := env.constGen
    morNewEntries := morExt.newEntries.length
    morStackDepth := morExt.stateStack.length
    morActiveScopes
    morTriesSize := mor.theorems.tries.size
    morEntryCount
    declsNewEntries := declsExt.newEntries.length
    declsStackDepth := declsExt.stateStack.length
    declsActiveScopes }

open Mathlib.Meta.FunProp in
/-- Return filtered `morTheorems` and optional filtered `funPropDecls` for `env`, reusing the
per-invocation cache inside `PlainRuleCache` while declarations and `fun_prop` tables are
unchanged. -/
def getPlainFunPropTables : MetaM (GeneralTheorems × Option FunPropDecls) := do
  let env ← getEnv
  let some cacheRef := (rawPremiseCache.getState env).bind (·.funPropTables) |
    return (← plainGeneralTheorems (morTheoremsExt.getState env),
      ← plainFunPropDecls? (funPropDeclsExt.getState env))
  let key := plainFunPropKey env
  if let some cached ← cacheRef.get then
    if cached.key == key then
      return (cached.morTheorems, cached.funPropDecls?)
  let morTheorems ← plainGeneralTheorems (morTheoremsExt.getState env)
  let funPropDecls? ← plainFunPropDecls? (funPropDeclsExt.getState env)
  cacheRef.set (some { key, morTheorems, funPropDecls? })
  return (morTheorems, funPropDecls?)

/-- Whether `name` cannot reduce further under `whnfR` (neither reducible nor a matcher, recursor,
auxiliary recursor, quotient eliminator, or projection function). -/
private def isRigidHead (env : Environment) (name : Name) : MetaM Bool := do
  return !(← isReducible name) && !isMatcherCore env name && !isRecCore env name &&
    !isAuxRecursor env name && !(env.find? name matches some (.quotInfo _)) &&
    !env.isProjectionFn name

/-- Build a pre-filter for local hypotheses that could match `target`. Always skips non-`Prop`
declarations when `target` is a `Prop`; when `reducibleOnly` is true, also skips declarations
whose non-reducible rigid conclusion head differs from `target`'s non-reducible rigid head
constant. -/
private def mkLocalHypFilter (target : Expr) (reducibleOnly : Bool) :
    MetaM (LocalDecl → MetaM Bool) := do
  let env ← getEnv
  let targetIsProp ← isProp target
  let targetHead? ←
    if reducibleOnly then
      match target.getAppFn.constName? with
      | some h => if ← isRigidHead env h then pure (some h) else pure none
      | none => pure none
    else
      pure none
  return fun decl => do
    if decl.isImplementationDetail then return false
    if targetIsProp then
      unless ← isProp decl.type do return false
    if let some targetHead := targetHead? then
      if let some declHead := Cslib.Tactic.conclusionHeadName? decl.type then
        if declHead != targetHead && (← isRigidHead env declHead) then return false
    return true

/-- Retain Aesop's local application alternatives and priority, excluding only rules which would
start raw search from a plain goal. Adapted from `Aesop.BuiltinRules.applyHyps` (Jannis Limperg). -/
def Internal.applyLocalCertificates : Aesop.RuleTac := fun input => input.goal.withContext do
  let target := (← instantiateMVars (← input.goal.getType)).consumeMData
  let mayMatch ← mkLocalHypFilter target (input.options.applyHypsTransparency == .reducible)
  let mut applications := #[]
  for decl in ← getLCtx do
    unless ← mayMatch decl do continue
    let saved ← saveState
    let app? ← try
      let app ← Aesop.BuiltinRules.applyHyp decl.fvarId input.goal
        input.options.applyHypsTransparency
      pure (some app)
    catch _ => pure none
    finally saved.restore
    if let some app := app? then
      unless ← typeHasRawPremise decl.type do
        applications := applications.push app
  return ⟨applications⟩

/-- Replace the `RuleTac` of the unique rule satisfying `isTarget` in an `Aesop.Index`, preserving
all rule identity, indexing, priority, simp, and simproc data. Throws `errMsg` if the number of
matched rules is not 1. -/
def Internal.patchUniqueRuleTac {α : Type} (index : Aesop.Index α)
    (isTarget : Aesop.Rule α → Bool) (replacement : Name) (errMsg : String) :
    MetaM (Aesop.Index α) := do
  let init := (({} : Aesop.Index α), ({} : Std.HashSet Aesop.RuleName))
  let (patched, matched) := index.fold (init := init) fun (acc, matched) rule =>
    let hit := isTarget rule
    let matched := if hit then matched.insert rule.name else matched
    let rule := if hit then { rule with tac := .ruleTac replacement } else rule
    (acc.add rule rule.indexingMode, matched)
  unless matched.size == 1 do throwError "{errMsg}"
  return patched

/-- Project only the builtin local-application descriptor. Nested eager searches read this same
scoped rule set; all rule identity, indexing, priority, simp and simproc data are retained. -/
private def plainBuiltinEnvironment (env : Environment) : MetaM Environment := do
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `builtin
  let state := ext.getState env
  let unsafeRules ← Internal.patchUniqueRuleTac state.unsafeRules
    (fun rule => rule.name.name == ``Aesop.BuiltinRules.applyHyps)
    ``Internal.applyLocalCertificates
    "expected one builtin local-application rule"
  return Cslib.Tactic.modifyLocalScopedState ext env fun state =>
    { state with unsafeRules }

/-- Prepare only immutable global declaration classifications, never proofs or local evidence.
Imported declarations are classified on demand through the file's shared cache when the
current module's reducibility changes permit it; current-module rules (and imported rules when
reducibility changed) are classified lazily per invocation. -/
private def preparePlainRuleMemo : MetaM PlainRuleCache := do
  let env ← getEnv
  let shared ← if ← importedClassificationsStable then
      pure (importedRuleCacheExt.getState env) else pure none
  let localRules ← IO.mkRef ({} : ImportedRuleCache)
  let funPropTables ← IO.mkRef (none : Option CachedPlainFunProp)
  let localCalls ← IO.mkRef ({} : Std.HashMap (MVarId × Expr × Array Expr) Bool)
  return {
    shared
    localRules := some localRules
    funPropTables := some funPropTables
    localCalls := some localCalls
  }

/-- Reuse global classification answers across one invocation, and those of imported declarations
across the file. Rule tables, certificate lookup, matching and local evidence are not projected
or cached by this wrapper. -/
def Internal.withPlainRuleMemo (action : TacticM Unit) : TacticM Unit := do
  let env ← getEnv
  if (rawPremiseCache.getState env).isSome then
    action
  else
    let memo ← preparePlainRuleMemo
    withEnv (rawPremiseCache.setState env (some memo)) action

/-- Apply the deterministic boundary using the current tables and scoped classification memo.
Named-certificate metadata retain their priorities and eager obligations. -/
def Internal.withPlainRuleCache (action : TacticM Unit) : TacticM Unit :=
  Internal.withPlainRuleMemo do
    let env ← getEnv
    let certState := Cslib.Tactic.certificateExt.getState env
    let mut anyBlocked := false
    for (_, entries) in certState do
      for (name, _) in entries do
        if ← hasRawPremise name then
          anyBlocked := true
          break
      if anyBlocked then break
    let env ← if anyBlocked then do
      let certificates ← certState.foldM (init := {}) fun certificates key entries => do
        let entries ← entries.filterM fun (name, _) => return !(← hasRawPremise name)
        return certificates.insert key entries
      pure (Cslib.Tactic.modifyLocalScopedState Cslib.Tactic.certificateExt env fun _ =>
        certificates)
    else
      pure env
    let env ← plainBuiltinEnvironment env
    withEnv env action

/-- Instantiate a supplied local certificate family without proving any new premise, using
reducible transparency only so non-matching hypotheses never unfold program definitions. Every
argument must be determined by the requested type; implications with missing evidence fail. -/
def Internal.knownLocalCertificate (target : Expr) : MetaM (Option Expr) := do
  let target := (← instantiateMVars target).consumeMData
  let mayMatch ← mkLocalHypFilter target true
  for decl in ← getLCtx do
    unless ← mayMatch decl do continue
    let saved ← saveState
    let proof? ← withReducible <| Cslib.Tactic.matchLocalCertificate decl.toExpr target
    if proof?.isSome then return proof?
    saved.restore
  return none

/-- The current invocation's rendered hint. The reference survives search backtracking, but the
local environment containing it is discarded when the invocation finishes. -/
initialize failureHint : EnvExtension (Option (IO.Ref (Option String))) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Collect one backend hint without rerunning search, reporting it as a failure of the tactic
`tacticName`. Each invocation, including a nested one, has its own reference; `withEnv` restores
the caller's environment even on resource exceptions. The ordinary `catch` does not intercept
Lean's resource-limit or interrupt exceptions. -/
def Internal.withFailureHint (tacticName : String) (action : TacticM Unit) :
    TacticM Unit := do
  let hint ← IO.mkRef (none : Option String)
  try
    withEnv (failureHint.setState (← getEnv) (some hint)) action
  catch ex =>
    let some message ← hint.get | throw ex
    match ex with
    | .error ref messageData =>
      throw <| .error ref (messageData ++ .note m!"{tacticName} could not certify a subterm in \
        one attempted route:\n{message}")
    | .internal .. => throw ex

/-- Whether `type`, under universal binders and metadata, returns `Prop` or an encoding
`α ↪ List Bool`. -/
private partial def isEncodingOrPropType (type : Expr) : Bool :=
  match type.consumeMData with
  | .forallE _ _ b _ => isEncodingOrPropType b
  | e => e.isProp || Cslib.Tactic.returnsEncoding e

open Mathlib.Meta.FunProp in
/-- Collect non-upstream semireducible program definitions referenced in `target` that already
have a `ComputableInPolyTime` certificate (either registered with `fun_prop` or supplied as a local
hypothesis head), excluding encoding aliases (`_ ↪ List Bool`) and `Prop`-valued definitions.
Keeping these folded via `withEncodingGuard` prevents failed `fun_prop` candidate unifications
from unfolding large certified program bodies while keeping `Function.comp`, `Nat.succ`,
`Decidable.decide`, and encoding aliases unfoldable. Checking `getReducibilityStatus ==
.semireducible` also skips constants already folded by an outer guard so nested calls preserve
`Environment.synthCache`. -/
def Internal.certifiedProgramConstants (target : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  unless (rawPremiseCache.getState env).any (·.guardCertifiedPrograms) do return #[]
  let fnThms := (functionTheoremsExt.getState env).theorems
  let mut localHeads : Std.HashSet Name := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some stmt := Internal.parsePolyTimeStatement? (← instantiateMVars decl.type) then
      if let some h ← Internal.withProgramBody stmt.program fun body =>
          pure body.getAppFn.constName? then
        localHeads := localHeads.insert h
  let candidates := target.foldConsts ({} : Std.HashSet Name) fun n acc =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if isUpstreamModule env.header.moduleNames[idx.toNat]! then acc else acc.insert n
    | none => acc.insert n
  let mut blocked : Array Name := #[]
  for n in candidates do
    if n == ``ComputableInPolyTime then continue
    let hasCert := localHeads.contains n ||
      !((fnThms.getD n {}).getD ``ComputableInPolyTime #[]).isEmpty
    if !hasCert then continue
    let some (.defnInfo info) := env.find? n | continue
    if isEncodingOrPropType info.type then continue
    if (← getReducibilityStatus n) != .semireducible then continue
    blocked := blocked.push n
  if !blocked.isEmpty then
    if let some flag := (rawPremiseCache.getState env).bind (·.blockedAnyProgram) then
      flag.set true
  return blocked

open Mathlib.Meta.FunProp in
/-- Core compositional backend with optional `fun_prop` cache reuse across sibling goals sharing
the same local context. Keeps certified non-upstream program definitions folded via
`withEncodingGuard` so failed theorem unifications do not unfold large program bodies, and
discharges local assumptions and `optParam` directly in `MetaM`. -/
def Internal.funPropWithPlainBoundaryCore (maxSteps : Nat)
    (cache : Simp.Cache := {}) : TacticM Simp.Cache := do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let blocked ← Internal.certifiedProgramConstants target
    Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
      let disch : Expr → MetaM (Option Expr) := fun e => do
        if let some fvarId ← withReducible <| findLocalDeclWithType? e then
          return some (mkFVar fvarId)
        if let some val := e.getOptParamDefault? then
          return some val
        if e.isAutoParam then
          let dischTac ← `(tactic| infer_param)
          if let some proof ← tacticToDischarge dischTac e then return some proof
        if ← rawTransitionPremise e then Internal.knownLocalCertificate e else pure none
      let ctx : Mathlib.Meta.FunProp.Context := { config := { maxSteps }, disch }
      let env ← getEnv
      let (morTheorems, funPropDecls?) ← getPlainFunPropTables
      let state : Mathlib.Meta.FunProp.State := {
        cache
        morTheorems
        -- Raw predicates are absent from the scoped property table below. Keeping transition
        -- descriptors therefore permits supplied raw evidence through `disch`, without starting
        -- raw function-property search to manufacture that evidence.
        transitionTheorems := transitionTheoremsExt.getState env }
      let runFunProp := (funProp target ctx).run state
      let (result, state) ← match funPropDecls? with
        | none => runFunProp
        | some decls =>
          let ruleEnv := Cslib.Tactic.modifyLocalScopedState funPropDeclsExt env fun _ => decls
          withEnv ruleEnv runFunProp
      let some result := result | do
        if let some hint := failureHint.getState (← getEnv) then
          if (← hint.get).isNone then
            -- FunProp rendered these strings while its telescope variables were in scope.
            -- Keep its first report, without retaining expressions from its failure cache.
            hint.set state.msgLog.getLast?
        throwError "no compositional plain certificate: {state.msgLog}"
      goal.assign result.proof
      replaceMainGoal []
      return state.cache

/-- Shared compositional backend with a fresh alias-aware raw-premise boundary. The standard
assumption discharger and ordinary transition depth are retained; callers keep their step limit.
Consumers can reuse the same boundary for nested plain deterministic goals. -/
def Internal.funPropWithPlainBoundary (maxSteps : Nat) : TacticM Unit := do
  discard <| Internal.funPropWithPlainBoundaryCore maxSteps

open Mathlib.Meta.FunProp in
/-- Whether `body` depends on one of `inputs` and is a non-class, non-`Prod` structure projection
with no registered `fun_prop` theorem applied to a conditional or constructor (for instance
`(if j = 0 then { ... } else ...).field` or `{ ... }.field`), even through an unreduced beta-redex
left by `zetaReduce`. Constant functions stay eligible for `ComputableInPolyTime.const`, and
projections with any registered `fun_prop` theorem (including transition-certified properties such
as `ComputableInLogSpace`) remain eligible for `fun_prop`. Otherwise `simp` reduces such terms in
milliseconds whereas `fun_prop` would recursively traverse every uncertified structure branch
before failing. -/
def Internal.isUncertifiedProjOfCondOrCtor (env : Environment) (inputs : Array Expr)
    (body : Expr) : Bool :=
  if !inputs.any (fun x => body.containsFVar x.fvarId!) then
    false
  else
    let body := Cslib.Tactic.stripLets body
    let proj? : Option (Name × Name × Expr) := match body with
      | .proj structName idx s =>
        ((getStructureInfo? env structName).bind (·.getProjFn? idx)).map fun projFn =>
          (projFn, structName, s)
      | _ => match body.getAppFn.constName? with
        | some fn => match env.getProjectionFnInfo? fn with
          | some info =>
            let args := body.getAppArgs
            if info.numParams < args.size then
              match env.find? info.ctorName with
              | some (.ctorInfo ci) => some (fn, ci.induct, args[info.numParams]!)
              | _ => none
            else none
          | none => none
        | none => none
    match proj? with
    | none => false
    | some (projFn, structName, s) =>
      if structName == ``Prod || isClass env structName then
        false
      else if !((functionTheoremsExt.getState env).theorems.getD projFn {}).isEmpty then
        false
      else
        let s := Cslib.Tactic.stripLets (Cslib.Tactic.stripLets s).headBeta
        s.isAppOf ``ite || s.isAppOf ``dite || s.isAppOf ``cond ||
          match s.getAppFn.constName? with
          | some fn => env.isConstructor fn
          | none => false

/-- `Cslib.Tactic.withFunPropFastPath` specialized to isolate `PolyTime`'s private `failureHint`
collector during fast-path attempts for `polytime` and `ppt`. -/
def Internal.withFunPropFastPath (eligible : MVarId → MetaM Bool)
    (attempt : IO.Ref Bool → TacticM Unit) (fallback : TacticM Unit) : TacticM Unit :=
  Cslib.Tactic.withFunPropFastPath eligible attempt fallback (hintExt := some failureHint)

end Cslib.Tactic.PolyTime
