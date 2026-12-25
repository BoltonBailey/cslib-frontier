/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.PPT.Init
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Certifying functional probabilistic programs

`ppt` combines the proved closed and oracle PPT rules with deterministic `polytime` automation.
Programs use ordinary `do` notation, captured inputs and conditionals with plain
`ComputableInPolyTime` guards (`cond`/`ite`). Named and local certificates are reused, and
tuple arguments are prepared with the shared routine-call matcher. Closed proofs supply the
uniform strict fair-coin machine contract of `IsPPTOn`; `IsPPT` goals and local certificates
expose the standard unary-parameter/word encoding automatically.

Unknown algorithms need certificates. Fair bits, uniform words with efficiently computed unary
lengths, memoized closed samplers and bounded loops with additive state growth polynomial in the
original input are certified here. General loop invariants use `IsPPTOn.iterate_spec`.

Strict oracle PPT goals (`IsOraclePPTOn`, `IsOraclePPT`) search with the `OraclePPT`, `PPT` and
`PolyTime` Aesop rule sets while keeping `simp` disabled on oracle goals so charged reply prefixes
(`List.take _ <$> ProbOracleComp.query _`) are never fused into surrounding maps or binds. Closed
PPT goals (`IsPPTOn`, `IsPPT`) likewise disable Aesop's built-in `norm simp` and skip `PolyTime`'s
`norm` `simp_all` on PPT targets so structural PPT rules run first (keeping definition-preserving
`simp_all` at fallback priority on closed PPT goals, while deterministic and arithmetic side goals
retain full `PolyTime` normalization), preserving encoded samplers (`enc _ <$> sample _`) and
encoded arguments under `withEncodingGuard`. Before booting Aesop, `ppt` keeps primitive encodings
irreducible and runs a bounded structural and `fun_prop` fast path on eligible
`IsPPTOn`/`IsOraclePPTOn` goals, falling back to Aesop without duplicating the root search. Local
and structure-field oracle routine calls prepare tuple arguments with `IsOraclePPTOn.preprocess`;
`pure`, `ProbOracleComp.sample` and `IsOraclePPTOn.query_take` bridge to deterministic `PolyTime`,
closed `PPT` and plain request/limit bounds; sequencing, captured maps, plain conditionals and
bounded-growth `OracleComp.iterate` loops search jointly. Handler substitution and general adaptive
loop invariants keep their explicit theorems (`IsOraclePPT.run_interpret_preprocess`,
`IsOraclePPTOn.iterate_spec`, `IsOraclePPTOn.iterateWith_spec`).

Before searching, `ppt [f, g]` unfolds the hinted definitions in the goal and inlines the `let`s
they expose. Every form also unfolds local encoding `let`s and adds the certificates stored in
fields of local structures as local facts, as `polytime` does.
On ordinary failure, `ppt` includes one failed compositional attempt when the backend has
reported one, as `polytime` does.

## Main definitions

* `ppt`: prove a closed or oracle encoded PPT certificate, searching with `[PPT, PolyTime]` on
  closed goals and `[OraclePPT, PPT, PolyTime]` (without `simp` on oracle goals) on oracle goals.

## References

Adapted from Cslib/Tactic/PPT.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the common machine realization and tidy calculus.
-/

public section

namespace Cslib.Tactic.PPT

open Lean Meta Elab Tactic Probability

/-- Iteration of a strict oracle PPT step that never increases its encoded state needs no
additive growth constant. -/
theorem Internal.oracleIterate_of_length_le {Operation α σ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
    {initial : α → σ} {count : α → ℕ} {step : σ → FunctionOracleComp Operation σ}
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count input Turing.MultiTapeTM.encUnary)
    (hinitial : Turing.MultiTapeTM.ComputableInPolyTime initial input stateEncoding)
    (hstep : IsOraclePPTOn stateEncoding stateEncoding step)
    (hshrink : ∀ state, ∀ next ∈ OracleComp.support (step state),
      (stateEncoding next).length ≤ (stateEncoding state).length) :
    IsOraclePPTOn input stateEncoding
      (fun a => OracleComp.iterate (count a) step (initial a)) :=
  IsOraclePPTOn.iterate_of_bounded_growth hcount hinitial hstep (growth := 0)
    (by simpa only [Nat.add_zero] using hshrink)

attribute [aesop norm unfold (rule_sets := [PPT])] IsPPT

/-- Rethrow interrupts and runtime resource-limit exceptions across speculative boundaries. -/
private meta def rethrowFatal {m : Type → Type} [Monad m] [MonadExcept Exception m]
    (ex : Exception) : m Unit := do
  if ex.isInterrupt || ex.isRuntime then
    throw ex

/-- Strip metadata wrappers and head beta-redexes to a fixpoint. -/
private meta partial def stripBetaAnnotations (e : Expr) : Expr :=
  let e1 := e.consumeMData
  let e2 := e1.headBeta
  if e2 == e1 then e1 else stripBetaAnnotations e2

/-- Strip leading metadata, beta-redexes, inline `let` bindings, and reducible pattern matchers
(such as pair destructuring `match x with | (a, b) => ...`) without unfolding structure projections
or opaque definitions. -/
private meta def reduceHeadMatchers (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  match fuel with
  | 0 => return stripBetaAnnotations e
  | fuel + 1 =>
    let e := stripBetaAnnotations e
    match e with
    | .letE _ _ v b _ => reduceHeadMatchers (b.instantiate1 v) fuel
    | _ =>
      if let some fn := e.getAppFn.consumeMData.constName? then
        if isMatcherCore (← getEnv) fn then
          if let .reduced e' ← reduceMatcher? e then
            if e' != e then
              return ← reduceHeadMatchers e' fuel
      return e

/-- Whether `name` cannot reduce further under `whnfR` (neither reducible nor a matcher, recursor,
auxiliary recursor, quotient eliminator, or projection function). -/
private meta def isRigidHead (env : Environment) (name : Name) : MetaM Bool := do
  if ← isReducible name then return false
  return !isMatcherCore env name && !isRecCore env name && !isAuxRecursor env name &&
    !(env.find? name matches some (.quotInfo _)) && !env.isProjectionFn name

/-- Shared known-call specification for closed `IsPPTOn` goals. -/
private meta def pptKnownCallSpec : Cslib.Tactic.KnownCallSpec := {
  predicate := ``IsPPTOn
  compositionRule := ``IsPPTOn.preprocess
  argumentBinder := `prepare
  certificateBinder := `hprogram
}

/-- Prepare local probabilistic routine calls through the same matcher as deterministic calls. -/
@[aesop unsafe 99% tactic (rule_sets := [PPT])]
private meta def pptKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall pptKnownCallSpec

/-- Expose named probabilistic certificates as search alternatives. -/
@[aesop unsafe 99% tactic (rule_sets := [PPT])]
private meta def pptCertificate : Aesop.RuleTac :=
  Cslib.Tactic.applyCertificates ``IsPPTOn

/-- Prepare local strict oracle PPT routine calls through `IsOraclePPTOn.preprocess`, sharing
the typed statement parser and local-call matcher with `polytime`, `logspace`, and closed `ppt`. -/
@[aesop unsafe 99% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptKnownCall : Aesop.RuleTac :=
  Cslib.Tactic.applyKnownCall {
    predicate := ``IsOraclePPTOn
    compositionRule := ``IsOraclePPTOn.preprocess
    argumentBinder := `prepare
    certificateBinder := `hprogram
  }

/-- Whether `fn` is `List.take n` or `fun r => List.take n r`. -/
private meta def isListTakeFn (fn : Expr) : MetaM Bool := do
  let fn := stripBetaAnnotations fn
  if fn.isAppOf ``List.take then return true
  lambdaTelescope fn fun xs body => do
    let body := stripBetaAnnotations body
    return xs.size == 1 && body.isAppOfArity ``List.take 3 &&
      (body.getArg! 2).consumeMData == xs[0]!

/-- Select the primitive oracle bridge matching a syntactic or reducible program body. -/
private meta def oracleCertificateForBody? (body : Expr) : MetaM (Option Name) := do
  let body := stripBetaAnnotations body
  if body.isAppOf ``Pure.pure then
    return some ``Turing.MultiTapeTM.ComputableInPolyTime.isOraclePPTOn
  if body.isAppOf ``ProbOracleComp.sample then
    return some ``Cslib.Probability.IsPPTOn.isOraclePPTOn
  if body.isAppOfArity ``Functor.map 6 then
    if (stripBetaAnnotations (body.getArg! 5)).isAppOf ``ProbOracleComp.query then
      if ← isListTakeFn (body.getArg! 4) then
        return some ``Cslib.Probability.IsOraclePPTOn.query_take
  return none

/-- Bridge pure values, sampled closed programs and charged `List.take` oracle queries to their
plain subgoals so surrounding `PolyTime` and `PPT` rules can discharge them. -/
@[aesop unsafe 99% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCertificate : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let target := (← instantiateMVars (← input.goal.getType)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input oracle PPT goal"
    unless stmt.predicate == ``IsOraclePPTOn do
      throwError "expected an encoded-input oracle PPT goal"
    let program := stmt.program
    if program.hasExprMVar then throwError "the oracle program is not determined"
    let rule ← Cslib.Tactic.PolyTime.Internal.withProgramBody program fun body => do
      if let some rule ← oracleCertificateForBody? body then return rule
      if let some rule ← oracleCertificateForBody? (← whnfR body) then return rule
      throwError "no primitive oracle PPT certificate for program head"
    let initial ← saveState
    try
      let goals ← input.goal.applyConst rule
      if ← goals.anyM fun g => return !(← isProp (← g.getType)) then
        throwError "oracle certificate left an undetermined data parameter"
      if ← Aesop.hasSorry (mkMVar input.goal) then
        throwError "certificate application contains an admitted premise"
      let subgoals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
      let app : Aesop.RuleApplication := {
        goals := subgoals
        postState := ← saveState
        scriptSteps? := none
        successProbability? := none }
      initial.restore
      return ⟨#[app]⟩
    catch e =>
      initial.restore
      throw e

/-- Let compositional rules finish a closed PPT goal before exposing individual monadic binds. -/
@[aesop safe -20 tactic (rule_sets := [PPT])]
private meta def pptFunProp : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input PPT goal"
    unless stmt.predicate == ``IsPPTOn do throwError "expected an encoded-input PPT goal"
    if stmt.inputEncoding?.any (·.hasExprMVar) then
      throwError "input encoding is not yet determined"
    if ← Cslib.Tactic.isFailedFastPath then
      throwError "root goal already failed compositional fast path"
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128

/-- Let plain compositional rules finish an oracle PPT goal before splitting binds, while
delegating top-level conditionals and `OracleComp.iterate` loops directly to their rules. -/
@[aesop safe -20 tactic (rule_sets := [OraclePPT])]
private meta def oraclePptFunProp : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input oracle PPT goal"
    unless stmt.predicate == ``IsOraclePPTOn do
      throwError "expected an encoded-input oracle PPT goal"
    if stmt.inputEncoding?.any (·.hasExprMVar) then
      throwError "input encoding is not yet determined"
    let program := stmt.program
    if (program.find? (·.isConstOf ``OracleComp.iterate)).isSome then
      throwError "oracle iterations use explicit loop rules"
    if (← Cslib.Tactic.withConditionalBody? program fun _ => pure true).isSome then
      throwError "conditional alternatives precede generic composition"
    if ← Cslib.Tactic.isFailedFastPath then
      throwError "root goal already failed compositional fast path"
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128

attribute [program_certificate]
  Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn
  isPPTOn_sampleList
  Turing.MultiTapeTM.ComputableInPolyTime.sampleList
  isPPTOn_uniform_bool
  IsPPTOn.memoize

/-- Expose monadic sequencing and captured maps to Aesop's joint search, retaining alternatives for
the intermediate encoding until both stages have been proved. -/
private meta def applyCaptured (predicate bindRule mapRule : Name) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let rule ← Cslib.Tactic.PolyTime.Internal.withProgramBody stmt.program fun body => do
      let body := stripBetaAnnotations body
      if body.isAppOf ``Bind.bind then return bindRule
      if body.isAppOf ``Functor.map then return mapRule
      throwError "expected probabilistic sequencing"
    liftMetaTactic fun goal => goal.applyConst rule

/-- Expose closed probabilistic sequencing and captured maps. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptCaptured : TacticM Unit :=
  applyCaptured ``IsPPTOn ``IsPPTOn.bind_with ``IsPPTOn.map_with

/-- Expose strict oracle probabilistic sequencing and plain captured maps. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCaptured : TacticM Unit :=
  applyCaptured ``IsOraclePPTOn ``IsOraclePPTOn.bind_with ``IsOraclePPTOn.map_with

/-- Only a syntactic conditional can use branch selection. Trying these theorems on arbitrary
named programs can unfold their implementations during unification before certificate children
are explored. Named calls retain their existing alternative search. -/
private meta def applyConditional (predicate rule : Name) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let conditional? ← Cslib.Tactic.withConditionalBody? stmt.program
      fun _ => pure true
    unless conditional?.isSome do throwError "expected a conditional program"
    liftMetaTactic fun goal => goal.applyConst rule

/-- Closed Boolean branch selection with a plain polynomial-time condition. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptCond : TacticM Unit :=
  applyConditional ``IsPPTOn ``IsPPTOn.cond

/-- Closed proposition branch selection with a plain polynomial-time decision. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIte : TacticM Unit :=
  applyConditional ``IsPPTOn ``IsPPTOn.ite

/-- Strict oracle Boolean branch selection with a plain polynomial-time condition. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptCond : TacticM Unit :=
  applyConditional ``IsOraclePPTOn ``IsOraclePPTOn.cond

/-- Strict oracle proposition branch selection with a plain polynomial-time decision. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIte : TacticM Unit :=
  applyConditional ``IsOraclePPTOn ``IsOraclePPTOn.ite

/-- Inspect `program` for a top-level `OracleComp.iterate` call (including reducible wrappers,
local `let` bindings, matchers, and projections), returning `none` in O(1) when the body head is a
rigid non-`OracleComp.iterate` constant. Returns whether `step` mentions the outer input binder. -/
private meta def iterateStepCaptures? (program : Expr) : MetaM (Option Bool) := do
  let env ← getEnv
  Cslib.Tactic.PolyTime.Internal.withProgramInputAndBody program fun xs body => do
    let body := stripBetaAnnotations body
    let iterBody ←
      if body.isAppOfArity ``OracleComp.iterate 6 then
        pure body
      else
        if let some fnName := body.getAppFn.consumeMData.constName? then
          if fnName != ``OracleComp.iterate then
            if ← isRigidHead env fnName then
              return none
        let r := stripBetaAnnotations (← whnfR body)
        if r.isAppOfArity ``OracleComp.iterate 6 then pure r
        else return none
    if xs.isEmpty then return none
    let step := iterBody.getArg! 4
    return some (step.containsFVar xs[0]!.fvarId!)

/-- Strip leading universal binders and metadata to inspect the head constant of a conclusion. -/
private meta partial def conclusionHead? (type : Expr) : Option Name :=
  match type.consumeMData with
  | .forallE _ _ b _ => conclusionHead? b
  | e => e.getAppFn.consumeMData.constName?

/-- Whether a `Prop` expression in positive position (descending through universal conclusions and
`And`/`Or`/`Iff`/`Exists`, never into implication premises) can plausibly derive `PolyBounded`
(directly, via contradiction, via a reducible `Prop` wrapper, or via a bare/local `Prop` alias). -/
private meta partial def propMayDerivePolyBounded (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .forallE _ _ b _ => propMayDerivePolyBounded b
  | .letE _ _ _ b _ => propMayDerivePolyBounded b
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      if ← propMayDerivePolyBounded (e.getArg! 0) then return true
      return ← propMayDerivePolyBounded (e.getArg! 1)
    if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam _ _ b _ => return ← propMayDerivePolyBounded b
      | _ => return true
    match e.getAppFn.consumeMData.constName? with
    | none => return true
    | some h =>
      if h == ``Turing.MultiTapeTM.PolyBounded || h == ``False || h == ``Empty ||
          h == ``PEmpty || h == ``Not || h == ``Eq then
        return true
      isReducible h

/-- Whether any local hypothesis or `let` alias, `byTarget` Aesop rule (`default`/`PolyTime`/
`PPT`/`OraclePPT`), `fun_prop` entry, or `@[simp]`/`@[aesop norm simp]` rule targets `PolyBounded`
(or can close it via contradiction, a reducible wrapper, or a bare `Prop` hypothesis). Avoids
depth-30 `applyHyps` self-loops on unprovable captured-iteration obligations with an unconstrained
`?growth` metavariable; unindexed `byHyp` forward/tactic rules outside these tables are not
inspected. -/
private meta def hasPolyBoundedSource : MetaM Bool := do
  let env ← getEnv
  let hasRelevantConst (e : Expr) : Bool :=
    e.containsConst fun n =>
      n == ``Turing.MultiTapeTM.PolyBounded || n == ``False || n == ``Empty || n == ``PEmpty
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if hasRelevantConst ty then return true
    if let some val := decl.value? then
      if hasRelevantConst (← instantiateMVars val) then return true
    if ← isProp ty then
      if ← propMayDerivePolyBounded ty then return true
  let fpDecls := Mathlib.Meta.FunProp.funPropDeclsExt.getState env
  if fpDecls.decls.values.any (·.funPropName == ``Turing.MultiTapeTM.PolyBounded) then
    return true
  withoutModifyingState do
    let u ← mkFreshLevelMVar
    let m0 ← mkFreshExprMVar none
    let m1 ← mkFreshExprMVar none
    let m2 ← mkFreshExprMVar none
    let polyPat := mkApp3 (mkConst ``Turing.MultiTapeTM.PolyBounded [u]) m0 m1 m2
    let simpTargetsPoly (thms : SimpTheorems) : MetaM Bool := do
      if thms.toUnfold.contains ``Turing.MultiTapeTM.PolyBounded then return true
      if !(← thms.pre.getUnify polyPat).isEmpty then return true
      return !(← thms.post.getUnify polyPat).isEmpty
    if ← simpTargetsPoly (← getSimpTheorems) then return true
    for rs in #[`default, `PolyTime, `PPT, `OraclePPT] do
      let (ext, _, simpExt, _, _) ← Aesop.Frontend.getGlobalRuleSetData rs
      let st := ext.getState env
      if !(← st.normRules.byTarget.getUnify polyPat).isEmpty then return true
      if !(← st.safeRules.byTarget.getUnify polyPat).isEmpty then return true
      if !(← st.unsafeRules.byTarget.getUnify polyPat).isEmpty then return true
      if ← simpTargetsPoly (← simpExt.getTheorems) then return true
    return false

/-- Whether a declaration with type `declType` could match a goal whose conclusion head is
`targetHead` (allowing reducible wrappers when `declType`'s head is non-rigid). -/
private meta def declMayMatchHead (env : Environment) (targetHead : Name) (targetRigid : Bool)
    (declType : Expr) : MetaM Bool := do
  let some declHead := conclusionHead? declType | return true
  if declHead == targetHead then return true
  if !targetRigid then return true
  return !(← isRigidHead env declHead)

/-- Match remaining `Prop` metavariable arguments in `xs` against local hypotheses (excluding
`skipFVar`). When `requireOnlyProp` is true, reject any unassigned non-`Prop` metavariable. -/
private meta def matchPropPremises (lctx : LocalContext) (skipFVar : FVarId) (xs : Array Expr)
    (requireOnlyProp : Bool) : MetaM Bool := do
  for x in xs do
    let x' ← instantiateMVars x
    if x'.isMVar then
      let xType ← instantiateMVars (← inferType x')
      let prop ← isProp xType
      if !prop then
        if requireOnlyProp then return false else continue
      let mut found := false
      for other in lctx do
        if other.isImplementationDetail || other.fvarId == skipFVar then continue
        let savedInner ← saveState
        if let some proof ← Cslib.Tactic.matchLocalCertificate other.toExpr xType then
          if ← isDefEq x' proof then
            found := true
            break
        savedInner.restore
      unless found do return false
  return true

/-- Try closing `goal` from a local hypothesis (at reducible transparency, or default transparency
when `reducibleOnly` is false) satisfying `accept`. When `requireUnique` is true, succeed only if
at most one local hypothesis matches so unassigned metavariables stay open. -/
private meta def tryMatchLocalHyp (goal : MVarId) (reducibleOnly : Bool := true)
    (requireUnique : Bool := false) (accept : MetaM Bool := pure true) : MetaM Bool :=
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some targetHead := conclusionHead? target | return false
    let env ← getEnv
    let targetIsProp ← isProp target
    let targetRigid ← if reducibleOnly then isRigidHead env targetHead else pure false
    let lctx ← getLCtx
    let mut matchCount := 0
    let mut matchedState? : Option Meta.SavedState := none
    let initial ← saveState
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if targetIsProp then
        unless ← isProp decl.type do continue
      if reducibleOnly then
        unless ← declMayMatchHead env targetHead targetRigid decl.type do continue
      initial.restore
      let ok ← (if reducibleOnly then withReducible else id) do
        let (xs, _, conclusion) ← forallMetaTelescope decl.type
        unless ← isDefEq conclusion target do return false
        unless ← matchPropPremises lctx decl.fvarId xs true do return false
        let args ← xs.mapM instantiateMVars
        if args.any fun a => a.hasExprMVar || a.hasLevelMVar then return false
        let pf := mkAppN decl.toExpr args
        if ← Aesop.hasSorry pf then return false
        goal.assign pf
        return true
      if ok then
        if ← accept then
          matchCount := matchCount + 1
          if !requireUnique then return true
          if matchCount > 1 then
            initial.restore
            return false
          matchedState? := some (← saveState)
    if let some st := matchedState? then
      st.restore
      return true
    initial.restore
    return false

/-- Discharge a plain deterministic (`ComputableInPolyTime`) subgoal using local hypotheses or
bounded `funPropWithPlainBoundary`. -/
private meta def dischargeDetGoal (goal : MVarId) : MetaM Bool := do
  if ← goal.isAssigned then return true
  if ← tryMatchLocalHyp goal true false then return true
  let saved ← saveState
  try
    let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
      Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128).run'
    if rem.isEmpty then
      if !(← Aesop.hasSorry (mkMVar goal)) then
        return true
    saved.restore
    return false
  catch ex =>
    saved.restore
    rethrowFatal ex
    return false

/-- Discharge a `PolyBounded` obligation satisfying `accept` using local hypotheses (outside the
encoding guard so encoded lengths unify with direct lengths) or `funPropWithPlainBoundary`. -/
private meta def dischargePolyBoundedGoal (goal : MVarId) (accept : MetaM Bool := pure true) :
    MetaM Bool := do
  if ← goal.isAssigned then return ← accept
  let ok ← Cslib.Tactic.withoutEncodingGuard do
    if ← tryMatchLocalHyp goal true false accept then return true
    tryMatchLocalHyp goal false false accept
  if ok then return true
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  if target.hasExprMVar then return false
  let saved ← saveState
  if ← dischargeDetGoal goal then
    if ← accept then return true
    saved.restore
  return false

/-- Canonical `HAdd ℕ ℕ ℕ` instance expression. -/
private meta def canonicalNatHAddExpr : Expr :=
  mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)

/-- Whether `inst` is the canonical `LE ℕ` instance `instLENat`. -/
private meta def isCanonicalNatLE (inst : Expr) : MetaM Bool := do
  let inst := inst.consumeMData
  if inst.isConstOf ``instLENat then return true
  withTransparency .instances (isDefEq inst (mkConst ``instLENat))

/-- Whether `inst` is the canonical `HAdd ℕ ℕ ℕ` instance. -/
private meta def isCanonicalNatHAdd (inst : Expr) : MetaM Bool := do
  let inst := inst.consumeMData
  if inst == canonicalNatHAddExpr then return true
  withTransparency .instances (isDefEq inst canonicalNatHAddExpr)

/-- Split a canonical `Nat` addition `a + b` (`HAdd.hAdd` or `Nat.add`) into `(a, b)`. -/
private meta def splitNatAdd? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := stripBetaAnnotations e
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if (e.getArg! 0).consumeMData.isConstOf ``Nat &&
        (e.getArg! 1).consumeMData.isConstOf ``Nat &&
        (e.getArg! 2).consumeMData.isConstOf ``Nat then
      if ← isCanonicalNatHAdd (e.getArg! 3) then
        return some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.add 2 then
    return some (e.getArg! 0, e.getArg! 1)
  return none

/-- Prove `rhs1 = rhs2` directly via one step of `Nat.add_assoc` (forward or symmetric) without
booting `simp`, aligning left-associated `s + g₁ + g₂` bounds with `s + (g₁ + g₂)`. -/
private meta def proveAddAssocEq? (rhs1 rhs2 : Expr) : MetaM (Option Expr) := do
  if rhs1.hasExprMVar || rhs2.hasExprMVar then return none
  if let some (ab, c) ← splitNatAdd? rhs1 then
    if let some (a, b) ← splitNatAdd? ab then
      let pf := mkApp3 (mkConst ``Nat.add_assoc []) a b c
      let saved ← saveState
      if ← isDefEq (← inferType pf) (← mkEq rhs1 rhs2) then
        return some pf
      saved.restore
  if let some (ab, c) ← splitNatAdd? rhs2 then
    if let some (a, b) ← splitNatAdd? ab then
      let pf ← mkEqSymm (mkApp3 (mkConst ``Nat.add_assoc []) a b c)
      let saved ← saveState
      if ← isDefEq (← inferType pf) (← mkEq rhs1 rhs2) then
        return some pf
      saved.restore
  return none

/-- Discharge a loop growth or shrink side goal (`∀ ..., _ ≤ _`) satisfying `accept`, first via
local hypothesis matching outside the encoding guard, and then by introducing binders and applying
a local bound hypothesis directly to the introduced binders (checking binder type compatibility
first) or matching its `Prop` premises with optional `Nat.add_assoc` alignment on the RHS. -/
private meta def dischargeGrowthGoal (goal : MVarId) (accept : MetaM Bool := pure true) :
    MetaM Bool := do
  if ← goal.isAssigned then return ← accept
  Cslib.Tactic.withoutEncodingGuard do
    if ← tryMatchLocalHyp goal true false accept then return true
    if ← tryMatchLocalHyp goal false false accept then return true
    let saved ← saveState
    try
      let (fvars, gBody) ← goal.intros
      let ok ← gBody.withContext do
        let tgt := (← instantiateMVars (← gBody.getType)).consumeMData
        unless tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 0).consumeMData.isConstOf ``Nat do
          return false
        let tgtLE := tgt.getArg! 1
        let tgtLHS := tgt.getArg! 2
        let tgtRHS := tgt.getArg! 3
        let env ← getEnv
        let fvarExprs := fvars.map Expr.fvar
        let lctx ← getLCtx
        let baseBody ← saveState
        for decl in lctx do
          if decl.isImplementationDetail then continue
          unless ← isProp decl.type do continue
          unless ← declMayMatchHead env ``LE.le true decl.type do continue
          baseBody.restore
          let matched ← try
            let (xs, _, conclRaw) ← forallMetaTelescope decl.type
            let concl := conclRaw.consumeMData
            unless concl.isAppOfArity ``LE.le 4 && (concl.getArg! 0).consumeMData.isConstOf ``Nat do
              throwError "not Nat.le"
            let conclLE := concl.getArg! 1
            let conclLHS := concl.getArg! 2
            let conclRHS := concl.getArg! 3
            unless ← isDefEq conclLE tgtLE do
              throwError "LE instance mismatch"
            let mut boundDirect := false
            if xs.size == fvarExprs.size then
              let sDir ← saveState
              let mut okDir := true
              for i in [:xs.size] do
                let xTy ← instantiateMVars (← inferType xs[i]!)
                let fTy ← instantiateMVars (← inferType fvarExprs[i]!)
                if !(← isDefEq xTy fTy) then
                  okDir := false
                  break
                if !(← isDefEq xs[i]! fvarExprs[i]!) then
                  okDir := false
                  break
              if okDir then
                if ← isDefEq conclLHS tgtLHS then
                  boundDirect := true
                else
                  sDir.restore
              else
                sDir.restore
            unless boundDirect do
              unless ← isDefEq conclLHS tgtLHS do
                throwError "lhs mismatch"
              unless ← matchPropPremises lctx decl.fvarId xs false do
                throwError "missing premise"
            let args ← xs.mapM instantiateMVars
            if args.any fun a => a.hasExprMVar || a.hasLevelMVar then
              throwError "unassigned arg"
            let pf := mkAppN decl.toExpr args
            let rhs1 ← instantiateMVars conclRHS
            let rhs2 ← instantiateMVars tgtRHS
            if ← isDefEq rhs1 rhs2 then
              let pf ← instantiateMVars pf
              if pf.hasExprMVar || pf.hasLevelMVar then throwError "unassigned proof mvar"
              gBody.assign pf
            else if rhs2.hasExprMVar then
              throwError "rhs mvar mismatch"
            else if !(← isCanonicalNatLE tgtLE) then
              throwError "non-canonical LE Nat"
            else if let some eqPf ← proveAddAssocEq? rhs1 rhs2 then
              let lhs ← instantiateMVars tgtLHS
              let step := mkApp3 (mkConst ``Nat.le_of_eq []) rhs1 rhs2 eqPf
              let fullPf ← instantiateMVars
                (mkApp5 (mkConst ``Nat.le_trans []) lhs rhs1 rhs2 pf step)
              if fullPf.hasExprMVar || fullPf.hasLevelMVar then
                throwError "unassigned trans proof mvar"
              gBody.assign fullPf
            else
              throwError "rhs mismatch"
            if ← Aesop.hasSorry (mkMVar goal) then
              throwError "growth proof contains sorry"
            accept
          catch ex =>
            baseBody.restore
            rethrowFatal ex
            pure false
          if matched then return true
        baseBody.restore
        return false
      if ok then
        return true
      saved.restore
      return false
    catch ex =>
      saved.restore
      rethrowFatal ex
      return false

/-- Transactionally resolve the coupled `(gPoly, gGrowth)` obligations of a captured iteration.
Commits ONLY when a consistent pair closes BOTH obligations (trying every matching local
`PolyBounded` hypothesis paired with `dischargeGrowthGoal`, and symmetrically every local growth
bound paired with `dischargePolyBoundedGoal`); otherwise rolls back completely so Aesop retains
full backtracking over `?growth`. -/
private meta def dischargeCapturedGrowthPair (gPoly gGrowth : MVarId) : MetaM Bool := do
  let saved ← saveState
  if ← dischargePolyBoundedGoal gPoly (dischargeGrowthGoal gGrowth) then
    return true
  saved.restore
  if ← dischargeGrowthGoal gGrowth (dischargePolyBoundedGoal gPoly) then
    return true
  saved.restore
  return false

/-- Loop rules inspect only an actual iteration, including reducible wrappers. Arbitrary named
programs must not unfold during loop-rule unification before their certificate children run.
Non-captured rules skip steps that capture the outer input, and eager growth discharge runs only
when `target` has no unassigned metavariables and closes all coupled growth obligations
consistently, preserving full Aesop backtracking otherwise. -/
private meta def applyIterate (predicate rule : Name) (captured : Bool) : TacticM Unit :=
  withMainContext <| Term.withoutErrToSorry <| withoutRecover do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some stmt := Cslib.Tactic.parseEfficiencyStatement? target
      | throwError "expected an encoded-input {predicate} goal"
    unless stmt.predicate == predicate do
      throwError "expected an encoded-input {predicate} goal"
    let some stepCaptures ← iterateStepCaptures? stmt.program
      | throwError "expected a probabilistic iteration"
    if !captured && stepCaptures then
      throwError "iteration step captures outer input; use captured loop rule"
    liftMetaTactic fun goal => do
      let subgoals ← goal.applyConst rule
      let (propGoals, dataGoals) ← subgoals.partitionM fun g =>
        g.withContext do isProp (← g.getType)
      match propGoals with
      | [gCount, gInit, gStep, gPoly, gGrowth] =>
        if !target.hasExprMVar then
          if ← dischargeCapturedGrowthPair gPoly gGrowth then
            let remData ← dataGoals.filterM fun d => return !(← d.isAssigned)
            return [gStep, gCount, gInit] ++ remData
        unless ← gPoly.withContext hasPolyBoundedSource do
          throwError "no polynomial growth bound for captured iteration"
        return [gStep, gCount, gInit, gPoly, gGrowth] ++ dataGoals
      | [gCount, gInit, gStep, gBound] =>
        if !target.hasExprMVar then
          if ← dischargeGrowthGoal gBound then
            let remData ← dataGoals.filterM fun d => return !(← d.isAssigned)
            return [gStep, gCount, gInit] ++ remData
        return [gStep, gCount, gInit, gBound] ++ dataGoals
      | _ => return subgoals

/-- Retain the nonincreasing-state closed iteration alternative at its original priority. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateLength : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterate_of_length_le false

/-- Retain the fixed additive growth closed iteration alternative. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateGrowth : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterate_of_bounded_growth false

/-- Retain captured closed iteration with its polynomial input-dependent growth obligation. -/
@[aesop unsafe 80% tactic (rule_sets := [PPT])]
private meta def pptIterateCaptured : TacticM Unit :=
  applyIterate ``IsPPTOn ``IsPPTOn.iterateWith_of_bounded_growth true

/-- Nonincreasing-state strict oracle iteration. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateLength : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``Internal.oracleIterate_of_length_le false

/-- Constant additive-growth strict oracle iteration. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateGrowth : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``IsOraclePPTOn.iterate_of_bounded_growth false

/-- Captured strict oracle iteration with a polynomially bounded input-dependent growth
allowance. -/
@[aesop unsafe 80% tactic (rule_sets := [OraclePPT])]
private meta def oraclePptIterateCaptured : TacticM Unit :=
  applyIterate ``IsOraclePPTOn ``IsOraclePPTOn.iterateWith_of_bounded_growth true

/-- Unfold parameterized PPT (`IsPPT`, `IsOraclePPT`) to its encoded-input form in the goal and
the hypotheses, and expose bundled `Finite Operation` facts from local `IsOraclePPTOn`
certificates when typeclass synthesis does not already find one. -/
private meta def unfoldOracleParameter : TacticM Unit := withMainContext do
  let parameterized := fun n => n == `Cslib.Probability.IsOraclePPT || n == `Cslib.Probability.IsPPT
  let mut goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.containsConst parameterized then
    let expanded ← deltaExpand target parameterized
    if expanded != target then goal ← goal.replaceTargetDefEq expanded
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let mut type ← if decl.type.hasMVar then instantiateMVars decl.type else pure decl.type
    let mut changed := false
    if type.containsConst parameterized then
      let expanded ← deltaExpand type parameterized
      if expanded != type then
        type := expanded
        changed := true
    if !decl.isLet then
      let reduced? ← goal.withContext do
        let some stmt := Cslib.Tactic.parseEfficiencyStatement? type.consumeMData | return none
        unless stmt.predicate == ``IsPPTOn || stmt.predicate == ``IsOraclePPTOn do return none
        let reducedProg? ← lambdaTelescope stmt.program fun xs body => do
          let b0 := stripBetaAnnotations body
          let some fn := b0.getAppFn.consumeMData.constName? | return none
          if isMatcherCore (← getEnv) fn then
            let b1 ← reduceHeadMatchers b0
            if b1 != b0 then
              return some (← mkLambdaFVars xs b1)
          return none
        let some reducedProg := reducedProg? | return none
        let tyClean := type.consumeMData
        let args := tyClean.getAppArgs
        if args.isEmpty then return none
        let newType := mkAppN tyClean.getAppFn (args.set! (args.size - 1) reducedProg)
        if ← withoutModifyingState (withNewMCtxDepth (isDefEq type newType)) then
          return some newType
        return none
      if let some newType := reduced? then
        type := newType
        changed := true
    if changed then
      goal ← goal.replaceLocalDeclDefEq decl.fvarId type
  let ops ← goal.withContext do
    let mut ops : Array Expr := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let type := (← if decl.type.hasMVar then instantiateMVars decl.type
        else pure decl.type).consumeMData
      if type.isAppOfArity ``IsOraclePPTOn 7 then
        let opType := type.getArg! 0
        let finType ← mkAppM ``Finite #[opType]
        if (← synthInstance? finType).isNone then
          ops := ops.push (← mkAppM ``IsOraclePPTOn.finite_operations #[decl.toExpr])
    pure ops
  for proof in ops do
    let finType ← inferType proof
    let hasNow ← goal.withContext do pure (← synthInstance? finType).isSome
    unless hasNow do
      let (_, next) ← goal.note (← mkFreshUserName `finiteOp) proof
      goal := next
  replaceMainGoal [goal]

/-- Whether `type` is an oracle PPT goal (possibly under binders or conjunctions) whose `List.take`
reply prefixes must not be rewritten by `@[simp]` lemmas such as `Functor.map_map` or
`bind_map_left`. -/
private meta def hasOraclePPTGoal (type : Expr) : Bool :=
  Cslib.Tactic.PolyTime.Internal.hasGoalHead (fun n =>
    n == ``IsOraclePPTOn || n == `Cslib.Probability.IsOraclePPT) type

/-- Whether `type` is any closed or oracle PPT goal (possibly under binders or conjunctions). -/
private meta def hasPPTGoal (type : Expr) : Bool :=
  Cslib.Tactic.PolyTime.Internal.hasGoalHead (fun n =>
    n == ``IsPPTOn || n == `Cslib.Probability.IsPPT ||
    n == ``IsOraclePPTOn || n == `Cslib.Probability.IsOraclePPT) type

/-- Whether a closed `IsPPTOn` goal's program body has a structural combinator head (`bind`,
`map`, `pure`, `iterate`, `ite`, `dite`, `cond`) that structural PPT rules peel without needing
`norm`-priority `simp_all`. -/
private meta def isStructuralClosedPPTGoal (target : Expr) : MetaM Bool := do
  let some stmt := Cslib.Tactic.parseEfficiencyStatement? target.consumeMData | return false
  unless stmt.predicate == ``IsPPTOn do return false
  Cslib.Tactic.PolyTime.Internal.withProgramBody stmt.program fun body => do
    let b := stripBetaAnnotations body
    return b.isAppOf ``Bind.bind || b.isAppOf ``Functor.map || b.isAppOf ``Pure.pure ||
      b.isAppOf ``OracleComp.iterate || b.isAppOf ``ite || b.isAppOf ``dite || b.isAppOf ``cond

/-- `PolyTime` normalization simp skipped on oracle PPT goals, on structural closed PPT goals, and
on closed PPT goals already closed by a local hypothesis or local call, while unmatched closed PPT
leaves and deterministic/arithmetic side goals retain full `norm`-priority normalization. -/
meta def Internal.nonOracleNormSimp : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let target ← instantiateMVars (← input.goal.getType)
    if hasOraclePPTGoal target then
      throwError "oracle PPT goal skips PolyTime simp normalization"
    if hasPPTGoal target then
      if ← isStructuralClosedPPTGoal target then
        throwError "structural PPT goal skips PolyTime simp normalization"
      if ← withoutModifyingState (tryMatchLocalHyp input.goal true false) then
        throwError "matched PPT goal skips PolyTime simp normalization"
      if ← Cslib.Tactic.hasKnownCall pptKnownCallSpec input.goal then
        throwError "known-call PPT goal skips PolyTime simp normalization"
    Aesop.RuleTac.tacticM ``Cslib.Tactic.PolyTime.Internal.polytimeNormSimp input

/-- `PolyTime` fallback simp skipped on oracle PPT goals so charged queries stay intact; on closed
PPT goals it tries `PolyTime`'s definition-preserving `norm` simp (`withEncodingGuard` intact) at
fallback priority first, and falls back to full `polytimeSimpFallback` if that leaves the goal
unchanged. -/
meta def Internal.nonOracleSimpFallback : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let target ← instantiateMVars (← input.goal.getType)
    if hasOraclePPTGoal target then
      throwError "oracle PPT goals preserve query structure"
    if hasPPTGoal target then
      let saved ← saveState
      try
        Aesop.RuleTac.tacticM ``Cslib.Tactic.PolyTime.Internal.polytimeNormSimp input
      catch ex =>
        saved.restore
        rethrowFatal ex
        Aesop.RuleTac.tacticM ``Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback input
    else
      Aesop.RuleTac.tacticM ``Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback input

/-- Guard `PolyTime`'s custom `simp` rules against rewriting PPT goals at `norm` priority and
against rewriting oracle PPT goals during fallback search. -/
private meta def pptPolyTimeEnvironment (env : Environment) : MetaM Environment := do
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let state := ext.getState env
  let normRules ← Cslib.Tactic.PolyTime.Internal.patchUniqueRuleTac state.normRules
    (fun rule => rule.name.name == ``Cslib.Tactic.PolyTime.Internal.polytimeNormSimp)
    ``Internal.nonOracleNormSimp
    "expected one PolyTime norm simp rule"
  let unsafeRules ← Cslib.Tactic.PolyTime.Internal.patchUniqueRuleTac state.unsafeRules
    (fun rule => rule.name.name == ``Cslib.Tactic.PolyTime.Internal.polytimeSimpFallback)
    ``Internal.nonOracleSimpFallback
    "expected one PolyTime fallback simp rule"
  return Cslib.Tactic.modifyLocalScopedState ext env fun s =>
    { s with normRules, unsafeRules }

/-- PPT predicates kept irreducible during search so unification does not unfold machine
realizations when a rule, certificate, or hypothesis fails to match on its arguments. -/
private meta def foldedPPTPredicates : Array Name := #[``IsPPTOn, ``IsOraclePPTOn]

/-- Discharge a remaining non-PPT subgoal created by a structural PPT rule (deterministic
certificate, `PolyBounded`, typeclass instance, or local hypothesis). -/
private meta def dischargeSideGoal (goal : MVarId) : MetaM Bool := do
  if ← goal.isAssigned then return true
  let ty := (← goal.withContext do instantiateMVars (← goal.getType)).consumeMData
  if ty.isAppOf ``Turing.MultiTapeTM.ComputableInPolyTime then
    return ← dischargeDetGoal goal
  if ty.isAppOf ``Turing.MultiTapeTM.PolyBounded then
    return ← dischargePolyBoundedGoal goal
  if (← goal.withContext do isClass? ty).isSome then
    if let some inst ← goal.withContext do synthInstance? ty then
      goal.assign inst
      return true
  if ← goal.withContext do isProp ty then
    return ← tryMatchLocalHyp goal true false
  return false

/-- Run `knownCallRule` on `goal` and commit if an application's subgoals all close cleanly.
When `outHasMVar` is true, require a unique matching application so competing output encodings
remain open for Aesop's joint search. -/
private meta def tryKnownCallFast (knownCallRule : Aesop.RuleTac) (goal : MVarId)
    (outHasMVar : Bool) : MetaM Bool := do
  let saved ← saveState
  try
    let out ← (knownCallRule { (default : Aesop.RuleTacInput) with goal }).run' {}
    if out.applications.isEmpty then
      saved.restore
      return false
    if outHasMVar && out.applications.size > 1 then
      saved.restore
      return false
    for app in out.applications do
      let s1 ← saveState
      app.postState.restore
      let mut allOk := true
      for sg in app.goals do
        unless ← dischargeSideGoal sg.mvarId do
          allOk := false
          break
      if allOk then
        if !(← Aesop.hasSorry (mkMVar goal)) then
          return true
      s1.restore
    saved.restore
    return false
  catch ex =>
    saved.restore
    rethrowFatal ex
    return false

/-- Apply `rule` to `goal` and run `solveSubgoals`, rolling back cleanly on failure or `sorry`. -/
private meta def tryApplyRuleFast (goal : MVarId) (rule : Name)
    (solveSubgoals : List MVarId → MetaM Bool) : MetaM Bool := do
  let saved ← saveState
  try
    let subgoals ← goal.applyConst rule
    if ← solveSubgoals subgoals then
      if !(← Aesop.hasSorry (mkMVar goal)) then
        return true
    saved.restore
    return false
  catch ex =>
    saved.restore
    rethrowFatal ex
    return false

/-- Reduce definitional beta/projection/iota/zeta redexes in `goal`'s target (e.g.
`{ choose := ..., guess := ... }.guess`) without running `@[simp]` lemmas or touching hypotheses,
returning the updated goal when the target changed. -/
private meta def dsimpTargetDef? (goal : MVarId) : MetaM (Option MVarId) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let ctx ← Simp.mkContext (config := { zetaDelta := false }) (simpTheorems := #[])
  let (res, stats) ← Meta.dsimp target ctx
  Meta.Simp.reportDiag stats.diag
  if res == target then return none
  return some (← goal.replaceTargetDefEq res)

/-- Whether `program` (directly or under its leading input lambda) has a non-`Prod`, non-class
structure projection at its head (such as `{ choose := ..., guess := ... }.guess`), so
target-only definitional reduction should run before `fun_prop`. -/
private meta def hasProgramCtorProj (env : Environment) (program : Expr) : Bool :=
  let check (e : Expr) : Bool :=
    let e := Cslib.Tactic.stripLets (stripBetaAnnotations e)
    let isStructProj (structName : Name) (s : Expr) : Bool :=
      if structName == ``Prod || isClass env structName then false
      else
        let s := Cslib.Tactic.stripLets (stripBetaAnnotations s)
        s.isAppOf ``ite || s.isAppOf ``dite || s.isAppOf ``cond ||
          match s.getAppFn.consumeMData.constName? with
          | some fn => env.isConstructor fn
          | none => false
    match e with
    | .proj structName _ s => isStructProj structName s
    | _ => match e.getAppFn.consumeMData with
      | .proj structName _ s => isStructProj structName s
      | .const fn _ => match env.getProjectionFnInfo? fn with
        | some info =>
          let args := e.getAppArgs
          if info.numParams < args.size then
            match env.find? info.ctorName with
            | some (.ctorInfo ci) => isStructProj ci.induct args[info.numParams]!
            | _ => false
          else false
        | none => false
      | _ => false
  if check program then true
  else match (stripBetaAnnotations program) with
    | .lam _ _ b _ => check b
    | _ => false

/-- Bounded structural fast path for `IsPPTOn` and `IsOraclePPTOn` goals before booting Aesop.
Handles local calls (including goals with an unassigned output-encoding metavariable when unique),
named `@[program_certificate]` rules without eager premises, monadic sequencing (`bind_with` /
`map_with`), conditionals (`cond` / `ite`), oracle primitives (`pure`, `sample`, `query_take`),
and `OracleComp.iterate` loops (selecting captured vs non-captured rules directly). Leaves the
state completely untouched on failure so Aesop fallback runs cleanly. -/
private meta partial def pptFastSolve (goal : MVarId) (ranRootFunProp : IO.Ref Bool)
    (isRoot : Bool) (depth : Nat := 24) (allowMVarOut : Bool := true) : MetaM Bool := do
  if depth == 0 then return false
  if ← goal.isAssigned then return true
  let target ← goal.withContext do return (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := Cslib.Tactic.parseEfficiencyStatement? target | return false
  let isOracle := stmt.predicate == ``IsOraclePPTOn
  unless stmt.predicate == ``IsPPTOn || isOracle do return false
  if stmt.inputEncoding?.any (·.hasExprMVar) || stmt.program.hasExprMVar then return false
  let outHasMVar := target.hasExprMVar
  if outHasMVar && !allowMVarOut then return false
  -- 1. Exact local hypothesis (must be unique when output encoding is an unassigned mvar).
  -- At the root when `!outHasMVar`, `withFunPropFastPath` already tried `tryLocalCertificate`.
  if !isRoot || outHasMVar then
    if ← tryMatchLocalHyp goal true outHasMVar then return true
  -- 1b. Reduce top-level constructor/conditional projections (e.g. `{ ... }.guess`) on closed PPT
  -- goals BEFORE `fun_prop`, avoiding wasted `fun_prop` traversals of unreduced structure records.
  if !isOracle && hasProgramCtorProj (← getEnv) stmt.program then
    let savedDef ← saveState
    if let some gDef ← dsimpTargetDef? goal then
      if ← pptFastSolve gDef ranRootFunProp false (depth - 1) allowMVarOut then
        return true
      savedDef.restore
  -- 2. Iteration goals bypass `fun_prop` and select the matching loop theorem directly.
  if let some stepCaptures ← goal.withContext do iterateStepCaptures? stmt.program then
    if outHasMVar then return false
    let tryCapturedIter : MetaM Bool := do
      let rule := if isOracle then ``IsOraclePPTOn.iterateWith_of_bounded_growth
        else ``IsPPTOn.iterateWith_of_bounded_growth
      tryApplyRuleFast goal rule fun subgoals => do
        let propGoals ← subgoals.filterM fun g => g.withContext do isProp (← g.getType)
        let [gCount, gInit, gStep, gPoly, gGrowth] := propGoals | return false
        unless ← pptFastSolve gStep ranRootFunProp false (depth - 1) false do return false
        unless ← dischargeCapturedGrowthPair gPoly gGrowth do return false
        unless ← dischargeDetGoal gCount do return false
        unless ← dischargeDetGoal gInit do return false
        subgoals.allM MVarId.isAssigned
    if stepCaptures then
      return ← tryCapturedIter
    let rules := if isOracle then
        #[``Internal.oracleIterate_of_length_le, ``IsOraclePPTOn.iterate_of_bounded_growth]
      else #[``IsPPTOn.iterate_of_length_le, ``IsPPTOn.iterate_of_bounded_growth]
    if ← rules.anyM fun rule => tryApplyRuleFast goal rule fun subgoals => do
      let propGoals ← subgoals.filterM fun g => g.withContext do isProp (← g.getType)
      let [gCount, gInit, gStep, gBound] := propGoals | return false
      unless ← pptFastSolve gStep ranRootFunProp false (depth - 1) false do return false
      unless ← dischargeGrowthGoal gBound do return false
      unless ← dischargeDetGoal gCount do return false
      unless ← dischargeDetGoal gInit do return false
      subgoals.allM MVarId.isAssigned then
      return true
    if ← goal.withContext hasPolyBoundedSource then
      return ← tryCapturedIter
    return false
  -- 3. Inspect program head once (reducing inline `let`s and pair/tuple matchers via
  -- `reduceHeadMatchers` without unfolding projections, while short-circuiting direct `Bind.bind`
  -- and `Functor.map`).
  let headAction ← goal.withContext do
    Cslib.Tactic.PolyTime.Internal.withProgramBody stmt.program fun body => do
      let body ← reduceHeadMatchers body
      if body.isAppOf ``Bind.bind then
        return some (`bind, if isOracle then ``IsOraclePPTOn.bind_with else ``IsPPTOn.bind_with)
      if isOracle then
        if let some rule ← oracleCertificateForBody? body then return some (`oraclePrim, rule)
        if body.isAppOf ``Functor.map then
          return some (`map, ``IsOraclePPTOn.map_with)
        let env ← getEnv
        let mayReduce ← match body.getAppFn.consumeMData.constName? with
          | some n => pure (!(← isRigidHead env n))
          | none => pure true
        if mayReduce then
          if let some rule ← oracleCertificateForBody? (← whnfR body) then
            return some (`oraclePrim, rule)
        return none
      if body.isAppOf ``Pure.pure then
        return some (`closedPure, ``Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn)
      if body.isAppOf ``Functor.map then
        return some (`map, ``IsPPTOn.map_with)
      return none
  -- 4. Direct bounded `fun_prop` when output encoding is concrete and goal is eligible.
  -- At the root, run `fun_prop` first (and record `ranRootFunProp` so Aesop skips duplicating it).
  -- Below the root, skip `fun_prop` on compound `bind`/`map` nodes so we peel linearly in O(n)
  -- instead of re-traversing failing `do`-block suffixes quadratically.
  let isCompoundSeq := match headAction with
    | some (`bind, _) | some (`map, _) => true
    | _ => false
  let mut isCondCache? : Option Bool := none
  if !outHasMVar && (isRoot || !isCompoundSeq) then
    let mut eligibleForFunProp := true
    if isOracle then
      if (stmt.program.find? (·.isConstOf ``OracleComp.iterate)).isSome then
        eligibleForFunProp := false
      else if headAction.isNone then
        let c ← goal.withContext do
          return (← Cslib.Tactic.withConditionalBody? stmt.program fun _ => pure true).isSome
        isCondCache? := some c
        if c then eligibleForFunProp := false
    if eligibleForFunProp then
      let saved ← saveState
      if isRoot then ranRootFunProp.set true
      try
        let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
          Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary 128).run'
        if rem.isEmpty then
          if !(← Aesop.hasSorry (mkMVar goal)) then
            return true
        saved.restore
      catch ex =>
        saved.restore
        rethrowFatal ex
  -- 5. Structural rules (`pure`, `sample`, `query_take`, `bind`, `map`).
  let solveSubgoal (allowOut : Bool) (sg : MVarId) : MetaM Bool := do
    let sgTy := (← sg.withContext do instantiateMVars (← sg.getType)).consumeMData
    if sgTy.isAppOf ``IsPPTOn then pptFastSolve sg ranRootFunProp false (depth - 1) allowOut
    else dischargeSideGoal sg
  match headAction with
  | some (`oraclePrim, rule) =>
    if ← tryApplyRuleFast goal rule (·.allM (solveSubgoal outHasMVar)) then return true
  | some (`closedPure, rule) =>
    if !outHasMVar then
      if ← tryApplyRuleFast goal rule (·.allM dischargeSideGoal) then return true
  | some (`bind, rule) =>
    if !outHasMVar then
      let ok ← tryApplyRuleFast goal rule fun subgoals => do
        let propGoals ← subgoals.filterM fun g => g.withContext do isProp (← g.getType)
        let [gFirst, gSecond] := propGoals | return false
        unless ← pptFastSolve gFirst ranRootFunProp false (depth - 1) true do return false
        unless ← pptFastSolve gSecond ranRootFunProp false (depth - 1) false do return false
        subgoals.allM MVarId.isAssigned
      if ok then return true
  | some (`map, rule) =>
    if !outHasMVar then
      let ok ← tryApplyRuleFast goal rule fun subgoals => do
        let propGoals ← subgoals.filterM fun g => g.withContext do isProp (← g.getType)
        let [gProg, gFn] := propGoals | return false
        unless ← pptFastSolve gProg ranRootFunProp false (depth - 1) true do return false
        unless ← dischargeDetGoal gFn do return false
        subgoals.allM MVarId.isAssigned
      if ok then return true
  | _ => pure ()
  -- 6. Conditionals (`cond` / `ite`), checked only when no structural head rule applied.
  if !outHasMVar && headAction.isNone then
    let isCond ← match isCondCache? with
      | some b => pure b
      | none => goal.withContext do
        return (← Cslib.Tactic.withConditionalBody? stmt.program fun _ => pure true).isSome
    if isCond then
      let rules := if isOracle then #[``IsOraclePPTOn.cond, ``IsOraclePPTOn.ite]
        else #[``IsPPTOn.cond, ``IsPPTOn.ite]
      let ok ← rules.anyM fun rule => tryApplyRuleFast goal rule fun subgoals => do
        let propGoals ← subgoals.filterM fun g => g.withContext do isProp (← g.getType)
        let [gCond, gYes, gNo] := propGoals | return false
        unless ← dischargeDetGoal gCond do return false
        unless ← pptFastSolve gYes ranRootFunProp false (depth - 1) false do return false
        unless ← pptFastSolve gNo ranRootFunProp false (depth - 1) false do return false
        subgoals.allM MVarId.isAssigned
      if ok then return true
  -- 7. Local routine call (`IsPPTOn.preprocess` / `IsOraclePPTOn.preprocess`).
  let knownRule := if isOracle then oraclePptKnownCall else pptKnownCall
  if ← tryKnownCallFast knownRule goal outHasMVar then return true
  -- 8. Named `@[program_certificate]` rules without eager premises or raw tidy premises.
  if !isOracle then
    let key? ← goal.withContext do observing? (Cslib.Tactic.efficiencyKey target)
    if let some key := key? then
      let env ← getEnv
      let simpleCerts :=
        ((Cslib.Tactic.certificateExt.getState env).getD key #[]).filter (·.2.isEmpty)
      if !simpleCerts.isEmpty then
        let mut solvedCount := 0
        let mut solvedState? : Option Meta.SavedState := none
        let baseState ← saveState
        for (cert, _) in simpleCerts do
          let some info := env.find? cert | continue
          if ← Cslib.Tactic.Realize.PPTCommon.typeHasRawPremise info.type then continue
          baseState.restore
          if ← tryApplyRuleFast goal cert (·.allM (solveSubgoal false)) then
            solvedCount := solvedCount + 1
            if !outHasMVar then return true
            if solvedCount > 1 then
              baseState.restore
              return false
            solvedState? := some (← saveState)
        if let some st := solvedState? then
          st.restore
          return true
        baseState.restore
  return false

/-- Certify a closed or oracle probabilistic program using proved sampling, composition and
deterministic rules. Goals may be `IsPPTOn`, `IsPPT`, `IsOraclePPTOn` or `IsOraclePPT`.

`ppt [f, g]` first unfolds the definitions `f` and `g` in the goal. Like `polytime`, every form
replaces local encoding `let`s by their values and adds the certificates stored in fields of local
structures (`S.encrypt_ppt`, `hA.guess`, …) as local facts. -/
syntax (name := pptTactic) "ppt" (" [" ident,* "]")? : tactic

/-- Whether a prepared PPT goal can enter the pre-Aesop structural fast path. Allows an unassigned
output-encoding metavariable when the input encoding and program are concrete. -/
private meta def pptFastEligible (goal : MVarId) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some stmt := Cslib.Tactic.parseEfficiencyStatement? target | return false
  unless stmt.predicate == ``IsPPTOn || stmt.predicate == ``IsOraclePPTOn do return false
  return !stmt.inputEncoding?.any (·.hasExprMVar) && !stmt.program.hasExprMVar

/-- Whether any non-implementation local declaration in `goal`'s context contains an unassigned
expression metavariable in its type or `let`-value. -/
private meta def lctxHasExprMVar (goal : MVarId) : MetaM Bool := goal.withContext do
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if (← instantiateMVars decl.type).hasExprMVar then return true
      if let some val := decl.value? then
        if (← instantiateMVars val).hasExprMVar then return true
  return false

/-- Try the pre-Aesop structural fast path directly when `pptFastEligible` holds (including goals
with an unassigned output-encoding metavariable and mvar-free local context), falling back cleanly
to `withFunPropFastPath` / Aesop while preserving root `fun_prop` deduplication and failure
hints. -/
private meta def runPPTFastThenFallback (fallback : TacticM Unit) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let goal ← getMainGoal
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    let fastHint ← IO.mkRef (none : Option String)
    let mut ranMVarFast := false
    if !(← lctxHasExprMVar goal) then
      if ← pptFastEligible goal then
        ranMVarFast := true
        let saved ← saveState
        let dummyRan ← IO.mkRef false
        let attemptEnv := Cslib.Tactic.PolyTime.failureHint.setState (← getEnv) (some fastHint)
        let ok ←
          try
            withEnv attemptEnv <| Term.withoutErrToSorry <| withoutRecover do
              if ← pptFastSolve goal dummyRan false 24 true then
                replaceMainGoal []
                pure true
              else
                saved.restore (restoreInfo := true)
                pure false
          catch ex =>
            saved.restore (restoreInfo := true)
            rethrowFatal ex
            pure false
        if ok then return
    try
      fallback
    catch ex =>
      if ranMVarFast then
        if let some outerHint := Cslib.Tactic.PolyTime.failureHint.getState (← getEnv) then
          if (← outerHint.get).isNone then
            if let some msg ← fastHint.get then
              outerHint.set (some msg)
      throw ex
  else
    Cslib.Tactic.PolyTime.Internal.withFunPropFastPath pptFastEligible
      (fun ranRoot => do
        let g ← getMainGoal
        unless ← pptFastSolve g ranRoot true 24 false do
          throwError "PPT structural fast path did not close goal"
        replaceMainGoal [])
      fallback

/-- Elaborate `ppt`: prepare the goal and unfold `IsPPT`/`IsOraclePPT` before and after exposing
structure fields, try a bounded structural and compositional fast path, and fall back to
`[OraclePPT, PPT, PolyTime]` (preserving query syntax) on oracle goals or `[PPT, PolyTime]` on
closed goals (skipping `PolyTime`'s `norm` and fallback `simp_all` on PPT goals). -/
@[tactic pptTactic] meta def evalPPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| ppt [$hints,*]) => hints.getElems
    | _ => #[]
  unfoldOracleParameter
  let preLCtxCount ← withMainContext do return (← getLCtx).numIndices
  Cslib.Tactic.prepareCertificateGoal hints
  if (← getGoals).isEmpty then return
  let postLCtxCount ← withMainContext do return (← getLCtx).numIndices
  if !hints.isEmpty || postLCtxCount != preLCtxCount then
    unfoldOracleParameter
  let oracle := hasOraclePPTGoal (← instantiateMVars (← getMainTarget))
  Cslib.Tactic.PolyTime.Internal.withFailureHint "ppt" <|
      Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo <|
      Cslib.Tactic.withIrreducibleConsts foldedPPTPredicates <|
      Cslib.Tactic.withEncodingGuard <|
      runPPTFastThenFallback do
        Cslib.Tactic.PolyTime.Internal.withPlainRuleCache do
          let env ← pptPolyTimeEnvironment (← getEnv)
          withEnv env do
            if oracle then
              evalTactic (← `(tactic| solve |
                aesop
                  (config :=
                    { terminal := true
                      enableSimp := false
                      assumptionTransparency := .reducible })
                  (rule_sets := [OraclePPT, PPT, PolyTime])))
            else
              evalTactic (← `(tactic| solve |
                aesop
                  (config :=
                    { terminal := true
                      enableSimp := false
                      assumptionTransparency := .reducible })
                  (rule_sets := [PPT, PolyTime])))

end Cslib.Tactic.PPT

end
