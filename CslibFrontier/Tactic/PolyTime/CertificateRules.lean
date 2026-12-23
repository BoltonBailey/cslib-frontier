/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.PolyTime.Init

/-!
# Runtime certificate and local-call Aesop rule matchers

Provides the runtime `Aesop.RuleTac` matchers used by `polytime`, `ppt`, and `logspace`
(`applyCertificates`, `applyKnownCall`, `hasKnownCall`, `applyScanWithLocalCallback`, and
`solveTagged`). Separated from `CslibFrontier.Tactic.PolyTime.Init` so modules that only register
`@[program_certificate]` theorems do not pull in `CslibFrontier.Tactic.LogSpace.Init`.

## Main definitions

* `Cslib.Tactic.solveTagged`: discharge a tagged premise in its certificate rule-set family.
* `Cslib.Tactic.applyCertificates`: expose registered `@[program_certificate]` matches as Aesop
  alternatives.
* `Cslib.Tactic.KnownCallSpec`: named composition metadata for supplied routine certificates.
* `Cslib.Tactic.applyKnownCall` / `Cslib.Tactic.hasKnownCall`: match and compose local routine
  certificates through tuple-exposing argument preparation.
* `Cslib.Tactic.applyScanWithLocalCallback`: guide list-scan certificates using supplied callbacks.
-/

public meta section

open Lean Meta Elab Tactic

namespace Cslib.Tactic

/-- Solve the goal tagged `name`, or else one whose tag ends in `name` as for `case`, by proof
search in its certificate family: `LogSpace` for logspace, `PPT` and `PolyTime` for PPT,
and `PolyTime` otherwise. -/
def solveTagged (name : Name) : TacticM Unit := do
  let goals ← getGoals
  let some goal ← (do
      if let some goal ← goals.findM? fun goal => return (← goal.getTag) == name then
        return some goal
      goals.findM? fun goal => return name.isSuffixOf (← goal.getTag))
    | throwError "no goal named `{name}`"
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let isPPTGoal :=
    target.isAppOf `Cslib.Probability.IsPPTOn || target.isAppOf `Cslib.Probability.IsPPT
  let tactic ← if isPPTGoal then
    `(tactic| solve |
      aesop
        (config :=
          { terminal := true, enableSimp := false, assumptionTransparency := .reducible })
        (rule_sets := [PPT, PolyTime]))
  else if target.isAppOf `Turing.MultiTapeTM.ComputableInLogSpace then
    `(tactic| solve |
      aesop (config := { terminal := true, enableSimp := false })
        (rule_sets := [LogSpace]))
  else
    `(tactic| solve |
      aesop
        (config :=
          { terminal := true, enableSimp := false, assumptionTransparency := .reducible })
        (rule_sets := [PolyTime]))
  let remaining ← evalTacticAt tactic goal
  unless remaining.isEmpty do throwError "proof search did not discharge `{name}`"
  -- Nested tactic elaboration can recover an error by admitting its goal. Reject that candidate
  -- before Aesop records it as a successful certificate application.
  if ← Aesop.hasSorry (mkMVar goal) then
    throwError "proof search did not discharge `{name}`"
  setGoals (goals.filter (· != goal))

/-- Preserve premise names even when Lean's `apply` gives a lone remaining goal its parent's
tag. The applied proof records the actual argument metavariables, including inferred ones. -/
private def tagPremises (goal : MVarId) (certificate : Name) (goals : List MVarId) :
    MetaM Unit := do
  let some proof ← getExprMVarAssignment? goal
    | throwError "the certificate did not assign its goal"
  let names ← forallTelescope (← getConstInfo certificate).type fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let parent ← goal.getTag
  for name in names, argument in proof.getAppArgs do
    if let .mvar premise := argument then
      if goals.contains premise then premise.setTag (appendTag parent name)

/-- Apply a named certificate and preserve its remaining premise names. -/
private def applyNamedCertificate (goal : MVarId) (certificate : Name) : MetaM (List MVarId) := do
  let goals ← goal.applyConst certificate
  tagPremises goal certificate goals
  return goals

/-- Expose every matching named certificate as an Aesop alternative. Eager premises are solved
before exposing the remaining obligations, while different certificates keep independent
metavariable assignments until the surrounding proof search has also succeeded. -/
def applyCertificates (predicate : Name) : Aesop.RuleTac := fun input => input.goal.withContext do
  let target := (← instantiateMVars (← input.goal.getType)).consumeMData
  unless target.isAppOf predicate do throwError "expected an efficiency goal for {predicate}"
  let key ← efficiencyKey target
  let initial ← saveState
  let mut applications := #[]
  for (certificate, eager) in (certificateExt.getState (← getEnv)).getD key #[] do
    try
      let goals ← (Lean.Elab.Tactic.run input.goal <|
          Term.withoutErrToSorry <| withoutRecover do
        liftMetaTactic fun goal => applyNamedCertificate goal certificate
        eager.forM solveTagged).run'
      if ← Aesop.hasSorry (mkMVar input.goal) then
        throwError "certificate application contains an admitted premise"
      let goals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
      applications := applications.push {
        goals
        postState := ← saveState
        scriptSteps? := none
        successProbability? := none }
    catch _ => pure ()
    finally initial.restore
  if applications.isEmpty then throwError "no certificate for `{key.program}` applies"
  return ⟨applications⟩

/-- Apply a rule with known arguments, leaving all remaining hypotheses as goals. -/
private def applyWithArguments (rule : Name) (arguments : Array (Name × Expr)) : TacticM Unit := do
  let mut proof ← mkConstWithFreshMVarLevels rule
  let mut type ← inferType proof
  while let .forallE name domain body _ := type do
    let arg ← match arguments.find? (fun argument => argument.1 == name) with
      | some (_, value) => pure value
      | none => mkFreshExprMVar domain
    unless ← isDefEq (← inferType arg) domain do throwError "argument type mismatch"
    proof := mkApp proof arg
    type := body.instantiate1 arg
    if name == arguments.back!.1 then
      let goal ← getMainGoal
      let goals ← goal.apply proof
      tagPremises goal rule goals
      replaceMainGoal goals
      return
  throwError "argument not found"

/-- Expose tuple components before higher-order unification matches a subroutine call. -/
private partial def prepareArgument (domain type : Expr) : MetaM Expr := do
  let type ← whnf type
  if type.isAppOf ``Prod then
    let args := type.getAppArgs
    let left ← prepareArgument domain args[0]!
    let right ← prepareArgument domain args[1]!
    withLocalDeclD `input domain fun input => do
      mkLambdaFVars #[input] (← mkAppM ``Prod.mk #[mkApp left input, mkApp right input])
  else
    mkFreshExprMVar (← mkArrow domain type)

/-- Named metadata for applying a supplied routine certificate through a composition theorem. -/
structure KnownCallSpec where
  /-- Efficiency predicate shared by the goal and the supplied certificate. -/
  predicate : Name
  /-- The theorem that composes a prepared argument with the supplied routine. -/
  compositionRule : Name
  /-- Binder of the prepared argument in `compositionRule`. -/
  argumentBinder : Name
  /-- Binder of the supplied routine certificate in `compositionRule`. -/
  certificateBinder : Name

/-- Try to compose one local certificate `decl` with `goal` via `spec`, returning the remaining
subgoals on success. Caller must save and restore state around each candidate. -/
private def tryApplyKnownCallDecl (spec : KnownCallSpec) (goal : MVarId)
    (target domain program : Expr) (decl : LocalDecl) (certifiedDomain certified : Expr) :
    MetaM (List MVarId) := do
  let goals ← (Lean.Elab.Tactic.run goal <|
      Term.withoutErrToSorry <| withoutRecover do
    let argument ← prepareArgument domain certifiedDomain
    let composed ← withLocalDeclD `input domain fun input =>
      mkLambdaFVars #[input] (mkApp certified (mkApp argument input))
    unless ← isDefEq (← withReducible (reduce composed)) program do
      throwError "the certificate does not match this call"
    let argument ← instantiateMVars argument
    let idArg := mkLambda `x .default domain (mkBVar 0)
    if !argument.hasExprMVar && (← withReducible (isDefEq argument idArg)) then
      unless ← withReducible (isDefEq decl.type target) do
        throwError "the certificate encoding does not match this call"
      goal.assign decl.toExpr
      replaceMainGoal []
    else
      applyWithArguments spec.compositionRule
        #[(spec.argumentBinder, argument), (spec.certificateBinder, decl.toExpr)]
      if ← (← getGoals).anyM (fun subgoal => do isDefEq (← subgoal.getType) target) then
        throwError "composition made no progress").run'
  if ← Aesop.hasSorry (mkMVar goal) then
    throwError "routine application contains an admitted premise"
  return goals

/-- Collect non-implementation local declarations whose type parses as `spec.predicate` with an
explicit encoded-input domain. -/
private def knownCallCandidates (spec : KnownCallSpec) :
    MetaM (Array (LocalDecl × Expr × Expr)) := do
  let mut candidates := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some stmt := parseEfficiencyStatement? decl.type | continue
    if stmt.predicate != spec.predicate then continue
    let some certifiedDomain := stmt.domain? | continue
    candidates := candidates.push (decl, certifiedDomain, stmt.program)
  return candidates

/-- Apply local routine certificates through a composition rule, exposing tuple arguments.
The shared statement parser selects the programs and domains; named rule binders select the
prepared argument and certificate. Each candidate retains separate assignments and leaves
argument preparation to the surrounding proof search, so other obligations can constrain its
encoding. -/
def applyKnownCall (spec : KnownCallSpec) : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let target := (← instantiateMVars (← input.goal.getType)).consumeMData
    let targetStatement ← parseEfficiencyStatement target
    unless targetStatement.predicate == spec.predicate do
      throwError "expected an efficiency goal for {spec.predicate}"
    let some domain := targetStatement.domain?
      | throwError "efficiency predicate `{spec.predicate}` has no encoded-input domain"
    let program := targetStatement.program
    if program.hasExprMVar then throwError "the called program is not determined"
    let candidates ← knownCallCandidates spec
    if candidates.isEmpty then throwError "no applicable local routine certificate"
    let head ← lambdaTelescope (← Core.betaReduce (← etaExpand program)) fun _ body =>
      pure body.getAppFn
    let initial ← saveState
    let mut applications := #[]
    for (decl, certifiedDomain, certified) in candidates do
      let called ← lambdaTelescope (← Core.betaReduce (← etaExpand certified)) fun _ body =>
        pure body.getAppFn
      unless called == head do continue
      try
        let goals ← tryApplyKnownCallDecl spec input.goal target domain program decl
          certifiedDomain certified
        let goals ← goals.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
        applications := applications.push {
          goals
          postState := ← saveState
          scriptSteps? := none
          successProbability? := none }
      catch _ => pure ()
      finally initial.restore
    if applications.isEmpty then throwError "no applicable local routine certificate"
    return ⟨applications⟩

/-- Test whether at least one local routine certificate applies to `goal` under `spec`, sharing
the exact matcher of `applyKnownCall` while returning on the first match without retaining Aesop
subgoals or states. -/
def hasKnownCall (spec : KnownCallSpec) (goal : MVarId) : MetaM Bool :=
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some targetStatement := parseEfficiencyStatement? target | return false
    unless targetStatement.predicate == spec.predicate do return false
    let some domain := targetStatement.domain? | return false
    let program := targetStatement.program
    if program.hasExprMVar then return false
    let candidates ← knownCallCandidates spec
    if candidates.isEmpty then return false
    let head ← lambdaTelescope (← Core.betaReduce (← etaExpand program)) fun _ body =>
      pure body.getAppFn
    let initial ← saveState
    for (decl, certifiedDomain, certified) in candidates do
      let called ← lambdaTelescope (← Core.betaReduce (← etaExpand certified)) fun _ body =>
        pure body.getAppFn
      unless called == head do continue
      let matched ← try
        discard <| tryApplyKnownCallDecl spec goal target domain program decl
          certifiedDomain certified
        pure true
      catch _ => pure false
      finally initial.restore
      if matched then return true
    return false

/-- Apply a scan through each matching supplied callback before checking its list. Argument
preparation must prove the callback's exact encoding contract. Each application is independent;
ordinary certificate lookup remains a separate fallback if a later obligation rejects it. -/
def applyScanWithLocalCallback (call : KnownCallSpec)
    (certificate : Name) : Aesop.RuleTac := fun input =>
  input.goal.withContext do
    let initial ← saveState
    let mut applications := #[]
    try
      let goals ← applyNamedCertificate input.goal certificate
      let some callback ← goals.findM? fun goal => return (`htest).isSuffixOf (← goal.getTag)
        | throwError "scan has no callback premise"
      let knownCalls ← applyKnownCall call { input with goal := callback }
      for matched in knownCalls.applications do
        try
          matched.postState.restore
          let remaining ← (Lean.Elab.Tactic.run input.goal <|
              Term.withoutErrToSorry <| withoutRecover do
            setGoals (matched.goals.toList.map (·.mvarId))
            evalTactic (← `(tactic| all_goals solve |
              aesop
                (config :=
                  { terminal := true, enableSimp := false, assumptionTransparency := .reducible })
                (rule_sets := [PolyTime])))
            if ← Aesop.hasSorry (mkMVar callback) then
              throwError "callback preparation contains an admitted premise"
            setGoals (← goals.filterM fun goal => return !(← goal.isAssigned))
            solveTagged `hlist).run'
          if ← Aesop.hasSorry (mkMVar input.goal) then
            throwError "scan application contains an admitted premise"
          applications := applications.push {
            goals := ← remaining.toArray.mapM (Aesop.mvarIdToSubgoal input.goal)
            postState := ← saveState
            scriptSteps? := none
            successProbability? := none }
        catch _ => pure ()
        finally initial.restore
    catch _ => pure ()
    finally initial.restore
    if applications.isEmpty then throwError "no supplied callback guides this scan"
    return ⟨applications⟩

end Cslib.Tactic
