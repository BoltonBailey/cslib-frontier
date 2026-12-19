/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.GameHop
public meta import Lean.Elab.Tactic

/-!
# Shared metaprogramming helpers for `GameHop` companion tactics

Common goal parsing, pointwise event-bound reduction to `CloseTo`, symmetry flipping,
`congrArg`-based endpoint rewriting, speculative elaboration, and `using`-list discharge shared by
`until_bad`, `ro_reprogram`, and `hybrid_step`.
-/

public section

namespace Cslib.Tactic.GameHop.Common

/-- Bracketed list or single witness term for `... using ...` clauses in `GameHop` tactics. -/
syntax gameHopUsingArg := ("[" term,* "]") <|> term

end Cslib.Tactic.GameHop.Common

end

public meta section

namespace Cslib.Tactic.GameHop.Common

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.BindChain

/-- Target relation handled by `GameHop` companion tactics. -/
inductive GoalMode where
  /-- Exact `PMF` equality `L = R`. -/
  | eqPMF (T : Expr)
  /-- Nonnegative-real advantage bound `Game.advantage L R ≤ B`. -/
  | advNNReal
  /-- Real-coerced advantage bound `(Game.advantage L R : ℝ) ≤ B`. -/
  | advReal
  /-- All-events closeness bound `CloseTo L R B`. -/
  | closeTo (α : Expr)

/-- Decomposed relational or equality goal on two `PMF` / `Game` endpoints. -/
structure ParsedGoal where
  /-- Recognized goal relation. -/
  mode : GoalMode
  /-- Left-hand distribution or game. -/
  lhs : Expr
  /-- Right-hand distribution or game. -/
  rhs : Expr
  /-- Upper bound expression (`none` for `.eqPMF`). -/
  bound? : Option Expr

/-- Extract the bound expression of a non-equality `ParsedGoal`. -/
def ParsedGoal.bound! (info : ParsedGoal) : MetaM Expr :=
  match info.bound? with
  | some b => pure b
  | none => throwError "GameHop.Common: expected a bounded goal"

/-- Unfold reducible game/experiment advantage abbreviations. -/
def expandGameAbbrevs (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``Cslib.Crypto.Encryption.advantage || n == ``Cslib.Crypto.Experiment.advantage

/-- Check definitional equality at reducible + instance transparency without leaking mvars. -/
def defEqInst (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq a b

/-- Parse a `Game.advantage`, `(Game.advantage : ℝ)`, `CloseTo`, or (when `allowEqPMF := true`)
`PMF` equality proposition into a `ParsedGoal`. -/
def parseGoal? (prop : Expr) (allowEqPMF : Bool := false) : MetaM (Option ParsedGoal) := do
  let p := (← expandGameAbbrevs prop).cleanupAnnotations
  if allowEqPMF && p.isAppOfArity ``Eq 3 then
    let a := p.getAppArgs
    if (← whnfR a[0]!).isAppOf ``PMF then
      return some { mode := .eqPMF a[0]!, lhs := a[1]!, rhs := a[2]!, bound? := none }
  if p.isAppOfArity ``CloseTo 4 then
    let a := p.getAppArgs
    return some { mode := .closeTo a[0]!, lhs := a[1]!, rhs := a[2]!, bound? := some a[3]! }
  if p.isAppOfArity ``LE.le 4 then
    let a := p.getAppArgs
    let lhsLe := a[2]!.cleanupAnnotations; let rhsLe := a[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      let g := lhsLe.getAppArgs
      return some { mode := .advNNReal, lhs := g[0]!, rhs := g[1]!, bound? := some rhsLe }
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inn := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inn.isAppOfArity ``Game.advantage 2 then
        let g := inn.getAppArgs
        return some { mode := .advReal, lhs := g[0]!, rhs := g[1]!, bound? := some rhsLe }
  return none

/-- Unfold `Encryption.advantage` / `Experiment.advantage` or reduce a pointwise `PMF` bound
`μ a ≤ ν a + B` (when `allowCloseTo := true`) into a `ParsedGoal`. -/
def prepareGoal (tacticName : String) (goal : MVarId) (allowEqPMF : Bool := false)
    (allowCloseTo : Bool := true) : MetaM (MVarId × ParsedGoal) := goal.withContext do
  let orig ← instantiateMVars (← goal.getType)
  let unfolded ← expandGameAbbrevs orig
  let curGoal ← if unfolded != orig then goal.replaceTargetDefEq unfolded else pure goal
  if let some info ← parseGoal? unfolded allowEqPMF then
    if allowCloseTo || !(match info.mode with | .closeTo _ => true | _ => false) then
      return (curGoal, info)
  let p := unfolded.cleanupAnnotations
  if allowCloseTo && p.isAppOfArity ``LE.le 4 then
    let a := p.getAppArgs
    let lhsLe := a[2]!.cleanupAnnotations; let rhsLe := a[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``DFunLike.coe 6 && rhsLe.isAppOfArity ``HAdd.hAdd 6 then
      let ha := rhsLe.getAppArgs
      let r1 := ha[4]!.cleanupAnnotations; let B := ha[5]!
      if r1.isAppOfArity ``DFunLike.coe 6 then
        let lA := lhsLe.getAppArgs; let rA := r1.getAppArgs
        let fL := (← whnfR lA[0]!).cleanupAnnotations; let fR := (← whnfR rA[0]!).cleanupAnnotations
        if fL.isAppOfArity ``PMF 1 && fR.isAppOfArity ``PMF 1 &&
            (← defEqInst fL.getAppArgs[0]! fR.getAppArgs[0]!) &&
            (← defEqInst lA[5]! rA[5]!) then
          let (α, μ, ν, pt) := (fL.getAppArgs[0]!, lA[4]!, rA[4]!, lA[5]!)
          let ctTy ← mkAppOptM ``CloseTo #[some α, some μ, some ν, some B]
          let ctM ← mkFreshExprSyntheticOpaqueMVar ctTy (← curGoal.getTag)
          let setPt ← mkAppOptM ``Singleton.singleton
            #[some α, some (← mkAppM ``Set #[α]), none, some pt]
          let hL ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[μ, pt]
          let hR ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[ν, pt]
          let addFn ← withLocalDeclD `_x (mkConst ``ENNReal) fun x =>
            mkLambdaFVars #[x] (mkApp6 rhsLe.getAppFn ha[0]! ha[1]! ha[2]! ha[3]! x B)
          let hEq ← mkCongr (← mkCongrArg (mkApp2 p.getAppFn a[0]! a[1]!) hL)
            (← mkCongrArg addFn hR)
          curGoal.assign (← mkEqMP hEq (mkApp ctM setPt))
          return (ctM.mvarId!, { mode := .closeTo α, lhs := μ, rhs := ν, bound? := some B })
  let eqPart := if allowEqPMF then "`PMF` equality, " else ""
  let ctPart := if allowCloseTo then ", or `CloseTo`" else ""
  throwError "{tacticName}: expected a {eqPart}`Game.advantage`, `(Game.advantage : ℝ)`, \
    `Encryption.advantage`, `Experiment.advantage`{ctPart} goal{indentExpr orig}"

/-- Rebuild the goal proposition for `(mode, L, R, B?)`. -/
def rebuildGoalProp (mode : GoalMode) (L R : Expr) (B? : Option Expr) : MetaM Expr :=
  match mode, B? with
  | .eqPMF T, _ => mkAppOptM ``Eq #[some T, some L, some R]
  | .advNNReal, some B => do mkAppM ``LE.le #[← mkAppM ``Game.advantage #[L, R], B]
  | .advReal, some B => do
    mkAppM ``LE.le #[mkApp (mkConst ``NNReal.toReal) (← mkAppM ``Game.advantage #[L, R]), B]
  | .closeTo α, some B => mkAppOptM ``CloseTo #[some α, some L, some R, some B]
  | _, _ => throwError "GameHop.Common: internal error rebuilding goal"

/-- Flip `L` and `R` in `goal` via `Game.advantage_comm` or `CloseTo.symm`. -/
def flipGoal (goal : MVarId) (info : ParsedGoal) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let g' ← mkFreshExprSyntheticOpaqueMVar
      (← rebuildGoalProp info.mode info.rhs info.lhs info.bound?) (← goal.getTag)
    let prf ← match info.mode with
      | .eqPMF _ => throwError "GameHop.Common.flipGoal: unsupported equality goal"
      | .advNNReal =>
        mkAppM ``Eq.trans_le #[← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs], g']
      | .advReal =>
        let hc ← mkCongrArg (mkConst ``NNReal.toReal)
          (← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs])
        mkAppM ``Eq.trans_le #[hc, g']
      | .closeTo _ => mkAppM ``CloseTo.symm #[g']
    goal.assign prf
    return (g'.mvarId!, { info with lhs := info.rhs, rhs := info.lhs })

/-- Rewrite `(lhs, rhs)` of `goal` to `(L', R')` using optional equality proofs `hL?`, `hR?`. -/
def replaceGoalSides (goal : MVarId) (info : ParsedGoal) (L' R' : Expr)
    (hL? hR? : Option Expr) : MetaM (MVarId × ParsedGoal) := goal.withContext do
  if hL?.isNone && hR?.isNone then return (goal, info)
  let origProp ← instantiateMVars (← goal.getType)
  let curProp ← rebuildGoalProp info.mode info.lhs info.rhs info.bound?
  let newProp ← rebuildGoalProp info.mode L' R' info.bound?
  let mut hAcc? : Option Expr := none
  if origProp != curProp then
    hAcc? := some (← castEqProof origProp curProp (← mkEqRefl curProp))
  let mkSideStep (old new h : Expr) (isLeft : Bool) : MetaM Expr := do
    let ty ← inferType old; let u ← getLevel ty
    let ctx ← withLocalDeclD `_S ty fun x => do
      let (l, r) := if isLeft then (x, info.rhs) else (L', x)
      mkLambdaFVars #[x] (← rebuildGoalProp info.mode l r info.bound?)
    return mkApp6 (mkConst ``congrArg [u, .succ .zero])
      ty (mkSort .zero) old new ctx (← castEqProof old new h)
  if let some hL := hL? then
    let midProp ← rebuildGoalProp info.mode L' info.rhs info.bound?
    hAcc? ← chainEqOpt origProp midProp hAcc? (some (← mkSideStep info.lhs L' hL true))
  if let some hR := hR? then
    hAcc? ← chainEqOpt origProp newProp hAcc? (some (← mkSideStep info.rhs R' hR false))
  let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
  return (← goal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal),
    { info with lhs := L', rhs := R' })

/-- Normalize `lhs` and `rhs` heads via `BindChain.normalizeBindHead`, updating `goal`. -/
def normalizeGoalHeads (goal : MVarId) (info : ParsedGoal) (preserveMap : Bool := false) :
    MetaM (MVarId × ParsedGoal) := goal.withContext do
  let (lNorm, hl?) ← normalizeBindHead info.lhs (preserveMap := preserveMap)
  let (rNorm, hr?) ← normalizeBindHead info.rhs (preserveMap := preserveMap)
  replaceGoalSides goal info lNorm rNorm hl? hr?

/-- Run a speculative `TacticM` action, restoring state and messages on failure or logged error. -/
def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α) :
    TacticM (Option α) := do
  let saved ← saveState; let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
  try
    let res ← Term.withoutErrToSorry act
    let probeMsgs ← Core.getMessageLog
    if probeMsgs.hasErrors || !(← check res) then
      saved.restore; Core.setMessageLog savedMsgs; return none
    Core.setMessageLog (savedMsgs ++ probeMsgs); return some res
  catch _ =>
    saved.restore; Core.setMessageLog savedMsgs; return none

/-- Speculatively elaborate `stx` against expected type `ty`, rejecting errors, `sorry`, or
dangling metavariables. -/
def tryElabExpected? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  runCleanProbe?
    (fun e => do
      let tyI ← instantiateMVars ty
      return !e.hasSorry && !tyI.hasSorry && !e.hasExprMVar && !tyI.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars v

/-- Try closing any of `goals` using `usingStxs` in order-independent fashion. Returns the
remaining unsolved goals. -/
def dischargeWithUsing (goals : List MVarId) (usingStxs : Array Syntax) :
    TacticM (List MVarId) := do
  if usingStxs.isEmpty then return goals
  let mut rem := goals
  for uStx in usingStxs do
    let mut matched := false; let mut nextRem : List MVarId := []
    for g in rem do
      if matched then nextRem := nextRem ++ [g]; continue
      let ok ← g.withContext do
        if let some prf ← tryElabExpected? uStx (← instantiateMVars (← g.getType)) then
          g.assign prf; return true
        return false
      if ok then matched := true else nextRem := nextRem ++ [g]
    rem := nextRem
  return rem

/-- Try closing a simple side-condition or bound goal automatically (mvar RHS, definitional
equality, `assumption`, `le_rfl`, `rfl`, `zero_le`, `ring1`, `push_cast; ring1`, `ac_rfl`,
`decide`). -/
def tryAutoCloseBound (g : MVarId) : TacticM Bool := g.withContext do
  let p := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if p.isAppOfArity ``LE.le 4 then
    let lhs := p.getAppArgs[2]!; let rhs := p.getAppArgs[3]!
    let rhsU := if rhs.isAppOfArity ``NNReal.toReal 1 then rhs.getAppArgs[0]! else rhs
    if rhs.isMVar && (← withReducibleAndInstances (isDefEq rhs lhs)) then
      g.assign (← mkAppM ``le_refl #[lhs]); return true
    if rhsU.isMVar && rhs != rhsU then return false
    if ← defEqInst lhs rhs then g.assign (← mkAppM ``le_refl #[lhs]); return true
  if let some (_, l, r) := p.eq? then
    if ← defEqInst l r then g.assign (← mkEqRefl l); return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [g]
      evalTactic (← `(tactic|
        first
        | assumption
        | exact le_rfl
        | exact rfl
        | exact zero_le _
        | (apply le_of_eq; first | ring1 | (push_cast; ring1) | ac_rfl)
        | decide))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

/-- Extract the array of witness terms from an optional `gameHopUsingArg` syntax node. -/
def extractUsingArray (stx? : Option (TSyntax ``gameHopUsingArg)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(gameHopUsingArg| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(gameHopUsingArg| $t:term) => return #[t.raw]
  | _ => throwUnsupportedSyntax

end Cslib.Tactic.GameHop.Common

end
