/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.CertificatePreparation
public import CslibFrontier.Tactic.OptionMatch
public import CslibFrontier.Tactic.SumMatch

/-!
# Shared meta-level utilities for `realize_ppt` and `realize_oracle_ppt`

Provides the shared syntax-directed lowering infrastructure used by both
`CslibFrontier.Tactic.RealizePPT` and `CslibFrontier.Tactic.RealizeOraclePPT`: judgment descriptors
(`PredSpec`), irrefutable product/structure match flattening, non-zeta normalization, `let` peeling
and `preprocess`/`comp'` sharing, local certificate and `@[fun_prop]` head-constant dispatch, and
oracle `Sum.elim` lowering.

## Main definitions

* `Cslib.Tactic.Realize.PPTCommon.PredSpec`, `oraclePPTSpec`, `pptSpec`, `polyTimeSpec`: judgment
  argument layouts for `IsOraclePPTOn`, `IsPPTOn`, and `ComputableInPolyTime`.
* `Cslib.Tactic.Realize.PPTCommon.flattenStructMatches`, `normNoZeta`, `prepareAndNormalizeGoal`:
  goal and hypothesis normalizers preserving `let` bindings for sharing.
* `Cslib.Tactic.Realize.PPTCommon.peelOrShareLet`, `applyCertWithArg`, `applyThmProgFirst`,
  `tryLocalCall`, `tryFunPropHead`, `tryOracleSumElim`: shared syntax-directed lowering steps.
-/

public meta section

namespace Cslib.Tactic.Realize.PPTCommon

open Lean Meta Elab Tactic

/-- Type expression `List Bool` used when creating fresh encoding metavariables. -/
def listBoolTy : Expr :=
  mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)

/-- Run `act`, restoring the `MetaM` state on non-fatal failure and returning whether it
succeeded. -/
def tryMeta (act : MetaM Unit) : MetaM Bool := do
  let saved ← saveState
  try act; return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

/-- Reduce beta/eta/iota/projection redexes (including constructor-applied matchers exposed by
unfolding) while preserving `let` bindings for sharing. -/
def normNoZeta (e : Expr) : MetaM Expr := do
  let cfg : Simp.Config :=
    { zeta := false, zetaDelta := false, zetaHave := false, letToHave := true, decide := false }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
  return res.expr

/-- Replace `goal`'s target with `t'` when `t' != t` and the two are definitionally equal. -/
def replaceTargetIfDefEq (goal : MVarId) (t t' : Expr) : MetaM MVarId := do
  if t' != t then
    if ← withNewMCtxDepth (isDefEq t t') then return ← goal.replaceTargetDefEq t'
  return goal

/-- Allocate a fresh metavariable of type `ty`, solve it with `recSolve`, and instantiate it. -/
def solveMVar (recSolve : MVarId → MetaM Unit) (ty : Expr) : MetaM Expr := do
  let mv ← mkFreshExprMVar ty
  recSolve mv.mvarId!
  instantiateMVars mv

/-- Transform the main goal target and all non-`let` local hypotheses in place via defeq
replacement. -/
def mapGoalAndCertHyps (f : Expr → MetaM Expr) : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  goal ← replaceTargetIfDefEq goal t (← f t)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    let ty' ← f ty
    if ty' != ty then
      if ← withNewMCtxDepth (isDefEq ty ty') then
        goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  replaceMainGoal [goal]

/-- Flatten one irrefutable match step on `Prod` or any single-constructor non-dependent
structure (`enc_structure`, `dec_structure`, etc.). -/
private def structMatchStep? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  let env ← getEnv
  if let some (.str structName "casesOn") := e.getAppFn.constName? then
    if isStructure env structName then
      let numParams := match env.find? structName with
        | some (.inductInfo ind) => ind.numParams
        | _ => 0
      let args := e.getAppArgs
      if args.size == numParams + 3 then
        if ← lambdaTelescope args[numParams]! fun xs b =>
            pure (xs.size == 1 && !b.containsFVar xs[0]!.fvarId!) then
          let projs? ← (getStructureInfo env structName).fieldNames.mapM fun f =>
            observing? (mkProjection args[numParams + 1]! f)
          if projs?.all Option.isSome then
            let rhs := (mkAppN args[numParams + 2]! (projs?.filterMap id)).headBeta
            if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size == 1 && m.remaining.isEmpty do return none
  unless ← lambdaTelescope m.motive fun xs b =>
      pure (!xs.any fun x => b.containsFVar x.fvarId!) do return none
  let mut changed := false
  let mut newDiscrs := #[]
  for d in m.discrs do
    let dTy ← whnfR (← inferType d)
    if let some structName := dTy.getAppFn.constName? then
      if isStructure env structName && !(← isProp dTy) then
        let vals? ← (getStructureFields env structName).mapM fun f => observing? (mkProjection d f)
        if vals?.all Option.isSome then
          let ctor := getStructureCtor env structName
          let ctorApp := mkAppN (mkConst ctor.name dTy.getAppFn.constLevels!)
            (dTy.getAppArgs ++ vals?.filterMap id)
          if ← withNewMCtxDepth (isDefEq d ctorApp) then
            newDiscrs := newDiscrs.push ctorApp
            changed := true
            continue
    newDiscrs := newDiscrs.push d
  unless changed do return none
  if let .reduced res ← reduceMatcher? { m with discrs := newDiscrs }.toExpr then
    let rhs := res.headBeta
    if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  return none

/-- Flatten irrefutable matches on `Prod` and single-constructor structures without zeta-reducing
`let` bindings. -/
def flattenStructMatches (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let hasMatch := (e.find? fun
    | .const (.str s "casesOn") _ => isStructure env s
    | .const (.str _ s) _ => s.startsWith "match_"
    | _ => false).isSome
  unless hasMatch do return e
  let cfg : Simp.Config :=
    { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
    (methods := { pre := fun s => return match ← structMatchStep? s with
      | some r => .visit r | none => .continue })
  return res.expr

/-- Descriptor for one complexity judgment lowered by `realize_ppt` and `realize_oracle_ppt`. -/
structure PredSpec where
  /-- Predicate constant name (`IsOraclePPTOn`, `IsPPTOn`, or `ComputableInPolyTime`). -/
  pred : Name
  /-- Total number of arguments to `pred`. -/
  arity : Nat
  /-- Index of the program argument. -/
  progIdx : Nat
  /-- Index of the input domain type. -/
  domIdx : Nat
  /-- Index of the output type. -/
  outTyIdx : Nat
  /-- Index of the input encoding. -/
  encInIdx : Nat
  /-- Index of the output encoding. -/
  encOutIdx : Nat
  /-- Composition/preprocessing theorem (`preprocess` or `comp'`). -/
  compRule : Name

/-- Judgment descriptor for `IsOraclePPTOn`. -/
def oraclePPTSpec : PredSpec :=
  ⟨`Cslib.Probability.IsOraclePPTOn, 7, 6, 1, 2, 4, 5, `Cslib.Probability.IsOraclePPTOn.preprocess⟩

/-- Judgment descriptor for `IsPPTOn`. -/
def pptSpec : PredSpec :=
  ⟨`Cslib.Probability.IsPPTOn, 5, 4, 0, 1, 2, 3, `Cslib.Probability.IsPPTOn.preprocess⟩

/-- Judgment descriptor for `ComputableInPolyTime`. -/
def polyTimeSpec : PredSpec :=
  ⟨`Turing.MultiTapeTM.ComputableInPolyTime, 5, 2, 0, 1, 3, 4,
    `Turing.MultiTapeTM.ComputableInPolyTime.comp'⟩

/-- Construct a tuple-shaped metavariable function `dom → ty`, expanding `Prod` and `PUnit` so
higher-order unification can solve each component independently. -/
partial def mkTupleArgMVar (dom ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Prod 2 then
    let a ← mkTupleArgMVar dom (ty.getArg! 0)
    let b ← mkTupleArgMVar dom (ty.getArg! 1)
    withLocalDeclD `x dom fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[mkApp a x, mkApp b x])
  else if ty.isConstOf ``PUnit then
    withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkConst ``PUnit.unit ty.constLevels!)
  else mkFreshExprMVar (← mkArrow dom ty)

/-- Return `true` when `ty` is a constant `ComputableInPolyTime` goal whose output encoding is still
an unassigned metavariable. -/
def isConstCompWithMVarOut (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR ty).consumeMData
  unless ty.isAppOfArity `Turing.MultiTapeTM.ComputableInPolyTime 5 do return false
  unless (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar do return false
  let prog ← Core.betaReduce (← etaExpand ty.getAppArgs[2]!)
  lambdaTelescope prog fun xs b =>
    pure (xs.size == 1 && !b.consumeMData.containsFVar xs[0]!.fvarId!)

/-- Return `true` when `ty` is a certificate goal whose input encoding still contains a
metavariable. -/
def hasMVarEncIn (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR (← instantiateMVars ty)).consumeMData
  let idx? :=
    if ty.isAppOfArity `Turing.MultiTapeTM.ComputableInPolyTime 5 then some 3
    else if ty.isAppOfArity `Cslib.Probability.IsPPTOn 5 then some 2
    else if ty.isAppOfArity `Cslib.Probability.IsOraclePPTOn 7 then some 4
    else none
  match idx? with
  | some i => return (← instantiateMVars ty.getAppArgs[i]!).hasExprMVar
  | none => return false

/-- Return the head constant or projected structure field name of `body`. -/
def headConstName? (body : Expr) : MetaM (Option Name) := do
  let body := body.consumeMData
  match body with
  | .proj structName idx _ =>
    let fields := getStructureFields (← getEnv) structName
    if h : idx < fields.size then return some (structName ++ fields[idx])
    return none
  | _ => return body.getAppFn.constName?

/-- Return `true` when `e` is a `Prod.fst`/`Prod.snd` projection chain rooted at `x`. -/
def isProdProjOf (x : FVarId) : Expr → Bool
  | .fvar fv => fv == x
  | .mdata _ b | .proj ``Prod _ b => isProdProjOf x b
  | .app f a => (f.isAppOf ``Prod.fst || f.isAppOf ``Prod.snd) && isProdProjOf x a
  | _ => false

/-- Count occurrences of `fv` in `e` in a single pass, pruning subtrees with `!e.hasFVar` and
saturating at `2`. -/
partial def countFVarUpTo2 (fv : FVarId) (e : Expr) (acc : Nat := 0) : Nat :=
  if acc ≥ 2 || !e.hasFVar then acc
  else match e with
  | .fvar id => if id == fv then acc + 1 else acc
  | .app f a => countFVarUpTo2 fv a (countFVarUpTo2 fv f acc)
  | .lam _ d b _ | .forallE _ d b _ => countFVarUpTo2 fv b (countFVarUpTo2 fv d acc)
  | .letE _ t v b _ =>
    countFVarUpTo2 fv b (countFVarUpTo2 fv v (countFVarUpTo2 fv t acc))
  | .mdata _ b | .proj _ _ b => countFVarUpTo2 fv b acc
  | _ => acc

/-- Head-beta-reduce leading `.app`/`.lam`/`.mdata` redexes without zeta-reduction. -/
partial def headBetaMData (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .app f a =>
    let f' := headBetaMData f
    if f'.isLambda then headBetaMData (mkApp f' a).headBeta
    else if f' != f then mkApp f' a else e
  | _ => e

/-- Record the first failing goal pretty-print in `hint` if none has been recorded yet. -/
def recordFailOn (hint : IO.Ref (Option String)) (t : Expr) : MetaM Unit := do
  if (← hint.get).isNone then hint.set (some (← ppExpr t).pretty)

/-- Apply certificate `h` to `goal` directly or via `spec.compRule` (`preprocess` / `comp'`) with
an automatically inferred argument map `arg : dom → certDom`. -/
def applyCertWithArg (goal : MVarId) (h : Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (checkOut : Bool := false) : MetaM Unit := do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let hty ← flattenStructMatches
    (← whnfR (← unfoldWrappers (← instantiateMVars (← inferType h)))).consumeMData
  unless target.isAppOfArity spec.pred spec.arity && hty.isAppOfArity spec.pred spec.arity do
    throwError "cert arity mismatch"
  if ← withReducible (isDefEq hty target) then goal.assign h; return
  if checkOut then
    unless ← isDefEq hty.getAppArgs[spec.outTyIdx]! target.getAppArgs[spec.outTyIdx]! do
      throwError "cert out type mismatch"
    unless ← isDefEq hty.getAppArgs[spec.encOutIdx]! target.getAppArgs[spec.encOutIdx]! do
      throwError "cert out encoding mismatch"
  let hty := (← instantiateMVars hty).consumeMData
  let dom := target.getAppArgs[spec.domIdx]!
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!)
  let certProg ← Core.betaReduce (← etaExpand hty.getAppArgs[spec.progIdx]!)
  let certDom := hty.getAppArgs[spec.domIdx]!
  let arg ← mkTupleArgMVar dom certDom
  let composed ← withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkApp certProg (mkApp arg x))
  unless ← withReducible (isDefEq (← withReducible (reduce composed)) prog) do
    throwError "cert call mismatch"
  let arg ← instantiateMVars arg
  if checkOut && arg.hasExprMVar then throwError "cert arg undetermined"
  let argGoalTy ← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
    #[dom, certDom, arg, target.getAppArgs[spec.encInIdx]!, hty.getAppArgs[spec.encInIdx]!]
  if ← withNewMCtxDepth (isDefEq argGoalTy target) then throwError "no progress"
  let argGoal ← solveMVar recSolve argGoalTy
  if checkOut && argGoal.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
    throwError "cert arg proof has unassigned metavariables"
  let prf ← instantiateMVars (← mkAppM spec.compRule #[h, argGoal])
  if checkOut && prf.hasExprMVar && !(← instantiateMVars h).hasExprMVar &&
      !(← instantiateMVars target).hasExprMVar then
    throwError "cert proof has unassigned metavariables"
  unless ← isDefEq (← inferType prf) target do throwError "cert result mismatch"
  goal.assign prf

/-- Try to discharge `goal` by matching a local certificate hypothesis with the same program head
constant (directly or via `applyCertWithArg`). -/
def tryLocalCall (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (unfoldWrappers : Expr → MetaM Expr := pure) (checkOut : Bool := false) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let (head, headName?) ←
    lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
      fun _ b => do pure (b.getAppFn, ← headConstName? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← unfoldWrappers
      (← instantiateMVars decl.type).consumeMData)).consumeMData
    unless dty.isAppOfArity spec.pred spec.arity do continue
    let (certHead, certHeadName?) ←
      lambdaTelescope (← Core.betaReduce (← etaExpand dty.getAppArgs[spec.progIdx]!))
        fun _ b => do pure (b.getAppFn, ← headConstName? b)
    if certHead == head || (headName?.isSome && certHeadName? == headName?) then
      if ← tryMeta (applyCertWithArg goal decl.toExpr spec recSolve unfoldWrappers checkOut) then
        return true
  return false

/-- Tail-recursive helper for `peelOrShareLet` avoiding nested `MProd` loop-state projections. -/
private partial def peelOrShareLetLoop (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (allowShare : Bool) (target : Expr) (args : Array Expr)
    (dom encIn : Expr) (xs : Array Expr) (x : Expr) (cur : Expr) (peeled : Bool) :
    MetaM (Bool × Option Expr) := do
  let cur := headBetaMData cur
  let .letE _ t v body _ := cur
    | if peeled then return (false, some (← mkLambdaFVars xs cur))
      else return (false, none)
  let eligible ← if !allowShare then pure false else
    if !v.hasFVar || v == x || isProdProjOf x.fvarId! v ||
        !v.containsFVar x.fvarId! || t.containsFVar x.fvarId! || t.hasExprMVar then
      pure false
    else if (← whnf (← inferType t)) != Expr.sort (Level.succ Level.zero) then pure false
    else withLocalDeclD `y t fun y =>
      pure (countFVarUpTo2 y.fvarId! (body.instantiate1 y) ≥ 2)
  if eligible then
    let vFn ← mkLambdaFVars xs v
    let pairTy ← mkAppM ``Prod #[dom, t]
    let bFn ← withLocalDeclD `p pairTy fun p => do
      let p1 ← mkAppM ``Prod.fst #[p]
      let p2 ← mkAppM ``Prod.snd #[p]
      mkLambdaFVars #[p] ((body.instantiate1 p2).replaceFVar x p1)
    if ← tryMeta do
        let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[t, listBoolTy])
        let hv ← mkFreshExprMVar
          (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime #[dom, t, vFn, encIn, encMid])
        recSolve hv.mvarId!
        let encMid ← instantiateMVars encMid
        if encMid.hasExprMVar then throwError "undetermined let encoding"
        let newArgs := (args.set! spec.domIdx pairTy)
          |>.set! spec.encInIdx (← mkAppM `Cslib.Encoding.encProd #[encIn, encMid])
          |>.set! spec.progIdx bFn
        let hb ← mkFreshExprMVar (mkAppN target.getAppFn newArgs)
        recSolve hb.mvarId!
        let hpair ← mkAppM `Turing.MultiTapeTM.ComputableInPolyTime.prod
          #[← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime.id' #[dom, encIn],
            ← instantiateMVars hv]
        let prf ← mkAppM spec.compRule #[← instantiateMVars hb, hpair]
        unless ← withConfig (fun c => { c with zeta := true, zetaHave := true })
            (isDefEq (← inferType prf) target) do
          throwError "let step mismatch"
        goal.assign prf
    then return (true, none)
  peelOrShareLetLoop goal spec recSolve allowShare target args dom encIn xs x
    (body.instantiate1 v) true

/-- Peel consecutive ineligible top-level `let` bindings inside `prog` without consuming search
depth, stopping to share a computed binding once via `comp'`/`preprocess` when it passes cheap
admissibility checks and occurs at least twice. Returns `none` if `goal` was closed by sharing, or
`some goal'` (with any peeled `let`s already applied) to continue at the same search depth. -/
def peelOrShareLet (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (allowShare : Bool := true) : MetaM (Option MVarId) :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return some goal
  let args := target.getAppArgs
  let dom := args[spec.domIdx]!
  let encIn := args[spec.encInIdx]!
  let prog ← Core.betaReduce (← etaExpand args[spec.progIdx]!)
  let (closed, newProg?) ← lambdaTelescope prog fun xs b => do
    unless xs.size == 1 do return (false, none)
    let x := xs[0]!
    let cur := headBetaMData b
    peelOrShareLetLoop goal spec recSolve allowShare target args dom encIn xs x cur
      (cur != b.consumeMData)
  if closed then return none
  let some newProg := newProg? | return some goal
  let newTarget := mkAppN target.getAppFn (args.set! spec.progIdx newProg)
  let ok ← withNewMCtxDepth <|
    withConfig (fun c => { c with zeta := true, zetaHave := true }) (isDefEq target newTarget)
  if ok then return some (← goal.replaceTargetDefEq newTarget)
  return some goal

/-- Run `peelOrShareLet` and return the refreshed `(goal, target)` if not already closed. -/
def peelAndRefresh (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (allowShare : Bool := true) : MetaM (Option (MVarId × Expr)) := do
  let some goal ← peelOrShareLet goal spec recSolve allowShare | return none
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  return some (goal, target)

/-- Apply theorem `proof` to `goal`, falling back to program-first unification when left-to-right
`goal.apply` blocks on output projections or wrapper encodings. -/
def applyThmProgFirst (goal : MVarId) (proof : Expr) (spec : PredSpec)
    (solveSgs : List MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (progFirstOnlyOracleOrPPT : Bool := false) : MetaM Unit := do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let saved ← saveState
  let sgs ←
    try goal.apply proof
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      if progFirstOnlyOracleOrPPT &&
          !(spec.pred == `Cslib.Probability.IsOraclePPTOn ||
            spec.pred == `Cslib.Probability.IsPPTOn) then
        throw ex
      saved.restore
      let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
      let concl ← flattenStructMatches (← whnfR (← unfoldWrappers concl)).consumeMData
      unless concl.isAppOfArity spec.pred spec.arity &&
          target.isAppOfArity spec.pred spec.arity do
        throwError "pred mismatch"
      unless ← isDefEq concl.getAppArgs[spec.progIdx]! target.getAppArgs[spec.progIdx]! do
        throwError "prog mismatch"
      unless ← isDefEq concl target do throwError "concl mismatch"
      let mut sgs : Array MVarId := #[]
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then sgs := sgs.push mv.mvarId!
      goal.assign (mkAppN proof mvars)
      pure sgs.toList
  for sg in sgs do
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars (← sg.getType)) target) then
      throwError "no progress"
  solveSgs sgs

/-- Apply a theorem directly via `applyThmProgFirst` or via `applyCertWithArg` preprocessing. -/
def tryApplyOrPreprocess (goal : MVarId) (mkProof : MetaM Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (solveSgs : List MVarId → MetaM Unit)
    (unfoldWrappers : Expr → MetaM Expr := pure) (checkOut : Bool := false)
    (progFirstOnlyOracleOrPPT : Bool := false) : MetaM Bool := do
  if ← tryMeta do
      applyThmProgFirst goal (← mkProof) spec solveSgs unfoldWrappers progFirstOnlyOracleOrPPT
  then return true
  tryMeta do
    let proof ← mkProof
    let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
    let concl ← unfoldWrappers concl
    unless (← whnfR concl).consumeMData.isAppOfArity spec.pred spec.arity do
      throwError "pred mismatch"
    applyCertWithArg goal (mkAppN proof mvars) spec recSolve unfoldWrappers checkOut
    solveSgs (mvars.toList.map (·.mvarId!))

/-- Apply one registered `@[fun_prop]` theorem for the head constant of `prog`, handing all
subgoals back to `solveSgs` / `recSolve`. -/
def tryFunPropHead (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (solveSgs : List MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (checkOut : Bool := false) (progFirstOnlyOracleOrPPT : Bool := false) :
    MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => pure b.consumeMData
  let some headName ← headConstName? body | return false
  if #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite, ``Option.elim, ``Sum.elim,
       ``Bind.bind, ``Functor.map, ``Pure.pure].contains headName then
    return false
  for thm in ← Mathlib.Meta.FunProp.getTheoremsForFunction headName spec.pred do
    if ← tryApplyOrPreprocess goal thm.getProof spec recSolve solveSgs unfoldWrappers checkOut
        progFirstOnlyOracleOrPPT then
      return true
  return false

/-- Dispatch `IsOraclePPTOn` on `Sum.elim` directly through public `IsOraclePPTOn.sumElim`,
constructing uncurried `Prod` branch callbacks and guarding against undetermined branch
encodings. -/
def tryOracleSumElim (goal : MVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity `Cslib.Probability.IsOraclePPTOn 7 do return false
  let #[op, dom, outTy, decOp, encIn, encOut, prog0] := target.getAppArgs | return false
  tryMeta do
    let some (tyL, tyR, sFn, onLeftFn, onRightFn) ←
        lambdaTelescope (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!
        let b := b.consumeMData
        unless b.isAppOfArity ``Sum.elim 6 do return none
        let #[tyL, tyR, _, fL, fR, discr] := b.getAppArgs | return none
        let mkBr (ty f : Expr) : MetaM Expr := do
          withLocalDeclD `p (← mkAppM ``Prod #[dom, ty]) fun p => do
            mkLambdaFVars #[p] (mkApp (f.replaceFVar x (← mkAppM ``Prod.fst #[p]))
              (← mkAppM ``Prod.snd #[p])).headBeta
        return some (tyL, tyR, ← mkLambdaFVars #[x] discr, ← mkBr tyL fL, ← mkBr tyR fR)
      | throwError "not sumElim"
    let encL ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyL, listBoolTy])
    let encR ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyR, listBoolTy])
    let hs ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
      #[dom, ← mkAppM ``Sum #[tyL, tyR], sFn, encIn,
        ← mkAppM `Cslib.Encoding.encSum #[encL, encR]])
    let hL ← solveMVar recSolve (← mkAppOptM `Cslib.Probability.IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyL],
        outTy, decOp, ← mkAppM `Cslib.Encoding.encProd #[encIn, ← instantiateMVars encL],
        encOut, onLeftFn])
    let hR ← solveMVar recSolve (← mkAppOptM `Cslib.Probability.IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyR],
        outTy, decOp, ← mkAppM `Cslib.Encoding.encProd #[encIn, ← instantiateMVars encR],
        encOut, onRightFn])
    let prf ← instantiateMVars (← mkAppM `Cslib.Probability.IsOraclePPTOn.sumElim #[hs, hL, hR])
    if (← instantiateMVars encL).hasExprMVar || (← instantiateMVars encR).hasExprMVar ||
        (prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar) then
      throwError "sumElim: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "sumElim mismatch"
    goal.assign prf

/-- Shared entry-point preparation for `realize_ppt` and `realize_oracle_ppt`: unfold wrapper
predicates/encodings, apply `[hints]`, normalize non-zeta redexes, flatten irrefutable matches, and
eliminate `Option`/`Sum` matches. -/
def prepareAndNormalizeGoal (hints : Array Ident)
    (unfoldWrappers : Expr → MetaM Expr) : TacticM Unit := do
  mapGoalAndCertHyps unfoldWrappers
  Cslib.Tactic.prepareCertificateGoal hints (zetaReduceGoal := false)
  mapGoalAndCertHyps unfoldWrappers
  mapGoalAndCertHyps normNoZeta
  for _ in [0:3] do
    let before ← (← getMainGoal).getType
    mapGoalAndCertHyps flattenStructMatches
    try Cslib.Tactic.runOptionMatchToElim (zeta := false)
    catch ex => if ex.isInterrupt then throw ex
    try evalTactic (← `(tactic| sum_match_to_elim))
    catch ex => if ex.isInterrupt then throw ex
    mapGoalAndCertHyps normNoZeta
    mapGoalAndCertHyps flattenStructMatches
    if (← (← getMainGoal).getType) == before then break

end Cslib.Tactic.Realize.PPTCommon
