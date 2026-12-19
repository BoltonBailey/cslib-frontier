/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT.Cases
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Tactic.OptionMatch
public import CslibFrontier.Tactic.PPT
public import CslibFrontier.Tactic.SumMatch

/-!
# Syntax-directed PPT realization

Provides the `realize_ppt` syntax-directed tactic for deterministically lowering `IsOraclePPT`,
`IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` goals without Aesop search
blowups. It flattens irrefutable product matches (`fun (a, b) => …`, `let (a, b) := …`) in both
the goal and local certificates, converts `Option` and `Sum` matches via `option_match_to_elim` and
`sum_match_to_elim`, shares computed `let` bindings via `comp'`/`preprocess`, handles encoding
coercions (`encoding_comp`, `unary_to_binary`), decoders, capped queries
(`List.take _ <$> ProbOracleComp.query _`), `ProbOracleComp.sample`, `OracleComp.replicate`
(`IsPPTOn.replicate`), `Unit`-domain certificate auto-lifting, monadic `bind`/`map`
(certifying the first stage first so intermediate encodings are uniquely determined), bitstring and
framed-list operations (`++`, `::`, `map`, `flatMap`, `filter`, `find?`, `reverse`, `all`, `any`,
`contains`, `count`, `getD`, `zip`, `range`, `take`, `drop`, `tail`, `replicate`), unary and binary
arithmetic (`+`, `-`, `*`, `/`, `%`), Boolean and `decide` comparisons (`∧`, `∨`, `¬`, `=`, `≠`,
`∈`, `<`, `≤`), options, sums, conditionals (`cond`/`ite` across plain, `IsPPTOn`, and
`IsOraclePPTOn`), single-step `@[fun_prop]` head-constant dispatch (picking up `enc_structure`,
`enc_inductive`, and domain `@[fun_prop]` certificates), and bottom-up finite-domain subterm
factoring (`of_finite`), with no hidden encoding typeclasses.

## Main definitions

* `realize_ppt`: syntax-directed certificate lowering tactic for `IsOraclePPT`, `IsOraclePPTOn`,
  `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime`.
-/

public section

namespace Cslib.Tactic.RealizePPT

open Probability Turing.MultiTapeTM

/-- Internal helper used by `realize_ppt` to zip two polynomial-time lists directly from their
component certificates. -/
theorem Internal.zipWithInput {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {l₁ : γ → List α} {l₂ : γ → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => (l₁ x).zip (l₂ x)) encIn (encList (encProd encA encB)) :=
  (ComputableInPolyTime.zip encA encB).comp (h₁.prod h₂)

/-- Internal helper used by `realize_ppt` to compose `Sum.inl` with a computed payload. -/
theorem Internal.sumInlComp {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α}
    (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => (Sum.inl (f x) : α ⊕ β)) encIn (encSum encA encB) :=
  (ComputableInPolyTime.sumInl encA encB).comp hf

/-- Internal helper used by `realize_ppt` to compose `Sum.inr` with a computed payload. -/
theorem Internal.sumInrComp {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → β}
    (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => (Sum.inr (f x) : α ⊕ β)) encIn (encSum encA encB) :=
  (ComputableInPolyTime.sumInr encA encB).comp hf

/-- Internal helper used by `realize_ppt` for closed strict-PPT `Sum.elim`. -/
theorem Internal.pptSumElim {α β γ δ : Type}
    {input : α ↪ List Bool} {leftEnc : β ↪ List Bool} {rightEnc : δ ↪ List Bool}
    {output : γ ↪ List Bool} {val : α → β ⊕ δ}
    {left : α → β → ProbComp γ} {right : α → δ → ProbComp γ}
    (hval : ComputableInPolyTime val input (encSum leftEnc rightEnc))
    (hleft : IsPPTOn (encProd input leftEnc) output (fun p => left p.1 p.2))
    (hright : IsPPTOn (encProd input rightEnc) output (fun p => right p.1 p.2)) :
    IsPPTOn input output (fun a => (val a).elim (left a) (right a)) :=
  (IsPPTOn.sumElimSnd (inlFn := fun p => left p.1 p.2)
    (inrFn := fun p => right p.1 p.2) hleft hright).preprocess
    (ComputableInPolyTime.id'.prod hval)

/-! ### Meta engine: product-match flattening, finite factoring, and syntax-directed lowering -/

section Meta

open Lean Meta Elab Tactic

private meta def prodMatchStep? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.casesOn 5 then
    let args := e.getAppArgs
    if ← lambdaTelescope args[2]! fun xs b =>
        pure (xs.size == 1 && !b.containsFVar xs[0]!.fvarId!) then
      let rhs := (mkApp2 args[4]! (← mkAppM ``Prod.fst #[args[3]!])
        (← mkAppM ``Prod.snd #[args[3]!])).headBeta
      if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size == 1 && m.remaining.isEmpty do return none
  unless ← lambdaTelescope m.motive fun xs b => pure (!xs.any fun x => b.containsFVar x.fvarId!) do
    return none
  let mut changed := false
  let mut newDiscrs := #[]
  for d in m.discrs do
    if (← whnfR (← inferType d)).isAppOfArity ``Prod 2 then
      newDiscrs := newDiscrs.push
        (← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.snd #[d]])
      changed := true
    else newDiscrs := newDiscrs.push d
  unless changed do return none
  if let .reduced res ← reduceMatcher? { m with discrs := newDiscrs }.toExpr then
    let rhs := res.headBeta
    if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  return none

private meta def flattenProdMatches (e : Expr) : MetaM Expr := do
  let hasMatch := (e.find? fun
    | .const n _ => n == ``Prod.casesOn ||
        match n with | .str _ s => s.startsWith "match_" | _ => false
    | _ => false).isSome
  unless hasMatch do return e
  let cfg : Simp.Config :=
    { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
    (methods := { pre := fun s => return match ← prodMatchStep? s with
      | some r => .visit r | none => .continue })
  return res.expr

private meta def mapGoalAndCertHyps (f : Expr → MetaM Expr) : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let t' ← f t
  if t' != t && (← withNewMCtxDepth (isDefEq t t')) then goal ← goal.replaceTargetDefEq t'
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    let ty' ← f ty
    if ty' != ty && (← withNewMCtxDepth (isDefEq ty ty')) then
      goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  replaceMainGoal [goal]

private meta def isProdProjOf (x : FVarId) : Expr → Bool
  | .fvar fv => fv == x
  | .mdata _ b | .proj ``Prod _ b => isProdProjOf x b
  | .app f a => (f.isAppOf ``Prod.fst || f.isAppOf ``Prod.snd) && isProdProjOf x a
  | _ => false

/-- Collect finite-typed subterms covering all occurrences of `x`, preferring `Prod` projection
chains (bottom-up on compound expressions). -/
private meta partial def collectFiniteSubterms (x : FVarId) (inner : Array FVarId) (e : Expr)
    (acc : Array Expr) (isRoot : Bool := false) : MetaM (Option (Array Expr)) := do
  let e := e.consumeMData
  unless e.containsFVar x do return some acc
  let capturesInner := inner.any fun fv => e.containsFVar fv
  let isFin : MetaM Bool := do
    if isRoot || capturesInner || e == .fvar x then return false
    let ty ← instantiateMVars (← inferType e)
    if ty.hasExprMVar || ty.containsFVar x || inner.any fun fv => ty.containsFVar fv then
      return false
    return (← synthInstance? (← mkAppM ``Finite #[ty])).isSome
  if isProdProjOf x e && (← isFin) then
    return some (if acc.any (· == e) then acc else acc.push e)
  if !capturesInner && e == .fvar x then return none
  let descend : MetaM (Option (Array Expr)) := match e with
    | .app f a => do
      let some acc ← collectFiniteSubterms x inner f acc | return none
      collectFiniteSubterms x inner a acc
    | .lam n d b bi => do
      let some acc ← collectFiniteSubterms x inner d acc | return none
      withLocalDecl n bi d fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .letE n t v b _ => do
      let some acc ← collectFiniteSubterms x inner v acc | return none
      withLocalDeclD n t fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .proj _ _ s => collectFiniteSubterms x inner s acc
    | _ => return none
  if let some acc' ← descend then return some acc'
  if ← isFin then return some (if acc.any (· == e) then acc else acc.push e)
  return none

private meta def tryM (act : MetaM Unit) : MetaM Bool := do
  let saved ← saveState
  try act; return true
  catch ex =>
    if ex.isInterrupt then throw ex
    saved.restore; return false

private meta partial def mkTupleArgMVar (dom ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Prod 2 then
    let a ← mkTupleArgMVar dom (ty.getArg! 0)
    let b ← mkTupleArgMVar dom (ty.getArg! 1)
    withLocalDeclD `x dom fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[mkApp a x, mkApp b x])
  else if ty.isConstOf ``PUnit then
    withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkConst ``PUnit.unit ty.constLevels!)
  else mkFreshExprMVar (← mkArrow dom ty)

private meta def runPlainFunProp (goal : MVarId) (maxSteps : Nat := 128) : MetaM Unit := do
  let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary maxSteps).run'
  unless rem.isEmpty do throwError "fun_prop left open goals"

private meta def isConstCompWithMVarOut (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR ty).consumeMData
  unless ty.isAppOfArity ``ComputableInPolyTime 5 do return false
  unless (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar do return false
  let prog ← Core.betaReduce (← etaExpand ty.getAppArgs[2]!)
  lambdaTelescope prog fun xs b =>
    pure (xs.size == 1 && !b.consumeMData.containsFVar xs[0]!.fvarId!)

private meta def solveSubgoals (recSolve : MVarId → MetaM Unit) (sgs : List MVarId) :
    MetaM Unit := do
  let mut constDeferred := #[]
  let mut deferred := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let ty ← instantiateMVars (← sg.getType)
    if (← isClass? ty).isSome || !(← isProp ty) then deferred := deferred.push sg
    else if ← sg.withContext (isConstCompWithMVarOut ty) then constDeferred := constDeferred.push sg
    else recSolve sg
  for sg in constDeferred do
    if ← sg.isAssigned then continue
    recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    let ty ← instantiateMVars (← dg.getType)
    if let some inst ← synthInstance? ty then dg.assign inst
    else throwError "realize_ppt: undetermined parameter{indentExpr ty}"

/-- Descriptor for one complexity judgment lowered by `realize_ppt`. -/
private meta structure PredSpec where
  pred : Name
  arity : Nat
  progIdx : Nat
  domIdx : Nat
  encInIdx : Nat
  compRule : Name

private meta def oraclePPTSpec : PredSpec where
  pred := ``IsOraclePPTOn
  arity := 7
  progIdx := 6
  domIdx := 1
  encInIdx := 4
  compRule := ``IsOraclePPTOn.preprocess

private meta def pptSpec : PredSpec where
  pred := ``IsPPTOn
  arity := 5
  progIdx := 4
  domIdx := 0
  encInIdx := 2
  compRule := ``IsPPTOn.preprocess

private meta def polyTimeSpec : PredSpec where
  pred := ``ComputableInPolyTime
  arity := 5
  progIdx := 2
  domIdx := 0
  encInIdx := 3
  compRule := ``ComputableInPolyTime.comp'

private meta def applyCertWithArg (goal : MVarId) (h : Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let hty := (← whnfR (← instantiateMVars (← inferType h))).consumeMData
  let dom := target.getAppArgs[spec.domIdx]!
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!)
  let certProg ← Core.betaReduce (← etaExpand hty.getAppArgs[spec.progIdx]!)
  if ← withReducible (isDefEq hty target) then goal.assign h; return
  let certDom := hty.getAppArgs[spec.domIdx]!
  let arg ← mkTupleArgMVar dom certDom
  let composed ← withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkApp certProg (mkApp arg x))
  unless ← withReducible (isDefEq (← withReducible (reduce composed)) prog) do
    throwError "cert call mismatch"
  let argGoalTy ← mkAppOptM ``ComputableInPolyTime
    #[dom, certDom, ← instantiateMVars arg, target.getAppArgs[spec.encInIdx]!,
      hty.getAppArgs[spec.encInIdx]!]
  if ← withNewMCtxDepth (isDefEq argGoalTy target) then throwError "no progress"
  let argGoal ← mkFreshExprMVar argGoalTy
  recSolve argGoal.mvarId!
  let prf ← mkAppM spec.compRule #[h, ← instantiateMVars argGoal]
  unless ← isDefEq (← inferType prf) target do
    throwError "cert result mismatch"
  goal.assign prf

private meta def headConstName? (body : Expr) : MetaM (Option Name) := do
  let body := body.consumeMData
  match body with
  | .proj structName idx _ =>
    let fields := getStructureFields (← getEnv) structName
    if h : idx < fields.size then return some (structName ++ fields[idx])
    return none
  | _ => return body.getAppFn.constName?

private meta def tryLocalCall (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let (head, headName?) ←
    lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
      fun _ b => do pure (b.getAppFn, ← headConstName? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← instantiateMVars decl.type)).consumeMData
    unless dty.isAppOfArity spec.pred spec.arity do continue
    let (certHead, certHeadName?) ← lambdaTelescope
      (← Core.betaReduce (← etaExpand dty.getAppArgs[spec.progIdx]!))
      fun _ b => do pure (b.getAppFn, ← headConstName? b)
    let matched := certHead == head ||
      (headName?.isSome && certHeadName? == headName?)
    if matched then
      if ← tryM (applyCertWithArg goal decl.toExpr spec recSolve) then
        return true
  return false

/-- Count occurrences of `fv` in `e` in a single pass, pruning subtrees with `!e.hasFVar` and
saturating at `2`. -/
private meta partial def countFVarUpTo2 (fv : FVarId) (e : Expr) (acc : Nat := 0) : Nat :=
  if acc ≥ 2 || !e.hasFVar then acc
  else match e with
  | .fvar id => if id == fv then acc + 1 else acc
  | .app f a => countFVarUpTo2 fv a (countFVarUpTo2 fv f acc)
  | .lam _ d b _ | .forallE _ d b _ => countFVarUpTo2 fv b (countFVarUpTo2 fv d acc)
  | .letE _ t v b _ =>
    countFVarUpTo2 fv b (countFVarUpTo2 fv v (countFVarUpTo2 fv t acc))
  | .mdata _ b | .proj _ _ b => countFVarUpTo2 fv b acc
  | _ => acc

/-- Head-beta-reduce leading `.app` / `.lam` / `.mdata` redexes without zeta-reduction. -/
private meta partial def headBetaMData (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .app f a =>
    let f' := headBetaMData f
    if f'.isLambda then headBetaMData (mkApp f' a).headBeta
    else if f' != f then mkApp f' a else e
  | _ => e

/-- Peel consecutive ineligible top-level `let` bindings inside `prog` (head-beta-reducing exposed
redexes after substitution) without consuming proof-search depth, stopping to share a computed
binding once via `comp'`/`preprocess` when it passes cheap admissibility checks and occurs at least
twice. Returns `none` if `goal` was closed by sharing, or `some goal'` (with any peeled `let`s
already applied) to continue at the same search depth. -/
private meta def peelOrShareLet (goal : MVarId) (spec : PredSpec)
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
    let mut cur := headBetaMData b
    let mut peeled := cur != b.consumeMData
    while true do
      cur := headBetaMData cur
      let .letE _ t v body _ := cur | break
      let eligible ← if !allowShare then pure false else
        let cheapIneligible := !v.hasFVar || v == x || isProdProjOf x.fvarId! v ||
          !v.containsFVar x.fvarId! || t.containsFVar x.fvarId! || t.hasExprMVar
        if cheapIneligible then pure false else do
          let tSort ← whnf (← inferType t)
          if tSort != Expr.sort (Level.succ Level.zero) then pure false
          else
            let uses ← withLocalDeclD `y t fun y =>
              pure (countFVarUpTo2 y.fvarId! (body.instantiate1 y))
            pure (uses ≥ 2)
      if eligible then
        let vFn ← mkLambdaFVars xs v
        let pairTy ← mkAppM ``Prod #[dom, t]
        let bFn ← withLocalDeclD `p pairTy fun p => do
          let p1 ← mkAppM ``Prod.fst #[p]
          let p2 ← mkAppM ``Prod.snd #[p]
          let body' := (body.instantiate1 p2).replaceFVar x p1
          mkLambdaFVars #[p] body'
        if ← tryM do
            let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding
              #[t, mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)])
            let hv ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
              #[dom, t, vFn, encIn, encMid])
            recSolve hv.mvarId!
            let encMid ← instantiateMVars encMid
            if encMid.hasExprMVar then throwError "undetermined let encoding"
            let newDom ← mkAppM ``Prod #[dom, t]
            let newEncIn ← mkAppM ``encProd #[encIn, encMid]
            let newArgs := (args.set! spec.domIdx newDom).set! spec.encInIdx newEncIn
              |>.set! spec.progIdx bFn
            let hbTy := mkAppN target.getAppFn newArgs
            let hb ← mkFreshExprMVar hbTy
            recSolve hb.mvarId!
            let hid ← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn]
            let hpair ← mkAppM ``ComputableInPolyTime.prod #[hid, ← instantiateMVars hv]
            let prf ← mkAppM spec.compRule #[← instantiateMVars hb, hpair]
            unless ← withConfig (fun c => { c with zeta := true, zetaHave := true })
                (isDefEq (← inferType prf) target) do
              throwError "let step mismatch"
            goal.assign prf
        then return (true, none)
      cur := headBetaMData (body.instantiate1 v)
      peeled := true
    if peeled then return (false, some (← mkLambdaFVars xs cur))
    return (false, none)
  if closed then return none
  let some newProg := newProg? | return some goal
  let newTarget := mkAppN target.getAppFn (args.set! spec.progIdx newProg)
  let ok ← withNewMCtxDepth <|
    withConfig (fun c => { c with zeta := true, zetaHave := true })
      (isDefEq target newTarget)
  if ok then return some (← goal.replaceTargetDefEq newTarget)
  return some goal

/-- Apply one registered `@[fun_prop]` theorem for the head constant of `prog`, handing all
subgoals back to `recSolve`. Picks up `enc_structure`, `enc_inductive`, and domain `@[fun_prop]`
certificates without importing domain modules. -/
private meta def tryFunPropHead (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => pure b.consumeMData
  let some headName ← headConstName? body | return false
  if #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite, ``Option.elim, ``Sum.elim,
       ``Bind.bind, ``Functor.map, ``Pure.pure].contains headName then
    return false
  let thms ← Mathlib.Meta.FunProp.getTheoremsForFunction headName spec.pred
  for thm in thms do
    if ← tryM do
        let proof ← thm.getProof
        let saved ← saveState
        let sgs ←
          try goal.apply proof
          catch ex =>
            if ex.isInterrupt then throw ex
            unless spec.pred == ``IsOraclePPTOn || spec.pred == ``IsPPTOn do throw ex
            saved.restore
            -- `goal.apply` unifies left-to-right; with irreducible `spec.pred`, output
            -- projections (e.g., `port.reply` in `WordPort.isOraclePPTOn_netCall`) fail
            -- before `prog` instantiates `port`. Unify `prog` first, then `concl`, and
            -- defer `.instImplicit` metavariables to `solveSubgoals`.
            let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
            let concl := (← whnfR concl).consumeMData
            unless concl.isAppOfArity spec.pred spec.arity do throwError "pred mismatch"
            unless ← isDefEq concl.getAppArgs[spec.progIdx]!
                target.getAppArgs[spec.progIdx]! do
              throwError "prog mismatch"
            unless ← isDefEq concl target do throwError "concl mismatch"
            let mut sgs : Array MVarId := #[]
            for mv in mvars do
              let m := mv.mvarId!
              if !(← m.isAssigned) then sgs := sgs.push m
            goal.assign (mkAppN proof mvars)
            pure sgs.toList
        for sg in sgs do
          let sgTy ← instantiateMVars (← sg.getType)
          if ← withNewMCtxDepth (isDefEq sgTy target) then throwError "no progress"
        solveSubgoals recSolve sgs
    then return true
    if ← tryM do
        let proof ← thm.getProof
        let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
        unless concl.isAppOfArity spec.pred spec.arity do throwError "pred mismatch"
        applyCertWithArg goal (mkAppN proof mvars) spec recSolve
        solveSubgoals recSolve (mvars.toList.map (·.mvarId!))
    then return true
  return false

/-- Dispatch `IsOraclePPTOn` on `Sum.elim` directly through public
`IsOraclePPTOn.sumElim`, constructing uncurried `Prod` branch callbacks so
higher-order pattern unification never blocks on `(a, b)`. -/
private meta def tryOracleSumElim (goal : MVarId)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsOraclePPTOn 7 do return false
  let args := target.getAppArgs
  let op := args[0]!
  let dom := args[1]!
  let outTy := args[2]!
  let decOp := args[3]!
  let encIn := args[4]!
  let encOut := args[5]!
  let prog ← Core.betaReduce (← etaExpand args[6]!)
  tryM do
    let some (tyL, tyR, sFn, onLeftFn, onRightFn) ← lambdaTelescope prog fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!
        let b := b.consumeMData
        unless b.isAppOfArity ``Sum.elim 6 do return none
        let #[tyL, tyR, _sumOut, fL, fR, discr] := b.getAppArgs | return none
        let sFn ← mkLambdaFVars #[x] discr
        let mkBranch (ty : Expr) (f : Expr) : MetaM Expr := do
          let pairTy ← mkAppM ``Prod #[dom, ty]
          withLocalDeclD `p pairTy fun p => do
            let p1 ← mkAppM ``Prod.fst #[p]
            let p2 ← mkAppM ``Prod.snd #[p]
            mkLambdaFVars #[p] (mkApp (f.replaceFVar x p1) p2).headBeta
        return some (tyL, tyR, sFn, ← mkBranch tyL fL, ← mkBranch tyR fR)
      | throwError "not sumElim"
    let listBool := mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)
    let encL ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyL, listBool])
    let encR ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyR, listBool])
    let hsTy ← mkAppOptM ``ComputableInPolyTime
      #[dom, ← mkAppM ``Sum #[tyL, tyR], sFn, encIn, ← mkAppM ``encSum #[encL, encR]]
    let hs ← mkFreshExprMVar hsTy
    recSolve hs.mvarId!
    let encL ← instantiateMVars encL
    let encR ← instantiateMVars encR
    let hLTy ← mkAppOptM ``IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyL], outTy, decOp, ← mkAppM ``encProd #[encIn, encL],
        encOut, onLeftFn]
    let hRTy ← mkAppOptM ``IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyR], outTy, decOp, ← mkAppM ``encProd #[encIn, encR],
        encOut, onRightFn]
    let hL ← mkFreshExprMVar hLTy
    let hR ← mkFreshExprMVar hRTy
    recSolve hL.mvarId!
    recSolve hR.mvarId!
    let prf ← mkAppM ``IsOraclePPTOn.sumElim
      #[← instantiateMVars hs, ← instantiateMVars hL, ← instantiateMVars hR]
    unless ← isDefEq (← inferType prf) target do throwError "sumElim mismatch"
    goal.assign prf

private meta def compRuleTable (encOut : Expr) : Array (Name × Array Name) :=
  let bits := encOut.isConstOf ``encBits
  let bitsOrMVar := bits || encOut.hasExprMVar
  let natOrMVar := encOut.isConstOf ``encNat || encOut.hasExprMVar
  let unaryOrMVar := encOut.isConstOf ``encUnary || encOut.hasExprMVar
  let natPair (u b : Name) :=
    (if unaryOrMVar then #[u] else #[]) ++ (if natOrMVar then #[b] else #[])
  let bitsOrList (b l : Name) :=
    (if bitsOrMVar then #[b] else #[]) ++ (if !bits then #[l] else #[])
  let sumRules := if encOut.hasExprMVar then #[] else
    #[(``Sum.inl, #[``Internal.sumInlComp]), (``Sum.inr, #[``Internal.sumInrComp])]
  #[ (``Prod.mk, #[``ComputableInPolyTime.prod]),
     (``ite, #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]),
     (``and, #[``ComputableInPolyTime.bool_and']),
     (``or, #[``ComputableInPolyTime.bool_or']),
     (``BEq.beq, #[``ComputableInPolyTime.beq]),
     (``HAdd.hAdd, natPair ``ComputableInPolyTime.unary_add' ``ComputableInPolyTime.binary_add'),
     (``HSub.hSub, natPair ``ComputableInPolyTime.unary_sub' ``ComputableInPolyTime.binary_sub'),
     (``HMul.hMul, natPair ``ComputableInPolyTime.unary_mul' ``ComputableInPolyTime.binary_mul'),
     (``HDiv.hDiv, natPair ``ComputableInPolyTime.unary_div' ``ComputableInPolyTime.binary_div'),
     (``HMod.hMod, natPair ``ComputableInPolyTime.unary_mod' ``ComputableInPolyTime.binary_mod'),
     (``Option.elim, #[``ComputableInPolyTime.optionElimWithInput]),
     (``Option.map, #[``ComputableInPolyTime.optionMapWithInput]),
     (``Option.getD, #[``ComputableInPolyTime.optionGetDWithInput]),
     (``Sum.elim, #[``ComputableInPolyTime.sumElimWithInput]),
     (``List.map, bitsOrList ``ComputableInPolyTime.mapToBitsWithInput
       ``ComputableInPolyTime.mapWithInput),
     (``List.flatMap, bitsOrList ``ComputableInPolyTime.flatMapToBitsWithInput
       ``ComputableInPolyTime.flatMapWithInput),
     (``List.filter, if !bits then #[``ComputableInPolyTime.filterWithInput] else #[]),
     (``List.find?, #[``ComputableInPolyTime.findWithInput]),
     (``List.reverse, bitsOrList ``ComputableInPolyTime.bitsReverseWithInput
       ``ComputableInPolyTime.listReverseWithInput),
     (``List.all, #[``ComputableInPolyTime.allWithInput]),
     (``List.any, #[``ComputableInPolyTime.bitsAnyWithInput,
       ``ComputableInPolyTime.anyWithInput]),
     (``List.contains, #[``ComputableInPolyTime.contains]),
     (``List.count, if unaryOrMVar then #[``ComputableInPolyTime.bitsCountWithInput] else #[]),
     (``List.getD, #[``ComputableInPolyTime.bitsGetDWithInput,
       ``ComputableInPolyTime.listGetDWithInput]),
     (``List.zip, #[``Internal.zipWithInput]),
     (``List.range, if !bits then #[``ComputableInPolyTime.unary_range'] else #[]),
     (``List.take, bitsOrList ``ComputableInPolyTime.bitsTakeWithInput
       ``ComputableInPolyTime.listTakeWithInput),
     (``List.drop, bitsOrList ``ComputableInPolyTime.bitsDropWithInput
       ``ComputableInPolyTime.listDropWithInput),
     (``HAppend.hAppend, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend'),
     (``List.append, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend'),
     (``List.cons, bitsOrList ``ComputableInPolyTime.bitsCons
       ``ComputableInPolyTime.cons') ] ++ sumRules

private meta def peelAndRefresh (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (allowShare : Bool := true) :
    MetaM (Option (MVarId × Expr)) := do
  let some goal ← peelOrShareLet goal spec recSolve allowShare | return none
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  return some (goal, target)

private meta def tryRuleOn (recSolve : MVarId → MetaM Unit) (g : MVarId) (r : Name) : MetaM Bool :=
  tryM do solveSubgoals recSolve (← g.applyConst r)

private meta def tryRulesOn (recSolve : MVarId → MetaM Unit) (g : MVarId)
    (rs : Array Name) : MetaM Bool :=
  rs.anyM (tryRuleOn recSolve g)

private meta def recordFailOn (hint : IO.Ref (Option String)) (t : Expr) : MetaM Unit := do
  if (← hint.get).isNone then hint.set (some (← ppExpr t).pretty)

private meta def proveOraclePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal oraclePPTSpec recSolve false | return
  let tryRules := tryRulesOn recSolve goal
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[6]!))
    fun _ b => pure b.consumeMData
  if body.isAppOfArity ``Functor.map 6 &&
      body.getAppArgs[5]!.isAppOf ``ProbOracleComp.query &&
      body.getAppArgs[4]!.isAppOf ``List.take then
    if ← tryRules #[``IsOraclePPTOn.query_take, ``IsOraclePPTOn.query_take_with] then return
  if body.isAppOf ``Sum.elim then
    if ← tryOracleSumElim goal recSolve then return
  for (h, rs) in #[(``Pure.pure, #[``ComputableInPolyTime.isOraclePPTOn]),
      (``ProbOracleComp.sample, #[``IsPPTOn.isOraclePPTOn]),
      (``ite, #[``IsOraclePPTOn.cond, ``IsOraclePPTOn.ite]),
      (``Option.elim, #[``IsOraclePPTOn.optionElim]),
      (``Bind.bind, #[``IsOraclePPTOn.bind_with]),
      (``Functor.map, #[``IsOraclePPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryLocalCall goal oraclePPTSpec recSolve then return
  if ← tryFunPropHead goal oraclePPTSpec recSolve then return
  if ← tryM (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def provePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal pptSpec recSolve | return
  let tryRules := tryRulesOn recSolve goal
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[4]!))
    fun _ b => pure b.consumeMData
  if body.isAppOf ``BitString.sampleList then
    if ← tryM do
        let h ← mkConstWithFreshMVarLevels ``isPPTOn_sampleList
        applyCertWithArg goal h pptSpec recSolve
    then return
  for (h, rs) in #[(``Pure.pure, #[``ComputableInPolyTime.isPPTOn]),
      (``ite, #[``IsPPTOn.cond, ``IsPPTOn.ite]),
      (``Option.elim, #[``IsPPTOn.optionElim]),
      (``Sum.elim, #[``Internal.pptSumElim]),
      (``OracleComp.replicate, #[``IsPPTOn.replicate]),
      (``Bind.bind, #[``IsPPTOn.bind_with]), (``Functor.map, #[``IsPPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryLocalCall goal pptSpec recSolve then return
  if ← tryFunPropHead goal pptSpec recSolve then return
  if ← tryM (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def tryPolyTimeId (goal : MVarId) (target encOut : Expr)
    (hint : IO.Ref (Option String)) (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  if ← tryM do
      solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.id')
  then return
  if ← tryM do
      unless ← withReducible (isDefEq target.getAppArgs[3]! (mkConst ``encBits)) do
        throwError "not encBits"
      unless ← withReducible (isDefEq encOut (← mkAppM ``encList #[mkConst ``encBool])) do
        throwError "not encList encBool"
      goal.assign (mkConst ``ComputableInPolyTime.bitsToList)
  then return
  if ← tryM do
      unless ← withReducible (isDefEq target.getAppArgs[3]! (mkConst ``encUnary)) do
        throwError "not encUnary"
      unless ← withReducible (isDefEq encOut (mkConst ``encNat)) do
        throwError "not encNat"
      goal.assign (mkConst ``ComputableInPolyTime.unary_to_binary)
  then return
  recordFailOn hint target
  throwError "realize_ppt: encoding mismatch on identity{indentExpr target}"

private meta def tryPolyTimeBitsList (goal : MVarId) (target dom outTy encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  unless outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool &&
      encOut.isAppOfArity ``encList 2 do
    return false
  tryM do
    unless ← isDefEq encOut.getAppArgs[1]! (mkConst ``encBool) do throwError "not bool"
    let hBits ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, outTy, target.getAppArgs[2]!, target.getAppArgs[3]!, mkConst ``encBits])
    recSolve hBits.mvarId!
    let prf ← mkAppM ``ComputableInPolyTime.comp'
      #[mkConst ``ComputableInPolyTime.bitsToList, ← instantiateMVars hBits]
    unless ← withReducible (isDefEq (← inferType prf) target) do throwError "mismatch"
    goal.assign prf

private meta def tryPolyTimeEncodingComp (goal : MVarId) (target dom prog encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  unless encOut.isConstOf ``encBits do return false
  tryM do
    let (encArg, innerTy, innerFn) ← lambdaTelescope prog fun xs b => do
      let b := b.consumeMData
      unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do throwError "not coe"
      let e := b.getAppArgs[4]!
      if e.containsFVar xs[0]!.fvarId! || e.isConstOf ``encBits then throwError "skip"
      let eTy ← whnfR (← inferType e)
      unless eTy.isAppOfArity ``Function.Embedding 2 do throwError "not emb"
      return (e, eTy.getAppArgs[0]!, ← mkLambdaFVars xs b.getAppArgs[5]!)
    let hInner ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, innerTy, innerFn, target.getAppArgs[3]!, encArg])
    recSolve hInner.mvarId!
    let prf ← mkAppM ``ComputableInPolyTime.encoding_comp #[← instantiateMVars hInner]
    unless ← isDefEq (← inferType prf) target do throwError "encoding_comp mismatch"
    goal.assign prf

private meta def tryPolyTimePrimHead (goal : MVarId) (encOut body : Expr)
    (xFVar? : Option FVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let tryRule := tryRuleOn recSolve goal
  let tryRules := tryRulesOn recSolve goal
  let tryComp1 (mkH : MetaM Expr) : MetaM Bool :=
    tryM do applyCertWithArg goal (← mkH) polyTimeSpec recSolve
  if body.isAppOf ``Decoder.decode then
    if ← tryComp1 (mkAppM ``Decoder.computableInPolyTime #[body.getAppArgs[2]!]) then return true
  if body.isAppOf ``not then
    if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_not)) then return true
  if body.isAppOf ``xor then
    if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_xor)) then return true
  if body.isAppOf ``Option.some then
    if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.optionSome #[none, none]) then return true
  if body.isAppOf ``List.length then
    if ← tryRule ``ComputableInPolyTime.length_bits_comp then return true
    if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.length_list #[none, none]) then return true
  if body.isAppOf ``List.tail then
    let bits := encOut.isConstOf ``encBits
    if bits || encOut.hasExprMVar then
      if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bitsTail)) then return true
    if !bits then
      if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.listTail #[none, none]) then return true
  if body.isAppOfArity ``List.replicate 3 &&
      (encOut.isConstOf ``encBits || encOut.hasExprMVar) then
    let bit := body.getAppArgs[2]!
    if !(xFVar?.any (bit.containsFVar ·)) then
      if ← tryComp1 (mkAppM ``ComputableInPolyTime.bitsReplicate #[bit]) then return true
  if body.isAppOf ``decide then
    let p := body.getAppArgs[0]!.consumeMData
    for (h, rs) in #[(``And, #[``ComputableInPolyTime.decide_and]),
        (``Or, #[``ComputableInPolyTime.decide_or]),
        (``Not, #[``ComputableInPolyTime.decide_not]),
        (``Eq, #[``ComputableInPolyTime.decide_eq']),
        (``Ne, #[``ComputableInPolyTime.decide_ne]),
        (``Membership.mem, #[``ComputableInPolyTime.decide_mem]),
        (``LT.lt, #[``ComputableInPolyTime.unary_lt', ``ComputableInPolyTime.binary_lt']),
        (``LE.le, #[``ComputableInPolyTime.unary_le', ``ComputableInPolyTime.binary_le'])] do
      if p.isAppOf h then if ← tryRules rs then return true
  for (head, rs) in compRuleTable encOut do
    if body.isAppOf head then if ← tryRules rs then return true
  return false

private meta def tryPolyTimeFiniteFactor (goal : MVarId) (target dom prog : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  tryM do
    if (← instantiateMVars (target.getAppArgs[4]!)).hasExprMVar then throwError "mvar"
    let (tupleTy, fTuple, gFin) ← lambdaTelescope prog fun xs body => do
      unless xs.size == 1 do throwError "not unary"
      let some subs ← collectFiniteSubterms xs[0]!.fvarId! #[] body.consumeMData #[] true
        | throwError "non-finite"
      if subs.isEmpty then throwError "empty"
      let mut tupleExpr := subs.back!
      for i in [1:subs.size] do
        tupleExpr ← mkAppM ``Prod.mk #[subs[subs.size - 1 - i]!, tupleExpr]
      if tupleExpr == body.consumeMData then throwError "trivial"
      let tupleTy ← inferType tupleExpr
      let _ ← synthInstance (← mkAppM ``Finite #[tupleTy])
      let fTuple ← mkLambdaFVars xs tupleExpr
      let gFin ← withLocalDeclD `t tupleTy fun t => do
        let mut cur := t
        let mut b := body.consumeMData
        for i in [:subs.size] do
          let proj ← if i + 1 == subs.size then pure cur else mkAppM ``Prod.fst #[cur]
          b := b.replace fun s => if s == subs[i]! then some proj else none
          if i + 1 < subs.size then cur ← mkAppM ``Prod.snd #[cur]
        mkLambdaFVars #[t] b
      return (tupleTy, fTuple, gFin)
    let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding
      #[tupleTy, mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)])
    let hTuple ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, tupleTy, fTuple, target.getAppArgs[3]!, encMid])
    recSolve hTuple.mvarId!
    let encMid ← instantiateMVars encMid
    if encMid.hasExprMVar then throwError "undetermined encMid"
    let hFin ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[tupleTy, target.getAppArgs[1]!, gFin, encMid, target.getAppArgs[4]!])
    solveSubgoals recSolve (← hFin.mvarId!.applyConst ``ComputableInPolyTime.of_finite)
    let prf ← mkAppM ``ComputableInPolyTime.comp'
      #[← instantiateMVars hFin, ← instantiateMVars hTuple]
    unless ← isDefEq (← inferType prf) target do throwError "finite mismatch"
    goal.assign prf

private meta def provePolyTimeGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal polyTimeSpec recSolve | return
  let tryRule := tryRuleOn recSolve goal
  let dom := target.getAppArgs[0]!
  let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[2]!)
  let (isId, isConst, xFVar?, body) ← lambdaTelescope prog fun xs b => do
    let b := b.consumeMData
    pure (xs.size == 1 && b == xs[0]!, xs.size == 1 && !b.containsFVar xs[0]!.fvarId!,
      if xs.size == 1 then some xs[0]!.fvarId! else none, b)
  let outTy ← whnfR (← instantiateMVars target.getAppArgs[1]!)
  if isId then tryPolyTimeId goal target encOut hint recSolve; return
  if isConst then
    if !encOut.hasExprMVar then if ← tryRule ``ComputableInPolyTime.const then return
    else if outTy.isConstOf ``Bool then
      if ← tryM do
          unless ← isDefEq encOut (mkConst ``encBool) do throwError "not encBool"
          solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
      then return
  if ← tryLocalCall goal polyTimeSpec recSolve then return
  if ← tryPolyTimeBitsList goal target dom outTy encOut recSolve then return
  for (projFn, idx, rule) in #[(``Prod.fst, 0, ``ComputableInPolyTime.fst'),
      (``Prod.snd, 1, ``ComputableInPolyTime.snd')] do
    let isRawProj := match body with | .proj ``Prod i _ => i == idx | _ => false
    if body.isAppOf projFn || isRawProj then
      if ← tryRule rule then return
      if !(outTy.isConstOf ``Nat && encOut.isConstOf ``encNat) then
        if ← lambdaTelescope prog fun xs b =>
            pure (xs.size == 1 && isProdProjOf xs[0]!.fvarId! b) then
          throwError "realize_ppt: projection encoding mismatch{indentExpr target}"
  if ← tryPolyTimeEncodingComp goal target dom prog encOut recSolve then return
  if ← tryPolyTimePrimHead goal encOut body xFVar? recSolve then return
  if ← tryFunPropHead goal polyTimeSpec recSolve then return
  if outTy.isConstOf ``Nat && encOut.isConstOf ``encNat then
    if ← tryM do
        let hUnary ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
          #[dom, outTy, target.getAppArgs[2]!, target.getAppArgs[3]!, mkConst ``encUnary])
        recSolve hUnary.mvarId!
        let prf ← mkAppM ``ComputableInPolyTime.comp'
          #[mkConst ``ComputableInPolyTime.unary_to_binary, ← instantiateMVars hUnary]
        unless ← withReducible (isDefEq (← inferType prf) target) do throwError "mismatch"
        goal.assign prf
    then return
  if (← synthInstance? (← mkAppM ``Finite #[dom])).isSome then
    if ← tryRule ``ComputableInPolyTime.of_finite then return
  if ← tryPolyTimeFiniteFactor goal target dom prog recSolve then return
  if ← tryM (runPlainFunProp goal 48) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

/-- Syntax-directed certificate prover (`IsOraclePPTOn`, `IsPPTOn`, `ComputableInPolyTime`). -/
private meta partial def proveGoal (depth : Nat) (hint : IO.Ref (Option String))
    (goal : MVarId) : MetaM Unit :=
  goal.withContext do
    if depth == 0 then throwError "realize_ppt: recursion depth exceeded"
    let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
    let targetFlat ← flattenProdMatches target
    let goal ← if targetFlat != target && (← withNewMCtxDepth (isDefEq target targetFlat)) then
        goal.replaceTargetDefEq targetFlat
      else pure goal
    goal.withContext do
      let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
      let target := (← whnfR target0).consumeMData
      let goal ← if target != target0 && (← withNewMCtxDepth (isDefEq target0 target)) then
          goal.replaceTargetDefEq target
        else pure goal
      let recSolve (sg : MVarId) : MetaM Unit := proveGoal (depth - 1) hint sg
      if target.isAppOfArity ``IsOraclePPTOn 7 then
        proveOraclePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``IsPPTOn 5 then
        provePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``ComputableInPolyTime 5 then
        provePolyTimeGoal goal hint recSolve; return
      recordFailOn hint target
      throwError "realize_ppt: unsupported goal{indentExpr target}"

/-- Syntax-directed PPT and polynomial-time certificate lowering tactic.
Handles `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` without
Aesop search blowups. -/
syntax (name := realizePptTactic) "realize_ppt" (" [" ident,* "]")? : tactic

/-- Reduce beta/eta/iota/projection redexes (including constructor-applied matchers exposed by
unfolding) while preserving `let` bindings for sharing. -/
private meta def normNoZeta (e : Expr) : MetaM Expr := do
  let cfg : Simp.Config :=
    { zeta := false, zetaDelta := false, zetaHave := false, letToHave := true, decide := false }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
  return res.expr

/-- Elaborator for `realize_ppt`. -/
@[tactic realizePptTactic]
meta def evalRealizePPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| realize_ppt [$hints,*]) => hints.getElems
    | _ => #[]
  let unfoldParam (e : Expr) : MetaM Expr :=
    deltaExpand e fun n => n == ``IsOraclePPT || n == ``IsPPT
  mapGoalAndCertHyps unfoldParam
  Cslib.Tactic.prepareCertificateGoal hints (zetaReduceGoal := false)
  mapGoalAndCertHyps unfoldParam
  mapGoalAndCertHyps normNoZeta
  for _ in [0:3] do
    let before ← (← getMainGoal).getType
    mapGoalAndCertHyps flattenProdMatches
    try Cslib.Tactic.runOptionMatchToElim (zeta := false)
    catch ex => if ex.isInterrupt then throw ex
    try evalTactic (← `(tactic| sum_match_to_elim))
    catch ex => if ex.isInterrupt then throw ex
    mapGoalAndCertHyps normNoZeta
    mapGoalAndCertHyps flattenProdMatches
    let after ← (← getMainGoal).getType
    if after == before then break
  Cslib.Tactic.PolyTime.Internal.withPlainRuleCache <| Cslib.Tactic.withEncodingGuard do
    liftMetaTactic fun goal => do
      let hint ← IO.mkRef (none : Option String)
      try proveGoal 64 hint goal; return []
      catch ex =>
        if let some msg ← hint.get then
          throwError "{ex.toMessageData}\nfirst failing subgoal:\n{msg}"
        throw ex

end Meta

end Cslib.Tactic.RealizePPT

end
