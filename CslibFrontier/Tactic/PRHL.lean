/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PRHL
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Tactic.BindChain
public meta import Lean.Elab.Tactic

/-!
# EasyCrypt-style Probabilistic Relational Hoare Logic (pRHL) tactics

Interactive, deterministic Lean 4 tactics for coupling proofs on `Cslib.Crypto.Game.PRHL.Coupled`
and `Cslib.Crypto.Game.PRHL.ApproxCoupled` goals, normalizing visible `PMF` monadic notation,
`PMF.map`, `ProbComp.eval`, `ProbComp.uniform` (`$ᵗ α`), `let` bindings, and `if`/`else` guards at
the head via `Cslib.Tactic.BindChain`:

* `rhl_pure`: close or reduce a coupling between deterministic `PMF.pure` outcomes.
* `rhl_bind`: sequential composition across `PMF.bind` (shared-source lockstep, general `using R`
  relational split, or one-sided `left` / `right` sampling).
* `rhl_rnd`: couple random draws identically (`rhl_rnd`) or couple uniform finite draws
  (`PMF.uniformOfFintype` / `ProbComp.uniform`) along a bijection `e : α ≃ β` or `f : α → β`
  (`rhl_rnd using e [with x]`).
* `rhl_cond`: lockstep `if`/`else` branching with shared or relationally equivalent guards.
* `rhl_conseq`: postcondition weakening (`rhl_conseq R` or `rhl_conseq using h`).
* `rhl_prob_le`: reduce event-probability inequalities/equalities (`PMF.toOuterMeasure`, `Pr[·]`),
  `Game.succProbability`, `Game.advantage`, `CloseTo`, or `PMF` equality goals to `Coupled` or
  `ApproxCoupled`.
* `rhl_step`: single-step dispatcher combining reflexive closure, `rhl_pure`, `rhl_cond`,
  same-distribution `rhl_bind`, and one-sided `rhl_bind`.

## Main definitions

* `rhl_pure`: deterministic pRHL step.
* `rhl_bind`: sequential and one-sided `PMF.bind` coupling step.
* `rhl_rnd`: identical or bijective uniform random-sampling coupling step.
* `rhl_cond`: lockstep `if`/`else` coupling step.
* `rhl_conseq`: postcondition weakening step.
* `rhl_prob_le`: reduction from probability, advantage, or `CloseTo` goals to pRHL couplings.
* `rhl_step`: automatic single-step pRHL dispatcher.
-/

public meta section

namespace Cslib.Tactic.PRHL

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Crypto.Game.PRHL Cslib.Probability
open Cslib.Tactic.BindChain

/-! ### Target classification and head normalization -/

private inductive PRHLTarget where
  | coupled (u v : Level) (α β μ₁ μ₂ R : Expr)
  | approx (u v : Level) (α β μ₁ μ₂ R ε : Expr)

private def PRHLTarget.lhs : PRHLTarget → Expr
  | .coupled _ _ _ _ μ₁ _ _ | .approx _ _ _ _ μ₁ _ _ _ => μ₁

private def PRHLTarget.rhs : PRHLTarget → Expr
  | .coupled _ _ _ _ _ μ₂ _ | .approx _ _ _ _ _ μ₂ _ _ => μ₂

private def PRHLTarget.rel : PRHLTarget → Expr
  | .coupled _ _ _ _ _ _ R | .approx _ _ _ _ _ _ R _ => R

private def PRHLTarget.rebuild (t : PRHLTarget) (μ₁' μ₂' : Expr) : Expr :=
  match t with
  | .coupled u v α β _ _ R =>
    mkApp5 (mkConst ``Coupled [u, v]) α β μ₁' μ₂' R
  | .approx u v α β _ _ R ε =>
    mkApp6 (mkConst ``ApproxCoupled [u, v]) α β μ₁' μ₂' R ε

private def classifyPRHLGoal? (prop : Expr) : Option PRHLTarget :=
  let p := prop.cleanupAnnotations
  if p.isAppOfArity ``Coupled 5 then
    match p.getAppFn.consumeMData with
    | .const _ [u, v] =>
      let a := p.getAppArgs
      some (.coupled u v a[0]! a[1]! a[2]! a[3]! a[4]!)
    | _ => none
  else if p.isAppOfArity ``ApproxCoupled 6 then
    match p.getAppFn.consumeMData with
    | .const _ [u, v] =>
      let a := p.getAppArgs
      some (.approx u v a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!)
    | _ => none
  else none

private def evalUniformEq? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Cslib.ProbComp.eval 2 then
    let prog ← stripSpineLetsM (e0.getArg! 1)
    if prog.isAppOfArity ``Cslib.ProbComp.uniform 3 then
      let pargs := prog.getAppArgs
      let α := pargs[0]!; let instF := pargs[1]!; let instN := pargs[2]!
      let u ← getDecLevel α
      let rhs := mkApp3 (mkConst ``Cslib.Probability.PMF.uniformOfFintype [u]) α instF instN
      let hStep := mkApp3 (mkConst ``Cslib.ProbComp.eval_uniform [u]) α instF instN
      return some (rhs, ← castEqProof e rhs hStep)
  return none

private def evalIteEq? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Cslib.ProbComp.eval 2 then
    let α := e0.getArg! 0
    let prog ← stripSpineLetsM (e0.getArg! 1)
    if prog.isAppOfArity ``ite 5 then
      let iargs := prog.getAppArgs
      let p := iargs[1]!; let instD := iargs[2]!
      let tBranch := iargs[3]!; let eBranch := iargs[4]!
      let u ← getDecLevel α
      let evalFn := mkApp (mkConst ``Cslib.ProbComp.eval [u]) α
      let rhs := mkApp5 (mkConst ``ite [.succ u]) (mkApp (mkConst ``PMF [u]) α) p instD
        (mkApp evalFn tBranch) (mkApp evalFn eBranch)
      let hStep ← mkAppOptM ``apply_ite
        #[none, none, some evalFn, some p, some instD, some tBranch, some eBranch]
      return some (rhs, ← castEqProof e rhs hStep)
  return none

/-- Head-normalize a `PMF` term for pRHL rules: runs `BindChain.normalizeBindHead`, rewrites
`ProbComp.eval (ProbComp.uniform α)` to `PMF.uniformOfFintype α` (at top level or at the source of
a leading `PMF.bind`), and pushes `ProbComp.eval` through a leading `if`/`else`. -/
private def normalizePRHLHead (e : Expr) : MetaM (Expr × Option Expr) := do
  let (e1, h1?) ← normalizeBindHead e
  if let some (e2, h2) ← evalUniformEq? e1 then
    return (e2, ← chainEqOpt e e2 h1? (some h2))
  if let some (e2, h2) ← evalIteEq? e1 then
    return (e2, ← chainEqOpt e e2 h1? (some h2))
  let e1c := e1.cleanupAnnotations
  if e1c.isAppOfArity ``PMF.bind 4 then
    let args := e1c.getAppArgs
    if let some (src', hSrc) ← evalUniformEq? args[2]! then
      match e1c.getAppFn.consumeMData with
      | .const _ [u, v] =>
        let e2 := mkApp4 (mkConst ``PMF.bind [u, v]) args[0]! args[1]! src' args[3]!
        let hCongr ← mkCongrArg (mkApp2 (mkConst ``PMF.bind [u, v]) args[0]! args[1]!) hSrc
        let hStep ← mkCongrFun hCongr args[3]!
        return (e2, ← chainEqOpt e e2 h1? (some (← castEqProof e1 e2 hStep)))
      | _ => pure ()
  return (e1, h1?)

private def rebuildPRHLGoal (goal : MVarId) (t : PRHLTarget) (μ₁' μ₂' : Expr)
    (h₁? h₂? : Option Expr) : MetaM MVarId := do
  if h₁?.isNone && h₂?.isNone then return goal
  let origProp ← instantiateMVars (← goal.getType)
  let newProp := t.rebuild μ₁' μ₂'
  let curProp := t.rebuild t.lhs t.rhs
  let mut hAcc? : Option Expr := none
  if origProp != curProp then
    hAcc? := some (← castEqProof origProp curProp (← mkEqRefl curProp))
  if let some h₁ := h₁? then
    let uL ← getLevel (← inferType t.lhs)
    let ctxL ← withLocalDeclD `_L (← inferType t.lhs) fun xL =>
      mkLambdaFVars #[xL] (t.rebuild xL t.rhs)
    let midProp := t.rebuild μ₁' t.rhs
    let hStep := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
      (← inferType t.lhs) (mkSort .zero) t.lhs μ₁' ctxL (← castEqProof t.lhs μ₁' h₁)
    hAcc? ← chainEqOpt origProp midProp hAcc? (some hStep)
  if let some h₂ := h₂? then
    let uR ← getLevel (← inferType t.rhs)
    let ctxR ← withLocalDeclD `_R (← inferType t.rhs) fun xR =>
      mkLambdaFVars #[xR] (t.rebuild μ₁' xR)
    let hStep := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
      (← inferType t.rhs) (mkSort .zero) t.rhs μ₂' ctxR (← castEqProof t.rhs μ₂' h₂)
    hAcc? ← chainEqOpt origProp newProp hAcc? (some hStep)
  let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
  goal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal)

private def normalizePRHLGoal (goal : MVarId) : MetaM (MVarId × PRHLTarget) :=
  goal.withContext do
    let orig ← instantiateMVars (← goal.getType)
    let some t := classifyPRHLGoal? orig
      | throwError "rhl: expected a `Coupled` or `ApproxCoupled` goal{indentExpr orig}"
    let (μ₁', h₁?) ← normalizePRHLHead t.lhs
    let (μ₂', h₂?) ← normalizePRHLHead t.rhs
    let g' ← rebuildPRHLGoal goal t μ₁' μ₂' h₁? h₂?
    g'.withContext do
      let some t' := classifyPRHLGoal? (← instantiateMVars (← g'.getType))
        | throwError "rhl: internal error normalizing goal"
      return (g', t')

private def headBetaPRHLGoal (g : MVarId) : MetaM MVarId :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if let some t := classifyPRHLGoal? ty then
      let l' := t.lhs.headBeta
      let r' := t.rhs.headBeta
      if l' != t.lhs || r' != t.rhs then
        return ← g.replaceTargetDefEq (t.rebuild l' r')
    let ty' := ty.headBeta
    if ty' != ty then g.replaceTargetDefEq ty' else return g

private def equivApplyNames : Array Name := #[
  ``Equiv.coe_fn_mk, ``Equiv.coe_ofBijective, ``Equiv.ofBijective_apply,
  ``Equiv.refl_apply, ``Equiv.trans_apply,
  ``Equiv.symm_apply_apply, ``Equiv.apply_symm_apply,
  `Equiv.coe_addRight, `Equiv.coe_addLeft, `Equiv.coe_subRight, `Equiv.coe_subLeft,
  `Equiv.subRight_apply, `Equiv.subLeft_apply, `Equiv.neg_apply,
  `Equiv.coe_mulRight, `Equiv.coe_mulLeft, `Equiv.coe_mulLeft₀, `Equiv.coe_mulRight₀,
  `Equiv.mulLeft₀_apply, `Equiv.mulRight₀_apply, `Equiv.xor_apply
]

private def simpEquivExpr (e : Expr) : MetaM (Expr × Option Expr) := do
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  for n in equivApplyNames do
    if env.contains n then
      thms ← thms.addConst n
  let ctx ← Simp.mkContext { zeta := false, iota := false, proj := false } #[thms]
    (← getSimpCongrTheorems)
  let (r, _) ← Meta.simp e ctx
  return (r.expr, r.proof?)

private def wrapBindPure (μ : Expr) : MetaM (Expr × Expr) := do
  let α ← outcomeType μ
  let u ← getDecLevel α
  let wrapped := mkApp4 (mkConst ``PMF.bind [u, u]) α α μ (mkApp (mkConst ``PMF.pure [u]) α)
  let h := mkApp2 (mkConst ``PMF.bind_pure [u]) α μ
  return (wrapped, ← mkEqSymm h)

private def tryCloseRefl (g : MVarId) : MetaM (List MVarId) := do
  let s ← saveState
  try
    g.refl
    return []
  catch _ =>
    s.restore
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if ty.isAppOfArity ``Iff 2 then
      let p₁ := ty.getArg! 0; let p₂ := ty.getArg! 1
      if ← withNewMCtxDepth <| withReducibleAndInstances (isDefEq p₁ p₂) then
        g.assign (mkApp (mkConst ``Iff.rfl) p₁)
        return []
    return [g]

private def binderNameOf (cont : Expr) (fallback : Name) : Name :=
  match cont.cleanupAnnotations with
  | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then n else fallback
  | _ => fallback

private def uniformDom? (μ : Expr) : Option (Expr × Expr × Expr) :=
  let μ := μ.cleanupAnnotations.headBeta
  if μ.isAppOfArity ``Cslib.Probability.PMF.uniformOfFintype 3 then
    let a := μ.getAppArgs
    some (a[0]!, a[1]!, a[2]!)
  else none

private def isDefEqRO (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances (isDefEq a b)

private def isEqRel (α : Expr) (R : Expr) : MetaM Bool := do
  let u ← getDecLevel α
  let eqC := mkApp (mkConst ``Eq [.succ u]) α
  isDefEqRO R eqC

private def tryElabWithExpected? (stx : TSyntax `term) (expected : Expr) :
    TacticM (Option Expr) := do
  let s ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← withoutRecover (Term.withoutErrToSorry (elabTermEnsuringType stx (some expected)))
    withoutRecover Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let newMsgs ← Core.getMessageLog
    if newMsgs.hasErrors || e.hasSorry then
      s.restore
      Core.setMessageLog savedMsgs
      return none
    Core.setMessageLog (savedMsgs ++ newMsgs)
    return some e
  catch _ =>
    s.restore
    Core.setMessageLog savedMsgs
    return none

/-! ### Core tactic implementations -/

/-- Apply `rhl_pure` / `approx_pure` after normalizing both sides of a `Coupled`/`ApproxCoupled`
goal. Returns `none` if either side is not `PMF.pure`. -/
private def tryPureCore? (goal : MVarId) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  let (g, t) ← normalizePRHLGoal goal
  let l := t.lhs.cleanupAnnotations
  let r := t.rhs.cleanupAnnotations
  unless l.isAppOfArity ``PMF.pure 2 && r.isAppOfArity ``PMF.pure 2 do
    s.restore
    return none
  let a := l.getArg! 1
  let b := r.getArg! 1
  g.withContext do
    let proofHead ← match t with
      | .coupled u v α β _ _ R =>
        pure (mkApp5 (mkConst ``rhl_pure [u, v]) α β a b R)
      | .approx u v α β _ _ R ε =>
        pure (mkApp6 (mkConst ``approx_pure [u, v]) α β a b R ε)
    let subTy := (mkApp2 t.rel a b).headBeta
    let m ← mkFreshExprSyntheticOpaqueMVar subTy (← g.getTag)
    g.assign (mkApp proofHead m)
    return some (← tryCloseRefl (← headBetaPRHLGoal m.mvarId!))

private def applyBindSame (g : MVarId) (t : PRHLTarget) (μ f₁ f₂ : Expr)
    (reqName? : Option Name) : MetaM MVarId :=
  g.withContext do
    let α ← outcomeType μ
    let u ← getDecLevel α
    let chosen := match reqName? with
      | some n => if n == `_ then `x else n
      | none =>
        let n₁ := binderNameOf f₁ .anonymous
        if !n₁.isAnonymous then n₁ else binderNameOf f₂ `x
    let memName := if reqName? == some `_ then `_ else Name.appendAfter chosen "_mem"
    let lemmaApp ← match t with
      | .coupled v₁ v₂ β₁ β₂ _ _ S =>
        pure (mkAppN (mkConst ``rhl_bind_same [u, v₁, v₂]) #[α, β₁, β₂, μ, f₁, f₂, S])
      | .approx v₁ v₂ β₁ β₂ _ _ S ε =>
        pure (mkAppN (mkConst ``approx_bind_same [u, v₁, v₂]) #[α, β₁, β₂, μ, f₁, f₂, S, ε])
    let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp)
      | throwError "rhl_bind: internal error building `rhl_bind_same`"
    let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
    g.assign (mkApp lemmaApp m)
    let (_, g1) ← m.mvarId!.intro chosen
    let (_, g2) ← g1.intro memName
    headBetaPRHLGoal g2

private def applyBindOneSided (g : MVarId) (t : PRHLTarget) (isLeft : Bool)
    (μ f other : Expr) (reqName? : Option Name) : MetaM MVarId :=
  g.withContext do
    let α ← outcomeType μ
    let u ← getDecLevel α
    let chosen := match reqName? with
      | some n => if n == `_ then `x else n
      | none => binderNameOf f `x
    let memName := if reqName? == some `_ then `_ else Name.appendAfter chosen "_mem"
    let lemmaApp ← match t, isLeft with
      | .coupled v₁ v₂ β₁ β₂ _ _ R, true =>
        pure (mkAppN (mkConst ``rhl_bind_left [u, v₁, v₂]) #[α, β₁, β₂, μ, f, other, R])
      | .coupled v₁ v₂ β₁ β₂ _ _ R, false =>
        pure (mkAppN (mkConst ``rhl_bind_right [u, v₁, v₂]) #[β₁, α, β₂, other, μ, f, R])
      | .approx v₁ v₂ β₁ β₂ _ _ R ε, true =>
        pure (mkAppN (mkConst ``approx_bind_left [u, v₁, v₂]) #[α, β₁, β₂, μ, f, other, R, ε])
      | .approx v₁ v₂ β₁ β₂ _ _ R ε, false =>
        pure (mkAppN (mkConst ``approx_bind_right [u, v₁, v₂]) #[β₁, α, β₂, other, μ, f, R, ε])
    let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp)
      | throwError "rhl_bind: internal error building one-sided bind lemma"
    let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
    g.assign (mkApp lemmaApp m)
    let (_, g1) ← m.mvarId!.intro chosen
    let (_, g2) ← g1.intro memName
    headBetaPRHLGoal g2

private def applyBindSplit (g : MVarId) (t : PRHLTarget) (μ₁ f₁ μ₂ f₂ : Expr)
    (relStx? : Option (TSyntax `term)) (names : Array Name) : TacticM (List MVarId) :=
  g.withContext do
    let α₁ ← outcomeType μ₁
    let α₂ ← outcomeType μ₂
    let u₁ ← getDecLevel α₁
    let u₂ ← getDecLevel α₂
    let relTy ← mkArrow α₁ (← mkArrow α₂ (mkSort .zero))
    let relExpr ← match relStx? with
      | some stx => do
        let e ← elabTermEnsuringType stx (some relTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      | none => mkFreshExprMVar (some relTy) .natural `R
    let n₁Raw := names.getD 0 (binderNameOf f₁ `a₁)
    let n₂Raw := names.getD 1 (binderNameOf f₂ `a₂)
    let n₁ := if n₂Raw == n₁Raw && names.size < 2 then Name.appendAfter n₁Raw "₁" else n₁Raw
    let n₂ := if n₂Raw == n₁Raw && names.size < 2 then Name.appendAfter n₂Raw "₂" else n₂Raw
    let nH := names.getD 2 `hR
    match t with
    | .coupled v₁ v₂ β₁ β₂ _ _ S =>
      let g1Ty := mkApp5 (mkConst ``Coupled [u₁, u₂]) α₁ α₂ μ₁ μ₂ relExpr
      let g2Ty ← withLocalDeclD n₁ α₁ fun a₁ =>
        withLocalDeclD n₂ α₂ fun a₂ =>
          mkForallFVars #[a₁, a₂]
            (mkForall nH .default (mkApp2 relExpr a₁ a₂).headBeta
              (mkApp5 (mkConst ``Coupled [v₁, v₂]) β₁ β₂ (f₁.beta #[a₁]) (f₂.beta #[a₂]) S))
      let m1 ← mkFreshExprSyntheticOpaqueMVar g1Ty (← g.getTag)
      let m2 ← mkFreshExprSyntheticOpaqueMVar g2Ty (← g.getTag)
      let pf := mkAppN (mkConst ``rhl_bind [u₁, u₂, v₁, v₂])
        #[α₁, α₂, β₁, β₂, μ₁, μ₂, f₁, f₂, relExpr, S, m1, m2]
      g.assign pf
      let (_, g2a) ← m2.mvarId!.intro n₁
      let (_, g2b) ← g2a.intro n₂
      let (_, g2c) ← g2b.intro nH
      return [m1.mvarId!, ← headBetaPRHLGoal g2c]
    | .approx v₁ v₂ β₁ β₂ _ _ S ε =>
      let ennTy := mkConst ``ENNReal
      let (ε₁, ε₂, needMono) ← do
        let εc := ε.cleanupAnnotations
        if εc.isAppOfArity ``HAdd.hAdd 6 then
          let a := εc.getAppArgs
          if ← isDefEqRO a[0]! ennTy <&&> isDefEqRO a[1]! ennTy then
            pure (a[4]!, a[5]!, false)
          else
            let mε₁ ← mkFreshExprMVar (some ennTy) .natural `ε₁
            let mε₂ ← mkFreshExprMVar (some ennTy) .natural `ε₂
            pure (mε₁, mε₂, true)
        else
          let mε₁ ← mkFreshExprMVar (some ennTy) .natural `ε₁
          let mε₂ ← mkFreshExprMVar (some ennTy) .natural `ε₂
          pure (mε₁, mε₂, true)
      let g1Ty := mkApp6 (mkConst ``ApproxCoupled [u₁, u₂]) α₁ α₂ μ₁ μ₂ relExpr ε₁
      let g2Ty ← withLocalDeclD n₁ α₁ fun a₁ =>
        withLocalDeclD n₂ α₂ fun a₂ =>
          mkForallFVars #[a₁, a₂]
            (mkForall nH .default (mkApp2 relExpr a₁ a₂).headBeta
              (mkApp6 (mkConst ``ApproxCoupled [v₁, v₂]) β₁ β₂ (f₁.beta #[a₁])
                (f₂.beta #[a₂]) S ε₂))
      let m1 ← mkFreshExprSyntheticOpaqueMVar g1Ty (← g.getTag)
      let m2 ← mkFreshExprSyntheticOpaqueMVar g2Ty (← g.getTag)
      let bindPf := mkAppN (mkConst ``approx_bind [u₁, u₂, v₁, v₂])
        #[α₁, α₂, β₁, β₂, μ₁, μ₂, f₁, f₂, relExpr, S, ε₁, ε₂, m1, m2]
      let mut extra : List MVarId := []
      if needMono then
        let sumE ← mkAppM ``HAdd.hAdd #[ε₁, ε₂]
        let leTy ← mkAppM ``LE.le #[sumE, ε]
        let mLe ← mkFreshExprSyntheticOpaqueMVar leTy (← g.getTag)
        let pf := mkAppN (mkConst ``approx_mono [v₁, v₂])
          #[β₁, β₂, t.lhs, t.rhs, S, sumE, ε, bindPf, mLe]
        g.assign pf
        extra := [mLe.mvarId!]
      else
        g.assign bindPf
      let (_, g2a) ← m2.mvarId!.intro n₁
      let (_, g2b) ← g2a.intro n₂
      let (_, g2c) ← g2b.intro nH
      return [m1.mvarId!, ← headBetaPRHLGoal g2c] ++ extra

private def tryCondCore? (goal : MVarId) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  let (g, t) ← normalizePRHLGoal goal
  let l := t.lhs.cleanupAnnotations
  let r := t.rhs.cleanupAnnotations
  unless l.isAppOfArity ``ite 5 && r.isAppOfArity ``ite 5 do
    s.restore
    return none
  let la := l.getAppArgs
  let ra := r.getAppArgs
  let p₁ := la[1]!; let inst₁ := la[2]!; let t₁ := la[3]!; let e₁ := la[4]!
  let p₂ := ra[1]!; let inst₂ := ra[2]!; let t₂ := ra[3]!; let e₂ := ra[4]!
  g.withContext do
    let sameP ← isDefEqRO p₁ p₂
    if sameP && (← isDefEqRO inst₁ inst₂) then
      let lemmaApp ← match t with
        | .coupled u v α β _ _ R =>
          pure (mkAppN (mkConst ``rhl_cond_same [u, v]) #[α, β, p₁, inst₁, t₁, e₁, t₂, e₂, R])
        | .approx u v α β _ _ R ε =>
          pure (mkAppN (mkConst ``approx_cond_same [u, v])
            #[α, β, p₁, inst₁, t₁, e₁, t₂, e₂, R, ε])
      let [gt, ge] ← g.apply lemmaApp
        | s.restore; return none
      let (_, gt') ← gt.intro `hp
      let (_, ge') ← ge.intro `hp
      return some [← headBetaPRHLGoal gt', ← headBetaPRHLGoal ge']
    else
      let lemmaApp ← match t with
        | .coupled u v α β _ _ R =>
          pure (mkAppN (mkConst ``rhl_cond [u, v])
            #[α, β, p₁, p₂, inst₁, inst₂, t₁, e₁, t₂, e₂, R])
        | .approx u v α β _ _ R ε =>
          pure (mkAppN (mkConst ``approx_cond [u, v])
            #[α, β, p₁, p₂, inst₁, inst₂, t₁, e₁, t₂, e₂, R, ε])
      let [gIff, gt, ge] ← g.apply lemmaApp
        | s.restore; return none
      let (_, gt1) ← gt.intro `hp₁
      let (_, gt2) ← gt1.intro `hp₂
      let (_, ge1) ← ge.intro `hp₁
      let (_, ge2) ← ge1.intro `hp₂
      if sameP then
        gIff.assign (mkApp (mkConst ``Iff.rfl) p₁)
        return some [← headBetaPRHLGoal gt2, ← headBetaPRHLGoal ge2]
      return some [gIff, ← headBetaPRHLGoal gt2, ← headBetaPRHLGoal ge2]

private def tryReflCore? (goal : MVarId) (closeOnly : Bool) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  let (g, t) ← normalizePRHLGoal goal
  g.withContext do
    let some α := (match t with | .coupled _ _ α _ _ _ _ | .approx _ _ α _ _ _ _ _ => some α)
      | s.restore; return none
    let some β := (match t with | .coupled _ _ _ β _ _ _ | .approx _ _ _ β _ _ _ _ => some β)
      | s.restore; return none
    unless ← isDefEqRO α β <&&> isDefEqRO t.lhs t.rhs do
      s.restore
      return none
    if ← isEqRel α t.rel then
      match t with
      | .coupled u _ _ _ μ₁ _ _ =>
        g.assign (mkApp2 (mkConst ``rhl_rnd_eq [u]) α μ₁)
        return some []
      | .approx u _ _ _ μ₁ _ R ε =>
        let lemmaApp := mkAppN (mkConst ``approx_refl [u]) #[α, μ₁, R, ε]
        let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp)
          | s.restore; return none
        let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
        g.assign (mkApp lemmaApp m)
        let (_, g1) ← m.mvarId!.intro `a
        let (_, g2) ← g1.intro `a_mem
        let rem ← tryCloseRefl g2
        if rem.isEmpty then return some []
        s.restore; return none
    let lemmaApp ← match t with
      | .coupled u _ _ _ μ₁ _ R =>
        pure (mkAppN (mkConst ``rhl_refl [u]) #[α, μ₁, R])
      | .approx u _ _ _ μ₁ _ R ε =>
        pure (mkAppN (mkConst ``approx_refl [u]) #[α, μ₁, R, ε])
    let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp)
      | s.restore; return none
    let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
    g.assign (mkApp lemmaApp m)
    let (_, g1) ← m.mvarId!.intro `a
    let (_, g2) ← g1.intro `a_mem
    let g2 ← headBetaPRHLGoal g2
    let rem ← tryCloseRefl g2
    if closeOnly && !rem.isEmpty then
      s.restore
      return none
    return some rem

private def elabEquivOrBij (eStx : TSyntax `term) (α β : Expr) :
    TacticM (Expr × Option Expr × Option MVarId) := do
  let equivTy ← mkAppM ``Equiv #[α, β]
  if let some e ← tryElabWithExpected? eStx equivTy then
    return (e, none, none)
  let fnTy ← mkArrow α β
  if let some f ← tryElabWithExpected? eStx fnTy then
    let bijTy ← mkAppM ``Function.Bijective #[f]
    let mBij ← mkFreshExprSyntheticOpaqueMVar bijTy
    let e ← mkAppM ``Equiv.ofBijective #[f, mBij]
    return (e, some f, some mBij.mvarId!)
  let eRaw ← elabTerm eStx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let eRaw ← instantiateMVars eRaw
  let ty ← whnfR (← inferType eRaw)
  if ty.isAppOfArity ``Equiv 2 then
    let dom := ty.getArg! 0
    let cod := ty.getArg! 1
    if ← isDefEqRO dom α <&&> isDefEqRO cod β then
      return (eRaw, none, none)
    throwError "rhl_rnd: equivalence has type{indentExpr ty}\n\
      expected{indentExpr equivTy}"
  if let .forallE _ dom body _ := ty then
    if !body.hasLooseBVars then
      if ← isDefEqRO dom α <&&> isDefEqRO body β then
        let bijTy ← mkAppM ``Function.Bijective #[eRaw]
        let mBij ← mkFreshExprSyntheticOpaqueMVar bijTy
        let e ← mkAppM ``Equiv.ofBijective #[eRaw, mBij]
        return (e, some eRaw, some mBij.mvarId!)
      throwError "rhl_rnd: function has type{indentExpr ty}\n\
        expected{indentExpr fnTy}"
  throwError "rhl_rnd: expected an equivalence{indentExpr equivTy}\n\
    or bijection{indentExpr fnTy}\ngot{indentExpr ty}"

/-! ### Public syntax and elaborators -/

/-- `rhl_pure` applies `rhl_pure` (or `approx_pure`) to a `Coupled` / `ApproxCoupled` goal whose
sides normalize to `PMF.pure a` and `PMF.pure b`, leaving `R a b` (and closing it by `rfl` when
trivial). -/
syntax (name := rhlPure) "rhl_pure" : tactic

@[inherit_doc rhlPure]
elab_rules : tactic
  | `(tactic| rhl_pure) => withMainContext do
    let goal ← getMainGoal
    let some rem ← tryPureCore? goal
      | do
        let (g, t) ← normalizePRHLGoal goal
        g.withContext do
          throwError "rhl_pure: expected both sides to be `PMF.pure`\n\
            Left:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"
    replaceMainGoal rem

/-- Side selector (`left` or `right`) for one-sided `rhl_bind`. -/
syntax rhlBindSide := &"left" <|> &"right"

/-- `rhl_bind` applies sequential or one-sided monadic coupling rules on a `Coupled` or
`ApproxCoupled` goal:
* `rhl_bind` peels identical leading `PMF.bind` distributions (`rhl_bind_same`), splits distinct
  leading binds with a fresh relation (`rhl_bind`), or peels a single-sided bind (`rhl_bind_left` /
  `rhl_bind_right`).
* `rhl_bind using R [with a₁ a₂ hR]` splits both leading binds across the intermediate relation `R`.
* `rhl_bind left [with x]` / `rhl_bind right [with y]` peels only the left or right leading bind. -/
syntax (name := rhlBind) "rhl_bind" (ppSpace rhlBindSide)? (" using " term)?
  (" with" (ppSpace colGt binderIdent)+)? : tactic

@[inherit_doc rhlBind]
elab_rules : tactic
  | `(tactic| rhl_bind $[$side?]? $[using $rStx?]? $[with $bs*]?) =>
    withMainContext do
      let sideKind? : Option Bool ← match side? with
        | some s => match s with
          | `(rhlBindSide| left) => pure (some true)
          | `(rhlBindSide| right) => pure (some false)
          | _ => throwUnsupportedSyntax
        | none => pure none
      let names : Array Name := (bs.getD #[]).map fun
        | `(binderIdent| $id:ident) => id.getId
        | _ => `_
      let (g, t) ← normalizePRHLGoal (← getMainGoal)
      let l := t.lhs.cleanupAnnotations
      let r := t.rhs.cleanupAnnotations
      let lBind := l.isAppOfArity ``PMF.bind 4
      let rBind := r.isAppOfArity ``PMF.bind 4
      if sideKind?.isSome && rStx?.isSome then
        throwError "rhl_bind: `using` cannot be combined with `left` or `right`"
      if sideKind? == some true then
        unless lBind do
          throwError "rhl_bind left: left side is not a `PMF.bind`{indentExpr t.lhs}"
        let g' ← applyBindOneSided g t true (l.getArg! 2) (l.getArg! 3) t.rhs names[0]?
        replaceMainGoal [g']
        return
      if sideKind? == some false then
        unless rBind do
          throwError "rhl_bind right: right side is not a `PMF.bind`{indentExpr t.rhs}"
        let g' ← applyBindOneSided g t false (r.getArg! 2) (r.getArg! 3) t.lhs names[0]?
        replaceMainGoal [g']
        return
      if rStx?.isSome then
        unless lBind && rBind do
          throwError "rhl_bind using: both sides must expose `PMF.bind`\n\
            Left:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"
        let gs ← applyBindSplit g t (l.getArg! 2) (l.getArg! 3) (r.getArg! 2) (r.getArg! 3)
          rStx? names
        replaceMainGoal gs
        return
      if lBind && rBind then
        let μ₁ := l.getArg! 2; let f₁ := l.getArg! 3
        let μ₂ := r.getArg! 2; let f₂ := r.getArg! 3
        if names.size <= 1 && (← g.withContext (isDefEqRO μ₁ μ₂)) then
          let g' ← applyBindSame g t μ₁ f₁ f₂ names[0]?
          replaceMainGoal [g']
        else
          let gs ← applyBindSplit g t μ₁ f₁ μ₂ f₂ none names
          replaceMainGoal gs
      else if lBind then
        let g' ← applyBindOneSided g t true (l.getArg! 2) (l.getArg! 3) t.rhs names[0]?
        replaceMainGoal [g']
      else if rBind then
        let g' ← applyBindOneSided g t false (r.getArg! 2) (r.getArg! 3) t.lhs names[0]?
        replaceMainGoal [g']
      else
        throwError "rhl_bind: neither side exposes `PMF.bind`\n\
          Left:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"

/-- `rhl_rnd [using e] [with x]` couples random sampling steps in `Coupled` / `ApproxCoupled`:
* `rhl_rnd using e [with x]` couples leading `PMF.uniformOfFintype` (or `ProbComp.uniform` / `$ᵗ`)
  draws along an equivalence `e : α ≃ β` (or bijection `f : α → β`), handling both `bind`/`map`
  continuations and bare uniform draws.
* `rhl_rnd [with x]` couples identical leading distributions (`rhl_bind_same` / `rhl_rnd_eq`). -/
syntax (name := rhlRnd) "rhl_rnd" (" using " term)? (" with " binderIdent)? : tactic

@[inherit_doc rhlRnd]
elab_rules : tactic
  | `(tactic| rhl_rnd $[using $eStx?]? $[with $bStx?]?) => withMainContext do
    let reqName? : Option Name := bStx?.map fun
      | `(binderIdent| $id:ident) => id.getId
      | _ => `_
    let (g, t) ← normalizePRHLGoal (← getMainGoal)
    let l := t.lhs.cleanupAnnotations
    let r := t.rhs.cleanupAnnotations
    match eStx? with
    | some eStx =>
      g.withContext do
        let mut gCur := g
        let mut tCur := t
        let mut lCur := l
        let mut rCur := r
        if lCur.isAppOfArity ``PMF.bind 4 && !rCur.isAppOfArity ``PMF.bind 4 &&
            (uniformDom? rCur).isSome then
          let (rW, hr) ← wrapBindPure rCur
          gCur ← rebuildPRHLGoal gCur tCur lCur rW none (some hr)
          let some tNew := classifyPRHLGoal? (← instantiateMVars (← gCur.getType))
            | throwError "rhl_rnd: internal error wrapping right uniform draw"
          tCur := tNew; lCur := tCur.lhs.cleanupAnnotations; rCur := tCur.rhs.cleanupAnnotations
        else if !lCur.isAppOfArity ``PMF.bind 4 && rCur.isAppOfArity ``PMF.bind 4 &&
            (uniformDom? lCur).isSome then
          let (lW, hl) ← wrapBindPure lCur
          gCur ← rebuildPRHLGoal gCur tCur lW rCur (some hl) none
          let some tNew := classifyPRHLGoal? (← instantiateMVars (← gCur.getType))
            | throwError "rhl_rnd: internal error wrapping left uniform draw"
          tCur := tNew; lCur := tCur.lhs.cleanupAnnotations; rCur := tCur.rhs.cleanupAnnotations
        if lCur.isAppOfArity ``PMF.bind 4 && rCur.isAppOfArity ``PMF.bind 4 then
          let some (α, instFα, instNα) := uniformDom? (lCur.getArg! 2)
            | throwError "rhl_rnd using: left draw is not `PMF.uniformOfFintype`\
                {indentExpr (lCur.getArg! 2)}"
          let some (β, instFβ, instNβ) := uniformDom? (rCur.getArg! 2)
            | throwError "rhl_rnd using: right draw is not `PMF.uniformOfFintype`\
                {indentExpr (rCur.getArg! 2)}"
          let f₁ := lCur.getArg! 3
          let f₂ := rCur.getArg! 3
          let (e, fn?, bijGoal?) ← elabEquivOrBij eStx α β
          let u ← getDecLevel α
          let v ← getDecLevel β
          let chosen := match reqName? with
            | some n => if n == `_ then `x else n
            | none => binderNameOf f₁ `x
          let lemmaApp ← match tCur with
            | .coupled v₁ v₂ γ₁ γ₂ _ _ S =>
              pure (mkAppN (mkConst ``rhl_rnd_bind [u, v, v₁, v₂])
                #[α, β, γ₁, γ₂, instFα, instNα, instFβ, instNβ, e, f₁, f₂, S])
            | .approx v₁ v₂ γ₁ γ₂ _ _ S ε =>
              pure (mkAppN (mkConst ``approx_rnd_bind [u, v, v₁, v₂])
                #[α, β, γ₁, γ₂, instFα, instNα, instFβ, instNβ, e, f₁, f₂, S, ε])
          let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp)
            | throwError "rhl_rnd: internal error applying `rhl_rnd_bind`"
          let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← gCur.getTag)
          gCur.assign (mkApp lemmaApp m)
          let (xFVar, g1) ← m.mvarId!.intro chosen
          let g1 ← g1.withContext do
            let some t1 := classifyPRHLGoal? (← instantiateMVars (← g1.getType)) | return g1
            let xE := Expr.fvar xFVar
            match fn? with
            | some f =>
              g1.replaceTargetDefEq (t1.rebuild (f₁.beta #[xE]) (f₂.beta #[f.beta #[xE]]))
            | none =>
              let ea ← mkAppM ``DFunLike.coe #[e, xE]
              let (ea', hEa?) ← simpEquivExpr ea
              match hEa? with
              | some hEq =>
                let ctx ← withLocalDeclD `_y β fun y =>
                  mkLambdaFVars #[y] (t1.rebuild (f₁.beta #[xE]) (mkApp f₂ y))
                let hTarget ← mkCongrArg ctx hEq
                let newProp := t1.rebuild (f₁.beta #[xE]) (f₂.beta #[ea'])
                g1.replaceTargetEq newProp (← castEqProof (← instantiateMVars (← g1.getType))
                  newProp hTarget)
              | none =>
                if ea' != ea then
                  g1.replaceTargetDefEq (t1.rebuild (f₁.beta #[xE]) (f₂.beta #[ea']))
                else return g1
          let g2 ← headBetaPRHLGoal g1
          replaceMainGoal ([g2] ++ bijGoal?.toList)
        else if let (some (α, instFα, instNα), some (β, instFβ, instNβ)) :=
            (uniformDom? lCur, uniformDom? rCur) then
          let (e, fn?, bijGoal?) ← elabEquivOrBij eStx α β
          let u ← getDecLevel α
          let v ← getDecLevel β
          let rndPf := mkAppN (mkConst ``rhl_rnd [u, v]) #[α, β, instFα, instNα, instFβ, instNβ, e]
          let baseRel ← withLocalDeclD `a α fun a =>
            withLocalDeclD `b β fun b => do
              mkLambdaFVars #[a, b] (← mkEq b (← mkAppM ``DFunLike.coe #[e, a]))
          if ← isDefEqRO tCur.rel baseRel then
            match tCur with
            | .coupled .. =>
              gCur.assign rndPf
              replaceMainGoal bijGoal?.toList
            | .approx _ _ _ _ μ₁ μ₂ R ε =>
              let iffPf := mkApp5 (mkConst ``approxCoupled_zero_iff [u, v]) α β μ₁ μ₂ R
              let zPf ← mkAppM ``Iff.mpr #[iffPf, rndPf]
              let zLe ← mkAppOptM ``zero_le #[some (mkConst ``ENNReal), none, none, none, some ε]
              let pf ← mkAppM ``approx_mono #[zPf, zLe]
              gCur.assign pf
              replaceMainGoal bijGoal?.toList
          else
            let chosen := match reqName? with
              | some n => if n == `_ then `a else n
              | none => `a
            let mkImageAndProof (a : Expr) : MetaM (Expr × Option Expr) := match fn?, bijGoal? with
              | some f, some gBij => do
                let hApp ← mkAppM ``Equiv.ofBijective_apply #[f, Expr.mvar gBij, a]
                return (f.beta #[a], some hApp)
              | _, _ => do
                let ea ← mkAppM ``DFunLike.coe #[e, a]
                simpEquivExpr ea
            let subTy ← withLocalDeclD chosen α fun a => do
              let (img, _) ← mkImageAndProof a
              mkForallFVars #[a] (mkApp2 tCur.rel a img).headBeta
            let m ← mkFreshExprSyntheticOpaqueMVar subTy (← gCur.getTag)
            let hImpl ← withLocalDeclD `a α fun a =>
              withLocalDeclD `b β fun b => do
                let ea ← mkAppM ``DFunLike.coe #[e, a]
                withLocalDeclD `hb (← mkEq b ea) fun hb => do
                  let motive ← withLocalDeclD `y β fun y => mkLambdaFVars #[y] (mkApp2 tCur.rel a y)
                  let (img, hImg?) ← mkImageAndProof a
                  let hb' ← match hImg? with
                    | some hApp => mkEqTrans hb hApp
                    | none => castEqProof b img hb
                  let body ← mkEqNDRec motive (mkApp m a) (← mkEqSymm hb')
                  mkLambdaFVars #[a, b, hb] body
            match tCur with
            | .coupled .. =>
              gCur.assign (← mkAppM ``rhl_conseq #[rndPf, hImpl])
            | .approx _ _ _ _ μ₁ μ₂ _ ε =>
              let iffPf := mkApp5 (mkConst ``approxCoupled_zero_iff [u, v]) α β μ₁ μ₂ baseRel
              let zPf ← mkAppM ``Iff.mpr #[iffPf, rndPf]
              let zLe ← mkAppOptM ``zero_le #[some (mkConst ``ENNReal), none, none, none, some ε]
              let mPf ← mkAppM ``approx_mono #[zPf, zLe]
              gCur.assign (← mkAppM ``approx_conseq #[mPf, hImpl])
            let (_, g1) ← m.mvarId!.intro chosen
            let rem ← tryCloseRefl (← headBetaPRHLGoal g1)
            replaceMainGoal (rem ++ bijGoal?.toList)
        else
          throwError "rhl_rnd using: expected uniform draws (`PMF.uniformOfFintype` or `$ᵗ`) on \
            both sides\nLeft:{indentExpr tCur.lhs}\nRight:{indentExpr tCur.rhs}"
    | none =>
      if l.isAppOfArity ``PMF.bind 4 && r.isAppOfArity ``PMF.bind 4 then
        let μ₁ := l.getArg! 2; let μ₂ := r.getArg! 2
        if ← g.withContext (isDefEqRO μ₁ μ₂) then
          let g' ← applyBindSame g t μ₁ (l.getArg! 3) (r.getArg! 3) reqName?
          replaceMainGoal [g']
          return
      if !l.isAppOfArity ``PMF.bind 4 && r.isAppOfArity ``PMF.bind 4 then
        let μ₂ := r.getArg! 2
        if ← g.withContext (isDefEqRO l μ₂) then
          let (lW, hl) ← g.withContext (wrapBindPure l)
          let gW ← rebuildPRHLGoal g t lW r (some hl) none
          let some tW := classifyPRHLGoal? (← instantiateMVars (← gW.getType))
            | throwError "rhl_rnd: internal error wrapping left draw"
          let g' ← applyBindSame gW tW μ₂ (lW.getArg! 3) (r.getArg! 3) reqName?
          replaceMainGoal [g']
          return
      if l.isAppOfArity ``PMF.bind 4 && !r.isAppOfArity ``PMF.bind 4 then
        let μ₁ := l.getArg! 2
        if ← g.withContext (isDefEqRO μ₁ r) then
          let (rW, hr) ← g.withContext (wrapBindPure r)
          let gW ← rebuildPRHLGoal g t l rW none (some hr)
          let some tW := classifyPRHLGoal? (← instantiateMVars (← gW.getType))
            | throwError "rhl_rnd: internal error wrapping right draw"
          let g' ← applyBindSame gW tW μ₁ (l.getArg! 3) (rW.getArg! 3) reqName?
          replaceMainGoal [g']
          return
      if let some rem ← tryReflCore? g (closeOnly := false) then
        replaceMainGoal rem
        return
      throwError "rhl_rnd: leading distributions do not match; supply `using e` for a bijective \
        coupling\nLeft:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"

/-- `rhl_cond` applies lockstep `if`/`else` branching (`rhl_cond` / `rhl_cond_same`, or their
`ApproxCoupled` analogues) to a coupling goal whose sides expose `ite`. -/
syntax (name := rhlCond) "rhl_cond" : tactic

@[inherit_doc rhlCond]
elab_rules : tactic
  | `(tactic| rhl_cond) => withMainContext do
    let goal ← getMainGoal
    let some gs ← tryCondCore? goal
      | do
        let (g, t) ← normalizePRHLGoal goal
        g.withContext do
          throwError "rhl_cond: expected `if ... then ... else ...` on both sides\n\
            Left:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"
    replaceMainGoal gs

private def checkCouplingMatch (tacticName : String) (α β μ₁ μ₂ α' β' μ₁' μ₂' hTy : Expr) :
    MetaM Unit := do
  unless ← isDefEqRO α α' <&&> isDefEqRO β β' <&&> isDefEqRO μ₁ μ₁' <&&> isDefEqRO μ₂ μ₂' do
    throwError "{tacticName}: coupling hypothesis{indentExpr hTy}\n\
      does not match target distributions\nLeft:{indentExpr μ₁}\nRight:{indentExpr μ₂}"

/-- `rhl_conseq R` weakens the postcondition of a `Coupled` or `ApproxCoupled` goal by introducing
a stronger relation `R`; `rhl_conseq using h` discharges the coupling from an existing coupling
hypothesis `h`, leaving the postcondition implication (and tolerance monotonicity if needed). -/
syntax (name := rhlConseq) "rhl_conseq" (" using")? ppSpace colGt term : tactic

@[inherit_doc rhlConseq]
elab_rules : tactic
  | `(tactic| rhl_conseq $[using%$uTok?]? $argStx) => withMainContext do
    let goal ← getMainGoal
    let orig ← instantiateMVars (← goal.getType)
    let some t := classifyPRHLGoal? orig
      | throwError "rhl_conseq: expected a `Coupled` or `ApproxCoupled` goal{indentExpr orig}"
    if uTok?.isSome then
      let hExpr ← elabTerm argStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let hExpr ← instantiateMVars hExpr
      let hTy ← instantiateMVars (← inferType hExpr)
      match t, classifyPRHLGoal? hTy with
      | .coupled u v α β μ₁ μ₂ S, some (.coupled _ _ α' β' μ₁' μ₂' R) =>
        checkCouplingMatch "rhl_conseq using" α β μ₁ μ₂ α' β' μ₁' μ₂' hTy
        let implTy ← withLocalDeclD `a α fun a =>
          withLocalDeclD `b β fun b =>
            mkForallFVars #[a, b]
              (mkForall `hR .default (mkApp2 R a b).headBeta (mkApp2 S a b).headBeta)
        let m ← mkFreshExprSyntheticOpaqueMVar implTy (← goal.getTag)
        goal.assign (mkAppN (mkConst ``rhl_conseq [u, v]) #[α, β, μ₁, μ₂, R, S, hExpr, m])
        replaceMainGoal [m.mvarId!]
      | .approx u v α β μ₁ μ₂ S ε, some (.approx _ _ α' β' μ₁' μ₂' R ε') =>
        checkCouplingMatch "rhl_conseq using" α β μ₁ μ₂ α' β' μ₁' μ₂' hTy
        let implTy ← withLocalDeclD `a α fun a =>
          withLocalDeclD `b β fun b =>
            mkForallFVars #[a, b]
              (mkForall `hR .default (mkApp2 R a b).headBeta (mkApp2 S a b).headBeta)
        let m ← mkFreshExprSyntheticOpaqueMVar implTy (← goal.getTag)
        let cPf := mkAppN (mkConst ``approx_conseq [u, v]) #[α, β, μ₁, μ₂, R, S, ε', hExpr, m]
        if ← isDefEqRO ε' ε then
          goal.assign cPf
          replaceMainGoal [m.mvarId!]
        else
          let leTy ← mkAppM ``LE.le #[ε', ε]
          let mLe ← mkFreshExprSyntheticOpaqueMVar leTy (← goal.getTag)
          goal.assign (mkAppN (mkConst ``approx_mono [u, v]) #[α, β, μ₁, μ₂, S, ε', ε, cPf, mLe])
          replaceMainGoal [m.mvarId!, mLe.mvarId!]
      | .approx u v α β μ₁ μ₂ S ε, some (.coupled _ _ α' β' μ₁' μ₂' R) =>
        checkCouplingMatch "rhl_conseq using" α β μ₁ μ₂ α' β' μ₁' μ₂' hTy
        let implTy ← withLocalDeclD `a α fun a =>
          withLocalDeclD `b β fun b =>
            mkForallFVars #[a, b]
              (mkForall `hR .default (mkApp2 R a b).headBeta (mkApp2 S a b).headBeta)
        let m ← mkFreshExprSyntheticOpaqueMVar implTy (← goal.getTag)
        let hC := mkAppN (mkConst ``rhl_conseq [u, v]) #[α, β, μ₁, μ₂, R, S, hExpr, m]
        let iffPf := mkApp5 (mkConst ``approxCoupled_zero_iff [u, v]) α β μ₁ μ₂ S
        let hZ ← mkAppM ``Iff.mpr #[iffPf, hC]
        let zLe ← mkAppOptM ``zero_le #[some (mkConst ``ENNReal), none, none, none, some ε]
        let pf ← mkAppM ``approx_mono #[hZ, zLe]
        goal.assign pf
        replaceMainGoal [m.mvarId!]
      | _, _ =>
        throwError "rhl_conseq using: incompatible coupling hypothesis{indentExpr hTy}\n\
          for goal{indentExpr orig}"
    else
      match t with
      | .coupled u v α β μ₁ μ₂ S =>
        let relTy ← mkArrow α (← mkArrow β (mkSort .zero))
        let R ← elabTermEnsuringType argStx (some relTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        let R ← instantiateMVars R
        let m1 ← mkFreshExprSyntheticOpaqueMVar
          (mkApp5 (mkConst ``Coupled [u, v]) α β μ₁ μ₂ R) (← goal.getTag)
        let implTy ← withLocalDeclD `a α fun a =>
          withLocalDeclD `b β fun b =>
            mkForallFVars #[a, b]
              (mkForall `hR .default (mkApp2 R a b).headBeta (mkApp2 S a b).headBeta)
        let m2 ← mkFreshExprSyntheticOpaqueMVar implTy (← goal.getTag)
        goal.assign (mkAppN (mkConst ``rhl_conseq [u, v]) #[α, β, μ₁, μ₂, R, S, m1, m2])
        replaceMainGoal [m1.mvarId!, m2.mvarId!]
      | .approx u v α β μ₁ μ₂ S ε =>
        let relTy ← mkArrow α (← mkArrow β (mkSort .zero))
        let R ← elabTermEnsuringType argStx (some relTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        let R ← instantiateMVars R
        let m1 ← mkFreshExprSyntheticOpaqueMVar
          (mkApp6 (mkConst ``ApproxCoupled [u, v]) α β μ₁ μ₂ R ε) (← goal.getTag)
        let implTy ← withLocalDeclD `a α fun a =>
          withLocalDeclD `b β fun b =>
            mkForallFVars #[a, b]
              (mkForall `hR .default (mkApp2 R a b).headBeta (mkApp2 S a b).headBeta)
        let m2 ← mkFreshExprSyntheticOpaqueMVar implTy (← goal.getTag)
        goal.assign (mkAppN (mkConst ``approx_conseq [u, v]) #[α, β, μ₁, μ₂, R, S, ε, m1, m2])
        replaceMainGoal [m1.mvarId!, m2.mvarId!]

/-! ### `rhl_prob_le` reduction from probability, advantage, and closeness goals -/

private def parseOuterMeasure? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``DFunLike.coe 6 then
    let args := e.getAppArgs
    let fn := args[4]!.cleanupAnnotations
    if fn.isAppOfArity ``PMF.toOuterMeasure 2 then
      some (fn.getArg! 0, fn.getArg! 1, args[5]!)
    else none
  else none

private def parsePrTrue? (e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``ENNReal.toReal 1 then
    let inner := (e.getArg! 0).cleanupAnnotations
    if inner.isAppOfArity ``DFunLike.coe 6 then
      let args := inner.getAppArgs
      if args[5]!.isConstOf ``Bool.true then
        let ty ← whnfR args[0]!
        if ty.isAppOfArity ``PMF 1 && (ty.getArg! 0).isConstOf ``Bool then
          return some args[4]!
  return none

private def parsePMFApply? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``DFunLike.coe 6 then
    let args := e.getAppArgs
    let ty ← whnfR args[0]!
    if ty.isAppOfArity ``PMF 1 then
      return some (ty.getArg! 0, args[4]!, args[5]!)
  return none

private def predOfSet (α S : Expr) : MetaM Expr := do
  let s := S.cleanupAnnotations
  if s.isAppOfArity ``Set.ofPred 2 then return s.getArg! 1
  withLocalDeclD `x α fun x => do
    let mem ← mkAppM ``Membership.mem #[S, x]
    mkLambdaFVars #[x] mem

private def mkEqPred (α a : Expr) : MetaM Expr :=
  withLocalDeclD `x α fun x => do
    mkLambdaFVars #[x] (← mkEq x a)

private def mkPredTrue : MetaM Expr :=
  withLocalDeclD `b (mkConst ``Bool) fun b => do
    mkLambdaFVars #[b] (← mkEq b (mkConst ``Bool.true))

private def mkImpliesRel (α β P Q : Expr) : MetaM Expr :=
  withLocalDeclD `a α fun a =>
    withLocalDeclD `b β fun b => do
      mkLambdaFVars #[a, b] (← mkArrow (P.beta #[a]) (Q.beta #[b]))

private def mkIffRel (α β P Q : Expr) : MetaM Expr :=
  withLocalDeclD `a α fun a =>
    withLocalDeclD `b β fun b =>
      mkLambdaFVars #[a, b] (mkApp2 (mkConst ``Iff) (P.beta #[a]) (Q.beta #[b]))

private def dispatchProbRel (goal : MVarId) (α β μ₁ μ₂ P Q : Expr) (isIff : Bool)
    (usingStx? : Option (TSyntax `term)) (finish : Expr → Expr → MetaM Expr) :
    TacticM (List MVarId) := do
  let u ← getDecLevel α
  let v ← getDecLevel β
  let defaultRel ← if isIff then mkIffRel α β P Q else mkImpliesRel α β P Q
  let mkImplTy (R : Expr) : MetaM Expr :=
    withLocalDeclD `a α fun a =>
      withLocalDeclD `b β fun b => do
        let body ←
          if isIff then pure (mkApp2 (mkConst ``Iff) (P.beta #[a]) (Q.beta #[b]))
          else mkArrow (P.beta #[a]) (Q.beta #[b])
        mkForallFVars #[a, b] (mkForall `hR .default (mkApp2 R a b).headBeta body)
  match usingStx? with
  | none =>
    let mC ← mkFreshExprSyntheticOpaqueMVar
      (mkApp5 (mkConst ``Coupled [u, v]) α β μ₁ μ₂ defaultRel) (← goal.getTag)
    let idImpl ← withLocalDeclD `a α fun a =>
      withLocalDeclD `b β fun b =>
        withLocalDeclD `h (mkApp2 defaultRel a b).headBeta fun h =>
          mkLambdaFVars #[a, b, h] h
    goal.assign (← finish mC idImpl)
    return [mC.mvarId!]
  | some stx =>
    let relTy ← mkArrow α (← mkArrow β (mkSort .zero))
    if let some R ← tryElabWithExpected? stx relTy then
      let mC ← mkFreshExprSyntheticOpaqueMVar
        (mkApp5 (mkConst ``Coupled [u, v]) α β μ₁ μ₂ R) (← goal.getTag)
      let mImpl ← mkFreshExprSyntheticOpaqueMVar (← mkImplTy R) (← goal.getTag)
      goal.assign (← finish mC mImpl)
      return [mC.mvarId!, mImpl.mvarId!]
    let hExpr ← elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let hExpr ← instantiateMVars hExpr
    let hTy ← instantiateMVars (← inferType hExpr)
    let some (.coupled _ _ α' β' μ₁' μ₂' R) := classifyPRHLGoal? hTy
      | throwError "rhl_prob_le using: expected a relation `α → β → Prop` or a `Coupled` proof, \
          got{indentExpr hTy}"
    checkCouplingMatch "rhl_prob_le using" α β μ₁ μ₂ α' β' μ₁' μ₂' hTy
    let mImpl ← mkFreshExprSyntheticOpaqueMVar (← mkImplTy R) (← goal.getTag)
    goal.assign (← finish hExpr mImpl)
    return [mImpl.mvarId!]

private def dispatchApproxProbRel (goal : MVarId) (α β μ₁ μ₂ P Q ε : Expr)
    (usingStx? : Option (TSyntax `term)) (finish : Expr → Expr → MetaM Expr) :
    TacticM (List MVarId) := do
  let u ← getDecLevel α
  let v ← getDecLevel β
  let defaultRel ← mkImpliesRel α β P Q
  let mkImplTy (R : Expr) : MetaM Expr :=
    withLocalDeclD `a α fun a =>
      withLocalDeclD `b β fun b => do
        let imp ← mkArrow (P.beta #[a]) (Q.beta #[b])
        mkForallFVars #[a, b] (mkForall `hR .default (mkApp2 R a b).headBeta imp)
  match usingStx? with
  | none =>
    let mC ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``ApproxCoupled [u, v]) α β μ₁ μ₂ defaultRel ε) (← goal.getTag)
    let idImpl ← withLocalDeclD `a α fun a =>
      withLocalDeclD `b β fun b =>
        withLocalDeclD `h (mkApp2 defaultRel a b).headBeta fun h =>
          mkLambdaFVars #[a, b, h] h
    goal.assign (← finish mC idImpl)
    return [mC.mvarId!]
  | some stx =>
    let relTy ← mkArrow α (← mkArrow β (mkSort .zero))
    if let some R ← tryElabWithExpected? stx relTy then
      let mC ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``ApproxCoupled [u, v]) α β μ₁ μ₂ R ε) (← goal.getTag)
      let mImpl ← mkFreshExprSyntheticOpaqueMVar (← mkImplTy R) (← goal.getTag)
      goal.assign (← finish mC mImpl)
      return [mC.mvarId!, mImpl.mvarId!]
    let hExpr ← elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let hExpr ← instantiateMVars hExpr
    let hTy ← instantiateMVars (← inferType hExpr)
    let some (.approx _ _ α' β' μ₁' μ₂' R ε') := classifyPRHLGoal? hTy
      | throwError "rhl_prob_le using: expected a relation `α → β → Prop` or an `ApproxCoupled` \
          proof, got{indentExpr hTy}"
    checkCouplingMatch "rhl_prob_le using" α β μ₁ μ₂ α' β' μ₁' μ₂' hTy
    unless ← isDefEqRO ε' ε do
      throwError "rhl_prob_le using: approximate coupling tolerance{indentExpr ε'}\n\
        does not match target tolerance{indentExpr ε}"
    let mImpl ← mkFreshExprSyntheticOpaqueMVar (← mkImplTy R) (← goal.getTag)
    goal.assign (← finish hExpr mImpl)
    return [mImpl.mvarId!]

private def rejectProbLeUsing (goalDesc : String) (uStx? : Option (TSyntax `term)) :
    MetaM Unit := do
  if uStx?.isSome then
    throwError "rhl_prob_le: `using` is not supported on {goalDesc} goals; \
      omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`"

/-- `rhl_prob_le [using R | using h]` reduces a probability inequality/equality, `Game.advantage`
bound, `CloseTo` goal, or `PMF` equality to a `Coupled` or `ApproxCoupled` goal:
* `μ₁.toOuterMeasure S ≤/= μ₂.toOuterMeasure T`, `Pr[μ₁, S] ≤/= Pr[μ₂, T]`, point-mass
  `μ₁ a ≤/= μ₂ b`, `Game.succProbability`, and `Pr[G₁] ≤/= Pr[G₂]` reduce to `Coupled` (with
  `P a → Q b` or `P a ↔ Q b` by default, or an explicit relation `R` or coupling proof `h` via
  `using`).
* `μ₁.toOuterMeasure S ≤ μ₂.toOuterMeasure T + ε` and `Pr[μ₁, S] ≤ Pr[μ₂, T] + ε.toReal` reduce to
  `ApproxCoupled` (also accepting `using R` or `using h`).
* `Game.advantage G₁ G₂ = 0` / `≤ 0` (in `ℝ≥0` or `ℝ`) and `μ₁ = μ₂` reduce to `Coupled · · Eq`
  (without `using`).
* `Game.advantage G₁ G₂ ≤ ε` (in `ℝ≥0` or `ℝ`) and `CloseTo μ₁ μ₂ ε` reduce to
  `ApproxCoupled · · Eq ε` (without `using`). -/
syntax (name := rhlProbLe) "rhl_prob_le" (" using " term)? : tactic

@[inherit_doc rhlProbLe]
elab_rules : tactic
  | `(tactic| rhl_prob_le $[using $uStx?]?) => withMainContext do
    let goal ← getMainGoal
    let target := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    -- 1. `CloseTo μ₁ μ₂ ε`
    if target.isAppOfArity ``CloseTo 4 then
      rejectProbLeUsing "`CloseTo`" uStx?
      let a := target.getAppArgs
      let α := a[0]!; let μ₁ := a[1]!; let μ₂ := a[2]!; let ε := a[3]!
      let u ← getDecLevel α
      let eqC := mkApp (mkConst ``Eq [.succ u]) α
      let m ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``ApproxCoupled [u, u]) α α μ₁ μ₂ eqC ε) (← goal.getTag)
      let iffPf := mkApp4 (mkConst ``approxCoupled_eq_iff_closeTo [u]) α μ₁ μ₂ ε
      goal.assign (← mkAppM ``Iff.mp #[iffPf, m])
      replaceMainGoal [m.mvarId!]
      return
    -- 2. Equalities: `advantage = 0`, `μ₁ = μ₂`, `succProbability`, `Pr`, `toOuterMeasure`, `μ a`
    if target.isAppOfArity ``Eq 3 then
      let a := target.getAppArgs
      let ty := a[0]!; let lhs := a[1]!.cleanupAnnotations; let rhs := a[2]!.cleanupAnnotations
      if lhs.isAppOfArity ``Game.advantage 2 then
        let g₁ := lhs.getArg! 0; let g₂ := lhs.getArg! 1
        let zeroNN ← mkNumeral (mkConst ``NNReal) 0
        if ← isDefEqRO rhs zeroNN then
          rejectProbLeUsing "`Game.advantage`" uStx?
          let bTy := mkConst ``Bool
          let eqB := mkApp (mkConst ``Eq [.succ .zero]) bTy
          let m ← mkFreshExprSyntheticOpaqueMVar
            (mkApp5 (mkConst ``Coupled [.zero, .zero]) bTy bTy g₁ g₂ eqB) (← goal.getTag)
          goal.assign (mkApp3 (mkConst ``advantage_eq_zero_of_coupled) g₁ g₂ m)
          replaceMainGoal [m.mvarId!]
          return
      if lhs.isAppOfArity ``NNReal.toReal 1 then
        let inner := (lhs.getArg! 0).cleanupAnnotations
        if inner.isAppOfArity ``Game.advantage 2 then
          let zeroR ← mkNumeral (mkConst ``Real) 0
          if ← isDefEqRO rhs zeroR then
            rejectProbLeUsing "`Game.advantage`" uStx?
            let g₁ := inner.getArg! 0; let g₂ := inner.getArg! 1
            let bTy := mkConst ``Bool
            let eqB := mkApp (mkConst ``Eq [.succ .zero]) bTy
            let m ← mkFreshExprSyntheticOpaqueMVar
              (mkApp5 (mkConst ``Coupled [.zero, .zero]) bTy bTy g₁ g₂ eqB) (← goal.getTag)
            let hNN := mkApp3 (mkConst ``advantage_eq_zero_of_coupled) g₁ g₂ m
            let hIff ← mkAppOptM ``NNReal.coe_eq_zero #[some inner]
            goal.assign (← mkAppM ``Iff.mpr #[hIff, hNN])
            replaceMainGoal [m.mvarId!]
            return
      if (← whnfR ty).isAppOfArity ``PMF 1 then
        rejectProbLeUsing "`PMF` equality" uStx?
        let α := (← whnfR ty).getArg! 0
        let u ← getDecLevel α
        let eqC := mkApp (mkConst ``Eq [.succ u]) α
        let m ← mkFreshExprSyntheticOpaqueMVar
          (mkApp5 (mkConst ``Coupled [u, u]) α α lhs rhs eqC) (← goal.getTag)
        let iffPf := mkApp3 (mkConst ``coupled_eq_iff [u]) α lhs rhs
        goal.assign (← mkAppM ``Iff.mp #[iffPf, m])
        replaceMainGoal [m.mvarId!]
        return
      if lhs.isAppOfArity ``Game.succProbability 1 && rhs.isAppOfArity ``Game.succProbability 1 then
        let g₁ := lhs.getArg! 0; let g₂ := rhs.getArg! 0
        let bTy := mkConst ``Bool
        let pTrue ← mkPredTrue
        let gs ← dispatchProbRel goal bTy bTy g₁ g₂ pTrue pTrue true uStx? fun hC hImpl =>
          mkAppM ``rhl_succProbability_eq #[hC, hImpl]
        replaceMainGoal gs
        return
      if let (some g₁, some g₂) := (← parsePrTrue? lhs, ← parsePrTrue? rhs) then
        let bTy := mkConst ``Bool
        let pTrue ← mkPredTrue
        let gs ← dispatchProbRel goal bTy bTy g₁ g₂ pTrue pTrue true uStx? fun hC hImpl => do
          let hEq ← mkAppM ``rhl_succProbability_eq #[hC, hImpl]
          mkCongrArg (mkConst ``NNReal.toReal) hEq
        replaceMainGoal gs
        return
      if lhs.isAppOfArity ``ENNReal.toReal 1 && rhs.isAppOfArity ``ENNReal.toReal 1 then
        if let (some (α, μ₁, S), some (β, μ₂, T)) :=
            (parseOuterMeasure? (lhs.getArg! 0), parseOuterMeasure? (rhs.getArg! 0)) then
          let P ← predOfSet α S
          let Q ← predOfSet β T
          let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q true uStx? fun hC hImpl =>
            mkAppM ``rhl_prob_toReal_eq #[hC, hImpl]
          replaceMainGoal gs
          return
      if let (some (α, μ₁, S), some (β, μ₂, T)) :=
          (parseOuterMeasure? lhs, parseOuterMeasure? rhs) then
        let P ← predOfSet α S
        let Q ← predOfSet β T
        let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q true uStx? fun hC hImpl =>
          mkAppM ``rhl_prob_eq #[hC, hImpl]
        replaceMainGoal gs
        return
      if let (some (α, μ₁, x₁), some (β, μ₂, x₂)) :=
          (← parsePMFApply? lhs, ← parsePMFApply? rhs) then
        let P ← mkEqPred α x₁
        let Q ← mkEqPred β x₂
        let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q true uStx? fun hC hImpl => do
          let hEq ← mkAppM ``rhl_prob_eq #[hC, hImpl]
          let h1 ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[μ₁, x₁]
          let h2 ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[μ₂, x₂]
          mkEqTrans (← mkEqSymm h1) (← mkEqTrans hEq h2)
        replaceMainGoal gs
        return
    -- 3. Inequalities (`LE.le`)
    if target.isAppOfArity ``LE.le 4 then
      let a := target.getAppArgs
      let lhs := a[2]!.cleanupAnnotations
      let rhs := a[3]!.cleanupAnnotations
      -- 3a. `Game.advantage G₁ G₂ ≤ ε` (in `ℝ≥0`)
      if lhs.isAppOfArity ``Game.advantage 2 then
        rejectProbLeUsing "`Game.advantage`" uStx?
        let g₁ := lhs.getArg! 0; let g₂ := lhs.getArg! 1
        let bTy := mkConst ``Bool
        let eqB := mkApp (mkConst ``Eq [.succ .zero]) bTy
        let zeroNN ← mkNumeral (mkConst ``NNReal) 0
        if ← isDefEqRO rhs zeroNN then
          let m ← mkFreshExprSyntheticOpaqueMVar
            (mkApp5 (mkConst ``Coupled [.zero, .zero]) bTy bTy g₁ g₂ eqB) (← goal.getTag)
          let hEq := mkApp3 (mkConst ``advantage_eq_zero_of_coupled) g₁ g₂ m
          goal.assign (← mkAppM ``le_of_eq #[hEq])
          replaceMainGoal [m.mvarId!]
          return
        let εENN ← mkAppM ``ENNReal.ofNNReal #[rhs]
        let m ← mkFreshExprSyntheticOpaqueMVar
          (mkApp6 (mkConst ``ApproxCoupled [.zero, .zero]) bTy bTy g₁ g₂ eqB εENN) (← goal.getTag)
        goal.assign (mkApp4 (mkConst ``advantage_le_of_approxCoupled) g₁ g₂ rhs m)
        replaceMainGoal [m.mvarId!]
        return
      -- 3b. `(Game.advantage G₁ G₂ : ℝ) ≤ ε`
      if lhs.isAppOfArity ``NNReal.toReal 1 then
        let inner := (lhs.getArg! 0).cleanupAnnotations
        if inner.isAppOfArity ``Game.advantage 2 then
          let g₁ := inner.getArg! 0; let g₂ := inner.getArg! 1
          let bTy := mkConst ``Bool
          let eqB := mkApp (mkConst ``Eq [.succ .zero]) bTy
          let zeroR ← mkNumeral (mkConst ``Real) 0
          if ← isDefEqRO rhs zeroR then
            rejectProbLeUsing "`Game.advantage`" uStx?
            let m ← mkFreshExprSyntheticOpaqueMVar
              (mkApp5 (mkConst ``Coupled [.zero, .zero]) bTy bTy g₁ g₂ eqB) (← goal.getTag)
            let hNN := mkApp3 (mkConst ``advantage_eq_zero_of_coupled) g₁ g₂ m
            let hIff ← mkAppOptM ``NNReal.coe_eq_zero #[some inner]
            let hEq ← mkAppM ``Iff.mpr #[hIff, hNN]
            goal.assign (← mkAppM ``le_of_eq #[hEq])
            replaceMainGoal [m.mvarId!]
            return
          if rhs.isAppOfArity ``NNReal.toReal 1 then
            rejectProbLeUsing "`Game.advantage`" uStx?
            let εNN := rhs.getArg! 0
            let εENN ← mkAppM ``ENNReal.ofNNReal #[εNN]
            let m ← mkFreshExprSyntheticOpaqueMVar
              (mkApp6 (mkConst ``ApproxCoupled [.zero, .zero]) bTy bTy g₁ g₂ eqB εENN)
              (← goal.getTag)
            let hNN := mkApp4 (mkConst ``advantage_le_of_approxCoupled) g₁ g₂ εNN m
            let hIff ← mkAppOptM ``NNReal.coe_le_coe #[some inner, some εNN]
            goal.assign (← mkAppM ``Iff.mpr #[hIff, hNN])
            replaceMainGoal [m.mvarId!]
            return
          if rhs.isAppOfArity ``ENNReal.toReal 1 then
            rejectProbLeUsing "`Game.advantage`" uStx?
            let εENN := rhs.getArg! 0
            let topInst ← synthInstance (mkApp (mkConst ``Top [.zero]) (mkConst ``ENNReal))
            let topE := mkApp2 (mkConst ``Top.top [.zero]) (mkConst ``ENNReal) topInst
            let mNe ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ne #[εENN, topE]) (← goal.getTag)
            let m ← mkFreshExprSyntheticOpaqueMVar
              (mkApp6 (mkConst ``ApproxCoupled [.zero, .zero]) bTy bTy g₁ g₂ eqB εENN)
              (← goal.getTag)
            goal.assign (mkApp5 (mkConst ``coe_advantage_le_of_approxCoupled) g₁ g₂ εENN mNe m)
            let mut rem := [m.mvarId!]
            if let some (_, μ, S) := parseOuterMeasure? εENN then
              mNe.mvarId!.assign (← mkAppM ``Cslib.Probability.PMF.toOuterMeasure_ne_top #[μ, S])
            else
              rem := [mNe.mvarId!, m.mvarId!]
            replaceMainGoal rem
            return
      -- 3c. `Game.succProbability G₁ ≤ Game.succProbability G₂`
      if lhs.isAppOfArity ``Game.succProbability 1 && rhs.isAppOfArity ``Game.succProbability 1 then
        let g₁ := lhs.getArg! 0; let g₂ := rhs.getArg! 0
        let bTy := mkConst ``Bool
        let pTrue ← mkPredTrue
        let gs ← dispatchProbRel goal bTy bTy g₁ g₂ pTrue pTrue false uStx? fun hC hImpl =>
          mkAppM ``rhl_succProbability_le #[hC, hImpl]
        replaceMainGoal gs
        return
      -- 3d. `Pr[G₁] ≤ Pr[G₂]` (`(G₁ true).toReal ≤ (G₂ true).toReal`)
      if let (some g₁, some g₂) := (← parsePrTrue? lhs, ← parsePrTrue? rhs) then
        let bTy := mkConst ``Bool
        let pTrue ← mkPredTrue
        let gs ← dispatchProbRel goal bTy bTy g₁ g₂ pTrue pTrue false uStx? fun hC hImpl =>
          mkAppM ``rhl_pr_le #[hC, hImpl]
        replaceMainGoal gs
        return
      -- 3e. `Pr[μ₁, S] ≤ Pr[μ₂, T]` (`(μ₁.toOuterMeasure S).toReal ≤ (μ₂.toOuterMeasure T).toReal`)
      if lhs.isAppOfArity ``ENNReal.toReal 1 && rhs.isAppOfArity ``ENNReal.toReal 1 then
        if let (some (α, μ₁, S), some (β, μ₂, T)) :=
            (parseOuterMeasure? (lhs.getArg! 0), parseOuterMeasure? (rhs.getArg! 0)) then
          let P ← predOfSet α S
          let Q ← predOfSet β T
          let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q false uStx? fun hC hImpl =>
            mkAppM ``rhl_prob_toReal_le #[hC, hImpl]
          replaceMainGoal gs
          return
      -- 3f. `μ₁.toOuterMeasure S ≤ μ₂.toOuterMeasure T`
      if let (some (α, μ₁, S), some (β, μ₂, T)) :=
          (parseOuterMeasure? lhs, parseOuterMeasure? rhs) then
        let P ← predOfSet α S
        let Q ← predOfSet β T
        let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q false uStx? fun hC hImpl =>
          mkAppM ``rhl_prob_le #[hC, hImpl]
        replaceMainGoal gs
        return
      -- 3g. Point-mass `μ₁ x₁ ≤ μ₂ x₂`
      if let (some (α, μ₁, x₁), some (β, μ₂, x₂)) :=
          (← parsePMFApply? lhs, ← parsePMFApply? rhs) then
        let P ← mkEqPred α x₁
        let Q ← mkEqPred β x₂
        let gs ← dispatchProbRel goal α β μ₁ μ₂ P Q false uStx? fun hC hImpl => do
          let hLe ← mkAppM ``rhl_prob_le #[hC, hImpl]
          let h1 ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[μ₁, x₁]
          let h2 ← mkAppM ``PMF.toOuterMeasure_apply_singleton #[μ₂, x₂]
          mkAppM ``le_of_eq_of_le #[← mkEqSymm h1, ← mkAppM ``le_of_le_of_eq #[hLe, h2]]
        replaceMainGoal gs
        return
      -- 3h. `μ₁.toOuterMeasure S ≤ μ₂.toOuterMeasure T + ε`
      if let some (α, μ₁, S) := parseOuterMeasure? lhs then
        if rhs.isAppOfArity ``HAdd.hAdd 6 then
          let hargs := rhs.getAppArgs
          let ennTy := mkConst ``ENNReal
          if ← isDefEqRO hargs[0]! ennTy <&&> isDefEqRO hargs[1]! ennTy then
            if let some (β, μ₂, T) := parseOuterMeasure? hargs[4]! then
              let ε := hargs[5]!
              let P ← predOfSet α S
              let Q ← predOfSet β T
              let gs ← dispatchApproxProbRel goal α β μ₁ μ₂ P Q ε uStx? fun hC hImpl =>
                mkAppM ``approx_prob_le #[hC, hImpl]
              replaceMainGoal gs
              return
      -- 3i. `Pr[μ₁, S] ≤ Pr[μ₂, T] + ε.toReal`
      if lhs.isAppOfArity ``ENNReal.toReal 1 then
        if let some (α, μ₁, S) := parseOuterMeasure? (lhs.getArg! 0) then
          if rhs.isAppOfArity ``HAdd.hAdd 6 then
            let hargs := rhs.getAppArgs
            let r1 := hargs[4]!.cleanupAnnotations
            let r2 := hargs[5]!.cleanupAnnotations
            if r1.isAppOfArity ``ENNReal.toReal 1 && r2.isAppOfArity ``ENNReal.toReal 1 then
              if let some (β, μ₂, T) := parseOuterMeasure? (r1.getArg! 0) then
                let ε := r2.getArg! 0
                let P ← predOfSet α S
                let Q ← predOfSet β T
                let topInst ← synthInstance (mkApp (mkConst ``Top [.zero]) (mkConst ``ENNReal))
                let topE := mkApp2 (mkConst ``Top.top [.zero]) (mkConst ``ENNReal) topInst
                let mNe ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ne #[ε, topE])
                  (← goal.getTag)
                let gs ← dispatchApproxProbRel goal α β μ₁ μ₂ P Q ε uStx? fun hC hImpl =>
                  mkAppM ``approx_prob_toReal_le #[mNe, hC, hImpl]
                if let some (_, μB, B) := parseOuterMeasure? ε then
                  mNe.mvarId!.assign
                    (← mkAppM ``Cslib.Probability.PMF.toOuterMeasure_ne_top #[μB, B])
                  replaceMainGoal gs
                else
                  replaceMainGoal (mNe.mvarId! :: gs)
                return
    throwError "rhl_prob_le: unsupported goal shape; expected a `PMF.toOuterMeasure`, \
      `Game.succProbability`, `Pr[·]`, `Game.advantage`, `CloseTo`, or `PMF` equality goal\
      {indentExpr target}"

/-- `rhl_step` automatically dispatches one pRHL proof step on a `Coupled` or `ApproxCoupled` goal:
1. closes immediately by reflexivity when both sides match and the postcondition is reflexive;
2. applies `rhl_pure` when both sides normalize to `PMF.pure`;
3. applies `rhl_cond` when both sides normalize to `if`/`else`;
4. applies `rhl_bind_same` when both sides share the same leading `PMF.bind` distribution;
5. applies `rhl_bind_left` / `rhl_bind_right` when only one side exposes a leading `PMF.bind`;
6. applies `rhl_refl` when both sides match (leaving `R a a`). -/
syntax (name := rhlStep) "rhl_step" : tactic

@[inherit_doc rhlStep]
elab_rules : tactic
  | `(tactic| rhl_step) => withMainContext do
    let goal ← getMainGoal
    if let some rem ← tryReflCore? goal (closeOnly := true) then
      replaceMainGoal rem
      return
    if let some rem ← tryPureCore? goal then
      replaceMainGoal rem
      return
    if let some rem ← tryCondCore? goal then
      replaceMainGoal rem
      return
    let (g, t) ← normalizePRHLGoal goal
    let l := t.lhs.cleanupAnnotations
    let r := t.rhs.cleanupAnnotations
    let lBind := l.isAppOfArity ``PMF.bind 4
    let rBind := r.isAppOfArity ``PMF.bind 4
    if lBind && rBind then
      let μ₁ := l.getArg! 2; let μ₂ := r.getArg! 2
      if ← g.withContext (isDefEqRO μ₁ μ₂) then
        let g' ← applyBindSame g t μ₁ (l.getArg! 3) (r.getArg! 3) none
        replaceMainGoal [g']
        return
    else if lBind then
      let μ₁ := l.getArg! 2
      if ← g.withContext (isDefEqRO μ₁ r) then
        let (rW, hr) ← g.withContext (wrapBindPure r)
        let gW ← rebuildPRHLGoal g t l rW none (some hr)
        let some tW := classifyPRHLGoal? (← instantiateMVars (← gW.getType))
          | throwError "rhl_step: internal error wrapping right draw"
        let g' ← applyBindSame gW tW μ₁ (l.getArg! 3) (rW.getArg! 3) none
        replaceMainGoal [g']
        return
      let g' ← applyBindOneSided g t true μ₁ (l.getArg! 3) t.rhs none
      replaceMainGoal [g']
      return
    else if rBind then
      let μ₂ := r.getArg! 2
      if ← g.withContext (isDefEqRO l μ₂) then
        let (lW, hl) ← g.withContext (wrapBindPure l)
        let gW ← rebuildPRHLGoal g t lW r (some hl) none
        let some tW := classifyPRHLGoal? (← instantiateMVars (← gW.getType))
          | throwError "rhl_step: internal error wrapping left draw"
        let g' ← applyBindSame gW tW μ₂ (lW.getArg! 3) (r.getArg! 3) none
        replaceMainGoal [g']
        return
      let g' ← applyBindOneSided g t false μ₂ (r.getArg! 3) t.lhs none
      replaceMainGoal [g']
      return
    if let some rem ← tryReflCore? g (closeOnly := false) then
      replaceMainGoal rem
      return
    g.withContext do
      throwError "rhl_step: no automatic rule applies; try `rhl_rnd using e` or \
        `rhl_bind using R`\nLeft:{indentExpr t.lhs}\nRight:{indentExpr t.rhs}"

end Cslib.Tactic.PRHL
