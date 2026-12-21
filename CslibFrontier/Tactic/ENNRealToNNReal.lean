/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Finiteness
public meta import Lean.Elab.Tactic.Location

/-!
# Reading a finite `ℝ≥0∞` statement in `ℝ≥0`

`ennreal_to_nnreal` transfers `ℝ≥0∞` goals and hypotheses (`≤`, `=`) into `ℝ≥0`, proving
finiteness side conditions with `finiteness` and pushing `ENNReal.toNNReal` through `+`, `*`, `∑`,
`^`, `⁻¹`, `/`, numerals and casts. Optional `[defs…]` lemmas are forwarded to the `simp` step
(for instance `ennreal_to_nnreal [Game.succProbability] using hle`).

## Main definitions

* `ennreal_to_nnreal`, `ennreal_to_nnreal [defs…] at h₁ h₂ ⊢`, `ennreal_to_nnreal [defs…] using e`
-/

public section

attribute [aesop (rule_sets := [finiteness]) unsafe 50% apply] NeZero.natCast_ne

end

public meta section

namespace Cslib.Tactic.ENNRealToNNReal

open Lean Meta Elab Tactic

/-- Precomputed ground types and canonical instances for `ℝ≥0∞`, `ℕ`, and `ℝ≥0` to avoid repeated
typeclass synthesis inside the structural finiteness prover. -/
private def ennrealType : Expr := mkConst ``ENNReal
private def natType : Expr := mkConst ``Nat
private def nnrealType : Expr := mkConst ``NNReal

private def ennrealTopInst : Expr := mkConst ``ENNReal.instTop
private def ennrealTopExpr : Expr := mkApp2 (mkConst ``Top.top [0]) ennrealType ennrealTopInst
private def ennrealZeroInst : Expr := mkConst ``ENNReal.instZero
private def ennrealOneInst : Expr := mkConst ``ENNReal.instOne
private def ennrealOfNat0Inst : Expr :=
  mkApp2 (mkConst ``Zero.toOfNat0 [0]) ennrealType ennrealZeroInst
private def ennrealOfNat1Inst : Expr :=
  mkApp2 (mkConst ``One.toOfNat1 [0]) ennrealType ennrealOneInst
private def ennrealAddMonoidWithOne : Expr :=
  mkApp2 (mkConst ``AddCommMonoidWithOne.toAddMonoidWithOne [0])
    ennrealType (mkConst ``ENNReal.instAddCommMonoidWithOne)
private def ennrealCharZero : Expr := mkConst ``ENNReal.instCharZero
private def ennrealNatCastInst : Expr :=
  mkApp2 (mkConst ``AddMonoidWithOne.toNatCast [0]) ennrealType ennrealAddMonoidWithOne
private def ennrealHAddInst : Expr :=
  mkApp2 (mkConst ``instHAdd [0]) ennrealType (mkConst ``ENNReal.instAdd)
private def ennrealSemiringInst : Expr :=
  mkApp2 (mkConst ``CommSemiring.toSemiring [0]) ennrealType (mkConst ``ENNReal.instCommSemiring)
private def ennrealMulInst : Expr :=
  mkApp2 (mkConst ``Distrib.toMul [0]) ennrealType
    (mkApp2 (mkConst ``instDistribOfSemiring [0]) ennrealType ennrealSemiringInst)
private def ennrealHMulInst : Expr :=
  mkApp2 (mkConst ``instHMul [0]) ennrealType ennrealMulInst
private def ennrealHPowInst : Expr :=
  mkApp3 (mkConst ``instHPow [0, 0]) ennrealType natType
    (mkApp2 (mkConst ``NPow.toPow [0]) ennrealType
      (mkApp2 (mkConst ``Monoid.toNPow [0]) ennrealType
        (mkApp2 (mkConst ``Semiring.toMonoid [0]) ennrealType ennrealSemiringInst)))
private def ennrealHSubInst : Expr :=
  mkApp2 (mkConst ``instHSub [0]) ennrealType (mkConst ``ENNReal.instSub)
private def ennrealInvInst : Expr := mkConst ``ENNReal.instInv
private def ennrealHDivInst : Expr :=
  mkApp2 (mkConst ``instHDiv [0]) ennrealType
    (mkApp2 (mkConst ``DivInvMonoid.toDiv [0]) ennrealType (mkConst ``ENNReal.instDivInvMonoid))
private def ennrealMaxInst : Expr := mkConst ``ENNReal.instMax
private def ennrealMinInst : Expr := mkConst ``ENNReal.instMin
private def ennrealAddCommMonoidInst : Expr := mkConst ``ENNReal.instAddCommMonoid
private def ennrealCommMonoidInst : Expr :=
  mkApp2 (mkConst ``CommSemiring.toCommMonoid [0]) ennrealType (mkConst ``ENNReal.instCommSemiring)
private def ennrealPreorderInst : Expr :=
  mkApp2 (mkConst ``PartialOrder.toPreorder [0]) ennrealType (mkConst ``ENNReal.instPartialOrder)
private def ennrealLTInst : Expr :=
  mkApp2 (mkConst ``Preorder.toLT [0]) ennrealType ennrealPreorderInst
private def ennrealLEInst : Expr := mkConst ``ENNReal.instLE
private def ennrealOneNeZero : Expr :=
  mkApp4 (mkConst ``one_ne_zero [0]) ennrealType ennrealZeroInst ennrealOneInst
    (mkApp3 (mkConst ``NeZero.charZero_one [0]) ennrealType ennrealAddMonoidWithOne ennrealCharZero)

private def natZeroInst : Expr :=
  mkApp2 (mkConst ``MulZeroClass.toZero [0]) natType (mkConst ``Nat.instMulZeroClass)
private def natOfNat0Inst : Expr := mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0)
private def natLTInst : Expr := mkConst ``instLTNat

private def nnrealZeroInst : Expr := mkConst ``NNReal.instZero
private def nnrealOfNat0Inst : Expr :=
  mkApp2 (mkConst ``Zero.toOfNat0 [0]) nnrealType nnrealZeroInst
private def nnrealPreorderInst : Expr :=
  mkApp2 (mkConst ``PartialOrder.toPreorder [0]) nnrealType (mkConst ``NNReal.instPartialOrder)
private def nnrealLTInst : Expr :=
  mkApp2 (mkConst ``Preorder.toLT [0]) nnrealType nnrealPreorderInst

/-- Checks whether `α` is reducibly definitionally equal to the constant `tyName`. -/
private def isTyConst (tyName : Name) (α : Expr) : MetaM Bool := do
  let α := α.cleanupAnnotations
  if α.isConstOf tyName then return true
  return (← whnfR α).isConstOf tyName

/-- Checks whether `α` is reducibly `ℝ≥0∞`. -/
private def isENNReal (α : Expr) : MetaM Bool := isTyConst ``ENNReal α

/-- Checks whether `inst` is definitionally equal to the canonical instance `canon` at
`.instances` transparency (without assigning outer metavariables). -/
private def isCanonInst (inst canon : Expr) : MetaM Bool := do
  let inst := inst.cleanupAnnotations
  if inst == canon then return true
  withNewMCtxDepth <| withTransparency .instances <| isDefEq inst canon

/-- Checks whether `t` is the canonical `⊤ : ℝ≥0∞`. -/
private def isCanonTop (t : Expr) : MetaM Bool := do
  match_expr t.cleanupAnnotations with
  | Top.top α inst => return (← isENNReal α) && (← isCanonInst inst ennrealTopInst)
  | _ => return false

/-- Checks whether `e` is of the form `a ≠ ⊤` in `ℝ≥0∞` (with canonical `Top ℝ≥0∞`), returning
`a`. -/
private def matchNeTop? (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  match_expr e with
  | Ne α a b => return if (← isENNReal α) && (← isCanonTop b) then some a else none
  | Not p =>
    match_expr p.cleanupAnnotations with
    | Eq α a b => return if (← isENNReal α) && (← isCanonTop b) then some a else none
    | _ => return none
  | _ => return none

private inductive ZeroTy where | nat | nnreal | ennreal

private def ZeroTy.typeName : ZeroTy → Name
  | .nat => ``Nat
  | .nnreal => ``NNReal
  | .ennreal => ``ENNReal

private def ZeroTy.zeroInst : ZeroTy → Expr
  | .nat => natZeroInst
  | .nnreal => nnrealZeroInst
  | .ennreal => ennrealZeroInst

private def ZeroTy.ofNat0Inst : ZeroTy → Expr
  | .nat => natOfNat0Inst
  | .nnreal => nnrealOfNat0Inst
  | .ennreal => ennrealOfNat0Inst

private def ZeroTy.ltInst : ZeroTy → Expr
  | .nat => natLTInst
  | .nnreal => nnrealLTInst
  | .ennreal => ennrealLTInst

/-- Checks whether `e` is the canonical `0` at type `ty`. -/
private def isCanonZero (ty : ZeroTy) (e : Expr) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if ty matches .nat && e.isConstOf ``Nat.zero then return true
  match_expr e with
  | Zero.zero α inst =>
    return (← isTyConst ty.typeName α) && (← isCanonInst inst ty.zeroInst)
  | OfNat.ofNat α n inst =>
    return (← isTyConst ty.typeName α) && n.rawNatLit? == some 0 &&
      (← isCanonInst inst ty.ofNat0Inst)
  | _ => return false

/-- Searches the local context for a hypothesis proving `target ≠ 0` (either `target ≠ 0`,
`¬ target = 0`, or `0 < target`) using canonical `0` and `<` instances at `ty`. -/
private def findNeZeroHyp? (ty : ZeroTy) (target : Expr) : MetaM (Option Expr) := do
  let target := target.cleanupAnnotations
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let hTy := (← instantiateMVars decl.type).cleanupAnnotations
    if hTy.hasExprMVar then continue
    match_expr hTy with
    | Ne α a b =>
      if (← isTyConst ty.typeName α) && (← isCanonZero ty b) then
        if ← withNewMCtxDepth <| withTransparency .reducible (isDefEq a target) then
          return some decl.toExpr
    | Not p =>
      match_expr p.cleanupAnnotations with
      | Eq α a b =>
        if (← isTyConst ty.typeName α) && (← isCanonZero ty b) then
          if ← withNewMCtxDepth <| withTransparency .reducible (isDefEq a target) then
            return some decl.toExpr
      | _ => pure ()
    | LT.lt α inst a b =>
      if (← isTyConst ty.typeName α) && (← isCanonInst inst ty.ltInst) &&
          (← isCanonZero ty a) then
        if ← withNewMCtxDepth <| withTransparency .reducible (isDefEq b target) then
          let pf := match ty with
            | .nat => mkApp3 (mkConst ``Nat.ne_of_gt) b a decl.toExpr
            | .nnreal =>
              mkApp5 (mkConst ``ne_of_gt [0]) nnrealType nnrealPreorderInst b a decl.toExpr
            | .ennreal =>
              mkApp5 (mkConst ``ne_of_gt [0]) ennrealType ennrealPreorderInst b a decl.toExpr
          return some pf
    | _ => pure ()
  return none

/-- If `inst` is the canonical `OfNat ℝ≥0∞ n` instance for `n ≥ 2`, returns its `n.AtLeastTwo`
proof. -/
private def extractCanonAtLeastTwo? (n inst : Expr) : MetaM (Option Expr) := do
  let inst := inst.cleanupAnnotations
  if inst.isAppOfArity ``instOfNatAtLeastTwo 4 then
    let args := inst.getAppArgs
    if (← isENNReal args[0]!) && args[1]! == n &&
        (← isCanonInst args[2]! ennrealNatCastInst) then
      return some args[3]!
  let some hAtLeastTwo ← synthInstance? (mkApp (mkConst ``Nat.AtLeastTwo) n) | return none
  let canon :=
    mkApp4 (mkConst ``instOfNatAtLeastTwo [0]) ennrealType n ennrealNatCastInst hAtLeastTwo
  if ← isCanonInst inst canon then
    return some hAtLeastTwo
  return none

/-- Returns a proof of `(n : ℝ≥0∞) ≠ 0` from `hne : n ≠ 0` without typeclass search. -/
private def mkNatCastNeZero (n hne : Expr) : MetaM Expr :=
  let iff := mkApp4 (mkConst ``Nat.cast_ne_zero [0])
    ennrealType ennrealAddMonoidWithOne ennrealCharZero n
  mkAppM ``Iff.mpr #[iff, hne]

/-- Per-invocation DAG memoization tables, strictly scoped to the root local context so
binder-local free variables (e.g. inside `Finset.sum` / `Finset.prod`) never enter or read the
cache. -/
private structure FastState where
  rootNumIndices : Nat
  rootDeclsSize : Nat
  neTop : Std.HashMap Expr (Option Expr) := {}
  neZero : Std.HashMap Expr (Option Expr) := {}

private abbrev FastM := StateRefT FastState MetaM

private def isRootLCtx : FastM Bool := do
  let st ← get
  let lctx ← getLCtx
  return lctx.numIndices == st.rootNumIndices && lctx.decls.size == st.rootDeclsSize

mutual
/-- Fast structural prover for `e ≠ 0` in `ℝ≥0∞` (never assigns outer metavariables, DAG-memoized
at the root local context). -/
private partial def proveNeZeroFast? (e : Expr) : FastM (Option Expr) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.hasExprMVar then return none
  let atRoot ← isRootLCtx
  if atRoot then
    if let some cached := (← get).neZero[e]? then
      return cached
  let res ← proveNeZeroFastCore? e
  if atRoot then
    modify fun s => { s with neZero := s.neZero.insert e res }
  return res

private partial def proveNeZeroFastCore? (e : Expr) : FastM (Option Expr) := do
  match_expr e with
  | One.one α inst =>
    if (← isENNReal α) && (← isCanonInst inst ennrealOneInst) then
      return some ennrealOneNeZero
  | OfNat.ofNat α n inst =>
    if ← isENNReal α then
      match n.rawNatLit? with
      | some 1 =>
        if ← isCanonInst inst ennrealOfNat1Inst then
          return some ennrealOneNeZero
      | some k =>
        if k > 1 then
          if let some hAtLeastTwo ← extractCanonAtLeastTwo? n inst then
            return some (mkApp5 (mkConst ``OfNat.ofNat_ne_zero [0])
              ennrealType ennrealAddMonoidWithOne ennrealCharZero n hAtLeastTwo)
      | none => pure ()
  | Nat.cast α inst n =>
    if (← isENNReal α) && (← isCanonInst inst ennrealNatCastInst) then
      let nzNatTy := mkApp3 (mkConst ``NeZero [0]) natType natZeroInst n
      if let some instNat ← synthInstance? nzNatTy then
        let hneNat := mkApp4 (mkConst ``NeZero.ne [0]) natType natZeroInst n instNat
        return some (← mkNatCastNeZero n hneNat)
      if let some hne ← findNeZeroHyp? .nat n then
        return some (← mkNatCastNeZero n hne)
  | ENNReal.ofNNReal r =>
    if let some hne ← findNeZeroHyp? .nnreal r then
      return some (← mkAppM ``Iff.mpr #[mkApp (mkConst ``ENNReal.coe_ne_zero) r, hne])
  | HPow.hPow α β γ inst a k =>
    if (← isENNReal α) && (← isTyConst ``Nat β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHPowInst) then
      if let some ha ← proveNeZeroFast? a then
        return some (mkApp3 (mkConst ``ENNReal.pow_ne_zero) a ha k)
  | HMul.hMul α β γ inst a b =>
    if (← isENNReal α) && (← isENNReal β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHMulInst) then
      if let some ha ← proveNeZeroFast? a then
        if let some hb ← proveNeZeroFast? b then
          return some (mkApp8 (mkConst ``mul_ne_zero [0]) ennrealType ennrealMulInst
            ennrealZeroInst (mkConst ``ENNReal.instNoZeroDivisors) a b ha hb)
  | _ => pure ()
  findNeZeroHyp? .ennreal e
end

mutual
/-- Fast structural prover for `e ≠ ⊤` in `ℝ≥0∞` (never assigns outer metavariables, DAG-memoized
at the root local context). -/
private partial def proveNeTopFast? (e : Expr) : FastM (Option Expr) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.hasExprMVar then return none
  let atRoot ← isRootLCtx
  if atRoot then
    if let some cached := (← get).neTop[e]? then
      return cached
  let res ← proveNeTopFastCore? e
  if atRoot then
    modify fun s => { s with neTop := s.neTop.insert e res }
  return res

private partial def proveNeTopFastCore? (e : Expr) : FastM (Option Expr) := do
  match_expr e with
  | Zero.zero α inst =>
    if (← isENNReal α) && (← isCanonInst inst ennrealZeroInst) then
      return some (mkConst ``ENNReal.zero_ne_top)
  | One.one α inst =>
    if (← isENNReal α) && (← isCanonInst inst ennrealOneInst) then
      return some (mkConst ``ENNReal.one_ne_top)
  | OfNat.ofNat α n inst =>
    if ← isENNReal α then
      match n.rawNatLit? with
      | some 0 =>
        if ← isCanonInst inst ennrealOfNat0Inst then
          return some (mkConst ``ENNReal.zero_ne_top)
      | some 1 =>
        if ← isCanonInst inst ennrealOfNat1Inst then
          return some (mkConst ``ENNReal.one_ne_top)
      | some _ =>
        if let some hAtLeastTwo ← extractCanonAtLeastTwo? n inst then
          return some (mkApp2 (mkConst ``ENNReal.ofNat_ne_top) n hAtLeastTwo)
      | none => pure ()
  | Nat.cast α inst n =>
    if (← isENNReal α) && (← isCanonInst inst ennrealNatCastInst) then
      return some (mkApp (mkConst ``ENNReal.natCast_ne_top) n)
  | ENNReal.ofNNReal r => return some (mkApp (mkConst ``ENNReal.coe_ne_top) r)
  | ENNReal.ofReal r => return some (mkApp (mkConst ``ENNReal.ofReal_ne_top) r)
  | DFunLike.coe F _ _ inst p a =>
    let F := F.cleanupAnnotations
    let F ← if F.isAppOfArity ``PMF 1 then pure F else whnfR F
    if F.isAppOfArity ``PMF 1 then
      if let .const _ (u :: _) := F.getAppFn.cleanupAnnotations then
        let α := F.appArg!
        if ← isCanonInst inst (mkApp (mkConst ``PMF.instFunLike [u]) α) then
          return some (mkApp3 (mkConst ``PMF.apply_ne_top [u]) α p a)
    let p := p.cleanupAnnotations
    if p.isAppOfArity ``PMF.toOuterMeasure 2 then
      if let .const _ (u :: _) := p.getAppFn.cleanupAnnotations then
        let pArgs := p.getAppArgs
        let canonInst :=
          mkApp (mkConst ``MeasureTheory.OuterMeasure.instFunLikeSetENNReal [u]) pArgs[0]!
        if ← isCanonInst inst canonInst then
          return some (mkApp3 (mkConst ``Cslib.Probability.PMF.toOuterMeasure_ne_top [u])
            pArgs[0]! pArgs[1]! a)
  | HAdd.hAdd α β γ inst a b =>
    if (← isENNReal α) && (← isENNReal β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHAddInst) then
      if let some ha ← proveNeTopFast? a then
        if let some hb ← proveNeTopFast? b then
          let iff := mkApp2 (mkConst ``ENNReal.add_ne_top) a b
          return some (← mkAppM ``Iff.mpr #[iff, ← mkAppM ``And.intro #[ha, hb]])
  | HMul.hMul α β γ inst a b =>
    if (← isENNReal α) && (← isENNReal β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHMulInst) then
      if let some ha ← proveNeTopFast? a then
        if let some hb ← proveNeTopFast? b then
          return some (mkApp4 (mkConst ``ENNReal.mul_ne_top) a b ha hb)
  | HPow.hPow α β γ inst a k =>
    if (← isENNReal α) && (← isTyConst ``Nat β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHPowInst) then
      if let some ha ← proveNeTopFast? a then
        return some (mkApp3 (mkConst ``ENNReal.pow_ne_top) a k ha)
  | HSub.hSub α β γ inst a b =>
    if (← isENNReal α) && (← isENNReal β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHSubInst) then
      if let some ha ← proveNeTopFast? a then
        return some (mkApp3 (mkConst ``ENNReal.sub_ne_top) a b ha)
  | Inv.inv α inst a =>
    if (← isENNReal α) && (← isCanonInst inst ennrealInvInst) then
      if let some ha0 ← proveNeZeroFast? a then
        let iff := mkApp (mkConst ``ENNReal.inv_ne_top) a
        return some (← mkAppM ``Iff.mpr #[iff, ha0])
  | HDiv.hDiv α β γ inst a b =>
    if (← isENNReal α) && (← isENNReal β) && (← isENNReal γ) &&
        (← isCanonInst inst ennrealHDivInst) then
      if let some ha ← proveNeTopFast? a then
        if let some hb0 ← proveNeZeroFast? b then
          return some (mkApp4 (mkConst ``ENNReal.div_ne_top) a b ha hb0)
  | Max.max α inst a b =>
    if (← isENNReal α) && (← isCanonInst inst ennrealMaxInst) then
      if let some ha ← proveNeTopFast? a then
        if let some hb ← proveNeTopFast? b then
          return some (mkApp7 (mkConst ``max_ne_top [0]) ennrealType
            (mkConst ``ENNReal.instLinearOrder) (mkConst ``ENNReal.instOrderTop) a b ha hb)
  | Min.min α inst a b =>
    if (← isENNReal α) && (← isCanonInst inst ennrealMinInst) then
      if let some ha ← proveNeTopFast? a then
        let hle := mkApp4 (mkConst ``min_le_left [0]) ennrealType
          (mkConst ``ENNReal.instLinearOrder) a b
        return some (mkApp7 (mkConst ``ne_top_of_le_ne_top [0]) ennrealType
          (mkConst ``ENNReal.instPartialOrder) (mkConst ``ENNReal.instOrderTop) e a ha hle)
      if let some hb ← proveNeTopFast? b then
        let hle := mkApp4 (mkConst ``min_le_right [0]) ennrealType
          (mkConst ``ENNReal.instLinearOrder) a b
        return some (mkApp7 (mkConst ``ne_top_of_le_ne_top [0]) ennrealType
          (mkConst ``ENNReal.instPartialOrder) (mkConst ``ENNReal.instOrderTop) e b hb hle)
  | Finset.sum ι β inst s f =>
    if (← isENNReal β) && (← isCanonInst inst ennrealAddCommMonoidInst) then
      if let .const _ (u :: _) := e.getAppFn'.cleanupAnnotations then
        if let some res ←
            proveFinsetBigOpNeTop? ``Cslib.ForMathlib.ENNReal.Finiteness.sum_ne_top u ι s f then
          return some res
  | Finset.prod ι β inst s f =>
    if (← isENNReal β) && (← isCanonInst inst ennrealCommMonoidInst) then
      if let .const _ (u :: _) := e.getAppFn'.cleanupAnnotations then
        if let some res ← proveFinsetBigOpNeTop? ``ENNReal.prod_ne_top u ι s f then
          return some res
  | _ => pure ()
  -- Check local context for `e ≠ ⊤` or `e < _`
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if ty.hasExprMVar then continue
    if let some a ← matchNeTop? ty then
      if ← withNewMCtxDepth <| withTransparency .reducible (isDefEq a e) then
        return some decl.toExpr
    match_expr ty with
    | LT.lt α inst a b =>
      if (← isENNReal α) && (← isCanonInst inst ennrealLTInst) then
        if ← withNewMCtxDepth <| withTransparency .reducible (isDefEq a e) then
          return some (mkApp6 (mkConst ``ne_top_of_lt [0]) ennrealType ennrealPreorderInst
            (mkConst ``ENNReal.instOrderTop) a b decl.toExpr)
    | _ => pure ()
  return none

/-- Proves `∑ i ∈ s, f i ≠ ⊤` or `∏ i ∈ s, f i ≠ ⊤` via `lemmaName` using the canonical
`Finset` membership instance (never synthesizing a local `Membership` instance). -/
private partial def proveFinsetBigOpNeTop? (lemmaName : Name) (u : Level) (ι s f : Expr) :
    FastM (Option Expr) := do
  let f := f.cleanupAnnotations
  let finsetι := mkApp (mkConst ``Finset [u]) ι
  let memInst := mkApp3 (mkConst ``SetLike.instMembership [u, u])
    finsetι ι (mkApp (mkConst ``Finset.instSetLike [u]) ι)
  withLocalDeclD `i ι fun i => do
    let memTy := mkApp5 (mkConst ``Membership.mem [u, u]) ι finsetι memInst s i
    withLocalDeclD `hi memTy fun hi => do
      let some hfi ← proveNeTopFast? (f.beta #[i]) | return none
      let hfun ← mkLambdaFVars #[i, hi] hfi
      return some (mkApp4 (mkConst lemmaName [u]) ι s f hfun)
end

/-- Runs `proveNeTopFast?` with root-LCtx-safe DAG memoization, validating the resulting proof
type against `expectedType` and cleanly restoring state on any error or mismatch so callers fall
back to Aesop `finiteness`. -/
private def runProveNeTopFast? (e expectedType : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    withNewMCtxDepth do
      let lctx ← getLCtx
      let st : FastState :=
        { rootNumIndices := lctx.numIndices, rootDeclsSize := lctx.decls.size }
      let (res, _) ← (proveNeTopFast? e).run st
      let some pf := res | do saved.restore; return none
      let pf ← instantiateMVars pf
      if pf.hasExprMVar then
        saved.restore
        return none
      let pfTy ← inferType pf
      if pfTy == expectedType || (← withNewMCtxDepth (isDefEq pfTy expectedType)) then
        return some pf
      saved.restore
      return none
  catch _ =>
    saved.restore
    return none

/-- Discharges `x ≠ ∞` side conditions (including under binders) for `ennreal_to_nnreal` via a fast
structural prover falling back to `finiteness`, turning failures into ordinary errors so `simp`
never admits an unproved goal. -/
syntax (name := ennrealNNRealSide) "ennreal_to_nnreal_side" : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal_side) => do
    let (_, goal) ← (← getMainGoal).intros
    let proof ← goal.withContext do
      let type ← instantiateMVars (← goal.getType)
      if let some e ← matchNeTop? type then
        if let some pf ← runProveNeTopFast? e type then
          return pf
      withNewMCtxDepth do
        let inner ← mkFreshExprSyntheticOpaqueMVar type
        let rest ← try
          Tactic.run inner.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness))))
        catch _ => throwError "ennreal_to_nnreal: side condition not found"
        unless rest.isEmpty do
          throwError "ennreal_to_nnreal: side condition not found"
        instantiateMVars inner
    goal.assign proof
    replaceMainGoal []

private inductive Rel where | le | eq

private def matchRel? (e : Expr) : MetaM (Option (Rel × Expr × Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  match_expr e with
  | LE.le α inst a b =>
    if (← isENNReal α) && (← isCanonInst inst ennrealLEInst) then return some (.le, a, b)
    return none
  | Eq α a b =>
    if ← isENNReal α then return some (.eq, a, b)
    return none
  | _ => return none

private def proveNeTop (e : Expr) : TacticM Expr := do
  let type := mkApp3 (mkConst ``Ne [1]) ennrealType e ennrealTopExpr
  if let some pf ← runProveNeTopFast? e type then
    return pf
  let saved ← saveState
  try
    withNewMCtxDepth do
      let goal ← mkFreshExprSyntheticOpaqueMVar type
      let rest ← Tactic.run goal.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness))))
      unless rest.isEmpty do throwError "unsolved goals"
      instantiateMVars goal
  catch _ =>
    saved.restore
    let left ← withNewMCtxDepth do
      let goal ← mkFreshExprSyntheticOpaqueMVar type
      let rest ← try
        Tactic.run goal.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness_nonterminal))))
      catch _ => pure [goal.mvarId!]
      rest.mapM fun g => g.withContext do
        addMessageContext m!"{indentExpr (← instantiateMVars (← g.getType))}"
    saved.restore
    throwError "ennreal_to_nnreal: could not show that{indentExpr e}\nis finite. \
      `finiteness` is left with{MessageData.joinSep left ""}\n\
      Add the missing fact as a hypothesis, or register it as a `finiteness` rule."

private def transferGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (rel, a, b) ← matchRel? (← goal.getType) | return false
  let lem := match rel with
    | .le => ``ENNReal.toNNReal_le_toNNReal
    | .eq => ``ENNReal.toNNReal_eq_toNNReal_iff'
  let iff ← mkAppM lem #[← proveNeTop a, ← proveNeTop b]
  let some (target, _) := (← inferType iff).iff? | throwError "ennreal_to_nnreal: internal error"
  let new ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
  goal.assign (← mkAppM ``Iff.mp #[iff, new])
  replaceMainGoal [new.mvarId!]
  return true

private def transferHyp (fvarId : FVarId) : TacticM Bool := withMainContext do
  let h := mkFVar fvarId
  let some (rel, _, b) ← matchRel? (← fvarId.getType) | return false
  let proof ← match rel with
    | .le => mkAppM ``ENNReal.toNNReal_mono #[← proveNeTop b, h]
    | .eq => mkCongrArg (mkConst ``ENNReal.toNNReal) h
  replaceMainGoal [(← (← getMainGoal).replace fvarId proof none).mvarId]
  return true

private def run (extra : Array (TSyntax ``Parser.Tactic.simpLemma))
    (loc : Option (TSyntax ``Parser.Tactic.location)) (failIfUnchanged : Bool) :
    TacticM Unit := withMainContext do
  let mut changed := false
  let (hyps, type) ← match expandOptLocation (mkOptionalNode loc) with
    | .wildcard => throwError "ennreal_to_nnreal: `at *` is not supported; name the hypotheses"
    | .targets hyps type => pure (hyps, type)
  for hyp in hyps do
    if ← transferHyp (← getFVarId hyp) then changed := true
  if type then
    if ← transferGoal then changed := true
  let before ← getUnsolvedGoals
  evalTactic (← `(tactic|
    simp -failIfUnchanged (disch := ennreal_to_nnreal_side) only
      [ENNReal.toNNReal_add, ENNReal.toNNReal_mul, ENNReal.toNNReal_sum,
       ENNReal.toNNReal_pow, ENNReal.toNNReal_inv, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
       ENNReal.toNNReal_ofNat, ENNReal.toNNReal_one, ENNReal.toNNReal_coe, $extra,*] $[$loc]?))
  if failIfUnchanged && !changed && before == (← getUnsolvedGoals) then
    throwError "ennreal_to_nnreal made no progress: no `ℝ≥0∞` relation to transfer and no \
      `toNNReal` to push (check that every summand under `toNNReal` is known finite)."

/-- Transfer `ℝ≥0∞` relations (`≤`, `=`) to `ℝ≥0` via `finiteness` and push `ENNReal.toNNReal`
through `+`, `*`, `∑`, `^`, `⁻¹`, `/`, numerals and casts; optional `[defs…]` lemmas are forwarded
to `simp`, and `using e` transfers and closes the goal with `e`. -/
syntax (name := ennrealToNNReal) "ennreal_to_nnreal"
  (" [" Parser.Tactic.simpLemma,* "]")? (Parser.Tactic.location)? : tactic

@[tactic_alt ennrealToNNReal]
syntax (name := ennrealToNNRealUsing) "ennreal_to_nnreal"
  (" [" Parser.Tactic.simpLemma,* "]")? " using " term : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal $[ [ $extra,* ] ]? $[$loc]?) =>
    run (extra.map (·.getElems) |>.getD #[]) loc true

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal $[ [ $extra,* ] ]? using $e) => do
    let h := mkIdent (← mkFreshUserName `h)
    evalTactic (← `(tactic| have $h:ident := $e))
    run (extra.map (·.getElems) |>.getD #[]) (← `(Parser.Tactic.location| at $h:ident ⊢)) false
    evalTactic (← `(tactic| exact $h))

end Cslib.Tactic.ENNRealToNNReal

end
