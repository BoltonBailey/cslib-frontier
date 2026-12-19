/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.Heap
public meta import CslibFrontier.Computability.WordRAM.StoreFree
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Core
public meta import Lean.Elab.Tactic.Omega

/-!
# Premise discharge, `StoreFree` checking, and focused `omega` for `mem_frame`

Discharges frame side conditions for `mem_frame`:

* `Code.StoreFree` / `Op.StoreFree` via fast structural store rejection, direct kernel decision on
  closed programs (without leaking auxiliary axioms on failure), and structural recursion on
  parameterized / renamed code;
* `Block.footprint`, `Finset.Ico`, `Finset` union/singleton, and `Set.Ico` / `Set.Iio` / `Set.Ici`
  membership and non-membership unpacking guarded by canonical `ℕ` instances;
* tiered FVar-focused `Omega.omega` filtering and silent `wram_omega` fallback.

## Main definitions

* `Cslib.WordRAM.MemFrame.discharge`: cached premise discharger for frame, slice, and execution
  side conditions.
-/

public meta section

namespace Cslib.WordRAM.MemFrame

open Lean Meta Elab Tactic

private def mkNatLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat) a b
private def mkNatLt (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b
private def mkAnd (p q : Expr) : Expr := mkApp2 (mkConst ``And) p q
private def mkAndIntro (p q hp hq : Expr) : Expr := mkApp4 (mkConst ``And.intro) p q hp hq
private def mkNatIcoProp (lo hi a : Expr) : Expr := mkAnd (mkNatLe lo a) (mkNatLt a hi)

/-- Look up a cached proof in `m`, rejecting stale proofs whose auxiliary constants were rolled
back out of `env`. -/
private def lookupEnvCache (m : Std.HashMap Expr (Option Expr)) (k : Expr) :
    MetaM (Option (Option Expr)) := do
  match m[k]? with
  | none => return none
  | some none => return some none
  | some (some pf) => return if constsInEnv (← getEnv) pf then some (some pf) else none

/-! ## `Code.StoreFree` decision and structural verification -/

/-- Sound structural pre-check for an unconditional `Op.store` inside an instruction term. -/
private partial def opIsStore (o : Expr) (fuel : ℕ := 16) : Bool :=
  if fuel == 0 then false else
  let o := o.cleanupAnnotations
  if o.isAppOf ``Op.store then true
  else if o.isAppOfArity ``Sum.inl 3 then opIsStore (o.getArg! 2) (fuel - 1)
  else if o.isAppOfArity ``Op.rename 5 then opIsStore (o.getArg! 4) (fuel - 1)
  else false

/-- Fast sound structural pre-check for `Op.store` inside a closed or concrete `Code` term
(never descending into conditional `if`/`match` branches). -/
private partial def quickHasStore? (env : Environment) (c : Expr) (fuel : ℕ := 256) : Bool :=
  if fuel == 0 then false else
  let c := c.cleanupAnnotations
  match c.getAppFn.constName?, c.getAppNumArgs with
  | some ``Cslib.Program.Code.op, 3 | some ``Code.op, 3 => opIsStore (c.getArg! 2)
  | some ``Cslib.Program.Code.seq, 4 | some ``Code.seq, 4 =>
    quickHasStore? env (c.getArg! 2) (fuel - 1) || quickHasStore? env (c.getArg! 3) (fuel - 1)
  | some ``Cslib.Program.Code.branch, 5 | some ``Code.branch, 5 =>
    quickHasStore? env (c.getArg! 3) (fuel - 1) || quickHasStore? env (c.getArg! 4) (fuel - 1)
  | some ``Cslib.Program.Code.loop, 4 | some ``Code.loop, 4
  | some ``Cslib.Program.Code.loopUntil, 4 | some ``Code.loopUntil, 4 =>
    quickHasStore? env (c.getArg! 3) (fuel - 1)
  | some ``Code.rename, 5 => quickHasStore? env (c.getArg! 4) (fuel - 1)
  | some n, 0 =>
    match c, env.find? n with
    | .const _ [], some (.defnInfo info) => quickHasStore? env info.value (fuel - 1)
    | _, _ => false
  | _, _ => false

/-- Prove a closed `Code.StoreFree c` directly in the kernel via `Code.decidableStoreFree`,
restoring the environment on rejection so no auxiliary axiom leaks. -/
private def decideStoreFreeKernel? (B r c goal : Expr) : MetaM (Option Expr) := do
  if goal.hasFVar || goal.hasMVar || goal.hasLevelParam then return none
  let inst := mkApp3 (mkConst ``Code.decidableStoreFree) B r c
  let pf := mkApp3 (mkConst ``of_decide_eq_true) goal inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  tryMeta? do
    return mkConst (← withOptions (Elab.async.set · false) <| mkAuxLemma [] goal pf)

/-- Structurally prove `Op.StoreFree o`, unfolding transparent definitions around `o`. -/
private partial def proveOpStoreFree? (o : Expr) : MetaM (Option Expr) := do
  let o' ← withAtLeastTransparency .default <| whnf o
  match o'.getAppFn.constName? with
  | some ``Op.const | some ``Op.copy | some ``Op.alu | some ``Op.load =>
    return some (mkConst ``True.intro)
  | some ``Op.rename =>
    if o'.getAppNumArgs == 5 then
      if let some h ← proveOpStoreFree? (o'.getArg! 4) then
        return some (← mkExpectedTypeHint h (← mkAppM ``Op.StoreFree #[o]))
    return none
  | some ``Op.store => return none
  | _ => WP.Exec.assumption? (← mkAppM ``Op.StoreFree #[o])

private partial def proveStoreFree? (c : Expr) : MetaM (Option Expr) := do
  let c ← instantiateMVars c
  let goal ← mkAppM ``Code.StoreFree #[c]
  if let some h ← WP.Exec.assumption? goal then return some h
  if quickHasStore? (← getEnv) c then return none
  if !c.hasFVar && !c.hasMVar && !c.hasLevelParam then
    return ← if goal.isAppOfArity ``Code.StoreFree 3 then
      decideStoreFreeKernel? (goal.getArg! 0) (goal.getArg! 1) c goal else pure none
  let c' ← if c.isAppOf ``Code.rename then pure c else whnfD c
  let ret (pf : Expr) := return some (← mkExpectedTypeHint pf goal)
  let provePair (a b : Expr) : MetaM (Option Expr) := do
    let some h₁ ← proveStoreFree? a | return none
    let some h₂ ← proveStoreFree? b | return none
    ret (← mkAppM ``And.intro #[h₁, h₂])
  match_expr c' with
  | Cslib.Program.Code.skip _ _ => ret (mkConst ``True.intro)
  | Cslib.Program.Code.op _ _ primitive =>
    let primitive ← whnfD primitive
    if primitive.isAppOfArity ``Sum.inr 3 then ret (mkConst ``True.intro)
    else
      let some o ← WP.Exec.dataOp? primitive | return none
      let some h ← proveOpStoreFree? o | return none
      ret h
  | Cslib.Program.Code.seq _ _ c₁ c₂ => provePair c₁ c₂
  | Cslib.Program.Code.branch _ _ _ pos neg => provePair pos neg
  | Cslib.Program.Code.loop _ _ _ body =>
    let some h ← proveStoreFree? body | return none
    ret h
  | Cslib.Program.Code.loopUntil _ _ _ body =>
    let some h ← proveStoreFree? body | return none
    ret h
  | Code.rename _ _ _ f body =>
    let some h ← proveStoreFree? body | return none
    ret (← mkAppOptM ``Code.StoreFree.rename #[none, none, none, some f, some body, some h])
  | _ => return none

/-- Cached wrapper around `proveStoreFree?`. -/
private def proveStoreFreeCached? (cache : IO.Ref Cache) (c : Expr) : MetaM (Option Expr) := do
  let c ← instantiateMVars c
  if let some r ← lookupEnvCache (← cache.get).storeFree c then return r
  let r ← proveStoreFree? c
  cache.modify fun st => { st with storeFree := st.storeFree.insert c r }
  return r

/-! ## Set / `Finset` / `Block.footprint` canonical matching and arithmetic extraction -/

private def unionParts? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Union.union 4 || e.isAppOfArity ``Max.max 4 then
    some (e.getArg! 2, e.getArg! 3)
  else none

private def isCanonicalNatPreorder (α inst : Expr) : MetaM Bool := do
  unless α.cleanupAnnotations.isConstOf ``Nat do return false
  let inst := inst.cleanupAnnotations
  if inst.isConstOf `Nat.instPreorder then return true
  if (← getEnv).contains `Nat.instPreorder then isDefEq inst (mkConst `Nat.instPreorder)
  else return false
private def isCanonicalNatSetMem (memInst : Expr) : MetaM Bool := do
  let m := memInst.cleanupAnnotations
  if m.isAppOfArity ``Set.instMembership 1 &&
      (m.getArg! 0).cleanupAnnotations.isConstOf ``Nat then return true
  isDefEq m (mkApp (mkConst ``Set.instMembership [.zero]) (mkConst ``Nat))
private def canonicalNatFinsetMemExpr : Expr :=
  let nat := mkConst ``Nat
  mkApp3 (mkConst ``SetLike.instMembership [.zero, .zero])
    (mkApp (mkConst ``Finset [.zero]) nat) nat (mkApp (mkConst ``Finset.instSetLike [.zero]) nat)
private def isCanonicalNatFinsetMem (memInst : Expr) : MetaM Bool := do
  let m := memInst.cleanupAnnotations
  if m == canonicalNatFinsetMemExpr then return true
  withTransparency .instances (isDefEq m canonicalNatFinsetMemExpr)

/-- If `s` is `Block.footprint b` or `Finset.Ico lo hi` (unfolding local `let` bindings) over
canonical `ℕ` instances, return `(icoProp, iffProof)` where `iffProof : (a ∈ s) ↔ icoProp`. -/
private def natFinsetIcoIff? (memInst s a : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut s := s.cleanupAnnotations
  if let .fvar fv := s then
    if let some val ← fv.getValue? then s := (← instantiateMVars val).cleanupAnnotations
  if s.isAppOfArity `Finset.Ico 5 then
    let preInst := s.getArg! 1
    if ← isCanonicalNatPreorder (s.getArg! 0) preInst then
      if ← isCanonicalNatFinsetMem memInst then
        if (← getEnv).contains `Finset.mem_Ico then
          let lo := s.getArg! 3
          let hi := s.getArg! 4
          let iffIco := mkAppN (mkConst `Finset.mem_Ico [.zero])
            #[mkConst ``Nat, preInst, s.getArg! 2, lo, hi, a]
          return some (mkNatIcoProp lo hi a, iffIco)
    return none
  let_expr Block.footprint b := s | return none
  unless ← isCanonicalNatFinsetMem memInst do return none
  let base := mkApp (mkConst ``Block.base) b
  let len := mkApp (mkConst ``Block.length) b
  return some (mkNatIcoProp base (mkNatAdd base len) a, mkApp2 (mkConst ``Block.mem_footprint) b a)

/-- Instantiate an `Iff` theorem `lem` against `lhs ↔ rhs` and apply `Iff.mp` or `Iff.mpr`. -/
private def applyIffConst? (lem : Name) (lhs rhs arg : Expr) (mp : Bool) :
    MetaM (Option Expr) := tryMeta? do
  let c ← mkConstWithFreshMVarLevels lem
  let (xs, _, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl (mkApp2 (mkConst ``Iff) lhs rhs) do
    throwError "MemFrame: `{lem}` did not match `Iff`"
  for x in xs do
    let x' ← instantiateMVars x
    if x'.isMVar then
      let xty ← instantiateMVars (← inferType x')
      if (← isClass? xty).isSome then x'.mvarId!.assign (← synthInstance xty)
  let iff ← instantiateMVars (mkAppN c xs)
  return mkApp4 (mkConst (if mp then ``Iff.mp else ``Iff.mpr)) lhs rhs iff arg

private def isNatFinset (e : Expr) : MetaM Bool := do
  let ty := (← inferType e).cleanupAnnotations
  return ty.isAppOfArity ``Finset 1 && (ty.getArg! 0).cleanupAnnotations.isConstOf ``Nat

private def finsetNotMemUnionPair? (fp a : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some (f₁, f₂) := unionParts? fp | return none
  unless (← inferType f₁).cleanupAnnotations.isAppOfArity ``Finset 1 do return none
  tryMeta? do
    let m₁ ← mkAppM ``Membership.mem #[f₁, a]
    let m₂ ← mkAppM ``Membership.mem #[f₂, a]
    return (m₁, m₂, mkNot m₁, mkNot m₂)

/-- Recursively unpack arithmetic consequences from `h : a ∉ F` (`Block.footprint`, `Finset.Ico`,
`∪`, `{b}`). -/
private partial def unpackNotMem (h inner : Expr) (out : Array Expr) : MetaM (Array Expr) := do
  let inner := inner.cleanupAnnotations
  let_expr Membership.mem _ _ memInst fp a := inner | return out
  let fp := fp.cleanupAnnotations
  if let some (m₁, m₂, notM₁, notM₂) ← finsetNotMemUnionPair? fp a then
    if let some conj ← applyIffConst? ``Finset.notMem_union (mkNot inner)
        (mkAnd notM₁ notM₂) h true then
      let out ← unpackNotMem (mkApp3 (mkConst ``And.left) notM₁ notM₂ conj) m₁ out
      return ← unpackNotMem (mkApp3 (mkConst ``And.right) notM₁ notM₂ conj) m₂ out
    return out
  if let some (icoProp, iffPf) ← natFinsetIcoIff? memInst fp a then
    let mpr := mkApp3 (mkConst ``Iff.mpr) inner icoProp iffPf
    return out.push (mkApp4 (mkConst ``mt) icoProp inner mpr h)
  let_expr Singleton.singleton _ _ _ b := fp | return out
  if ← isNatFinset fp then
    let ne := mkNatNe a b
    if let some pf ← applyIffConst? ``Finset.notMem_singleton (mkNot inner) ne h true then
      return out.push pf
  return out

/-- Extract arithmetic facts from local hypotheses (`Fin.isLt`, `Block.footprint`, `Finset.Ico`,
`Finset`, `Set.Ico`) without mutating the context. -/
private def collectDerivedArith : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOfArity ``Fin 1 then
      out := out.push (mkApp2 (mkConst ``Fin.isLt) ty.appArg! d.toExpr)
      continue
    match_expr ty with
    | Not inner => out ← unpackNotMem d.toExpr inner out
    | Membership.mem _ _ memInst s a =>
      if let some (icoProp, iffPf) ← natFinsetIcoIff? memInst s a then
        out := out.push (mkApp4 (mkConst ``Iff.mp) ty icoProp iffPf d.toExpr)
      else match_expr s.cleanupAnnotations with
      | Set.Ico α inst lo hi =>
        if ← isCanonicalNatPreorder α inst then
          if ← isCanonicalNatSetMem memInst then
            let p1 := mkNatLe lo a
            let p2 := mkNatLt a hi
            out := out.push (mkApp3 (mkConst ``And.left) p1 p2 d.toExpr)
            out := out.push (mkApp3 (mkConst ``And.right) p1 p2 d.toExpr)
      | _ => pure ()
    | _ =>
      if !isNonMemScanHead ty && !ty.isForall && ty.getAppFn.isConst then
        let tyR ← whnfR ty
        if tyR.isAppOfArity ``Fin 1 then
          out := out.push (mkApp2 (mkConst ``Fin.isLt) tyR.appArg! d.toExpr)
  return out

private def getDerivedArith (cache : IO.Ref Cache) : MetaM (Array Expr) := do
  if let some arr := (← cache.get).derivedArith? then return arr
  let arr ← collectDerivedArith
  cache.modify fun st => { st with derivedArith? := some arr }
  return arr

/-! ## Tiered FVar-focused `omega` and silent `wram_omega` -/

private partial def looksArith (tagged : NameMap Cslib.Tactic.WramOmega.Kind) (p : Expr) : Bool :=
  Cslib.Tactic.WramOmega.isArithmetic tagged p ||
    let p := p.cleanupAnnotations
    match p.getAppFn.constName?, p.getAppNumArgs with
    | some ``True, 0 | some ``False, 0 => true
    | some ``Not, 1 => looksArith tagged p.appArg!
    | some ``And, 2 | some ``Or, 2 | some ``Iff, 2 =>
      looksArith tagged (p.getArg! 0) || looksArith tagged (p.getArg! 1)
    | _, _ => false

private def omegaScalarTypes : Array Name :=
  #[``Nat, ``Int, ``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
    ``Int8, ``Int16, ``Int32, ``Int64, ``ISize]

/-- Whether `ty` is an arithmetic proposition consumable by `Omega.omega` (unfolding reducible
`abbrev` wrappers inside connectives and eta-reduced `Exists`/`Subtype` predicates). -/
private partial def isOmegaArithProp (allowRegs : Bool) (ty : Expr) (fuel : ℕ := 8) :
    MetaM Bool := do
  if fuel == 0 then return false
  let ty := ty.cleanupAnnotations
  let isArithTy (α : Expr) : Bool :=
    let α := α.cleanupAnnotations
    (match α.constName? with | some n => omegaScalarTypes.contains n | none => false) ||
      α.isAppOfArity ``Fin 1 || α.isAppOfArity ``BitVec 1 || α == mkSort .zero
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then return false
    if ← isOmegaArithProp allowRegs d (fuel - 1) then
      return ← isOmegaArithProp allowRegs b (fuel - 1)
    return false
  match ty.getAppFn.constName?, ty.getAppNumArgs with
  | some ``Eq, 3 =>
    return isArithTy (ty.getArg! 0) &&
      (allowRegs || (!(ty.getArg! 1).cleanupAnnotations.isAppOf ``Data.regs &&
        !(ty.getArg! 2).cleanupAnnotations.isAppOf ``Data.regs))
  | some ``Ne, 3 | some ``LE.le, 4 | some ``LT.lt, 4 | some ``GE.ge, 4 | some ``GT.gt, 4 =>
    return isArithTy (ty.getArg! 0)
  | some ``Nat.le, 2 | some ``Nat.lt, 2 | some ``Prod.Lex, 6 | some ``False, 0 => return true
  | some ``Dvd.dvd, 4 =>
    let α := (ty.getArg! 0).cleanupAnnotations
    return α.isConstOf ``Nat || α.isConstOf ``Int
  | some ``Not, 1 =>
    let qc := ty.appArg!.cleanupAnnotations
    isOmegaArithProp (allowRegs || qc.eq?.isSome) qc (fuel - 1)
  | some ``And, 2 | some ``Or, 2 | some ``Iff, 2 =>
    if ← isOmegaArithProp allowRegs (ty.getArg! 0) (fuel - 1) then return true
    isOmegaArithProp allowRegs (ty.getArg! 1) (fuel - 1)
  | some ``Exists, 2 | some ``Subtype, 2 =>
    match (ty.getArg! 1).cleanupAnnotations with
    | .lam n d b bi =>
      if !b.hasLooseBVars then isOmegaArithProp allowRegs b (fuel - 1)
      else withLocalDecl n bi d fun fv => isOmegaArithProp allowRegs (b.instantiate1 fv) (fuel - 1)
    | pred =>
      withLocalDeclD `_ (ty.getArg! 0) fun fv =>
        isOmegaArithProp allowRegs (mkApp pred fv) (fuel - 1)
  | some n, _ =>
    if getReducibilityStatusCore (← getEnv) n == .reducible then
      let ty' ← whnfR ty
      if ty' != ty then return ← isOmegaArithProp allowRegs ty' (fuel - 1)
    return false
  | none, _ => return false

/-- Collect all `FVarId`s in `e`, expanding local `let`-bindings up to `depth` levels. -/
private partial def collectFVarsExpand (lctx : LocalContext) (e : Expr)
    (acc : FVarIdSet := {}) (depth : ℕ := 2) : FVarIdSet :=
  (Lean.collectFVars {} e).fvarSet.foldl (init := acc) fun acc fv =>
    if acc.contains fv then acc
    else
      let acc := acc.insert fv
      if depth == 0 then acc
      else match lctx.find? fv with
        | some (.ldecl (value := v) ..) => collectFVarsExpand lctx v acc (depth - 1)
        | _ => acc

/-- Filter local hypotheses and `extra` proofs into a monotonic chain
`(focused, connected, allArith)` relevant to `goalType`. -/
private def filterOmegaFacts (goalType : Expr) (negDecl? : Option LocalDecl)
    (extra : Array Expr) : MetaM (Array Expr × Array Expr × Array Expr) := do
  let lctx ← getLCtx
  let allowRegs := (goalType.find? (·.isConstOf ``Data.regs)).isSome
  let fvarsOf (e : Expr) : FVarIdSet := (Lean.collectFVars {} e).fvarSet
  let union (acc s : FVarIdSet) : FVarIdSet := s.foldl (init := acc) (·.insert ·)
  let mut seedFVars := collectFVarsExpand lctx goalType {}
  if let some nd := negDecl? then seedFVars := collectFVarsExpand lctx nd.type seedFVars
  let mut cands : Array (Expr × FVarIdSet × FVarIdSet × Bool) := #[]
  let mut always : Array Expr := #[]
  let negId? := negDecl?.map (·.fvarId)
  for d in lctx do
    if d.isImplementationDetail then continue
    if negId? == some d.fvarId then
      always := always.push d.toExpr
      continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isForall && ty.bindingBody!.hasLooseBVars then continue
    if ← isOmegaArithProp allowRegs ty then
      let fvs := fvarsOf ty
      cands := cands.push (d.toExpr, fvs, fvs, false)
    else if !allowRegs then
      if ← isOmegaArithProp true ty then
        let fvs := fvarsOf ty
        let trig := match ty.eq? with
          | some (_, lhs, rhs) =>
            let addSide (acc : FVarIdSet) (s : Expr) :=
              let sc := s.cleanupAnnotations
              if sc.isAppOf ``Data.regs then acc else union acc (fvarsOf sc)
            addSide (addSide {} lhs) rhs
          | none => fvs
        cands := cands.push (d.toExpr, fvs, trig, true)
  for h in extra do
    let fvs := fvarsOf (← instantiateMVars (← inferType h))
    cands := cands.push (h, fvs, fvs, false)
  let mut freq : Std.HashMap FVarId Nat := {}
  for (_, fvs, _, isReg) in cands do
    if !isReg then
      for fv in fvs do
        if seedFVars.contains fv then freq := freq.insert fv ((freq.getD fv 0) + 1)
  let mut focused := always
  let mut used := Array.replicate cands.size false
  let mut active := seedFVars
  for i in [:cands.size] do
    let (h, fvs, _, isReg) := cands[i]!
    if !isReg && (fvs.isEmpty || fvs.all seedFVars.contains ||
        fvs.any fun fv => seedFVars.contains fv && (freq.getD fv 99) ≤ 4) then
      focused := focused.push h
      used := used.set! i true
      active := union active fvs
  let mut connected := focused
  for _ in [:2] do
    let mut added := false
    for i in [:cands.size] do
      let (h, fvs, trig, _) := cands[i]!
      if !used[i]! && trig.any active.contains then
        used := used.set! i true
        connected := connected.push h
        active := union active fvs
        added := true
    unless added do break
  let mut allArith := connected
  for i in [:cands.size] do
    unless used[i]! do allArith := allArith.push cands[i]!.1
  return (focused, connected, allArith)

/-- Close `g` with `Omega.omega`, stepping through focused, connected, all-arithmetic, and
unfiltered tiers. -/
private def runOmegaWith (g : MVarId) (extra : Array Expr) (useAux : Bool := true)
    (tryAllFallback : Bool := true) : MetaM Bool := do
  let saved ← saveState
  try
    let origTy ← instantiateMVars (← g.getType)
    let origLast? ← g.withContext do pure ((← getLCtx).lastDecl.map (·.fvarId))
    let some g ← g.falseOrByContra | return true
    g.withContext do
      let type ← g.getType
      let negDecl? := match (← getLCtx).lastDecl with
        | some d => if some d.fvarId != origLast? then some d else none
        | none => none
      let (focused, connected, allArith) ← filterOmegaFacts origTy negDecl? extra
      let mut tiers : Array (Array Expr) := #[focused]
      if connected.size > focused.size then tiers := tiers.push connected
      if tryAllFallback then
        if allArith.size > connected.size then tiers := tiers.push allArith
        let allFull := (← getLocalHyps) ++ extra
        if allFull.size > allArith.size then tiers := tiers.push allFull
      let mut pf? : Option Expr := none
      for facts in tiers do
        if let some pf ← tryMeta? (do
            let proof ← mkFreshExprSyntheticOpaqueMVar type
            Omega.omega facts.toList proof.mvarId!
            instantiateMVars proof) then
          pf? := some pf
          break
      let some pf := pf? | throwError "omega failed"
      g.assign (← if useAux then mkAuxTheorem type pf (zetaDelta := true) else pure pf)
    return true
  catch ex =>
    rethrowFatal ex
    saved.restore
    return false

private partial def collectPowPos (e : Expr) (acc : Array Expr × Std.HashSet Expr := (#[], {})) :
    Array Expr × Std.HashSet Expr :=
  let e' := e.cleanupAnnotations
  if Cslib.Tactic.WramOmega.isPowerOfTwo e' && e'.isApp && !e'.hasLooseBVars &&
      !acc.2.contains e' then
    (acc.1.push (mkApp (mkConst ``Nat.two_pow_pos) e'.appArg!), acc.2.insert e')
  else match e with
    | .app f a => collectPowPos a (collectPowPos f acc)
    | .mdata _ b => collectPowPos b acc
    | _ => acc

/-- Close `p` via fast plain `omega`, quick negation refutation, or silent heartbeat-bounded
`Cslib.Tactic.WramOmega.tryProve`. -/
private def tryWramOmega (p : Expr) (extra : Array Expr) : MetaM (Option Expr) := do
  let tagged := Cslib.Tactic.WramOmega.wramArithExt.getState (← getEnv)
  unless looksArith tagged p do return none
  let extraPow := extra ++ (collectPowPos p).1
  let g ← mkFreshExprSyntheticOpaqueMVar p
  if ← runOmegaWith g.mvarId! extraPow then return some (← instantiateMVars g)
  let negTarget? : Option Expr := match_expr p.cleanupAnnotations with
    | Eq α a b => if α.isConstOf ``Nat then some (mkNatNe a b) else none
    | Ne α a b => if α.isConstOf ``Nat then some (mkNatEq a b) else none
    | Not inner => some inner
    | _ => none
  if let some negTgt := negTarget? then
    let saved ← saveState
    let gNeg ← mkFreshExprSyntheticOpaqueMVar negTgt
    let refuted ← runOmegaWith gNeg.mvarId! extraPow (useAux := false) (tryAllFallback := false)
    saved.restore
    if refuted then return none
  let g2 ← mkFreshExprSyntheticOpaqueMVar p
  if ← Cslib.Tactic.WramOmega.tryProve g2.mvarId! (extra := extra) then
    return some (← instantiateMVars g2)
  return none

/-! ## Unified premise discharger -/

private def neqParts? (e : Expr) : Option (Expr × Expr × Expr × Bool) :=
  match_expr e with
  | Ne α a b => some (α.cleanupAnnotations, a, b, true)
  | Not inner => match_expr inner.cleanupAnnotations with
    | Eq α a b => some (α.cleanupAnnotations, a, b, false)
    | _ => none
  | _ => none

/-- Prove a premise `p`:
1. `Code.StoreFree` / `Op.StoreFree` (kernel decision or structural check)
2. syntactic hypothesis match (incl. `Ne.symm` for `a ≠ b` / `b ≠ a`)
3. closed decidable evaluation (`decideClosed?`, also after `zetaReduce`)
4. `Block.footprint` / `Finset.Ico` / `Set.Ico` / `Set.Iio` / `Set.Ici` / `Finset` conversion
5. `omega` and silent `wram_omega`. -/
partial def discharge (F : Facts) (cache : IO.Ref Cache) (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  let key := p.cleanupAnnotations
  if let some hit ← lookupEnvCache (← cache.get).disch key then return hit
  let save (res : Option Expr) : MetaM (Option Expr) := do
    cache.modify fun st => { st with disch := st.disch.insert key res }
    return res
  let saveCast (pf : Expr) := do save (some (← mkExpectedTypeHint pf p))
  if key.isAppOfArity ``Code.StoreFree 3 then
    return ← save (← proveStoreFreeCached? cache key.appArg!)
  if key.isAppOfArity ``Op.StoreFree 3 then return ← save (← proveOpStoreFree? key.appArg!)
  if key.isTrue then return ← save (some (mkConst ``True.intro))
  if let some (_, a, b) := key.eq? then
    if ← withReducible (isDefEq a b) then return ← save (some (← mkEqRefl a))
  if let some h ← WP.Exec.assumption? key then return ← save (some h)
  if let some (α, a, b, isNe) := neqParts? key then
    let eqMk (x y : Expr) := if α.isConstOf ``Nat then pure (mkNatEq x y) else mkEq x y
    let neMk (x y : Expr) := if α.isConstOf ``Nat then pure (mkNatNe x y) else mkAppM ``Ne #[x, y]
    let alt ← if isNe then pure (mkNot (← eqMk a b)) else neMk a b
    if let some h ← WP.Exec.assumption? alt then return ← save (some h)
    for q in [← neMk b a, mkNot (← eqMk b a)] do
      if let some h ← WP.Exec.assumption? q then
        return ← save (some (← mkAppM ``Ne.symm #[h]))
  match ← WP.Exec.decideClosed? key with
  | some (some h) => return ← save (some h)
  | some none => if !key.isFalse then return ← save none
  | none =>
    if !key.hasFVar && !key.hasMVar then
      let q ← Core.betaReduce (← zetaReduce key)
      if q != key then
        if let some (some h) ← WP.Exec.decideClosed? q then return ← saveCast h
  match_expr key with
  | Not inner =>
    let inner := inner.cleanupAnnotations
    match_expr inner with
    | Membership.mem _ _ memInst fp a =>
      if let some (icoProp, iffPf) ← natFinsetIcoIff? memInst fp a then
        if let some h ← discharge F cache (mkNot icoProp) then
          return ← saveCast (mkApp4 (mkConst ``mt) inner icoProp
            (mkApp3 (mkConst ``Iff.mp) inner icoProp iffPf) h)
      if let some (_, _, p1, p2) ← finsetNotMemUnionPair? fp a then
        if let some h1 ← discharge F cache p1 then
          if let some h2 ← discharge F cache p2 then
            if let some pf ← applyIffConst? ``Finset.notMem_union key (mkAnd p1 p2)
                (mkAndIntro p1 p2 h1 h2) false then
              return ← saveCast pf
      match_expr fp.cleanupAnnotations with
      | Singleton.singleton _ _ _ x =>
        if ← isNatFinset fp then
          let pne := mkNatNe a x
          if let some hne ← discharge F cache pne then
            if let some pf ← applyIffConst? ``Finset.notMem_singleton key pne hne false then
              return ← saveCast pf
      | _ => pure ()
    | _ => pure ()
  | Membership.mem _ _ memInst s a =>
    if let some (icoProp, iffPf) ← natFinsetIcoIff? memInst s a then
      if let some h ← discharge F cache icoProp then
        return ← saveCast (mkApp4 (mkConst ``Iff.mpr) key icoProp iffPf h)
    let natSetProp? : Option (Expr × Expr × Expr) := match_expr s.cleanupAnnotations with
      | Set.Ico α inst lo hi => some (α, inst, mkNatIcoProp lo hi a)
      | Set.Iio α inst hi => some (α, inst, mkNatLt a hi)
      | Set.Ici α inst lo => some (α, inst, mkNatLe lo a)
      | _ => none
    if let some (α, inst, prop) := natSetProp? then
      if ← isCanonicalNatPreorder α inst then
        if ← isCanonicalNatSetMem memInst then
          if let some h ← discharge F cache prop then return ← saveCast h
    else match_expr s.cleanupAnnotations with
      | Set.ofPred _ pred =>
        if memInst.cleanupAnnotations.isAppOf ``Set.instMembership then
          if let some h ← discharge F cache (← Core.betaReduce (mkApp pred a)) then
            return ← saveCast h
      | _ => pure ()
  | And q r =>
    if let some hq ← discharge F cache q then
      if let some hr ← discharge F cache r then return ← save (some (mkAndIntro q r hq hr))
  | _ => pure ()
  let extra := (← getDerivedArith cache) ++ F.arithHints
  if let some h ← tryWramOmega key extra then return ← saveCast h
  let pZeta ← Core.betaReduce (← zetaReduce key)
  if pZeta != key then
    if let some h ← tryWramOmega pZeta extra then return ← saveCast h
  save none

end Cslib.WordRAM.MemFrame

end
