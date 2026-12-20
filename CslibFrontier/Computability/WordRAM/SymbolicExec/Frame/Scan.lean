/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.RegisterFrame
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Context scanning and premise discharge for `regs_frame`

Collects local register equations, register frames, execution-derived frames (`Exec.regs_eq` /
`ExecWithin.regs_eq`), and memory equalities into `Cslib.WordRAM.RegsFrame.Facts`, and provides
fast register-premise decision (`discharge`), bank-injectivity proving (`proveBankInjective?`),
and memoized register-key lookup. Loaded via `public meta import` to keep internals out of
non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.RegsFrame.Frame`, `Cslib.WordRAM.RegsFrame.Facts`: register frames and facts.
* `Cslib.WordRAM.RegsFrame.scan`, `Cslib.WordRAM.RegsFrame.regKey`,
  `Cslib.WordRAM.RegsFrame.proveBankInjective?`: scanning, key normalization, and bank injectivity.
-/

public meta section

namespace Cslib.WordRAM.RegsFrame

open Lean Meta Elab Tactic

/-- A register frame: a proof of a statement `∀ xs, s'.regs i = s.regs i` with `i` among `xs`. -/
structure Frame where
  /-- The proof. -/
  proof : Expr
  /-- Its statement. -/
  type : Expr
  /-- How error messages name the frame. -/
  name : MessageData

/-- The facts about registers and whole-memory / cell equalities among the hypotheses. -/
structure Facts where
  /-- The frames, by their later state `s'`. -/
  frames : Std.HashMap Expr (Array Frame) := {}
  /-- The values: `(s, a) ↦ (v, h)` for `h : s.regs a = v` (or `f a = v` for `f : Fin r → ℕ`). -/
  values : Std.HashMap (Expr × Expr) (Expr × Expr) := {}
  /-- Memory equalities: `s' ↦ (s, h)` for `h : s'.mem = s.mem`. -/
  memEqs : Std.HashMap Expr (Expr × Expr) := {}
  /-- Memory cell values: `(s, a) ↦ (v, h)` for `h : s.mem a = v`. -/
  memValues : Std.HashMap (Expr × Expr) (Expr × Expr) := {}

/-- Per-invocation memoization cache for register keys, discharged premises, and resolved reads. -/
structure EvalCache where
  /-- Local context snapshot at cache creation. -/
  baseLCtx : LocalContext
  /-- Memoized `regKey` values keyed by `(r, i)`. -/
  regKeys : Std.HashMap (Expr × Expr) Expr := {}
  /-- Memoized `discharge` outcomes `(result, alwaysValid)`. -/
  disch : Std.HashMap Expr (Option Expr × Bool) := {}
  /-- Memoized `followRead` outcomes keyed by read expression. -/
  resolved : Std.HashMap Expr (Option (Expr × Option Expr)) := {}

/-- Whether every free variable occurring in `e` belongs to `lctx`. -/
def fvarsIn (lctx : LocalContext) (e : Expr) : Bool :=
  !e.hasFVar || (e.find? fun t => match t with | .fvar fv => !lctx.contains fv | _ => false).isNone

/-- Create a fresh `EvalCache` anchored at the current local context. -/
def mkEvalCache : MetaM (IO.Ref EvalCache) := do IO.mkRef { baseLCtx := ← getLCtx }

/-- The parts `(r, s, i)` of a read `s.regs i` of a register of `s : Data r`. -/
def read? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Data.regs 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2) else none

/-- The parts `(r, v, i)` of a bare local `Fin r → ℕ` register-bank application `v i`. -/
def finFnRead? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let .app v i := e.cleanupAnnotations | return none
  let .fvar fv := v | return none
  let some decl := (← getLCtx).find? fv | return none
  if let .forallE _ dom cod _ := decl.type.cleanupAnnotations then
    if !cod.hasLooseBVars then
      let (domC, codC) := (dom.cleanupAnnotations, cod.cleanupAnnotations)
      if codC.isConstOf ``Nat then
        if domC.isAppOfArity ``Fin 1 then return some (domC.appArg!, v, i)
        if domC.isConstOf ``Nat || domC.isConstOf ``Int || domC.isConstOf ``Bool then return none
      else if let some codName := codC.getAppFn.constName? then
        unless ← isReducible codName do return none
  unless (← inferType e).isConstOf ``Nat do return none
  let_expr Fin r := ← whnfR (← inferType i) | return none
  return some (r, v, i)

/-- Whether `F.values` records any bare `Fin r → ℕ` local function read. -/
def hasFinFnValues (F : Facts) : MetaM Bool := do
  let lctx ← getLCtx
  for ((s, _), _) in F.values do
    if let .fvar fv := s then
      if let some d := lctx.find? fv then
        let tyC := d.type.cleanupAnnotations
        if !tyC.isAppOfArity ``Data 1 then
          if !(← whnfR tyC).isAppOfArity ``Data 1 then return true
  return false

/-- The parts `(r, s, a)` of a memory read `s.mem a` of `s : Data r`. -/
def memRead? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Data.mem 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2) else none

private def memProj? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Data.mem 2 then some (e.getArg! 0, e.getArg! 1) else none

private def fastNatVal? (e : Expr) : MetaM (Option ℕ) := do
  let ec := e.cleanupAnnotations
  if let some k := Cslib.Tactic.WramOmega.natLit? ec then return some k
  if ec.isAppOfArity ``Fin.val 2 then return ← WP.Exec.regValue? (ec.getArg! 0) (ec.getArg! 1)
  return none

/-- The key of the register name `i : Fin r`: its value if it evaluates to a literal, so that
`Reg.levels` and `(3 : Fin 64)` are the same register, and otherwise the name itself. -/
def regKey (r i : Expr) : MetaM Expr := do
  match ← WP.Exec.regValue? r i with | some k => return mkRawNatLit k | none => instantiateMVars i

/-- Cached `regKey` lookup avoiding repeated register evaluation. -/
def regKeyCached (cache? : Option (IO.Ref EvalCache)) (r i : Expr) : MetaM Expr := do
  let some ref := cache? | return ← regKey r i
  let k := (r, i)
  if let some v := (← ref.get).regKeys[k]? then return v
  let v ← regKey r i
  ref.modify fun c => { c with regKeys := c.regKeys.insert k v }
  return v

private def execFrame? (he ty : Expr) (J : Name) : MetaM (Option Frame) := do
  if J == ``ExecWithin && ty.getAppNumArgs == 7 then
    let a := ty.getAppArgs
    let finR := mkApp (mkConst ``Fin) a[1]!
    let presTy := mkApp4 (mkConst ``Code.Preserves) a[0]! a[1]! (.bvar 0) a[3]!
    let body := mkAppN (mkConst ``ExecWithin.regs_eq)
      #[a[0]!, a[1]!, a[2]!, a[6]!, a[3]!, a[4]!, a[5]!, .bvar 1, he, .bvar 0]
    let eqTy := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp3 (mkConst ``Data.regs) a[1]! a[5]! (.bvar 1))
      (mkApp3 (mkConst ``Data.regs) a[1]! a[4]! (.bvar 1))
    let proof := mkLambda `i .default finR (mkLambda `hi .default presTy body)
    let type := mkForall `i .default finR (mkForall `hi .default presTy eqTy)
    return some { proof, type, name := m!"{he}.regs_eq" }
  let lemmaName := if J == ``Cslib.Program.Exec then ``Exec.regs_eq else J ++ `regs_eq
  unless (← getEnv).contains lemmaName do return none
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels lemmaName
    let (xs, bis, _) ← forallMetaTelescope (← inferType c)
    let some idx := bis.findIdx? (· == .default) | return none
    unless ← isDefEq (← inferType xs[idx]!) ty do return none
    unless ← isDefEq xs[idx]! he do return none
    let proof := (← abstractMVars (mkAppN c xs) (levels := false)).expr
    if proof.hasMVar then return none
    return some { proof, type := ← inferType proof, name := m!"{he}.regs_eq" }

private def frameState? (ty : Expr) : Option Expr := do
  guard ty.isForall
  let (_, lhs, rhs) ← ty.getForallBody.eq?
  let ((_, s', i), (_, _, i')) ← (·, ·) <$> read? lhs <*> read? rhs
  guard (i.isBVar && i == i' && !s'.hasLooseBVars)
  return s'

private def hasFinFnParam : Expr → MetaM Bool
  | .forallE _ dom body _ => do
    let check (e : Expr) : MetaM Bool := do
      if e.isBVar then return true
      match e.getAppFn.constName? with | some n => isReducible n | none => return false
    let hit ← match dom.cleanupAnnotations with
      | .forallE _ d _ _ =>
        let dC := d.cleanupAnnotations
        if dC.isAppOfArity ``Fin 1 then pure true else check dC
      | domC => check domC
    if hit then return true else hasFinFnParam body
  | _ => return false

private partial def structMayHaveFrameField (env : Environment) (includeMem : Bool)
    (memo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (c : Name) (depth : ℕ := 0) : MetaM Bool := do
  if depth ≥ 3 then return false
  let key := (c, depth)
  if let some b := (← memo.get)[key]? then return b
  let finish b := do
    memo.modify (·.insert key b)
    return b
  if !isStructure env c then return ← finish false
  let some info := env.find? c | return false
  unless info.type.getForallBody.isProp do return ← finish false
  let allowBVarEq ← if includeMem then pure true else hasFinFnParam info.type
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let some pInfo := env.find? proj | continue
    let fTy := pInfo.type.getForallBody
    let fTyC := fTy.cleanupAnnotations
    if fTyC.getAppFn.isBVar then return ← finish true
    if (fTy.find? fun e => e.constName?.any fun n =>
        n == ``Data || n == ``Data.regs || (includeMem && n == ``Data.mem) ||
        n == ``ExecWithin || n == ``Cslib.Program.Exec || n == ``And).isSome then
      return ← finish true
    if let some (α, lhs, _) := fTyC.eq? then
      let αC := α.cleanupAnnotations
      let αMayBeData ← if αC.isBVar then pure true
        else match αC.getAppFn.constName? with | some n => isReducible n | none => pure false
      if αMayBeData || (allowBVarEq && lhs.cleanupAnnotations.getAppFn.isBVar) then
        return ← finish true
    if let .const sub _ := fTyC.getAppFn then
      if env.contains (sub ++ `regs_eq) then return ← finish true
      if sub != c then
        if ← structMayHaveFrameField env includeMem memo sub (depth + 1) then return ← finish true
  finish false

private def nonPropScanHeads : Array Name :=
  #[``Nat, ``Int, ``Bool, ``Fin, ``Data, ``Cslib.Program.Code, ``Basis, ``List, ``Array,
    ``Option, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne, ``Not, ``Fits]

private def isNonPropScanHead (ty : Expr) : Bool :=
  ty.cleanupAnnotations.getAppFn.constName?.any nonPropScanHeads.contains

private partial def addFact (includeMem : Bool)
    (structMemo : IO.Ref (Std.HashMap (Name × ℕ) Bool))
    (regCache : IO.Ref EvalCache) (h ty : Expr) (depth : ℕ := 0) : StateT Facts MetaM Unit := do
  let ty := ty.cleanupAnnotations
  if isNonPropScanHead ty then return
  let addFrame (f : Frame) (s' : Expr) : StateT Facts MetaM Unit :=
    modify fun F => { F with frames := F.frames.insert s' ((F.frames.getD s' #[]).push f) }
  let recordRegVal (key : Expr × Expr) (rhs : Expr) : StateT Facts MetaM Unit := do
    if (read? rhs).isSome then
      if (← get).values.contains key then return
    modify fun F => { F with values := F.values.insert key (rhs, h) }
  if let some (α, lhs, rhs) := ty.eq? then
    let mut isNat := α.isConstOf ``Nat
    if !isNat then
      let αR ← whnfR α
      if αR.isAppOfArity ``Data 1 then
        let r := αR.appArg!
        let (lhsC, rhsC) := (lhs.cleanupAnnotations, rhs.cleanupAnnotations)
        if lhsC != rhsC && (rhsC.find? (· == lhsC)).isNone then
          let pfRegs ← withLocalDeclD `i (mkApp (mkConst ``Fin) r) fun i => do
            let regsEq ← mkAppM ``congrArg #[mkApp (mkConst ``Data.regs) r, h]
            mkLambdaFVars #[i] (← mkCongrFun regsEq i)
          addFrame { proof := pfRegs, type := ← inferType pfRegs, name := m!"{h}" } lhsC
          if includeMem then
            let pfMem ← mkAppM ``congrArg #[mkApp (mkConst ``Data.mem) r, h]
            modify fun F => { F with memEqs := F.memEqs.insert lhsC (rhsC, pfMem) }
        return
      isNat := αR.isConstOf ``Nat
    if (rhs.find? (· == lhs)).isSome then return
    if let some (r, s, i) := read? lhs then
      recordRegVal (s, ← regKeyCached (some regCache) r i) rhs
      if s.isAppOfArity ``Data.comap 4 then
        let a := s.getAppArgs
        recordRegVal (a[3]!, ← regKeyCached (some regCache) a[1]! (mkApp a[2]! i)) rhs
    else if includeMem then
      if let (some (_, s'), some (_, s)) := (memProj? lhs, memProj? rhs) then
        if s' != s then modify fun F => { F with memEqs := F.memEqs.insert s' (s, h) }
        return
      if let some (_, s, a) := memRead? lhs then
        if (memRead? rhs).isSome then
          if (← get).memValues.contains (s, a) then return
        modify fun F => { F with memValues := F.memValues.insert (s, a) (rhs, h) }
        return
    if isNat then
      if let some (r, v, i) ← finFnRead? lhs then
        let key := (v, ← regKeyCached (some regCache) r i)
        unless (← get).values.contains key do
          modify fun F => { F with values := F.values.insert key (rhs, h) }
    return
  if let some s' := frameState? ty then
    addFrame { proof := h, type := ty, name := m!"{h}" } s'
    return
  if ty.isForall then return
  if let some (p, q) := ty.and? then
    addFact includeMem structMemo regCache (mkApp3 (mkConst ``And.left) p q h) p depth
    addFact includeMem structMemo regCache (mkApp3 (mkConst ``And.right) p q h) q depth
    return
  let .const c lvls := ty.getAppFn | return
  if let some f ← execFrame? h ty c then
    if let some s' := frameState? f.type then addFrame f s'
    return
  let env ← getEnv
  unless depth < 3 do return
  unless ← structMayHaveFrameField env includeMem structMemo c depth do return
  let tyArgs := ty.getAppArgs
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let p := mkApp (mkAppN (mkConst proj lvls) tyArgs) h
    addFact includeMem structMemo regCache p (← inferType p) (depth + 1)

private def scanImpl (includeMem : Bool) : MetaM Facts := do
  let mut F : Facts := {}
  let structMemo ← IO.mkRef ({} : Std.HashMap (Name × ℕ) Bool)
  let regCache ← mkEvalCache
  for d in ← getLCtx do
    if d.isImplementationDetail || isNonPropScanHead d.type then continue
    (_, F) ← (addFact includeMem structMemo regCache d.toExpr (← instantiateMVars d.type)).run F
  return F

/-- The facts about registers among the hypotheses. -/
def scan : MetaM Facts := scanImpl true

/-- Register-only context scan for `regs_frame` and `tryProve`. -/
def scanRegs : MetaM Facts := scanImpl false

/-- A proof of `Function.Injective f` for a register map `f : Fin r → Fin s`: checks local
context, standard `Fin` embeddings (`castAdd`, `castLE`, `natAdd`), linear `Fin.mk` definitions
via `omega` on `Fin.val`, and closed `decide`. -/
def proveBankInjective? (f : Expr) : MetaM (Option Expr) := withAtLeastTransparency .default do
  let f ← instantiateMVars f
  if let some hf ← WP.Exec.injective? f then return some hf
  let a := f.getAppArgs
  match f.getAppFn.constName?, a.size with
  | some ``Fin.castAdd, 2 => return some (mkApp2 (mkConst ``Fin.castAdd_injective) a[0]! a[1]!)
  | some ``Fin.castLE, 3 => return some (mkApp3 (mkConst ``Fin.castLE_injective) a[1]! a[0]! a[2]!)
  | some ``Fin.natAdd, 2 => return some (mkApp2 (mkConst ``Fin.natAdd_injective) a[0]! a[1]!)
  | _, _ => pure ()
  let .forallE _ dom cod _ ← whnf (← inferType f) | return none
  let_expr Fin r := ← whnfR dom | return none
  let_expr Fin s := ← whnfR cod | return none
  let hp ← mkAppM ``Function.Injective #[f]
  if let some pf ← WP.Exec.tryMeta? (do
      let g ← mkFreshExprSyntheticOpaqueMVar hp
      let (fv, g1) ← g.mvarId!.introN 3
      g1.withContext do
        let (x, y, h) := (mkFVar fv[0]!, mkFVar fv[1]!, mkFVar fv[2]!)
        let valEq ← mkAppM ``congrArg #[mkApp (mkConst ``Fin.val) s, h]
        let (fx, fy) := (← whnfD (mkApp f x), ← whnfD (mkApp f y))
        unless fx.isAppOfArity ``Fin.mk 3 && fy.isAppOfArity ``Fin.mk 3 do failure
        let eqTy ← mkEq (fx.getArg! 1) (fy.getArg! 1)
        unless ← isDefEq (← inferType valEq) eqTy do failure
        let valGoal ← mkFreshExprSyntheticOpaqueMVar
          (← mkEq (mkApp2 (mkConst ``Fin.val) r x) (mkApp2 (mkConst ``Fin.val) r y))
        let some gContra ← valGoal.mvarId!.falseOrByContra | failure
        gContra.withContext do
          let some neg := (← getLCtx).lastDecl | failure
          Lean.Elab.Tactic.Omega.omega [neg.toExpr, ← mkExpectedTypeHint valEq eqTy] gContra
        g1.assign (mkApp4 (mkConst ``Fin.ext) r x y (← instantiateMVars valGoal))
        instantiateMVars g) then
    return some pf
  if let some (some hf) ← WP.Exec.decideClosed? hp then return some hf
  return none

private partial def provePreserves? (c i : Expr) (fuel : ℕ := 64) :
    MetaM (Option Expr) := withAtLeastTransparency .default do
  if fuel == 0 then return none
  let c ← whnfD c
  let a := c.getAppArgs
  let pair x y := do
    let (some h1, some h2) :=
      (← provePreserves? x i (fuel - 1), ← provePreserves? y i (fuel - 1)) | return none
    mkAppM ``And.intro #[h1, h2]
  match c.getAppFn.constName? with
  | some ``Cslib.Program.Code.skip => return some (mkConst ``True.intro)
  | some ``Cslib.Program.Code.seq => if a.size == 4 then pair a[2]! a[3]! else return none
  | some ``Cslib.Program.Code.branch => if a.size == 5 then pair a[3]! a[4]! else return none
  | some ``Cslib.Program.Code.loop | some ``Cslib.Program.Code.loopUntil =>
    if a.size == 4 then provePreserves? a[3]! i (fuel - 1) else return none
  | some ``Cslib.Program.Code.op =>
    let_expr Fin r := ← whnfR (← inferType i) | return none
    let prim ← whnfR (c.getArg! 2)
    let neDst (d : Expr) : MetaM (Option Expr) := do
      let (some dv, some iv) := (← WP.Exec.regValue? r d, ← WP.Exec.regValue? r i) | return none
      if dv == iv then return none else some <$> mkDecideProof (mkNot (← mkEq d i))
    if prim.isAppOfArity ``Sum.inr 3 then return ← neDst (← mkAppM ``Prod.fst #[prim.getArg! 2])
    let some o ← WP.Exec.dataOp? prim | return none
    let p ← mkAppM ``Code.Preserves #[i, c]
    let pf ← match_expr ← whnfD (← mkAppM ``Op.dest #[o]) with
      | Option.none _ => mkAppM ``Ne.symm #[← mkAppM ``Option.some_ne_none #[i]]
      | Option.some _ d =>
        let some hne ← neDst d | return none
        let someEq ← mkEq (← mkAppM ``Option.some #[d]) (← mkAppM ``Option.some #[i])
        withLocalDeclD `h someEq fun h => do
          mkLambdaFVars #[h] (mkApp hne (← mkAppM ``Option.some.inj #[h]))
      | _ => return none
    if ← isDefEq (← inferType pf) p then return some (← mkExpectedTypeHint pf p) else return none
  | some ``Code.rename =>
    unless a.size == 5 do return none
    let (f, sub) := (a[3]!, a[4]!)
    if let some hne ← WP.Exec.forallRangeNe? f i then
      return some (← mkAppM ``Code.preserves_rename_of_forall_ne #[sub, f, i, hne])
    let pne ← withLocalDeclD `j (mkApp (mkConst ``Fin) a[1]!) fun j => do
      mkForallFVars #[j] (mkNot (← mkEq (mkApp f j) i))
    if let some (some hne) ← WP.Exec.decideClosed? pne then
      return some (← mkAppM ``Code.preserves_rename_of_forall_ne #[sub, f, i, hne])
    return none
  | _ => return none

private def decideKernel? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar || p.hasLevelParam then return none
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  WP.Exec.tryMeta? do
    return mkConst (← withOptions (Elab.async.set · false) <|
      mkAuxLemma [] p (WP.Exec.mkOfDecideEqTrue p inst))

private def unfoldFinList? (l : Expr) (fuel : ℕ := 128) :
    MetaM (Option (Array Expr × Bool)) := do
  let env ← getEnv
  let mut cur := l.cleanupAnnotations
  let mut unfolded := false
  let mut elems : Array Expr := #[]
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if cur.isAppOfArity ``List.nil 1 then return some (elems, unfolded)
    if cur.isAppOfArity ``List.cons 3 then
      elems := elems.push (cur.getArg! 1)
      cur := cur.getArg! 2
      continue
    if let .const c [] := cur then
      match env.find? c with
      | some (.defnInfo info) =>
        cur := info.value
        unfolded := true
        continue
      | _ => return none
    let cur' ← whnfD cur
    if cur' == cur then return none
    cur := cur'
    unfolded := true
  return none

private def buildFinListNotMem (r finR a : Expr) (elems : Array Expr) : Expr := Id.run do
  let mut tail := mkApp (mkConst ``List.nil [.zero]) finR
  let mut pf := mkApp2 (mkConst ``List.not_mem_nil [.zero]) finR a
  for idx in [:elems.size] do
    let y := elems[elems.size - 1 - idx]!
    pf := mkApp6 (mkConst ``List.not_mem_cons_of_ne_of_not_mem [.zero]) finR a y tail
      (WP.Exec.mkFinNeProof r finR a y) pf
    tail := mkApp3 (mkConst ``List.cons [.zero]) finR y tail
  return pf

private def decideFinRel? (p α a b : Expr) (neg : Bool) : MetaM (Option (Option Expr)) := do
  let αC := α.cleanupAnnotations
  unless αC.isAppOfArity ``Fin 1 do return none
  let r := αC.appArg!
  let (some av, some bv) := (← WP.Exec.regValue? r a, ← WP.Exec.regValue? r b) | return none
  if neg then
    if av == bv then return some none
    let eqP := mkApp3 (mkConst ``Eq [.succ .zero]) αC a b
    let decNot := mkApp2 (mkConst ``instDecidableNot) eqP
      (mkApp3 (mkConst ``instDecidableEqFin) r a b)
    return some (some (WP.Exec.mkOfDecideEqTrue p decNot))
  return if av != bv then some none else some (some (WP.Exec.mkFinEqProof r αC a b))

private partial def decideFast? (p : Expr) (fuel : ℕ := 8) : MetaM (Option (Option Expr)) := do
  if fuel == 0 || p.hasFVar || p.hasMVar || p.hasLevelParam then return none
  let pc := p.cleanupAnnotations
  if pc.isAppOfArity ``Ne 3 then
    return ← decideFinRel? p (pc.getArg! 0) (pc.getArg! 1) (pc.getArg! 2) true
  if pc.isAppOfArity ``Eq 3 then
    return ← decideFinRel? p (pc.getArg! 0) (pc.getArg! 1) (pc.getArg! 2) false
  if (pc.isAppOfArity ``LE.le 4 || pc.isAppOfArity ``LT.lt 4) &&
      (pc.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    let isLe := pc.isAppOf ``LE.le
    if (pc.getArg! 1).cleanupAnnotations.isConstOf (if isLe then ``instLENat else ``instLTNat) then
      let (a, b) := (pc.getArg! 2, pc.getArg! 3)
      if let (some av, some bv) := (← fastNatVal? a, ← fastNatVal? b) then
        if (if isLe then av > bv else av ≥ bv) then return some none
        let dec := mkApp2 (mkConst (if isLe then ``Nat.decLe else ``Nat.decLt)) a b
        return some (some (WP.Exec.mkOfDecideEqTrue p dec))
  if pc.isAppOfArity ``And 2 then
    let (p1, p2) := (pc.getArg! 0, pc.getArg! 1)
    match ← decideFast? p1 (fuel - 1) with
    | some none => return some none
    | some (some h1) =>
      match ← decideFast? p2 (fuel - 1) with
      | some none => return some none
      | some (some h2) => return some (some (mkApp4 (mkConst ``And.intro) p1 p2 h1 h2))
      | none => return none
    | none => return none
  if pc.isAppOfArity ``Not 1 then
    let inner := pc.appArg!.cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      return ← decideFinRel? p (inner.getArg! 0) (inner.getArg! 1) (inner.getArg! 2) true
    if inner.isAppOfArity ``Membership.mem 5 &&
        (inner.getArg! 2).cleanupAnnotations.isAppOf ``List.instMembership then
      let αC := (inner.getArg! 0).cleanupAnnotations
      if αC.isAppOfArity ``Fin 1 then
        let (r, lExpr, a) := (αC.appArg!, inner.getArg! 3, inner.getArg! 4)
        if let some av ← WP.Exec.regValue? r a then
          if let some (elems, unfolded) ← unfoldFinList? lExpr then
            let mut allConcrete := true
            for y in elems do
              match ← WP.Exec.regValue? r y with
              | some yv => if yv == av then return some none
              | none =>
                allConcrete := false
                break
            if allConcrete then
              let rawPf := buildFinListNotMem r αC a elems
              return some (some (← if unfolded then mkExpectedTypeHint rawPf p else pure rawPf))
  if pc.isAppOfArity ``Membership.mem 5 && (pc.getArg! 1).cleanupAnnotations.isAppOf ``Set then
    let p' ← whnfD pc
    if p' != pc then
      if let some res ← decideFast? p' (fuel - 1) then
        return some (← res.mapM (mkExpectedTypeHint · p))
  return none

/-- Prove a register-frame premise `p` by kernel decision, fast evaluation, or hypothesis. -/
def discharge (p : Expr) (cache? : Option (IO.Ref EvalCache) := none) :
    MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar then return none
  let isClosed := !p.hasFVar && !p.hasLevelParam
  if let some ref := cache? then
    let c ← ref.get
    if let some (hit, alwaysValid) := c.disch[p]? then
      let lctx ← getLCtx
      match hit with
      | some h => if fvarsIn lctx h then return some h
      | none => if alwaysValid || lctx.numIndices == c.baseLCtx.numIndices then return none
  let save (res : Option Expr) (decidedFalse : Bool := false) : MetaM (Option Expr) := do
    if let some ref := cache? then
      let c ← ref.get
      match res with
      | some h =>
        if !h.hasExprMVar && fvarsIn c.baseLCtx h then
          ref.modify fun c => { c with disch := c.disch.insert p (some h, true) }
      | none =>
        if isClosed then
          let canCache ← if decidedFalse then pure true
            else pure ((← getLCtx).numIndices == c.baseLCtx.numIndices)
          if canCache then
            ref.modify fun c => { c with disch := c.disch.insert p (none, decidedFalse) }
    return res
  let tryDec (q : Expr) : MetaM (Option (Option Expr)) := do
    if let some r ← decideFast? q then return some r
    WP.Exec.decideClosed? q
  if p.isAppOf ``Code.Preserves then
    if let some h ← decideKernel? p then return ← save (some h)
    if p.getAppArgs.size == 4 then
      if let some (some h) ← WP.Exec.tryMeta? (provePreserves? (p.getArg! 3) (p.getArg! 2)) then
        return ← save (some h)
  else if let some r ← tryDec p then
    return ← save r (decidedFalse := r.isNone)
  else
    let q ← Core.betaReduce (← zetaReduce p)
    if q != p then
      if let some r ← tryDec q then
        return ← save (← r.mapM (mkExpectedTypeHint · p)) (decidedFalse := r.isNone)
  save (← WP.Exec.assumption? p)

end Cslib.WordRAM.RegsFrame

end
