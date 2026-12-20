/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Init
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.WP
public meta import CslibFrontier.Tactic.WramOmega.Arith
meta import CslibFrontier.Tactic.Fits
meta import CslibFrontier.Tactic.WramOmega

/-!
# Metaprogramming engine for `wram_exec`, `wram_simp`, and `wram_bounded`

Implements read-after-write simplification (`reduceRegsStep`, `reduceMemStep`), closed/local
side-condition discharge, the weakest-precondition stepper (`walk`, `step`, `branch`),
boundedness proving (`boundedGoals`), and shared tactic plumbing (`rethrowFatal`, `tryMeta?`,
`tryTactic?`, `findHypRev?`, `isPropStruct`, `combineEqProofs`, `runWramExec`). Loaded via
`public meta import` to keep metaprogramming internals out of non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.WP.Exec.Config`, `Cslib.WordRAM.WP.Exec.walk`, `Cslib.WordRAM.WP.Exec.runWramExec`:
  symbolic execution configuration, instruction stepper, and shared `wram_exec` / `wram_exec *`
  driver.
* `Cslib.WordRAM.WP.Exec.reduceRegsStep`, `Cslib.WordRAM.WP.Exec.reduceMemStep`: core simproc steps
  reading registers and memory after writes.
-/

public meta section

namespace Cslib.WordRAM.WP.Exec

open Lean Meta Elab Tactic

/-- Rethrow interrupts and runtime limits (`maxHeartbeats`, `maxRecDepth`). -/
def rethrowFatal {m : Type → Type} [Monad m] [MonadExcept Exception m] (ex : Exception) :
    m Unit := do
  if ex.isInterrupt || ex.isRuntime then throw ex

/-- Run a speculative `MetaM` action, restoring state on failure while rethrowing fatal errors. -/
def tryMeta? {α : Type} (x : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  try return some (← x)
  catch ex =>
    rethrowFatal ex
    saved.restore
    return none

/-- Run a speculative `TacticM` action, restoring state and info trees on failure. -/
def tryTactic? {α : Type} (x : TacticM α) : TacticM (Option α) := do
  let saved ← saveState
  try return some (← x)
  catch ex =>
    rethrowFatal ex
    saved.restore (restoreInfo := true)
    return none

/-- Search the local context in reverse over non-implementation declarations with instantiated,
annotation-cleaned types. -/
def findHypRev? {α : Type} (f : LocalDecl → Expr → MetaM (Option α)) : MetaM (Option α) := do
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    f d (← instantiateMVars d.type).cleanupAnnotations

/-- Build `of_decide_eq_true (p := p) (inst := inst) rfl`. -/
def mkOfDecideEqTrue (p inst : Expr) : Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Direct `Fin r` equality proof `a = b` using `instDecidableEqFin`. -/
def mkFinEqProof (r finR a b : Expr) : Expr :=
  mkOfDecideEqTrue (mkApp3 (mkConst ``Eq [.succ .zero]) finR a b)
    (mkApp3 (mkConst ``instDecidableEqFin) r a b)

/-- Direct `Fin r` disequality proof `a ≠ b` using `instDecidableEqFin`. -/
def mkFinNeProof (r finR a b : Expr) : Expr :=
  let eqP := mkApp3 (mkConst ``Eq [.succ .zero]) finR a b
  let neP := mkApp3 (mkConst ``Ne [.succ .zero]) finR a b
  mkOfDecideEqTrue neP
    (mkApp2 (mkConst ``instDecidableNot) eqP (mkApp3 (mkConst ``instDecidableEqFin) r a b))

/-- Whether `c` is a non-class `Prop`-valued `structure` (excluding `Iff` and `And`). -/
def isPropStruct (env : Environment) (c : Name) : Bool :=
  if c == ``Iff || c == ``And || !isStructure env c || isClass env c then false
  else match env.find? c with
    | some info => info.type.getForallBody.isProp
    | none => false

/-- Append equality proof `h` onto an optional accumulated proof `acc?`. -/
def mkEqTransOpt (acc? : Option Expr) (h : Expr) : MetaM (Option Expr) :=
  match acc? with
  | none => return some h
  | some p => return some (← mkEqTrans p h)

/-- Combine optional left/right equality proofs `pL? : a = m`, `pR? : b = n`, and optional bridge
`mid? : m = n` into a proof of `a = b`. -/
def combineEqProofs (mid : Expr) (pL? pR? : Option Expr) (mid? : Option Expr := none) :
    MetaM Expr := do
  match pL?, mid?, ← pR?.mapM mkEqSymm with
  | none, none, none => mkEqRefl mid
  | some p, none, none | none, some p, none | none, none, some p => pure p
  | some p1, some p2, none | some p1, none, some p2 | none, some p1, some p2 => mkEqTrans p1 p2
  | some p1, some p2, some p3 => mkEqTrans p1 (← mkEqTrans p2 p3)

/-- The value of the register name `i : Fin r` when it has no free variables and evaluates to a
literal, as `(3 : Fin 4)` and abbreviations for `⟨3, _⟩` do (using a fast structural pass before
falling back to `whnfD`). -/
def regValue? (r i : Expr) : MetaM (Option ℕ) := do
  let i ← instantiateMVars i
  if i.hasFVar || i.hasMVar then return none
  let env ← getEnv
  let mut cur := i.cleanupAnnotations
  for _ in [:4] do
    if cur.isAppOfArity ``Fin.mk 3 then
      if let some k := Cslib.Tactic.WramOmega.natLit? (cur.getArg! 1) then return some k
      break
    else if cur.isAppOfArity ``OfNat.ofNat 3 &&
        (cur.getArg! 2).cleanupAnnotations.isAppOf ``Fin.instOfNat then
      if let (some k, some rv) :=
          (Cslib.Tactic.WramOmega.natLit? (cur.getArg! 1), Cslib.Tactic.WramOmega.natLit? r) then
        if rv > 0 then return some (k % rv)
      break
    else if let .const c [] := cur then
      match env.find? c with
      | some (.defnInfo info) => cur := info.value.cleanupAnnotations
      | _ => break
    else break
  match ← whnfD (mkApp2 (mkConst ``Fin.val) r i) with
  | .lit (.natVal k) => return some k
  | v => getNatValue? v

/-- A proof of the proposition `p`, which has no free variables, by evaluating its `Decidable`
instance: `some (some h)` if it evaluates to `true`, `some none` if it evaluates to `false`, and
`none` if `p` has free variables or metavariables, has no instance, or does not evaluate. -/
def decideClosed? (p : Expr) : MetaM (Option (Option Expr)) := do
  if p.hasFVar || p.hasMVar then return none
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
  let v ← withAtLeastTransparency .default <| whnf (mkApp2 (mkConst ``Decidable.decide) p inst)
  if v.isConstOf ``Bool.true then return some (some (mkOfDecideEqTrue p inst))
  if v.isConstOf ``Bool.false then return some none
  return none

/-- A hypothesis of type `p`, compared syntactically, so that the search costs no unification. -/
def assumption? (p : Expr) : MetaM (Option Expr) := do
  let p := p.cleanupAnnotations
  findHypRev? fun d ty => return if ty == p then some d.toExpr else none

/-- The discharger of `wram_exec` and `wram_simp`. A proposition without free variables, such as a
comparison of register names, is decided by evaluation and is not passed on if it is false;
otherwise a hypothesis of the same type proves it, or else the discharger `tac` of the call. -/
def discharge (tac : Simp.Discharge) (p : Expr) : SimpM (Option Expr) := do
  let p ← instantiateMVars p
  if let some r ← decideClosed? p then return r
  if let some h ← assumption? p then return some h
  tac p

private def finVal (n i : Expr) : MetaM (Expr × Bool) := do
  let i' ← whnfD i
  return if i'.isAppOfArity ``Fin.mk 3 then (i'.getArg! 1, true)
    else (mkApp2 (mkConst ``Fin.val) n i, false)

private def outsideRange? (j i : Expr) : MetaM (Option Expr) := do
  let .app f a := i | return none
  let some hj ← findHypRev? fun d ty => do
      let_expr Not p := ty | return none
      let_expr Membership.mem _ _ _ s j' := p | return none
      let_expr Set.range _ _ f' := s | return none
      return if f' == f && j' == j then some d.toExpr else none
    | return none
  let hmem ← mkAppOptM ``Set.mem_range_self #[none, none, some f, some a]
  mkAppM ``Ne.symm #[← mkAppM ``ne_of_mem_of_not_mem #[hmem, hj]]

/-- A hypothesis `Function.Injective f`. -/
def injective? (f : Expr) : MetaM (Option Expr) :=
  findHypRev? fun d ty => do
    let_expr Function.Injective _ _ f' := ty | return none
    return if f' == f then some d.toExpr else none

private def neSides? (p : Expr) : Option (Expr × Expr) :=
  if p.isAppOfArity ``Ne 3 then some (p.getArg! 1, p.getArg! 2)
  else if p.isAppOfArity ``Not 1 && p.appArg!.isAppOfArity ``Eq 3 then
    some (p.appArg!.getArg! 1, p.appArg!.getArg! 2)
  else none

private def forallNe? (j i : Expr) : MetaM (Option Expr) :=
  findHypRev? fun d ty => do
    unless ty.isForall && (neSides? ty.getForallBody).isSome do return none
    withNewMCtxDepth do
      let (xs, _, body) ← forallMetaTelescope ty
      let some (a, b) := neSides? body | return none
      for (l, r, symm) in [(j, i, false), (i, j, true)] do
        let s ← saveState
        if ← withReducible (isDefEq a l <&&> isDefEq b r) then
          let h ← instantiateMVars (mkAppN d.toExpr xs)
          unless h.hasMVar do return some (← if symm then mkAppM ``Ne.symm #[h] else pure h)
        s.restore
      return none

/-- A hypothesis `∀ j, f j ≠ i`, proving `i ∉ Set.range f` directly. -/
def forallRangeNe? (f i : Expr) : MetaM (Option Expr) :=
  findHypRev? fun d ty => do
    let .forallE _ _ body _ := ty | return none
    let some (a, b) := neSides? body | return none
    let check (l r : Expr) := match l with | .app f' (.bvar 0) => f' == f && r == i | _ => false
    if check a b then return some d.toExpr
    if check b a then
      return some (← withLocalDeclD `j ty.bindingDomain! fun j => do
        mkLambdaFVars #[j] (← mkAppM ``Ne.symm #[mkApp d.toExpr j]))
    return none

private def outsideSet? (j i : Expr) : MetaM (Option Expr) :=
  findHypRev? fun d ty => do
    let some q := ty.not? | return none
    let q := q.cleanupAnnotations
    unless q.isAppOfArity ``Membership.mem 5 do return none
    let args := q.getAppArgs
    unless ← withReducible (isDefEq args[4]! i) do return none
    let memJ := mkAppN q.getAppFn (args.set! 4 j)
    let hj? ← match ← decideClosed? memJ with
      | some (some h) => pure (some h)
      | _ => assumption? memJ
    let some hj := hj? | return none
    withLocalDeclD `heq (← mkEq j i) fun heq => do
      let motive ← withLocalDeclD `x (← inferType j) fun x =>
        mkLambdaFVars #[x] (mkAppN q.getAppFn (args.set! 4 x))
      let memI ← mkAppM ``Eq.mp #[← mkCongrArg motive heq, hj]
      some <$> mkLambdaFVars #[heq] (mkApp d.toExpr memI)

private def regNeLocal? (j i : Expr) : MetaM (Option (Option Expr)) := do
  if let some r ← decideClosed? (← mkAppM ``Ne #[j, i]) then return some r
  let assumeNe (a b : Expr) : MetaM (Option Expr) := do
    if let some h ← assumption? (← mkAppM ``Ne #[a, b]) then return some h
    assumption? (mkNot (← mkEq a b))
  for f in [assumeNe, outsideRange?, outsideSet?] do
    if let some h ← f j i then return some (some h)
    if let some h ← f i j then return some (some (← mkAppM ``Ne.symm #[h]))
  if let some h ← forallNe? j i then return some (some h)
  return none

private partial def regNe? (j i : Expr) : SimpM (Option Expr) := do
  if let some r ← regNeLocal? j i then return r
  if let (.app f b, .app f' a) := (j, i) then
    if f == f' then
      if let some hf ← injective? f then
        if let some h ← regNe? b a then return some (← mkAppM ``Function.Injective.ne #[hf, h])
  let_expr Fin n := ← whnfR (← inferType j) | return none
  let ((vj, cj), (vi, ci)) := (← finVal n j, ← finVal n i)
  unless cj || ci do return none
  let some h ← Simp.withPreservedCache <| (← Simp.getMethods).discharge? (← mkAppM ``Ne #[vj, vi])
    | return none
  return some (mkApp4 (mkConst ``Fin.ne_of_val_ne) n j i h)

/-- Fast structural step reading register `j` after `Data.write` or `Data.set` (literal or
syntactically identical register names). -/
def reduceRegsFast? (r d j : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr d with
  | Data.write r' x a v =>
    unless r' == r do unless ← isDefEq r' r do return none
    return some (mkApp3 (mkConst ``Data.regs) r' x j,
      mkAppN (mkConst ``Data.write_regs_apply) #[r', x, a, v, j])
  | Data.set r' x i v =>
    unless r' == r do unless ← isDefEq r' r do return none
    if let (some iv, some jv) := (← regValue? r' i, ← regValue? r j) then
      let finR := mkApp (mkConst ``Fin) r'
      if iv == jv then
        return some (v,
          mkAppN (mkConst ``Data.set_regs_of_eq) #[r', x, i, j, mkFinEqProof r' finR j i, v])
      return some (mkApp3 (mkConst ``Data.regs) r' x j,
        mkAppN (mkConst ``Data.set_regs_of_ne) #[r', x, i, j, mkFinNeProof r' finR j i, v])
    let (i, j) := (← instantiateMVars i, ← instantiateMVars j)
    if i == j then
      return some (v, mkAppN (mkConst ``Data.set_regs_of_eq) #[r', x, i, j, ← mkEqRefl i, v])
    return none
  | _ => return none

/-- Read a register after `Data.set` and `Data.write`, one layer at a time. Register names that
evaluate to literals are compared by evaluation; others are equal when they are the same term or
unfold to constructors with the same value, and different by `regNe?`. -/
def reduceRegsStep (e : Expr) : SimpM Simp.Step := do
  let_expr Data.regs r d j := e | return .continue
  if let some (rhs, pf) ← reduceRegsFast? r d j then
    return .visit { expr := rhs, proof? := pf }
  let_expr Data.set _ x i v := d | return .continue
  let (i, j) := (← instantiateMVars i, ← instantiateMVars j)
  let ((vi, ci), (vj, cj)) := (← finVal r i, ← finVal r j)
  if ci && cj && vi == vj then
    let h := mkApp4 (mkConst ``Fin.ext) r j i (← mkEqRefl vj)
    return .visit
      { expr := v, proof? := mkAppN (mkConst ``Data.set_regs_of_eq) #[r, x, i, j, h, v] }
  let some h ← regNe? j i | return .continue
  return .visit
    { expr := mkApp3 (mkConst ``Data.regs) r x j,
      proof? := mkAppN (mkConst ``Data.set_regs_of_ne) #[r, x, i, j, h, v] }

/-- Read memory after `Data.set` and `Data.write`, one layer at a time. Two addresses are equal
when they are the same term; otherwise the discharger decides them, first unequal, then equal.
A read after a write it cannot decide is final, so that `Data.reduceWriteMem` leaves it alone. -/
def reduceMemStep (e : Expr) : SimpM Simp.Step := do
  let_expr Data.mem r d b := e | return .continue
  let read x := mkApp3 (mkConst ``Data.mem) r x b
  match_expr d with
  | Data.set _ x i v =>
    return .visit
      { expr := read x, proof? := mkAppN (mkConst ``Data.set_mem_apply) #[r, x, i, v, b] }
  | Data.write _ x a v =>
    let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
    if a == b then
      return .visit { expr := v, proof? := mkAppN (mkConst ``Data.write_mem_self) #[r, x, a, v] }
    let disch := (← Simp.getMethods).discharge?
    if let some h ← Simp.withPreservedCache <| disch (mkNot (← mkEq b a)) then
      return .visit
        { expr := read x, proof? := mkAppN (mkConst ``Data.write_mem_of_ne) #[r, x, a, b, h, v] }
    if let some h ← Simp.withPreservedCache <| disch (← mkEq b a) then
      return .visit
        { expr := v, proof? := mkAppN (mkConst ``Data.write_mem_of_eq) #[r, x, a, b, h, v] }
    return .done { expr := e }
  | _ => return .continue

/-- Close the goal `g` with the tactic `tac`, or restore the state and report failure. -/
def closesWith (tac : TSyntax `tactic) (g : MVarId) : TacticM Bool := do
  return (← tryTactic? (do unless (← evalTacticAt tac g).isEmpty do failure)).isSome

/-- Beta-reduce the head of `e` until it is no longer a λ-abstraction applied to arguments. -/
partial def headBetaAll (e : Expr) : Expr :=
  if e.getAppFn.isLambda then headBetaAll e.headBeta else e

/-- The simplification context of one `wram_exec` call, its discharger, and side goals. -/
structure Config where
  /-- The simp context. -/
  ctx : Simp.Context
  /-- The simprocs. -/
  simprocs : Simp.SimprocsArray
  /-- The discharger of conditional simp lemmas. -/
  simpDischarge : Simp.Discharge
  /-- The discharger of side conditions and branch conditions. -/
  disch : TSyntax `tactic
  /-- The side conditions left as goals. -/
  sideGoals : IO.Ref (Array MVarId)
  /-- The number of rules applied. -/
  steps : IO.Ref ℕ
  /-- Whether to split an undecided conditional rather than stop at it. -/
  split : Bool
  /-- Optional extra simplification pass run after `wram_simps` (used by `wram_exec *`). -/
  extraSimp? : Option (Expr → MetaM Simp.Result) := none

private def chainSimpResult (r1 r2 : Simp.Result) : MetaM Simp.Result := do
  match r1.proof?, r2.proof? with
  | none, none => return { expr := r2.expr }
  | some p1, none => return { expr := r2.expr, proof? := some p1 }
  | none, some p2 => return { expr := r2.expr, proof? := some p2 }
  | some p1, some p2 => return { expr := r2.expr, proof? := some (← mkEqTrans p1 p2) }

/-- Run `Lean.Meta.simp` followed by an optional extra simplification pass and follow-up `simp`. -/
def simpWithExtra (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) (disch : Simp.Discharge)
    (extra? : Option (Expr → MetaM Simp.Result)) (e : Expr) : MetaM Simp.Result := do
  let (r1, s1) ← Lean.Meta.simp e ctx simprocs (some disch)
  Simp.reportDiag s1.diag
  let some hook := extra? | return r1
  let r2 ← hook r1.expr
  if r2.expr == r1.expr && r2.proof?.isNone then return r1
  let r12 ← chainSimpResult r1 r2
  let (r3, s3) ← Lean.Meta.simp r12.expr ctx simprocs (some disch)
  Simp.reportDiag s3.diag
  chainSimpResult r12 r3

/-- Simplify `e` with the simp set of the call. -/
def simpExpr (cfg : Config) (e : Expr) : MetaM Simp.Result :=
  simpWithExtra cfg.ctx cfg.simprocs cfg.simpDischarge cfg.extraSimp? e

/-- Prove the proposition `p` by simplification to `True`, by evaluation if it has no free
variables, by a hypothesis of its type, or by `prove`. Returns the proof, or the simplification of
`p`. -/
def tryProve (cfg : Config) (prove : MVarId → TacticM Bool) (p : Expr) :
    TacticM (Option Expr × Simp.Result) := do
  let res ← simpExpr cfg p
  if res.expr.isTrue then return (some (← mkOfEqTrue (← res.getProof)), res)
  if res.expr.isFalse then return (none, res)
  let close h := do return (some (← mkEqMPR (← res.getProof) h), res)
  match ← decideClosed? res.expr with
  | some (some h) => return ← close h
  | some none => return (none, res)
  | none => pure ()
  if let some h ← assumption? res.expr then return ← close h
  let g ← mkFreshExprSyntheticOpaqueMVar res.expr
  if ← prove g.mvarId! then return ← close g
  return (none, res)

/-- Apply `rule` to the goal `g`, returning its arguments with the names of their binders. -/
def applyRule (cfg : Config) (g : MVarId) (rule : Name) : MetaM (Array (Name × Expr)) := do
  let c ← mkConstWithFreshMVarLevels rule
  let ty ← inferType c
  let (args, _, concl) ← forallMetaTelescope ty
  unless ← isDefEq concl (← g.getType) do
    throwError "wram_exec: `{rule}` does not apply to the goal{indentExpr (← g.getType)}"
  g.assign (mkAppN c args)
  cfg.steps.modify (· + 1)
  return (← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)).zip args

/-- Evaluate the premise `arg : lhs = rhs` by simplifying `lhs` and unifying the result with
`rhs`, which determines the values it names. -/
def evalPremise (cfg : Config) (arg lhs rhs : Expr) : MetaM Unit := do
  let res ← simpExpr cfg lhs
  unless ← isDefEq rhs res.expr do
    throwError "wram_exec: could not evaluate{indentExpr lhs}\nIt simplifies to\
      {indentExpr res.expr}\nwhich does not have the form{indentExpr rhs}"
  arg.mvarId!.assign (← res.getProof)

/-- Prove the side condition `arg`, or leave its simplification as a goal tagged `tag`. -/
def sidePremise (cfg : Config) (tag : Name) (arg : Expr) : TacticM Unit := do
  let (prf?, res) ← tryProve cfg (closesWith cfg.disch) (← instantiateMVars (← inferType arg))
  match prf? with
  | some prf => arg.mvarId!.assign prf
  | none =>
    let g ← mkFreshExprSyntheticOpaqueMVar res.expr tag
    arg.mvarId!.assign (← mkEqMPR (← res.getProof) g)
    cfg.sideGoals.modify (·.push g.mvarId!)

/-- A fresh goal, with the given tag, for the premise `arg`, whose statement is beta-reduced. -/
def premiseGoal (arg : Expr) (tag : Name) : MetaM MVarId := do
  let g ← mkFreshExprSyntheticOpaqueMVar (headBetaAll (← instantiateMVars (← inferType arg))) tag
  arg.mvarId!.assign g
  return g.mvarId!

/-- The data operation of a primitive that reduces to a deterministic instruction. -/
def dataOp? (primitive : Expr) : MetaM (Option Expr) := do
  let_expr Sum.inl _ _ o := ← whnfR primitive | return none
  return some o

private def directOpRules : Array (Name × Name) :=
  #[(``Op.const, ``WP.const), (``Op.copy, ``WP.copy), (``Op.load, ``WP.load),
    (``Op.store, ``WP.store), (``Op.bin, ``WP.bin), (``Op.width, ``WP.width),
    (``Op.exactWidth, ``WP.exactWidth), (``Op.alu, ``WP.alu)]

/-- The rule executing the data instruction `o`, if there is one.

An instruction written with `Op.const`, `Op.copy`, `Op.load`, `Op.store`, `Op.bin`, `Op.width`,
`Op.exactBin`, `Op.exactWidth` or the constructor `Op.alu` has the rule of that form. Any other
instruction is unfolded at its head, one definition at a time, until one of these forms appears:
`Op.addAdditive` unfolds to `Op.alu` and runs by `WP.alu`, and an instruction defined as
`.exactBin .sub d i j` runs by `WP.exactSub`, since `Op.exactBin` is not unfolded in turn. Nothing
else is reduced, so the answer is `none`, and execution stops at the instruction, when its head is
not a definition that unfolds: a variable, an irreducible definition, or a `match`. -/
partial def opRule? (o : Expr) : MetaM (Option Name) := do
  if let some fn := o.getAppFn.constName? then
    if let some (_, r) := directOpRules.find? (·.1 == fn) then return some r
    if fn == ``Op.exactBin then
      return some <| match (o.getArg! 1).constName? with
        | some ``BinOp.sub => ``WP.exactSub
        | some ``BinOp.div => ``WP.exactDiv
        | some ``BinOp.mod => ``WP.exactMod
        | _ => ``WP.exactBin
  let some o ← unfoldDefinition? o | return none
  opRule? o

private def exactRule (rule : Name) : Name := .str ``WP.Exact rule.getString!

mutual

/-- Execute the program of the goal `g : WP w c x Q`, or `g : WP.Exact w c x Q`, instruction by
instruction, and return the goals where execution stops: `Q y T` at the end of the program, and
`WP w c' y Q'` (respectively `WP.Exact w c' y Q'`) at a loop, a random sample or a program given by
name. -/
partial def walk (cfg : Config) (g : MVarId) : TacticM (Array MVarId) := g.withContext do
  let tgt := headBetaAll (← instantiateMVars (← g.getType))
  let g ← g.replaceTargetDefEq tgt
  let tgt := tgt.consumeMData
  let exact := tgt.isAppOfArity ``WP.Exact 6
  unless exact || tgt.isAppOfArity ``WP 6 do return #[g]
  let rule r := if exact then exactRule r else r
  let code ← whnfR (tgt.getArg! 3)
  match code.getAppFn.constName? with
  | some ``Cslib.Program.Code.skip => step cfg g (rule ``WP.skip)
  | some ``Cslib.Program.Code.seq => step cfg g (rule ``WP.seq)
  | some ``Cslib.Program.Code.op =>
    let some o ← dataOp? (code.getArg! 2) | return #[g]
    match ← opRule? o with | some r => step cfg g (rule r) | none => return #[g]
  | some ``Cslib.Program.Code.branch =>
    match (code.getArg! 2).getAppFn.constName? with
    | some ``Cond.lt => branch cfg g (rule ``WP.branch_lt)
    | some ``Cond.eq => branch cfg g (rule ``WP.branch_eq)
    | _ => return #[g]
  | some c =>
    unless cfg.ctx.simpTheorems.isDeclToUnfold c do return #[g]
    let some code ← unfoldDefinition? code | return #[g]
    walk cfg (← g.replaceTargetDefEq (mkAppN tgt.getAppFn (tgt.getAppArgs.set! 3 code)))
  | none => return #[g]

/-- Apply the rule `rule` to `g`: evaluate the values it reads, prove or leave its side
conditions, and continue with its continuation `h`. -/
partial def step (cfg : Config) (g : MVarId) (rule : Name) : TacticM (Array MVarId) := do
  let tag ← g.getTag
  let mut cont := none
  for (n, arg) in ← applyRule cfg g rule do
    if ← arg.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType arg)
    unless ← isProp ty do continue
    if n == `h then cont := some arg
    else if let some (_, lhs, rhs) := ty.eq? then
      if rhs.hasExprMVar then evalPremise cfg arg lhs rhs else sidePremise cfg n arg
    else sidePremise cfg n arg
  let some arg := cont | throwError "wram_exec: `{rule}` has no continuation"
  walk cfg (← premiseGoal arg tag)

/-- Apply the conditional rule `rule` to `g`: evaluate the compared values, take the branch that
`simp` or the discharger decides, and otherwise continue in both with the hypothesis `hc`, or stop
at the conditional if `cfg.split` is false. -/
partial def branch (cfg : Config) (g : MVarId) (rule : Name) : TacticM (Array MVarId) := do
  let tag ← g.getTag
  let saved ← saveState
  let args ← applyRule cfg g rule
  for (n, arg) in args do
    if n == `hi || n == `hj then
      let some (_, lhs, rhs) := (← instantiateMVars (← inferType arg)).eq?
        | throwError "wram_exec: unexpected premise of `{rule}`"
      evalPremise cfg arg lhs rhs
  let some hpos := args.find? (·.1 == `hpos) |>.map (·.2) | throwError "wram_exec: no `hpos`"
  let some hneg := args.find? (·.1 == `hneg) |>.map (·.2) | throwError "wram_exec: no `hneg`"
  let forallParts e : MetaM (Expr × Expr) := do
    let .forallE _ dom body _ ← instantiateMVars (← inferType e)
      | throwError "wram_exec: unexpected premise of `{rule}`"
    return (dom, body)
  let (cond, _) ← forallParts hpos
  let take (keep drop : Expr) (contra : Expr → Expr) : TacticM (Array MVarId) := do
    let ((dom, body), (ndom, nbody)) := (← forallParts keep, ← forallParts drop)
    drop.mvarId!.assign (← withLocalDeclD `hc ndom fun hc => do
      mkLambdaFVars #[hc] (← mkFalseElim nbody (contra hc)))
    let k ← mkFreshExprSyntheticOpaqueMVar (headBetaAll body) tag
    keep.mvarId!.assign (.lam `hc dom k .default)
    walk cfg k.mvarId!
  if let some p := (← tryProve cfg (closesWith cfg.disch) cond).1 then
    return ← take hpos hneg fun hc => mkApp hc p
  if let some np := (← tryProve cfg (closesWith cfg.disch) (mkNot cond)).1 then
    return ← take hneg hpos fun hc => mkApp np hc
  unless cfg.split do
    saved.restore
    cfg.steps.modify (· - 1)
    return #[g]
  let (_, gpos) ← (← premiseGoal hpos (tag ++ `pos)).intro `hc
  let (_, gneg) ← (← premiseGoal hneg (tag ++ `neg)).intro `hc
  return (← walk cfg gpos) ++ (← walk cfg gneg)

end

/-- Turn a goal `∃ y, ExecWithin w c x y T ∧ P y`, `ExecWithin w c x y T` or
`∃ y T, ExecWithin w c x y T ∧ Q y T` into a `WP` goal, and the same goals with `Exec` into a
`WP.Exact` goal. Returns the new goal, whether its postcondition states the data reached,
`t ≤ T ∧ y' = y` (respectively `t = T ∧ y' = y`), and whether it counts instructions exactly. -/
def toWP (g : MVarId) : MetaM (MVarId × Bool × Bool) := g.withContext do
  let tgt := (headBetaAll (← instantiateMVars (← g.getType))).consumeMData
  if tgt.isAppOfArity ``WP 6 then return (g, false, false)
  if tgt.isAppOfArity ``WP.Exact 6 then return (g, false, true)
  for (rule, eq, exact) in [(``WP.exists_execWithin, false, false), (``WP.execWithin, true, false),
      (``WP.Exact.exists_exec, false, true), (``WP.Exact.exec, true, true)] do
    if let some g' ← tryMeta? (do
        let [g'] ← g.apply (← mkConstWithFreshMVarLevels rule) | failure
        return g') then
      return (g', eq, exact)
  for (pred, exact) in [(``WP, false), (``WP.Exact, true)] do
    let s ← saveState
    let wp ← mkConstWithFreshMVarLevels pred
    let (args, _, _) ← forallMetaTelescope (← inferType wp)
    let e := mkAppN wp args
    if ← isDefEq e tgt then return (← g.replaceTargetDefEq (← instantiateMVars e), false, exact)
    s.restore
  throwError "wram_exec: expected a goal `WP w c x Q`, `∃ y, ExecWithin w c x y T ∧ P y`, \
    `ExecWithin w c x y T` or `∃ y T, ExecWithin w c x y T ∧ Q y T`, or one of these with `Exec` \
    and `WP.Exact`, got{indentExpr tgt}"

/-- At the end of a program, prove a leading instruction bound `t ≤ T` of the postcondition, or an
instruction count `t = T` if `exact`, by `omega`, and leave the rest, unless `eq` and it is an
equation between data closed by reducible `rfl`. -/
def closeBound (cfg : Config) (eq exact : Bool) (g : MVarId) : TacticM (Option MVarId) :=
    g.withContext do
  let some (A, B) := (← instantiateMVars (← g.getType)).consumeMData.and? | return some g
  let count := exact && A.isAppOfArity ``Eq 3 && (A.getArg! 0).isConstOf ``Nat
  unless A.isAppOfArity ``LE.le 4 || count do return some g
  let some prf := (← tryProve cfg (closesWith (← `(tactic| omega))) A).1 | return some g
  let g' ← mkFreshExprSyntheticOpaqueMVar B (← g.getTag)
  g.assign (← mkAppM ``And.intro #[prf, g'])
  if eq then
    if (← tryMeta? (withReducible g'.mvarId!.refl)).isSome then return none
  return some g'.mvarId!

/-- The hypotheses `x.Bounded w`, with the data `x` of each. -/
def boundedHyps (w : Expr) : MetaM (Array (Expr × Expr)) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let_expr Data.Bounded _ w' x := (← instantiateMVars d.type).cleanupAnnotations | return acc
    return if w' == w then acc.push (d.toExpr, x) else acc

/-- Prove `Fits w v` from a hypothesis `x.Bounded w` when `v` is a register or memory cell of `x`:
syntactically, or else up to unfolding, as for a field of a state read from `x`. -/
def fitsOfBounded? (w v : Expr) : MetaM (Option Expr) := do
  let hyps ← boundedHyps w
  let read? x field arg : MetaM (Option Expr) := do
    let some (hx, _) := hyps.find? (·.2 == x) | return none
    return some (mkApp (← mkAppM field #[hx]) arg)
  let found? ← match_expr v with
    | Data.regs _ x i => read? x ``And.left i
    | Data.mem _ x a => read? x ``And.right a
    | _ => pure none
  if found?.isSome then return found?
  let p ← mkAppM ``Fits #[w, v]
  for (hx, _) in hyps do
    for field in [``And.right, ``And.left] do
      let f ← mkAppM field #[hx]
      let .forallE _ dom _ _ ← whnf (← inferType f) | continue
      let h := mkApp f (← mkFreshExprMVar dom)
      if ← isDefEq (← inferType h) p then return some (← instantiateMVars h)
  return none

/-- The goals `wram_bounded` leaves from the goal `g`. Word-sizedness of data built by `Data.set`
and `Data.write` reduces to that of the data written to, and to the fitting conditions of the values
written; a goal that is a hypothesis is closed by it, and a value read from data with a hypothesis
`x.Bounded w` fits by that hypothesis. -/
partial def boundedGoals (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if let some h ← assumption? tgt then
    g.assign h
    return []
  let sub rule : MetaM (List MVarId) := do
    return (← (← g.apply (← mkConstWithFreshMVarLevels rule)).mapM boundedGoals).flatten
  match_expr tgt with
  | Data.Bounded _ _ d =>
    match_expr d with
    | Data.set _ _ _ _ => sub ``Data.Bounded.set
    | Data.write _ _ _ _ => sub ``Data.Bounded.write
    | _ => return [g]
  | Fits w v =>
    let some h ← fitsOfBounded? w v | return [g]
    g.assign h
    return []
  | _ => return [g]

/-- The simp call of `wram_exec` and `wram_simp`: the simp set `wram_simps`, the simplification
procedures of arithmetic on numerals, and the given lemmas `args`, with the side conditions of
lemmas proved by `disch`. -/
def simpCall (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (args : Array Syntax) :
    MacroM (TSyntax `tactic) := do
  let args : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := ⟨(Syntax.mkSep args (mkAtom ",")).getArgs⟩
  `(tactic| simp (disch := $disch) only [wram_simps, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceGT, Nat.reduceLeDiff,
    Nat.reduceEqDiff, $args,*])

/-- Run `k` with the simp context of a `wram_exec` or `wram_simp` call, whose discharger is
`WP.Exec.discharge` around the tactic `disch`. -/
def withSimpContext {α : Type} (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq)
    (args : Array Syntax) (k : Simp.Context → Simp.SimprocsArray → Simp.Discharge → TacticM α) :
    TacticM α := do
  let { ctx, simprocs, dischargeWrapper, .. } ←
    mkSimpContext (← liftMacroM <| simpCall disch args) (eraseLocal := false)
  dischargeWrapper.with fun tac? => k ctx simprocs (discharge (tac?.getD fun _ => pure none))

/-- The discharger of a `wram_exec` or `wram_simp` call: the given one, or by default `fits` on
a word-size bound, `omega` on plain arithmetic, and (when `wram.exec.autoWramOmega` is true)
silent heartbeat-bounded `wram_omega`. -/
def dischOf (d? : Option (TSyntax ``Lean.Parser.Tactic.discharger))
    (autoWramOmega : Bool := true) :
    MacroM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  match d? with
  | some d => pure ⟨d.raw[3]⟩
  | none =>
    if autoWramOmega then `(Lean.Parser.Tactic.tacticSeq| first | fits | omega | wram_omega_silent)
    else `(Lean.Parser.Tactic.tacticSeq| first | fits | omega)

/-- Shared driver for `wram_exec` and `wram_exec *`. -/
def runWramExec (cfgStx : TSyntax ``Lean.Parser.Tactic.optConfig)
    (d? : Option (TSyntax ``Lean.Parser.Tactic.discharger)) (args : Array Syntax)
    (label : String := "wram_exec")
    (extraSimp? : Option (Expr → MetaM Simp.Result) := none) : TacticM Unit := withMainContext do
  let mut split := true
  for item in cfgStx.raw[0].getArgs do
    match item[0] with
    | `(Lean.Parser.Tactic.negConfigItem| -split) => split := false
    | `(Lean.Parser.Tactic.posConfigItem| +split) => split := true
    | _ => throwErrorAt item "{label}: unknown option; the only option is `-split`"
  let userDisch ← liftMacroM <| dischOf d? (wram.exec.autoWramOmega.get (← getOptions))
  let disch ← `(tactic| ($userDisch))
  withSimpContext userDisch args fun ctx simprocs simpDischarge => do
    let sideGoals ← IO.mkRef #[]
    let steps ← IO.mkRef 0
    let cfg : Config := { ctx, simprocs, simpDischarge, disch, sideGoals, steps, split, extraSimp? }
    let (g, eq, exact) ← toWP (← getMainGoal)
    let mains ← walk cfg g
    if (← cfg.steps.get) == 0 then
      let tgt ← instantiateMVars (← g.getType)
      throwError "{label}: nothing to execute in{indentExpr tgt}\nThe program starts with a \
        loop, a random sample, an instruction without a rule or a program given by name. Apply \
        its specification with `WP.of_execWithin`, or name the program among the hints. A \
        program already named there has a definition that does not unfold, or starts with one \
        of these itself."
    replaceMainGoal ((← mains.filterMapM (closeBound cfg eq exact)) ++ (← cfg.sideGoals.get)).toList

end Cslib.WordRAM.WP.Exec

end
