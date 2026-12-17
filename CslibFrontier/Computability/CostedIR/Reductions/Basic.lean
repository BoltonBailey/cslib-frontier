/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Combinators
public import CslibFrontier.Languages.Probabilistic.Oracle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# CostedIR Reductions, Standalone Simulators, and Resource Contracts

Defines purely syntactic cryptographic reductions (`CostedRed`, `TwoPhaseCostedRed`,
`OneToTwoPhaseRed`), standalone simulators (`CostedSim`), source-game oracle codecs (`GameCodec`,
`handlerImpl`), syntactic composition combinators (`CostedRed.precompose`,
`CostedRed.precomposeSame`, `TwoPhaseCostedRed.compOneToTwo`), and structured numeric resource
contracts (`ResourceContract`, `TwoPhaseResourceContract`, `SimResourceContract`, and named
`*.MeetsContract` structures).

**Scope note (declared annotations, not machine running times):** All cost budgets (`stepBudget`,
`totalCostByKind`, `codecCost`, and `Comp.cost` / `Comp.costAt`) are declared syntactic annotations
in `CostedIR`, not machine running-time bounds. The adversary's own running time is not counted,
`uCost` (which may be `0` and is independent of `n` in `Fin (n + 1)`), `opSz`, and
`GameCodec.codecCost` are caller-declared annotations, and `GameCodec.classify`'s `ret` / `qVal` /
`decAns` are arbitrary Lean functions rather than `CostedIR` terms. Compilation and concrete
Word-RAM realization of `CostedIR` contracts are tracked under #2205.

## Main definitions

- `GameCodec.QueryAction`, `GameCodec`, `GameCodec.probComp`, `GameCodec.ofUnifPlus`,
  `GameCodec.isCoin`, `GameCodec.isKind`, `GameCodec.GameQueryFits`, `GameCodec.ValidHandlerCosts`,
  `GameCodec.ValidHandlerQueries`, `handlerImpl`.
- `CostedSim`, `CostedRed`, `CostedRed.liftLeft`, `CostedRed.liftCoinOnlyRight`,
  `CostedRed.precompose`, `CostedRed.precomposeSame`, `TwoPhaseCostedRed`,
  `TwoPhaseCostedRed.compOneToTwo`, `OneToTwoPhaseRed`.
- `ResourceContract`, `TwoPhaseResourceContract`, `SimResourceContract`.
- `CostedRed.IsStatic`, `TwoPhaseCostedRed.IsStatic`, `OneToTwoPhaseRed.IsStatic`,
  `CostedRed.MeetsContract`, `TwoPhaseCostedRed.MeetsContract`,
  `OneToTwoPhaseRed.MeetsContract`, `CostedSim.MeetsContract`.
-/

public section

open scoped BigOperators

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Source-Game Codecs and Stateful Handler Simulation -/

/-- Classification of an adversary query under a `GameCodec`: either a forwarded uniform coin draw
or a tagged game query with encoded argument and response decoder. -/
inductive GameCodec.QueryAction {B : Type} (S : SortInterp B) (Q R : Ty B)
    (κ : Type) (Ans : Type) where
  /-- Uniform coin draw `Fin (n + 1)` forwarded directly via `II.fwdU n`. -/
  | coin (n : ℕ) (ret : Fin (n + 1) → Ans)
  /-- Game query of oracle tag `k : κ` with encoded argument `qVal` and decoder `decAns`. -/
  | game (k : κ) (qVal : Q.denote S) (decAns : R.denote S → Ans)

/-- Connects an adversary's oracle specification `ASpec : OracleSpec α` to handler types `(Q, R)`
and game-query tag type `κ` via `GameCodec.QueryAction`. -/
structure GameCodec {B : Type} (S : SortInterp B) (Q R : Ty B)
    {α : Type} (ASpec : OracleSpec α) (κ : Type) where
  /-- Classifies each adversary query as either a forwarded uniform coin draw or a game query. -/
  classify : (q : α) → GameCodec.QueryAction S Q R κ (ASpec q)
  /-- Declared per-query encoding/decoding cost annotation. -/
  codecCost : ℕ

/-- Codec for coin-only adversaries (`ProbComp = OracleComp unifSpec`), with `κ = Empty`. -/
@[expose] def GameCodec.probComp {B : Type} (S : SortInterp B) :
    GameCodec S .unit .unit unifSpec Empty where
  classify n := .coin n id
  codecCost := 0

/-- Codec for standard `probOracleSpec G = unifSpec ⊕ₒ G` adversaries (`G : OracleSpec κ`). -/
@[expose] def GameCodec.ofUnifPlus {B : Type} (S : SortInterp B) (Q R : Ty B)
    {κ : Type} (G : OracleSpec κ)
    (qenc : (t : κ) → Q.denote S) (rdec : (t : κ) → R.denote S → G t)
    (codecCost : ℕ) : GameCodec S Q R (probOracleSpec G) κ where
  classify
    | .inl n => .coin n id
    | .inr t => .game t (qenc t) (rdec t)
  codecCost := codecCost

/-- Selects uniform coin-draw queries forwarded via `II.fwdU`. -/
@[expose, reducible] def GameCodec.isCoin {B : Type} {S : SortInterp B} {Q R : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S Q R ASpec κ) (q : α) : Prop :=
  (match C.classify q with
    | .coin _ _ => true
    | .game _ _ _ => false) = true

/-- Selects game queries belonging to oracle kind `i : Fin n` under `kind : κ → Fin n`. -/
@[expose, reducible] def GameCodec.isKind {B : Type} {S : SortInterp B} {Q R : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S Q R ASpec κ) {n : ℕ} (kind : κ → Fin n) (i : Fin n) (q : α) : Prop :=
  (match C.classify q with
    | .coin _ _ => false
    | .game k _ _ => decide (kind k = i)) = true

/-- Per-query width predicate: non-coin game queries have encoded arguments fitting at width `W`.
Pass to `OracleComp.QueriesSatisfy (C.GameQueryFits W)` to constrain all queries along every
execution branch. -/
@[expose] def GameCodec.GameQueryFits {B : Type} {S : SortInterp B} {Q R : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S Q R ASpec κ) (W : ℕ) (q : α) : Prop :=
  match C.classify q with
  | .coin _ _ => True
  | .game _ qVal _ => Q.Fits S W qVal

/-- Per-oracle-kind declared cost-annotation bound for a stateful handler `h`. -/
@[expose] def GameCodec.ValidHandlerCosts {B : Type} {S : SortInterp B} {O : OpSig B}
    {I : IfaceSig B} {qTy rTy σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) (OI : OpsInterp S O)
    (h : Comp O I [σ, qTy] (.prod rTy σ)) {n : ℕ} (kind : κ → Fin n) (hCost : Fin n → ℕ) : Prop :=
  ∀ (s : σ.denote S) (q : α) (k : κ) (qVal : qTy.denote S) (decAns : rTy.denote S → ASpec q),
    C.classify q = .game k qVal decAns →
    h.costAt OI (.cons s (.cons qVal .nil)) ≤ hCost (kind k)

/-- Per-oracle-kind target-query bound for a stateful handler `h`. -/
@[expose] def GameCodec.ValidHandlerQueries {B : Type} {S : SortInterp B} {O : OpSig B}
    {I : IfaceSig B} {qTy rTy σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) (OI : OpsInterp S O)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (h : Comp O I [σ, qTy] (.prod rTy σ))
    {n : ℕ} (kind : κ → Fin n) (hQ : Fin n → ℕ) : Prop :=
  ∀ (s : σ.denote S) (q : α) (k : κ) (qVal : qTy.denote S) (decAns : rTy.denote S → ASpec q),
    C.classify q = .game k qVal decAns →
    h.queriesAt OI w ws (.cons s (.cons qVal .nil)) ≤ hQ (kind k)

/-- Simulates an adversary's `ASpec` queries in `StateT (σ.denote S) (OracleComp T)` using `h`. -/
@[expose] def handlerImpl {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {Q R σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S Q R ASpec κ) (h : Comp O I [σ, Q] (.prod R σ)) :
    (q : α) → StateT (σ.denote S) (OracleComp T) (ASpec q) := fun q =>
  match C.classify q with
  | .coin n ret => StateT.lift (ret <$> II.fwdU n)
  | .game _ qVal decAns => StateT.mk fun s => do
      let p ← h.eval OI II (.cons s (.cons qVal .nil))
      return (decAns p.1, p.2)

/-! ## 2. Standalone Simulators and Reduction Combinators -/

/-- Purely syntactic standalone `CostedIR` simulator mapping input `inTy` to output `outTy`. -/
structure CostedSim {B : Type} (O : OpSig B) (I : IfaceSig B) (inTy outTy : Ty B) where
  /-- Syntactic simulator program in 1-variable context `[inTy]`. -/
  body : Comp O I [inTy] outTy

section CostedSimDefs

variable {B : Type} {O : OpSig B} {I : IfaceSig B} {inTy outTy : Ty B}

/-- Syntactic description size of a standalone simulator. -/
@[expose] def CostedSim.size (M : CostedSim O I inTy outTy)
    (opSz : O.Op → ℕ := fun _ => 1) : ℕ :=
  M.body.size opSz

/-- Declared static cost annotation of a standalone simulator. -/
@[expose] def CostedSim.cost (M : CostedSim O I inTy outTy) : ℕ :=
  M.body.cost

/-- Declared static weighted target-query annotation of a standalone simulator. -/
@[expose] def CostedSim.queries (M : CostedSim O I inTy outTy)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) : ℕ :=
  M.body.queries w ws

/-- Evaluates a standalone simulator on input `x` in `OracleComp T`. -/
@[expose] def CostedSim.eval (M : CostedSim O I inTy outTy)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (x : inTy.denote S) : OracleComp T (outTy.denote S) :=
  M.body.eval OI II (.cons x .nil)

end CostedSimDefs

/-- Purely syntactic single-phase black-box reduction over `(O : OpSig B)` and `(I : IfaceSig B)`,
fixed before any primitive instance, carrier interpretation, or adversary is quantified. -/
structure CostedRed {B : Type} (O : OpSig B) (I : IfaceSig B)
    (Q R rIn aIn aOut out : Ty B) where
  /-- Persistent reduction state type threaded across adversary oracle calls. -/
  σ : Ty B
  /-- Initialization stage mapping target input `rIn` to `(adversaryInput, initialState)`. -/
  init : Comp O I [rIn] (.prod aIn σ)
  /-- Oracle query handler mapping `(state, query)` to `(response, nextState)`. -/
  handle : Comp O I [σ, Q] (.prod R σ)
  /-- Finalization stage mapping `(finalState, adversaryOutput)` to target output `out`. -/
  finish : Comp O I [σ, aOut] out

section CostedRedDefs

variable {B : Type} {O : OpSig B} {I : IfaceSig B} {qTy rTy rIn aIn aOut out : Ty B}

/-- Syntactic description size of `R` (each component counted once). -/
@[expose] def CostedRed.size (R : CostedRed O I qTy rTy rIn aIn aOut out)
    (opSz : O.Op → ℕ := fun _ => 1) : ℕ :=
  R.init.size opSz + R.handle.size opSz + R.finish.size opSz

/-- Runs `R` once around single-phase adversary `A` on input `x` in `OracleComp T`. -/
@[expose] def CostedRed.run (R : CostedRed O I qTy rTy rIn aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (x : rIn.denote S) : OracleComp T (out.denote S) := do
  let (a, s) ← R.init.eval OI II (.cons x .nil)
  let (b, s') ← (OracleComp.interpret (handlerImpl OI II C R.handle) (A a)).run s
  R.finish.eval OI II (.cons s' (.cons b .nil))

/-- Per-oracle-kind handler declared cost-annotation certificate for `CostedRed`. -/
abbrev CostedRed.ValidKindCosts (R : CostedRed O I qTy rTy rIn aIn aOut out)
    {S : SortInterp B} (OI : OpsInterp S O)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {n : ℕ} (kind : κ → Fin n) (hCost : Fin n → ℕ) : Prop :=
  C.ValidHandlerCosts OI R.handle kind hCost

/-- Dot-product declared cost annotation parameterized by game-query vector `qKind : Fin n → ℕ`
and forwarded adversary coin-draw budget `qCoins : ℕ` (charging `qCoins * uCost`). -/
@[expose] def CostedRed.totalCostByKind (R : CostedRed O I qTy rTy rIn aIn aOut out)
    (uCost codecCost : ℕ) {n : ℕ} (hCost qKind : Fin n → ℕ) (qCoins : ℕ) : ℕ :=
  R.init.cost + qCoins * uCost + ∑ i : Fin n, qKind i * (hCost i + codecCost) + R.finish.cost

/-- Per-oracle-kind target-query certificate for `CostedRed`. -/
abbrev CostedRed.ValidKindQueries (R : CostedRed O I qTy rTy rIn aIn aOut out)
    {S : SortInterp B} (OI : OpsInterp S O)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {n : ℕ} (kind : κ → Fin n) (hQ : Fin n → ℕ) : Prop :=
  C.ValidHandlerQueries OI w ws R.handle kind hQ

/-- Dot-product target-query bound parameterized by query-budget vector `qKind : Fin n → ℕ`. -/
@[expose] def CostedRed.totalQueriesByKind (R : CostedRed O I qTy rTy rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {n : ℕ} (hQ qKind : Fin n → ℕ) : ℕ :=
  R.init.queries w ws + ∑ i : Fin n, qKind i * hQ i + R.finish.queries w ws

/-- Lifts a `CostedRed` over `(O₁, I)` into `(O₁.sumSame O₂, I.sumCoinOnlySame X₂)`. -/
@[expose] def CostedRed.liftLeft {O₁ O₂ : OpSig B} {I : IfaceSig B} {X₂ : SampSig B}
    (R : CostedRed O₁ I qTy rTy rIn aIn aOut out) :
    CostedRed (O₁.sumSame O₂) (I.sumCoinOnlySame X₂) qTy rTy rIn aIn aOut out where
  σ := R.σ
  init := R.init.liftLeft
  handle := R.handle.liftLeft
  finish := R.finish.liftLeft

/-- Lifts a coin-only `CostedRed` over `(O₂, coinOnly X₂)` into
`(O₁.sumSame O₂, I.sumCoinOnlySame X₂)`. -/
@[expose] def CostedRed.liftCoinOnlyRight {O₁ O₂ : OpSig B} {I : IfaceSig B} {X₂ : SampSig B}
    (R : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy rTy rIn aIn aOut out) :
    CostedRed (O₁.sumSame O₂) (I.sumCoinOnlySame X₂) qTy rTy rIn aIn aOut out where
  σ := R.σ
  init := R.init.liftCoinOnlyRight
  handle := R.handle.liftCoinOnlyRight
  finish := R.finish.liftCoinOnlyRight

/-- Syntactically precomposes an outer coin-only-distinguisher reduction `R_out` with an inner
oracle reduction `R_in` over a shared signature `(O, I)`, yielding a single `CostedRed`.

`R_out.handle` is omitted from the composed reduction: under `GameCodec.probComp`, `R_out` never
invokes its handler (`CostedRed.precompose_run_eq` gives the unfolded `R_out.init`/`R_in.run`/
`R_out.finish` sequence, and `CostedRed.precomposeSame_run_eq` equates this with `R_out.run` under
`GameCodec.probComp` when `R_in` is coin-only). -/
@[expose] def CostedRed.precompose {midIn midOut : Ty B}
    (R_out : CostedRed O I .unit .unit rIn midIn midOut out)
    (R_in : CostedRed O I qTy rTy midIn aIn aOut midOut) :
    CostedRed O I qTy rTy rIn aIn aOut out where
  σ := .prod R_out.σ R_in.σ
  init :=
    .bind R_out.init (
    .bind (.ret (.fst .v0)) (
    .bind (R_in.init.rename (Var.sub1 .zero)) (
    .ret (.pair (.fst .v0) (.pair (.snd .v2) (.snd .v0))))))
  handle :=
    .bind (.ret (.snd .v0)) (
    .bind (R_in.handle.rename (Var.sub2 .zero (.succ (.succ .zero)))) (
    .ret (.pair (.fst .v0) (.pair (.fst .v2) (.snd .v0)))))
  finish :=
    .bind (.ret (.snd .v0)) (
    .bind (.ret (.fst .v1)) (
    .bind (R_in.finish.rename (Var.sub2 (.succ .zero) (.succ (.succ (.succ .zero))))) (
    R_out.finish.rename (Var.sub2 (.succ .zero) .zero))))

/-- Same-sort precomposition combining `(O₁, I₁)` outer reduction `R_out` with `(O₂, coinOnly X₂)`
inner reduction `R_in` into `(O₁.sumSame O₂, I₁.sumCoinOnlySame X₂)`. -/
@[expose] def CostedRed.precomposeSame {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {midIn midOut : Ty B}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn midIn midOut out)
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy rTy midIn aIn aOut midOut) :
    CostedRed (O₁.sumSame O₂) (I₁.sumCoinOnlySame X₂) qTy rTy rIn aIn aOut out :=
  (R_out.liftLeft (O₂ := O₂) (X₂ := X₂)).precompose (R_in.liftCoinOnlyRight (O₁ := O₁) (I := I₁))

end CostedRedDefs

/-- Purely syntactic two-phase black-box reduction against a two-phase adversary `(A1, A2)` carrying
arbitrary opaque `AState : Type` (never inspected or cloned by the reduction). -/
structure TwoPhaseCostedRed {B : Type} (O : OpSig B) (I : IfaceSig B)
    (Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B) where
  /-- Persistent reduction state type threaded across both phases. -/
  σ : Ty B
  /-- Initialization stage producing `(phase1Input, state0)`. -/
  init : Comp O I [rIn] (.prod aIn1 σ)
  /-- Phase-1 oracle query handler. -/
  handlePre : Comp O I [σ, Q₁] (.prod R₁ σ)
  /-- Inter-phase transition mapping `(state1, phase1Output)` to `(phase2Input, state2)`. -/
  transition : Comp O I [σ, aOut1] (.prod aIn2 σ)
  /-- Phase-2 oracle query handler. -/
  handlePost : Comp O I [σ, Q₂] (.prod R₂ σ)
  /-- Finalization stage mapping `(state3, phase2Output)` to target output `out`. -/
  finish : Comp O I [σ, aOut2] out

section TwoPhaseDefs

variable {B : Type} {O : OpSig B} {I : IfaceSig B}
  {Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B}

/-- Syntactic description size of `TwoPhaseCostedRed` (all five components counted once). -/
@[expose] def TwoPhaseCostedRed.size
    (R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out)
    (opSz : O.Op → ℕ := fun _ => 1) : ℕ :=
  R.init.size opSz + R.handlePre.size opSz + R.transition.size opSz +
    R.handlePost.size opSz + R.finish.size opSz

/-- Executes `init → A1 (under handlePre) → transition → A2 st (under handlePost) → finish`,
threading `st : AState` opaquely without inspection or rewinding. -/
@[expose] def TwoPhaseCostedRed.run
    (R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α₁ : Type} {ASpec₁ : OracleSpec α₁} {κ₁ : Type} (C₁ : GameCodec S Q₁ R₁ ASpec₁ κ₁)
    {α₂ : Type} {ASpec₂ : OracleSpec α₂} {κ₂ : Type} (C₂ : GameCodec S Q₂ R₂ ASpec₂ κ₂)
    {AState : Type}
    (A1 : aIn1.denote S → OracleComp ASpec₁ (aOut1.denote S × AState))
    (A2 : AState → aIn2.denote S → OracleComp ASpec₂ (aOut2.denote S))
    (x : rIn.denote S) : OracleComp T (out.denote S) := do
  let (a1, s0) ← R.init.eval OI II (.cons x .nil)
  let ((o1, st), s1) ← (OracleComp.interpret (handlerImpl OI II C₁ R.handlePre) (A1 a1)).run s0
  let (a2, s2) ← R.transition.eval OI II (.cons s1 (.cons o1 .nil))
  let (o2, s3) ← (OracleComp.interpret (handlerImpl OI II C₂ R.handlePost) (A2 st a2)).run s2
  R.finish.eval OI II (.cons s3 (.cons o2 .nil))

/-- Per-kind declared total cost-annotation formula for `TwoPhaseCostedRed`. -/
@[expose] def TwoPhaseCostedRed.totalCostByKind
    (R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out)
    (uCost cCost₁ cCost₂ : ℕ) {n₁ n₂ : ℕ}
    (hCost₁ qKind₁ : Fin n₁ → ℕ) (hCost₂ qKind₂ : Fin n₂ → ℕ)
    (qCoins₁ qCoins₂ : ℕ) : ℕ :=
  R.init.cost + qCoins₁ * uCost +
    (∑ i : Fin n₁, qKind₁ i * (hCost₁ i + cCost₁)) +
    R.transition.cost + qCoins₂ * uCost +
    (∑ i : Fin n₂, qKind₂ i * (hCost₂ i + cCost₂)) + R.finish.cost

end TwoPhaseDefs

/-- Purely syntactic reduction mapping a single-phase adversary `A` into a two-phase target
adversary `(choose, distinguish)`, running `A` once in target phase 2 without rewinding. -/
structure OneToTwoPhaseRed {B : Type} (O : OpSig B) (I : IfaceSig B)
    (Q R chIn1 chOut1 chIn2 aIn aOut out : Ty B) where
  /-- Phase-1 saved state type passed to target phase 2. -/
  σ₁ : Ty B
  /-- Phase-2 simulation state type threaded across adversary oracle calls. -/
  σ₂ : Ty B
  /-- Target phase-1 stage (`choose`) mapping `chIn1` to `(chOut1, σ₁)`. -/
  choose : Comp O I [chIn1] (.prod chOut1 σ₁)
  /-- Target phase-2 setup stage mapping `(σ₁, chIn2)` to `(aIn, σ₂)`. -/
  setup : Comp O I [σ₁, chIn2] (.prod aIn σ₂)
  /-- Phase-2 oracle handler for the wrapped adversary. -/
  handle : Comp O I [σ₂, Q] (.prod R σ₂)
  /-- Finalization stage mapping `(σ₂, aOut)` to `out`. -/
  finish : Comp O I [σ₂, aOut] out

section OneToTwoDefs

variable {B : Type} {O : OpSig B} {I : IfaceSig B}
  {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}

/-- Syntactic description size of `OneToTwoPhaseRed`. -/
@[expose] def OneToTwoPhaseRed.size
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    (opSz : O.Op → ℕ := fun _ => 1) : ℕ :=
  R.choose.size opSz + R.setup.size opSz + R.handle.size opSz + R.finish.size opSz

/-- Dot-product declared cost annotation parameterized by `A`'s game-query vector and coin
budget. -/
@[expose] def OneToTwoPhaseRed.totalCostByKind
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    (uCost codecCost : ℕ) {n : ℕ} (hCost qKind : Fin n → ℕ) (qCoins : ℕ) : ℕ :=
  R.choose.cost + R.setup.cost + qCoins * uCost +
    (∑ i : Fin n, qKind i * (hCost i + codecCost)) + R.finish.cost

/-- Target phase-1 execution (`choose`): given `pk : chIn1`, outputs `(chOut1, σ₁)`. -/
@[expose] def OneToTwoPhaseRed.run1
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (pk : chIn1.denote S) : OracleComp T (chOut1.denote S × R.σ₁.denote S) :=
  R.choose.eval OI II (.cons pk .nil)

/-- Target phase-2 execution (`distinguish`): given `(st : σ₁, cStar)`, runs `setup`, simulates
`A` once under `handle`, and runs `finish`. -/
@[expose] def OneToTwoPhaseRed.run2
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (st : R.σ₁.denote S) (cStar : chIn2.denote S) : OracleComp T (out.denote S) := do
  let (a, s1) ← R.setup.eval OI II (.cons st (.cons cStar .nil))
  let (b, s2) ← (OracleComp.interpret (handlerImpl OI II C R.handle) (A a)).run s1
  R.finish.eval OI II (.cons s2 (.cons b .nil))

/-- Purely syntactic composition of a `TwoPhaseCostedRed` (`R₂`) with a `OneToTwoPhaseRed` (`R₁`)
into a single closed `CostedRed` (semantic equality in `TwoPhaseCostedRed.compOneToTwo_run_eq`).

`R₂.handlePre` and `R₂.handlePost` are omitted from the composed reduction because `R₁.run1` and
`R₁.run2` run directly in `OracleComp T` rather than invoking `R₂`'s query handlers. -/
@[expose] def TwoPhaseCostedRed.compOneToTwo {rIn out' : Ty B}
    (R₂ : TwoPhaseCostedRed O I .unit .unit .unit .unit rIn chIn1 chOut1 chIn2 out out')
    (R₁ : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out) :
    CostedRed O I qTy rTy rIn aIn aOut out' where
  σ := .prod R₂.σ R₁.σ₂
  init :=
    .bind R₂.init (
    .bind (.ret (.fst .v0)) (
    .bind (.ret (.snd .v1)) (
    .bind (R₁.choose.rename (Var.sub1 (.succ .zero))) (
    .bind (.ret (.fst .v0)) (
    .bind (.ret (.snd .v1)) (
    .bind (R₂.transition.rename (Var.sub2 (.succ (.succ (.succ .zero))) (.succ .zero))) (
    .bind (.ret (.fst .v0)) (
    .bind (.ret (.snd .v1)) (
    .bind (R₁.setup.rename (Var.sub2 (.succ (.succ (.succ .zero))) (.succ .zero))) (
    .ret (.pair (.fst .v0) (.pair .v1 (.snd .v0)))))))))))))
  handle :=
    .bind (.ret (.snd .v0)) (
    .bind (R₁.handle.rename (Var.sub2 .zero (.succ (.succ .zero)))) (
    .ret (.pair (.fst .v0) (.pair (.fst .v2) (.snd .v0)))))
  finish :=
    .bind (.ret (.snd .v0)) (
    .bind (.ret (.fst .v1)) (
    .bind (R₁.finish.rename (Var.sub2 (.succ .zero) (.succ (.succ (.succ .zero))))) (
    R₂.finish.rename (Var.sub2 (.succ .zero) .zero))))

end OneToTwoDefs

/-! ## 3. Resource Contracts and Structured `MeetsContract` Certificates -/

/-- Explicit numeric resource contract for a single-phase reduction (`n` source oracle kinds, `m`
target oracle kinds). -/
structure ResourceContract (n m : ℕ) where
  /-- Syntactic description size cap. -/
  descSizeCap : ℕ
  /-- Static declared cost-annotation budget as a function of `(qKind, qCoins)`. -/
  stepBudget : (Fin n → ℕ) → ℕ → ℕ
  /-- Target non-coin query budget per target oracle kind `j : Fin m` as a function of `qKind`. -/
  queryOutMap : Fin m → (Fin n → ℕ) → ℕ

/-- Derived output/state word-width cap `W + rc.stepBudget qKind qCoins`. -/
@[expose] def ResourceContract.widthCap {n m : ℕ} (rc : ResourceContract n m)
    (W : ℕ) (qKind : Fin n → ℕ) (qCoins : ℕ) : ℕ :=
  W + rc.stepBudget qKind qCoins

/-- Explicit numeric resource contract for a two-phase reduction. -/
structure TwoPhaseResourceContract (n₁ n₂ m : ℕ) where
  /-- Syntactic description size cap. -/
  descSizeCap : ℕ
  /-- Static declared cost-annotation budget across both phases. -/
  stepBudget : (Fin n₁ → ℕ) → (Fin n₂ → ℕ) → ℕ → ℕ → ℕ
  /-- Target non-coin query budget per target oracle kind `j : Fin m`. -/
  queryOutMap : Fin m → (Fin n₁ → ℕ) → (Fin n₂ → ℕ) → ℕ

/-- Derived output/state word-width cap across both phases. -/
@[expose] def TwoPhaseResourceContract.widthCap {n₁ n₂ m : ℕ}
    (rc : TwoPhaseResourceContract n₁ n₂ m) (W : ℕ)
    (qKind₁ : Fin n₁ → ℕ) (qKind₂ : Fin n₂ → ℕ) (qCoins₁ qCoins₂ : ℕ) : ℕ :=
  W + rc.stepBudget qKind₁ qKind₂ qCoins₁ qCoins₂

/-- Explicit numeric resource contract for a standalone `CostedSim` simulator. -/
structure SimResourceContract (m : ℕ) where
  /-- Syntactic description size cap. -/
  descSizeCap : ℕ
  /-- Declared static cost-annotation budget of the simulator body. -/
  stepBudget : ℕ
  /-- Target non-coin query budget per target oracle kind `j : Fin m`. -/
  queryOutMap : Fin m → ℕ

/-- Derived output word-width cap `W + rc.stepBudget` for a standalone simulator. -/
@[expose] def SimResourceContract.widthCap {m : ℕ} (rc : SimResourceContract m) (W : ℕ) : ℕ :=
  W + rc.stepBudget

/-- Staticness certificate for `CostedRed`: every component lies in `Comp.IsStatic`. -/
structure CostedRed.IsStatic {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy rIn aIn aOut out : Ty B} (R : CostedRed O I qTy rTy rIn aIn aOut out) : Prop where
  init : R.init.IsStatic
  handle : R.handle.IsStatic
  finish : R.finish.IsStatic

/-- Staticness certificate for `TwoPhaseCostedRed`. -/
structure TwoPhaseCostedRed.IsStatic {B : Type} {O : OpSig B} {I : IfaceSig B}
    {Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B}
    (R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out) : Prop where
  init : R.init.IsStatic
  handlePre : R.handlePre.IsStatic
  transition : R.transition.IsStatic
  handlePost : R.handlePost.IsStatic
  finish : R.finish.IsStatic

/-- Staticness certificate for `OneToTwoPhaseRed`. -/
structure OneToTwoPhaseRed.IsStatic {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out) : Prop where
  choose : R.choose.IsStatic
  setup : R.setup.IsStatic
  handle : R.handle.IsStatic
  finish : R.finish.IsStatic

/-- Structured contract certificate for a single-phase `CostedRed` under
`(OI, II, uCost, opSz, C, kind, tKind)`. -/
structure CostedRed.MeetsContract {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy rIn aIn aOut out : Ty B}
    (R : CostedRed O I qTy rTy rIn aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (uCost : ℕ) (opSz : O.Op → ℕ)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {n m : ℕ} (kind : κ → Fin n) (tKind : I.Tag → Fin m)
    (rc : ResourceContract n m) : Prop where
  isStatic : R.IsStatic
  size_le : R.size opSz ≤ rc.descSizeCap
  opsSizeHonest : OI.SizeHonest
  ifaceSizeHonest : II.SizeHonest
  stepBudget : ∃ hCost : Fin n → ℕ,
    R.ValidKindCosts OI C kind hCost ∧
    ∀ qKind qCoins,
      R.totalCostByKind uCost C.codecCost hCost qKind qCoins ≤ rc.stepBudget qKind qCoins
  queryBudget : ∀ j : Fin m, ∃ hQ : Fin n → ℕ,
    R.ValidKindQueries OI (fun g => if tKind g = j then 1 else 0) (fun _ => 0) C kind hQ ∧
    ∀ qKind,
      R.totalQueriesByKind (fun g => if tKind g = j then 1 else 0) (fun _ => 0) hQ qKind ≤
        rc.queryOutMap j qKind

/-- Structured contract certificate for a two-phase `TwoPhaseCostedRed`. -/
structure TwoPhaseCostedRed.MeetsContract {B : Type} {O : OpSig B} {I : IfaceSig B}
    {Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B}
    (R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (uCost : ℕ) (opSz : O.Op → ℕ)
    {α₁ : Type} {ASpec₁ : OracleSpec α₁} {κ₁ : Type} (C₁ : GameCodec S Q₁ R₁ ASpec₁ κ₁)
    {α₂ : Type} {ASpec₂ : OracleSpec α₂} {κ₂ : Type} (C₂ : GameCodec S Q₂ R₂ ASpec₂ κ₂)
    {n₁ n₂ m : ℕ} (kind₁ : κ₁ → Fin n₁) (kind₂ : κ₂ → Fin n₂) (tKind : I.Tag → Fin m)
    (rc : TwoPhaseResourceContract n₁ n₂ m) : Prop where
  isStatic : R.IsStatic
  size_le : R.size opSz ≤ rc.descSizeCap
  opsSizeHonest : OI.SizeHonest
  ifaceSizeHonest : II.SizeHonest
  stepBudget : ∃ (hCost₁ : Fin n₁ → ℕ) (hCost₂ : Fin n₂ → ℕ),
    C₁.ValidHandlerCosts OI R.handlePre kind₁ hCost₁ ∧
    C₂.ValidHandlerCosts OI R.handlePost kind₂ hCost₂ ∧
    ∀ qKind₁ qKind₂ qCoins₁ qCoins₂,
      R.totalCostByKind uCost C₁.codecCost C₂.codecCost hCost₁ qKind₁ hCost₂ qKind₂ qCoins₁ qCoins₂
        ≤ rc.stepBudget qKind₁ qKind₂ qCoins₁ qCoins₂
  queryBudget : ∀ j : Fin m, ∃ (hQ₁ : Fin n₁ → ℕ) (hQ₂ : Fin n₂ → ℕ),
    C₁.ValidHandlerQueries OI (fun g => if tKind g = j then 1 else 0) (fun _ => 0) R.handlePre
      kind₁ hQ₁ ∧
    C₂.ValidHandlerQueries OI (fun g => if tKind g = j then 1 else 0) (fun _ => 0) R.handlePost
      kind₂ hQ₂ ∧
    ∀ qKind₁ qKind₂,
      R.init.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) +
      (∑ i : Fin n₁, qKind₁ i * hQ₁ i) +
      R.transition.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) +
      (∑ i : Fin n₂, qKind₂ i * hQ₂ i) +
      R.finish.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) ≤
        rc.queryOutMap j qKind₁ qKind₂

/-- Structured contract certificate for a 1-phase-to-2-phase `OneToTwoPhaseRed`. -/
structure OneToTwoPhaseRed.MeetsContract {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}
    (R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (uCost : ℕ) (opSz : O.Op → ℕ)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {n m : ℕ} (kind : κ → Fin n) (tKind : I.Tag → Fin m)
    (rc : ResourceContract n m) : Prop where
  isStatic : R.IsStatic
  size_le : R.size opSz ≤ rc.descSizeCap
  opsSizeHonest : OI.SizeHonest
  ifaceSizeHonest : II.SizeHonest
  stepBudget : ∃ hCost : Fin n → ℕ,
    C.ValidHandlerCosts OI R.handle kind hCost ∧
    ∀ qKind qCoins,
      R.totalCostByKind uCost C.codecCost hCost qKind qCoins ≤ rc.stepBudget qKind qCoins
  queryBudget : ∀ j : Fin m, ∃ hQ : Fin n → ℕ,
    C.ValidHandlerQueries OI (fun g => if tKind g = j then 1 else 0) (fun _ => 0) R.handle
      kind hQ ∧
    ∀ qKind,
      R.choose.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) +
      R.setup.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) +
      (∑ i : Fin n, qKind i * hQ i) +
      R.finish.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) ≤
        rc.queryOutMap j qKind

/-- Structured contract certificate for a standalone `CostedSim` simulator. -/
structure CostedSim.MeetsContract {B : Type} {O : OpSig B} {I : IfaceSig B}
    {inTy outTy : Ty B} (M : CostedSim O I inTy outTy)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T) (opSz : O.Op → ℕ)
    {m : ℕ} (tKind : I.Tag → Fin m) (rc : SimResourceContract m) : Prop where
  isStatic : M.body.IsStatic
  size_le : M.size opSz ≤ rc.descSizeCap
  opsSizeHonest : OI.SizeHonest
  ifaceSizeHonest : II.SizeHonest
  stepBudget : M.cost ≤ rc.stepBudget
  queryBudget : ∀ j : Fin m,
    M.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) ≤ rc.queryOutMap j

end Cslib.Computability.CostedIR
