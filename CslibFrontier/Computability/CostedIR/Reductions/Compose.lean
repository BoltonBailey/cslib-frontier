/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Reductions.Basic
import CslibFrontier.Computability.CostedIR.Reductions.Soundness
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import Mathlib.Tactic.FinCases

/-!
# State-Abstraction Bridges and Reduction Composition Soundness

Provides semantic simulation bridges, semantic composition equalities for
`TwoPhaseCostedRed.compOneToTwo`, `CostedRed.precompose`, and `CostedRed.precomposeSame`, and
contract composition theorems for `CostedRed.precompose`, `CostedRed.liftLeft`,
`CostedRed.liftCoinOnlyRight`, and `CostedRed.precomposeSame`.

**Scope note:** Composition contracts bound declared `CostedIR` syntactic size, cost annotations,
and query budgets (not machine running times; Word-RAM realization is tracked under #2205).
`TwoPhaseCostedRed.compOneToTwo` has a semantic composition equality
(`TwoPhaseCostedRed.compOneToTwo_run_eq`); contract composition is provided for `precompose` and
`precomposeSame`. Unlike `ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant`
(which relates single-scalar query-bounded `ProbOracleComp` programs at the `PMF` level),
`interpret_run_abs_of_kindBound` tracks a per-kind vector budget `Fin n → ℕ`, targets exact
`OracleComp T` equality, and threads a deterministic state abstraction `abs : σ₁ → σ₂`.

## Main definitions

- `CostedRed.precomposeSizeOverhead`, `CostedRed.precomposeInitFinishOverhead`,
  `CostedRed.precomposeHandleOverhead`: exact syntactic glue overheads of `CostedRed.precompose`.

## Main results

- `interpret_run_abs_of_kindBound`, `CostedRed.run_eq_interpret_of_abs`,
  `CostedRed.run_eq_probComp_of_abs`.
- `TwoPhaseCostedRed.compOneToTwo_run_eq`, `CostedRed.precompose_run_eq`,
  `CostedRed.precomposeSame_run_eq`.
- `CostedRed.precompose_meetsContract`, `CostedRed.liftLeft_meetsContract`,
  `CostedRed.liftCoinOnlyRight_meetsContract`, `CostedRed.precomposeSame_meetsContract`.
-/

public section

open scoped BigOperators

namespace Cslib.Computability.CostedIR

open Cslib

section Bridges

variable {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
  {ι : Type} {T : OracleSpec ι}

/-- Simulating a vector-budgeted computation `oa : OracleComp ASpec β` commutes with state
abstraction `abs : σ₁ → σ₂` when `so₁` and `so₂` agree on every oracle query under a
per-oracle-kind remaining-budget invariant `Inv : (Fin n → ℕ) → σ₁ → Prop`. -/
theorem interpret_run_abs_of_kindBound
    {qTy rTy : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) {σ₁ σ₂ : Type}
    (so₁ : (q : α) → StateT σ₁ (OracleComp T) (ASpec q))
    (so₂ : (q : α) → StateT σ₂ (OracleComp T) (ASpec q))
    (abs : σ₁ → σ₂) {n : ℕ} (kind : κ → Fin n) (Inv : (Fin n → ℕ) → σ₁ → Prop)
    (hCoinStep : ∀ (qRem : Fin n → ℕ) (q : α) (m : ℕ) (ret : Fin (m + 1) → ASpec q) (s : σ₁),
      C.classify q = .coin m ret → Inv qRem s →
      (Prod.map id abs <$> (so₁ q).run s = (so₂ q).run (abs s)) ∧
      (∀ r ∈ ((so₁ q).run s).support, Inv qRem r.2))
    (hGameStep : ∀ (qRem : Fin n → ℕ) (q : α) (k : κ) (qVal : qTy.denote S)
      (decAns : rTy.denote S → ASpec q) (s : σ₁),
      C.classify q = .game k qVal decAns → 0 < qRem (kind k) → Inv qRem s →
      (Prod.map id abs <$> (so₁ q).run s = (so₂ q).run (abs s)) ∧
      (∀ r ∈ ((so₁ q).run s).support,
        Inv (Function.update qRem (kind k) (qRem (kind k) - 1)) r.2))
    {β γ : Type} (f₁ : β → σ₁ → OracleComp T γ) (f₂ : β → σ₂ → OracleComp T γ)
    (hFin : ∀ (qRem : Fin n → ℕ) (b : β) (s : σ₁), Inv qRem s → f₁ b s = f₂ b (abs s))
    {oa : OracleComp ASpec β} {qRem : Fin n → ℕ}
    (hb : ∀ i : Fin n, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      oa (qRem i))
    (s : σ₁) (hs : Inv qRem s) :
    ((OracleComp.interpret so₁ oa).run s >>= fun p => f₁ p.1 p.2) =
      ((OracleComp.interpret so₂ oa).run (abs s) >>= fun p => f₂ p.1 p.2) := by
  induction oa using OracleComp.induction generalizing qRem s with
  | pure a =>
      simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
      exact hFin qRem a s hs
  | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind] at hb ⊢
      rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, bind_assoc, bind_assoc]
      cases hcls : C.classify q with
      | coin m ret =>
          obtain ⟨hEq, hInv⟩ := hCoinStep qRem q m ret s hcls hs
          dsimp only [StateT.run] at hEq hInv
          rw [← hEq, map_eq_bind_pure_comp, bind_assoc]
          exact OracleComp.bind_congr_on_support fun r hr => by
            simp only [Function.comp_apply, pure_bind, Prod.map]
            exact ih r.1
              (fun i => (((OracleComp.IsCostBounded.liftBind_iff (cont := cont)).1 (hb i)).2
                r.1).mono (Nat.sub_le _ _))
              r.2 (hInv r hr)
      | game k qVal decAns =>
          obtain ⟨hpos, hNext⟩ := GameCodec.isCostBounded_game_byKind hcls hb
          obtain ⟨hEq, hInv⟩ := hGameStep qRem q k qVal decAns s hcls hpos hs
          dsimp only [StateT.run] at hEq hInv
          rw [← hEq, map_eq_bind_pure_comp, bind_assoc]
          exact OracleComp.bind_congr_on_support fun r hr => by
            simp only [Function.comp_apply, pure_bind, Prod.map]
            exact ih r.1 (hNext r.1) r.2 (hInv r hr)

/-- Reduction-level state-abstraction simulation bridge: equates `R.run OI II C A x` with running
an abstract stateful simulator `(initAbs, soAbs, finAbs)` on `x`. -/
theorem CostedRed.run_eq_interpret_of_abs {qTy rTy rIn aIn aOut out : Ty B}
    (R : CostedRed O I qTy rTy rIn aIn aOut out) (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {σAbs : Type} (abs : R.σ.denote S → σAbs)
    {n : ℕ} (kind : κ → Fin n) (Inv : (Fin n → ℕ) → R.σ.denote S → Prop)
    (initAbs : rIn.denote S → OracleComp T (aIn.denote S × σAbs))
    (soAbs : (q : α) → StateT σAbs (OracleComp T) (ASpec q))
    (finAbs : σAbs → aOut.denote S → OracleComp T (out.denote S))
    (qKind : Fin n → ℕ) (x : rIn.denote S)
    (hInit :
      (Prod.map id abs <$> R.init.eval OI II (.cons x .nil) = initAbs x) ∧
      (∀ p ∈ (R.init.eval OI II (.cons x .nil)).support, Inv qKind p.2))
    (hCoin : ∀ (qRem : Fin n → ℕ) (q : α) (m : ℕ) (ret : Fin (m + 1) → ASpec q) (s : R.σ.denote S),
      C.classify q = .coin m ret → Inv qRem s →
      Prod.map id abs <$> (handlerImpl OI II C R.handle q).run s = (soAbs q).run (abs s))
    (hGame : ∀ (qRem : Fin n → ℕ) (q : α) (k : κ) (qVal : qTy.denote S)
      (decAns : rTy.denote S → ASpec q) (s : R.σ.denote S),
      C.classify q = .game k qVal decAns → 0 < qRem (kind k) → Inv qRem s →
      (Prod.map id abs <$> (handlerImpl OI II C R.handle q).run s = (soAbs q).run (abs s)) ∧
      (∀ r ∈ ((handlerImpl OI II C R.handle q).run s).support,
        Inv (Function.update qRem (kind k) (qRem (kind k) - 1)) r.2))
    (hFin : ∀ (qRem : Fin n → ℕ) (b : aOut.denote S) (s : R.σ.denote S), Inv qRem s →
      R.finish.eval OI II (.cons s (.cons b .nil)) = finAbs (abs s) b)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i)) :
    R.run OI II C A x = (do
      let (a, s) ← initAbs x
      let (b, s') ← (OracleComp.interpret soAbs (A a)).run s
      finAbs s' b) := by
  unfold CostedRed.run
  obtain ⟨hInitEq, hInitInv⟩ := hInit
  rw [← hInitEq, map_eq_bind_pure_comp, bind_assoc]
  exact OracleComp.bind_congr_on_support fun p hp => by
    simp only [Function.comp_apply, pure_bind, Prod.map]
    refine interpret_run_abs_of_kindBound C (handlerImpl OI II C R.handle) soAbs abs kind Inv
      (fun qRem q m ret s hcls hs => ⟨hCoin qRem q m ret s hcls hs, fun r hr => ?_⟩)
      hGame (fun b s => R.finish.eval OI II (.cons s (.cons b .nil)))
      (fun b s => finAbs s b) hFin (hA p.1) p.2 (hInitInv p hp)
    simp only [handlerImpl, hcls, StateT.run_lift, OracleComp.support,
      OracleComp.mem_supportWith_bind_iff] at hr
    obtain ⟨_, _, hpure⟩ := hr
    obtain ⟨_, hr2⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpure)
    exact hr2 ▸ hs

private theorem run_interpret_handlerImpl_probComp (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {σ : Ty B} (h : Comp O I [σ, .unit] (.prod .unit σ))
    {β : Type} (oa : ProbComp β) (s : σ.denote S) :
    (OracleComp.interpret (handlerImpl OI II (GameCodec.probComp S) h) oa).run s =
      (·, s) <$> OracleComp.interpret II.fwdU oa := by
  have hfun : handlerImpl OI II (GameCodec.probComp S) h =
      fun n => StateT.lift (II.fwdU n) := by
    funext n
    simp only [handlerImpl, GameCodec.probComp, id_map]
  rw [hfun, OracleComp.run_interpret_lift]

/-- Reduction-level bridge for coin-only adversaries (`GameCodec.probComp S`) under a coin-only
reduction (`IfaceInterp.coinOnly SI`). -/
theorem CostedRed.run_eq_probComp_of_abs {X : SampSig B} {rIn aIn aOut out : Ty B}
    (R : CostedRed O (IfaceSig.coinOnly X) .unit .unit rIn aIn aOut out)
    (OI : OpsInterp S O) (SI : SampInterp S X)
    {σAbs : Type} (abs : R.σ.denote S → σAbs)
    (Inv : R.σ.denote S → Prop)
    (initAbs : rIn.denote S → ProbComp (aIn.denote S × σAbs))
    (finAbs : σAbs → aOut.denote S → ProbComp (out.denote S))
    (x : rIn.denote S)
    (hInit :
      (Prod.map id abs <$> R.init.eval OI (IfaceInterp.coinOnly SI) (.cons x .nil) = initAbs x) ∧
      (∀ p ∈ (R.init.eval OI (IfaceInterp.coinOnly SI) (.cons x .nil)).support, Inv p.2))
    (hFin : ∀ (b : aOut.denote S) (s : R.σ.denote S), Inv s →
      R.finish.eval OI (IfaceInterp.coinOnly SI) (.cons s (.cons b .nil)) = finAbs (abs s) b)
    (A : aIn.denote S → ProbComp (aOut.denote S)) :
    R.run OI (IfaceInterp.coinOnly SI) (GameCodec.probComp S) A x = (do
      let (a, s) ← initAbs x
      let b ← A a
      finAbs s b) := by
  unfold CostedRed.run
  obtain ⟨hInitEq, hInitInv⟩ := hInit
  rw [← hInitEq, map_eq_bind_pure_comp, bind_assoc]
  exact OracleComp.bind_congr_on_support fun p hp => by
    simp only [Function.comp_apply, pure_bind, Prod.map]
    rw [run_interpret_handlerImpl_probComp, IfaceInterp.coinOnly, IfaceInterp.ofCoinForwarder,
      ProbComp.interpret_unifFin, map_eq_bind_pure_comp, bind_assoc]
    exact congrArg (A p.1 >>= ·) (funext fun b => by
      simp only [Function.comp_apply, pure_bind]
      exact hFin b p.2 (hInitInv p hp))

private theorem handle_pair_thread {qTy rTy σOut σIn : Ty B}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (hIn : Comp O I [σIn, qTy] (.prod rTy σIn))
    (sOut : σOut.denote S) {β : Type} :
    ∀ (sIn : σIn.denote S) (oa : OracleComp ASpec β),
      (OracleComp.interpret (handlerImpl OI II C
        (.bind (.ret (.snd .v0))
          (.bind (hIn.rename (Var.sub2 .zero (.succ (.succ .zero))))
            (.ret (.pair (.fst .v0) (.pair (.fst .v2) (.snd .v0))))))) oa).run (sOut, sIn) =
      (fun p => (p.1, (sOut, p.2))) <$>
        (OracleComp.interpret (handlerImpl OI II C hIn) oa).run sIn := by
  set hWrap : Comp O I [.prod σOut σIn, qTy] (.prod rTy (.prod σOut σIn)) :=
    .bind (.ret (.snd .v0))
      (.bind (hIn.rename (Var.sub2 .zero (.succ (.succ .zero))))
        (.ret (.pair (.fst .v0) (.pair (.fst .v2) (.snd .v0)))))
  intro sIn oa
  induction oa using OracleComp.induction generalizing sIn with
  | pure b =>
      simp only [OracleComp.interpret_pure, StateT.run_pure, map_pure]
  | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query]
      cases hcls : C.classify q with
      | coin m ret =>
          simp only [handlerImpl, hcls, StateT.lift, map_eq_bind_pure_comp, bind_assoc,
            pure_bind, Function.comp_apply]
          exact congrArg (II.fwdU m >>= ·)
            (funext fun u => by simpa only [map_eq_bind_pure_comp] using ih (ret u) sIn)
      | game k qVal decAns =>
          simp only [hWrap, handlerImpl, hcls, StateT.mk, Comp.eval, Expr.eval, Expr.v0,
            Expr.v2, Env.get, pure_bind, bind_assoc]
          have hren :
              Comp.eval OI II
                  (hIn.rename
                    (Var.sub2 (Δ := [σIn, .prod σOut σIn, qTy]) .zero (.succ (.succ .zero))))
                  (.cons sIn (.cons ((sOut, sIn) : (Ty.prod σOut σIn).denote S)
                    (.cons qVal .nil))) =
                hIn.eval OI II (.cons sIn (.cons qVal .nil)) :=
            Comp.rename_eval OI II
              (Var.sub2 (Δ := [σIn, .prod σOut σIn, qTy]) .zero (.succ (.succ .zero))) hIn
              (ρ := .cons sIn (.cons qVal .nil))
              (ρ' := .cons sIn (.cons ((sOut, sIn) : (Ty.prod σOut σIn).denote S)
                (.cons qVal .nil)))
              fun | .zero => rfl | .succ .zero => rfl
          rw [hren, map_eq_bind_pure_comp, bind_assoc]
          exact congrArg (_ >>= ·) (funext fun p => by
            rw [← map_eq_bind_pure_comp]
            exact ih (decAns p.1) p.2)

/-- Semantic composition equality for `TwoPhaseCostedRed.compOneToTwo`, expressing the composed
execution in terms of `R₁.run1` and `R₁.run2`. -/
theorem TwoPhaseCostedRed.compOneToTwo_run_eq
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out rIn out' : Ty B}
    (R₂ : TwoPhaseCostedRed O I .unit .unit .unit .unit rIn chIn1 chOut1 chIn2 out out')
    (R₁ : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out)
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S)) (x : rIn.denote S) :
    (R₂.compOneToTwo R₁).run OI II C A x =
      (do
        let (pk, s2_0) ← R₂.init.eval OI II (.cons x .nil)
        let (mPair, s1_0) ← R₁.run1 OI II pk
        let (cStar, s2_1) ← R₂.transition.eval OI II (.cons s2_0 (.cons mPair .nil))
        let o ← R₁.run2 OI II C A s1_0 cStar
        R₂.finish.eval OI II (.cons s2_1 (.cons o .nil))) := by
  unfold CostedRed.run TwoPhaseCostedRed.compOneToTwo OneToTwoPhaseRed.run1 OneToTwoPhaseRed.run2
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pure_bind, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun p0 => ?_)
  rw [Comp.rename_eval OI II _ R₁.choose (ρ := .cons p0.1 .nil) fun | .zero => rfl]
  refine congrArg (_ >>= ·) (funext fun p1 => ?_)
  rw [Comp.rename_eval OI II _ R₂.transition (ρ := .cons p0.2 (.cons p1.1 .nil))
    fun | .zero => rfl | .succ .zero => rfl]
  refine congrArg (_ >>= ·) (funext fun p2 => ?_)
  rw [Comp.rename_eval OI II _ R₁.setup (ρ := .cons p1.2 (.cons p2.1 .nil))
    fun | .zero => rfl | .succ .zero => rfl]
  refine congrArg (_ >>= ·) (funext fun p3 => ?_)
  have hH := handle_pair_thread (σOut := R₂.σ) OI II C R₁.handle p2.2 p3.2 (A p3.1)
  dsimp only [Expr.v0, Expr.v2] at hH
  rw [hH, map_eq_bind_pure_comp, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun p4 => ?_)
  simp only [Function.comp_apply, pure_bind]
  rw [Comp.rename_eval OI II _ R₁.finish (ρ := .cons p4.2 (.cons p4.1 .nil))
    fun | .zero => rfl | .succ .zero => rfl]
  exact congrArg (_ >>= ·) (funext fun o =>
    Comp.rename_eval OI II _ R₂.finish (ρ := .cons p2.2 (.cons o .nil))
      fun | .zero => rfl | .succ .zero => rfl)

/-- Syntactic precomposition `R_out.precompose R_in` executes `R_out.init`, then `R_in.run`, then
`R_out.finish` sequentially with zero state leakage. -/
theorem CostedRed.precompose_run_eq {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    (R_out : CostedRed O I .unit .unit rIn midIn midOut out)
    (R_in : CostedRed O I qTy rTy midIn aIn aOut midOut)
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S)) (x : rIn.denote S) :
    (R_out.precompose R_in).run OI II C A x =
      (do
        let (m, sOut) ← R_out.init.eval OI II (.cons x .nil)
        let y ← R_in.run OI II C A m
        R_out.finish.eval OI II (.cons sOut (.cons y .nil))) := by
  unfold CostedRed.run CostedRed.precompose
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pure_bind, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun pOut => ?_)
  rw [Comp.rename_eval OI II _ R_in.init (ρ := .cons pOut.1 .nil) fun | .zero => rfl]
  refine congrArg (_ >>= ·) (funext fun pIn => ?_)
  have hH := handle_pair_thread (σOut := R_out.σ) OI II C R_in.handle pOut.2 pIn.2 (A pIn.1)
  dsimp only [Expr.v0, Expr.v2] at hH
  rw [hH, map_eq_bind_pure_comp, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun pFin => ?_)
  simp only [Function.comp_apply, pure_bind]
  rw [Comp.rename_eval OI II _ R_in.finish (ρ := .cons pFin.2 (.cons pFin.1 .nil))
    fun | .zero => rfl | .succ .zero => rfl]
  exact congrArg (_ >>= ·) (funext fun y =>
    Comp.rename_eval OI II _ R_out.finish (ρ := .cons pOut.2 (.cons y .nil))
      fun | .zero => rfl | .succ .zero => rfl)

/-- Same-sort precomposition `R_out.precomposeSame R_in` agrees identically with running `R_out`
under `GameCodec.probComp` around `fun m => R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A m`. -/
theorem CostedRed.precomposeSame_run_eq {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn midIn midOut out)
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy rTy midIn aIn aOut midOut)
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (II₁ : IfaceInterp S I₁ T) (SI₂ : SampInterp S X₂)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S)) (x : rIn.denote S) :
    (R_out.precomposeSame R_in).run (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂) C A x =
      R_out.run OI₁ II₁ (GameCodec.probComp S)
        (fun m => R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A m) x := by
  have hLiftIn : ∀ m,
      (R_in.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).run (OI₁.sumSame OI₂)
        (II₁.sumCoinOnlySame SI₂) C A m =
      OracleComp.interpret II₁.fwdU (R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A m) := by
    intro m
    unfold CostedRed.run CostedRed.liftCoinOnlyRight
    simp only [OracleComp.interpret_bind, Comp.liftCoinOnlyRight_eval, Comp.eval_ofCoinForwarder]
    refine congrArg (_ >>= ·) (funext fun p1 => ?_)
    let hom : IsMonadHom ProbComp (OracleComp T) (OracleComp.interpret II₁.fwdU) :=
      .mk' (OracleComp.interpret_pure II₁.fwdU) (OracleComp.interpret_bind II₁.fwdU)
    have hHand :
        (fun q s => OracleComp.interpret II₁.fwdU
          (handlerImpl OI₂ (IfaceInterp.coinOnly SI₂) C R_in.handle q s)) =
        handlerImpl (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂) C
          R_in.handle.liftCoinOnlyRight := by
      funext q s
      cases hcls : C.classify q with
      | coin n ret =>
          simp only [handlerImpl, hcls, StateT.lift,
            IfaceInterp.sumCoinOnlySame, IfaceInterp.coinOnly, IfaceInterp.ofCoinForwarder,
            map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind,
            OracleComp.interpret_bind, OracleComp.interpret_pure, ProbComp.unifFin,
            OracleComp.interpret_query]
      | game k qVal decAns =>
          simp only [handlerImpl, hcls, StateT.mk, Comp.liftCoinOnlyRight_eval,
            Comp.eval_ofCoinForwarder, OracleComp.interpret_bind, OracleComp.interpret_pure]
    rw [OracleComp.map_run_interpret hom
      (handlerImpl OI₂ (IfaceInterp.coinOnly SI₂) C R_in.handle) (A p1.1) p1.2, hHand]
  unfold CostedRed.precomposeSame
  rw [CostedRed.precompose_run_eq]
  simp only [CostedRed.liftLeft, Comp.liftLeft_eval, hLiftIn]
  unfold CostedRed.run
  refine congrArg (_ >>= ·) (funext fun ⟨a, s⟩ => ?_)
  dsimp only
  rw [run_interpret_handlerImpl_probComp, map_eq_bind_pure_comp, bind_assoc]
  rfl

/-- Exact syntactic description-size overhead added by `CostedRed.precompose`'s pair-threading
glue (`15` in `init` + `14` in `handle` + `9` in `finish`). -/
@[expose] def CostedRed.precomposeSizeOverhead : ℕ := 38

/-- Exact declared cost-annotation overhead added by `CostedRed.precompose`'s `init` (`15`) and
`finish` (`9`) glue. -/
@[expose] def CostedRed.precomposeInitFinishOverhead : ℕ := 24

/-- Exact per-query declared cost-annotation overhead added by `CostedRed.precompose`'s `handle`
pair-threading glue. -/
@[expose] def CostedRed.precomposeHandleOverhead : ℕ := 14

private theorem precompose_validKindCosts {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    {R_out : CostedRed O I .unit .unit rIn midIn midOut out}
    {R_in : CostedRed O I qTy rTy midIn aIn aOut midOut}
    {OI : OpsInterp S O} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    {C : GameCodec S qTy rTy ASpec κ} {n : ℕ} {kind : κ → Fin n} {hCI : Fin n → ℕ}
    (hVCI : R_in.ValidKindCosts OI C kind hCI) :
    (R_out.precompose R_in).ValidKindCosts OI C kind
      fun i => hCI i + CostedRed.precomposeHandleOverhead := by
  intro s q k qVal decAns hcls
  dsimp only [CostedRed.precompose] at s
  have hV := hVCI s.2 q k qVal decAns hcls
  have hren := Comp.rename_costAt OI (Var.sub2 .zero (.succ (.succ .zero))) R_in.handle
    (ρ := .cons s.2 (.cons qVal .nil)) (ρ' := .cons s.2 (.cons s (.cons qVal .nil)))
    fun | .zero => rfl | .succ .zero => rfl
  simp only [CostedRed.precompose, CostedRed.precomposeHandleOverhead, Comp.costAt, Comp.pureEval?,
    Expr.eval, Expr.costAt, Expr.v0, Expr.v2, Env.get, Comp.cost, Expr.cost]
  rw [hren]
  cases (R_in.handle.rename (Var.sub2 .zero (.succ (.succ .zero)))).pureEval? OI
      (.cons s.2 (.cons s (.cons qVal .nil))) <;>
    · dsimp only
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega

private theorem precompose_validKindQueries {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    {R_out : CostedRed O I .unit .unit rIn midIn midOut out}
    {R_in : CostedRed O I qTy rTy midIn aIn aOut midOut}
    {OI : OpsInterp S O} (w : I.Tag → ℕ) {α : Type} {ASpec : OracleSpec α} {κ : Type}
    {C : GameCodec S qTy rTy ASpec κ} {n : ℕ} {kind : κ → Fin n} {hQI : Fin n → ℕ}
    (hQIV : R_in.ValidKindQueries OI w (fun _ => 0) C kind hQI) :
    (R_out.precompose R_in).ValidKindQueries OI w (fun _ => 0) C kind hQI := by
  intro s q k qVal decAns hcls
  dsimp only [CostedRed.precompose] at s
  have hV := hQIV s.2 q k qVal decAns hcls
  have hren := Comp.rename_queriesAt OI w (fun _ => 0) (Var.sub2 .zero (.succ (.succ .zero)))
    R_in.handle (ρ := .cons s.2 (.cons qVal .nil)) (ρ' := .cons s.2 (.cons s (.cons qVal .nil)))
    fun | .zero => rfl | .succ .zero => rfl
  simp only [CostedRed.precompose, Comp.queriesAt, Comp.pureEval?, Expr.eval, Expr.v0, Env.get,
    Comp.queries]
  rw [hren]
  cases (R_in.handle.rename (Var.sub2 .zero (.succ (.succ .zero)))).pureEval? OI
      (.cons s.2 (.cons s (.cons qVal .nil))) <;>
    · dsimp only
      simp only [Nat.add_zero, Nat.zero_add]
      exact hV

/-- Contract composition for `CostedRed.precompose`: combines `MeetsContract` certificates of
`R_out` and `R_in` on shared `(O, I)`. -/
theorem CostedRed.precompose_meetsContract {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    {R_out : CostedRed O I .unit .unit rIn midIn midOut out}
    {R_in : CostedRed O I qTy rTy midIn aIn aOut midOut}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m}
    {rcOut : ResourceContract 0 m} {rcIn : ResourceContract n m} {rc : ResourceContract n m}
    (hOut : R_out.MeetsContract OI II uCost opSz (GameCodec.probComp S) Empty.elim tKind rcOut)
    (hIn : R_in.MeetsContract OI II uCost opSz C kind tKind rcIn)
    (hSize : rcOut.descSizeCap + rcIn.descSizeCap + CostedRed.precomposeSizeOverhead ≤
      rc.descSizeCap)
    (hStep : ∀ qKind qCoins,
      rcOut.stepBudget Fin.elim0 0 + rcIn.stepBudget qKind qCoins +
        CostedRed.precomposeInitFinishOverhead +
        ∑ i : Fin n, qKind i * CostedRed.precomposeHandleOverhead ≤ rc.stepBudget qKind qCoins)
    (hQuery : ∀ j qKind,
      rcOut.queryOutMap j Fin.elim0 + rcIn.queryOutMap j qKind ≤ rc.queryOutMap j qKind) :
    (R_out.precompose R_in).MeetsContract OI II uCost opSz C kind tKind rc where
  isStatic :=
    { init := ⟨hOut.isStatic.init, trivial, Comp.rename_isStatic _ _ hIn.isStatic.init,
        by simp [Comp.IsStatic, Expr.IsStatic, Expr.v0, Expr.v2]⟩
      handle := ⟨trivial, Comp.rename_isStatic _ _ hIn.isStatic.handle,
        by simp [Comp.IsStatic, Expr.IsStatic, Expr.v0, Expr.v2]⟩
      finish := ⟨trivial, trivial, Comp.rename_isStatic _ _ hIn.isStatic.finish,
        Comp.rename_isStatic _ _ hOut.isStatic.finish⟩ }
  size_le := by
    have hSz : (R_out.precompose R_in).size opSz ≤
        R_out.size opSz + R_in.size opSz + CostedRed.precomposeSizeOverhead := by
      simp only [CostedRed.precompose, CostedRed.size, CostedRed.precomposeSizeOverhead,
        Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Comp.rename_size]
      omega
    have := hOut.size_le
    have := hIn.size_le
    omega
  opsSizeHonest := hOut.opsSizeHonest
  ifaceSizeHonest := hOut.ifaceSizeHonest
  stepBudget := by
    obtain ⟨hCO, _, hBO⟩ := hOut.stepBudget
    obtain ⟨hCI, hVCI, hBI⟩ := hIn.stepBudget
    refine ⟨fun i => hCI i + CostedRed.precomposeHandleOverhead, precompose_validKindCosts hVCI,
      fun qKind qCoins => ?_⟩
    have h1 := hBO Fin.elim0 0
    have h2 := hBI qKind qCoins
    simp only [CostedRed.totalCostByKind, Finset.univ_eq_empty, Finset.sum_empty, zero_mul,
      add_zero] at h1
    simp only [CostedRed.totalCostByKind, CostedRed.precompose,
      CostedRed.precomposeHandleOverhead,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Comp.rename_cost] at h2 ⊢
    have hSum :
        ∑ i : Fin n, qKind i * (hCI i + 14 + C.codecCost) =
          (∑ i : Fin n, qKind i * (hCI i + C.codecCost)) + ∑ i : Fin n, qKind i * 14 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show hCI i + 14 + C.codecCost = (hCI i + C.codecCost) + 14 by omega, Nat.mul_add]
    have h3 := hStep qKind qCoins
    simp only [CostedRed.precomposeInitFinishOverhead, CostedRed.precomposeHandleOverhead] at h3
    omega
  queryBudget j := by
    obtain ⟨_, _, hQOB⟩ := hOut.queryBudget j
    obtain ⟨hQIj, hQIV, hQIB⟩ := hIn.queryBudget j
    refine ⟨hQIj, precompose_validKindQueries (fun g => if tKind g = j then 1 else 0) hQIV,
      fun qKind => ?_⟩
    have h1 := hQOB Fin.elim0
    have h2 := hQIB qKind
    have h3 := hQuery j qKind
    simp only [CostedRed.totalQueriesByKind, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at h1
    simp only [CostedRed.totalQueriesByKind, CostedRed.precompose, Comp.queries,
      Comp.rename_queries] at h2 ⊢
    omega

/-- Contract preservation under `CostedRed.liftLeft`. -/
theorem CostedRed.liftLeft_meetsContract {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {qTy rTy rIn aIn aOut out : Ty B} {R : CostedRed O₁ I₁ qTy rTy rIn aIn aOut out}
    {OI₁ : OpsInterp S O₁} {OI₂ : OpsInterp S O₂} {II₁ : IfaceInterp S I₁ T} {SI₂ : SampInterp S X₂}
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m} {rc : ResourceContract n m}
    (hR : R.MeetsContract OI₁ II₁ uCost opSz₁ C kind tKind rc)
    (hOI₂ : OI₂.SizeHonest) (hSI₂ : SI₂.SizeHonest) :
    (R.liftLeft (O₂ := O₂) (X₂ := X₂)).MeetsContract (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂)
      uCost (Sum.elim opSz₁ opSz₂) C kind tKind rc where
  isStatic :=
    { init := R.init.liftLeft_isStatic hR.isStatic.init
      handle := R.handle.liftLeft_isStatic hR.isStatic.handle
      finish := R.finish.liftLeft_isStatic hR.isStatic.finish }
  size_le :=
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (Comp.liftLeft_size (Sum.elim opSz₁ opSz₂) R.init)
        (Comp.liftLeft_size (Sum.elim opSz₁ opSz₂) R.handle))
      (Comp.liftLeft_size (Sum.elim opSz₁ opSz₂) R.finish)).trans_le hR.size_le
  opsSizeHonest := OpsInterp.sumSame_sizeHonest hR.opsSizeHonest hOI₂
  ifaceSizeHonest := IfaceInterp.sumCoinOnlySame_sizeHonest hR.ifaceSizeHonest hSI₂
  stepBudget := by
    obtain ⟨hC, hVC, hB⟩ := hR.stepBudget
    exact ⟨hC, fun s q k qVal d hcls => by
        simpa only [CostedRed.liftLeft, Comp.liftLeft_costAt] using hVC s q k qVal d hcls,
      fun qKind qCoins => by
        simpa only [CostedRed.liftLeft, CostedRed.totalCostByKind, Comp.liftLeft_cost] using
          hB qKind qCoins⟩
  queryBudget j := by
    obtain ⟨hQj, hVQj, hQBj⟩ := hR.queryBudget j
    refine ⟨hQj, fun s q k qVal d hcls => ?_, fun qKind => ?_⟩
    · dsimp only [CostedRed.liftLeft]
      rw [Comp.liftLeft_queriesAt]
      exact hVQj s q k qVal d hcls
    · dsimp only [CostedRed.liftLeft, CostedRed.totalQueriesByKind]
      rw [Comp.liftLeft_queries, Comp.liftLeft_queries]
      exact hQBj qKind

/-- Contract preservation under `CostedRed.liftCoinOnlyRight`, yielding zero queries to `I₁`. -/
theorem CostedRed.liftCoinOnlyRight_meetsContract {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} {qTy rTy rIn aIn aOut out : Ty B}
    {R : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy rTy rIn aIn aOut out}
    {OI₁ : OpsInterp S O₁} {OI₂ : OpsInterp S O₂} {II₁ : IfaceInterp S I₁ T} {SI₂ : SampInterp S X₂}
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m} {rc : ResourceContract n 0}
    (hR : R.MeetsContract OI₂ (IfaceInterp.coinOnly SI₂) uCost opSz₂ C kind Empty.elim rc)
    (hOI₁ : OI₁.SizeHonest) (hII₁ : II₁.SizeHonest) :
    (R.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).MeetsContract (OI₁.sumSame OI₂)
      (II₁.sumCoinOnlySame SI₂) uCost (Sum.elim opSz₁ opSz₂) C kind tKind
      ⟨rc.descSizeCap, rc.stepBudget, fun _ _ => 0⟩ where
  isStatic :=
    { init := R.init.liftCoinOnlyRight_isStatic hR.isStatic.init
      handle := R.handle.liftCoinOnlyRight_isStatic hR.isStatic.handle
      finish := R.finish.liftCoinOnlyRight_isStatic hR.isStatic.finish }
  size_le :=
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (Comp.liftCoinOnlyRight_size (Sum.elim opSz₁ opSz₂) R.init)
        (Comp.liftCoinOnlyRight_size (Sum.elim opSz₁ opSz₂) R.handle))
      (Comp.liftCoinOnlyRight_size (Sum.elim opSz₁ opSz₂) R.finish)).trans_le hR.size_le
  opsSizeHonest := OpsInterp.sumSame_sizeHonest hOI₁ hR.opsSizeHonest
  ifaceSizeHonest := IfaceInterp.sumCoinOnlySame_sizeHonest hII₁ hR.ifaceSizeHonest.1
  stepBudget := by
    obtain ⟨hC, hVC, hB⟩ := hR.stepBudget
    exact ⟨hC, fun s q k qVal d hcls => by
        simpa only [CostedRed.liftCoinOnlyRight, Comp.liftCoinOnlyRight_costAt] using
          hVC s q k qVal d hcls,
      fun qKind qCoins => by
        simpa only [CostedRed.liftCoinOnlyRight, CostedRed.totalCostByKind,
          Comp.liftCoinOnlyRight_cost] using hB qKind qCoins⟩
  queryBudget j := ⟨fun _ => 0, fun s q k qVal d _ => by
    dsimp only [CostedRed.liftCoinOnlyRight]
    rw [Comp.liftCoinOnlyRight_queriesAt]
    exact (R.handle.queriesAt_le_queries OI₂ Empty.elim (fun _ => 0) _).trans
      R.handle.queries_coinOnly_zero.le,
    fun qKind => by
      dsimp only [CostedRed.liftCoinOnlyRight, CostedRed.totalQueriesByKind]
      change _ + _ + _ ≤ 0 + 0 + 0
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · exact ((Comp.liftCoinOnlyRight_queries _ (fun _ => 0) R.init).trans
          R.init.queries_coinOnly_zero).le
      · simp only [mul_zero, Finset.sum_const_zero, le_refl]
      · exact ((Comp.liftCoinOnlyRight_queries _ (fun _ => 0) R.finish).trans
          R.finish.queries_coinOnly_zero).le⟩

/-- Contract composition for same-sort `CostedRed.precomposeSame`. -/
theorem CostedRed.precomposeSame_meetsContract {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {qTy rTy rIn midIn aIn aOut midOut out : Ty B}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn midIn midOut out}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy rTy midIn aIn aOut midOut}
    {OI₁ : OpsInterp S O₁} {OI₂ : OpsInterp S O₂}
    {II₁ : IfaceInterp S I₁ T} {SI₂ : SampInterp S X₂}
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m}
    {rcOut : ResourceContract 0 m} {rcIn : ResourceContract n 0} {rc : ResourceContract n m}
    (hOut : R_out.MeetsContract OI₁ II₁ uCost opSz₁ (GameCodec.probComp S) Empty.elim tKind rcOut)
    (hIn : R_in.MeetsContract OI₂ (IfaceInterp.coinOnly SI₂) uCost opSz₂ C kind Empty.elim rcIn)
    (hSize : rcOut.descSizeCap + rcIn.descSizeCap + CostedRed.precomposeSizeOverhead ≤
      rc.descSizeCap)
    (hStep : ∀ qKind qCoins,
      rcOut.stepBudget Fin.elim0 0 + rcIn.stepBudget qKind qCoins +
        CostedRed.precomposeInitFinishOverhead +
        ∑ i : Fin n, qKind i * CostedRed.precomposeHandleOverhead ≤ rc.stepBudget qKind qCoins)
    (hQuery : ∀ j qKind, rcOut.queryOutMap j Fin.elim0 ≤ rc.queryOutMap j qKind) :
    (R_out.precomposeSame R_in).MeetsContract (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂) uCost
      (Sum.elim opSz₁ opSz₂) C kind tKind rc :=
  CostedRed.precompose_meetsContract
    (CostedRed.liftLeft_meetsContract hOut hIn.opsSizeHonest hIn.ifaceSizeHonest.1)
    (CostedRed.liftCoinOnlyRight_meetsContract hIn hOut.opsSizeHonest hOut.ifaceSizeHonest)
    hSize hStep (fun j qKind => by simpa only [add_zero] using hQuery j qKind)

end Bridges

/-! ## Concrete Non-Vacuity Witnesses -/

section Witnesses

private abbrev witnessOp : OpSig Empty where
  Op := Empty
  dom := Empty.elim
  cod := Empty.elim
  cost := Empty.elim
  widthDelta := Empty.elim
  widthDelta_le_cost := fun o => o.elim

private abbrev witnessSort : SortInterp Empty := ⟨Empty.elim, fun b => b.elim, fun b => b.elim⟩

private abbrev witnessIface : IfaceSig Empty where
  Tag := Unit
  dom _ := .nat
  cod _ := .bool
  qCost _ := 1
  qWidthDelta _ := 1
  qWidthDelta_le_qCost _ := le_rfl
  smp := SampSig.empty Empty

private abbrev witnessCodec :
    GameCodec witnessSort .nat .bool (probOracleSpec fun _ : ℕ => Bool) ℕ :=
  GameCodec.ofUnifPlus witnessSort .nat .bool (fun _ : ℕ => Bool) id (fun _ r => r) 1

private abbrev witnessRIn : CostedRed witnessOp witnessIface .nat .bool .nat .nat .nat .nat where
  σ := .nat
  init := .ret (.pair .v0 (.nat 0))
  handle := .bind (.query () .v1) (.ret (.pair .v0 (.add .v1 (.nat 1))))
  finish := .ret (.add .v0 .v1)

private abbrev witnessRcIn : ResourceContract 1 1 :=
  ⟨32, fun qK qC => 16 + qC + qK 0 * 16, fun _ qK => qK 0⟩

private theorem witnessRIn_meetsContract {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp witnessSort witnessOp) (II : IfaceInterp witnessSort witnessIface T)
    (hII : II.SizeHonest) :
    witnessRIn.MeetsContract OI II 1 (fun _ => 1) witnessCodec (fun _ => 0)
      (fun _ => 0) witnessRcIn where
  isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  size_le := by decide
  opsSizeHonest := fun o => o.elim
  ifaceSizeHonest := hII
  stepBudget := ⟨fun _ => 12,
    fun _ _ _ _ _ _ => by
      simp only [witnessRIn, witnessIface, Comp.costAt, Comp.pureEval?, Comp.cost, Expr.costAt,
        Expr.cost, Expr.v0, Expr.v1, show RAM.bitLength 1 = 1 by decide]
      decide,
    fun qK qC => by
      simp only [witnessRIn, witnessCodec, witnessIface, CostedRed.totalCostByKind,
        GameCodec.ofUnifPlus, Fin.sum_univ_one, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        show RAM.bitLength 0 = 1 by decide]
      omega⟩
  queryBudget j := ⟨fun _ => 1,
    fun _ _ _ _ _ _ => by
      fin_cases j
      simp only [Comp.queriesAt, Comp.pureEval?, Comp.queries]
      decide,
    fun qK => by
      fin_cases j
      simp only [CostedRed.totalQueriesByKind, Fin.sum_univ_one, Comp.queries]
      omega⟩

/-- Non-degenerate witness with `n = 1` source oracle kind, `m = 1` target oracle tag, and a `.nat`
counter state updated on each query: exercises `precompose_meetsContract`, `queryBound`, and
`widthBound` on an input-echoing adversary. -/
private example :
    let OI : OpsInterp witnessSort witnessOp := ⟨fun o => o.elim⟩
    let II : IfaceInterp witnessSort witnessIface (probOracleSpec fun _ : ℕ => Bool) :=
      { fwdU := fun n => OracleComp.liftLeft (ProbComp.unifFin n)
        enc := fun _ x => .inr x
        dec := fun _ _ r => r
        smp := ⟨fun s => s.elim⟩ }
    let R_out : CostedRed witnessOp witnessIface .unit .unit .nat .nat .nat .nat :=
      { σ := .nat
        init := .ret (.pair .v0 .v0)
        handle := .ret (.pair .unit .v0)
        finish := .ret (.add .v0 .v1) }
    let rcComp : ResourceContract 1 1 := ⟨128, fun qK qC => 64 + qC + qK 0 * 32, fun _ qK => qK 0⟩
    let A : ℕ → ProbOracleComp (fun _ : ℕ => Bool) ℕ := fun a => do
      let _ ← ProbOracleComp.query (spec := fun _ : ℕ => Bool) a
      return a
    (R_out.precompose witnessRIn).MeetsContract OI II 1 (fun _ => 1) witnessCodec
      (fun _ => 0) (fun _ => 0) rcComp ∧
    OracleComp.IsCostBounded (fun q => if q.isRight = true then 1 else 0)
      (witnessRIn.run OI II witnessCodec A 3) 1 ∧
    (∀ y ∈ (witnessRIn.run OI II witnessCodec A 3).support,
      Ty.nat.Fits witnessSort (witnessRcIn.widthCap 4 (fun _ => 1) 0) y) := by
  intro OI II R_out rcComp A
  let rcOut : ResourceContract 0 1 := ⟨32, fun _ qC => 16 + qC, fun _ _ => 0⟩
  have hII : II.SizeHonest := ⟨fun s => s.elim, fun _ _ _ _ _ => trivial⟩
  have hMIn := witnessRIn_meetsContract OI II hII
  have hMOut : R_out.MeetsContract OI II 1 (fun _ => 1)
      (GameCodec.probComp witnessSort) Empty.elim (fun _ => 0) rcOut :=
    { isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      size_le := by decide
      opsSizeHonest := fun o => o.elim
      ifaceSizeHonest := hII
      stepBudget := ⟨Fin.elim0, fun _ _ k _ _ _ => k.elim, fun _ qC => by
        simp only [R_out, rcOut, CostedRed.totalCostByKind, GameCodec.probComp,
          Finset.univ_eq_empty, Finset.sum_empty, Comp.cost, Expr.cost, Expr.v0, Expr.v1]
        omega⟩
      queryBudget j := ⟨Fin.elim0, fun _ _ k _ _ _ => k.elim, fun _ => by
        simp only [R_out, rcOut, CostedRed.totalQueriesByKind, Finset.univ_eq_empty,
          Finset.sum_empty, Comp.queries]
        omega⟩ }
  have hComp := CostedRed.precompose_meetsContract hMOut hMIn (rc := rcComp) (by decide)
    (fun qK qC => by
      simp only [rcOut, rcComp, CostedRed.precomposeInitFinishOverhead,
        CostedRed.precomposeHandleOverhead, Fin.sum_univ_one]
      omega)
    (fun _ _ => by simp only [rcOut, rcComp, zero_add, le_refl])
  have hAq : ∀ (a : ℕ) (i : Fin 1),
      OracleComp.IsCostBounded (fun q => if witnessCodec.isKind (fun _ => 0) i q then 1 else 0)
        (A a) 1 := fun a i => by
    fin_cases i
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec (fun _ : ℕ => Bool))
      (cost := fun q => if witnessCodec.isKind (fun _ => 0) 0 q then 1 else 0)
      (.inr a)).bind_pure).mono
      (by simp [GameCodec.isKind, witnessCodec, GameCodec.ofUnifPlus])
  refine ⟨hComp,
    hMIn.queryBound 0 (fun q => q.isRight = true) (fun () _ _ => rfl)
      (fun n => OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero
        (cost := fun q : ℕ ⊕ ℕ => if q.isRight = true then 1 else 0)
        (fun _ => rfl) (ProbComp.unifFin n)) (fun _ => 1) A hAq 3,
    fun y hy => hMIn.widthBound 4 (fun _ => 1) 0 A hAq
      (fun a ha => OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query (by simpa [GameCodec.GameQueryFits, witnessCodec,
          GameCodec.ofUnifPlus] using ha)) fun _ => OracleComp.QueriesSatisfy.pure _)
      (fun a ha b hb => by
        obtain ⟨_, _, hpure⟩ := OracleComp.mem_supportWith_bind_iff.1 hb
        exact OracleComp.eq_of_mem_supportWith_pure hpure ▸ ha)
      3 (by unfold Ty.Fits; decide) hy⟩

/-- Non-degenerate witness for `CostedSim.MeetsContract` with `m = 1` target oracle tag. -/
private example :
    let OI : OpsInterp witnessSort witnessOp := ⟨fun o => o.elim⟩
    let II : IfaceInterp witnessSort witnessIface (probOracleSpec fun _ : ℕ => Bool) :=
      { fwdU := fun n => OracleComp.liftLeft (ProbComp.unifFin n)
        enc := fun _ x => .inr x
        dec := fun _ _ r => r
        smp := ⟨fun s => s.elim⟩ }
    let M : CostedSim witnessOp witnessIface .nat .bool := ⟨.query () .v0⟩
    let rcSim : SimResourceContract 1 := ⟨16, 16, fun _ => 1⟩
    M.MeetsContract OI II (fun _ => 1) (fun _ => 0) rcSim :=
  { isStatic := trivial
    size_le := by decide
    opsSizeHonest := fun o => o.elim
    ifaceSizeHonest := ⟨fun s => s.elim, fun _ _ _ _ _ => trivial⟩
    stepBudget := by decide
    queryBudget j := by fin_cases j; decide }

/-- Non-degenerate witness for `TwoPhaseCostedRed.MeetsContract` with `n₁ = n₂ = m = 1`. -/
private example :
    let OI : OpsInterp witnessSort witnessOp := ⟨fun o => o.elim⟩
    let II : IfaceInterp witnessSort witnessIface (probOracleSpec fun _ : ℕ => Bool) :=
      { fwdU := fun n => OracleComp.liftLeft (ProbComp.unifFin n)
        enc := fun _ x => .inr x
        dec := fun _ _ r => r
        smp := ⟨fun s => s.elim⟩ }
    let R2 : TwoPhaseCostedRed witnessOp witnessIface .nat .bool .nat .bool
        .nat .nat .nat .nat .nat .nat :=
      { σ := .nat
        init := .ret (.pair .v0 (.nat 0))
        handlePre := .bind (.query () .v1) (.ret (.pair .v0 .v1))
        transition := .ret (.pair .v1 .v0)
        handlePost := .bind (.query () .v1) (.ret (.pair .v0 .v1))
        finish := .ret .v1 }
    let rc2 : TwoPhaseResourceContract 1 1 1 :=
      ⟨64, fun q1 q2 c1 c2 => 32 + c1 + c2 + q1 0 * 16 + q2 0 * 16, fun _ q1 q2 => q1 0 + q2 0⟩
    R2.MeetsContract OI II 1 (fun _ => 1) witnessCodec witnessCodec
      (fun _ => 0) (fun _ => 0) (fun _ => 0) rc2 := by
  intro OI II R2 rc2
  exact
    { isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩,
        ⟨trivial, trivial, trivial⟩, trivial⟩
      size_le := by decide
      opsSizeHonest := fun o => o.elim
      ifaceSizeHonest := ⟨fun s => s.elim, fun _ _ _ _ _ => trivial⟩
      stepBudget := ⟨fun _ => 12, fun _ => 12,
        fun _ _ _ _ _ _ => by
          simp only [R2, witnessIface, Comp.costAt, Comp.pureEval?, Comp.cost, Expr.costAt,
            Expr.cost, Expr.v0, Expr.v1]
          decide,
        fun _ _ _ _ _ _ => by
          simp only [R2, witnessIface, Comp.costAt, Comp.pureEval?, Comp.cost, Expr.costAt,
            Expr.cost, Expr.v0, Expr.v1]
          decide,
        fun q1 q2 c1 c2 => by
          simp only [R2, witnessCodec, witnessIface, rc2, TwoPhaseCostedRed.totalCostByKind,
            GameCodec.ofUnifPlus, Fin.sum_univ_one, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
            show RAM.bitLength 0 = 1 by decide]
          omega⟩
      queryBudget j := ⟨fun _ => 1, fun _ => 1,
        fun _ _ _ _ _ _ => by
          fin_cases j
          simp only [R2, Comp.queriesAt, Comp.pureEval?, Comp.queries]
          decide,
        fun _ _ _ _ _ _ => by
          fin_cases j
          simp only [R2, Comp.queriesAt, Comp.pureEval?, Comp.queries]
          decide,
        fun q1 q2 => by
          fin_cases j
          simp only [R2, rc2, Fin.sum_univ_one, Comp.queries]
          omega⟩ }

/-- Non-degenerate witness for `OneToTwoPhaseRed.MeetsContract` with `n = m = 1`. -/
private example :
    let OI : OpsInterp witnessSort witnessOp := ⟨fun o => o.elim⟩
    let II : IfaceInterp witnessSort witnessIface (probOracleSpec fun _ : ℕ => Bool) :=
      { fwdU := fun n => OracleComp.liftLeft (ProbComp.unifFin n)
        enc := fun _ x => .inr x
        dec := fun _ _ r => r
        smp := ⟨fun s => s.elim⟩ }
    let R12 : OneToTwoPhaseRed witnessOp witnessIface .nat .bool .nat .nat .nat .nat .nat .nat :=
      { σ₁ := .nat
        σ₂ := .nat
        choose := .ret (.pair .v0 .v0)
        setup := .ret (.pair .v1 .v0)
        handle := .bind (.query () .v1) (.ret (.pair .v0 .v1))
        finish := .ret .v1 }
    let rc12 : ResourceContract 1 1 := ⟨64, fun q c => 32 + c + q 0 * 16, fun _ q => q 0⟩
    R12.MeetsContract OI II 1 (fun _ => 1) witnessCodec (fun _ => 0) (fun _ => 0)
      rc12 := by
  intro OI II R12 rc12
  exact
    { isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩
      size_le := by decide
      opsSizeHonest := fun o => o.elim
      ifaceSizeHonest := ⟨fun s => s.elim, fun _ _ _ _ _ => trivial⟩
      stepBudget := ⟨fun _ => 12,
        fun _ _ _ _ _ _ => by
          simp only [R12, witnessIface, Comp.costAt, Comp.pureEval?, Comp.cost, Expr.costAt,
            Expr.cost, Expr.v0, Expr.v1]
          decide,
        fun q c => by
          simp only [R12, witnessCodec, witnessIface, rc12, OneToTwoPhaseRed.totalCostByKind,
            GameCodec.ofUnifPlus, Fin.sum_univ_one, Comp.cost, Expr.cost, Expr.v0, Expr.v1]
          omega⟩
      queryBudget j := ⟨fun _ => 1,
        fun _ _ _ _ _ _ => by
          fin_cases j
          simp only [R12, Comp.queriesAt, Comp.pureEval?, Comp.queries]
          decide,
        fun q => by
          fin_cases j
          simp only [R12, rc12, Fin.sum_univ_one, Comp.queries]
          omega⟩ }

end Witnesses

end Cslib.Computability.CostedIR
