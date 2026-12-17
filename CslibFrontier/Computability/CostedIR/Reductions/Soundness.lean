/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Reductions.Basic
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Demand
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Target-Query and Word-Width Soundness for CostedIR Resource Contracts

Proves per-kind target-query soundness, predicate-query soundness, and word-width soundness for
`CostedSim`, `CostedRed`, `TwoPhaseCostedRed`, and `OneToTwoPhaseRed` directly from their
structured `MeetsContract` certificates.

**Scope note (declared annotations, not machine running times):** Word-width bounds track
`Ty.Fits` growth by declared `CostedIR` cost annotations (`Comp.costAt` / `stepBudget`); no
machine running-time theorem is proved here (Word-RAM realization is tracked under #2205).

## Main results

- `GameCodec.isCostBounded_game_byKind`.
- `CostedSim.MeetsContract.queryBound`, `CostedSim.predQueryBound`,
  `CostedSim.MeetsContract.widthBound`.
- `CostedRed.queryBound_run_byKind`, `CostedRed.MeetsContract.queryBound`,
  `CostedRed.predQueryBound_run_byKind`, `CostedRed.MeetsContract.widthBound`,
  `CostedRed.MeetsContract.initWidthBound`.
- `TwoPhaseCostedRed.MeetsContract.queryBound`, `TwoPhaseCostedRed.MeetsContract.widthBound`.
- `OneToTwoPhaseRed.MeetsContract.queryBound`,
  `OneToTwoPhaseRed.MeetsContract.widthBound_run1`,
  `OneToTwoPhaseRed.MeetsContract.widthBound_run2`.
-/

public section

open scoped BigOperators

namespace Cslib.Computability.CostedIR

open Cslib

section Soundness

variable {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
  {ι : Type} {T : OracleSpec ι}

private theorem indicator_isCoin_coin {qTy rTy : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {q : α} {m : ℕ} {ret : Fin (m + 1) → ASpec q} (hq : C.classify q = .coin m ret) :
    (if C.isCoin q then 1 else 0) = 1 := by
  simp [GameCodec.isCoin, hq]

private theorem indicator_isKind_game_self {qTy rTy : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n : ℕ} {kind : κ → Fin n} {q : α} {k : κ} {qVal : qTy.denote S}
    {decAns : rTy.denote S → ASpec q} (hq : C.classify q = .game k qVal decAns) :
    (if C.isKind kind (kind k) q then 1 else 0) = 1 := by
  simp [GameCodec.isKind, hq]

private theorem indicator_isKind_game_ne {qTy rTy : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n : ℕ} {kind : κ → Fin n} {i : Fin n} {q : α} {k : κ} {qVal : qTy.denote S}
    {decAns : rTy.denote S → ASpec q} (hq : C.classify q = .game k qVal decAns)
    (hne : kind k ≠ i) :
    (if C.isKind kind i q then 1 else 0) = 0 := by
  simp [GameCodec.isKind, hq, hne]

private theorem one_le_indicator_of_eq {II : IfaceInterp S I T} {m : ℕ} {tKind : I.Tag → Fin m}
    {j : Fin m} {P : ι → Prop} (hw : ∀ g x, P (II.enc g x) → tKind g = j) :
    ∀ g x, P (II.enc g x) → 1 ≤ (if tKind g = j then 1 else 0) :=
  fun g x hP => by simp [hw g x hP]

private theorem hSamp_of_fwdU_zero (II : IfaceInterp S I T) (P : ι → Prop) [DecidablePred P]
    (ws : I.smp.Samp → ℕ)
    (hU : ∀ n, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU n) 0) :
    ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s) :=
  fun s x => ((OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl)
    (II.smp.samp s x)).interpret hU).mono (Nat.zero_le _)

/-- Stepping across a game query of tag `k` decrements only kind `kind k`'s budget. -/
theorem GameCodec.isCostBounded_game_byKind {qTy rTy : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {β : Type} {n : ℕ} {kind : κ → Fin n} {qKind : Fin n → ℕ} {q : α}
    {mx : ASpec q → OracleComp ASpec β}
    {k : κ} {qVal : qTy.denote S} {decAns : rTy.denote S → ASpec q}
    (hq : C.classify q = .game k qVal decAns)
    (h : ∀ i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (OracleComp.query q >>= mx) (qKind i)) :
    0 < qKind (kind k) ∧
    ∀ (u : ASpec q) (i : Fin n),
      OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0) (mx u)
        (Function.update qKind (kind k) (qKind (kind k) - 1) i) := by
  have hkt := (OracleComp.IsCostBounded.liftBind_iff (cont := mx)).1 (h (kind k))
  have hone := indicator_isKind_game_self (kind := kind) hq
  have h0 : 0 < qKind (kind k) := by rw [hone] at hkt; omega
  refine ⟨h0, fun u i => ?_⟩
  have hiu := ((OracleComp.IsCostBounded.liftBind_iff (cont := mx)).1 (h i)).2 u
  by_cases hki : kind k = i
  · subst hki
    simpa only [Function.update_self, hone] using hiu
  · rw [Function.update_of_ne (Ne.symm hki)]
    simpa only [indicator_isKind_game_ne hq hki, Nat.sub_zero] using hiu

private theorem queryBound_eval_at (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hSamp : ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s))
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (c.eval OI II ρ)
      (c.queriesAt OI w ws ρ) :=
  c.isCostBounded_eval OI II (fun q => if P q then 1 else 0) w ws
    (fun g x => by
      split
      · next hP => exact hw g x hP
      · exact Nat.zero_le _)
    hSamp ρ

private theorem queryBound_eval_at_of_fwdU_zero (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hU : ∀ n, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU n) 0)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (c.eval OI II ρ)
      (c.queriesAt OI w ws ρ) :=
  queryBound_eval_at OI II P w ws hw (hSamp_of_fwdU_zero II P ws hU) c ρ

private theorem simulate_handlerImpl_of_costBounded (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {qTy rTy σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) (h : Comp O I [σ, qTy] (.prod rTy σ))
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (uB : ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hSamp : ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s))
    (hU : ∀ m, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU m) uB)
    {n : ℕ} (kind : κ → Fin n) (hQ : Fin n → ℕ)
    (hValid : C.ValidHandlerQueries OI w ws h kind hQ)
    {cAdv : α → ℕ} {BAdv : ℕ}
    (hCoinLe : ∀ q m ret, C.classify q = .coin m ret → uB ≤ cAdv q)
    (hGameLe : ∀ q k qVal decAns, C.classify q = .game k qVal decAns → hQ (kind k) ≤ cAdv q)
    {β : Type} (oa : OracleComp ASpec β) (s : σ.denote S)
    (hAdv : OracleComp.IsCostBounded cAdv oa BAdv) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      ((OracleComp.interpret (handlerImpl OI II C h) oa).run s) BAdv := by
  refine hAdv.run_interpret (fun q st => ?_) s
  cases hcls : C.classify q with
  | coin m ret =>
      have hstep : OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
          ((handlerImpl OI II C h q).run st) uB := by
        simp only [handlerImpl, hcls]
        exact (OracleComp.isCostBounded_run_lift_map st).2 (hU m)
      exact hstep.mono (hCoinLe q m ret hcls)
  | game k qVal decAns =>
      have hstep : OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
          ((handlerImpl OI II C h q).run st) (hQ (kind k)) := by
        simp only [handlerImpl, hcls, StateT.run_mk]
        exact ((queryBound_eval_at OI II P w ws hw hSamp h
          (.cons st (.cons qVal .nil))).mono (hValid st q k qVal decAns hcls)).bind_pure
      exact hstep.mono (hGameLe q k qVal decAns hcls)

private theorem le_sum_indicator_game {qTy rTy : Ty B}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n : ℕ} {kind : κ → Fin n} (hQ : Fin n → ℕ) {q : α} {k : κ} {qVal : qTy.denote S}
    {decAns : rTy.denote S → ASpec q} (hcls : C.classify q = .game k qVal decAns) :
    hQ (kind k) ≤ ∑ i : Fin n, (if C.isKind kind i q then 1 else 0) * hQ i := by
  have h2 := Finset.single_le_sum (f := fun i => (if C.isKind kind i q then 1 else 0) * hQ i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (kind k))
  simpa only [indicator_isKind_game_self hcls, one_mul] using h2

private theorem simulate_handlerImpl_queryBound (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {qTy rTy σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) (h : Comp O I [σ, qTy] (.prod rTy σ))
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hU : ∀ m, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU m) 0)
    {n : ℕ} (kind : κ → Fin n) (hQ qKind : Fin n → ℕ)
    (hValid : C.ValidHandlerQueries OI w ws h kind hQ)
    {β : Type} (oa : OracleComp ASpec β) (s : σ.denote S)
    (hq : ∀ i : Fin n, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      oa (qKind i)) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      ((OracleComp.interpret (handlerImpl OI II C h) oa).run s)
      (∑ i : Fin n, qKind i * hQ i) :=
  simulate_handlerImpl_of_costBounded OI II C h P w ws 0 hw (hSamp_of_fwdU_zero II P ws hU) hU
    kind hQ hValid (fun _ _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ hcls => le_sum_indicator_game hQ hcls)
    oa s (OracleComp.IsCostBounded.sum_mul Finset.univ hQ fun i _ => hq i)

private theorem run_queryBound_of_sim {qTy rTy rIn aIn aOut out : Ty B}
    (R : CostedRed O I qTy rTy rIn aIn aOut out) (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hSamp : ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s))
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S)) {Bsim : ℕ}
    (hSim : ∀ a s, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      ((OracleComp.interpret (handlerImpl OI II C R.handle) (A a)).run s) Bsim)
    (x : rIn.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run OI II C A x)
      (R.init.queries w ws + Bsim + R.finish.queries w ws) := by
  unfold CostedRed.run
  have hInit := (queryBound_eval_at OI II P w ws hw hSamp R.init (.cons x .nil)).mono
    (R.init.queriesAt_le_queries OI w ws _)
  exact (hInit.bind fun p1 => (hSim p1.1 p1.2).bind fun p2 =>
    (queryBound_eval_at OI II P w ws hw hSamp R.finish
      (.cons p2.2 (.cons p2.1 .nil))).mono (R.finish.queriesAt_le_queries OI w ws _)).mono
    (by omega)

/-- General predicate-query soundness for standalone `CostedSim`. -/
theorem CostedSim.predQueryBound {inTy outTy : Ty B} (M : CostedSim O I inTy outTy)
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hSamp : ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s))
    (x : inTy.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (M.eval OI II x) (M.queries w ws) :=
  (queryBound_eval_at OI II P w ws hw hSamp M.body (.cons x .nil)).mono
    (M.body.queriesAt_le_queries OI w ws _)

/-- Target-query soundness for standalone `CostedSim.MeetsContract`. -/
theorem CostedSim.MeetsContract.queryBound {inTy outTy : Ty B} {M : CostedSim O I inTy outTy}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {opSz : O.Op → ℕ}
    {m : ℕ} {tKind : I.Tag → Fin m} {rc : SimResourceContract m}
    (hM : M.MeetsContract OI II opSz tKind rc) (j : Fin m)
    (P : ι → Prop) [DecidablePred P]
    (hw : ∀ g x, P (II.enc g x) → tKind g = j)
    (hU : ∀ n, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU n) 0)
    (x : inTy.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (M.eval OI II x) (rc.queryOutMap j) :=
  (M.predQueryBound OI II P (fun g => if tKind g = j then 1 else 0) (fun _ => 0)
    (one_le_indicator_of_eq hw) (hSamp_of_fwdU_zero II P (fun _ => 0) hU) x).mono
    (hM.queryBudget j)

/-- Per-kind target-query soundness for `CostedRed`. -/
theorem CostedRed.queryBound_run_byKind {qTy rTy rIn aIn aOut out : Ty B}
    (R : CostedRed O I qTy rTy rIn aIn aOut out) (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hU : ∀ m, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU m) 0)
    {n : ℕ} (kind : κ → Fin n) (hQ qKind : Fin n → ℕ)
    (hValid : R.ValidKindQueries OI w ws C kind hQ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i))
    (x : rIn.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run OI II C A x)
      (R.totalQueriesByKind w ws hQ qKind) :=
  run_queryBound_of_sim R OI II C P w ws hw (hSamp_of_fwdU_zero II P ws hU) A
    (fun a s => simulate_handlerImpl_queryBound OI II C R.handle P w ws hw hU kind hQ qKind hValid
      (A a) s (hA a)) x

/-- Contract-level per-kind target-query soundness for `CostedRed.MeetsContract`. -/
theorem CostedRed.MeetsContract.queryBound {qTy rTy rIn aIn aOut out : Ty B}
    {R : CostedRed O I qTy rTy rIn aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc) (j : Fin m)
    (P : ι → Prop) [DecidablePred P]
    (hw : ∀ g x, P (II.enc g x) → tKind g = j)
    (hU : ∀ k, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU k) 0)
    (qKind : Fin n → ℕ) (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i))
    (x : rIn.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run OI II C A x)
      (rc.queryOutMap j qKind) := by
  obtain ⟨hQ, hValid, hBud⟩ := hM.queryBudget j
  exact (R.queryBound_run_byKind OI II C P (fun g => if tKind g = j then 1 else 0) (fun _ => 0)
    (one_le_indicator_of_eq hw) hU kind hQ qKind hValid A hA x).mono (hBud qKind)

/-- General per-kind predicate-query soundness for `CostedRed` (for instance, bounding coin draws
when `II.fwdU` makes `uB` `P`-queries). -/
theorem CostedRed.predQueryBound_run_byKind {qTy rTy rIn aIn aOut out : Ty B}
    (R : CostedRed O I qTy rTy rIn aIn aOut out) (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (uB : ℕ)
    (hw : ∀ g x, P (II.enc g x) → 1 ≤ w g)
    (hSamp : ∀ s x, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
      (OracleComp.interpret II.fwdU (II.smp.samp s x)) (ws s))
    (hU : ∀ m, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU m) uB)
    {n : ℕ} (kind : κ → Fin n) (hQ qKind : Fin n → ℕ) (qCoins : ℕ)
    (hValid : R.ValidKindQueries OI w ws C kind hQ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i))
    (hAc : ∀ a, OracleComp.IsCostBounded (fun q => if C.isCoin q then 1 else 0) (A a) qCoins)
    (x : rIn.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run OI II C A x)
      (qCoins * uB + R.totalQueriesByKind w ws hQ qKind) :=
  (run_queryBound_of_sim R OI II C P w ws hw hSamp A
    (fun a s => simulate_handlerImpl_of_costBounded OI II C R.handle P w ws uB hw hSamp hU kind hQ
      hValid
      (fun _ _ _ hcls => by
        rw [indicator_isCoin_coin hcls, one_mul]
        exact Nat.le_add_right _ _)
      (fun _ _ _ _ hcls => (le_sum_indicator_game hQ hcls).trans (Nat.le_add_left _ _))
      (A a) s (((hAc a).mul_of_le (c := uB) fun _ => le_rfl).add
        (OracleComp.IsCostBounded.sum_mul Finset.univ hQ fun i _ => hA a i))) x).mono
    (by unfold CostedRed.totalQueriesByKind; omega)

/-- Contract-level per-kind target-query soundness for `TwoPhaseCostedRed.MeetsContract`. -/
theorem TwoPhaseCostedRed.MeetsContract.queryBound
    {Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B}
    {R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α₁ : Type} {ASpec₁ : OracleSpec α₁} {κ₁ : Type} {C₁ : GameCodec S Q₁ R₁ ASpec₁ κ₁}
    {α₂ : Type} {ASpec₂ : OracleSpec α₂} {κ₂ : Type} {C₂ : GameCodec S Q₂ R₂ ASpec₂ κ₂}
    {n₁ n₂ m : ℕ} {kind₁ : κ₁ → Fin n₁} {kind₂ : κ₂ → Fin n₂} {tKind : I.Tag → Fin m}
    {rc : TwoPhaseResourceContract n₁ n₂ m}
    (hM : R.MeetsContract OI II uCost opSz C₁ C₂ kind₁ kind₂ tKind rc) (j : Fin m)
    (P : ι → Prop) [DecidablePred P]
    (hw : ∀ g x, P (II.enc g x) → tKind g = j)
    (hU : ∀ k, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU k) 0)
    (qKind₁ : Fin n₁ → ℕ) (qKind₂ : Fin n₂ → ℕ) {AState : Type}
    (A1 : aIn1.denote S → OracleComp ASpec₁ (aOut1.denote S × AState))
    (A2 : AState → aIn2.denote S → OracleComp ASpec₂ (aOut2.denote S))
    (hA1 : ∀ a i, OracleComp.IsCostBounded (fun q => if C₁.isKind kind₁ i q then 1 else 0)
      (A1 a) (qKind₁ i))
    (hA2 : ∀ st a i, OracleComp.IsCostBounded (fun q => if C₂.isKind kind₂ i q then 1 else 0)
      (A2 st a) (qKind₂ i))
    (x : rIn.denote S) :
    OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run OI II C₁ C₂ A1 A2 x)
      (rc.queryOutMap j qKind₁ qKind₂) := by
  obtain ⟨hQ₁, hQ₂, hV1, hV2, hBud⟩ := hM.queryBudget j
  let w : I.Tag → ℕ := fun g => if tKind g = j then 1 else 0
  let ws : I.smp.Samp → ℕ := fun _ => 0
  have hw' := one_le_indicator_of_eq hw
  unfold TwoPhaseCostedRed.run
  have hInit := (queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.init
    (.cons x .nil)).mono (R.init.queriesAt_le_queries OI w ws _)
  have hRest := hInit.bind fun p0 =>
    (simulate_handlerImpl_queryBound OI II C₁ R.handlePre P w ws hw' hU kind₁ hQ₁ qKind₁
      hV1 (A1 p0.1) p0.2 (hA1 p0.1)).bind fun p1 =>
      ((queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.transition
        (.cons p1.2 (.cons p1.1.1 .nil))).mono (R.transition.queriesAt_le_queries OI w ws _)).bind
        fun p2 =>
          (simulate_handlerImpl_queryBound OI II C₂ R.handlePost P w ws hw' hU kind₂ hQ₂ qKind₂ hV2
            (A2 p1.1.2 p2.1) p2.2 (hA2 p1.1.2 p2.1)).bind fun p3 =>
            (queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.finish
              (.cons p3.2 (.cons p3.1 .nil))).mono (R.finish.queriesAt_le_queries OI w ws _)
  exact hRest.mono (by dsimp only [w, ws]; have := hBud qKind₁ qKind₂; omega)

/-- Joint two-phase target-query soundness for `OneToTwoPhaseRed.MeetsContract`: exhibits
input-independent phase budgets `q₁, q₂` with `q₁ + q₂ ≤ rc.queryOutMap j qKind` bounding
`R.run1` and `R.run2` respectively. -/
theorem OneToTwoPhaseRed.MeetsContract.queryBound
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}
    {R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc) (j : Fin m)
    (P : ι → Prop) [DecidablePred P]
    (hw : ∀ g x, P (II.enc g x) → tKind g = j)
    (hU : ∀ k, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (II.fwdU k) 0)
    (qKind : Fin n → ℕ) (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i)) :
    ∃ q₁ q₂, q₁ + q₂ ≤ rc.queryOutMap j qKind ∧
      (∀ pk, OracleComp.IsCostBounded (fun q => if P q then 1 else 0) (R.run1 OI II pk) q₁) ∧
      (∀ st cStar, OracleComp.IsCostBounded (fun q => if P q then 1 else 0)
        (R.run2 OI II C A st cStar) q₂) := by
  obtain ⟨hQ, hV, hBud⟩ := hM.queryBudget j
  let w : I.Tag → ℕ := fun g => if tKind g = j then 1 else 0
  let ws : I.smp.Samp → ℕ := fun _ => 0
  have hw' := one_le_indicator_of_eq hw
  refine ⟨R.choose.queries w ws,
    R.setup.queries w ws + (∑ i : Fin n, qKind i * hQ i) + R.finish.queries w ws,
    by dsimp only [w, ws]; have := hBud qKind; omega,
    fun pk => (queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.choose
      (.cons pk .nil)).mono (R.choose.queriesAt_le_queries OI w ws _),
    fun st cStar => ?_⟩
  unfold OneToTwoPhaseRed.run2
  have hSet := (queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.setup
    (.cons st (.cons cStar .nil))).mono (R.setup.queriesAt_le_queries OI w ws _)
  have hRest := hSet.bind fun p1 =>
    (simulate_handlerImpl_queryBound OI II C R.handle P w ws hw' hU kind hQ qKind hV
      (A p1.1) p1.2 (hA p1.1)).bind fun p2 =>
      (queryBound_eval_at_of_fwdU_zero OI II P w ws hw' hU R.finish
        (.cons p2.2 (.cons p2.1 .nil))).mono (R.finish.queriesAt_le_queries OI w ws _)
  exact hRest.mono (by omega)

private theorem simulate_handlerImpl_fits {OI : OpsInterp S O} {II : IfaceInterp S I T}
    (hO : OI.SizeHonest) (hI : II.SizeHonest)
    {qTy rTy σ : Ty B} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (C : GameCodec S qTy rTy ASpec κ) (h : Comp O I [σ, qTy] (.prod rTy σ)) (hsH : h.IsStatic)
    {n : ℕ} (kind : κ → Fin n) (hCost : Fin n → ℕ)
    (hValid : C.ValidHandlerCosts OI h kind hCost)
    {β : Type} (oa : OracleComp ASpec β) :
    ∀ (W Wq : ℕ) (qKind : Fin n → ℕ) (s : σ.denote S),
      Wq ≤ W → σ.Fits S W s → OracleComp.QueriesSatisfy (C.GameQueryFits Wq) oa →
      (∀ i : Fin n, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
        oa (qKind i)) →
      ∀ p ∈ ((OracleComp.interpret (handlerImpl OI II C h) oa).run s).support,
        p.1 ∈ oa.support ∧
        σ.Fits S (W + ∑ i : Fin n, qKind i * (hCost i + C.codecCost)) p.2 := by
  induction oa using OracleComp.induction with
  | pure a =>
      intro W _ _ s _ hs _ _ p hp
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hp
      exact ⟨rfl, Ty.fits_mono (by omega) _ _ hs⟩
  | query_bind q mx ih =>
      intro W Wq qKind s hWq hs hFitQ hq p hp
      rw [PFunctor.FreeM.bind_eq_bind] at hFitQ hq hp ⊢
      obtain ⟨hFitCur, hFitNext⟩ :=
        (OracleComp.QueriesSatisfy.liftBind_iff (cont := mx)).mp hFitQ
      rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hp
      obtain ⟨⟨u, s1⟩, hstep, hrest⟩ := hp
      change (u, s1) ∈ OracleComp.supportWith (fun _ => Set.univ)
        ((handlerImpl OI II C h q).run s) at hstep
      have hMemOf : p.1 ∈ OracleComp.support (mx u) →
          p.1 ∈ OracleComp.support (OracleComp.query q >>= mx) := fun hm =>
        OracleComp.mem_supportWith_bind_iff.2
          ⟨u, by rw [OracleComp.supportWith_query]; trivial, hm⟩
      cases hcls : C.classify q with
      | coin m ret =>
          simp only [handlerImpl, hcls, StateT.run_lift, OracleComp.mem_supportWith_bind_iff]
            at hstep
          obtain ⟨_, _, hpure⟩ := hstep
          obtain ⟨_, hs1⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpure)
          obtain ⟨hmem, hfits⟩ := ih u W Wq qKind s1 hWq (hs1 ▸ hs) (hFitNext u)
            (fun i => (((OracleComp.IsCostBounded.liftBind_iff (cont := mx)).1 (hq i)).2 u).mono
              (Nat.sub_le _ _))
            p hrest
          exact ⟨hMemOf hmem, hfits⟩
      | game k qVal decAns =>
          obtain ⟨hpos, hcont⟩ := GameCodec.isCostBounded_game_byKind hcls hq
          simp only [GameCodec.GameQueryFits, hcls] at hFitCur
          simp only [handlerImpl, hcls, StateT.run_mk, OracleComp.mem_supportWith_bind_iff] at hstep
          obtain ⟨rv, hrv, hpure⟩ := hstep
          obtain ⟨_, hs1⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpure)
          have hrvF := h.fits_eval_at hO hI hsH.hasStaticBodies W
            (.cons s (.cons qVal .nil)) ⟨hs, Ty.fits_mono hWq _ _ hFitCur, trivial⟩ rv hrv
          have hs1F : σ.Fits S (W + (hCost (kind k) + C.codecCost)) s1 :=
            hs1 ▸ Ty.fits_mono (by have := hValid s q k qVal decAns hcls; omega) _ _ hrvF.2
          obtain ⟨hmem, hfits⟩ := ih u (W + (hCost (kind k) + C.codecCost)) Wq
            (Function.update qKind (kind k) (qKind (kind k) - 1)) s1 (by omega) hs1F
            (hFitNext u) (hcont u) p hrest
          have heq : (hCost (kind k) + C.codecCost) +
              ∑ i : Fin n, Function.update qKind (kind k) (qKind (kind k) - 1) i *
                (hCost i + C.codecCost) =
              ∑ i : Fin n, qKind i * (hCost i + C.codecCost) := by
            rw [Finset.sum_apply_update_of_mem (Finset.mem_univ (kind k))
                (fun i c => c * (hCost i + C.codecCost)),
              ← Finset.add_sum_erase _ (fun i => qKind i * (hCost i + C.codecCost))
                (Finset.mem_univ (kind k))]
            obtain ⟨m, hm⟩ : ∃ m, qKind (kind k) = m + 1 := ⟨qKind (kind k) - 1, by omega⟩
            rw [hm, Nat.add_sub_cancel, Nat.succ_mul]
            omega
          exact ⟨hMemOf hmem, Ty.fits_mono (by omega) _ _ hfits⟩

/-- Word-width soundness for standalone `CostedSim.MeetsContract`. -/
theorem CostedSim.MeetsContract.widthBound {inTy outTy : Ty B} {M : CostedSim O I inTy outTy}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {opSz : O.Op → ℕ}
    {m : ℕ} {tKind : I.Tag → Fin m} {rc : SimResourceContract m}
    (hM : M.MeetsContract OI II opSz tKind rc) (W : ℕ) (x : inTy.denote S) (hx : inTy.Fits S W x)
    {y : outTy.denote S} (hy : y ∈ (M.eval OI II x).support) :
    outTy.Fits S (rc.widthCap W) y := by
  have hf := M.body.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest hM.isStatic.hasStaticBodies W
    (.cons x .nil) ⟨hx, trivial⟩ y hy
  have hc := M.body.costAt_le_cost OI hM.isStatic (.cons x .nil)
  have hb := hM.stepBudget
  unfold CostedSim.cost at hb
  exact Ty.fits_mono (by unfold SimResourceContract.widthCap; omega) _ _ hf

/-- Stage-local adversary-input and initial-state width soundness for `CostedRed.MeetsContract` at
`W + R.init.cost`. -/
theorem CostedRed.MeetsContract.initWidthBound {qTy rTy rIn aIn aOut out : Ty B}
    {R : CostedRed O I qTy rTy rIn aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc)
    (W : ℕ) (x : rIn.denote S) (hx : rIn.Fits S W x)
    {a : aIn.denote S} {s : R.σ.denote S}
    (hInit : (a, s) ∈ (R.init.eval OI II (.cons x .nil)).support) :
    aIn.Fits S (W + R.init.cost) a ∧ R.σ.Fits S (W + R.init.cost) s := by
  have hInitF := R.init.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.init.hasStaticBodies W (.cons x .nil) ⟨hx, trivial⟩ (a, s) hInit
  have hInitC := R.init.costAt_le_cost OI hM.isStatic.init (.cons x .nil)
  exact ⟨Ty.fits_mono (by omega) _ _ hInitF.1, Ty.fits_mono (by omega) _ _ hInitF.2⟩

/-- Word-width soundness for `CostedRed.MeetsContract`. The adversary's query and output width
hypotheses are guarded by the fixed width `W + R.init.cost` of the adversary input from `R.init`
(excluding adversaries that grow input width, and needing no coin-draw bound on `A` because
forwarded coins leave reduction state unchanged). Because `OracleComp.QueriesSatisfy` and
`OracleComp.support` range over all possible oracle responses, adversaries that feed
unbounded-type oracle answers back into later queries or outputs are not covered. -/
theorem CostedRed.MeetsContract.widthBound {qTy rTy rIn aIn aOut out : Ty B}
    {R : CostedRed O I qTy rTy rIn aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc)
    (W : ℕ) (qKind : Fin n → ℕ) (qCoins : ℕ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i))
    (hFitQ : ∀ a, aIn.Fits S (W + R.init.cost) a →
      OracleComp.QueriesSatisfy (C.GameQueryFits (W + R.init.cost)) (A a))
    (hFitOut : ∀ a, aIn.Fits S (W + R.init.cost) a →
      ∀ b ∈ (A a).support, aOut.Fits S (W + R.init.cost) b)
    (x : rIn.denote S) (hx : rIn.Fits S W x)
    {y : out.denote S} (hy : y ∈ (R.run OI II C A x).support) :
    out.Fits S (rc.widthCap W qKind qCoins) y := by
  obtain ⟨hCost, hValid, hBud⟩ := hM.stepBudget
  unfold CostedRed.run at hy
  rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨a, s⟩, hInit, hy⟩ := hy
  rw [OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨b, s'⟩, hSim, hFin⟩ := hy
  obtain ⟨haFits, hsFits⟩ := hM.initWidthBound W x hx hInit
  obtain ⟨hbMem, hs'Fits⟩ := simulate_handlerImpl_fits hM.opsSizeHonest hM.ifaceSizeHonest C
    R.handle hM.isStatic.handle kind hCost hValid (A a) (W + R.init.cost) (W + R.init.cost)
    qKind s le_rfl hsFits (hFitQ a haFits) (hA a) (b, s') hSim
  have hFinF := R.finish.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.finish.hasStaticBodies
    (W + R.init.cost + ∑ i : Fin n, qKind i * (hCost i + C.codecCost))
    (.cons s' (.cons b .nil))
    ⟨hs'Fits, Ty.fits_mono (by omega) _ _ (hFitOut a haFits b hbMem), trivial⟩ y hFin
  have hFinC := R.finish.costAt_le_cost OI hM.isStatic.finish (.cons s' (.cons b .nil))
  have hB := hBud qKind qCoins
  unfold CostedRed.totalCostByKind at hB
  exact Ty.fits_mono (by unfold ResourceContract.widthCap; omega) _ _ hFinF

/-- Word-width soundness for `TwoPhaseCostedRed.MeetsContract`. Phase 1 is guarded at fixed width
`W + R.init.cost`, and phase 2 is guarded at widths `W' ≥ W + R.init.cost` (no coin-draw bounds on
`A1`/`A2` are needed). Because `OracleComp.QueriesSatisfy` and `OracleComp.support` range over all
possible oracle responses, adversaries that feed unbounded-type oracle answers back into later
queries or outputs are not covered. -/
theorem TwoPhaseCostedRed.MeetsContract.widthBound
    {Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out : Ty B}
    {R : TwoPhaseCostedRed O I Q₁ R₁ Q₂ R₂ rIn aIn1 aOut1 aIn2 aOut2 out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α₁ : Type} {ASpec₁ : OracleSpec α₁} {κ₁ : Type} {C₁ : GameCodec S Q₁ R₁ ASpec₁ κ₁}
    {α₂ : Type} {ASpec₂ : OracleSpec α₂} {κ₂ : Type} {C₂ : GameCodec S Q₂ R₂ ASpec₂ κ₂}
    {n₁ n₂ m : ℕ} {kind₁ : κ₁ → Fin n₁} {kind₂ : κ₂ → Fin n₂} {tKind : I.Tag → Fin m}
    {rc : TwoPhaseResourceContract n₁ n₂ m}
    (hM : R.MeetsContract OI II uCost opSz C₁ C₂ kind₁ kind₂ tKind rc)
    (W : ℕ) (qKind₁ : Fin n₁ → ℕ) (qKind₂ : Fin n₂ → ℕ) (qCoins₁ qCoins₂ : ℕ) {AState : Type}
    (A1 : aIn1.denote S → OracleComp ASpec₁ (aOut1.denote S × AState))
    (A2 : AState → aIn2.denote S → OracleComp ASpec₂ (aOut2.denote S))
    (hA1 : ∀ a i, OracleComp.IsCostBounded (fun q => if C₁.isKind kind₁ i q then 1 else 0)
      (A1 a) (qKind₁ i))
    (hFitQ1 : ∀ a, aIn1.Fits S (W + R.init.cost) a →
      OracleComp.QueriesSatisfy (C₁.GameQueryFits (W + R.init.cost)) (A1 a))
    (hFitO1 : ∀ a, aIn1.Fits S (W + R.init.cost) a →
      ∀ p ∈ (A1 a).support, aOut1.Fits S (W + R.init.cost) p.1)
    (hA2 : ∀ st a i, OracleComp.IsCostBounded (fun q => if C₂.isKind kind₂ i q then 1 else 0)
      (A2 st a) (qKind₂ i))
    (hFitQ2 : ∀ W' st a, W + R.init.cost ≤ W' → aIn2.Fits S W' a →
      OracleComp.QueriesSatisfy (C₂.GameQueryFits W') (A2 st a))
    (hFitO2 : ∀ W' st a, W + R.init.cost ≤ W' → aIn2.Fits S W' a →
      ∀ b ∈ (A2 st a).support, aOut2.Fits S W' b)
    (x : rIn.denote S) (hx : rIn.Fits S W x)
    {y : out.denote S} (hy : y ∈ (R.run OI II C₁ C₂ A1 A2 x).support) :
    out.Fits S (rc.widthCap W qKind₁ qKind₂ qCoins₁ qCoins₂) y := by
  obtain ⟨hCost₁, hCost₂, hV1, hV2, hBud⟩ := hM.stepBudget
  unfold TwoPhaseCostedRed.run at hy
  rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨a1, s0⟩, hInit, hy⟩ := hy
  rw [OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨⟨o1, st⟩, s1⟩, hS1, hy⟩ := hy
  rw [OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨a2, s2⟩, hTr, hy⟩ := hy
  rw [OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨o2, s3⟩, hS2, hFin⟩ := hy
  have hInitF := R.init.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.init.hasStaticBodies W (.cons x .nil) ⟨hx, trivial⟩ (a1, s0) hInit
  have hInitC := R.init.costAt_le_cost OI hM.isStatic.init (.cons x .nil)
  have ha1F : aIn1.Fits S (W + R.init.cost) a1 := Ty.fits_mono (by omega) _ _ hInitF.1
  obtain ⟨ho1Mem, hs1F⟩ := simulate_handlerImpl_fits hM.opsSizeHonest hM.ifaceSizeHonest C₁
    R.handlePre hM.isStatic.handlePre kind₁ hCost₁ hV1 (A1 a1) (W + R.init.cost)
    (W + R.init.cost) qKind₁ s0 le_rfl (Ty.fits_mono (by omega) _ _ hInitF.2)
    (hFitQ1 a1 ha1F) (hA1 a1) ((o1, st), s1) hS1
  set W1 := W + R.init.cost + ∑ i : Fin n₁, qKind₁ i * (hCost₁ i + C₁.codecCost)
  have hTrF := R.transition.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.transition.hasStaticBodies W1 (.cons s1 (.cons o1 .nil))
    ⟨hs1F, Ty.fits_mono (by omega) _ _ (hFitO1 a1 ha1F (o1, st) ho1Mem), trivial⟩ (a2, s2) hTr
  have hTrC := R.transition.costAt_le_cost OI hM.isStatic.transition (.cons s1 (.cons o1 .nil))
  have ha2F : aIn2.Fits S (W1 + R.transition.cost) a2 := Ty.fits_mono (by omega) _ _ hTrF.1
  obtain ⟨ho2Mem, hs3F⟩ := simulate_handlerImpl_fits hM.opsSizeHonest hM.ifaceSizeHonest C₂
    R.handlePost hM.isStatic.handlePost kind₂ hCost₂ hV2 (A2 st a2) (W1 + R.transition.cost)
    (W1 + R.transition.cost) qKind₂ s2 le_rfl (Ty.fits_mono (by omega) _ _ hTrF.2)
    (hFitQ2 _ st a2 (by omega) ha2F) (hA2 st a2) (o2, s3) hS2
  set W2 := W1 + R.transition.cost + ∑ i : Fin n₂, qKind₂ i * (hCost₂ i + C₂.codecCost)
  have hFinF := R.finish.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.finish.hasStaticBodies W2 (.cons s3 (.cons o2 .nil))
    ⟨hs3F, Ty.fits_mono (by omega) _ _ (hFitO2 _ st a2 (by omega) ha2F o2 ho2Mem), trivial⟩ y hFin
  have hFinC := R.finish.costAt_le_cost OI hM.isStatic.finish (.cons s3 (.cons o2 .nil))
  have hB := hBud qKind₁ qKind₂ qCoins₁ qCoins₂
  unfold TwoPhaseCostedRed.totalCostByKind at hB
  exact Ty.fits_mono (by unfold TwoPhaseResourceContract.widthCap; omega) _ _ hFinF

/-- Stage-local phase-1 word-width soundness for `OneToTwoPhaseRed.MeetsContract` at
`W + R.choose.cost`, chaining directly into the `hst` premise of
`OneToTwoPhaseRed.MeetsContract.widthBound_run2`. -/
theorem OneToTwoPhaseRed.MeetsContract.widthBound_run1
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}
    {R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc)
    (W : ℕ) (pk : chIn1.denote S) (hpk : chIn1.Fits S W pk)
    {p : chOut1.denote S × R.σ₁.denote S} (hp : p ∈ (R.run1 OI II pk).support) :
    (Ty.prod chOut1 R.σ₁).Fits S (W + R.choose.cost) p := by
  have hChF := R.choose.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.choose.hasStaticBodies W (.cons pk .nil) ⟨hpk, trivial⟩ p hp
  have hChC := R.choose.costAt_le_cost OI hM.isStatic.choose (.cons pk .nil)
  exact Ty.fits_mono (by omega) _ _ hChF

/-- Phase-2 word-width soundness for `OneToTwoPhaseRed.MeetsContract`, chaining directly from
`OneToTwoPhaseRed.MeetsContract.widthBound_run1` (`hst : R.σ₁.Fits S (W + R.choose.cost) st`), with
the adversary guarded at `W + R.choose.cost + R.setup.cost` and no coin-draw bound required. Because
`OracleComp.QueriesSatisfy` and `OracleComp.support` range over all possible oracle responses,
adversaries that feed unbounded-type oracle answers back into later queries or outputs are not
covered. -/
theorem OneToTwoPhaseRed.MeetsContract.widthBound_run2
    {qTy rTy chIn1 chOut1 chIn2 aIn aOut out : Ty B}
    {R : OneToTwoPhaseRed O I qTy rTy chIn1 chOut1 chIn2 aIn aOut out}
    {OI : OpsInterp S O} {II : IfaceInterp S I T} {uCost : ℕ} {opSz : O.Op → ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S qTy rTy ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I.Tag → Fin m} {rc : ResourceContract n m}
    (hM : R.MeetsContract OI II uCost opSz C kind tKind rc)
    (W : ℕ) (qKind : Fin n → ℕ) (qCoins : ℕ)
    (A : aIn.denote S → OracleComp ASpec (aOut.denote S))
    (hA : ∀ a i, OracleComp.IsCostBounded (fun q => if C.isKind kind i q then 1 else 0)
      (A a) (qKind i))
    (hFitQ : ∀ a, aIn.Fits S (W + R.choose.cost + R.setup.cost) a →
      OracleComp.QueriesSatisfy (C.GameQueryFits (W + R.choose.cost + R.setup.cost)) (A a))
    (hFitOut : ∀ a, aIn.Fits S (W + R.choose.cost + R.setup.cost) a →
      ∀ b ∈ (A a).support, aOut.Fits S (W + R.choose.cost + R.setup.cost) b)
    (st : R.σ₁.denote S) (hst : R.σ₁.Fits S (W + R.choose.cost) st)
    (cStar : chIn2.denote S) (hcStar : chIn2.Fits S (W + R.choose.cost) cStar)
    {y : out.denote S} (hy : y ∈ (R.run2 OI II C A st cStar).support) :
    out.Fits S (rc.widthCap W qKind qCoins) y := by
  obtain ⟨hCost, hV, hBud⟩ := hM.stepBudget
  unfold OneToTwoPhaseRed.run2 at hy
  rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨a, s1⟩, hSet, hy⟩ := hy
  rw [OracleComp.mem_supportWith_bind_iff] at hy
  obtain ⟨⟨b, s2⟩, hSim, hFin⟩ := hy
  have hSetF := R.setup.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.setup.hasStaticBodies (W + R.choose.cost)
    (.cons st (.cons cStar .nil)) ⟨hst, hcStar, trivial⟩ (a, s1) hSet
  have hSetC := R.setup.costAt_le_cost OI hM.isStatic.setup (.cons st (.cons cStar .nil))
  have haF : aIn.Fits S (W + R.choose.cost + R.setup.cost) a := Ty.fits_mono (by omega) _ _ hSetF.1
  obtain ⟨hbMem, hs2F⟩ := simulate_handlerImpl_fits hM.opsSizeHonest hM.ifaceSizeHonest C
    R.handle hM.isStatic.handle kind hCost hV (A a) (W + R.choose.cost + R.setup.cost)
    (W + R.choose.cost + R.setup.cost) qKind s1 le_rfl (Ty.fits_mono (by omega) _ _ hSetF.2)
    (hFitQ a haF) (hA a) (b, s2) hSim
  set W2 := W + R.choose.cost + R.setup.cost + ∑ i : Fin n, qKind i * (hCost i + C.codecCost)
  have hFinF := R.finish.fits_eval_at hM.opsSizeHonest hM.ifaceSizeHonest
    hM.isStatic.finish.hasStaticBodies W2 (.cons s2 (.cons b .nil))
    ⟨hs2F, Ty.fits_mono (by omega) _ _ (hFitOut a haF b hbMem), trivial⟩ y hFin
  have hFinC := R.finish.costAt_le_cost OI hM.isStatic.finish (.cons s2 (.cons b .nil))
  have hB := hBud qKind qCoins
  unfold OneToTwoPhaseRed.totalCostByKind at hB
  exact Ty.fits_mono (by unfold ResourceContract.widthCap; omega) _ _ hFinF

end Soundness

end Cslib.Computability.CostedIR
