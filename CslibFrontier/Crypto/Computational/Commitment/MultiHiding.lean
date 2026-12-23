/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Adaptive multi-commitment hiding hybrid

Adaptive `Q`-slot commitment-hiding reduction for any keyed `Cslib.Crypto.Commitment.Scheme`. An
adaptive oracle program `P k` receives the commitment key `k ← S.keyGen` and makes up to `Q`
left-or-right queries (`MessagePair Msg → Com`), answered with `S.commitment k (p.select b)`.
The explicit `TwoStage` reduction `slotHidingReduction` guesses a uniform slot `slot < Q`, answers
the first `slot` queries using `msg₁`, forwards the `slot`-th pair to the single-commitment hiding
challenger, and answers the remaining suffix using `msg₀`. All reductions are explicit finite-query
programs without running-time claims.

## Main definitions

* `Cslib.Crypto.Commitment.MultiCommitCont`: saved continuation state for `slotHidingReduction`.
* `Cslib.Crypto.Commitment.multiCommitExperiment`: adaptive `Q`-query left-or-right commitment
  experiment under `S`.
* `Cslib.Crypto.Commitment.pauseAtSlot`: pauses a commitment-pair oracle program at a chosen slot.
* `Cslib.Crypto.Commitment.slotHidingReduction`: explicit `TwoStage` single-slot hiding reduction.

## Main results

* `Cslib.Crypto.Commitment.adaptiveMultiCommit_hiding_eq`: exact `Q`-factor hiding hybrid identity
  between `multiCommitExperiment` and `Scheme.hidingExperiment (slotHidingReduction ...)`.
-/

public section

namespace Cslib.Crypto.Commitment

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Saved continuation state for `slotHidingReduction`. -/
inductive MultiCommitCont (Com : Type) where
  /-- Program terminated before reaching the target commitment slot. -/
  | done (res : Bool)
  /-- Paused at the target slot; supply the challenge commitment to finish with `msg₀`. -/
  | paused (resume : Com → ProbComp Bool)

variable {K Msg Com Opening : Type} (S : Scheme K Msg Com Opening)

/-- Adaptive multi-commitment left-or-right experiment: samples `k ← S.keyGen` and answers each
message-pair query `p` with `S.commitment k (p.select b)`. -/
@[expose] def multiCommitExperiment
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (b : Bool) : Experiment := do
  let k ← S.keyGen
  (P k).run fun p => S.commitment k (p.select b)

/-- Run a commitment-pair oracle program `P` under key `k` with `msg₁` commitments for the first
`slot` queries, pause and return the `slot`-th pair with a suffix continuation committing `msg₀`,
or return `.done b` if `P` terminates before `slot`. -/
@[expose] def pauseAtSlot (k : K) (defaultMsg : Msg) :
    ProbOracleComp (fun _ : MessagePair Msg => Com) Bool →
      ℕ → ProbComp (MessagePair Msg × MultiCommitCont Com)
  | .pure b, _ => pure (⟨defaultMsg, defaultMsg⟩, .done b)
  | .liftBind (.inl n) cont, s =>
      ProbComp.unifFin n >>= fun x => pauseAtSlot k defaultMsg (cont x) s
  | .liftBind (.inr p) cont, 0 => pure (p, .paused fun c =>
      ProbOracleComp.run (cont c) fun q => S.commitment k q.msg₀)
  | .liftBind (.inr p) cont, s + 1 =>
      S.commitment k p.msg₁ >>= fun c => pauseAtSlot k defaultMsg (cont c) s

/-- Explicit `TwoStage` single-slot commitment-hiding reduction for a `Q`-query adaptive program:
guesses uniform `slot < Q`, commits `msg₁` on the first `slot` queries, forwards query `slot` to
the hiding challenger, and commits `msg₀` on the suffix. -/
def slotHidingReduction (defaultMsg : Msg) (Q : ℕ)
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) :
    TwoStage K (MessagePair Msg) Com Bool (MultiCommitCont Com) where
  choose k := match Q with
    | 0 => pure (⟨defaultMsg, defaultMsg⟩, .done false)
    | q + 1 => ProbComp.unifFin q >>= fun slot => pauseAtSlot S k defaultMsg (P k) slot.val
  guess cont cStar := match cont with
    | .done b => pure b
    | .paused resume => resume cStar

/-- At `Q = 0`, `slotHidingReduction.choose` returns the default message pair and `.done false`. -/
@[simp] theorem slotHidingReduction_choose_zero (defaultMsg : Msg)
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (k : K) :
    (slotHidingReduction S defaultMsg 0 P).choose k =
      pure (⟨defaultMsg, defaultMsg⟩, .done false) := by
  rw [slotHidingReduction]

/-- At `Q = q + 1`, `slotHidingReduction.choose` samples a uniform slot and pauses `P k` there. -/
@[simp] theorem slotHidingReduction_choose_succ (defaultMsg : Msg) (q : ℕ)
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (k : K) :
    (slotHidingReduction S defaultMsg (q + 1) P).choose k =
      ProbComp.unifFin q >>= fun slot => pauseAtSlot S k defaultMsg (P k) slot.val := by
  rw [slotHidingReduction]

/-- On a `.done b` state, `slotHidingReduction.guess` ignores the challenge and returns `b`. -/
@[simp] theorem slotHidingReduction_guess_done (defaultMsg : Msg) (Q : ℕ)
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (b : Bool) (cStar : Com) :
    (slotHidingReduction S defaultMsg Q P).guess (.done b) cStar = pure b := by
  rw [slotHidingReduction]

/-- On a `.paused resume` state, `slotHidingReduction.guess` resumes with challenge `cStar`. -/
@[simp] theorem slotHidingReduction_guess_paused (defaultMsg : Msg) (Q : ℕ)
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool)
    (resume : Com → ProbComp Bool) (cStar : Com) :
    (slotHidingReduction S defaultMsg Q P).guess (.paused resume) cStar = resume cStar := by
  rw [slotHidingReduction]

private def multiCommitHybrid (k : K) :
    ProbOracleComp (fun _ : MessagePair Msg => Com) Bool → ℕ → Experiment
  | .pure b, _ => pure b
  | .liftBind (.inl n) cont, i => ProbComp.unifFin n >>= fun x => multiCommitHybrid k (cont x) i
  | .liftBind (.inr p) cont, i =>
      S.commitment k (if i = 0 then p.msg₀ else p.msg₁) >>= fun c =>
        multiCommitHybrid k (cont c) (i - 1)

private lemma eval_multiCommitHybrid_eq (k : K) {i : ℕ} {b : Bool}
    {P : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool}
    (hi : if b then P.IsQueryBounded i else i = 0) :
    (multiCommitHybrid S k P i).eval =
      (P.run fun p => S.commitment k (p.select b)).eval := by
  induction P generalizing i with
  | pure _ => rfl
  | liftBind q cont ih => cases q with
    | inl n => simpa only [multiCommitHybrid, ProbOracleComp.run, OracleComp.interpret,
        PFunctor.FreeM.liftM, OracleComp.sumHandler_inl, ProbComp.eval_bind] using
        congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext fun x => ih x <| by
          cases b with
          | false => exact hi
          | true => exact (OracleComp.IsCostBounded.liftBind_iff.mp hi).2 x)
    | inr p =>
      have ⟨hmsg, hnext⟩ : (if i = 0 then p.msg₀ else p.msg₁) = p.select b ∧
          ∀ c, if b then ProbOracleComp.IsQueryBounded (cont c) (i - 1) else i - 1 = 0 := by
        cases b with
        | false =>
          subst hi
          exact ⟨rfl, fun _ => rfl⟩
        | true =>
          obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hi
          simp only [Sum.elim_inr] at hq hcont
          exact ⟨ite_eq_right (by omega), hcont⟩
      simpa only [multiCommitHybrid, hmsg, ProbOracleComp.run, OracleComp.interpret,
        PFunctor.FreeM.liftM, OracleComp.sumHandler_inr, ProbComp.eval_bind] using
        congrArg (PMF.bind (S.commitment k (p.select b)).eval) (funext fun c => ih c (hnext c))

private lemma eval_pauseAtSlot_resume (k : K) (d : Msg)
    (P : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (slot : ℕ) (b : Bool) :
    (pauseAtSlot S k d P slot >>= fun (p, cont) => S.commitment k (p.select b) >>= fun c =>
      match cont with | .done res => pure res | .paused resume => resume c).eval =
    (multiCommitHybrid S k P (if b then slot + 1 else slot)).eval := by
  induction P generalizing slot with
  | pure _ => simp only [pauseAtSlot, multiCommitHybrid, pmf_norm, PMF.bind_const]
  | liftBind q cont ih => cases q with
    | inl n =>
      simp only [pauseAtSlot, multiCommitHybrid, bind_assoc, ProbComp.eval_bind]
      exact congrArg _ (funext fun x => by simpa only [ProbComp.eval_bind] using ih x slot)
    | inr p => cases slot with
      | zero => cases b <;> simp only [pauseAtSlot, multiCommitHybrid, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_sub, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          MessagePair.select_false, MessagePair.select_true, pure_bind, ProbComp.eval_bind,
          eval_multiCommitHybrid_eq S k (b := false) rfl]
      | succ s' =>
        rw [show (if b then s' + 1 + 1 else s' + 1) = (if b then s' + 1 else s') + 1 by
          cases b <;> rfl]
        simp only [pauseAtSlot, multiCommitHybrid, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, bind_assoc, ProbComp.eval_bind]
        exact congrArg _ (funext fun c => by simpa only [ProbComp.eval_bind] using ih c s')

/-- **Adaptive `Q`-slot commitment-hiding hybrid identity:** for any keyed `Commitment.Scheme` `S`
and any key-dependent program `P` making at most `Q` commitment queries on every supported key,
the distinguishing advantage between all-`msg₀` and all-`msg₁` commitments equals `Q` times the
single-commitment hiding advantage of `slotHidingReduction S defaultMsg Q P`. -/
theorem adaptiveMultiCommit_hiding_eq (defaultMsg : Msg) {Q : ℕ}
    (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool)
    (hQ : ∀ k ∈ S.keyGen.eval.support, (P k).IsQueryBounded Q) :
    Experiment.advantage (multiCommitExperiment S P false) (multiCommitExperiment S P true) =
      (Q : ℝ≥0) * Experiment.advantage
        (S.hidingExperiment (slotHidingReduction S defaultMsg Q P) false)
        (S.hidingExperiment (slotHidingReduction S defaultMsg Q P) true) := by
  cases Q with
  | zero =>
    have heq : (multiCommitExperiment S P false).eval = (multiCommitExperiment S P true).eval := by
      ext res
      simp only [multiCommitExperiment, ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ S.keyGen.eval.support
      · rw [(hQ k hk).eval_run_eq_of_zero _ _]
      · rw [PMF.mem_support_iff, not_not] at hk
        rw [hk, zero_mul, zero_mul]
    simp only [Experiment.advantage, heq, Game.advantage_self, Nat.cast_zero, zero_mul]
  | succ q =>
    let H (i : ℕ) : PMF Bool := S.keyGen.eval.bind fun k => (multiCommitHybrid S k (P k) i).eval
    have h0 : H 0 = (multiCommitExperiment S P false).eval := by
      simp only [H, multiCommitExperiment, ProbComp.eval_bind,
        eval_multiCommitHybrid_eq S _ (b := false) rfl]
    have h1 : H (q + 1) = (multiCommitExperiment S P true).eval := by
      ext res
      simp only [H, multiCommitExperiment, ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ S.keyGen.eval.support
      · rw [eval_multiCommitHybrid_eq S k (b := true) (hQ k hk)]
      · rw [PMF.mem_support_iff, not_not] at hk
        rw [hk, zero_mul, zero_mul]
    have hhiding (b : Bool) : (S.hidingExperiment
        (slotHidingReduction S defaultMsg (q + 1) P) b).eval =
        (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
          H (if b then i.val + 1 else i.val) := by
      simp only [H, Scheme.hidingExperiment, slotHidingReduction, lrExperiment, ↓reduceIte,
        pmf_norm, ProbComp.eval_unifFin]
      pmf_swap with i k
      simpa only [pmf_norm] using eval_pauseAtSlot_resume S k defaultMsg (P k) i.val b
    have havg := Game.advantage_hybrid_average H (q + 1) (q + 1) le_rfl
    simp only [Fin.is_lt, ↓reduceIte] at havg
    simp only [Experiment.advantage, ← h0, ← h1, havg, hhiding false, hhiding true,
      Bool.false_eq_true, ↓reduceIte]

private example :
    let SKeyed : Scheme (Fin 2) (Fin 2) (Fin 2) Unit :=
      ⟨ProbComp.unifFin 1, fun k m => pure (if k = 0 then m else 0, ()),
        fun k m c _ => decide ((if k = 0 then m else 0) = c), ⟨0, 1, by decide⟩⟩
    let P2 : Fin 2 → ProbOracleComp (fun _ : MessagePair (Fin 2) => Fin 2) Bool := fun _ => do
      let c₁ ← ProbOracleComp.query ⟨0, 1⟩
      let c₂ ← ProbOracleComp.query ⟨0, c₁⟩
      return decide (c₁ = 1 ∧ c₂ = 1)
    let SPerf : Scheme Unit (Fin 2) (Fin 2) (Fin 2) :=
      ⟨pure (), fun _ m => (fun r => (m + r, r)) <$> ProbComp.unifFin 1,
        fun _ m c r => decide (m + r = c), ⟨0, 1, by decide⟩⟩
    let P1 : Unit → ProbOracleComp (fun _ : MessagePair (Fin 2) => Fin 2) Bool := fun _ => do
      let c ← ProbOracleComp.query ⟨0, 1⟩
      return decide (c = 1)
    Experiment.advantage (multiCommitExperiment SKeyed P2 false)
        (multiCommitExperiment SKeyed P2 true) = 1 / 2 ∧
    Experiment.advantage (SKeyed.hidingExperiment (slotHidingReduction SKeyed 0 2 P2) false)
        (SKeyed.hidingExperiment (slotHidingReduction SKeyed 0 2 P2) true) = 1 / 4 ∧
    Experiment.advantage (multiCommitExperiment SPerf P1 false)
        (multiCommitExperiment SPerf P1 true) = 0 := by
  intro SKeyed P2 SPerf P1
  have hqb2 : ∀ k ∈ SKeyed.keyGen.eval.support, (P2 k).IsQueryBounded 2 := fun _ _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure
  have hadv2 : Experiment.advantage (multiCommitExperiment SKeyed P2 false)
      (multiCommitExperiment SKeyed P2 true) = 1 / 2 := by
    have hfalse : (multiCommitExperiment SKeyed P2 false).eval = PMF.pure false := by
      simp only [multiCommitExperiment, SKeyed, P2, Scheme.commitment, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, MessagePair.select_false, pmf_norm,
        ProbComp.eval_unifFin, ite_self, show ((0 : Fin 2) = 1) = False by decide, and_self,
        decide_false, PMF.bind_const]
    have htrue : (multiCommitExperiment SKeyed P2 true).eval =
        (PMF.uniformOfFintype (Fin 2)).map fun k => decide (k = 0) := by
      simp only [multiCommitExperiment, SKeyed, P2, Scheme.commitment, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, MessagePair.select_true, pmf_norm,
        ProbComp.eval_unifFin]
      exact congrArg _ (funext fun k => by fin_cases k <;> rfl)
    apply NNReal.eq
    rw [Experiment.coe_advantage, hfalse, htrue, PMF.pure_apply, Bool.true_eq_false,
      ite_eq_right id, Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    norm_num
  have hred := adaptiveMultiCommit_hiding_eq SKeyed 0 P2 hqb2
  refine ⟨hadv2, ?_, ?_⟩
  · rw [hadv2] at hred
    have hred' : ((1 / 2 : ℝ≥0) : ℝ) = (2 : ℝ) *
        (Experiment.advantage (SKeyed.hidingExperiment (slotHidingReduction SKeyed 0 2 P2) false)
          (SKeyed.hidingExperiment (slotHidingReduction SKeyed 0 2 P2) true) : ℝ) := by
      exact_mod_cast hred
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hred'
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · have hqb1 : ∀ k ∈ SPerf.keyGen.eval.support, (P1 k).IsQueryBounded 1 := fun _ _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure
    rw [adaptiveMultiCommit_hiding_eq SPerf 0 P1 hqb1]
    have hperf : SPerf.PerfectlyHidingAt () := fun m₀ m₁ => by
      ext b
      fin_cases m₀ <;> fin_cases m₁ <;> fin_cases b <;>
        simp [Scheme.commitment, SPerf, pmf_norm, ProbComp.eval_unifFin, tsum_fintype,
          Fin.sum_univ_two, PMF.uniformOfFintype_apply]
    simpa only [Scheme.hidingExperiment, SPerf, Experiment.advantage, pmf_norm, Nat.cast_one,
      mul_zero] using congrArg ((1 : ℝ≥0) * ·)
      (Scheme.advantage_lrExperiment_eq_zero hperf (slotHidingReduction SPerf 0 1 P1))

end Cslib.Crypto.Commitment
