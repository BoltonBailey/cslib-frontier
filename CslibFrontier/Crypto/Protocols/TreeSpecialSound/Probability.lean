/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AFK22 Multi-Round Extraction Probability and Markov Truncation

Proves the multi-round tree-extraction success probability lower bound
`(ε - κ_tree) / (1 - κ_tree)` (`le_treeExtract_prob_exact`), additive product-form and
unconditional sum-form corollaries (`le_treeExtract_prob`, `le_treeExtract_prob_sum`), worst-case
Markov-truncated extraction bounds for budget-bounded `treeExtractBounded maxRuns`
(`le_treeExtract_truncated_prob`, `treeExtract_truncated_half_loss`) via
`CslibFrontier.Probability.PMF.Markov`, and constructive `RelaxedSpecialSound` composition
(`treeExtractWith`, `treeExtractWithBounded`, `treeExtractWith_sound`,
`treeExtractWithBounded_sound`, `treeExtractWithBounded_cost_le`,
`le_treeExtractWith_prob_exact`, `treeExtractWith_truncated_half_loss`) toward #12979.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver.acceptProb`: real-valued single-run
  acceptance probability of an interactive prover.
* `Cslib.Crypto.Protocols.TreeSpecialSound.retainProb`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.knowledgeErrorProd`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.knowledgeErrorSum`: survival factor
  `∏ (1 - (k_i - 1) / |Chal_i|)`, product-form knowledge error `κ_tree`, and additive union-bound
  knowledge error `∑ (k_i - 1) / |Chal_i|`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.MultiRoundProtocol`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.RelaxedSpecialSound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWithBounded`: protocol record, constructive
  relaxed special soundness, and unbounded / budget-bounded composed extractors.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_succ_true_iff`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_succ_prob_eq`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_detExtract_succ_prob`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_detExtract_pi_succ_prob`: 1-round exact success
  characterization, fixed-table probability bound, and product-distribution lower bound for
  `detExtract (k' + 1)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_prob_step`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtract_prob_exact`: one-round probability
  unfolding and multi-round exact extraction bound `(ε - κ_tree) / (1 - κ_tree) ≤ Pr[TreeFound]`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtract_prob`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtract_prob_sum`: additive product-form and
  unconditional sum-form extraction bounds.
* `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtract_truncated_prob`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_truncated_half_loss`: worst-case
  Markov-truncated bounds for `treeExtractBounded maxRuns` (`≥ ε - κ_tree - K / maxRuns` and
  half-loss `≥ (ε - κ_tree) / 2`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver.acceptProb_nonneg`,
  `.acceptProb_step_pure`, `.le_acceptProb_mask_round`: acceptance-probability nonnegativity,
  deterministic-message unfolding, and single-round rejection-sampling lower bound.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_sound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWithBounded_sound`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWithBounded_cost_le`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtractWith_prob_exact`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.le_treeExtractWith_prob_sum`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_cost_le`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_expected_runs_ennreal_le`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtractWith_truncated_half_loss`: constructive
  `RelaxedSpecialSound` composition.

## References

* [T. Attema, S. Fehr, and M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142; step toward #12979), Section 2.2 (printed/PDF pp. 8-10; Definition 7 on p. 9
  and knowledge-error Eqs. (1)-(2) on pp. 9-10), Section 3 (printed/PDF pp. 16-21; Figure 2 and
  Lemma 2 on pp. 17-19, and Lemma 3 on pp. 20-21), Section 6.1 (printed/PDF pp. 29-34;
  Proposition 2 on pp. 32-34 and Theorem 2 on p. 34), and Section 6.2 (Theorem 3, printed/PDF
  pp. 34-35).
* `CslibFrontier.Crypto.Protocols.TreeSpecialSound.ExpectedRuns`,
  `CslibFrontier.Probability.PMF.Markov`.
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ## 1. Prover Acceptance Probability and Knowledge Error -/

/-- Real-valued single-run acceptance probability of an interactive prover against `check`. -/
@[expose] noncomputable def InteractiveProver.acceptProb {Resp : Type}
    {rs : List RoundSpec} (P : InteractiveProver Resp rs)
    (check : AllMsgs rs → AllChals rs → Resp → Bool) : ℝ :=
  ((P.run.map fun (ms, cs, r) => check ms cs r) true).toReal

/-- One-round unfolding of `InteractiveProver.acceptProb`. -/
theorem InteractiveProver.acceptProb_step {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (InteractiveProver.step State first next).acceptProb check =
      ∑' p : hd.Msg × State, (first p).toReal *
        𝔼 c : hd.Chal, (next p.2 c).acceptProb fun ms cs r => check (p.1, ms) (c, cs) r := by
  classical
  have hrun : ((InteractiveProver.step State first next).run.map
      fun (ms, cs, r) => check ms cs r) =
      first.bind fun p => (PMF.uniformOfFintype hd.Chal).bind fun c =>
        (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r := by
    simp only [InteractiveProver.run, monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map]
    rfl
  rw [InteractiveProver.acceptProb, hrun, bind_apply_toReal_tsum]
  exact tsum_congr fun p => congrArg _ <|
    toReal_uniformOfFintype_bind_apply
      (fun c => (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r) true

/-- `InteractiveProver.acceptProb` is always nonnegative. -/
theorem InteractiveProver.acceptProb_nonneg {Resp : Type} {rs : List RoundSpec}
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    0 ≤ P.acceptProb check := ENNReal.toReal_nonneg

/-- `acceptProb` of a deterministic-message round equals the uniform expectation over challenges. -/
theorem InteractiveProver.acceptProb_step_pure {Resp : Type} {hd : RoundSpec}
    {tl : List RoundSpec} (msg : hd.Msg) (next : hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (InteractiveProver.step PUnit (PMF.pure (msg, PUnit.unit)) (fun _ c => next c)).acceptProb
      check =
      (∑ c : hd.Chal, (next c).acceptProb fun ms cs r => check (msg, ms) (c, cs) r) /
        (Fintype.card hd.Chal : ℝ) := by
  rw [InteractiveProver.acceptProb_step, tsum_eq_single (msg, PUnit.unit)]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Fintype.expect_eq_sum_div_card]
  · intro p hp
    rw [PMF.pure_apply, ite_eq_right hp, ENNReal.toReal_zero, zero_mul]

private theorem le_mask_round_fixed_chal {Y Z : Type} (maskDist : PMF Y)
    (resp : Y → PMF (Option Z)) (ok : Y → Option Z → Bool) {εAbort : ℝ}
    (hAcc : ∀ y z, some z ∈ (resp y).support → ok y (some z) = true)
    (hAbort : ((maskDist.bind resp) none).toReal ≤ εAbort) :
    1 - εAbort ≤ ((maskDist.bind fun y => (resp y).map (ok y)) true).toReal := by
  let q := maskDist.bind resp
  have hmap : (q.map Option.isSome) true ≤ (maskDist.bind fun y => (resp y).map (ok y)) true := by
    simp only [q, PMF.map_bind, PMF.bind_apply]
    refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun oz => ?_
    by_cases hmem : oz ∈ (resp y).support
    · cases oz with
      | none => simp only [Option.isSome_none, Bool.true_eq_false, ↓reduceIte]; exact zero_le
      | some z => simp only [Option.isSome_some, hAcc y z hmem, ↓reduceIte, le_refl]
    · simp only [(PMF.apply_eq_zero_iff _ _).mpr hmem, ite_self, le_refl]
  have hfalse : (q.map Option.isSome) false = q none := by
    rw [PMF.map_apply, tsum_eq_single none]
    · simp only [Option.isSome_none, ↓reduceIte]
    · rintro (_ | z) hz
      · exact absurd rfl hz
      · simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
  have htot := Probability.PMF.apply_true_add_apply_false (q.map Option.isSome)
  rw [hfalse] at htot
  have hge : 1 - q none ≤ (maskDist.bind fun y => (resp y).map (ok y)) true :=
    (ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) htot).symm.trans_le hmap
  have hqle : q none ≤ 1 := PMF.coe_le_one q none
  have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
  ennreal_to_real at htr
  linarith [hAbort]

/-- `acceptProb` for a single-round `Option`-valued rejection-sampling prover when every `some z`
in the support of `resp y c` passes `check` and `Pr[none] ≤ εAbort` for every challenge `c`. -/
theorem InteractiveProver.le_acceptProb_mask_round {Msg C Z : Type}
    [Fintype C] [Nonempty C] [DecidableEq C]
    {Y : Type} {maskDist : PMF Y} (mkMsg : Y → Msg) {resp : Y → C → PMF (Option Z)}
    {check : AllMsgs [⟨Msg, C⟩] → AllChals [⟨Msg, C⟩] → Option Z → Bool} {εAbort : ℝ}
    (hAcc : ∀ y c z, some z ∈ (resp y c).support →
      check (mkMsg y, PUnit.unit) (c, PUnit.unit) (some z) = true)
    (hAbort : ∀ c : C, ((maskDist.bind fun y => resp y c) none).toReal ≤ εAbort) :
    max 0 (1 - εAbort) ≤
      (InteractiveProver.step (hd := ⟨Msg, C⟩) Y (maskDist.map fun y => (mkMsg y, y))
        (fun y c => .done (resp y c))).acceptProb check := by
  let P : InteractiveProver (Option Z) [⟨Msg, C⟩] :=
    .step Y (maskDist.map fun y => (mkMsg y, y)) (fun y c => .done (resp y c))
  refine max_le (P.acceptProb_nonneg check) ?_
  have hswap : (P.run.map fun (ms, cs, r) => check ms cs r) =
      (PMF.uniformOfFintype C).bind fun c => maskDist.bind fun y =>
        (resp y c).map fun oz => check (mkMsg y, PUnit.unit) (c, PUnit.unit) oz := by
    rw [P.run_eq_allChalsUniform_bind_runOnChals]
    change (((PMF.uniformOfFintype C).bind fun c =>
        (PMF.pure PUnit.unit).map fun cs => (c, cs)).bind fun ccs =>
          ((maskDist.map fun y => (mkMsg y, y)).bind fun my =>
            ((resp my.2 ccs.1).map fun r => (PUnit.unit, r)).map fun mr => ((my.1, mr.1), mr.2)).map
              fun mr => (mr.1, ccs, mr.2)).map (fun (ms, cs, r) => check ms cs r) = _
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [InteractiveProver.acceptProb, hswap, toReal_uniformOfFintype_bind_apply,
    Fintype.expect_eq_sum_div_card]
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hC, mul_comm]
  calc (Fintype.card C : ℝ) * (1 - εAbort) = ∑ _c : C, (1 - εAbort) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ =>
        le_mask_round_fixed_chal maskDist (fun y => resp y c)
          (fun y oz => check (mkMsg y, PUnit.unit) (c, PUnit.unit) oz)
          (fun y z hz => hAcc y c z hz) (hAbort c)

/-- Multiplicative survival factor `∏ (1 - (k_i - 1) / |Chal_i|)`. -/
@[expose] noncomputable def retainProb : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 1
  | _, [] => 1
  | hd :: tl, k :: rest =>
    (1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal) * retainProb tl rest

/-- Product-form knowledge error `κ_tree := 1 - ∏ (1 - (k_i - 1) / |Chal_i|)`. -/
@[expose] noncomputable def knowledgeErrorProd (rs : List RoundSpec) (ks : List ℕ) : ℝ :=
  1 - retainProb rs ks

/-- Additive union-bound knowledge error `∑ (k_i - 1) / |Chal_i|`. -/
@[expose] noncomputable def knowledgeErrorSum : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | hd :: tl, k :: rest =>
    ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal + knowledgeErrorSum tl rest

/-- `retainProb rs ks` is strictly positive whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_pos : ∀ {rs : List RoundSpec} {ks : List ℕ},
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → 0 < retainProb rs ks
  | [], _, _ => by simp only [retainProb, zero_lt_one]
  | _ :: _, [], _ => by simp only [retainProb, zero_lt_one]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have hhd : k ≤ Fintype.card hd.Chal :=
      h (hd, k) (by simp only [List.zip_cons_cons, List.mem_cons, true_or])
    have hN : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
    have hk : ((k - 1 : ℕ) : ℝ) < Fintype.card hd.Chal := by
      cases k with
      | zero => simpa only [Nat.zero_sub, Nat.cast_zero] using hN
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hhd
    exact mul_pos (sub_pos.mpr ((div_lt_one hN).mpr hk))
      (retainProb_pos fun rk hrk =>
        h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true]))

/-- `retainProb rs ks` is at most `1` whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_le_one : ∀ {rs : List RoundSpec} {ks : List ℕ},
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → retainProb rs ks ≤ 1
  | [], _, _ => by simp only [retainProb, le_refl]
  | _ :: _, [], _ => by simp only [retainProb, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have htlB : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal := fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl := retainProb_le_one htlB
    have htl0 := retainProb_pos htlB
    have hdiv : 0 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by positivity
    nlinarith

/-- The product-form knowledge error `1 - ∏ (1 - (k_i - 1) / N_i)` is bounded above by the sum
`∑ (k_i - 1) / N_i` whenever `k_i ≤ N_i`. -/
theorem knowledgeErrorProd_le_sum : ∀ {rs : List RoundSpec} {ks : List ℕ},
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) →
      knowledgeErrorProd rs ks ≤ knowledgeErrorSum rs ks
  | [], _, _ => by simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | _ :: _, [], _ => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum]
    have htlB : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal := fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl_pos := retainProb_pos htlB
    have htl_le := retainProb_le_one htlB
    have ih := knowledgeErrorProd_le_sum htlB
    simp only [knowledgeErrorProd] at ih
    have hhd : 0 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by positivity
    nlinarith

/-! ## 2. 1-Round Deterministic Extraction Lower Bound -/

private theorem detScan_true_iff {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ∀ (need : ℕ) (cs : List C) (cost : ℕ),
      (detScan ω need cs cost).1 = true ↔ need ≤ cs.countP (fun c => (ω c).1)
  | 0, _, _ => by simp only [detScan, Nat.zero_le]
  | _ + 1, [], _ => by
    simp only [detScan, Bool.false_eq_true, List.countP_nil, false_iff]
    omega
  | need' + 1, c :: cs', cost => by
    simp only [detScan, List.countP_cons]
    cases hc : (ω c).1 with
    | true =>
      simp only [↓reduceIte, detScan_true_iff, Nat.add_le_add_iff_right]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, detScan_true_iff]

/-- Exact success characterization of `detExtract (k' + 1) ω π`: it succeeds iff the first
challenge `π 0` succeeds and at least `k' + 1` challenges succeed in total. -/
theorem detExtract_succ_true_iff {C : Type} [Fintype C] [Nonempty C]
    {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) :
    (detExtract (k' + 1) ω π).1 = true ↔
      (ω (π ⟨0, Fintype.card_pos⟩)).1 = true ∧
        k' + 1 ≤ (Finset.univ.filter fun c : C => (ω c).1 = true).card := by
  classical
  let c0 := π ⟨0, Fintype.card_pos⟩
  have hHead : List.ofFn π = c0 :: (List.ofFn π).tail := by
    have hne : List.ofFn π ≠ [] := List.ofFn_eq_nil_iff.not.mpr Fintype.card_ne_zero
    have h0 : (List.ofFn π).head hne = c0 := by
      rw [List.head_eq_getElem, List.getElem_ofFn]
    exact h0 ▸ (List.cons_head_tail hne).symm
  have hCountEq : (List.ofFn π).countP (fun c => (ω c).1) =
      (Finset.univ.filter fun c : C => (ω c).1 = true).card := by
    rw [List.countP_ofFn]
    exact Finset.card_equiv π fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [detExtract]
  cases h0 : (ω c0).1 with
  | false =>
    simp only [c0] at h0
    simp only [Bool.false_eq_true, ↓reduceIte, false_and]
  | true =>
    simp only [c0] at h0
    simp only [↓reduceIte, detScan_true_iff, true_and]
    rw [← hCountEq, hHead, List.countP_cons, h0]
    simp only [List.tail_cons, ↓reduceIte, Nat.add_le_add_iff_right]

private theorem equiv_eval_zero_uniform (C : Type) [Fintype C] [Nonempty C] [DecidableEq C] :
    (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ ⟨(Fintype.equivFin C).symm⟩).map
        (fun π => π ⟨0, Fintype.card_pos⟩) =
      PMF.uniformOfFintype C := by
  let _ : Nonempty (Fin (Fintype.card C) ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  refine (uniformOfFintype_map_eq_uniformOfFinset_of_equiv
    (fun π : Fin (Fintype.card C) ≃ C => π ⟨0, Fintype.card_pos⟩)
    Finset.univ Finset.univ_nonempty (fun _ => Finset.mem_univ _) fun c₁ _ c₂ _ =>
      ⟨Equiv.equivCongr (Equiv.refl _) (Equiv.swap c₁ c₂), fun π => by
        simp only [Equiv.equivCongr_apply_apply, Equiv.refl_symm, Equiv.refl_apply,
          Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]⟩).trans ?_
  ext c
  simp only [PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte, Finset.card_univ,
    PMF.uniformOfFintype_apply]

/-- Exact success probability of `detExtract (k' + 1) ω π` over uniform `π`. -/
theorem detExtract_succ_prob_eq {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) :
    (((@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
        ⟨(Fintype.equivFin C).symm⟩).map fun π => (detExtract (k' + 1) ω π).1) true).toReal =
      if k' + 1 ≤ (Finset.univ.filter fun c : C => (ω c).1 = true).card then
        ((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / Fintype.card C
      else 0 := by
  classical
  let hNon : Nonempty (Fin (Fintype.card C) ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  let uPerm := @PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ hNon
  let g := (Finset.univ.filter fun c : C => (ω c).1 = true).card
  by_cases hg : k' + 1 ≤ g
  · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
    have hFun : (fun π : Fin (Fintype.card C) ≃ C => (detExtract (k' + 1) ω π).1) =
        fun π => (ω (π ⟨0, Fintype.card_pos⟩)).1 := funext fun π =>
      Bool.eq_iff_iff.mpr ((detExtract_succ_true_iff k' ω π).trans
        (and_iff_left (by simpa only [g] using hg)))
    have hDist : uPerm.map (fun π => (detExtract (k' + 1) ω π).1) =
        (PMF.uniformOfFintype C).map fun c => (ω c).1 := by
      rw [hFun, ← Function.comp_def (fun c => (ω c).1), ← PMF.map_comp, equiv_eval_zero_uniform]
    rw [hDist, toReal_uniformOfFintype_map_apply_true, Finset.dens, NNRat.cast_div,
      NNRat.cast_natCast, NNRat.cast_natCast]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
    have hZero : (uPerm.map fun π => (detExtract (k' + 1) ω π).1) true = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun π _ => ?_
      split_ifs with hEq
      · exact absurd ((detExtract_succ_true_iff k' ω π).mp hEq.symm).2 hg
      · rfl
    rw [hZero, ENNReal.toReal_zero]

/-- 1-round quantitative bound for `detExtract`: `(g/|C| - k'/|C|) / (1 - k'/|C|) ≤ Pr`. -/
theorem le_detExtract_succ_prob {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M k' : ℕ} (hk : k' + 1 ≤ Fintype.card C) (ω : C → Bool × Fin (M + 1)) :
    (((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / Fintype.card C -
        (k' : ℝ) / Fintype.card C) / (1 - (k' : ℝ) / Fintype.card C) ≤
      (((@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
          ⟨(Fintype.equivFin C).symm⟩).map fun π => (detExtract (k' + 1) ω π).1) true).toReal := by
  rw [detExtract_succ_prob_eq]
  let g := (Finset.univ.filter fun c : C => (ω c).1 = true).card
  let N : ℝ := Fintype.card C
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hkLtN : (k' : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
  have hDenPos : 0 < 1 - (k' : ℝ) / N := sub_pos.mpr ((div_lt_one hNpos).mpr hkLtN)
  by_cases hg : k' + 1 ≤ g
  · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
    have hgLeN : (g : ℝ) ≤ N := by
      dsimp only [g, N]
      exact_mod_cast (Finset.card_filter_le Finset.univ _)
    have hSimp : ((g : ℝ) / N - (k' : ℝ) / N) / (1 - (k' : ℝ) / N) =
        ((g : ℝ) - k') / (N - k') := by
      have hNne : N ≠ 0 := hNpos.ne'
      have hDne : (N - (k' : ℝ)) ≠ 0 := sub_ne_zero.mpr hkLtN.ne'
      field_simp
    rw [hSimp, div_le_div_iff₀ (sub_pos.mpr hkLtN) hNpos]
    nlinarith [show (0 : ℝ) ≤ k' from Nat.cast_nonneg k']
  · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
    have hgLeK : (g : ℝ) ≤ k' := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_not_ge hg)
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (div_le_div_of_nonneg_right hgLeK hNpos.le)) hDenPos.le

/-- 1-round product-distribution lower bound for `detExtract`: over independent per-challenge
summaries `ω ← PMF.pi pSub` and uniform permutation `π`, the success probability is at least
`(𝔼 c, Pr[(pSub c).1 = true] - k'/|C|) / (1 - k'/|C|)`. -/
theorem le_detExtract_pi_succ_prob {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M k' : ℕ} (hk : k' + 1 ≤ Fintype.card C) (pSub : C → PMF (Bool × Fin (M + 1))) :
    ((𝔼 c : C, ((pSub c).map Prod.fst true).toReal) - (k' : ℝ) / Fintype.card C) /
        (1 - (k' : ℝ) / Fintype.card C) ≤
      (((Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
            ⟨(Fintype.equivFin C).symm⟩).map fun π => detExtract (k' + 1) ω π).map
          Prod.fst true).toReal := by
  classical
  let N : ℝ := Fintype.card C
  let uPerm := @PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ ⟨(Fintype.equivFin C).symm⟩
  let gFun : (C → Bool × Fin (M + 1)) → ℝ := fun ω =>
    ((Finset.univ.filter fun c : C => (ω c).1 = true).card : ℝ) / N
  have hAvg : (∑ ω, (Probability.PMF.pi pSub ω).toReal * gFun ω) =
      𝔼 c : C, ((pSub c).map Prod.fst true).toReal := by
    have hRew : (fun ω : C → Bool × Fin (M + 1) => (Probability.PMF.pi pSub ω).toReal * gFun ω) =
        fun ω => (1 / N) * ((Probability.PMF.pi pSub ω).toReal *
          ∑ c : C, if (ω c).1 = true then (1 : ℝ) else 0) := funext fun ω => by
      simp only [gFun, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      ring
    rw [hRew, ← Finset.mul_sum,
      sum_pi_mul_sum (p := pSub) (score := fun (_ : C) (a : Bool × Fin (M + 1)) =>
        if a.1 = true then (1 : ℝ) else 0),
      Fintype.expect_eq_sum_div_card]
    have hEach : ∀ c : C,
        (∑ a : Bool × Fin (M + 1), (pSub c a).toReal * if a.1 = true then (1 : ℝ) else 0) =
          ((pSub c).map Prod.fst true).toReal := fun c => by
      rw [← sum_map_mul (pSub c) Prod.fst (fun b : Bool => if b = true then (1 : ℝ) else 0),
        Fintype.sum_bool]
      simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
    simp_rw [hEach]
    ring
  have hBindEq : (((Probability.PMF.pi pSub).bind fun ω =>
        uPerm.map fun π => detExtract (k' + 1) ω π).map Prod.fst true).toReal =
      ∑ ω, (Probability.PMF.pi pSub ω).toReal *
        ((uPerm.map fun π => (detExtract (k' + 1) ω π).1) true).toReal := by
    rw [PMF.map_bind, bind_apply_toReal]
    exact Finset.sum_congr rfl fun ω _ => by rw [PMF.map_comp]; rfl
  rw [← hAvg, hBindEq]
  calc
    ((∑ ω, (Probability.PMF.pi pSub ω).toReal * gFun ω) - (k' : ℝ) / N) /
        (1 - (k' : ℝ) / N)
      = -((k' : ℝ) / N) / (1 - (k' : ℝ) / N) +
          (1 - (k' : ℝ) / N)⁻¹ * ∑ ω, (Probability.PMF.pi pSub ω).toReal * gFun ω := by ring
    _ = ∑ ω, (Probability.PMF.pi pSub ω).toReal *
          (-((k' : ℝ) / N) / (1 - (k' : ℝ) / N) + (1 - (k' : ℝ) / N)⁻¹ * gFun ω) :=
        (sum_affine _ _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        ((by ring : -((k' : ℝ) / N) / (1 - (k' : ℝ) / N) + (1 - (k' : ℝ) / N)⁻¹ * gFun ω =
            (gFun ω - (k' : ℝ) / N) / (1 - (k' : ℝ) / N)) ▸
          le_detExtract_succ_prob hk ω) ENNReal.toReal_nonneg

/-! ## 3. Multi-Round Exact, Additive, and Markov-Truncated Extraction Theorems -/

private theorem retainProb_cons_sub_div {hd : RoundSpec} {tl : List RoundSpec}
    (k' : ℕ) (rest : List ℕ) (hBoundHd : k' + 1 ≤ Fintype.card hd.Chal)
    (hBoundsTl : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal) (e : ℝ) :
    (e - knowledgeErrorProd (hd :: tl) ((k' + 1) :: rest)) /
        retainProb (hd :: tl) ((k' + 1) :: rest) =
      ((e - knowledgeErrorProd tl rest) / retainProb tl rest -
          (k' : ℝ) / Fintype.card hd.Chal) /
        (1 - (k' : ℝ) / Fintype.card hd.Chal) := by
  have hNpos : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
  have hkLtN : (k' : ℝ) < Fintype.card hd.Chal := by
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hBoundHd
  have hRne : retainProb tl rest ≠ 0 := (retainProb_pos hBoundsTl).ne'
  have hFne : (1 - (k' : ℝ) / Fintype.card hd.Chal) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hNpos).mpr hkLtN)).ne'
  simp only [knowledgeErrorProd, retainProb, Nat.add_sub_cancel]
  field_simp
  ring

/-- One-round unfolding of the tree-extraction success probability in terms of `detExtract`. -/
theorem treeExtract_prob_step {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {k' : ℕ} {rest : List ℕ} (hLen : ((k' + 1) :: rest).length = (hd :: tl).length)
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    ((treeExtract hLen (.step State first next) check).map (fun x => x.1.isSome) true).toReal =
      ∑' p : hd.Msg × State, (first p).toReal *
        (((Probability.PMF.pi fun c : hd.Chal =>
          (treeExtract (Nat.succ.inj hLen) (next p.2 c)
            fun ms cs r => check (p.1, ms) (c, cs) r).map (summary (maxExtractRuns tl))).bind
          fun ω => (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _
            ⟨(Fintype.equivFin hd.Chal).symm⟩).map fun π => detExtract (k' + 1) ω π).map
          Prod.fst true).toReal := by
  have hMap : (treeExtract hLen (.step State first next) check).map (fun x => x.1.isSome) =
      ((treeExtract hLen (.step State first next) check).map fun x => (x.1.isSome, x.2)).map
        Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hMap, treeExtract_round_map_eq_detExtract (Nat.succ.inj hLen) first next check, PMF.map_bind,
    bind_apply_toReal_tsum]

/-- **Exact multi-round extraction probability theorem**: under `k_i ≤ |Chal_i|`, `treeExtract`
recovers an accepting `(k_1, ..., k_μ)` transcript tree with probability at least
`(ε - κ_tree) / (1 - κ_tree)`, where `κ_tree = 1 - ∏ (1 - (k_i - 1) / |Chal_i|)`. -/
theorem le_treeExtract_prob_exact {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length),
      (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) →
      ∀ (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool),
        (P.acceptProb check - knowledgeErrorProd rs ks) / retainProb rs ks ≤
          ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal
  | [], [], _, _, .done resp, check => by
    simp only [knowledgeErrorProd, retainProb, sub_self, sub_zero, div_one,
      InteractiveProver.acceptProb, InteractiveProver.run, treeExtract_done, PMF.map_comp,
      Function.comp_def]
    refine le_of_eq (congrArg (fun f => ((resp.map f) true).toReal) (funext fun x => by
      cases check PUnit.unit PUnit.unit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some]))
  | hd :: tl, 0 :: rest, hLen, hBounds, .step State first next, check => by
    have hAcc : (InteractiveProver.step State first next).acceptProb check ≤ 1 :=
      toReal_apply_le_one _ _
    simp only [treeExtract_zero, PMF.map_comp, Function.comp_def, Option.isSome_some, PMF.map_apply,
      ↓reduceIte, PMF.tsum_coe, ENNReal.toReal_one]
    rw [div_le_one (retainProb_pos hBounds), knowledgeErrorProd]
    linarith
  | hd :: tl, (k' + 1) :: rest, hLen, hBounds, .step State first next, check => by
    classical
    have hLenTl : rest.length = tl.length := Nat.succ.inj hLen
    have hBoundHd : k' + 1 ≤ Fintype.card hd.Chal := hBounds (hd, k' + 1) List.mem_cons_self
    have hBoundsTl : ∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal := fun rk hrk =>
      hBounds rk (List.mem_cons_of_mem _ hrk)
    have hNpos : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
    have hFacPos : 0 < 1 - (k' : ℝ) / Fintype.card hd.Chal := sub_pos.mpr ((div_lt_one hNpos).mpr
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hBoundHd))
    let chk (p : hd.Msg × State) (c : hd.Chal) ms cs r := check (p.1, ms) (c, cs) r
    let sub p c := treeExtract hLenTl (next p.2 c) (chk p c)
    let expFn p : ℝ := 𝔼 c : hd.Chal, (next p.2 c).acceptProb (chk p c)
    have hExpSumm : Summable fun p => (first p).toReal * expFn p :=
      ((summable_toReal first).mul_right 1).of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg <|
          Finset.expect_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (fun p => mul_le_mul_of_nonneg_left
          ((Finset.expect_le_expect fun _ _ => toReal_apply_le_one _ _).trans_eq
            (Finset.expect_const Finset.univ_nonempty _))
          ENNReal.toReal_nonneg)
    rw [div_le_iff₀ (retainProb_pos hBounds), sub_le_iff_le_add', treeExtract_prob_step,
      InteractiveProver.acceptProb_step, mul_comm _ (retainProb _ _)]
    refine tsum_toReal_mul_le_affine_of_support first hExpSumm
      (((summable_toReal first).mul_right 1).of_nonneg_of_le
        (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun _ => mul_le_mul_of_nonneg_left (toReal_apply_le_one _ _) ENNReal.toReal_nonneg))
      fun p _ => ?_
    rw [← sub_le_iff_le_add', mul_comm (retainProb _ _), ← div_le_iff₀ (retainProb_pos hBounds),
      retainProb_cons_sub_div k' rest hBoundHd hBoundsTl]
    have hSub : (expFn p - knowledgeErrorProd tl rest) / retainProb tl rest ≤
        𝔼 c : hd.Chal, ((sub p c).map (fun x => x.1.isSome) true).toReal := by
      dsimp only [expFn]
      rw [div_le_iff₀ (retainProb_pos hBoundsTl), sub_le_iff_le_add',
        Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_le_iff₀ hNpos,
        add_mul, mul_comm _ (retainProb tl rest), mul_assoc, div_mul_cancel₀ _ hNpos.ne',
        mul_comm (knowledgeErrorProd tl rest)]
      have hSum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        (sub_le_iff_le_add'.mp <| (div_le_iff₀ (retainProb_pos hBoundsTl)).mp <|
          le_treeExtract_prob_exact hLenTl hBoundsTl (next p.2 c) (chk p c))
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, mul_comm _ (retainProb tl rest)] using hSum
    refine (div_le_div_of_nonneg_right (sub_le_sub_right hSub _) hFacPos.le).trans ?_
    simpa only [sub, PMF.map_comp, Function.comp_def, summary] using
      le_detExtract_pi_succ_prob hBoundHd fun c =>
        (sub p c).map (summary (maxExtractRuns tl))

/-- **Additive product-form extraction lower bound**: under `k_i ≤ |Chal_i|`,
`ε - κ_tree ≤ Pr[TreeFound]`. -/
theorem le_treeExtract_prob {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    P.acceptProb check - knowledgeErrorProd rs ks ≤
      ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal := by
  have hRPos : 0 < retainProb rs ks := retainProb_pos hBounds
  have hRLe : retainProb rs ks ≤ 1 := retainProb_le_one hBounds
  by_cases hPos : 0 ≤ P.acceptProb check - knowledgeErrorProd rs ks
  · exact ((le_div_iff₀ hRPos).mpr (by nlinarith)).trans
      (le_treeExtract_prob_exact hLen hBounds P check)
  · exact (le_of_not_ge hPos).trans ENNReal.toReal_nonneg

private theorem one_le_knowledgeErrorSum_of_not_le :
    ∀ {rs : List RoundSpec} {ks : List ℕ},
      ¬ (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → 1 ≤ knowledgeErrorSum rs ks
  | [], _, h => absurd (fun _ hmem => by simp only [List.zip_nil_left, List.not_mem_nil] at hmem) h
  | _ :: _, [], h => absurd (fun _ hmem => by
      simp only [List.zip_nil_right, List.not_mem_nil] at hmem) h
  | hd :: tl, k :: rest, h => by
    simp only [knowledgeErrorSum]
    by_cases hhd : k ≤ Fintype.card hd.Chal
    · have htl : ¬ (∀ rk ∈ tl.zip rest, rk.2 ≤ Fintype.card rk.1.Chal) := fun ht =>
        h fun rk hrk => by
          rcases List.mem_cons.mp (by simpa only [List.zip_cons_cons] using hrk) with rfl | hrk'
          · exact hhd
          · exact ht rk hrk'
      linarith [one_le_knowledgeErrorSum_of_not_le htl,
        show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal by positivity]
    · have hOne : 1 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal :=
        (one_le_div (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (by exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hhd))
      have hTlNonneg : 0 ≤ knowledgeErrorSum tl rest := by
        clear h hhd hOne
        induction tl generalizing rest with
        | nil => simp only [knowledgeErrorSum, le_refl]
        | cons _ _ ih =>
          cases rest with
          | nil => simp only [knowledgeErrorSum, le_refl]
          | cons _ _ => simp only [knowledgeErrorSum]; exact add_nonneg (by positivity) (ih _)
      linarith

/-- **Unconditional additive extraction lower bound**: for arbitrary `(k_1, ..., k_μ)` (no
`k_i ≤ |Chal_i|` hypothesis required), `ε - ∑ (k_i - 1) / |Chal_i| ≤ Pr[TreeFound]`. -/
theorem le_treeExtract_prob_sum {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    P.acceptProb check - knowledgeErrorSum rs ks ≤
      ((treeExtract hLen P check).map (fun x => x.1.isSome) true).toReal := by
  by_cases hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal
  · linarith [knowledgeErrorProd_le_sum hBounds, le_treeExtract_prob hLen hBounds P check]
  · have hGe1 := one_le_knowledgeErrorSum_of_not_le hBounds
    have hAccLe : P.acceptProb check ≤ 1 := toReal_apply_le_one _ _
    exact (show P.acceptProb check - knowledgeErrorSum rs ks ≤ 0 by linarith).trans
      ENNReal.toReal_nonneg

private theorem le_treeExtract_prob_outerMeasure {Resp : Type} {rs : List RoundSpec}
    {ks : List ℕ} (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    P.acceptProb check - knowledgeErrorProd rs ks ≤
      ((treeExtract hLen P check).toOuterMeasure {out | out.1.isSome = true}).toReal := by
  have hEq : ((treeExtract hLen P check).map fun x => x.1.isSome) true =
      (treeExtract hLen P check).toOuterMeasure {out | out.1.isSome = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [← hEq]
  exact le_treeExtract_prob hLen hBounds P check

/-- **Markov-truncated worst-case extraction bound**: running the budget-bounded extractor
`treeExtractBounded maxRuns` (which aborts with `none` after at most `maxRuns` leaf calls) at
hard run ceiling `1 ≤ maxRuns` yields an accepting transcript tree with probability at least
`(ε - κ_tree) - K / maxRuns` (`K = ks.prod`). -/
theorem le_treeExtract_truncated_prob {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool)
    {maxRuns : ℕ} (hM : 1 ≤ maxRuns) :
    P.acceptProb check - knowledgeErrorProd rs ks - (ks.prod : ℝ) / maxRuns ≤
      ((treeExtractBounded maxRuns hLen P check).map (fun x => x.1.isSome) true).toReal := by
  rw [treeExtractBounded_prob_eq]
  have hS := le_treeExtract_prob_outerMeasure hLen hBounds P check
  have hMarkov := markov_truncation_nat_toReal (treeExtract hLen P check)
    {out | out.1.isSome = true} (summable_treeExtract_runs hLen P check)
    (treeExtract_expected_runs_le hLen P check) hM
  have hSet : {out | out.1.isSome = true} ∩ {i | i.2 ≤ maxRuns} =
      {out : Option (TranscriptTree Resp rs ks) × ℕ | out.1.isSome = true ∧ out.2 ≤ maxRuns} := rfl
  rw [hSet] at hMarkov
  linarith

/-- **Half-loss Markov truncation corollary**: choosing `maxRuns ≥ 2 * K / ε` (for
`ε := P.acceptProb check - κ_tree > 0`) achieves worst-case extraction probability at least
`ε / 2` with the budget-bounded extractor `treeExtractBounded maxRuns`. -/
theorem treeExtract_truncated_half_loss {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length)
    (hBounds : ∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool)
    (hε0 : 0 < P.acceptProb check - knowledgeErrorProd rs ks)
    {maxRuns : ℕ}
    (hcap : 2 * (ks.prod : ℝ) / (P.acceptProb check - knowledgeErrorProd rs ks) ≤ maxRuns) :
    (P.acceptProb check - knowledgeErrorProd rs ks) / 2 ≤
      ((treeExtractBounded maxRuns hLen P check).map (fun x => x.1.isSome) true).toReal := by
  rw [treeExtractBounded_prob_eq]
  exact markov_truncation_half_loss (treeExtract hLen P check) {out | out.1.isSome = true}
    (summable_treeExtract_runs hLen P check) hε0
    (le_treeExtract_prob_outerMeasure hLen hBounds P check)
    (treeExtract_expected_runs_le hLen P check) hcap

/-! ## 4. Constructive `RelaxedSpecialSound` Composition -/

/-- A `μ`-round public-coin interactive protocol on instances `X`. -/
structure MultiRoundProtocol (X : Type) where
  /-- Sequence of public-coin rounds. -/
  rounds : List RoundSpec
  /-- Final prover response type after all challenges. -/
  Resp : Type
  /-- Deterministic verification predicate on `(instance, messages, challenges, response)`. -/
  verify : X → AllMsgs rounds → AllChals rounds → Resp → Bool

/-- Constructive relaxed `ks`-tree special soundness with explicit extractor
`extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad`: every accepting tree
yields either a witness `w` for `R x w` (`.inl w`) or a break `b` for `B x b` (`.inr b`). -/
@[expose] def RelaxedSpecialSound {X W Bad : Type} (R : X → W → Prop) (B : X → Bad → Prop)
    (proto : MultiRoundProtocol X) (ks : List ℕ)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad) : Prop :=
  ∀ (x : X) (t : TranscriptTree proto.Resp proto.rounds ks),
    t.AllAccept (proto.verify x) →
      match extract x t with
      | .inl w => R x w
      | .inr b => B x b

/-- Run `treeExtract` and apply constructive `extract : X → TranscriptTree ... → W ⊕ Bad`. -/
@[expose] noncomputable def treeExtractWith {X W Bad : Type} (proto : MultiRoundProtocol X)
    {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) : PMF (Option (W ⊕ Bad) × ℕ) :=
  (treeExtract hLen P (proto.verify x)).map fun (ot, cost) => (ot.map (extract x), cost)

/-- **Constructive relaxed special-soundness composition**: any `(some res, cost)` in the support
of `treeExtractWith` yields either a witness `w` with `R x w` or a break `b` with `B x b`. -/
theorem treeExtractWith_sound {X W Bad : Type} {R : X → W → Prop} {B : X → Bad → Prop}
    {proto : MultiRoundProtocol X} {ks : List ℕ} {hLen : ks.length = proto.rounds.length}
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad}
    (hRel : RelaxedSpecialSound R B proto ks extract)
    {x : X} {P : InteractiveProver proto.Resp proto.rounds}
    {res : W ⊕ Bad} {cost : ℕ}
    (hw : (some res, cost) ∈ (treeExtractWith proto hLen extract x P).support) :
    match res with
    | .inl w => R x w
    | .inr b => B x b := by
  simp only [treeExtractWith, PMF.mem_support_map_iff] at hw
  obtain ⟨⟨ot, _⟩, hSupp, hEq⟩ := hw
  obtain ⟨hOpt, _⟩ := Prod.mk.inj hEq
  cases ot with
  | none => cases hOpt
  | some t =>
    simp only [Option.map_some, Option.some.injEq] at hOpt
    have h := hRel x t (treeExtract_sound hSupp)
    cases res with
    | inl w => rw [hOpt] at h; exact h
    | inr b => rw [hOpt] at h; exact h

private theorem treeExtractWith_map_isSome {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    (treeExtractWith proto hLen extract x P).map (fun r => r.1.isSome) =
      (treeExtract hLen P (proto.verify x)).map (fun r => r.1.isSome) := by
  rw [treeExtractWith, PMF.map_comp]
  exact congrArg (fun f => PMF.map f (treeExtract hLen P (proto.verify x)))
    (funext fun ⟨ot, _⟩ => by cases ot <;> rfl)

/-- **Exact advantage bound for `treeExtractWith`**: `treeExtractWith` succeeds with probability at
least `(ε - κ_tree) / (1 - κ_tree)`. -/
theorem le_treeExtractWith_prob_exact {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (hBounds : ∀ rk ∈ proto.rounds.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) /
      (1 - knowledgeErrorProd proto.rounds ks) ≤
      ((treeExtractWith proto hLen extract x P).map (fun r => r.1.isSome) true).toReal := by
  rw [treeExtractWith_map_isSome, show 1 - knowledgeErrorProd proto.rounds ks =
    retainProb proto.rounds ks by simp only [knowledgeErrorProd, sub_sub_cancel]]
  exact le_treeExtract_prob_exact hLen hBounds P (proto.verify x)

/-- **Unconditional additive union-bound advantage for `treeExtractWith`**: `treeExtractWith`
succeeds with probability at least `ε - knowledgeErrorSum proto.rounds ks`. -/
theorem le_treeExtractWith_prob_sum {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    P.acceptProb (proto.verify x) - knowledgeErrorSum proto.rounds ks ≤
      ((treeExtractWith proto hLen extract x P).map (fun r => r.1.isSome) true).toReal := by
  rw [treeExtractWith_map_isSome]
  exact le_treeExtract_prob_sum hLen P (proto.verify x)

/-- Hard worst-case prover-call ceiling for `treeExtractWith`. -/
theorem treeExtractWith_cost_le {X W Bad : Type}
    {proto : MultiRoundProtocol X} {ks : List ℕ} {hLen : ks.length = proto.rounds.length}
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad}
    {x : X} {P : InteractiveProver proto.Resp proto.rounds}
    {o : Option (W ⊕ Bad)} {cost : ℕ}
    (hm : (o, cost) ∈ (treeExtractWith proto hLen extract x P).support) :
    cost ≤ maxExtractRuns proto.rounds := by
  simp only [treeExtractWith, PMF.mem_support_map_iff] at hm
  obtain ⟨out, hout, heq⟩ := hm
  rw [← (Prod.mk.inj heq).2]
  exact treeExtract_cost_le hout

/-- Unconditional `ℝ≥0∞`-valued expected run-count bound `𝔼[cost] ≤ ks.prod` for
`treeExtractWith`. -/
theorem treeExtractWith_expected_runs_ennreal_le {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    ∑' out : Option (W ⊕ Bad) × ℕ,
      treeExtractWith proto hLen extract x P out * (out.2 : ℝ≥0∞) ≤ (ks.prod : ℝ≥0∞) := by
  rw [treeExtractWith, tsum_map_mul]
  exact treeExtract_expected_runs_ennreal_le hLen P (proto.verify x)

/-- Run budget-bounded `treeExtractBounded maxRuns` (aborting with `none` after at most `maxRuns`
leaf prover calls) and apply constructive `extract : X → TranscriptTree ... → W ⊕ Bad`. -/
@[expose] noncomputable def treeExtractWithBounded {X W Bad : Type} (proto : MultiRoundProtocol X)
    {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (maxRuns : ℕ) (x : X) (P : InteractiveProver proto.Resp proto.rounds) :
    PMF (Option (W ⊕ Bad) × ℕ) :=
  (treeExtractBounded maxRuns hLen P (proto.verify x)).map fun (ot, cost) =>
    (ot.map (extract x), cost)

/-- Soundness of `treeExtractWithBounded`: every `(some res, cost)` in support yields either a
witness `w` with `R x w` or a break `b` with `B x b`. -/
theorem treeExtractWithBounded_sound {X W Bad : Type} {R : X → W → Prop} {B : X → Bad → Prop}
    {proto : MultiRoundProtocol X} {ks : List ℕ} {hLen : ks.length = proto.rounds.length}
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad}
    (hRel : RelaxedSpecialSound R B proto ks extract)
    {maxRuns : ℕ} {x : X} {P : InteractiveProver proto.Resp proto.rounds}
    {res : W ⊕ Bad} {cost : ℕ}
    (hw : (some res, cost) ∈ (treeExtractWithBounded proto hLen extract maxRuns x P).support) :
    match res with
    | .inl w => R x w
    | .inr b => B x b := by
  obtain ⟨⟨_ | t, _⟩, hSupp, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  · cases (Prod.mk.inj hEq).1
  · have h := hRel x t (treeExtractBounded_sound hSupp)
    have hOpt := Option.some.inj (Prod.mk.inj hEq).1
    cases res <;> simpa only [hOpt] using h

/-- Hard worst-case leaf-call ceiling for `treeExtractWithBounded`: every outcome in `support`
makes at most `maxRuns` base-leaf prover invocations. -/
theorem treeExtractWithBounded_cost_le {X W Bad : Type}
    {proto : MultiRoundProtocol X} {ks : List ℕ} {hLen : ks.length = proto.rounds.length}
    {extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad}
    {maxRuns : ℕ} {x : X} {P : InteractiveProver proto.Resp proto.rounds}
    {o : Option (W ⊕ Bad)} {cost : ℕ}
    (hm : (o, cost) ∈ (treeExtractWithBounded proto hLen extract maxRuns x P).support) :
    cost ≤ maxRuns := by
  obtain ⟨out, hout, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  exact (Prod.mk.inj heq).2 ▸ treeExtractBounded_cost_le hout

/-- **Markov-truncated half-loss extraction bound for `treeExtractWithBounded`**: choosing
`maxRuns ≥ 2 * K / ε` yields extraction probability at least `ε / 2` while strictly halting at
`maxRuns` leaf prover calls. -/
theorem treeExtractWith_truncated_half_loss {X W Bad : Type}
    (proto : MultiRoundProtocol X) {ks : List ℕ} (hLen : ks.length = proto.rounds.length)
    (hBounds : ∀ rk ∈ proto.rounds.zip ks, rk.2 ≤ Fintype.card rk.1.Chal)
    (extract : (x : X) → TranscriptTree proto.Resp proto.rounds ks → W ⊕ Bad)
    (x : X) (P : InteractiveProver proto.Resp proto.rounds)
    (hε0 : 0 < P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks)
    {maxRuns : ℕ}
    (hcap : 2 * (ks.prod : ℝ) /
      (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) ≤ maxRuns) :
    (P.acceptProb (proto.verify x) - knowledgeErrorProd proto.rounds ks) / 2 ≤
      ((treeExtractWithBounded proto hLen extract maxRuns x P).map
        (fun r => r.1.isSome) true).toReal := by
  have hMap : (treeExtractWithBounded proto hLen extract maxRuns x P).map (fun r => r.1.isSome) =
      (treeExtractBounded maxRuns hLen P (proto.verify x)).map (fun r => r.1.isSome) := by
    rw [treeExtractWithBounded, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨ot, _⟩ => by cases ot <;> rfl)
  rw [hMap]
  exact treeExtract_truncated_half_loss hLen hBounds P (proto.verify x) hε0 hcap

-- Concrete non-vacuous `0 < κ_tree < ε < 1` witness with genuine truncation (`maxRuns = 8 < 32`):
-- `Fin 32` challenges, `k = 2`, and 17 accepting challenges (`0` and `16..31`) give `κ = 1/32`,
-- `ε = 17/32`, `ε - κ = 1/2`, exact bound `16/31`, and truncated bound `1/4` for
-- `treeExtractBounded 8` (via both `le_treeExtract_truncated_prob` and
-- `treeExtract_truncated_half_loss`). Meanwhile untruncated `treeExtract` has `cost = 17 > 8` in
-- its support, whereas `treeExtractBounded 8` never exceeds `8` calls.
private example :
    let r : RoundSpec := ⟨PUnit, Fin 32⟩
    let P : InteractiveProver Bool [r] :=
      .step PUnit (PMF.pure (PUnit.unit, PUnit.unit)) fun _ _ => .done (PMF.pure false)
    let check : AllMsgs [r] → AllChals [r] → Bool → Bool :=
      fun _ cs _ => decide (cs.1.val = 0 ∨ 16 ≤ cs.1.val)
    knowledgeErrorProd [r] [2] = 1 / 32 ∧ P.acceptProb check = 17 / 32 ∧
    (16 : ℝ) / 31 ≤
      ((treeExtract (rfl : [2].length = [r].length) P check).map
        (fun x => x.1.isSome) true).toReal ∧
    (3 : ℝ) / 8 ≤
      ((treeExtractBounded 16 (rfl : [2].length = [r].length) P check).map
        (fun x => x.1.isSome) true).toReal ∧
    (1 : ℝ) / 4 ≤
      ((treeExtractBounded 8 (rfl : [2].length = [r].length) P check).map
        (fun x => x.1.isSome) true).toReal ∧
    (∃ out ∈ (treeExtract (rfl : [2].length = [r].length) P check).support, 8 < out.2) ∧
    (∀ out ∈ (treeExtractBounded 8 (rfl : [2].length = [r].length) P check).support,
      out.2 ≤ 8) := by
  intro r P check
  have hRet : retainProb [r] [2] = 31 / 32 := by
    simp only [retainProb, r, Fintype.card_fin]
    norm_num
  have hκ : knowledgeErrorProd [r] [2] = 1 / 32 := by
    norm_num [knowledgeErrorProd, hRet]
  have hε : P.acceptProb check = 17 / 32 := by
    rw [InteractiveProver.acceptProb_step_pure]
    have hTerm (c : Fin 32) : (InteractiveProver.done (PMF.pure false)).acceptProb
        (fun ms cs resp => check (PUnit.unit, ms) (c, cs) resp) =
        if c.val = 0 ∨ 16 ≤ c.val then (1 : ℝ) else 0 := by
      simp only [InteractiveProver.acceptProb, InteractiveProver.run, PMF.pure_map,
        PMF.pure_apply, check]
      by_cases hc : c.val = 0 ∨ 16 ≤ c.val
      · simp only [hc, decide_true, ↓reduceIte, ENNReal.toReal_one]
      · simp only [hc, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    simp_rw [hTerm, Finset.sum_boole]
    have hCard : (Finset.univ.filter fun c : Fin 32 => c.val = 0 ∨ 16 ≤ c.val).card = 17 := by
      decide
    rw [hCard, Fintype.card_fin]
    norm_num
  have hBounds : ∀ rk ∈ [r].zip [2], rk.2 ≤ Fintype.card rk.1.Chal := by simp [r]
  have hEx := le_treeExtract_prob_exact (rfl : [2].length = [r].length) hBounds P check
  have hTrunc1 := le_treeExtract_truncated_prob (rfl : [2].length = [r].length) hBounds P check
    (maxRuns := 16) (by decide)
  have hTrunc2 := treeExtract_truncated_half_loss (rfl : [2].length = [r].length) hBounds P check
    (by norm_num [hε, hκ]) (maxRuns := 8)
    (by norm_num [hε, hκ, List.prod_cons, List.prod_nil])
  have hHigh :
      ∃ out ∈ (treeExtract (rfl : [2].length = [r].length) P check).support, 8 < out.2 := by
    let ω₀ : r.Chal → Bool × Fin (maxExtractRuns [] + 1) :=
      fun c => (decide (c.val = 0 ∨ 16 ≤ c.val), ⟨1, by decide⟩)
    let π₀ : Fin (Fintype.card r.Chal) ≃ r.Chal := finCongr (Fintype.card_fin 32)
    have hDet : detExtract 2 ω₀ π₀ = (true, 17) := by decide
    have hSuppMap : (true, 17) ∈ ((treeExtract (rfl : [2].length = [r].length) P check).map
        fun x => (x.1.isSome, x.2)).support := by
      rw [treeExtract_round_map_eq_detExtract (rfl : [].length = [].length)]
      refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(PUnit.unit, PUnit.unit),
        by simp only [PMF.mem_support_pure_iff], (PMF.mem_support_bind_iff _ _ _).mpr ⟨ω₀, ?_, ?_⟩⟩
      · refine (Probability.PMF.mem_support_pi_iff _ _).mpr fun c => ?_
        simp only [treeExtract_done, PMF.pure_map]
        rw [PMF.mem_support_pure_iff]
        simp only [ω₀, summary, check]
        split_ifs with hc
        · exact Prod.ext hc rfl
        · exact Prod.ext (Bool.eq_false_iff.mpr hc) rfl
      · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨π₀,
          (PMF.mem_support_iff _ _).mpr (by
            rw [PMF.uniformOfFintype_apply]
            exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)), hDet⟩
    obtain ⟨out, hOut, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hSuppMap
    exact ⟨out, hOut, (Prod.mk.inj hEq).2 ▸ by decide⟩
  rw [hκ, hε, hRet] at hEx
  rw [hκ, hε] at hTrunc1 hTrunc2
  refine ⟨hκ, hε, (by norm_num : (16 : ℝ) / 31 = (17 / 32 - 1 / 32) / (31 / 32)) ▸ hEx,
    (by norm_num [List.prod_cons, List.prod_nil] :
      (3 : ℝ) / 8 = 17 / 32 - 1 / 32 - (([2].prod : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) ▸ hTrunc1,
    (by norm_num : (1 : ℝ) / 4 = (17 / 32 - 1 / 32) / 2) ▸ hTrunc2,
    hHigh, fun _ h => treeExtractBounded_cost_le h⟩

-- Negative boundary witness: with `maxRuns = 1` on `ks = [2]`, `treeExtractBounded 1` can never
-- produce a 2-branch tree (every accepting outcome requires at least 2 leaf prover calls).
private example :
    let r : RoundSpec := ⟨PUnit, Fin 32⟩
    let P : InteractiveProver Bool [r] :=
      .step PUnit (PMF.pure (PUnit.unit, PUnit.unit)) fun _ _ => .done (PMF.pure false)
    let check : AllMsgs [r] → AllChals [r] → Bool → Bool := fun _ _ _ => true
    ∀ t cost,
      (some t, cost) ∉ (treeExtractBounded 1 (rfl : [2].length = [r].length) P check).support := by
  intro r P check t cost hMem
  have hNe : ((treeExtractBounded 1 (rfl : [2].length = [r].length) P check).map
      fun x => x.1.isSome) true ≠ 0 :=
    (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨(some t, cost), hMem, rfl⟩)
  rw [treeExtractBounded_prob_eq, PMF.toOuterMeasure_apply] at hNe
  let S : Set (Option (TranscriptTree Bool [r] [2]) × ℕ) :=
    {out | out.1.isSome = true ∧ out.2 ≤ 1}
  refine hNe (tsum_eq_zero_iff.mpr fun ⟨ot, c⟩ => ?_)
  cases ot with
  | none =>
    exact Set.indicator_of_notMem (s := S) (fun h => by cases h.1) _
  | some t' =>
    by_cases hc : c ≤ 1
    · rw [Set.indicator_of_mem (s := S) ⟨rfl, hc⟩]
      refine (PMF.apply_eq_zero_iff _ _).mpr fun hSup => ?_
      have hM : (true, c) ∈ ((treeExtract (rfl : [2].length = [r].length) P check).map
          fun x => (x.1.isSome, x.2)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(some t', c), hSup, rfl⟩
      rw [treeExtract_round_map_eq_detExtract (rfl : [].length = [].length)] at hM
      obtain ⟨_, _, hM1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hM
      obtain ⟨ω, hω, hM2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hM1
      obtain ⟨π, _, hDet⟩ := (PMF.mem_support_map_iff _ _ _).mp hM2
      have hω1 : ∀ x : Fin 32, ω x = (true, ⟨1, by decide⟩) := fun x => by
        have hx := (Probability.PMF.mem_support_pi_iff _ _).mp hω x
        simp only [treeExtract_done, PMF.pure_map, check, ↓reduceIte] at hx
        rw [PMF.mem_support_pure_iff] at hx
        exact hx
      have hDetGe : 2 ≤ (detExtract 2 ω π).2 := by
        simp only [detExtract, hω1, ↓reduceIte]
        have hTl : (List.ofFn π).tail ≠ [] := by
          intro hNil
          have hL := congrArg List.length hNil
          simp only [List.length_tail, List.length_ofFn, List.length_nil, r, Fintype.card_fin] at hL
          omega
        cases hCons : (List.ofFn π).tail with
        | nil => exact absurd hCons hTl
        | cons c1 cs' => simp only [detScan, hω1, ↓reduceIte]; omega
      have hEq2 : (detExtract 2 ω π).2 = c := congrArg Prod.snd hDet
      omega
    · exact Set.indicator_of_notMem (s := S) (fun h => hc h.2) _

end Cslib.Crypto.Protocols.TreeSpecialSound
