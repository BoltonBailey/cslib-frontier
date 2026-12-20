/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# LT Codes: Phase-2 Late-Step Coverage Bound

This module establishes the **Phase 2 late-step recovery bound**
(`abstractRippleFail_late_le_exp` and `abstractRippleFail_late_le`) [Luby2002], proving that the
abstract dart-throwing ripple process fails after step `K - L_final` with probability at most
`δ / 4`.

## Main results

* `abstractRippleFail_late_le_exp`: generic exponential late-step failure upper bound
  `K * exp (-N * ltCoverageProb K w L)`.
* `abstractRippleFail_late_le`: Robust Soliton Phase-2 failure bound (`≤ δ / 4`) for
  `L_final = ⌊R / (4 * log (R / δ))⌋₊`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)

/-! ### Private PMF Helper -/

/-- Outer-measure bound for a `bind` via a support-wise upper bound on continuation mass. -/
private theorem toOuterMeasure_bind_toReal_le {α β : Type*} [Fintype α] (p : PMF α)
    (k : α → PMF β) (E : Set β) (g : α → ℝ)
    (hg : ∀ a ∈ p.support, ((k a).toOuterMeasure E).toReal ≤ g a) :
    ((p.bind k).toOuterMeasure E).toReal ≤ ∑ a : α, (p a).toReal * g a := by
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (hg a ha) ENNReal.toReal_nonneg
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-! ### Phase 2: Late-Step Coverage Failure Bound -/

/-- If `st.ripplePre = univ \ st.processed` and `st.processed.card = t` with `t + m = K`, then
every step `s ≥ t` of `rippleRunFrom` deterministically has a nonempty ripple. -/
private theorem rippleRunFrom_complete_of_full_ripple {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) (htm : t + m = K) (hPc : st.processed.card = t)
    (hfull : st.ripplePre = Finset.univ \ st.processed)
    {fin : RippleState K} (hfin : fin ∈ (rippleRunFrom τ t m st).support)
    {s : Fin K} (hs : t ≤ s.val) : (fin.histRipple s).Nonempty := by
  induction m generalizing t st with
  | zero => omega
  | succ m ih =>
    obtain ⟨st₁, hst₁, hfin₁⟩ := (PMF.mem_support_bind_iff _ _ _).mp hfin
    have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega)
    simp only [rippleStepPMF, hUne, ↓reduceDIte, PMF.mem_support_map_iff] at hst₁
    obtain ⟨y, hy, rfl⟩ := hst₁
    set arr := (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y
    have harrU : arr ⊆ Finset.univ \ st.processed := Finset.image_subset_iff.mpr fun j _ =>
      (mem_support_uniformOfFinset_iff _ _).mp
        ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
    have hR_eq : st.ripplePre ∪ arr = Finset.univ \ st.processed := by
      rwa [hfull, Finset.union_eq_left]
    rcases eq_or_lt_of_le hs with hts | hts
    · rw [rippleRunFrom_preserves_hist τ (t + 1) m _ (s₀ := s) (by omega) hfin₁,
        rippleUpdate_histRipple_eq, show s = ⟨t, by omega⟩ from Fin.ext hts.symm]
      simp [show t < K by omega, hR_eq, hUne]
    · exact ih (t + 1) _ (by omega)
        (rippleUpdate_inv_of_subset t st arr hPc (hfull ▸ Finset.Subset.rfl) hUne harrU).1
        (by simp [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq, hR_eq, hUne,
          Finset.sdiff_insert])
        hfin₁ (by omega)

/-- Single-step coverage preservation: any element in `processed`, `ripplePre`, or `arr` remains
covered after `rippleUpdate`. -/
private theorem covered_rippleUpdate {K : ℕ} (t : ℕ) (st : RippleState K) (arr : Finset (Fin K))
    {i : Fin K} (hi : i ∈ st.processed ∨ i ∈ st.ripplePre ∪ arr) :
    i ∈ (rippleUpdate t st arr).processed ∨ i ∈ (rippleUpdate t st arr).ripplePre := by
  rw [rippleUpdate_processed_eq, rippleUpdate_ripplePre_eq]
  split_ifs with hR hU
  · simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  · exact Or.inl (Finset.mem_insert_of_mem (hi.resolve_right fun hr => hR ⟨i, hr⟩))
  · exact Or.inl (hi.resolve_right fun hr => hR ⟨i, hr⟩)

/-- Coverage monotonicity: once `i ∈ st.processed ∨ i ∈ st.ripplePre`, the probability that `i`
is uncovered after `m` steps is zero. -/
private theorem rippleRunFrom_uncovered_eq_zero {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) {i : Fin K} (hcov : i ∈ st.processed ∨ i ∈ st.ripplePre) :
    (rippleRunFrom τ t m st).toOuterMeasure {st' | i ∉ st'.processed ∧ i ∉ st'.ripplePre} = 0 := by
  refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun fin hfin h => ?_
  suffices i ∈ fin.processed ∨ i ∈ fin.ripplePre from this.elim h.1 h.2
  induction m generalizing t st with
  | zero =>
    simp only [rippleRunFrom, PMF.mem_support_pure_iff] at hfin
    rwa [hfin]
  | succ m ih =>
    obtain ⟨st₁, hst₁, hfin₁⟩ := (PMF.mem_support_bind_iff _ _ _).mp hfin
    refine ih (t + 1) st₁ ?_ hfin₁
    simp only [rippleStepPMF] at hst₁
    split_ifs at hst₁
    · obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst₁
      exact covered_rippleUpdate t st _ (hcov.imp_right (Finset.mem_union_left _))
    · rw [PMF.mem_support_pure_iff] at hst₁
      rwa [hst₁]

/-- Probability that no symbol releasing at step `t` hits `i ∈ U` under uniform targets on `U`. -/
private theorem prob_avoid_target_step {K N : ℕ} (τ : Fin N → Fin K) (t : ℕ)
    {U : Finset (Fin K)} (hU : U.Nonempty) {i : Fin K} (hiU : i ∈ U) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N => uniformOfFinset U hU).toOuterMeasure
      {y | ∀ j : Fin N, (τ j).val = t → y j ≠ i}).toReal =
      ∏ j : Fin N, if (τ j).val = t then 1 - (1 : ℝ) / (U.card : ℝ) else 1 := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [show ∀ y : Fin N → Fin K,
      (if y ∈ {y : Fin N → Fin K | ∀ j : Fin N, (τ j).val = t → y j ≠ i} then (1 : ℝ) else 0) =
        ∏ j : Fin N, if (τ j).val = t → y j ≠ i then (1 : ℝ) else 0 from fun y => by
    rw [Fintype.prod_boole]
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∀ j : Fin N, (τ j).val = t → y j ≠ i <;> simp [h]]
  rw [Cslib.Probability.PMF.sum_pi_mul_prod
    (f := fun j yj => if (τ j).val = t → yj ≠ i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjt : (τ j).val = t
  · simp only [hjt, true_imp_iff, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ i),
      Cslib.Probability.PMF.sum_toReal, uniformOfFinset_apply]
    simp only [hiU, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · simp only [hjt, false_implies, ↓reduceIte, mul_one, Cslib.Probability.PMF.sum_toReal]

/-- Conditioned on `τ`, the probability that input `i` remains uncovered after `m` steps starting at
`t` is at most `∏_{j : t ≤ τ j < t + m} (1 - 1 / (K - τ j))`. -/
private theorem rippleRunFrom_uncovered_le {K N : ℕ} (τ : Fin N → Fin K) (t m : ℕ)
    (st : RippleState K) (htm : t + m ≤ K) (hPc : st.processed.card = t)
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed) (i : Fin K) :
    ((rippleRunFrom τ t m st).toOuterMeasure {st' | i ∉ st'.processed ∧ i ∉ st'.ripplePre}).toReal
      ≤ ∏ j : Fin N,
          if t ≤ (τ j).val ∧ (τ j).val < t + m then
            1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1 := by
  classical
  induction m generalizing t st with
  | zero =>
    rw [Finset.prod_eq_one fun j _ => by simp]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  | succ m ih =>
    by_cases hcov : i ∈ st.processed ∨ i ∈ st.ripplePre
    · rw [rippleRunFrom_uncovered_eq_zero τ t (m + 1) st hcov, ENNReal.toReal_zero]
      refine Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact sub_nonneg.mpr (div_le_one_of_le₀
          (by exact_mod_cast Nat.sub_pos_of_lt (τ j).isLt) (Nat.cast_nonneg _))
      · exact zero_le_one
    · push Not at hcov
      have hUcard : (Finset.univ \ st.processed).card = K - t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
      have hiU : i ∈ Finset.univ \ st.processed := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hcov.1⟩
      set E : Set (Fin N → Fin K) := {y | ∀ j : Fin N, (τ j).val = t → y j ≠ i}
      set Q : ℝ := ∏ j : Fin N, if t + 1 ≤ (τ j).val ∧ (τ j).val < t + 1 + m then
        1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1
      simp only [rippleRunFrom, rippleStepPMF, hUne, ↓reduceDIte, PMF.bind_map]
      refine (toOuterMeasure_bind_toReal_le _ _ _ (fun y => (if y ∈ E then (1 : ℝ) else 0) * Q)
        fun y hy => ?_).trans (le_of_eq ?_)
      · set arr := (Finset.univ.filter fun j : Fin N => (τ j).val = t).image y
        have harrU : arr ⊆ Finset.univ \ st.processed := Finset.image_subset_iff.mpr fun j _ =>
          (mem_support_uniformOfFinset_iff _ _).mp
            ((Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j)
        split_ifs with hav
        · have hinv := rippleUpdate_inv_of_subset t st arr hPc hRU hUne harrU
          simpa only [one_mul, Function.comp_apply] using ih (t + 1) _ (by omega) hinv.1 hinv.2
        · obtain ⟨j, hjt, hjy⟩ := by
            simpa only [E, Set.mem_ofPred_eq, not_forall, not_not] using hav
          rw [zero_mul, Function.comp_apply,
            rippleRunFrom_uncovered_eq_zero τ (t + 1) m _ (covered_rippleUpdate t st arr (Or.inr
              (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt⟩, hjy⟩)))),
            ENNReal.toReal_zero]
      · simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
          prob_avoid_target_step τ t hUne hiU, hUcard, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by split_ifs <;> (first | omega | simp_all)

/-- Exact equality relating the `releaseTimePMF` coverage expectation to `ltCoverageProb`. -/
private theorem sum_releaseTimePMF_cov_eq {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    (∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
      if r.val < K - L + 1 then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1) =
      1 - ltCoverageProb K
        (fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0) L := by
  have h1 : (∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
      if r.val < K - L + 1 then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1) =
      1 - ∑ r : Fin K, if r.val < K - L + 1 then
        (releaseTimePMF hK μ r).toReal / ((K - r.val : ℕ) : ℝ) else 0 := by
    conv_rhs => rw [← Cslib.Probability.PMF.sum_toReal (releaseTimePMF hK μ),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [h1, ltCoverageProb_eq_sum_release _ hL hLK]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K)),
    dite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)]
  simp only [show 0 < K - L + 1 by omega, ↓reduceIte, Nat.sub_zero,
    releaseTimePMF_zero_toReal hK μ]
  congr 1
  rw [← Finset.sum_filter]
  have hmem (r : Fin K) :
      r ∈ (Finset.univ.erase ⟨0, hK⟩).filter (fun r : Fin K => r.val < K - L + 1) ↔
        1 ≤ r.val ∧ r.val < K - L + 1 := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
    omega
  refine Finset.sum_bij (fun r _ => K - r.val)
    (fun r hr => by
      have := (hmem r).mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r₁ _ r₂ _ h => Fin.ext (by omega))
    (fun m hm => by
      have := Finset.mem_Icc.mp hm
      let r : Fin K := ⟨K - m, by omega⟩
      have hr : r.val = K - m := rfl
      exact ⟨r, (hmem r).mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun r hr => by rw [releaseTimePMF_succ_toReal hK μ ((hmem r).mp hr).1])

/-- Per-schedule late-failure bound via union bound over uncovered indices at step `K - L + 1`. -/
private theorem late_fail_per_tau_le {K N L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) (τ : Fin N → Fin K) :
    ((rippleRunFrom τ 0 K (rippleInit K)).toOuterMeasure
      {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      (K : ℝ) * ∏ j : Fin N,
        if (τ j).val < K - L + 1 then 1 - (1 : ℝ) / ((K - (τ j).val : ℕ) : ℝ) else 1 := by
  set m := K - L + 1
  have hmK : m ≤ K := by omega
  have hsplit := rippleRunFrom_add τ 0 m (K - m) (rippleInit K)
  rw [Nat.add_sub_cancel' hmK, zero_add] at hsplit
  rw [hsplit]
  calc (((rippleRunFrom τ 0 m (rippleInit K)).bind (rippleRunFrom τ m (K - m))).toOuterMeasure
        {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal
      ≤ ((rippleRunFrom τ 0 m (rippleInit K)).toOuterMeasure
          {st | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre}).toReal := by
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
        simpa only [mul_one] using Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
          (rippleRunFrom τ 0 m (rippleInit K)) (rippleRunFrom τ m (K - m))
          {st | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre}
          {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}
          le_rfl (fun _ _ _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
          fun st hst hnot => by
            have hinv := rippleRunFrom_support_inv τ 0 m (rippleInit K) (by omega) Finset.card_empty
              (by simp [rippleInit]) hst
            have hfull : st.ripplePre = Finset.univ \ st.processed :=
              Finset.Subset.antisymm hinv.2 fun i hi => by_contra fun hnr =>
                hnot ⟨i, (Finset.mem_sdiff.mp hi).2, hnr⟩
            exact Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
              fun fin hfin ⟨s, hs, hne⟩ =>
                hne (rippleRunFrom_complete_of_full_ripple τ m (K - m) st (Nat.add_sub_cancel' hmK)
                  (by simpa using hinv.1) hfull hfin (by omega))
    _ ≤ _ := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul
            (rippleRunFrom τ 0 m (rippleInit K)) (Finset.univ : Finset (Fin K))
            (fun i => {st | i ∉ st.processed ∧ i ∉ st.ripplePre})
            (E := {st | ∃ i : Fin K, i ∉ st.processed ∧ i ∉ st.ripplePre})
            (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩) fun i _ => by
              simpa [Nat.zero_le, zero_add] using
                rippleRunFrom_uncovered_le τ 0 m (rippleInit K) (by omega) Finset.card_empty
                  (by simp [rippleInit]) i

/-- **Phase 2 Exponential Late-Step Failure Bound**: the probability that `abstractRipplePMF` has
an empty ripple after step `K - L` (`1 ≤ L ≤ K`) is at most
`K * exp (-N * ltCoverageProb K w L)`. -/
theorem abstractRippleFail_late_le_exp {K N L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hLK : L ≤ K)
    (μ : PMF (Finset.Icc 1 K)) :
    let w : ℕ → ℝ := fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0
    ((abstractRipplePMF N hK μ).toOuterMeasure
      {fin | ∃ s : Fin K, K - L < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      (K : ℝ) * Real.exp (-(N : ℝ) * ltCoverageProb K w L) := by
  intro w
  set m := K - L + 1
  rw [abstractRipplePMF]
  refine (toOuterMeasure_bind_toReal_le _ _ _ _ fun τ _ => late_fail_per_tau_le hL hLK τ).trans ?_
  simp_rw [mul_left_comm _ (K : ℝ)]
  rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_pi_mul_prod
      (f := fun (_ : Fin N) (r : Fin K) =>
        if r.val < m then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_releaseTimePMF_cov_eq hK hL hLK μ]
  have hcov_le1 : ltCoverageProb K w L ≤ 1 := by
    have : 0 ≤ ∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
        if r.val < m then 1 - (1 : ℝ) / ((K - r.val : ℕ) : ℝ) else 1 :=
      Finset.sum_nonneg fun r _ => mul_nonneg ENNReal.toReal_nonneg (by
        split_ifs
        · exact sub_nonneg.mpr (div_le_one_of_le₀
            (by exact_mod_cast Nat.sub_pos_of_lt r.isLt) (Nat.cast_nonneg _))
        · exact zero_le_one)
    linarith [sum_releaseTimePMF_cov_eq hK hL hLK μ]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [neg_mul] using Real.one_sub_pow_le_exp (R := N) hcov_le1 le_rfl)
    (Nat.cast_nonneg K)

/-- Helper: numeric exponential bound `K * exp (-N * cov) ≤ δ / 4` from the Phase 2 coverage
lower bound. -/
private theorem late_exp_le_quarter_delta {K L N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hδ : 0 < δ) (hR0 : 0 < R) (hlog : 8 ≤ Real.log (R / δ))
    (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ)))
    (hN_cov : Real.log ((K : ℝ) / (L : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L) :
    (K : ℝ) * Real.exp (-(N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L) ≤ δ / 4 := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hRL : 32 * (L : ℝ) ≤ R := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp hL_hi
    nlinarith
  have h8 : 8 * ((K : ℝ) / (δ / 4)) ≤ ((K : ℝ) / (L : ℝ)) * (R / δ) := by
    rw [show 8 * ((K : ℝ) / (δ / 4)) = ((K : ℝ) / (L : ℝ)) * ((32 * (L : ℝ)) / δ) by
      field_simp
      ring]
    gcongr
  have hlog_le : Real.log ((K : ℝ) / (δ / 4)) ≤
      (N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L := by
    have h1 := Real.log_le_log (by positivity) h8
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h1
    linarith [Real.log_two_gt_d9]
  rw [neg_mul, ← le_div_iff₀' hK0]
  exact Real.exp_neg_le_div_of_log hK0 (by positivity) hlog_le

/-- **Phase 2 Robust Soliton Late-Step Bound (`≤ δ / 4`)**: for `L_final = ⌊R / (4 log (R/δ))⌋₊`
under `8 ≤ log (R / δ)`, `4 * log (R / δ) ≤ R`, `R * log (R / δ) ≤ K / 4`, and `N ≥ β * K`,
the late-step ripple failure probability is at most `δ / 4`. -/
theorem abstractRippleFail_late_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_log : 4 * Real.log (R / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    let L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | ∃ s : Fin K, K - L_final < s.val ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      δ / 4 := by
  intro L_final
  have hR0 : 0 < R := by linarith
  have hRK : R ≤ (K : ℝ) := by nlinarith
  have hL1 : 1 ≤ L_final :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div (by positivity)).mpr hR_log)
  have hL_hi : (L_final : ℝ) ≤ R / (4 * Real.log (R / δ)) := Nat.floor_le (by positivity)
  have hLK : L_final ≤ K := by
    exact_mod_cast ((hL_hi.trans (div_le_self hR0.le (by linarith))).trans hRK)
  have hexp_le := abstractRippleFail_late_le_exp (N := N) hK hL1 hLK (robustSolitonPMF hK hδ hδR)
  dsimp only at hexp_le
  rw [show ltCoverageProb K (fun d => if h : d ∈ Finset.Icc 1 K then
        (robustSolitonPMF hK hδ hδR ⟨d, h⟩).toReal else 0) L_final =
      ltCoverageProb K (robustSoliton K R δ) L_final from
    Finset.sum_congr rfl fun d hd => by
      have hd' := Finset.mem_Icc.mp hd
      have hmem : d ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hd'.1, by omega⟩
      simp only [hmem, ↓reduceDIte, robustSolitonPMF_toReal]] at hexp_le
  have hcov_nn : 0 ≤ ltCoverageProb K (robustSoliton K R δ) L_final :=
    Finset.sum_nonneg fun d _ => mul_nonneg (robustSoliton_nonneg hδ hδR d) (by positivity)
  have hN_cov : Real.log ((K : ℝ) / (L_final : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (N : ℝ) * ltCoverageProb K (robustSoliton K R δ) L_final := by
    have := mul_le_mul_of_nonneg_right (mul_comm (K : ℝ) (robustSolitonNorm K R δ) ▸ hN) hcov_nn
    linarith [robustSoliton_cov_sum_ge hL1 hδ hlog hRK_log hL_hi]
  exact hexp_le.trans (late_exp_le_quarter_delta hK hL1 hδ hR0 hlog hL_hi hN_cov)

-- Non-vacuous parameter witness showing `K = 2 ^ 46`, `R = 2 ^ 34`, `δ = 1 / 4`,
-- `N = 2 ^ 46 + 2 ^ 40` (~1.56% overhead) satisfy `abstractRippleFail_late_le` with bound
-- `≤ 1 / 16 < 1`.
private example :
    let K : ℕ := 2 ^ 46
    let R : ℝ := (2 ^ 34 : ℝ)
    let δ : ℝ := (1 / 4 : ℝ)
    let N : ℕ := 2 ^ 46 + 2 ^ 40
    ∃ (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R),
      ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
        {fin | ∃ s : Fin K, K - ⌊R / (4 * Real.log (R / δ))⌋₊ < s.val ∧
          ¬ (fin.histRipple s).Nonempty}).toReal ≤ (1 / 16 : ℝ) := by
  intro K R δ N
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogRδ : Real.log (R / δ) = 36 * Real.log 2 := by
    simp [show R / δ = (2 : ℝ) ^ (36 : ℕ) by norm_num [R, δ]]
  have hlogKR : Real.log ((K : ℝ) / R) = 12 * Real.log 2 := by
    simp [show (K : ℝ) / R = (2 : ℝ) ^ (12 : ℕ) by norm_num [K, R]]
  have hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ) := by
    have hov := robustSoliton_overhead_le (K := K) (R := R) (δ := δ)
      (by norm_num [δ]) (by norm_num [δ, R]) (by norm_num [K, R] : R ≤ (K : ℝ))
    rw [hlogKR, hlogRδ] at hov
    have hmul := mul_le_mul_of_nonneg_right hov (by norm_num [K] : (0 : ℝ) ≤ K)
    dsimp only [K, R, N] at hmul ⊢
    norm_num at hmul ⊢
    linarith
  refine ⟨by norm_num [K], by norm_num [δ], by norm_num [δ, R],
    (abstractRippleFail_late_le (by norm_num [K]) (by norm_num [δ]) (by norm_num [δ, R])
      (by linarith) ?_ ?_ hN).trans (by norm_num [δ])⟩
  · dsimp only [K, R]
    linarith
  · dsimp only [R]
    linarith

end Cslib.Code.LTCodes
