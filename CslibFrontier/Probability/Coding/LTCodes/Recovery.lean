/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling

import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds
import CslibFrontier.Probability.Coding.LTCodes.Concentration
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Early-Phase Ripple Maintenance (Step 0, Phase 1A, and Dyadic Ladder)

This module combines the Robust Soliton release-rate lower bounds (`Bounds`) with the sequential
Chernoff coupling (`Concentration`) to prove that the abstract LT peeling ripple stays nonempty
throughout `[0, K - L_final]` with failure probability at most `3 * δ / 4` [Luby2002], as a union of
three `δ / 4` bounds:

* step-`0` ripple initialization: `Pr[|R_0| < ⌊R / 40⌋₊] ≤ δ / 4`;
* Phase 1A (`L > R`): a drop from `⌊R / 40⌋₊` to `⌊R / 80⌋₊`, union-bounded over step pairs;
* Phase 1B dyadic ladder (`L ∈ [L_final, ⌊R⌋₊]`): drops between consecutive dyadic rungs.

## Main results

* `abstractRippleFail_early_le`: combined early-phase ripple failure probability `≤ 3 * δ / 4`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal

/-! ### Elementary Parameter and Deterministic Drop Helpers -/

/-- Convenience record of basic numeric inequalities implied by the recovery hypotheses. -/
private theorem recovery_param_facts {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R) :
    32 * R ≤ (K : ℝ) ∧
    8 ≤ Real.log (4 * (K : ℝ) ^ 2 / δ) ∧
    25600000 ≤ R ∧
    800000 ≤ ⌊R / (4 * Real.log (R / δ))⌋₊ ∧
    80000 * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ (⌊R / (4 * Real.log (R / δ))⌋₊ : ℝ) ∧
    ⌊R / (4 * Real.log (R / δ))⌋₊ ≤ ⌊R⌋₊ ∧
    ⌊R⌋₊ + 1 < K := by
  have hR0 : 0 < R := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h32RK : 32 * R ≤ (K : ℝ) := by nlinarith
  have hlogK : 8 ≤ Real.log (4 * (K : ℝ) ^ 2 / δ) :=
    hlog.trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by nlinarith) hδ.le))
  have hRbig : 25600000 ≤ R := by nlinarith
  have hL_real : 100000 * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R / (4 * Real.log (R / δ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hL_800k : 800000 ≤ ⌊R / (4 * Real.log (R / δ))⌋₊ := Nat.le_floor (by nlinarith)
  have hL_log : 80000 * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ (⌊R / (4 * Real.log (R / δ))⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (R / (4 * Real.log (R / δ)))
    nlinarith
  have hL_le_R : ⌊R / (4 * Real.log (R / δ))⌋₊ ≤ ⌊R⌋₊ :=
    Nat.floor_mono (div_le_self hR0.le (by linarith))
  have hR1_lt_K : ⌊R⌋₊ + 1 < K := by
    have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
    exact_mod_cast (by linarith : (⌊R⌋₊ : ℝ) + 1 < (K : ℝ))
  exact ⟨h32RK, hlogK, hRbig, hL_800k, hL_log, hL_le_R, hR1_lt_K⟩

/-- Deterministic last-exit decomposition: if `|R_a| ≥ B` and `|R_t| ≤ C_lo < B` for some
`t ∈ (a, b]`, then there is `s ∈ [a, t)` where `|R_s| ≥ B` and `|R_u| < B` for all `u ∈ (s, t]`. -/
private theorem exists_drop_on_Ioc {K : ℕ} {fin : RippleState K} {a b t B C_lo : ℕ}
    (hbK : b < K) (hCB : C_lo < B) (hat : a < t) (htb : t ≤ b)
    (ha_ge : B ≤ (fin.histRipple ⟨a, by omega⟩).card)
    (ht_le : (fin.histRipple ⟨t, by omega⟩).card ≤ C_lo) :
    ∃ s : Fin K, a ≤ s.val ∧ s.val < t ∧
      B ≤ (fin.histRipple s).card ∧
      (∀ u : Fin K, s.val < u.val → u.val ≤ t → (fin.histRipple u).card < B) ∧
      (fin.histRipple ⟨t, by omega⟩).card ≤ C_lo := by
  let S := (Finset.Icc a t).filter fun u =>
    if h : u < K then B ≤ (fin.histRipple ⟨u, h⟩).card else False
  have haS : a ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, le_rfl, true_and]
    exact ⟨hat.le, by
      simp only [show a < K by omega, ↓reduceDIte]
      exact ha_ge⟩
  let s := S.max' ⟨a, haS⟩
  have hsS : s ∈ S := Finset.max'_mem S ⟨a, haS⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hsS
  have hsK : s < K := by omega
  have hs_ge : B ≤ (fin.histRipple ⟨s, hsK⟩).card := by
    have h := hsS.2
    simp only [hsK, ↓reduceDIte] at h
    exact h
  have hst : s < t := by
    rcases lt_or_eq_of_le hsS.1.2 with h | heq
    · exact h
    · exfalso
      have hfin : (⟨s, hsK⟩ : Fin K) = ⟨t, by omega⟩ := Fin.ext heq
      rw [hfin] at hs_ge
      omega
  refine ⟨⟨s, hsK⟩, hsS.1.1, hst, hs_ge, fun u hsu hut => ?_, ht_le⟩
  change s < u.val at hsu
  by_contra hnot
  push Not at hnot
  have huS : u.val ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, u.isLt, ↓reduceDIte]
    exact ⟨⟨by omega, hut⟩, hnot⟩
  have hle := Finset.le_max' S u.val huS
  omega

/-- Union bound over `Fin K × Fin K` when each pair event has probability at most `δ / (4 K²)`. -/
private theorem union_bound_pairs_le_quarter {K : ℕ} {α : Type*} (hK : 1 ≤ K) {δ : ℝ}
    {p : PMF α} (E : Fin K → Fin K → Set α)
    (hE : ∀ s t : Fin K, (p.toOuterMeasure (E s t)).toReal ≤ δ / (4 * (K : ℝ) ^ 2)) :
    (p.toOuterMeasure {a | ∃ q : Fin K × Fin K, a ∈ E q.1 q.2}).toReal ≤ δ / 4 := by
  have hcov : (p.toOuterMeasure {a | ∃ q : Fin K × Fin K, a ∈ E q.1 q.2}).toReal ≤
      (Finset.univ : Finset (Fin K × Fin K)).card * (δ / (4 * (K : ℝ) ^ 2)) :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul p
      (Finset.univ : Finset (Fin K × Fin K)) (fun q => E q.1 q.2)
      (fun a ⟨q, hq⟩ => ⟨q, Finset.mem_univ _, hq⟩) fun q _ => hE q.1 q.2
  refine hcov.trans_eq ?_
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcard]
  field_simp [hK0]

/-- Helper: rewriting `releaseTimePMF` at `u ≥ 1` into `ltReleaseProb` of `robustSoliton`. -/
private theorem releaseTimePMF_robustSoliton_succ {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) {u : Fin K} (hu1 : 1 ≤ u.val) :
    (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) u).toReal =
      ltReleaseProb K (robustSoliton K R δ) (K - u.val) := by
  rw [releaseTimePMF_succ_toReal hK _ hu1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_Icc.mp hd
  have hmem : d ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [hmem, ↓reduceDIte, robustSolitonPMF_toReal]

/-- Interval-drop event from `≥ B` at `s` through `< B` on `(s, t]` to `≤ C_lo` at `t`. -/
private def dropIntervalSet {K : ℕ} (B C_lo : ℕ) (s t : Fin K) : Set (RippleState K) :=
  {fin | B ≤ (fin.histRipple s).card ∧
    (∀ u : Fin K, s.val < u.val → u.val ≤ t.val → (fin.histRipple u).card < B) ∧
    (fin.histRipple t).card ≤ C_lo}

/-- Guarded pair drop bound via `interval_drop_prob_le` and a quadratic exponent lower bound. -/
private theorem guarded_drop_pair_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (hcond : Prop) (B C_lo : ℕ) (s t : Fin K)
    (hvalid : hcond → s.val < t.val ∧ B < K - t.val ∧ C_lo < B ∧
      (∀ u : Fin K, s.val < u.val → u.val ≤ t.val →
        (1 : ℝ) ≤ (N : ℝ) * (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) u).toReal *
          (((K - u.val - B : ℕ) : ℝ) / ((K - u.val : ℕ) : ℝ))) ∧
      Real.log (4 * (K : ℝ) ^ 2 / δ) ≤
        ((B - C_lo : ℕ) : ℝ) ^ 2 / (2 * ((t.val - s.val : ℕ) : ℝ))) :
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | hcond ∧ fin ∈ dropIntervalSet B C_lo s t}).toReal ≤
      δ / (4 * (K : ℝ) ^ 2) := by
  by_cases hc : hcond
  · obtain ⟨hst, hBK, hCB, hrate, hexp_ge⟩ := hvalid hc
    have hset : {fin : RippleState K | hcond ∧ fin ∈ dropIntervalSet B C_lo s t} =
        {fin | B ≤ (fin.histRipple ⟨s.val, s.isLt⟩).card ∧
          (∀ u : Fin K, s.val < u.val → u.val ≤ t.val → (fin.histRipple u).card < B) ∧
          (fin.histRipple ⟨t.val, t.isLt⟩).card ≤ C_lo} := by
      ext fin
      simp [dropIntervalSet, hc]
    rw [hset]
    refine (interval_drop_prob_le (N := N) hK hst t.isLt hBK hCB _ hrate).trans ?_
    calc Real.exp (-(((B - C_lo : ℕ) : ℝ) ^ 2 / (2 * ((t.val - s.val : ℕ) : ℝ))))
        ≤ Real.exp (-Real.log (4 * (K : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / (4 * (K : ℝ) ^ 2) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  · rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      (s := {fin | hcond ∧ fin ∈ dropIntervalSet B C_lo s t}) fun _ _ h => hc h.1,
      ENNReal.toReal_zero]
    positivity

/-- Lower-bounding `N * ltReleaseProb K (robustSoliton K R δ) L` using `N ≥ β * K`. -/
private theorem le_mul_releaseProb {K N L : ℕ} {R δ c : ℝ}
    (hδ : 0 < δ) (hδR : δ < R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ))
    (hq : c ≤ (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L) :
    c ≤ (N : ℝ) * ltReleaseProb K (robustSoliton K R δ) L := by
  have hq0 : 0 ≤ ltReleaseProb K (robustSoliton K R δ) L :=
    Finset.sum_nonneg fun d _ => mul_nonneg (robustSoliton_nonneg hδ hδR d) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hN hq0
  linarith [show (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L =
    robustSolitonNorm K R δ * (K : ℝ) * ltReleaseProb K (robustSoliton K R δ) L by ring]

/-- Phase 1A pair event for `(s, t)`: a drop from `⌊R / 40⌋₊` to `⌊R / 80⌋₊` with
`s < t ≤ K - (⌊R⌋₊ + 1)`. -/
private def phase1ADropPair {K : ℕ} (R : ℝ) (s t : Fin K) : Set (RippleState K) :=
  {fin | (s.val < t.val ∧ t.val ≤ K - (⌊R⌋₊ + 1)) ∧
    fin ∈ dropIntervalSet ⌊R / 40⌋₊ ⌊R / 80⌋₊ s t}

/-- Phase 1A drop event: union of `phase1ADropPair` over all pairs `q : Fin K × Fin K`. -/
private def phase1ADrop {K : ℕ} (R : ℝ) (fin : RippleState K) : Prop :=
  ∃ q : Fin K × Fin K, fin ∈ phase1ADropPair R q.1 q.2

/-- Step-`0` Robust Soliton initialization bound: `Pr[|R_0| < ⌊R / 40⌋₊] ≤ δ / 4`. -/
private theorem robustSoliton_step0_fail_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | (fin.histRipple ⟨0, hK⟩).card < ⌊R / 40⌋₊}).toReal ≤ δ / 4 := by
  obtain ⟨h32RK, _, hRbig, _, _, _, _⟩ :=
    recovery_param_facts hK hδ hδR hlog hRK_log hR_lad
  set C₀ := ⌊R / 40⌋₊
  have hR0 : 0 < R := by linarith
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hC₀_le : (C₀ : ℝ) ≤ R / 40 := Nat.floor_le (by positivity)
  have hC₀_ge : R / 40 - 1 ≤ (C₀ : ℝ) := by linarith [Nat.lt_floor_add_one (R / 40)]
  have hC₀K : C₀ < K := by exact_mod_cast (by linarith : (C₀ : ℝ) < (K : ℝ))
  have hM2 : 2 ≤ ⌊(K : ℝ) / R⌋₊ :=
    Nat.le_floor (by
      rw [le_div_iff₀ hR0]
      norm_num
      linarith)
  have hrel0 : (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) ⟨0, hK⟩).toReal =
      (1 / (K : ℝ) + R / (K : ℝ)) / robustSolitonNorm K R δ := by
    rw [releaseTimePMF_zero_toReal, robustSolitonPMF_toReal]
    simp only [robustSoliton, idealSoliton, robustSolitonTau, hK, show ¬ (K = 0 ∨ K < 1) by omega,
      ↓reduceIte, show 1 ≤ 1 ∧ 1 < ⌊(K : ℝ) / R⌋₊ by omega, and_self, Nat.cast_one, one_mul]
  have hβ0 : 0 < robustSolitonNorm K R δ := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  have hNrel : R ≤ (N : ℝ) * (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) ⟨0, hK⟩).toReal := by
    rw [hrel0]
    have h1 : (K : ℝ) * robustSolitonNorm K R δ *
        ((1 / (K : ℝ) + R / (K : ℝ)) / robustSolitonNorm K R δ) = 1 + R := by
      field_simp [hK0.ne', hβ0.ne']
    have h2 := mul_le_mul_of_nonneg_right hN (show 0 ≤ (1 / (K : ℝ) + R / (K : ℝ)) /
      robustSolitonNorm K R δ by positivity)
    nlinarith
  have hfrac : (1 / 2 : ℝ) ≤ ((K - C₀ : ℕ) : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK0, Nat.cast_sub hC₀K.le]
    linarith
  have hmean : 2 * (C₀ : ℝ) ≤
      (N : ℝ) * (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) ⟨0, hK⟩).toReal *
        (((K - C₀ : ℕ) : ℝ) / (K : ℝ)) := by
    have hmul := mul_le_mul hNrel hfrac (by norm_num) (by positivity)
    linarith
  refine (step0_fail_le hK hC₀K (robustSolitonPMF hK hδ hδR) hmean).trans ?_
  have hlog4 : Real.log (4 / δ) ≤ Real.log (4 * (K : ℝ) ^ 2 / δ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hδ.le)
  calc Real.exp (-(C₀ : ℝ) / 4)
      ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-! ### Phase 1A Ripple Maintenance (`≤ δ / 4`) -/

/-- Per-step good-hit rate lower bound (`≥ 1`) in Phase 1A (`1 ≤ u ≤ K - (⌊R⌋₊ + 1)`). -/
private theorem one_le_phase1A_rate {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (h32RK : 32 * R ≤ (K : ℝ))
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ))
    {u : Fin K} (hu1 : 1 ≤ u.val) (huA : u.val ≤ K - (⌊R⌋₊ + 1)) :
    (1 : ℝ) ≤ (N : ℝ) * (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) u).toReal *
      (((K - u.val - ⌊R / 40⌋₊ : ℕ) : ℝ) / ((K - u.val : ℕ) : ℝ)) := by
  set L := K - u.val
  set C₀ := ⌊R / 40⌋₊
  have hR0 : 0 < R := by linarith
  have hC₀_le : (C₀ : ℝ) ≤ R / 40 := Nat.floor_le (by positivity)
  have hRL : R ≤ (L : ℝ) := (Nat.lt_floor_add_one R).le.trans
    (by exact_mod_cast (by omega : ⌊R⌋₊ + 1 ≤ L))
  have hL0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hC₀L : C₀ ≤ L := by exact_mod_cast (by linarith : (C₀ : ℝ) ≤ (L : ℝ))
  have hNq := le_mul_releaseProb hδ hδR hN
    (robustSoliton_release_ge_phase1A (K := K) (L := L) (by omega) hδ hδR hRL (by linarith) hlog)
  have hfrac : 1 - R / (40 * (L : ℝ)) ≤ ((L - C₀ : ℕ) : ℝ) / (L : ℝ) := by
    rw [Nat.cast_sub hC₀L, sub_div, div_self hL0.ne']
    have : (C₀ : ℝ) / (L : ℝ) ≤ R / (40 * (L : ℝ)) := by
      rw [div_le_div_iff₀ hL0 (by positivity)]
      nlinarith
    linarith
  have hprod1 : (1 : ℝ) ≤ (1 + R / ((L : ℝ) + 1)) * (1 - R / (40 * (L : ℝ))) := by
    have h1 : R / (2 * (L : ℝ)) ≤ R / ((L : ℝ) + 1) :=
      div_le_div_of_nonneg_left hR0.le (by linarith) (by linarith)
    have h2 : R / (40 * (L : ℝ)) ≤ 1 / 40 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : (R / ((L : ℝ) + 1)) * (R / (40 * (L : ℝ))) ≤
        (R / ((L : ℝ) + 1)) * (1 / 40) := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [show R / (2 * (L : ℝ)) = 20 * (R / (40 * (L : ℝ))) by ring]
  have hNq0 : 0 ≤ (N : ℝ) * ltReleaseProb K (robustSoliton K R δ) (K - u.val) :=
    (by positivity : 0 ≤ 1 + R / (((K - u.val : ℕ) : ℝ) + 1)).trans hNq
  rw [releaseTimePMF_robustSoliton_succ hK hδ hδR hu1]
  exact hprod1.trans (mul_le_mul hNq hfrac (by
    have : R / (40 * (L : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith) hNq0)

/-- Phase 1A union bound over all `(s, t) : Fin K × Fin K`: failure probability `≤ δ / 4`. -/
private theorem robustSoliton_phase1A_fail_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | phase1ADrop R fin}).toReal ≤ δ / 4 := by
  refine union_bound_pairs_le_quarter hK (phase1ADropPair R) fun s t => ?_
  refine guarded_drop_pair_le hK hδ hδR (s.val < t.val ∧ t.val ≤ K - (⌊R⌋₊ + 1))
    ⌊R / 40⌋₊ ⌊R / 80⌋₊ s t fun hst => ?_
  obtain ⟨h32RK, _, hRbig, _, _, _, _⟩ :=
    recovery_param_facts hK hδ hδR hlog hRK_log hR_lad
  have hC₀_le : (⌊R / 40⌋₊ : ℝ) ≤ R / 40 := Nat.floor_le (by positivity)
  have hC₁_le : (⌊R / 80⌋₊ : ℝ) ≤ R / 80 := Nat.floor_le (by positivity)
  have hC₀_ge : R / 40 - 1 ≤ (⌊R / 40⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (R / 40)]
  have hC₁C₀ : ⌊R / 80⌋₊ < ⌊R / 40⌋₊ := by
    exact_mod_cast (by linarith : (⌊R / 80⌋₊ : ℝ) < (⌊R / 40⌋₊ : ℝ))
  have hC₀_lt : ⌊R / 40⌋₊ < K - t.val := by
    have hRt : R < ((K - t.val : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one R)
      (by exact_mod_cast (by omega : ⌊R⌋₊ + 1 ≤ K - t.val))
    exact_mod_cast (by linarith : (⌊R / 40⌋₊ : ℝ) < ((K - t.val : ℕ) : ℝ))
  refine ⟨hst.1, hC₀_lt, hC₁C₀, fun u h1 h2 =>
    one_le_phase1A_rate hK hδ hδR hlog h32RK hN (by omega) (by omega), ?_⟩
  have hgap : R / 100 ≤ ((⌊R / 40⌋₊ - ⌊R / 80⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hC₁C₀.le]
    linarith
  have hlen : ((t.val - s.val : ℕ) : ℝ) ≤ (K : ℝ) :=
    by exact_mod_cast (by omega : t.val - s.val ≤ K)
  have hlen0 : (0 : ℝ) < ((t.val - s.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  calc Real.log (4 * (K : ℝ) ^ 2 / δ)
      ≤ (R / 100) ^ 2 / (2 * (K : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
    _ ≤ ((⌊R / 40⌋₊ - ⌊R / 80⌋₊ : ℕ) : ℝ) ^ 2 / (2 * (K : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ ((⌊R / 40⌋₊ - ⌊R / 80⌋₊ : ℕ) : ℝ) ^ 2 / (2 * ((t.val - s.val : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-! ### Phase 1B Disjoint Dyadic Ladder (`≤ δ / 4`) -/

/-- Upper endpoint `H` of the unique dyadic rung containing `L` (descending from `L_cur` to
`L_final`). -/
private def dyadicRungHi (L_final : ℕ) : ℕ → ℕ → ℕ
  | L_cur, L =>
    if h : L_cur ≤ 2 * L_final then L_cur
    else if L_cur / 2 < L then L_cur
    else dyadicRungHi L_final (L_cur / 2) L
termination_by L_cur _ => L_cur
decreasing_by exact Nat.div_lt_self (by omega) (by norm_num)

/-- Specification of `dyadicRungHi`: for `L_final ≤ L ≤ L_cur`, the assigned rung upper bound
`H = dyadicRungHi L_final L_cur L` satisfies `L ≤ H ≤ L_cur` and `H ≤ 2 * L`. -/
private theorem dyadicRungHi_spec (L_final L_cur L : ℕ) (h1 : L_final ≤ L) (h2 : L ≤ L_cur) :
    L ≤ dyadicRungHi L_final L_cur L ∧
    dyadicRungHi L_final L_cur L ≤ L_cur ∧
    dyadicRungHi L_final L_cur L ≤ 2 * L := by
  induction L_cur using Nat.strong_induction_on with
  | ind L_cur ih =>
    unfold dyadicRungHi
    split_ifs with hle hgt
    · exact ⟨h2, le_rfl, by omega⟩
    · exact ⟨h2, le_rfl, by omega⟩
    · have hrec := ih (L_cur / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega)
      exact ⟨hrec.1, hrec.2.1.trans (Nat.div_le_self _ _), hrec.2.2⟩

/-- Deterministic dyadic ladder induction: starting from `|R_{K - (L_cur + 1)}| ≥ L_cur / 80`, any
empty ripple in `(K - (L_cur + 1), K - L_final]` produces a drop inside some dyadic rung
`H = dyadicRungHi L_final L_cur (K - t)`. -/
private theorem exists_ladder_drop {K L_final : ℕ} (hL160 : 160 ≤ L_final)
    {fin : RippleState K} (L_cur : ℕ) (hL_lo : L_final ≤ L_cur) (hL_hi : L_cur + 1 ≤ K)
    (ha_ge : L_cur / 80 ≤ (fin.histRipple ⟨K - (L_cur + 1), by omega⟩).card)
    {t_bad : ℕ} (ht_gt : K - (L_cur + 1) < t_bad) (ht_le : t_bad ≤ K - L_final)
    (ht_zero : (fin.histRipple ⟨t_bad, by omega⟩).card = 0) :
    ∃ s t : Fin K, s.val < t.val ∧
      K - (L_cur + 1) < t.val ∧ t.val ≤ K - L_final ∧
      K - (dyadicRungHi L_final L_cur (K - t.val) + 1) ≤ s.val ∧
      dyadicRungHi L_final L_cur (K - t.val) / 80 ≤ (fin.histRipple s).card ∧
      (∀ u : Fin K, s.val < u.val → u.val ≤ t.val →
        (fin.histRipple u).card < dyadicRungHi L_final L_cur (K - t.val) / 80) ∧
      (fin.histRipple t).card ≤ dyadicRungHi L_final L_cur (K - t.val) / 160 := by
  induction L_cur using Nat.strong_induction_on with
  | ind L_cur ih =>
    by_cases hbase : L_cur ≤ 2 * L_final
    · obtain ⟨s, hs_ge, hst, hs_card, hmid, ht_card⟩ :=
        exists_drop_on_Ioc (a := K - (L_cur + 1)) (b := K - L_final)
          (B := L_cur / 80) (C_lo := L_cur / 160) (by omega) (by omega) ht_gt ht_le ha_ge
          (by omega)
      have hH : dyadicRungHi L_final L_cur (K - t_bad) = L_cur := by
        unfold dyadicRungHi
        simp only [hbase, ↓reduceDIte]
      refine ⟨s, ⟨t_bad, by omega⟩, hst, ht_gt, ht_le, ?_⟩
      simpa only [hH] using ⟨hs_ge, hs_card, hmid, ht_card⟩
    · set L_mid := L_cur / 2
      set b_mid := K - (L_mid + 1)
      by_cases hdrop : ∃ t : Fin K, K - (L_cur + 1) < t.val ∧ t.val ≤ b_mid ∧
          (fin.histRipple t).card ≤ L_cur / 160
      · obtain ⟨t, ht1, ht2, ht_c⟩ := hdrop
        obtain ⟨s, hs_ge, hst, hs_card, hmid, ht_card⟩ :=
          exists_drop_on_Ioc (a := K - (L_cur + 1)) (b := b_mid)
            (B := L_cur / 80) (C_lo := L_cur / 160) (by omega) (by omega) ht1 ht2 ha_ge
            (by simpa using ht_c)
        have hH : dyadicRungHi L_final L_cur (K - t.val) = L_cur := by
          unfold dyadicRungHi
          simp only [hbase, ↓reduceDIte, show L_cur / 2 < K - t.val by omega, ↓reduceIte]
        refine ⟨s, t, hst, ht1, by omega, ?_⟩
        simpa only [hH] using ⟨hs_ge, hs_card, hmid, by simpa using ht_card⟩
      · push Not at hdrop
        have hb_card : L_mid / 80 ≤ (fin.histRipple ⟨b_mid, by omega⟩).card := by
          have h1 := hdrop ⟨b_mid, by omega⟩ (by
            dsimp
            omega) le_rfl
          have hdiv : L_mid / 80 = L_cur / 160 := by rw [Nat.div_div_eq_div_mul]
          omega
        have ht_bad_gt : b_mid < t_bad := by
          by_contra hle
          push Not at hle
          have := hdrop ⟨t_bad, by omega⟩ (by
            dsimp
            omega) hle
          omega
        obtain ⟨s, t, hst, ht_g, ht_l, hs_g, hs_c, hmid, ht_c⟩ :=
          ih L_mid (Nat.div_lt_self (by omega) (by norm_num)) (by omega) (by omega) hb_card
            ht_bad_gt ht_zero
        have hH : dyadicRungHi L_final L_cur (K - t.val) =
            dyadicRungHi L_final L_mid (K - t.val) := by
          conv_lhs => unfold dyadicRungHi
          simp only [hbase, ↓reduceDIte, show ¬ (L_cur / 2 < K - t.val) by omega, ↓reduceIte]
          rfl
        refine ⟨s, t, hst, by omega, ht_l, ?_⟩
        simpa only [hH] using ⟨hs_g, hs_c, hmid, ht_c⟩

/-- Phase 1B dyadic-ladder pair event for `(s, t)` on rung
`H = dyadicRungHi L_final ⌊R⌋₊ (K - t)`. -/
private noncomputable def ladderDropPair {K : ℕ} (R δ : ℝ) (s t : Fin K) : Set (RippleState K) :=
  let L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
  let H := dyadicRungHi L_final ⌊R⌋₊ (K - t.val)
  {fin | (s.val < t.val ∧ K - (⌊R⌋₊ + 1) < t.val ∧ t.val ≤ K - L_final ∧ K - (H + 1) ≤ s.val) ∧
    fin ∈ dropIntervalSet (H / 80) (H / 160) s t}

/-- Phase 1B dyadic-ladder drop event over `[K - ⌊R⌋₊, K - L_final]`. -/
private noncomputable def ladderDrop {K : ℕ} (R δ : ℝ) (fin : RippleState K) : Prop :=
  ∃ q : Fin K × Fin K, fin ∈ ladderDropPair R δ q.1 q.2

/-- Per-step good-hit rate lower bound (`≥ 1`) on a Phase 1B dyadic rung with cap `H / 80`. -/
private theorem one_le_ladder_rate {K N H : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (h32RK : 32 * R ≤ (K : ℝ))
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hlogK : 8 ≤ Real.log (4 * (K : ℝ) ^ 2 / δ))
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ))
    {u : Fin K} (hu1 : 1 ≤ u.val)
    (hL_ge : ⌊R / (4 * Real.log (R / δ))⌋₊ ≤ K - u.val) (hL_le : K - u.val ≤ ⌊R⌋₊)
    (hH_le : H ≤ 2 * (K - u.val)) :
    (1 : ℝ) ≤ (N : ℝ) * (releaseTimePMF hK (robustSolitonPMF hK hδ hδR) u).toReal *
      (((K - u.val - H / 80 : ℕ) : ℝ) / ((K - u.val : ℕ) : ℝ)) := by
  set L := K - u.val
  have hR8 : 8 ≤ R := by nlinarith
  have hL_hi : (L : ℝ) ≤ R := (Nat.cast_le.mpr hL_le).trans (Nat.floor_le (by linarith))
  have hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ) := by
    have hfl := Nat.lt_floor_add_one (R / (4 * Real.log (R / δ)))
    have h1 : (800000 : ℝ) ≤ R / (4 * Real.log (R / δ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : R / (8 * Real.log (R / δ)) = (R / (4 * Real.log (R / δ))) / 2 := by ring
    have hcast : (⌊R / (4 * Real.log (R / δ))⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL_ge
    linarith
  have hNq := le_mul_releaseProb hδ hδR hN
    (robustSoliton_release_ge_phase1B (K := K) (L := L) hδ hR8 (by linarith) hlog hL_lo hL_hi)
  have hfrac : (39 / 40 : ℝ) ≤ ((L - H / 80 : ℕ) : ℝ) / (L : ℝ) := by
    have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hL0, Nat.cast_sub (by omega : H / 80 ≤ L)]
    have h40' : 40 * ((H / 80 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by omega : 40 * (H / 80) ≤ L)
    linarith
  rw [releaseTimePMF_robustSoliton_succ hK hδ hδR hu1]
  have hmul := mul_le_mul hNq hfrac (by norm_num) (by positivity)
  linarith

/-- Phase 1B dyadic-ladder union bound over `Fin K × Fin K`: failure probability `≤ δ / 4`. -/
private theorem robustSoliton_ladder_fail_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | ladderDrop R δ fin}).toReal ≤ δ / 4 := by
  refine union_bound_pairs_le_quarter hK (ladderDropPair R δ) fun s t => ?_
  set L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
  set H := dyadicRungHi L_final ⌊R⌋₊ (K - t.val)
  refine guarded_drop_pair_le hK hδ hδR
    (s.val < t.val ∧ K - (⌊R⌋₊ + 1) < t.val ∧ t.val ≤ K - L_final ∧ K - (H + 1) ≤ s.val)
    (H / 80) (H / 160) s t fun hcond => ?_
  obtain ⟨h32RK, hlogK, _, hL_800k, hL_log, hL_le_R, hR1K⟩ :=
    recovery_param_facts hK hδ hδR hlog hRK_log hR_lad
  have hHspec := dyadicRungHi_spec L_final ⌊R⌋₊ (K - t.val) (by omega) (by omega)
  have hH_800k : 800000 ≤ H := le_trans hL_800k (by omega)
  refine ⟨hcond.1, by omega, by omega, fun u h1 h2 =>
    one_le_ladder_rate hK hδ hδR hlog h32RK hR_lad hlogK hN
      (by omega) (by omega) (by omega) (by omega), ?_⟩
  have hgap : (H : ℝ) / 200 ≤ ((H / 80 - H / 160 : ℕ) : ℝ) := by
    have hreal : (H : ℝ) ≤ 200 * ((H / 80 - H / 160 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : H ≤ 200 * (H / 80 - H / 160))
    linarith
  have hlen : ((t.val - s.val : ℕ) : ℝ) ≤ (H : ℝ) :=
    by exact_mod_cast (by omega : t.val - s.val ≤ H)
  have hlen0 : (0 : ℝ) < ((t.val - s.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH0 : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_le_H : (L_final : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : L_final ≤ H)
  calc Real.log (4 * (K : ℝ) ^ 2 / δ)
      ≤ (H : ℝ) / 80000 := by linarith
    _ = ((H : ℝ) / 200) ^ 2 / (2 * (H : ℝ)) := by
      field_simp [hH0.ne']
      ring
    _ ≤ ((H / 80 - H / 160 : ℕ) : ℝ) ^ 2 / (2 * (H : ℝ)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ ((H / 80 - H / 160 : ℕ) : ℝ) ^ 2 / (2 * ((t.val - s.val : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-! ### Combined Early-Phase Ripple Bound (`≤ 3 * δ / 4`) -/

/-- Deterministic decomposition: any empty ripple in `[0, K - L_final]` triggers either step-`0`
failure, a Phase 1A drop, or a Phase 1B dyadic-ladder drop. -/
private theorem early_fail_subset {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hRbig : 25600000 ≤ R)
    (hL_800k : 800000 ≤ ⌊R / (4 * Real.log (R / δ))⌋₊)
    (hL_le_R : ⌊R / (4 * Real.log (R / δ))⌋₊ ≤ ⌊R⌋₊) (hR1K : ⌊R⌋₊ + 1 < K)
    {fin : RippleState K}
    (hfail : ∃ s : Fin K, s.val ≤ K - ⌊R / (4 * Real.log (R / δ))⌋₊ ∧
      ¬ (fin.histRipple s).Nonempty) :
    (fin.histRipple ⟨0, hK⟩).card < ⌊R / 40⌋₊ ∨
    phase1ADrop R fin ∨
    ladderDrop R δ fin := by
  obtain ⟨s, hs_le, hs_emp⟩ := hfail
  by_contra hnot
  push Not at hnot
  obtain ⟨h0, h1, h2⟩ := hnot
  dsimp only [phase1ADrop, phase1ADropPair] at h1
  push Not at h1
  dsimp only [ladderDrop, ladderDropPair] at h2
  push Not at h2
  have hC₁1 : 1 ≤ ⌊R / 80⌋₊ := Nat.le_floor (by linarith)
  have hC₁C₀ : ⌊R / 80⌋₊ < ⌊R / 40⌋₊ := by
    have h1' : (⌊R / 80⌋₊ : ℝ) ≤ R / 80 := Nat.floor_le (by positivity)
    have h2' : R / 40 - 1 < (⌊R / 40⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (R / 40)]
    exact_mod_cast (by linarith : (⌊R / 80⌋₊ : ℝ) < (⌊R / 40⌋₊ : ℝ))
  have hphase1A : ∀ t : ℕ, (ht : t ≤ K - (⌊R⌋₊ + 1)) →
      ⌊R / 80⌋₊ < (fin.histRipple ⟨t, by omega⟩).card := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · omega
    · by_contra hle
      push Not at hle
      obtain ⟨s', _, hst', hs'c, hmid, htc⟩ := exists_drop_on_Ioc (a := 0)
        (b := K - (⌊R⌋₊ + 1)) (B := ⌊R / 40⌋₊) (C_lo := ⌊R / 80⌋₊) (by omega) hC₁C₀ htpos
        ht h0 hle
      exact h1 (s', ⟨t, by omega⟩) ⟨⟨hst', ht⟩, hs'c, hmid, htc⟩
  have hs_zero : (fin.histRipple s).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs_emp)
  by_cases hsA : s.val ≤ K - (⌊R⌋₊ + 1)
  · have : ⌊R / 80⌋₊ < (fin.histRipple s).card := by simpa using hphase1A s.val hsA
    omega
  · push Not at hsA
    have hL₀_80 : ⌊R⌋₊ / 80 ≤ ⌊R / 80⌋₊ := by
      refine Nat.le_floor ?_
      have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
      have hdiv : 80 * ((⌊R⌋₊ / 80 : ℕ) : ℝ) ≤ (⌊R⌋₊ : ℝ) := by
        exact_mod_cast Nat.mul_div_le ⌊R⌋₊ 80
      linarith
    have hta_ge : ⌊R⌋₊ / 80 ≤ (fin.histRipple ⟨K - (⌊R⌋₊ + 1), by omega⟩).card :=
      le_trans hL₀_80 (hphase1A (K - (⌊R⌋₊ + 1)) le_rfl).le
    obtain ⟨s', t', hst', ht'g, ht'l, hs'g, hs'c, hmid, ht'c⟩ :=
      exists_ladder_drop (by omega) ⌊R⌋₊ hL_le_R (by omega) hta_ge hsA hs_le
        (by simpa using hs_zero)
    exact h2 (s', t') ⟨⟨hst', ht'g, ht'l, hs'g⟩, hs'c, hmid, ht'c⟩

/-- **Early-Phase Robust Soliton Ripple Bound (`≤ 3 * δ / 4`)**: for
`L_final = ⌊R / (4 log (R / δ))⌋₊`, the probability that the ripple becomes empty at any step
`s ≤ K - L_final` is at most `3 * δ / 4`. -/
theorem abstractRippleFail_early_le {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    let L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
    ((abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {fin | ∃ s : Fin K, s.val ≤ K - L_final ∧ ¬ (fin.histRipple s).Nonempty}).toReal ≤
      3 * δ / 4 := by
  intro L_final
  obtain ⟨_, _, hRbig, hL_800k, _, hL_le_R, hR1K⟩ :=
    recovery_param_facts hK hδ hδR hlog hRK_log hR_lad
  have hE0 := robustSoliton_step0_fail_le hK hδ hδR hlog hRK_log hR_lad hN
  have hE1 := robustSoliton_phase1A_fail_le hK hδ hδR hlog hRK_log hR_quad hR_lad hN
  have hE2 := robustSoliton_ladder_fail_le hK hδ hδR hlog hRK_log hR_lad hN
  have h12 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add
    (abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR))
    (E := {fin | phase1ADrop R fin ∨ ladderDrop R δ fin}) (s := {fin | phase1ADrop R fin})
    (t := {fin | ladderDrop R δ fin}) fun _ => id
  have h0 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add
    (abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR))
    (E := {fin | ∃ s : Fin K, s.val ≤ K - L_final ∧ ¬ (fin.histRipple s).Nonempty})
    (s := {fin | (fin.histRipple ⟨0, hK⟩).card < ⌊R / 40⌋₊})
    (t := {fin | phase1ADrop R fin ∨ ladderDrop R δ fin})
    fun _ hfin => early_fail_subset hK hRbig hL_800k hL_le_R hR1K hfin
  linarith

end Cslib.Code.LTCodes
