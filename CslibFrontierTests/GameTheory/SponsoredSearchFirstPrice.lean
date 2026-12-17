/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked tests and boundary witnesses for generalized first price (GFP) auctions

Concrete `module`-client checks exercising
`CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice`:

1. Continuous pure-equilibrium non-existence for `n = k = 2` without any overbidding restriction
   (`μ = ![2, 1]`, `v = ![10, 8]`).
2. Continuous no-overbidding pure-equilibrium non-existence for `n = 3, k = 2`
   (`μ = ![1, 1/2]`, `v = ![10, 8, 1]`, `c = 1`), paired with two sharpness boundary witnesses:
   - with overbidding allowed, `b = ![8, 8, 8]` IS a pure GFP equilibrium under `gfpAssign`
     (bidder `2` overbids `8 > 1`);
   - when all three values tie (`v = ![5, 5, 5]`), `b = ![5, 5, 5]` IS a no-overbidding pure NE.
3. Exercise 28.5 (NRTV p. 716): discretized integer-bid (`δ = 1`) pure-equilibrium non-existence
   for `μ = ![2, 1]`, `v = ![10, 10]` under any assortative tie-breaking rule.
4. Full-information non-truthfulness (`not_isGFPEquilibriumOn_truthful`) and dynamic period-10
   sawtooth cycling with allocative inefficiency (`29 < 31` at `t = 1`).
5. Multi-slot symmetric i.i.d. Bayes–Nash equilibrium on Uniform `[0, 1]`:
   - `n = 3, k = 2, μ = ![1, 1/2]`: exact closed form `interimCtrPoly ![1, 1/2] 3 p = p` and
     `gfpEquilibriumBid = v / 2`, equilibrium, ex-post optimality, Bayesian non-truthfulness,
     and revenue equivalence with Myerson's DSIC mechanism and VCG;
   - `n = 2, k = 2, μ = ![2, 1]`: `n = k` branch (`2 ≤ k ∧ StrictAnti μ`) with exact closed form
     `gfpEquilibriumBid = v^2 / (2 * (1 + v))`;
   - `k = 1, μ = ![1]`: coincidence with `SingleParameter.FirstPrice.mechanism`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.SponsoredSearchFirstPrice

open MeasureTheory Set
open Cslib.GameTheory
open Cslib.GameTheory.SponsoredSearch
open Cslib.GameTheory.SingleParameter

private noncomputable def μ21 : Fin 2 → ℝ := ![2, 1]
private noncomputable def μHalf : Fin 2 → ℝ := ![1, 1 / 2]

private theorem μ21_strictAnti : StrictAnti μ21 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [μ21]

private theorem μ21_pos : ∀ i : Fin 2, 0 < μ21 i := by
  intro i; fin_cases i <;> norm_num [μ21]

private theorem μHalf_strictAnti : StrictAnti μHalf := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [μHalf]

private theorem μHalf_pos : ∀ i : Fin 2, 0 < μHalf i := by
  intro i; fin_cases i <;> norm_num [μHalf]

/-! ### 1. Continuous pure NE non-existence (`n = k = 2`, no overbidding restriction) -/

example (alloc : (Fin 2 → ℝ) → Fin 2 ↪ Fin 2)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b)) :
    ¬ ∃ b : Fin 2 → ℝ, IsGFPEquilibriumOn (Set.Ici 0) alloc μ21 ![10, 8] b :=
  not_exists_isGFPEquilibrium_of_card_eq (by decide) (Fintype.card_fin 2) halloc
    μ21_strictAnti μ21_pos fun j => by fin_cases j <;> norm_num

/-! ### 2. Continuous `n = 3, k = 2` no-overbidding non-existence and sharpness witnesses -/

example (alloc : (Fin 3 → ℝ) → Fin 2 ↪ Fin 3)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b)) :
    ¬ ∃ b : Fin 3 → ℝ, (∀ j, b j ≤ (![10, 8, 1] : Fin 3 → ℝ) j) ∧
      IsGFPEquilibriumOn (Set.Ici 0) alloc μHalf ![10, 8, 1] b := by
  refine not_exists_isGFPEquilibrium_noOverbid (c := 1) (by decide) halloc μHalf_strictAnti
    μHalf_pos (fun j => by fin_cases j <;> norm_num) (by norm_num) ?_ ?_
  · have hfilt : (Finset.univ.filter fun j : Fin 3 =>
        μHalf ⟨1, by omega⟩ * (![10, 8, 1] : Fin 3 → ℝ) j <
          μHalf ⟨0, by omega⟩ * ((![10, 8, 1] : Fin 3 → ℝ) j - 1)) = {0, 1} := by
      ext j; fin_cases j <;> norm_num [μHalf]
    rw [hfilt]; decide
  · have hfilt : (Finset.univ.filter fun j : Fin 3 =>
        (1 : ℝ) < (![10, 8, 1] : Fin 3 → ℝ) j) = {0, 1} := by
      ext j; fin_cases j <;> norm_num
    rw [hfilt]; decide

/-- Sharpness boundary witness: when `n = 3 > k = 2` and overbidding is permitted, `b = ![8, 8, 8]`
IS a pure-strategy GFP equilibrium for `v = ![10, 8, 1]` under smallest-index tie-breaking
`gfpAssign`, sustained by unassigned bidder `2`'s weakly dominated overbid `8 > 1`. -/
example :
    IsGFPEquilibriumOn (Set.Ici 0) (gfpAssign (k := 2) (ι := Fin 3) (by decide))
      μHalf ![10, 8, 1] ![8, 8, 8] := by
  let alloc := gfpAssign (k := 2) (ι := Fin 3) (by decide)
  have hrank_all (j : Fin 3) : bidRank (![8, 8, 8] : Fin 3 → ℝ) j = j.val := by
    open Classical in
    have hfilt : (Finset.univ.filter fun y : Fin 3 =>
        PriorityOrder.Beats (![8, 8, 8] : Fin 3 → ℝ) y j) = Finset.Iio j := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      simp only [PriorityOrder.Beats]
      fin_cases j <;> fin_cases y <;> norm_num
    unfold bidRank PriorityOrder.rank PriorityOrder.rankIn
    rw [hfilt, Fin.card_Iio]
  have hσ0 : alloc ![8, 8, 8] 0 = 0 := (gfpAssign_eq_iff (by decide) ![8, 8, 8] 0 0).2 (hrank_all 0)
  have hσ1 : alloc ![8, 8, 8] 1 = 1 := (gfpAssign_eq_iff (by decide) ![8, 8, 8] 1 1).2 (hrank_all 1)
  have hnot2 : (2 : Fin 3) ∉ Set.range (alloc ![8, 8, 8]) := by
    rintro ⟨r, hr⟩
    fin_cases r
    · exact absurd (hr.symm.trans hσ0) (by decide)
    · exact absurd (hr.symm.trans hσ1) (by decide)
  have hu0 : gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 0 = 2 := by
    have h := gfpUtility_apply_slot μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 0
    rw [hσ0] at h; rw [h]; norm_num [μHalf]
  have hu1 : gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 1 = 0 := by
    have h := gfpUtility_apply_slot μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 1
    rw [hσ1] at h; rw [h]; norm_num [μHalf]
  have hu2 : gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 2 = 0 :=
    gfpUtility_of_not_mem_range μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) hnot2
  refine ⟨fun j => by fin_cases j <;> norm_num, fun j z hz => ?_⟩
  have hslot_le (s : Fin 2) : μHalf s ≤ 1 := by fin_cases s <;> norm_num [μHalf]
  have hslot_nn (s : Fin 2) : 0 ≤ μHalf s := (μHalf_pos s).le
  match j with
  | 0 =>
    let b' := Function.update (![8, 8, 8] : Fin 3 → ℝ) 0 z
    change gfpUtility μHalf ![10, 8, 1] b' (alloc b') 0 ≤
      gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 0
    rw [hu0]
    by_cases hlt : z < 8
    · have hrank : bidRank b' 0 = 2 := by
        open Classical in
        have hfilt : (Finset.univ.filter fun y : Fin 3 => PriorityOrder.Beats b' y 0) = {1, 2} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases y <;> simp [PriorityOrder.Beats, b', hlt]
        unfold bidRank PriorityOrder.rank PriorityOrder.rankIn
        rw [hfilt]; decide
      have hnot : (0 : Fin 3) ∉ Set.range (alloc b') := by
        rintro ⟨r, hr⟩
        have := (gfpAssign_eq_iff (by decide) b' r 0).1 hr
        omega
      rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hnot]; norm_num
    · have hge : 8 ≤ z := le_of_not_gt hlt
      by_cases hmem : (0 : Fin 3) ∈ Set.range (alloc b')
      · obtain ⟨s, hs⟩ := hmem
        have h := gfpUtility_apply_slot μHalf ![10, 8, 1] b' (alloc b') s
        rw [hs, show b' 0 = z from Function.update_self _ _ _] at h
        rw [h]
        change μHalf s * (10 - z) ≤ 2
        nlinarith [hslot_le s, hslot_nn s]
      · rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hmem]; norm_num
  | 1 =>
    let b' := Function.update (![8, 8, 8] : Fin 3 → ℝ) 1 z
    change gfpUtility μHalf ![10, 8, 1] b' (alloc b') 1 ≤
      gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 1
    rw [hu1]
    by_cases hlt : z < 8
    · have hrank : bidRank b' 1 = 2 := by
        open Classical in
        have hfilt : (Finset.univ.filter fun y : Fin 3 => PriorityOrder.Beats b' y 1) = {0, 2} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases y <;> simp [PriorityOrder.Beats, b', hlt]
        unfold bidRank PriorityOrder.rank PriorityOrder.rankIn
        rw [hfilt]; decide
      have hnot : (1 : Fin 3) ∉ Set.range (alloc b') := by
        rintro ⟨r, hr⟩
        have := (gfpAssign_eq_iff (by decide) b' r 1).1 hr
        omega
      rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hnot]
    · have hge : 8 ≤ z := le_of_not_gt hlt
      by_cases hmem : (1 : Fin 3) ∈ Set.range (alloc b')
      · obtain ⟨s, hs⟩ := hmem
        have h := gfpUtility_apply_slot μHalf ![10, 8, 1] b' (alloc b') s
        rw [hs, show b' 1 = z from Function.update_self _ _ _] at h
        rw [h]
        change μHalf s * (8 - z) ≤ 0
        nlinarith [hslot_nn s]
      · rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hmem]
  | 2 =>
    let b' := Function.update (![8, 8, 8] : Fin 3 → ℝ) 2 z
    change gfpUtility μHalf ![10, 8, 1] b' (alloc b') 2 ≤
      gfpUtility μHalf ![10, 8, 1] ![8, 8, 8] (alloc ![8, 8, 8]) 2
    rw [hu2]
    by_cases hlt : z ≤ 8
    · have hrank : bidRank b' 2 = 2 := by
        open Classical in
        have hfilt : (Finset.univ.filter fun y : Fin 3 => PriorityOrder.Beats b' y 2) = {0, 1} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          simp only [PriorityOrder.Beats]
          match y with
          | 0 =>
            simp only [b', Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Matrix.cons_val_zero,
              show (0 : Fin 3) < 2 by decide, and_true, true_or, iff_true]
            exact hlt.lt_or_eq
          | 1 =>
            simp only [b', Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Matrix.cons_val_one,
              Matrix.cons_val_zero, show (1 : Fin 3) < 2 by decide, and_true, or_true, iff_true]
            exact hlt.lt_or_eq
          | 2 =>
            simp only [lt_self_iff_false, and_false, or_self, Fin.reduceEq]
        unfold bidRank PriorityOrder.rank PriorityOrder.rankIn
        rw [hfilt]; decide
      have hnot : (2 : Fin 3) ∉ Set.range (alloc b') := by
        rintro ⟨r, hr⟩
        have := (gfpAssign_eq_iff (by decide) b' r 2).1 hr
        omega
      rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hnot]
    · have hgt : 8 < z := lt_of_not_ge hlt
      by_cases hmem : (2 : Fin 3) ∈ Set.range (alloc b')
      · obtain ⟨s, hs⟩ := hmem
        have h := gfpUtility_apply_slot μHalf ![10, 8, 1] b' (alloc b') s
        rw [hs, show b' 2 = z from Function.update_self _ _ _] at h
        rw [h]
        change μHalf s * (1 - z) ≤ 0
        nlinarith [hslot_nn s]
      · rw [gfpUtility_of_not_mem_range μHalf ![10, 8, 1] b' (alloc b') hmem]

/-! ### 3. Exercise 28.5: Discretized integer-bid pure NE non-existence -/

/-- Exercise 28.5 (NRTV p. 716): on `μ = ![2, 1]`, `v = ![10, 10]`, and nonnegative integer bids
`{m : ℝ | m : ℕ}` (`δ = 1`), no pure GFP equilibrium exists under any assortative tie-breaking. -/
example (alloc : (Fin 2 → ℝ) → Fin 2 ↪ Fin 2)
    (halloc : ∀ b, (∀ j, b j ∈ (fun m : ℕ => (m : ℝ) * 1) '' Set.univ) →
      IsAssortative b (alloc b)) :
    ¬ ∃ b : Fin 2 → ℝ,
      IsGFPEquilibriumOn ((fun m : ℕ => (m : ℝ) * 1) '' Set.univ) alloc μ21 ![10, 10] b :=
  not_exists_isGFPEquilibriumOn_grid (Fintype.card_fin 2) halloc
    (by norm_num [μ21]) (by norm_num [μ21]) one_pos
    fun j => by fin_cases j <;> norm_num [μ21]

/-! ### 4. Full-information non-truthfulness and dynamic sawtooth cycling -/

example (alloc : (Fin 3 → ℝ) → Fin 2 ↪ Fin 3)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b)) :
    ¬ IsGFPEquilibriumOn (Set.Ici 0) alloc μHalf ![10, 8, 1] ![10, 8, 1] :=
  not_isGFPEquilibriumOn_truthful (by decide) halloc (by norm_num [μHalf])
    (fun j => by fin_cases j <;> norm_num) (j₀ := 0) (by norm_num) fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · norm_num
      · norm_num

example : sawtoothBid 0 = ![0, 0] ∧ sawtoothBid 1 = ![0, 1] ∧ sawtoothBid 8 = ![4, 4] ∧
    sawtoothBid 9 = ![4, 0] ∧ sawtoothBid 10 = ![0, 0] ∧
    welfare ![2, 1] ![11, 9] (gfpAssign (by decide) (fun r : Fin 2 => (sawtoothBid 1 r : ℝ))) =
      29 ∧
    ¬ IsOptimal ![2, 1] ![11, 9]
        (gfpAssign (by decide) (fun r : Fin 2 => (sawtoothBid 1 r : ℝ))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, sawtoothBid_inefficient (t := 1) (Or.inl rfl)⟩

/-! ### 5. Symmetric i.i.d. BNE, closed forms on Uniform `[0, 1]`, and revenue equivalence -/

private theorem unif_isProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private theorem unif_Iic {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic a) = a := by
  have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a :=
    Set.ext fun x => by
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ha.2⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ha.1]

/-- For `n = 3` Uniform `[0, 1]` bidders and `k = 2` slots with `μ = ![1, 1/2]`:
`interimCtrPoly ![1, 1/2] 3 p = p`, so the symmetric GFP equilibrium bid is linear (`v / 2`),
truthful bidding is NOT a BNE, and expected GFP revenue equals VCG/Myerson expected revenue. -/
example :
    (∀ p : ℝ, interimCtrPoly μHalf 3 p = p) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, gfpEquilibriumBid μHalf (volume.restrict (Icc 0 1)) 3 v = v / 2) ∧
    (gfpMechanism (ι := Fin 3) μHalf).InterimOptimal
      (fun _ => volume.restrict (Icc 0 1)) (fun _ => 1)
      (fun _ => gfpEquilibriumBid μHalf (volume.restrict (Icc 0 1)) 3) ∧
    ¬ (gfpMechanism (ι := Fin 3) μHalf).InterimOptimal
      (fun _ => volume.restrict (Icc 0 1)) (fun _ => 1) (fun _ v => v) ∧
    (∫ v, ∑ i : Fin 3, (gfpMechanism μHalf).payment
        (fun j => gfpEquilibriumBid μHalf (volume.restrict (Icc (0 : ℝ) 1)) 3 (v j)) i
        ∂Measure.pi (fun _ : Fin 3 => volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ v, ∑ i : Fin 3, (myerson (gfpAllocation μHalf)).payment v i
        ∂Measure.pi (fun _ : Fin 3 => volume.restrict (Icc (0 : ℝ) 1))) := by
  have := unif_isProb
  have hpoly : ∀ p : ℝ, interimCtrPoly μHalf 3 p = p := fun p => by
    simp only [interimCtrPoly, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      slotCtr, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ ((2 : ℕ) < 2) by decide, ↓reduceDIte]
    norm_num [μHalf]
    ring
  have hbid : ∀ v ∈ Icc (0 : ℝ) 1,
      gfpEquilibriumBid μHalf (volume.restrict (Icc 0 1)) 3 v = v / 2 := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    · simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte, hpoly, unif_Iic hv]
      have hcongr : ∫ z in (0 : ℝ)..v, (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) =
          ∫ z in (0 : ℝ)..v, z :=
        intervalIntegral.integral_congr fun z hz =>
          unif_Iic ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩
      rw [hcongr, integral_id]
      field_simp [hvpos.ne']
      ring
  have hμ0 : 0 < slotCtr μHalf 0 := by simp [slotCtr, μHalf]
  exact ⟨hpoly, hbid,
    interimOptimal_gfpEquilibriumBid μHalf_strictAnti.antitone (fun i => (μHalf_pos i).le) hμ0
      (Or.inl (by decide)) (by decide) hasValueDensity_uniform,
    not_interimOptimal_gfp_id (fun i => (μHalf_pos i).le) hμ0 (by decide) hasValueDensity_uniform,
    integral_sum_payment_gfpEquilibriumBid_eq_myerson (ι := Fin 3) μHalf_strictAnti.antitone
      (fun i => (μHalf_pos i).le) hμ0 (Or.inl (by decide)) (by decide) hasValueDensity_uniform⟩

/-- `n = k = 2` symmetric BNE (`μ = ![2, 1]`, Uniform `[0, 1]`): exercises the
`2 ≤ k ∧ StrictAnti μ` branch, verifying `gfpEquilibriumBid ![2, 1] unif 2 v = v^2 / (2 * (1 + v))`
and revenue equivalence directly with `Cslib.GameTheory.Mechanism.vcg`. -/
example [Fintype (Fin 2 ↪ Fin 2)] [Nonempty (Fin 2 ↪ Fin 2)]
    (f : (Fin 2 → (Fin 2 ↪ Fin 2) → ℝ) → Fin 2 ↪ Fin 2)
    (hf : ∀ (p : Fin 2 → (Fin 2 ↪ Fin 2) → ℝ) (ω : Fin 2 ↪ Fin 2),
      ∑ j, p j ω ≤ ∑ j, p j (f p)) :
    (∀ v ∈ Icc (0 : ℝ) 1,
      gfpEquilibriumBid μ21 (volume.restrict (Icc 0 1)) 2 v = v ^ 2 / (2 * (1 + v))) ∧
    (∫ v, ∑ i : Fin 2, (gfpMechanism μ21).payment
        (fun j => gfpEquilibriumBid μ21 (volume.restrict (Icc (0 : ℝ) 1)) 2 (v j)) i
        ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ v, ∑ i : Fin 2, (Cslib.GameTheory.Mechanism.vcg f).payment
        (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ21) v) i
        ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))) := by
  have := unif_isProb
  have hpoly : ∀ p : ℝ, interimCtrPoly μ21 2 p = 1 + p := fun p => by
    simp only [interimCtrPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, slotCtr,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte]
    norm_num [μ21]
    ring
  refine ⟨fun v hv => ?_, ?_⟩
  · rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    · simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte, hpoly, unif_Iic hv]
      have hcongr : ∫ z in (0 : ℝ)..v, (1 + (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z)) =
          ∫ z in (0 : ℝ)..v, (1 + z) :=
        intervalIntegral.integral_congr fun z hz => by
          rw [unif_Iic ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩]
      have hint_val : ∫ z in (0 : ℝ)..v, (1 + z) = v + v ^ 2 / 2 := by
        rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun z : ℝ => z)
            intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id, sub_zero, smul_eq_mul, mul_one]
        ring
      rw [hcongr, hint_val]
      have hden : 1 + v ≠ 0 := by linarith
      field_simp [hden]
      ring
  · exact integral_sum_payment_gfpEquilibriumBid_eq_vcg (by decide) μ21_strictAnti μ21_pos
      (Or.inr le_rfl) (by decide) hasValueDensity_uniform f hf

/-- Single-slot specialization `k = 1, μ = ![1]` recovers `SingleParameter.FirstPrice.mechanism`. -/
example : gfpMechanism (ι := Fin 3) (![1] : Fin 1 → ℝ) = FirstPrice.mechanism :=
  gfpMechanism_one_eq_firstPrice

end CslibFrontierTests.GameTheory.SponsoredSearchFirstPrice
