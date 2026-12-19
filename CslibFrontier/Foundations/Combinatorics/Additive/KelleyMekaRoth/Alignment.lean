/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Fourier
public import CslibFrontier.Init

/-!
# Lemma 2.2: Three-Scale Alignment and Shift-Before-Hölder Lifting

Reduces a `ThreeAPFree` set `A` in a regular Bohr set `bohr Γ ρ` either to an immediate
`(1 + 2^{-22})`-factor density increment on a regular sub-Bohr scale `ρ₂` or `ρ₃`, or to an
`L^{p₁}` lower bound on the balanced self-convolution `convB B₂ f₂ f₂` over the `2`-dilated
product `bohr (Γ.image halfG) ρ₄ × bohr (Γ.image halfG) ρ₃` with zero `L²` radius loss.
-/

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section Alignment

variable {n M : ℕ} [NeZero M]

private lemma convB_threeAPFree_diag_le {A' B₂ : Finset (Vec n M)}
    (hfree' : ThreeAPFree (A' : Set (Vec n M))) {v : Vec n M} (hv : v ∈ A') :
    convB B₂ (normInd (A' ∩ B₂) B₂) (normInd (A' ∩ B₂) B₂) (twiceG v) ≤
      (dens (A' ∩ B₂) B₂)⁻¹ ^ 2 / (B₂.card : ℝ) := by
  set A₂ := A' ∩ B₂
  set α₂ := dens A₂ B₂
  dsimp only [convB, convG, normInd]
  have hsingle :
      ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ y) * (α₂⁻¹ * indSet A₂ (twiceG v - y)) =
        α₂⁻¹ ^ 2 * (indSet A₂ v * indSet A₂ (twiceG v - v)) := by
    rw [sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (mem_univ v)).elim)]
    · ring
    by_cases hy : y ∈ A₂
    · by_cases hy2 : twiceG v - y ∈ A₂
      · exact (hyv (hfree' (mem_coe.mpr (mem_inter.mp hy).left) (mem_coe.mpr hv)
          (mem_coe.mpr (mem_inter.mp hy2).left) (by
            dsimp only [twiceG]
            abel))).elim
      · simp [indSet, hy2]
    · simp [indSet, hy]
  have hle1 : indSet A₂ v * indSet A₂ (twiceG v - v) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (indSet_le_one _ _) (indSet_nonneg _ _)).trans (by
      rw [one_mul]
      exact indSet_le_one _ _)
  rw [hsingle, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hle1) (Nat.cast_nonneg _)

private lemma abs_convB_bal_gt_of_bohr {Γ A₂ : Finset (Vec n M)} {ρ₂ ρ₃ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂) (hα₂_gt78 : (7 / 8 : ℝ) * α < dens A₂ (bohr Γ ρ₂))
    {v : Vec n M} (hv : v ∈ bohr Γ ρ₃) :
    (59 / 64 : ℝ) - convB (bohr Γ ρ₂) (normInd A₂ (bohr Γ ρ₂)) (normInd A₂ (bohr Γ ρ₂)) (twiceG v) <
      |convB (bohr Γ ρ₂) (balInd A₂ (bohr Γ ρ₂)) (balInd A₂ (bohr Γ ρ₂)) (twiceG v)| := by
  set B₂ := bohr Γ ρ₂
  set α₂ := dens A₂ B₂
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have h2v : twiceG v ∈ bohr Γ (((1 / 64 : ℝ) * α / (200 * maxRank Γ)) * ρ₂) :=
    bohr_mono Γ (by
      linarith only [hρ₃_hi, show ((1 / 64 : ℝ) * α / (200 * maxRank Γ)) * ρ₂ =
        2 * (((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂) by
          norm_num
          ring])
      (add_mem_bohr hv hv)
  obtain ⟨hbb, hfb1, _⟩ := corrB_bal_cross_bounds hreg₂ (c := (1 / 64 : ℝ) * α) (by positivity)
    (by linarith only [hα_le1, hα_pos]) hA₂_sub hα₂_pos h2v
  have h1 : (63 / 64 : ℝ) ≤ convB B₂ (indSet B₂) (indSet B₂) (twiceG v) := by
    rw [convB_bohr_eq_corrB]
    linarith only [hbb, hα_le1]
  have h2 : |convB B₂ (balInd A₂ B₂) (indSet B₂) (twiceG v)| < 1 / 32 := by
    rw [convB_bohr_eq_corrB]
    exact hfb1.trans_lt (by
      rw [← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
      linarith only [hα₂_gt78, hα_pos])
  have h3 : |convB B₂ (indSet B₂) (balInd A₂ B₂) (twiceG v)| < 1 / 32 := by
    rwa [convB_comm]
  linarith only [h1, convB_normInd_decomp B₂ A₂ (twiceG v),
    neg_le_abs (convB B₂ (balInd A₂ B₂) (balInd A₂ B₂) (twiceG v)),
    (abs_lt.mp h2).left, (abs_lt.mp h3).left]

private lemma lemma_2_2_avg_phi {Γ A' : Finset (Vec n M)} {ρ₂ ρ₃ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ)) (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₂) (bohr Γ ρ₂))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₃) (bohr Γ ρ₃)) :
    let B₂ := bohr Γ ρ₂; let B₃ := bohr Γ ρ₃; let A₂ := A' ∩ B₂; let A₃ := A' ∩ B₃
    (∀ w, |convB B₂ (balInd A₂ B₂) (balInd A₂ B₂) w| ≤ 2 * (dens A₂ B₂)⁻¹) ∧
    (13 / 16 : ℝ) * dens A₃ B₃ <
      avg B₃ fun v => indSet A₃ v * |convB B₂ (balInd A₂ B₂) (balInd A₂ B₂) (twiceG v)| := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := dens A₂ B₂
  set α₃ := dens A₃ B₃
  have hB₂_pos := card_bohr_pos Γ hreg₂.left.le
  have hB₃_pos : (0 : ℝ) < (B₃.card : ℝ) := card_bohr_pos Γ hreg₃.left.le
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  refine ⟨abs_convB_balanced_le inter_subset_right (bohr_nonempty Γ hreg₂.left.le) hα₂_pos, ?_⟩
  have hdiag : avg B₃ (fun v => indSet A₃ v * convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v)) <
      (1 / 16 : ℝ) * α₃ := by
    have hsum_a2 :
        avg B₃ (fun v => indSet A₃ v * convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v)) ≤
          α₃ / (α₂ ^ 2 * (B₂.card : ℝ)) := by
      rw [avg, sum_indSet_mul_subset inter_subset_right]
      exact (mul_le_mul_of_nonneg_left
        (sum_le_sum fun v hv => convB_threeAPFree_diag_le hfree' (mem_inter.mp hv).left)
        (by positivity)).trans_eq (by
          rw [sum_const, nsmul_eq_mul, inv_eq_one_div, one_div_pow]
          change (1 / (B₃.card : ℝ)) * ((A₃.card : ℝ) * (1 / α₂ ^ 2 / (B₂.card : ℝ))) =
            ((A₃.card : ℝ) / (B₃.card : ℝ)) / (α₂ ^ 2 * (B₂.card : ℝ))
          ring)
    have hdenom : (16 : ℝ) < α₂ ^ 2 * (B₂.card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hα₂_gt78 (by positivity) (by norm_num : 2 ≠ 0)) hB₂_pos
      linarith only [hmul, hHB, show ((7 / 8 : ℝ) * α) ^ 2 * (B₂.card : ℝ) =
        (49 / 64 : ℝ) * (α ^ 2 * (B₂.card : ℝ)) by ring]
    exact hsum_a2.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hdenom, hα₃_pos]))
  have hpt : ∀ v ∈ B₃, (59 / 64 : ℝ) - convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v) <
      |convB B₂ (balInd A₂ B₂) (balInd A₂ B₂) (twiceG v)| :=
    fun v hv => abs_convB_bal_gt_of_bohr hreg₂ hα_pos hα_le1 hρ₃_hi inter_subset_right hα₂_gt78 hv
  have hsum_strict :
      avg B₃ (fun v => indSet A₃ v *
          ((59 / 64 : ℝ) - convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v))) <
        avg B₃ fun v => indSet A₃ v * |convB B₂ (balInd A₂ B₂) (balInd A₂ B₂) (twiceG v)| := by
    obtain ⟨v₀, hv₀⟩ := nonempty_of_dens_pos hα₃_pos
    refine mul_lt_mul_of_pos_left (sum_lt_sum (fun v hv =>
      mul_le_mul_of_nonneg_left (hpt v hv).le (indSet_nonneg _ _))
      ⟨v₀, (mem_inter.mp hv₀).right, ?_⟩) (by positivity)
    rw [show indSet A₃ v₀ = 1 by simp [indSet, hv₀], one_mul, one_mul]
    exact hpt v₀ (mem_inter.mp hv₀).right
  have hsum_split :
      avg B₃ (fun v => indSet A₃ v *
          ((59 / 64 : ℝ) - convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v))) =
        (59 / 64 : ℝ) * α₃ -
          avg B₃ (fun v => indSet A₃ v * convB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (twiceG v)) := by
    rw [avg_congr fun _ _ => mul_sub .., avg_sub,
      avg_congr fun _ _ => mul_comm (indSet A₃ _) (59 / 64 : ℝ), avg_mul_left,
      avg_indSet_subset inter_subset_right]
  linarith

private lemma avg_shift_abs_convB_gt {Γ A' : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₃ : IsRegularBohr Γ ρ₃) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * maxRank Γ)) * ρ₃)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₂) (bohr Γ ρ₂))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₃) (bohr Γ ρ₃))
    {φ : Vec n M → ℝ} (hφ_bdd : ∀ w, |φ w| ≤ 2 * (dens (A' ∩ bohr Γ ρ₂) (bohr Γ ρ₂))⁻¹)
    (havg_phi : (13 / 16 : ℝ) * dens (A' ∩ bohr Γ ρ₃) (bohr Γ ρ₃) <
      avg (bohr Γ ρ₃) fun v => indSet (A' ∩ bohr Γ ρ₃) v * |φ (twiceG v)|)
    {s₁ : Vec n M} (hs₁ : s₁ ∈ bohr Γ ρ₄) :
    (3 / 4 : ℝ) * dens (A' ∩ bohr Γ ρ₃) (bohr Γ ρ₃) <
      avg (bohr Γ ρ₃) fun u => indSet (A' ∩ bohr Γ ρ₃) (u + s₁) * |φ (twiceG s₁ + twiceG u)| := by
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := dens A₂ B₂
  set α₃ := dens A₃ B₃
  have hB₃_pos : (0 : ℝ) < (B₃.card : ℝ) := card_bohr_pos Γ hreg₃.left.le
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  obtain ⟨hη₄_0, hη₄_le, h200dη₄, _⟩ := regularBohr_eta_bounds Γ (c := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2)
    (by positivity) (by nlinarith only [show (2 : ℝ) ^ (-7 : ℤ) ≤ 1 by norm_num, hα_pos, hα_le1])
  set η₄ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * maxRank Γ)
  have hrew : ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| =
      ∑ v : Vec n M, indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) := by
    trans ∑ u : Vec n M, indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|)
    · rw [← sum_indSet_mul_subset (subset_univ B₃)]
      exact sum_congr rfl fun u _ => by simp only [twiceG_add, add_comm (twiceG s₁)]
    · exact Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun u => by
        change indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) =
          indSet B₃ ((u + s₁) - s₁) * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|)
        rw [add_sub_cancel_right]
  have hdiff : avg B₃ (fun v => indSet A₃ v * |φ (twiceG v)|) -
      avg B₃ (fun u => indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|) < (1 / 16 : ℝ) * α₃ := by
    rw [avg, avg, ← sum_indSet_mul_subset (subset_univ B₃), hrew, ← mul_sub, ← sum_sub_distrib]
    have hbound : ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
        indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|)) ≤
        (2 * α₂⁻¹) * (200 * (Γ.card : ℝ) * η₄ * (B₃.card : ℝ)) :=
      ((sum_le_sum (g := fun v => (2 * α₂⁻¹) * |indSet B₃ v - indSet B₃ (v - s₁)|) fun v _ => by
          rw [← sub_mul]
          have hle : indSet A₃ v * |φ (twiceG v)| ≤ 2 * α₂⁻¹ :=
            (mul_le_mul (indSet_le_one _ _) (hφ_bdd _) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          exact ((mul_le_mul_of_nonneg_right (le_abs_self _)
            (mul_nonneg (indSet_nonneg _ _) (abs_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hle (abs_nonneg _))).trans_eq (mul_comm _ _)).trans_eq
        (mul_sum ..).symm).trans (mul_le_mul_of_nonneg_left
          (by simpa only [indSet] using
            card_bohr_symmDiff_le hreg₃ hη₄_0 hη₄_le (bohr_mono Γ hρ₄_hi hs₁)) (by positivity))
    have hdiv_le : (1 / (B₃.card : ℝ)) * _ ≤ 2 * α₂⁻¹ * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) :=
      (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
        ((show (1 / (B₃.card : ℝ)) * ((2 * α₂⁻¹) * (200 * (Γ.card : ℝ) * η₄ * (B₃.card : ℝ))) =
            (2 * α₂⁻¹) * (200 * (Γ.card : ℝ) * η₄) by field_simp [hB₃_pos.ne']).trans_le
          (mul_le_mul_of_nonneg_left h200dη₄ (by positivity)))
    refine hdiv_le.trans_lt ?_
    rw [show 2 * α₂⁻¹ * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) = (1 / 64 : ℝ) * α ^ 2 / α₂ by
        norm_num [div_eq_mul_inv]
        ring,
      div_lt_iff₀ hα₂_pos]
    have hprod := mul_lt_mul'' hα₃_gt78 hα₂_gt78 (by positivity) (by positivity)
    nlinarith only [hprod, sq_pos_of_pos hα_pos]
  linarith

private lemma lemma_2_2_shift_holder (hodd : Odd M) {Γ A' : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * maxRank Γ)) * ρ₃)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ)) (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₂) (bohr Γ ρ₂))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < dens (A' ∩ bohr Γ ρ₃) (bohr Γ ρ₃)) :
    let B₂ := bohr Γ ρ₂; let B₃ := bohr Γ ρ₃
    let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / dens (A' ∩ B₃) B₃))
    2 ≤ p₁ ∧ (1 / 2 : ℝ) ^ p₁ < avg (bohr (Γ.image halfG) ρ₄) fun r₁ =>
      avg (bohr (Γ.image halfG) ρ₃) fun r₂ =>
        (convB B₂ (balInd (A' ∩ B₂) B₂) (balInd (A' ∩ B₂) B₂) (r₁ + r₂)) ^ p₁ := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set B₄ := bohr Γ ρ₄
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₃ := dens A₃ B₃
  have hB₃_ne : B₃.Nonempty := bohr_nonempty Γ hreg₃.left.le
  have hB₄_ne : B₄.Nonempty := bohr_nonempty Γ hreg₄.left.le
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₃_le1 : α₃ ≤ 1 := dens_le_one inter_subset_right hB₃_ne
  set p₁ : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  have hp₁_ge2 : 2 ≤ p₁ := (rpow_one_div_le_sqrt_two hα₃_pos hα₃_le1).left
  refine ⟨hp₁_ge2, ?_⟩
  let φ : Vec n M → ℝ := convB B₂ (balInd A₂ B₂) (balInd A₂ B₂)
  obtain ⟨hφ_bdd, havg_phi⟩ := lemma_2_2_avg_phi hreg₂ hreg₃ hα_pos hα_le1 hρ₃_hi hHB hfree'
    hα₂_gt78 hα₃_gt78
  have havg_prod : (3 / 4 : ℝ) <
      avg (B₄ ×ˢ B₃) fun p =>
        |φ (twiceG p.fst + twiceG p.snd)| * (α₃⁻¹ * indSet A₃ (p.snd + p.fst)) := by
    rw [avg_product]
    refine const_lt_avg hB₄_ne fun s₁ hs₁ => ?_
    have h1 := mul_lt_mul_of_pos_left (avg_shift_abs_convB_gt hreg₃ hα_pos hα_le1 hρ₄_hi
      hα₂_gt78 hα₃_gt78 hφ_bdd havg_phi hs₁) (inv_pos.mpr hα₃_pos)
    rw [mul_comm (3 / 4 : ℝ) α₃, ← mul_assoc, inv_mul_cancel₀ hα₃_pos.ne', one_mul] at h1
    exact h1.trans_eq (by
      rw [← avg_mul_left]
      exact avg_congr fun _ _ => by ring)
  have hpq := Real.HolderConjugate.conjExponent
    (by exact_mod_cast (by omega : 1 < p₁) : (1 : ℝ) < p₁)
  have hhold := avg_holder (B₄ ×ˢ B₃) (f := fun p => |φ (twiceG p.fst + twiceG p.snd)|)
    (g := fun p => α₃⁻¹ * indSet A₃ (p.snd + p.fst))
    (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (by positivity) (indSet_nonneg _ _)) hpq
  have havg_ind : avg (B₄ ×ˢ B₃) (fun p => indSet A₃ (p.snd + p.fst)) ≤ α₃ := by
    rw [avg_product]
    refine avg_le_const hB₄_ne fun s₁ _ =>
      (mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg fun _ => indSet_nonneg _ _).trans_eq
        ((Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun _ => rfl).trans (sum_indSet A₃)))
        (by positivity)).trans_eq (one_div_mul_eq_div _ _)
  have hbase_nn : 0 ≤ avg (B₄ ×ˢ B₃) fun p => |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ) :=
    avg_nonneg fun _ _ => by positivity
  have hLp_gt : (1 / 2 : ℝ) <
      (avg (B₄ ×ˢ B₃) fun p => |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) := by
    have hhold' := (havg_prod.trans_le hhold).trans_le
      (mul_le_mul_of_nonneg_left (lp_norm_scaled_indSet_le_sqrt_two hα₃_pos hα₃_le1 hpq havg_ind)
        (Real.rpow_nonneg hbase_nn _))
    have hsqrt2 : (1 / 2 : ℝ) * Real.sqrt 2 < 3 / 4 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num)
    exact lt_of_mul_lt_mul_right (hsqrt2.trans hhold') (Real.sqrt_pos.mpr (by norm_num)).le
  have hpow_gt : (1 / 2 : ℝ) ^ p₁ <
      avg (B₄ ×ˢ B₃) fun p => (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ := by
    have hlt := pow_lt_pow_left₀ hLp_gt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : p₁ ≠ 0)
    rw [one_div (p₁ : ℝ), Real.rpow_inv_natCast_pow hbase_nn (by omega)] at hlt
    exact hlt.trans_eq (avg_congr fun p _ => by
      rw [Real.rpow_natCast]
      exact Even.pow_abs (even_two_mul _) _)
  refine hpow_gt.trans_eq ?_
  rw [avg_product, ← image_twiceG_bohr hodd Γ ρ₄, ← image_twiceG_bohr hodd Γ ρ₃,
    avg_image _ (twiceG_injective hodd)]
  exact avg_congr fun s₁ _ => (avg_image B₃ (twiceG_injective hodd)
    fun r₂ => (φ (twiceG s₁ + r₂)) ^ p₁).symm

/-- Lemma 2.2: Three-scale alignment and shift-before-Hölder lifting with zero `L²` radius loss. -/
public lemma lemma_2_2_alignment_and_holder (hodd : Odd M) {Γ A : Finset (Vec n M)}
    {ρ ρ₂ ρ₃ ρ₄ : ℝ} (hreg : IsRegularBohr Γ ρ) (hfree : ThreeAPFree (A : Set (Vec n M)))
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < dens (A ∩ bohr Γ ρ) (bohr Γ ρ))
    (hρ₂_hi : ρ₂ ≤ (2 ^ (-25 : ℤ) * dens (A ∩ bohr Γ ρ) (bohr Γ ρ) / (200 * maxRank Γ)) * ρ)
    (hρ₃_hi : ρ₃ ≤ (2 ^ (-7 : ℤ) * dens (A ∩ bohr Γ ρ) (bohr Γ ρ) / (200 * maxRank Γ)) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ (2 ^ (-7 : ℤ) * (dens (A ∩ bohr Γ ρ) (bohr Γ ρ)) ^ 2 / (200 * maxRank Γ)) * ρ₃)
    (hHB : 32 ≤ (dens (A ∩ bohr Γ ρ) (bohr Γ ρ)) ^ 2 * ((bohr Γ ρ₂).card : ℝ)) :
    let α := dens (A ∩ bohr Γ ρ) (bohr Γ ρ)
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      dens (A ∩ (bohr Γ ρ₂).image (· + x₀)) (bohr Γ ρ₂)) ∨
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      dens (A ∩ (bohr Γ ρ₃).image (· + x₀)) (bohr Γ ρ₃)) ∨
    (∃ x₀ : Vec n M,
      let A' := A.image (· - x₀); let B₂ := bohr Γ ρ₂; let B₃ := bohr Γ ρ₃
      let α₂ := dens (A' ∩ B₂) B₂; let α₃ := dens (A' ∩ B₃) B₃
      let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₂ ∧ α₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₃ ∧ α₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      2 ≤ p₁ ∧ (1 / 2 : ℝ) ^ p₁ < avg (bohr (Γ.image halfG) ρ₄) fun r₁ =>
        avg (bohr (Γ.image halfG) ρ₃) fun r₂ =>
          (convB B₂ (balInd (A' ∩ B₂) B₂) (balInd (A' ∩ B₂) B₂) (r₁ + r₂)) ^ p₁) := by
  classical
  dsimp only
  set B₀ := bohr Γ ρ
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set α := dens (A ∩ B₀) B₀
  have hB₀_ne : B₀.Nonempty := bohr_nonempty Γ hreg.left.le
  have hα_le1 : α ≤ 1 := dens_le_one inter_subset_right hB₀_ne
  by_cases hinc2 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ dens (A ∩ B₂.image (· + x₀)) B₂
  · exact Or.inl hinc2
  by_cases hinc3 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ dens (A ∩ B₃.image (· + x₀)) B₃
  · exact Or.inr (Or.inl hinc3)
  right
  right
  push Not at hinc2 hinc3
  obtain ⟨hη₂_0, hη₂_le, h200dη₂, _⟩ := regularBohr_eta_bounds Γ (c := (2 : ℝ) ^ (-25 : ℤ) * α)
    (by positivity) (by nlinarith only [show (2 : ℝ) ^ (-25 : ℤ) ≤ 1 by norm_num, hα_pos, hα_le1])
  obtain ⟨_, _, _, hη₃_le1⟩ := regularBohr_eta_bounds Γ (c := (2 : ℝ) ^ (-7 : ℤ) * α)
    (by positivity) (by nlinarith only [show (2 : ℝ) ^ (-7 : ℤ) ≤ 1 by norm_num, hα_pos, hα_le1])
  set η₂ : ℝ := (2 : ℝ) ^ (-25 : ℤ) * α / (200 * maxRank Γ)
  have hB₂_sub : B₂ ⊆ bohr Γ (η₂ * ρ) := bohr_mono Γ hρ₂_hi
  have hB₃_sub : B₃ ⊆ bohr Γ (η₂ * ρ) :=
    (bohr_mono Γ (hρ₃_hi.trans (mul_le_of_le_one_left hreg₂.left.le hη₃_le1))).trans hB₂_sub
  have havg2 : α - (2 : ℝ) ^ (-25 : ℤ) * α ≤ avg B₀ fun x₀ => dens (A ∩ B₂.image (· + x₀)) B₂ :=
    (sub_le_sub_left h200dη₂ α).trans
      (avg_inter_shift_bohr (A := A) hreg hη₂_0 hη₂_le (bohr_nonempty Γ hreg₂.left.le) hB₂_sub)
  have havg3 : α - (2 : ℝ) ^ (-25 : ℤ) * α ≤ avg B₀ fun x₀ => dens (A ∩ B₃.image (· + x₀)) B₃ :=
    (sub_le_sub_left h200dη₂ α).trans
      (avg_inter_shift_bohr (A := A) hreg hη₂_0 hη₂_le (bohr_nonempty Γ hreg₃.left.le) hB₃_sub)
  obtain ⟨x₀, hx₀B₀, hx₀_ge⟩ := exists_ge_of_avg_ge hB₀_ne
    (f := fun x₀ => dens (A ∩ B₂.image (· + x₀)) B₂ + dens (A ∩ B₃.image (· + x₀)) B₃)
    (c := (2 - (2 : ℝ) ^ (-24 : ℤ)) * α) (by
      rw [avg_add, show (2 : ℝ) ^ (-24 : ℤ) = 2 * (2 : ℝ) ^ (-25 : ℤ) by norm_num]
      linarith only [havg2, havg3])
  refine ⟨x₀, ?_⟩
  set A' := A.image (· - x₀)
  have hα₂_hi : dens (A' ∩ B₂) B₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := by
    simp only [A', dens_inter_image_sub]
    exact hinc2 x₀ hx₀B₀
  have hα₃_hi : dens (A' ∩ B₃) B₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := by
    simp only [A', dens_inter_image_sub]
    exact hinc3 x₀ hx₀B₀
  have hx₀_ge' : (2 - (2 : ℝ) ^ (-24 : ℤ)) * α ≤ dens (A' ∩ B₂) B₂ + dens (A' ∩ B₃) B₃ := by
    simpa only [A', dens_inter_image_sub] using hx₀_ge
  have hconst_mul : ((2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-22 : ℤ)) * α < (2 : ℝ) ^ (-21 : ℤ) * α :=
    mul_lt_mul_of_pos_right (by norm_num) hα_pos
  have hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < dens (A' ∩ B₂) B₂ := by
    linarith only [hx₀_ge', hα₃_hi, hconst_mul]
  have hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < dens (A' ∩ B₃) B₃ := by
    linarith only [hx₀_ge', hα₂_hi, hconst_mul]
  have hshift := lemma_2_2_shift_holder hodd hreg₂ hreg₃ hreg₄ hα_pos hα_le1 hρ₃_hi hρ₄_hi hHB
    (threeAPFree_image_sub hfree x₀) (seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo)
    (seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo)
  exact ⟨hα₂_lo, hα₂_hi, hα₃_lo, hα₃_hi, hshift.left, hshift.right⟩

end Alignment

end Cslib.Combinatorics.Additive.KelleyMeka
