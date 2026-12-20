/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Fourier
public import CslibFrontier.Init

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 2.6: Large-Spectrum Mass, Smoothed Riesz-Product Local Chang, and Density Increment

Proves the three steps of Lemma 2.6:
1. `lemma_2_6_step1_large_spectrum`: Plancherel + Parseval concentrate `> 2^{-18} |B₂| |G|`
   of `f̃₂` energy onto `largeSpec T₀`.
2. `lemma_2_6_step2_maximal_chang`: smoothed Riesz-product bound for a maximal `θ`-dissociated
   subset `Λ ⊆ largeSpec T₀`, giving character flatness `‖μ̃_{B_new}(γ)‖ > 3 / 4` on `largeSpec T₀`.
3. `lemma_2_6_step3_density_increment`: Parseval + regular-Bohr shell error bounds produce a
   translate `xStar` with `(1 + 2^{-22}) * α` density on `B_new`.
-/

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section LocalChang

variable {n M : ℕ} [NeZero M]

open scoped Classical in
/-- Large spectrum `{γ : 1 / 2 ≤ ‖μ̃_{T₀}(γ)‖}` of the uniform measure `indProb T₀`. -/
public noncomputable def largeSpec (T₀ : Finset (Vec n M)) : Finset (Vec n M) :=
  univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖

private def IsThetaDissociated (W : Vec n M → ℝ) (θ : ℝ) (Λ : Finset (Vec n M)) : Prop :=
  ∀ ε : Vec n M → ℤ, (∀ γ ∈ Λ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
    (∃ γ ∈ Λ, ε γ ≠ 0) → ‖fourier W (∑ γ ∈ Λ, ε γ • γ)‖ ≤ θ

private lemma IsThetaDissociated.mono {W : Vec n M → ℝ} {θ : ℝ} {Λ₀ Λ : Finset (Vec n M)}
    (hsub : Λ₀ ⊆ Λ) (hΛ : IsThetaDissociated W θ Λ) : IsThetaDissociated W θ Λ₀ := by
  classical
  intro ε hε_vals ⟨γ₀, hγ₀, hnz⟩
  let extε : Vec n M → ℤ := fun γ => if γ ∈ Λ₀ then ε γ else 0
  rw [show ∑ γ ∈ Λ₀, ε γ • γ = ∑ γ ∈ Λ, extε γ • γ from
    (sum_congr rfl fun γ hγ => by simp [extε, hγ]).trans
      (sum_subset hsub fun γ _ hnot => by simp [extε, hnot])]
  exact hΛ extε (fun γ _ => by
    dsimp only [extε]
    split_ifs with h
    exacts [hε_vals γ h, Or.inr (Or.inl rfl)])
    ⟨γ₀, hsub hγ₀, by simp [extε, hγ₀, hnz]⟩

private lemma fourier_balInd_weighted_gt {B₂ A₂ T₀ : Finset (Vec n M)} (hB₂ : B₂.Nonempty)
    (hT₀ : T₀.Nonempty) {k₂ : ℕ} (z₀ : Vec n M)
    (hcorr : 1 + (1 / 128 : ℝ) < avg (piPow k₂ T₀) fun t => avg (piPow k₂ T₀) fun t' =>
      corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :
    (2 : ℝ) ^ (-17 : ℤ) < (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ : Vec n M, ‖fourier (balInd A₂ B₂) γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
  set a₂ := normInd A₂ B₂
  set b₂ := indSet B₂
  set f₂ := balInd A₂ B₂
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hplanch : 1 + (1 / 128 : ℝ) < (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) :=
    hcorr.trans_le ((show _ = _ by simp only [corrB, avg_mul_left]).symm.trans_le
      ((mul_le_mul_of_nonneg_left (plancherel_kfold_corr a₂ T₀ k₂ z₀)
        (by positivity : (0 : ℝ) ≤ 1 / (B₂.card : ℝ))).trans_eq
        (by rw [← mul_assoc, one_div_mul_one_div])))
  have hb₂_mass : (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_fourier_indProb_le_one hT₀ γ))) (by positivity)).trans_eq
      (by rw [← one_div_mul_one_div, mul_assoc, parseval_indSet B₂, one_div_mul_cancel hB₂_pos.ne'])
  have hcs_split : ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
      (1 + 1 / 256 : ℝ) * ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) +
        257 * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun γ _ => ?_
    have hadd : fourier a₂ γ = fourier b₂ γ + fourier f₂ γ := by
      rw [show a₂ = fun x => b₂ x + f₂ x from funext (normInd_eq_add_balInd A₂ B₂), fourier_add]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hadd ▸ norm_add_le _ _) 2
    have hnorm : ‖fourier a₂ γ‖ ^ 2 ≤ (1 + 1 / 256 : ℝ) * ‖fourier b₂ γ‖ ^ 2 +
        257 * ‖fourier f₂ γ‖ ^ 2 := by
      nlinarith only [hsq, sq_nonneg (‖fourier b₂ γ‖ / 16 - 16 * ‖fourier f₂ γ‖)]
    exact (mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
  have hmul_c := mul_le_mul_of_nonneg_left hcs_split
    (by positivity : (0 : ℝ) ≤ 1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n)))
  linarith only [hplanch, hb₂_mass, hmul_c,
    show (2 : ℝ) ^ (-17 : ℤ) < (1 / 256 : ℝ) / 257 by norm_num]

/-- Lemma 2.6 Step 1: large-spectrum mass `∑_{γ ∈ largeSpec T₀} |f̃₂(γ)|² > 2^{-18} |B₂| |G|`. -/
public lemma lemma_2_6_step1_large_spectrum {B₂ A₂ T₀ : Finset (Vec n M)} (hB₂ : B₂.Nonempty)
    (hA₂_sub : A₂ ⊆ B₂) (hA₂_ne : A₂.Nonempty) (hT₀ : T₀.Nonempty) {k₂ : ℕ} (z₀ : Vec n M)
    (hk₂_lb : 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / dens A₂ B₂) ≤ (k₂ : ℝ))
    (hcorr : 1 + (1 / 128 : ℝ) < avg (piPow k₂ T₀) fun t => avg (piPow k₂ T₀) fun t' =>
      corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :
    (2 : ℝ) ^ (-18 : ℤ) < (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ ∈ largeSpec T₀, ‖fourier (balInd A₂ B₂) γ‖ ^ 2 := by
  classical
  set α₂ := dens A₂ B₂
  set f₂ := balInd A₂ B₂
  set Δ := largeSpec T₀
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_pos : 0 < α₂ := dens_pos hA₂_ne hB₂
  have hf₂_full := fourier_balInd_weighted_gt hB₂ hT₀ z₀ hcorr
  have hf₂_parseval :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 ≤ α₂⁻¹ := by
    rw [← one_div_mul_one_div, mul_assoc, ← parseval f₂, sum_sq_balanced_ind hA₂_sub hB₂ hα₂_pos,
      ← mul_assoc, one_div_mul_cancel hB₂_pos.ne', one_mul]
    exact sub_le_self _ zero_le_one
  have h2k2_le : (1 / 2 : ℝ) ^ (2 * k₂) ≤ (2 : ℝ) ^ (-18 : ℤ) * α₂ := by
    have hpow := (Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.mpr hα₂_pos)).mp (by
      rw [Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
      linarith only [hk₂_lb] :
      Real.logb 2 (1 / α₂) ≤ ((2 * k₂ : ℕ) : ℝ) + ((-18 : ℤ) : ℝ))
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_intCast, div_le_iff₀ hα₂_pos] at hpow
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ (2 * k₂))] at hpow
  have hout : (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ ∈ Δᶜ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ (2 : ℝ) ^ (-18 : ℤ) := by
    have hsum_le : ∑ γ ∈ Δᶜ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        ((2 : ℝ) ^ (-18 : ℤ) * α₂) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 := by
      rw [mul_sum]
      refine (sum_le_sum fun γ hγ => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => by positivity)
      have hlt : ‖fourier (indProb T₀) γ‖ ≤ 1 / 2 := (not_le.mp (by
        simpa only [Δ, largeSpec, mem_compl, mem_filter, mem_univ, true_and] using hγ)).le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) hlt (2 * k₂)).trans h2k2_le) (sq_nonneg _)
    calc (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * _
        ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) *
            ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
      _ ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) * α₂⁻¹ :=
          mul_le_mul_of_nonneg_left hf₂_parseval (by positivity)
      _ = (2 : ℝ) ^ (-18 : ℤ) := by rw [mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', mul_one]
  have hin_c : (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_fourier_indProb_le_one hT₀ γ))) (by positivity)
  rw [← Finset.sum_add_sum_compl Δ
      (fun γ => ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂)), mul_add] at hf₂_full
  linarith only [hf₂_full, hout, hin_c,
    show (2 : ℝ) ^ (-17 : ℤ) - (2 : ℝ) ^ (-18 : ℤ) = (2 : ℝ) ^ (-18 : ℤ) by norm_num]

private lemma riesz_product_weighted_sum_lt_two {W : Vec n M → ℝ} (hW_nn : ∀ x, 0 ≤ W x)
    (hW_sum : ∑ x : Vec n M, W x = 1) {Λ : Finset (Vec n M)}
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ.card : ℤ))) Λ)
    {ω : Vec n M → ℂ} (hω_norm : ∀ γ ∈ Λ, ‖ω γ‖ = 1) :
    ∑ x : Vec n M, W x * ∏ γ ∈ Λ, (1 + (1 / 4 : ℝ) * (ω γ * char γ x).re) < 2 := by
  classical
  set q := Λ.card
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  let u : Vec n M → Vec n M → ℝ := fun γ x => (1 / 4 : ℝ) * (ω γ * char γ x).re
  let P : Vec n M → ℝ := fun x => ∏ γ ∈ Λ, (1 + u γ x)
  have hP_pos (x : Vec n M) : 0 < P x := prod_pos fun γ hγ => by
    have hre : |(ω γ * char γ x).re| ≤ 1 := by
      simpa only [norm_mul, hω_norm γ hγ, norm_char, mul_one] using
        Complex.abs_re_le_norm (ω γ * char γ x)
    dsimp only [u]
    linarith [(abs_le.mp hre).left]
  let sv : Fin 3 → ℤ | 0 => -1 | 1 => 0 | 2 => 1
  let c : Vec n M → Fin 3 → ℂ := fun γ => fun
    | 0 => (1 / 8 : ℂ) * starRingEnd ℂ (ω γ) | 1 => 1 | 2 => (1 / 8 : ℂ) * ω γ
  have hP_exp (x : Vec n M) : ((P x : ℝ) : ℂ) = ∑ ε : Λ → Fin 3,
      (∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x := by
    dsimp only [P]
    rw [Complex.ofReal_prod, ← prod_coe_sort Λ (fun γ => ((1 + u γ x : ℝ) : ℂ)),
      prod_congr rfl fun γ _ => (show ((1 + u γ.val x : ℝ) : ℂ) =
          ∑ k : Fin 3, c γ.val k * char (sv k • γ.val) x by
        rw [Fin.sum_univ_three]
        simp only [u, c, sv, zero_smul, one_smul, neg_smul, char_zero_left, char_neg_left, mul_one]
        push_cast
        rw [Complex.re_eq_add_conj (ω γ.val * char γ.val x), map_mul]
        ring),
      Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib, char_sum_left]
  have hsum_C : ((∑ x : Vec n M, W x * P x : ℝ) : ℂ) =
      ∑ ε : Λ → Fin 3, (∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val)) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hP_exp, fourier_eq_sum, char_neg_left, Complex.conj_conj]
    sum_ring
  let ε0 : Λ → Fin 3 := fun _ => 1
  have hprod1 : ∏ γ : Λ, c γ.val (ε0 γ) = 1 := prod_eq_one fun _ _ => rfl
  have hε0_val : (∏ γ : Λ, c γ.val (ε0 γ)) * fourier W (-(∑ γ : Λ, sv (ε0 γ) • γ.val)) = 1 := by
    rw [hprod1, sum_eq_zero fun _ _ => zero_smul _ _, neg_zero, fourier_zero, hW_sum, one_mul,
      Complex.ofReal_one]
  have hnorm_sum_c : ∑ ε : Λ → Fin 3, ‖∏ γ : Λ, c γ.val (ε γ)‖ = (5 / 4 : ℝ) ^ q := by
    rw [sum_congr rfl fun _ _ => norm_prod _ _,
      (Fintype.prod_sum (fun (γ : Λ) (k : Fin 3) => ‖c γ.val k‖)).symm,
      prod_congr rfl fun γ _ => show (∑ k : Fin 3, ‖c γ.val k‖) = 5 / 4 by
        rw [Fin.sum_univ_three]
        simp only [c, norm_mul, RCLike.norm_conj, hω_norm γ.val γ.property, mul_one, norm_one]
        norm_num, prod_const, card_univ, Fintype.card_coe]
  have hbound_C : ‖((∑ x : Vec n M, W x * P x : ℝ) : ℂ)‖ ≤ 1 + θ * ((5 / 4 : ℝ) ^ q - 1) := by
    rw [hsum_C, ← add_sum_erase univ _ (mem_univ ε0), hε0_val]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ?_
    have hterm_le (ε) (hε : ε ∈ univ.erase ε0) :
        ‖(∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val))‖ ≤
          θ * ‖∏ γ : Λ, c γ.val (ε γ)‖ := by
      rw [norm_mul, fourier_neg_freq, RCLike.norm_conj, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      let extε : Vec n M → ℤ := fun γ => if h : γ ∈ Λ then sv (ε ⟨γ, h⟩) else 0
      have hext_nz : ∃ γ ∈ Λ, extε γ ≠ 0 := by
        have hex : ∃ γ : Λ, ε γ ≠ 1 := by
          by_contra hall
          push Not at hall
          exact (mem_erase.mp hε).left (funext hall)
        obtain ⟨γ, hγne⟩ := hex
        refine ⟨γ.val, γ.property, ?_⟩
        simp only [extε, γ.property, dite_true]
        match h : ε γ with | 0 | 2 => simp [sv] | 1 => exact (hγne h).elim
      rw [show ∑ γ : Λ, sv (ε γ) • γ.val = ∑ γ ∈ Λ, extε γ • γ by
        rw [← sum_coe_sort Λ (fun γ => extε γ • γ)]
        exact sum_congr rfl fun γ _ => by simp only [extε, γ.property, dite_true]]
      exact hΛ_diss extε (fun γ hγ => by
        simp only [extε, hγ, dite_true]
        match ε ⟨γ, hγ⟩ with | 0 | 1 | 2 => simp [sv]) hext_nz
    refine ((norm_sum_le _ _).trans (sum_le_sum hterm_le)).trans_eq ?_
    rw [← mul_sum]
    congr 1
    have hsplit := add_sum_erase univ (fun ε : Λ → Fin 3 => ‖∏ γ : Λ, c γ.val (ε γ)‖) (mem_univ ε0)
    rw [hnorm_sum_c, hprod1, norm_one] at hsplit
    linarith
  rw [Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun x _ => mul_nonneg (hW_nn x) (hP_pos x).le)] at hbound_C
  have hθ_cancel : θ * (5 / 4 : ℝ) ^ q = 1 := by
    rw [← zpow_natCast (5 / 4 : ℝ) q, ← zpow_add₀ (by norm_num : (5 / 4 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero]
  linarith [mul_sub θ ((5 / 4 : ℝ) ^ q) 1, show (0 : ℝ) < θ from zpow_pos (by norm_num) _]

private lemma lemma_2_6_step2_riesz_bound {T₀ R' : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ R')
    (hT₀_ne : T₀.Nonempty) {Rp_card : ℕ} (hRp_pos : (0 : ℝ) < (Rp_card : ℝ))
    (hRp_lt : (Rp_card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ))
    {W : Vec n M → ℝ} (hW_nn : ∀ x, 0 ≤ W x) (hW_sum : ∑ x : Vec n M, W x = 1)
    (hW_flat : ∀ x ∈ R', W x = 1 / (Rp_card : ℝ)) {Λ : Finset (Vec n M)}
    (hΛ_large : ∀ γ ∈ Λ, (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖)
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ.card : ℤ))) Λ) :
    Λ.card ≤ Nat.floor (16 * Real.log (5 / (2 * dens T₀ R'))) := by
  classical
  set τ := dens T₀ R'
  set q := Λ.card
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hR'_pos : (0 : ℝ) < (R'.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hT₀_ne.card_pos (card_le_card hT₀_sub))
  let ω : Vec n M → ℂ := fun γ => fourier (indProb T₀) γ / (‖fourier (indProb T₀) γ‖ : ℂ)
  let u : Vec n M → Vec n M → ℝ := fun γ x => (1 / 4 : ℝ) * (ω γ * char γ x).re
  let P : Vec n M → ℝ := fun x => ∏ γ ∈ Λ, (1 + u γ x)
  have hω_norm (γ) (hγ : γ ∈ Λ) : ‖ω γ‖ = 1 := by
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hu_bdd (γ) (hγ : γ ∈ Λ) (x : Vec n M) : |u γ x| ≤ 1 / 4 := by
    have hre : |(ω γ * char γ x).re| ≤ 1 := by
      simpa only [norm_mul, hω_norm γ hγ, norm_char, mul_one] using
        Complex.abs_re_le_norm (ω γ * char γ x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith only [hre]
  have h1u_pos (γ) (hγ : γ ∈ Λ) (x : Vec n M) : 0 < 1 + u γ x := by
    linarith only [(abs_le.mp (hu_bdd γ hγ x)).left]
  have hP_pos (x : Vec n M) : 0 < P x := prod_pos fun γ hγ => h1u_pos γ hγ x
  have hu_avg (γ) (hγ : γ ∈ Λ) : (1 / 8 : ℝ) ≤ avg T₀ (u γ) := by
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    have hc : (1 / (T₀.card : ℂ)) * ∑ x ∈ T₀, (ω γ * char γ x) =
        ((‖fourier (indProb T₀) γ‖ : ℝ) : ℂ) := by
      rw [← mul_sum, mul_left_comm, (conj_fourier_indProb T₀ γ).symm]
      dsimp only [ω]
      rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
      push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re, show (1 / (T₀.card : ℂ)) = (((1 / (T₀.card : ℝ)) : ℝ) : ℂ) by
        push_cast
        rfl,
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    have heq : avg T₀ (u γ) = (1 / 4 : ℝ) * ‖fourier (indProb T₀) γ‖ := by
      dsimp only [avg, u]
      rw [← mul_sum, mul_left_comm, hre]
    linarith only [heq, hΛ_large γ hγ]
  have hlog_lb : (q : ℝ) / 16 ≤ avg T₀ (fun x => Real.log (P x)) := by
    calc (q : ℝ) / 16 = ∑ _γ ∈ Λ, (1 / 16 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ γ ∈ Λ, avg T₀ (fun x => u γ x - (u γ x) ^ 2) := sum_le_sum fun γ hγ => by
          rw [avg_sub]
          have hsq : avg T₀ (fun x => (u γ x) ^ 2) ≤ 1 / 16 := avg_le_const hT₀_ne fun x _ => by
            have hb := abs_le.mp (hu_bdd γ hγ x)
            nlinarith only [hb.left, hb.right]
          linarith only [hu_avg γ hγ, hsq]
      _ = avg T₀ fun x => ∑ γ ∈ Λ, (u γ x - (u γ x) ^ 2) := by
          simp only [avg]
          sum_ring
      _ ≤ avg T₀ fun x => Real.log (P x) := avg_mono fun x _ => by
          rw [Real.log_prod fun γ hγ => (h1u_pos γ hγ x).ne']
          exact sum_le_sum fun γ hγ => by
            simpa only [neg_neg, neg_sq, sub_neg_eq_add] using
              Cslib.ForMathlib.Real.neg_sub_sq_le_log_one_sub (y := -(u γ x))
                (by linarith only [(abs_le.mp (hu_bdd γ hγ x)).left])
  have hEP_lt : avg T₀ P < 5 / (2 * τ) := by
    have hflat_lt : (1 / (Rp_card : ℝ)) * ∑ x ∈ T₀, P x < 2 := by
      rw [mul_sum, show ∑ x ∈ T₀, (1 / (Rp_card : ℝ)) * P x = ∑ x ∈ T₀, W x * P x from
        sum_congr rfl fun x hx => by rw [hW_flat x (hT₀_sub hx)]]
      exact (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hW_nn x) (hP_pos x).le).trans_lt
        (riesz_product_weighted_sum_lt_two hW_nn hW_sum hΛ_diss hω_norm)
    have hT₀_P_lt : ∑ x ∈ T₀, P x < 2 * (Rp_card : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hflat_lt hRp_pos
      rwa [← mul_assoc, mul_one_div_cancel hRp_pos.ne', one_mul, mul_comm (Rp_card : ℝ) 2] at h2
    exact (mul_lt_mul_of_pos_left (hT₀_P_lt.trans (mul_lt_mul_of_pos_left hRp_lt two_pos))
      (by positivity)).trans_eq (by
        dsimp only [τ, dens]
        field_simp [hT₀_pos.ne', hR'_pos.ne']
        ring)
  have hlog_avg : avg T₀ (fun x => Real.log (P x)) ≤ Real.log (avg T₀ P) := by
    simpa only [avg, smul_eq_mul, ← mul_sum] using
      strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := T₀) (w := fun _ => (1 / (T₀.card : ℝ)))
        (p := P) (fun _ _ => by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hT₀_pos.ne']) (fun x _ => hP_pos x)
  exact Nat.le_floor (by
    linarith only [hlog_lb.trans_lt
      (hlog_avg.trans_lt (Real.log_lt_log (avg_pos hT₀_ne fun x _ => hP_pos x) hEP_lt))])

private lemma norm_one_sub_char_mul_fourier_bohr_le {Γ_R : Finset (Vec n M)} {ρ_B1 ρ_new : ℝ}
    (hregB1 : IsRegularBohr Γ_R ρ_B1) (hρ_new_pos : 0 < ρ_new)
    (hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * maxRank Γ_R)) (ξ : Vec n M)
    {x : Vec n M} (hx : x ∈ bohr Γ_R ρ_new) :
    ‖1 - char ξ x‖ * ‖fourier (indProb (bohr Γ_R ρ_B1)) ξ‖ ≤ 1 / 32 := by
  set B₁ := bohr Γ_R ρ_B1
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := card_bohr_pos Γ_R hregB1.left.le
  obtain ⟨_, hη_reg, h200_le, _⟩ := regularBohr_eta_bounds Γ_R (c := 1 / 32)
    (by norm_num) (by norm_num)
  set η_x : ℝ := ρ_new / ρ_B1
  have hη_hi : η_x ≤ (1 / 32 : ℝ) / (200 * maxRank Γ_R) := by
    dsimp only [η_x]
    rw [div_le_iff₀ hregB1.left]
    exact hρ_new_B1.trans_eq (by ring)
  have hx_neg : -x ∈ bohr Γ_R (η_x * ρ_B1) := by
    rw [div_mul_cancel₀ _ hregB1.left.ne']
    exact neg_mem_bohr hx
  rw [← norm_mul, show (1 - char ξ x) * fourier (indProb B₁) ξ =
      ∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) * starRingEnd ℂ (char ξ u) by
    rw [sub_mul, one_mul, ← fourier_translate, fourier_eq_sum, fourier_eq_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by
      push_cast
      ring]
  calc ‖∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) * starRingEnd ℂ (char ξ u)‖
      ≤ (1 / (B₁.card : ℝ)) * ∑ u : Vec n M,
          |(if u ∈ B₁ then (1 : ℝ) else 0) - (if u - (-x) ∈ B₁ then 1 else 0)| :=
        (norm_sum_le _ _).trans_eq (by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_char, mul_one,
            sub_neg_eq_add]
          dsimp only [indProb]
          rw [show (if u ∈ B₁ then 1 / (B₁.card : ℝ) else 0) -
                (if u + x ∈ B₁ then 1 / (B₁.card : ℝ) else 0) = (1 / (B₁.card : ℝ)) *
                ((if u ∈ B₁ then (1 : ℝ) else 0) - (if u + x ∈ B₁ then 1 else 0))
              by split_ifs <;> ring, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₁.card : ℝ))])
    _ ≤ (1 / (B₁.card : ℝ)) * (200 * (Γ_R.card : ℝ) * η_x * (B₁.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (card_bohr_symmDiff_le hregB1 (div_nonneg hρ_new_pos.le
          hregB1.left.le) (hη_hi.trans hη_reg) hx_neg) (by positivity)
    _ ≤ 1 / 32 := (show _ = 200 * (Γ_R.card : ℝ) * η_x by field_simp [hB₁_pos.ne']).trans_le
        ((mul_le_mul_of_nonneg_left hη_hi (by positivity)).trans h200_le)

private lemma fourier_bohr_gt_of_not_dissociated {Λ Rp B₁ : Finset (Vec n M)} {q : ℕ}
    (hq : 1 ≤ q) (hRp_ne : Rp.Nonempty) {W : Vec n M → ℝ}
    (hW_fourier : ∀ ξ, fourier W ξ = fourier (indProb Rp) ξ * fourier (indProb B₁) ξ ^ (2 * q))
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) Λ)
    {γ : Vec n M} (hγΛ : γ ∉ Λ)
    (hnot_diss : ¬IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) (insert γ Λ)) :
    ∃ ε : Vec n M → ℤ, (∀ lam ∈ insert γ Λ, ε lam = -1 ∨ ε lam = 0 ∨ ε lam = 1) ∧
      (ε γ = 1 ∨ ε γ = -1) ∧
      (4 / 5 : ℝ) < ‖fourier (indProb B₁) (∑ lam ∈ insert γ Λ, ε lam • lam)‖ := by
  classical
  unfold IsThetaDissociated at hnot_diss
  push Not at hnot_diss
  obtain ⟨ε, hε_vals, hε_nz, hW_gt⟩ := hnot_diss
  have hεγ_nz : ε γ ≠ 0 := fun h0 => by
    obtain ⟨lam, hlam, hnz⟩ := hε_nz
    have hnzΛ : ∃ lam ∈ Λ, ε lam ≠ 0 := (mem_insert.mp hlam).elim (fun h => (hnz (h ▸ h0)).elim)
      (fun h => ⟨lam, h, hnz⟩)
    rw [sum_insert hγΛ, h0, zero_smul, zero_add] at hW_gt
    linarith [hΛ_diss ε (fun lam hlam => hε_vals lam (mem_insert_of_mem hlam)) hnzΛ]
  have hεγ_pm : ε γ = 1 ∨ ε γ = -1 := by
    rcases hε_vals γ (mem_insert_self γ Λ) with h | h | h
    exacts [Or.inr h, (hεγ_nz h).elim, Or.inl h]
  refine ⟨ε, hε_vals, hεγ_pm, ?_⟩
  set ξ := ∑ lam ∈ insert γ Λ, ε lam • lam
  have hWf : ‖fourier W ξ‖ ≤ ‖fourier (indProb B₁) ξ‖ ^ (2 * q) := by
    rw [hW_fourier ξ, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (norm_fourier_indProb_le_one hRp_ne ξ)
  have hθ_gt : ((4 / 5 : ℝ) ^ 2) ^ q < (5 / 4 : ℝ) ^ (-(q : ℤ)) := by
    rw [show (5 / 4 : ℝ) ^ (-(q : ℤ)) = ((4 / 5 : ℝ)) ^ q by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      norm_num]
    exact pow_lt_pow_left₀ (by norm_num : (4 / 5 : ℝ) ^ 2 < 4 / 5) (by positivity) (by omega)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (lt_of_pow_lt_pow_left₀ q (sq_nonneg _)
    (hθ_gt.trans (hW_gt.trans_le (by rwa [← pow_mul]))))

private lemma norm_one_sub_char_lt_quarter_of_max_diss {Γ_R Δ Λ Rp : Finset (Vec n M)}
    {ρ_B1 ρ_new : ℝ} {q : ℕ} (hq : 1 ≤ q) (hRp_ne : Rp.Nonempty) (hregB1 : IsRegularBohr Γ_R ρ_B1)
    (hρ_new_pos : 0 < ρ_new) (hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * maxRank Γ_R))
    (hρ_new_Λ : ρ_new ≤ 1 / (64 * maxRank Λ)) {W : Vec n M → ℝ}
    (hW_fourier : ∀ ξ, fourier W ξ =
      fourier (indProb Rp) ξ * fourier (indProb (bohr Γ_R ρ_B1)) ξ ^ (2 * q))
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) Λ)
    (hΛ_max : ∀ γ ∈ Δ, γ ∉ Λ → ¬IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) (insert γ Λ))
    {γ : Vec n M} (hγ : γ ∈ Δ) {x : Vec n M} (hx : x ∈ bohr (Γ_R ∪ Λ) ρ_new) :
    ‖1 - char γ x‖ < 1 / 4 := by
  classical
  have hpi7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hchar_lam (lam) (hlam : lam ∈ Λ) : ‖1 - char lam x‖ ≤ 2 * Real.pi * ρ_new :=
    (norm_one_sub_char_le lam x).trans (mul_le_mul_of_nonneg_left
      ((mem_bohr.mp hx) lam (mem_union_right Γ_R hlam)) (by positivity))
  by_cases hγΛ : γ ∈ Λ
  · have hΛ_pos := maxRank_pos Λ
    have hρ64 : ρ_new ≤ 1 / 64 := hρ_new_Λ.trans ((div_le_div_iff₀ (by positivity)
      (by norm_num : (0 : ℝ) < 64)).mpr (by linarith only [one_le_maxRank Λ]))
    nlinarith only [hchar_lam γ hγΛ, hρ64, hpi7, hρ_new_pos]
  obtain ⟨ε, hε_vals, hεγ_pm, hB1_gt⟩ := fourier_bohr_gt_of_not_dissociated hq hRp_ne hW_fourier
    hΛ_diss hγΛ (hΛ_max γ hγ hγΛ)
  set ξ := ∑ lam ∈ insert γ Λ, ε lam • lam
  have hξ_lt : ‖1 - char ξ x‖ < 5 / 128 := by
    have h1 := norm_one_sub_char_mul_fourier_bohr_le hregB1 hρ_new_pos hρ_new_B1 ξ
      (bohr_antitone subset_union_left ρ_new hx)
    nlinarith only [h1, hB1_gt, norm_nonneg (1 - char ξ x)]
  have hγ_decomp : γ = ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam := by
    rw [show ξ = ε γ • γ + ∑ lam ∈ Λ, ε lam • lam from sum_insert hγΛ, smul_add, Finset.smul_sum,
      add_assoc, ← sum_add_distrib,
      sum_eq_zero fun lam _ => by rw [smul_smul, neg_smul, add_neg_cancel], add_zero, smul_smul]
    rcases hεγ_pm with h | h <;> simp [h]
  have hεξ_eq : ‖1 - char (ε γ • ξ) x‖ = ‖1 - char ξ x‖ := by
    rcases hεγ_pm with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul, norm_one_sub_char_neg]
  have hlam_bound (lam) (hlam : lam ∈ Λ) :
      ‖1 - char ((-(ε γ * ε lam)) • lam) x‖ ≤ 2 * Real.pi * ρ_new := by
    rcases hεγ_pm with hε1 | hε1 <;>
      rcases hε_vals lam (mem_insert_of_mem hlam) with h | h | h <;>
      simp only [hε1, h, mul_neg, mul_one, mul_zero, neg_neg, neg_zero, one_smul, neg_smul,
        zero_smul, norm_one_sub_char_neg, char_zero_left, sub_self, norm_zero]
    all_goals first | exact hchar_lam lam hlam | positivity
  have hΛ_sum_lt : (Λ.card : ℝ) * (2 * Real.pi * ρ_new) < 7 / 64 := by
    have h1 : (Λ.card : ℝ) * ρ_new ≤ 1 / 64 :=
      ((mul_le_mul_of_nonneg_left hρ_new_Λ (Nat.cast_nonneg _)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right ((div_le_one (maxRank_pos Λ)).mpr (card_le_maxRank Λ))
          (by norm_num)).trans_eq (one_mul _))
    nlinarith only [h1, hpi7, Real.pi_pos]
  calc ‖1 - char γ x‖ = ‖1 - char (ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam) x‖ := by
        rw [← hγ_decomp]
    _ ≤ ‖1 - char ξ x‖ + (Λ.card : ℝ) * (2 * Real.pi * ρ_new) := by
        rw [← hεξ_eq, ← nsmul_eq_mul, ← sum_const]
        exact (norm_one_sub_char_add _ _ x).trans (add_le_add le_rfl
          ((norm_one_sub_char_sum_le Λ _ x).trans (sum_le_sum hlam_bound)))
    _ < 1 / 4 := by linarith only [hξ_lt, hΛ_sum_lt]

open scoped Classical in
/-- Lemma 2.6 Step 2b: maximal `θ`-dissociated subset `Λ ⊆ largeSpec T₀` + character flatness
`‖μ̃_{B_new}(γ)‖ > 3 / 4` on `largeSpec T₀`. -/
public lemma lemma_2_6_step2_maximal_chang {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ}
    (hregR' : IsRegularBohr Γ_R ρ_R') (hregB1 : IsRegularBohr Γ_R ρ_B1)
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R') (hT₀_ne : T₀.Nonempty)
    (hρB1_hi : ρ_B1 ≤
      (1 / (8 * ((Nat.floor (16 * Real.log (5 / (2 * dens T₀ (bohr Γ_R ρ_R')))) + 1 : ℕ) : ℝ) *
        200 * maxRank Γ_R)) * ρ_R')
    {ρ_cap : ℝ} (hρ_cap_pos : 0 < ρ_cap) :
    let R' := bohr Γ_R ρ_R'; let Rmax := Nat.floor (16 * Real.log (5 / (2 * dens T₀ R')))
    ∃ (Λ : Finset (Vec n M)) (ρ_new : ℝ), Λ ⊆ largeSpec T₀ ∧ Λ.card ≤ Rmax ∧
      IsRegularBohr (Γ_R ∪ Λ) ρ_new ∧
      (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * maxRank Γ_R)) (min (1 / (64 * maxRank Λ)) ρ_cap) ≤
        ρ_new ∧
      ρ_new ≤ min (ρ_B1 / (32 * 200 * maxRank Γ_R)) (min (1 / (64 * maxRank Λ)) ρ_cap) ∧
      ∀ γ ∈ largeSpec T₀, (3 / 4 : ℝ) < ‖fourier (indProb (bohr (Γ_R ∪ Λ) ρ_new)) γ‖ := by
  classical
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * dens T₀ R')))
  set q := Rmax + 1
  set Δ := largeSpec T₀
  have hD_pos := maxRank_pos Γ_R
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  have hRp_ne : Rp.Nonempty := bohr_nonempty Γ_R
    (add_nonneg hregR'.left.le (mul_nonneg (Nat.cast_nonneg _) hregB1.left.le))
  have hRp_lt : (Rp.card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ) := by
    refine regularBohr_card_add_lt_five_fourth hregR' hregB1.left (c := ((2 * q : ℕ) : ℝ))
      (by positivity) ?_
    rw [show ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) by
      push_cast
      ring]
    exact (mul_le_mul_of_nonneg_left hρB1_hi (by positivity)).trans_eq (by
      field_simp [hq_pos.ne', hD_pos.ne']
      ring)
  set W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
  obtain ⟨hW_nn, hW_sum, hW_flat, hW_fourier⟩ :=
    smoothed_W_props (Γ_R := Γ_R) hregR'.left.le hregB1.left.le q
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  set candSets := Δ.powerset.filter (IsThetaDissociated W θ)
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := exists_max_image candSets Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ _ ⟨γ, hγ, _⟩ => (notMem_empty γ hγ).elim⟩⟩
  have hΛ_sub : Λ ⊆ Δ := mem_powerset.mp (mem_filter.mp hΛ_mem).left
  have hΛ_diss : IsThetaDissociated W θ Λ := (mem_filter.mp hΛ_mem).right
  have hΛ_card_le : Λ.card ≤ Rmax := by
    by_contra hgt
    obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_card⟩ := exists_subset_card_eq (show q ≤ Λ.card by omega)
    have hle := lemma_2_6_step2_riesz_bound hT₀_sub hT₀_ne (Nat.cast_pos.mpr hRp_ne.card_pos) hRp_lt
      hW_nn hW_sum hW_flat (fun γ hγ => (mem_filter.mp (hΛ_sub (hΛ₀_sub hγ))).right)
      (hΛ₀_card.symm ▸ hΛ_diss.mono hΛ₀_sub)
    rw [hΛ₀_card] at hle
    change Rmax + 1 ≤ Rmax at hle
    omega
  set ρ_cand : ℝ := min (ρ_B1 / (32 * 200 * maxRank Γ_R)) (min (1 / (64 * maxRank Λ)) ρ_cap)
  have hΛ_pos := maxRank_pos Λ
  have hρ_cand_pos : 0 < ρ_cand := lt_min (div_pos hregB1.left (by positivity))
    (lt_min (div_pos zero_lt_one (by positivity)) hρ_cap_pos)
  have hρ_cand_le14 : ρ_cand ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans
    ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
      (by linarith only [one_le_maxRank Λ])))
  obtain ⟨ρ_new, ⟨hρ_lo, hρ_hi⟩, hreg_new⟩ :=
    exists_isRegularBohr (Γ_R ∪ Λ) hρ_cand_pos hρ_cand_le14
  refine ⟨Λ, ρ_new, hΛ_sub, hΛ_card_le, hreg_new,
    show (1 / 2 : ℝ) * ρ_cand ≤ ρ_new by linarith only [hρ_lo], hρ_hi, fun γ hγ => ?_⟩
  set B_new := bohr (Γ_R ∪ Λ) ρ_new
  have hB_new_ne : B_new.Nonempty := bohr_nonempty (Γ_R ∪ Λ) hreg_new.left.le
  have hnot_diss : ∀ γ ∈ Δ, γ ∉ Λ → ¬IsThetaDissociated W θ (insert γ Λ) := fun γ hγ hγΛ hdiss => by
    have hle := hΛ_max (insert γ Λ)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hγ hΛ_sub), hdiss⟩)
    rw [card_insert_of_notMem hγΛ] at hle
    omega
  have h1_sub : ‖(1 : ℂ) - fourier (indProb B_new) γ‖ < 1 / 4 := by
    rw [show (1 : ℂ) - fourier (indProb B_new) γ =
        (1 / (B_new.card : ℂ)) * ∑ x ∈ B_new, (1 - starRingEnd ℂ (char γ x)) by
      rw [fourier_indProb, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hB_new_ne.card_pos.ne')],
      norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => by
      rw [← char_neg_left, norm_one_sub_char_neg])) (by positivity)).trans_lt
      (avg_lt_const hB_new_ne fun x hx =>
        norm_one_sub_char_lt_quarter_of_max_diss (Nat.succ_pos Rmax)
          hRp_ne hregB1 hreg_new.left (hρ_hi.trans (min_le_left _ _))
          (hρ_hi.trans ((min_le_right _ _).trans (min_le_left _ _)))
          hW_fourier hΛ_diss hnot_diss hγ hx)
  have htri : (1 : ℝ) - ‖fourier (indProb B_new) γ‖ ≤ ‖(1 : ℂ) - fourier (indProb B_new) γ‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (fourier (indProb B_new) γ)
  linarith only [htri, h1_sub]

private lemma bohr_shell_conv_errors (hodd : Odd M) {Γ Λ A₂ : Finset (Vec n M)} {ρ₂ ρ_new : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg_new : IsRegularBohr (Γ.image halfG ∪ Λ) ρ_new)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂) (hα₂_pos : 0 < dens A₂ (bohr Γ ρ₂))
    (hρ_new_shell : ρ_new ≤
      ((2 : ℝ) ^ (-23 : ℤ) * (dens A₂ (bohr Γ ρ₂)) ^ 2 / (200 * maxRank Γ)) * ρ₂) :
    let B₂ := bohr Γ ρ₂; let B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
    let F := convG (balInd A₂ B₂) (indProb B_new); let Dfn := convG (normInd A₂ B₂) (indProb B_new)
    let B₂m := bohr Γ (ρ₂ - 2 * ρ_new); let B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
    (∀ x ∈ B₂m, F x = Dfn x - 1) ∧ (∀ x, x ∉ B₂p → F x = 0) ∧
    (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂p \ B₂m, (F x) ^ 2 ≤ (2 : ℝ) ^ (-22 : ℤ) ∧
    -(2 : ℝ) ^ (-22 : ℤ) ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
  set α₂ := dens A₂ B₂
  set F := convG (balInd A₂ B₂) (indProb B_new)
  set Dfn := convG (normInd A₂ B₂) (indProb B_new)
  have hB₂_ne : B₂.Nonempty := bohr_nonempty Γ hreg₂.left.le
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := card_bohr_pos Γ hreg₂.left.le
  have hB_new_ne : B_new.Nonempty := bohr_nonempty (Γ.image halfG ∪ Λ) hreg_new.left.le
  have hα₂_le1 : α₂ ≤ 1 := dens_le_one hA₂_sub hB₂_ne
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ := balanced_ind_props hA₂_sub hB₂_ne hα₂_pos
  have hB_new_pull : B_new ⊆ bohr Γ (2 * ρ_new) := fun u hu =>
    bohr_image_halfG_subset hodd Γ ρ_new (bohr_antitone subset_union_left ρ_new hu)
  set B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
  set B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
  set shell := B₂p \ B₂m
  have hB₂m_sub : B₂m ⊆ B₂p := bohr_mono Γ (by linarith only [hreg_new.left])
  have hshell_card : (shell.card : ℝ) ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ) :=
    (regularBohr_card_add_sub_le hreg₂ (δ := 2 * ρ_new) (by linarith only [hreg_new.left])
      (c := (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2) (by positivity)
      (by nlinarith only [hα₂_pos, hα₂_le1, show (2 : ℝ) ^ (-22 : ℤ) ≤ 1 by norm_num])
      ((mul_le_mul_of_nonneg_left hρ_new_shell zero_le_two).trans_eq (by
        rw [show (2 : ℝ) ^ (-22 : ℤ) = 2 * (2 : ℝ) ^ (-23 : ℤ) by norm_num]
        ring))).right
  have hF_bdd : ∀ x, |F x| ≤ α₂⁻¹ := abs_convG_indProb_le hB_new_ne hf₂_bdd
  have hF_on_B2m (x) (hx : x ∈ B₂m) : F x = Dfn x - 1 := by
    dsimp only [F, Dfn]
    rw [convG_comm (balInd A₂ B₂), convG_comm (normInd A₂ B₂), convG, convG,
      show ∑ y : Vec n M, indProb B_new y * balInd A₂ B₂ (x - y) =
        ∑ y : Vec n M, indProb B_new y * normInd A₂ B₂ (x - y) -
          ∑ y : Vec n M, indProb B_new y * indSet B₂ (x - y) by
        dsimp only [balInd]
        sum_ring]
    congr 1
    rw [sum_congr rfl fun y _ => show indProb B_new y * indSet B₂ (x - y) = indProb B_new y by
      by_cases hy : y ∈ B_new
      · have hxy : x - y ∈ B₂ := bohr_mono Γ (by linarith) (sub_mem_bohr hx (hB_new_pull hy))
        simp [indSet, hxy]
      · simp [indProb_of_notMem hy], sum_indProb hB_new_ne]
  have hF_out (x) (hx : x ∉ B₂p) : F x = 0 := by
    dsimp only [F]
    rw [convG_comm, convG]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ B_new
    · rw [hf₂_supp (x - y) (fun hm => hx (sub_add_cancel x y ▸ add_mem_bohr hm (hB_new_pull hy))),
        mul_zero]
    · rw [indProb_of_notMem hy, zero_mul]
  have hshell_avg {g : Vec n M → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ x ∈ shell, g x ≤ c) :
      (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, g x ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * c :=
    calc (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, g x
        ≤ (1 / (B₂.card : ℝ)) * ((shell.card : ℝ) * c) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact mul_le_mul_of_nonneg_left (sum_le_sum hg) (by positivity)
      _ ≤ (1 / (B₂.card : ℝ)) * (((2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ)) * c) := by gcongr
      _ = (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * c := by field_simp [hB₂_pos.ne']
  have hL2_shell : (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, (F x) ^ 2 ≤ (2 : ℝ) ^ (-22 : ℤ) :=
    (hshell_avg (c := α₂⁻¹ ^ 2) (by positivity) fun x _ =>
      sq_abs (F x) ▸ pow_le_pow_left₀ (abs_nonneg _) (hF_bdd x) 2).trans_eq
      (by field_simp [hα₂_pos.ne'])
  have hL1_B2m : -(2 : ℝ) ^ (-22 : ℤ) ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) := by
    have htot : ∑ x ∈ B₂m, F x + ∑ x ∈ shell, F x = 0 := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hB₂m_sub,
        sum_subset (subset_univ B₂p) fun x _ hx => hF_out x hx, sum_convG, hf₂_zero, zero_mul]
    have hsum_eq : ∑ x ∈ B₂m, (Dfn x - 1) = -∑ x ∈ shell, F x := by
      rw [← sum_congr rfl fun x hx => hF_on_B2m x hx]
      linarith only [htot]
    have habs : |(1 / (B₂.card : ℝ)) * ∑ x ∈ shell, F x| ≤ (2 : ℝ) ^ (-22 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₂.card : ℝ))]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
        ((hshell_avg (by positivity) fun x _ => hF_bdd x).trans ?_)
      rw [show (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * α₂⁻¹ = (2 : ℝ) ^ (-22 : ℤ) * α₂ by
        field_simp [hα₂_pos.ne']]
      exact mul_le_of_le_one_right (by positivity) hα₂_le1
    rw [hsum_eq, mul_neg]
    linarith only [(abs_le.mp habs).right]
  exact ⟨hF_on_B2m, hF_out, hL2_shell, hL1_B2m⟩

private lemma convG_normInd_indProb_bohr (A₂ B₂ Γ' : Finset (Vec n M)) (ρ' : ℝ) (x : Vec n M) :
    let B' := bohr Γ' ρ'
    convG (normInd A₂ B₂) (indProb B') x = (dens A₂ B₂)⁻¹ * dens (A₂ ∩ B'.image (· + x)) B' := by
  classical
  dsimp only
  set B' := bohr Γ' ρ'
  rw [convG_comm, convG, sum_congr rfl fun y _ => show indProb B' y * normInd A₂ B₂ (x - y) =
      if y ∈ B' then (dens A₂ B₂)⁻¹ * ((1 / (B'.card : ℝ)) * indSet A₂ (x - y)) else 0 by
    dsimp only [indProb, normInd]
    split_ifs <;> ring]
  simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero, ← mul_sum]
  have himg : B'.image (fun y => x - y) = B'.image (· + x) := by
    ext u
    simp only [mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨-y, neg_mem_bohr hy, by
        rw [← h]
        abel⟩,
      fun ⟨y, hy, h⟩ => ⟨-y, neg_mem_bohr hy, by
        rw [← h]
        abel⟩⟩
  rw [← sum_image (f := indSet A₂) (fun _ _ _ _ h => sub_right_injective h), himg,
    show ∑ u ∈ B'.image (· + x), indSet A₂ u = ((A₂ ∩ B'.image (· + x)).card : ℝ) by
      simp only [indSet, sum_ite, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul,
        mul_one, mul_zero, add_zero], one_div_mul_eq_div]
  rfl

/-- Lemma 2.6 Step 3: Parseval + shell error bounds yield a translate `xStar` with
`(1 + 2^{-22}) * α` density on `B_new`. -/
public lemma lemma_2_6_step3_density_increment (hodd : Odd M) {Γ Λ A₂ : Finset (Vec n M)}
    {ρ₂ ρ_new α : ℝ} (hreg₂ : IsRegularBohr Γ ρ₂)
    (hreg_new : IsRegularBohr (Γ.image halfG ∪ Λ) ρ_new) (hα_pos : 0 < α)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hρ_new_shell : ρ_new ≤
      ((2 : ℝ) ^ (-23 : ℤ) * (dens A₂ (bohr Γ ρ₂)) ^ 2 / (200 * maxRank Γ)) * ρ₂)
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < dens A₂ (bohr Γ ρ₂)) {Δ : Finset (Vec n M)}
    (hΔ_mass : (2 : ℝ) ^ (-18 : ℤ) < (1 / (((bohr Γ ρ₂).card : ℝ) * ((M : ℝ) ^ n))) *
      ∑ γ ∈ Δ, ‖fourier (balInd A₂ (bohr Γ ρ₂)) γ‖ ^ 2)
    (hΔ_flat : ∀ γ ∈ Δ, (3 / 4 : ℝ) < ‖fourier (indProb (bohr (Γ.image halfG ∪ Λ) ρ_new)) γ‖) :
    ∃ xStar : Vec n M, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α <
      dens (A₂ ∩ (bohr (Γ.image halfG ∪ Λ) ρ_new).image (· + xStar))
        (bohr (Γ.image halfG ∪ Λ) ρ_new) := by
  classical
  set B₂ := bohr Γ ρ₂
  set B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
  set α₂ := dens A₂ B₂
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := card_bohr_pos Γ hreg₂.left.le
  have hB_new_ne : B_new.Nonempty := bohr_nonempty (Γ.image halfG ∪ Λ) hreg_new.left.le
  have hα₂_pos : 0 < α₂ := lt_trans (mul_pos (by norm_num) hα_pos) hα₂_lo
  set F := convG (balInd A₂ B₂) (indProb B_new)
  have hL2_gt : (2 : ℝ) ^ (-19 : ℤ) < (1 / (B₂.card : ℝ)) * ∑ x : Vec n M, (F x) ^ 2 := by
    rw [parseval F, ← mul_assoc, one_div_mul_one_div, sum_congr rfl fun γ _ => show
        ‖fourier F γ‖ ^ 2 = ‖fourier (balInd A₂ B₂) γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 by
      dsimp only [F]
      rw [fourier_convG, norm_mul, mul_pow]]
    have hsub : ∑ γ ∈ Δ, ‖fourier (balInd A₂ B₂) γ‖ ^ 2 * (9 / 16 : ℝ) ≤
        ∑ γ : Vec n M, ‖fourier (balInd A₂ B₂) γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 :=
      (sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left (by
        have hsq := pow_le_pow_left₀ (by norm_num) (hΔ_flat γ hγ).le 2
        linarith only [hsq, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]) (sq_nonneg _)).trans
        (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    have hmul := (show (2 : ℝ) ^ (-19 : ℤ) < (9 / 16 : ℝ) * (2 : ℝ) ^ (-18 : ℤ) by norm_num).trans
      (mul_lt_mul_of_pos_left hΔ_mass (by norm_num : (0 : ℝ) < 9 / 16))
    rw [show (9 / 16 : ℝ) * ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ ∈ Δ, ‖fourier (balInd A₂ B₂) γ‖ ^ 2) =
        (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ ∈ Δ, ‖fourier (balInd A₂ B₂) γ‖ ^ 2 * (9 / 16 : ℝ) by sum_ring] at hmul
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hsub (by positivity))
  set Dfn := convG (normInd A₂ B₂) (indProb B_new)
  set B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
  set B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
  obtain ⟨hF_on_B2m, hF_out, hL2_shell, hL1_B2m⟩ :=
    bohr_shell_conv_errors hodd hreg₂ hreg_new hA₂_sub hα₂_pos hρ_new_shell
  have hDfn_nn (x) : 0 ≤ Dfn x := convG_nonneg (normInd_nonneg A₂ B₂) (indProb_nonneg B_new) x
  have hL2_B2m : (2 : ℝ) ^ (-19 : ℤ) - (2 : ℝ) ^ (-22 : ℤ) <
      (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 := by
    have hB₂m_sub : B₂m ⊆ B₂p := bohr_mono Γ (by linarith only [hreg_new.left])
    rw [show ∑ x : Vec n M, (F x) ^ 2 = ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 + ∑ x ∈ B₂p \ B₂m, (F x) ^ 2 by
      rw [← sum_subset (subset_univ B₂p) fun x _ hx =>
          (congrArg (· ^ 2) (hF_out x hx)).trans (zero_pow (by norm_num)),
        ← union_sdiff_of_subset hB₂m_sub, sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset hB₂m_sub]
      exact congrArg (· + _) (sum_congr rfl fun x hx => congrArg (· ^ 2) (hF_on_B2m x hx)),
      mul_add] at hL2_gt
    linarith only [hL2_gt, hL2_shell]
  have hD_avg_le1 : (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg hDfn_nn).trans_eq (by
      dsimp only [Dfn]
      rw [sum_convG, sum_indProb hB_new_ne, mul_one,
        sum_normInd (bohr_nonempty Γ hreg₂.left.le) hα₂_pos]))
      (by positivity)).trans_eq (one_div_mul_cancel hB₂_pos.ne')
  have hpos_sum : 0 < ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) := by
    refine pos_of_mul_pos_right (a := 1 / (B₂.card : ℝ)) ?_ (by positivity)
    rw [show (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) =
        (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 +
          (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) -
          (2 : ℝ) ^ (-20 : ℤ) * ((1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x) by sum_ring]
    linarith only [hL2_B2m, hL1_B2m,
      mul_le_mul_of_nonneg_left hD_avg_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-20 : ℤ)),
      show (2 : ℝ) ^ (-20 : ℤ) < (2 : ℝ) ^ (-19 : ℤ) - 2 * (2 : ℝ) ^ (-22 : ℤ) by norm_num]
  obtain ⟨xStar, _, hxStar_gt⟩ := exists_lt_of_sum_lt (s := B₂m) (f := fun _ => (0 : ℝ))
    (g := fun x => Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ)))) (by rwa [sum_const_zero])
  have hDx_gt : 1 + (2 : ℝ) ^ (-20 : ℤ) < Dfn xStar := by nlinarith only [hxStar_gt, hDfn_nn xStar]
  have hDx_eq : Dfn xStar = α₂⁻¹ * dens (A₂ ∩ B_new.image (· + xStar)) B_new :=
    convG_normInd_indProb_bohr A₂ B₂ (Γ.image halfG ∪ Λ) ρ_new xStar
  refine ⟨xStar, ?_⟩
  have hmul := mul_lt_mul_of_pos_left (hDx_eq ▸ hDx_gt) hα₂_pos
  rw [← mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', one_mul] at hmul
  norm_num at hmul hα₂_lo ⊢
  linarith only [hmul, hα₂_lo, hα_pos]

end LocalChang

end Cslib.Combinatorics.Additive.KelleyMeka
