/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Fourier
public import CslibFrontier.Init

import CslibFrontier.Tactic.SumRing

/-!
# Lemmas 2.3 and 2.4: Spectral Positivity, Repaired Unbalancing, and Local Sifting

* **Lemma 2.3**: Exact local spectral positivity `𝔼_{r, r' ∈ R}[(g ∘_{B₂} g)(r - r') ^ q] ≥ 0`,
  Cauchy–Schwarz lifting from `convB` on `R₁ × R₂` to `corrB` on `R × R`, and repaired `+ 1 / 4`
  binomial unbalancing from `L^{p₁}` to `L^{8 p₁}`.
* **Lemma 2.4**: Local dependent random choice (sifting) inside `R`, extracting a dense subset
  `S ⊆ R` with `> 127 / 128` of pairs `(s, s') ∈ S²` landing in `heavySet B₂ A₂`.
-/

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section Sifting

variable {n M : ℕ} [NeZero M]

private lemma corrB_pow_avg_eq_sum_sq {B₂ R : Finset (Vec n M)} (g : Vec n M → ℝ) (q : ℕ) :
    avg R (fun r => avg R fun r' => (corrB B₂ g g (r - r')) ^ q) =
      (1 / ((B₂.card : ℝ) ^ q)) *
        ∑ y : Fin q → Vec n M, (avg R fun r => ∏ j : Fin q, g (y j + r)) ^ 2 := by
  have hexp (r r' : Vec n M) : (corrB B₂ g g (r - r')) ^ q = (1 / ((B₂.card : ℝ) ^ q)) *
      ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
    dsimp only [corrB, corrG]
    rw [mul_pow, one_div_pow, Fintype.sum_pow]
    refine congrArg _ (Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r') _ _
      fun u => by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        change g (u j + (r - r')) * g (u j) = g ((u j - r') + r) * g ((u j - r') + r')
        rw [show u j + (r - r') = (u j - r') + r by abel, sub_add_cancel])
  simp only [avg]
  simp_rw [hexp]
  sum_ring

private lemma corrB_pow_avg_nonneg {B₂ R : Finset (Vec n M)} (g : Vec n M → ℝ) (q : ℕ) :
    0 ≤ avg R (fun r => avg R fun r' => (corrB B₂ g g (r - r')) ^ q) := by
  rw [corrB_pow_avg_eq_sum_sq g q]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

private lemma convB_pow_avg_sq_le {B₂ R₁ R₂ : Finset (Vec n M)} (g : Vec n M → ℝ) (q : ℕ) :
    (avg R₁ (fun r₁ => avg R₂ fun r₂ => (convB B₂ g g (r₁ + r₂)) ^ q)) ^ 2 ≤
      avg R₁ (fun r => avg R₁ fun r' => (corrB B₂ g g (r - r')) ^ q) *
        avg R₂ (fun r => avg R₂ fun r' => (corrB B₂ g g (r - r')) ^ q) := by
  have hexp (r₁ r₂ : Vec n M) : (convB B₂ g g (r₁ + r₂)) ^ q = (1 / ((B₂.card : ℝ) ^ q)) *
      ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
    dsimp only [convB, convG]
    rw [mul_pow, one_div_pow, Fintype.sum_pow]
    refine congrArg _ (Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r₁) _ _
      fun u => by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        change g (u j) * g (r₁ + r₂ - u j) = g ((u j - r₁) + r₁) * g (-(u j - r₁) + r₂)
        rw [sub_add_cancel, show -(u j - r₁) + r₂ = r₁ + r₂ - u j by abel])
  let A_fn : (Fin q → Vec n M) → ℝ := fun y => avg R₁ fun r₁ => ∏ j : Fin q, g (y j + r₁)
  let B_fn : (Fin q → Vec n M) → ℝ := fun y => avg R₂ fun r₂ => ∏ j : Fin q, g (-y j + r₂)
  have hlhs : avg R₁ (fun r₁ => avg R₂ fun r₂ => (convB B₂ g g (r₁ + r₂)) ^ q) =
      (1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y := by
    simp only [avg, A_fn, B_fn]
    simp_rw [hexp]
    sum_ring
  have hB_neg : ∑ y : Fin q → Vec n M, (B_fn y) ^ 2 =
      ∑ y : Fin q → Vec n M, (avg R₂ fun r₂ => ∏ j : Fin q, g (y j + r₂)) ^ 2 :=
    Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.neg (Vec n M)) _ _ fun _ => rfl
  rw [hlhs, corrB_pow_avg_eq_sum_sq g q, corrB_pow_avg_eq_sum_sq g q, ← hB_neg, mul_pow,
    show ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y, (A_fn y) ^ 2) *
        ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y, (B_fn y) ^ 2) =
      (1 / ((B₂.card : ℝ) ^ q)) ^ 2 * ((∑ y, (A_fn y) ^ 2) * (∑ y, (B_fn y) ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ A_fn B_fn) (sq_nonneg _)

private lemma repaired_shift_pt {Γ A₂ : Finset (Vec n M)} {ρ₂ α : ℝ} (hreg₂ : IsRegularBohr Γ ρ₂)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < dens A₂ (bohr Γ ρ₂))
    {z : Vec n M} (hz : z ∈ bohr Γ (((1 / 32 : ℝ) * α / (200 * maxRank Γ)) * ρ₂)) :
    let B₂ := bohr Γ ρ₂
    0 < (9 / 8 : ℝ) + corrB B₂ (balInd A₂ B₂) (balInd A₂ B₂) z ∧
    (9 / 8 : ℝ) + corrB B₂ (balInd A₂ B₂) (balInd A₂ B₂) z ≤
      corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) z + 1 / 4 := by
  dsimp only
  set B₂ := bohr Γ ρ₂
  set α₂ := dens A₂ B₂
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  obtain ⟨hbb, hfb1, hfb2⟩ := corrB_bal_cross_bounds hreg₂ (c := (1 / 32 : ℝ) * α) (by positivity)
    (by linarith only [hα_le1, hα_pos]) hA₂_sub hα₂_pos hz
  have hdiv_lt : α₂⁻¹ * ((1 / 32 : ℝ) * α) < 1 / 28 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
    linarith only [hα₂_gt78, hα_pos]
  have hc1 := abs_lt.mp (hfb1.trans_lt hdiv_lt)
  have hc2 := abs_lt.mp (hfb2.trans_lt hdiv_lt)
  constructor <;> linarith only [hbb, hα_le1, corrB_ind_le_one (bohr_nonempty Γ hreg₂.left.le) z,
    corrB_normInd_nonneg B₂ A₂ z, corrB_normInd_decomp B₂ A₂ z,
    hc1.left, hc1.right, hc2.left, hc2.right]

private lemma corrB_shift_pow_avg_gt {B₂ R : Finset (Vec n M)} {f₂ a₂ : Vec n M → ℝ} {p₁ : ℕ}
    (hp₁ : 2 ≤ p₁)
    (hcorr_gt : (1 / 2 : ℝ) ^ p₁ < avg R fun r => avg R fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ p₁)
    (hshift_pt : ∀ r ∈ R, ∀ r' ∈ R,
      0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ∧
      (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ≤ corrB B₂ a₂ a₂ (r - r') + 1 / 4) :
    ((21 / 16 : ℝ) ^ (8 * p₁)) <
      avg R fun r => avg R fun r' => (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ (8 * p₁) := by
  set p₂ : ℕ := 8 * p₁
  have hstep1 :
      avg R (fun r => avg R fun r' => ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂) ≤
        avg R (fun r => avg R fun r' => (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ p₂) :=
    avg_mono fun r hr => avg_mono fun r' hr' =>
      pow_le_pow_left₀ (hshift_pt r hr r' hr').left.le (hshift_pt r hr r' hr').right p₂
  have hstep2 :
      avg R (fun r => avg R fun r' => ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂) =
        ∑ q ∈ range (p₂ + 1), ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
          avg R (fun r => avg R fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ q) := by
    simp only [avg]
    simp_rw [add_comm (9 / 8 : ℝ), add_pow]
    sum_ring
  have hstep3 :
      ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
          avg R (fun r => avg R fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
        ∑ q ∈ range (p₂ + 1), ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
          avg R (fun r => avg R fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ q) :=
    single_le_sum (fun q _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      (corrB_pow_avg_nonneg f₂ q)) (mem_range.mpr (by omega))
  have hchoose : (8 : ℝ) ^ p₁ ≤ (p₂.choose p₁ : ℝ) := by
    exact_mod_cast eight_pow_le_choose_eight_mul p₁
  have hpow_lt : (21 / 16 : ℝ) ^ p₂ <
      ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) * (1 / 2 : ℝ) ^ p₁ := by
    rw [show (21 / 16 : ℝ) ^ p₂ = ((21 / 16 : ℝ) ^ 8) ^ p₁ by rw [← pow_mul],
      show ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) * (1 / 2 : ℝ) ^ p₁ =
        (4 * (9 / 8 : ℝ) ^ 7) ^ p₁ by
          rw [mul_pow, ← pow_mul, ← show (8 : ℝ) ^ p₁ * (1 / 2 : ℝ) ^ p₁ = (4 : ℝ) ^ p₁ by
            rw [← mul_pow]
            norm_num]
          ring]
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
  have hstrict : (21 / 16 : ℝ) ^ p₂ < ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
      avg R (fun r => avg R fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
    rw [show p₂ - p₁ = 7 * p₁ by omega]
    refine hpow_lt.trans ((mul_lt_mul_of_pos_left hcorr_gt (by positivity)).trans_le ?_)
    gcongr
    exact corrB_pow_avg_nonneg f₂ p₁
  exact (hstrict.trans_le hstep3).trans_le (hstep2 ▸ hstep1)

/-- Lemma 2.3 (Repaired `+ 1 / 4` & `9 / 8` positivity shift): lifts
`𝔼[(f₂ * f₂) ^ p₁] > 2^{-p₁}` to `𝔼[(a₂ ∘ a₂) ^ (8 p₁)] > (17 / 16) ^ (8 p₁)`. -/
public lemma lemma_2_3_repaired_unbalancing (hodd : Odd M) {Γ A₂ : Finset (Vec n M)}
    {ρ₂ ρ₃ ρ₄ α : ℝ} (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃)
    (hreg₄ : IsRegularBohr Γ ρ₄) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂) (hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂) (hα₂_gt78 : (7 / 8 : ℝ) * α < dens A₂ (bohr Γ ρ₂))
    {p₁ : ℕ} (hp₁ : 2 ≤ p₁)
    (hconv : (1 / 2 : ℝ) ^ p₁ < avg (bohr (Γ.image halfG) ρ₄) fun r₁ =>
      avg (bohr (Γ.image halfG) ρ₃) fun r₂ =>
        (convB (bohr Γ ρ₂) (balInd A₂ (bohr Γ ρ₂)) (balInd A₂ (bohr Γ ρ₂)) (r₁ + r₂)) ^ p₁) :
    ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧ ((17 / 16 : ℝ) ^ (8 * p₁)) <
      avg (bohr (Γ.image halfG) ρ_R) fun r => avg (bohr (Γ.image halfG) ρ_R) fun r' =>
        (corrB (bohr Γ ρ₂) (normInd A₂ (bohr Γ ρ₂)) (normInd A₂ (bohr Γ ρ₂)) (r - r')) ^
          (8 * p₁) := by
  classical
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set f₂ := balInd A₂ B₂
  have hsq_lt := (pow_lt_pow_left₀ hconv (by positivity) (by norm_num : 2 ≠ 0)).trans_le
    (convB_pow_avg_sq_le f₂ p₁)
  have hex_R : ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧ (1 / 2 : ℝ) ^ p₁ <
      avg (bohr Γ_R ρ_R) fun r => avg (bohr Γ_R ρ_R) fun r' => (corrB B₂ f₂ f₂ (r - r')) ^ p₁ := by
    by_contra hno
    push Not at hno
    have hmul := mul_le_mul (hno ρ₄ (Or.inl rfl)) (hno ρ₃ (Or.inr rfl))
      (corrB_pow_avg_nonneg f₂ p₁) (by positivity)
    rw [← sq] at hmul
    linarith
  obtain ⟨ρ_R, hρR_mem, hcorr_gt⟩ := hex_R
  refine ⟨ρ_R, hρR_mem, ?_⟩
  set R := bohr Γ_R ρ_R
  have hρR_pos : 0 < ρ_R := hρR_mem.elim (· ▸ hreg₄.left) (· ▸ hreg₃.left)
  have hρR_le : ρ_R ≤ ρ₃ := hρR_mem.elim (· ▸ hρ₄_le_ρ₃) (· ▸ le_rfl)
  have hR_ne : R.Nonempty := bohr_nonempty Γ_R hρR_pos.le
  have hdiff_mem (r) (hr : r ∈ R) (r') (hr' : r' ∈ R) :
      r - r' ∈ bohr Γ (((1 / 32 : ℝ) * α / (200 * maxRank Γ)) * ρ₂) := by
    have hpull (u) (hu : u ∈ R) : u ∈ bohr Γ (2 * ρ₃) :=
      bohr_mono Γ (by linarith only [hρR_le]) (bohr_image_halfG_subset hodd Γ ρ_R hu)
    refine bohr_mono Γ ?_ (sub_mem_bohr (hpull r hr) (hpull r' hr'))
    linarith only [hρ₃_hi, show ((1 / 32 : ℝ) * α / (200 * maxRank Γ)) * ρ₂ =
      4 * (((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂) by
        norm_num
        ring]
  have hbinom_gt := corrB_shift_pow_avg_gt hp₁ hcorr_gt fun r hr r' hr' =>
    repaired_shift_pt hreg₂ hα_pos hα_le1 hA₂_sub hα₂_gt78 (hdiff_mem r hr r' hr')
  have hres := avg_pow_gt_of_add_const_gt (hR_ne.product hR_ne)
    (f := fun p : Vec n M × Vec n M => corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (p.fst - p.snd))
    (fun _ _ => corrB_normInd_nonneg B₂ A₂ _) (a := 17 / 16) (c := 1 / 4)
    (by norm_num) (by norm_num) (p := 8 * p₁) (by omega) (by
      rw [avg_product]
      simpa only [show (17 / 16 : ℝ) + 1 / 4 = 21 / 16 by norm_num] using hbinom_gt)
  rwa [avg_product] at hres

open scoped Classical in
/-- Heavy correlation set `{z : (a₂ ∘_{B₂} a₂)(z) > 33 / 32}`. -/
@[expose] public noncomputable def heavySet (B₂ A₂ : Finset (Vec n M)) : Finset (Vec n M) :=
  univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) z

open scoped Classical in
private lemma sifting_weight_expectation {B₂ B₂p R A₂ : Finset (Vec n M)} (hB₂ : B₂.Nonempty)
    (hA₂ : A₂.Nonempty) (hcapture : ∀ r ∈ R, ∀ u : Vec n M, u + r ∈ A₂ → u ∈ B₂p)
    (p : ℕ) (W : Vec n M → ℝ) :
    let S_of : (Fin p → Vec n M) → Finset (Vec n M) :=
      fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A₂
    avg (piPow p B₂p) (fun y => (1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s')) =
      (dens B₂ B₂p * (dens A₂ B₂) ^ 2) ^ p * avg R fun r => avg R fun r' =>
        W (r - r') * (corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (r - r')) ^ p := by
  dsimp only
  set α₂ := dens A₂ B₂
  set Yset := piPow p B₂p
  let S_of : (Fin p → Vec n M) → Finset (Vec n M) :=
    fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A₂
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_pos : 0 < α₂ := dens_pos hA₂ hB₂
  have hpair_eq (r) (hr : r ∈ R) (r') (hr' : r' ∈ R) :
      (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) =
        ((B₂.card : ℝ) * α₂ ^ 2) ^ p * (corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (r - r')) ^ p := by
    have hcorr_rew : ((B₂.card : ℝ) * α₂ ^ 2) * corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (r - r') =
        ∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r') := by
      dsimp only [corrB, corrG, normInd]
      have hshift :
          ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
            α₂⁻¹ ^ 2 * ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight r') _ _ fun y => ?_
        change (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
          α₂⁻¹ ^ 2 * (indSet A₂ ((y - r') + r) * indSet A₂ ((y - r') + r'))
        rw [show (y - r') + r = y + (r - r') by abel, sub_add_cancel]
        ring
      rw [hshift, show ((B₂.card : ℝ) * α₂ ^ 2) * ((1 / (B₂.card : ℝ)) * (α₂⁻¹ ^ 2 *
          ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r'))) =
          ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') by
        field_simp [hB₂_pos.ne', hα₂_pos.ne']]
      exact (sum_subset (subset_univ B₂p) fun u _ huB => by
        simp only [indSet, show u + r ∉ A₂ from fun h => huB (hcapture r hr u h),
          ite_false, zero_mul]).symm
    rw [← mul_pow, hcorr_rew, show (∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r')) ^ p =
        ∑ y ∈ Yset, ∏ j : Fin p, (indSet A₂ (y j + r) * indSet A₂ (y j + r')) by
      dsimp only [Yset, piPow]
      rw [(Finset.prod_univ_sum (fun _ : Fin p => B₂p)
            (fun _ u => indSet A₂ (u + r) * indSet A₂ (u + r'))).symm,
        prod_const, card_univ, Fintype.card_fin]]
    refine sum_congr rfl fun y _ => ?_
    trans ∏ j : Fin p, if y j + r ∈ A₂ ∧ y j + r' ∈ A₂ then (1 : ℝ) else 0
    · rw [Finset.prod_boole]
      simp only [S_of, mem_filter, mem_univ, true_implies, hr, hr', true_and, forall_and]
    · exact prod_congr rfl fun j _ => by
        dsimp only [indSet]
        by_cases h1 : y j + r ∈ A₂ <;> by_cases h2 : y j + r' ∈ A₂ <;> simp [h1, h2]
  have hinner_S (y) (_ : y ∈ Yset) : ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s') =
      ∑ r ∈ R, ∑ r' ∈ R, (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
    have hsub : S_of y ⊆ R := filter_subset _ R
    rw [← sum_product', ← sum_product', ← show (R ×ˢ R).filter
        (fun q => q.fst ∈ S_of y ∧ q.snd ∈ S_of y) = S_of y ×ˢ S_of y by
      ext q
      simp only [mem_filter, mem_product]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hsub h1, hsub h2⟩, h1, h2⟩⟩,
      sum_filter]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hcw_eq : (1 / (Yset.card : ℝ)) * ((B₂.card : ℝ) * α₂ ^ 2) ^ p =
      (dens B₂ B₂p * α₂ ^ 2) ^ p := by
    rw [card_piPow_real, dens, one_div_mul_eq_div, ← div_pow, mul_div_right_comm]
  simp only [avg]
  calc (1 / (Yset.card : ℝ)) *
        ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s')
      = (1 / (Yset.card : ℝ)) * ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R,
          (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r')) := by
          rw [sum_congr rfl fun y hy => by rw [hinner_S y hy]]
          sum_ring
    _ = (1 / (Yset.card : ℝ)) * ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R,
          (((B₂.card : ℝ) * α₂ ^ 2) ^ p *
            (corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (r - r')) ^ p) * W (r - r')) := by
          congr 2
          exact sum_congr rfl fun r hr => sum_congr rfl fun r' hr' => by
            rw [hpair_eq r hr r' hr']
    _ = _ := by
          rw [← hcw_eq]
          sum_ring

private lemma sifting_ratio_gap {p : ℕ} (hp : 256 ≤ p) :
    128 * ((33 / 32 : ℝ) ^ p) + 1 / 4 < (17 / 16 : ℝ) ^ p := by
  have hge1 : (1 : ℝ) ≤ (33 / 32 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have hratio32 : (2 : ℝ) < (34 / 33 : ℝ) ^ 32 := by
    have h1 : (5 / 4 : ℝ) ^ 4 < ((34 / 33 : ℝ) ^ 8) ^ 4 :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
    rw [← pow_mul] at h1
    linarith [show (2 : ℝ) < (5 / 4 : ℝ) ^ 4 by norm_num]
  have hratio256 : (256 : ℝ) < (34 / 33 : ℝ) ^ 256 := by
    have h3 : (2 : ℝ) ^ 8 < ((34 / 33 : ℝ) ^ 32) ^ 8 :=
      pow_lt_pow_left₀ hratio32 (by norm_num) (by norm_num)
    rw [← pow_mul] at h3
    linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
  have hmul : (256 : ℝ) * (33 / 32 : ℝ) ^ p < (17 / 16 : ℝ) ^ p := by
    rw [← show (34 / 33 : ℝ) ^ p * (33 / 32 : ℝ) ^ p = (17 / 16 : ℝ) ^ p by
      rw [← mul_pow]
      norm_num]
    exact mul_lt_mul_of_pos_right
      (hratio256.trans_le (pow_le_pow_right₀ (by norm_num) hp)) (by positivity)
  linarith

omit [NeZero M] in
private lemma sifting_extract_dense_heavy {R S Mheavy : Finset (Vec n M)} {α₂ db cw : ℝ} {p₃ : ℕ}
    (hR_pos : (0 : ℝ) < (R.card : ℝ)) (hα₂_pos : 0 < α₂) (hdb : (128 / 129 : ℝ) ≤ db)
    (hcw : cw = (db * α₂ ^ 2) ^ p₃)
    (hX : 0 < (dens S R) ^ 2 -
      128 * ((1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) -
      (1 / 4 : ℝ) * cw) :
    S.Nonempty ∧ (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ ≤ dens S R ∧
      (127 / 128 : ℝ) < avg S fun s => avg S fun s' => indSet Mheavy (s - s') := by
  have hcw_pos : 0 < cw := by
    rw [hcw]
    positivity
  have hbad_nn : 0 ≤ ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (indSet_le_one _ _)
  have hS_sq_gt : (1 / 4 : ℝ) * cw < (dens S R) ^ 2 := by
    linarith only [hX, show 0 ≤ 128 * ((1 / ((R.card : ℝ) ^ 2)) *
      ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) by positivity]
  have hσ_lb_sq : ((1 / 2 : ℝ) * (α₂ / 2) ^ p₃) ^ 2 ≤ (1 / 4 : ℝ) * cw := by
    rw [hcw, mul_pow, ← pow_mul, mul_comm p₃ 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p₃) (by norm_num)
    rw [show (α₂ / 2) ^ 2 = (1 / 4 : ℝ) * α₂ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (1 / 4 : ℝ) ≤ 128 / 129).trans hdb)
      (sq_nonneg α₂)
  have hσ_gt : (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ < dens S R :=
    lt_of_pow_lt_pow_left₀ 2 (dens_nonneg S R) (lt_of_le_of_lt hσ_lb_sq hS_sq_gt)
  have hS_ne : S.Nonempty := nonempty_of_dens_pos (lt_trans (by positivity) hσ_gt)
  refine ⟨hS_ne, hσ_gt.le, ?_⟩
  have hbad_lt : 128 * ((1 / ((R.card : ℝ) ^ 2)) *
      ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) < (dens S R) ^ 2 := by
    linarith only [hX, hcw_pos]
  rw [show ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) =
      (S.card : ℝ) ^ 2 - ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') by sum_ring,
    dens, div_pow, one_div_mul_eq_div, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (sq_pos_of_pos hR_pos)] at hbad_lt
  rw [avg_double_eq_div_sq, lt_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hS_ne.card_pos))]
  linarith only [hbad_lt]

/-- Lemma 2.4 (Local dependent random choice / sifting): from a `(17 / 16) ^ p₂` correlation
moment on `R × R`, extracts a dense subset `S ⊆ R` with `> 127 / 128` of pairs `(s, s') ∈ S²`
landing in `heavySet B₂ A₂`. -/
public lemma lemma_2_4_sifting (hodd : Odd M) {Γ A₂ : Finset (Vec n M)} {ρ₂ ρ₃ ρ_R α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hρR_pos : 0 < ρ_R) (hρR_le : ρ_R ≤ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ)) * ρ₂)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂) (hA₂_ne : A₂.Nonempty) {p₂ : ℕ} (hp₂ : 1 ≤ p₂)
    (hLp : ((17 / 16 : ℝ) ^ p₂) < avg (bohr (Γ.image halfG) ρ_R) fun r =>
      avg (bohr (Γ.image halfG) ρ_R) fun r' =>
        (corrB (bohr Γ ρ₂) (normInd A₂ (bohr Γ ρ₂)) (normInd A₂ (bohr Γ ρ₂)) (r - r')) ^ p₂) :
    let B₂ := bohr Γ ρ₂; let R := bohr (Γ.image halfG) ρ_R; let p₃ : ℕ := max p₂ 256
    ∃ S ⊆ R, S.Nonempty ∧ (1 / 2 : ℝ) * (dens A₂ B₂ / 2) ^ p₃ ≤ dens S R ∧
      (127 / 128 : ℝ) < avg S fun s => avg S fun s' => indSet (heavySet B₂ A₂) (s - s') := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set R := bohr Γ_R ρ_R
  set α₂ := dens A₂ B₂
  set p₃ : ℕ := max p₂ 256
  set Mheavy := heavySet B₂ A₂
  have hB₂_ne : B₂.Nonempty := bohr_nonempty Γ hreg₂.left.le
  have hR_ne : R.Nonempty := bohr_nonempty Γ_R hρR_pos.le
  have hα₂_pos : 0 < α₂ := dens_pos hA₂_ne hB₂_ne
  have hLp3 : ((17 / 16 : ℝ) ^ p₃) < avg R fun r => avg R fun r' =>
      (corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (r - r')) ^ p₃ := by
    have h := power_mean_lift_gt (hR_ne.product hR_ne)
      (f := fun p : Vec n M × Vec n M => corrB B₂ (normInd A₂ B₂) (normInd A₂ B₂) (p.fst - p.snd))
      (fun _ _ => corrB_normInd_nonneg B₂ A₂ _) (a := 17 / 16) (by norm_num) hp₂
      (le_max_left p₂ 256) (by rwa [avg_product])
    rwa [avg_product] at h
  set B₂p := bohr Γ (ρ₂ + 2 * ρ₃)
  have hB₂p_ne : B₂p.Nonempty := bohr_nonempty Γ (by linarith only [hreg₂.left, hρR_pos, hρR_le])
  have hB₂p_le : (B₂p.card : ℝ) ≤ (129 / 128 : ℝ) * (B₂.card : ℝ) := by
    have hle := (regularBohr_card_add_sub_le hreg₂ (δ := 2 * ρ₃)
      (by linarith only [hρR_pos, hρR_le]) (c := (1 / 64 : ℝ) * α) (by positivity)
      (by linarith only [hα_le1]) (by
        linarith only [hρ₃_hi, show (1 / 64 : ℝ) * α / (200 * maxRank Γ) * ρ₂ =
          2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * maxRank Γ) * ρ₂) by
            norm_num
            ring])).left
    nlinarith only [hle, card_bohr_pos Γ hreg₂.left.le, hα_le1]
  have hcapture : ∀ r ∈ R, ∀ u : Vec n M, u + r ∈ A₂ → u ∈ B₂p := fun r hr u hur =>
    add_sub_cancel_right u r ▸ sub_mem_bohr (hA₂_sub hur)
      (bohr_mono Γ (by linarith only [hρR_le]) (bohr_image_halfG_subset hodd Γ ρ_R hr))
  set Yset := piPow p₃ B₂p
  let S_of : (Fin p₃ → Vec n M) → Finset (Vec n M) :=
    fun y => R.filter fun r => ∀ j : Fin p₃, y j + r ∈ A₂
  set cw : ℝ := (dens B₂ B₂p * α₂ ^ 2) ^ p₃
  have hcw_pos : 0 < cw := by
    dsimp only [cw, dens]
    positivity
  have hexp_weight := sifting_weight_expectation hB₂_ne hA₂_ne hcapture p₃
  have hE1 : cw * ((17 / 16 : ℝ) ^ p₃) < avg Yset fun y => (dens (S_of y) R) ^ 2 := by
    have h := hexp_weight (fun _ => (1 : ℝ))
    simp only [one_mul] at h
    rw [show (avg Yset fun y => (dens (S_of y) R) ^ 2) = avg Yset fun y =>
        (1 / ((R.card : ℝ) ^ 2)) * ∑ _s ∈ S_of y, ∑ _s' ∈ S_of y, (1 : ℝ) from
      avg_congr fun y _ => by
        dsimp only [dens]
        sum_ring, h]
    exact mul_lt_mul_of_pos_left hLp3 hcw_pos
  have hE2 : avg Yset (fun y => (1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) ≤ cw * ((33 / 32 : ℝ) ^ p₃) := by
    rw [hexp_weight (fun z => 1 - indSet Mheavy z)]
    refine mul_le_mul_of_nonneg_left
      (avg_le_const hR_ne fun r _ => avg_le_const hR_ne fun r' _ => ?_) hcw_pos.le
    by_cases hm : r - r' ∈ Mheavy
    · simp only [indSet, hm, ite_true, sub_self, zero_mul]
      positivity
    · simp only [indSet, hm, ite_false, sub_zero, one_mul]
      have hnot := mem_filter.not.mp hm
      push Not at hnot
      exact pow_le_pow_left₀ (corrB_normInd_nonneg B₂ A₂ _) (hnot (mem_univ _)) p₃
  have hEX_pos : 0 < avg Yset (fun y => (dens (S_of y) R) ^ 2 -
      128 * ((1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) -
      (1 / 4 : ℝ) * cw) := by
    rw [avg_sub, avg_sub, avg_mul_left, avg_const (piPow_nonempty p₃ hB₂p_ne)]
    linarith only [hE1, hE2,
      mul_lt_mul_of_pos_left (sifting_ratio_gap (le_max_right p₂ 256)) hcw_pos]
  obtain ⟨y₀, _, hXy₀⟩ := exists_gt_of_avg_gt (piPow_nonempty p₃ hB₂p_ne) hEX_pos
  have hdb : (128 / 129 : ℝ) ≤ dens B₂ B₂p :=
    (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 129)
      (Nat.cast_pos.mpr hB₂p_ne.card_pos)).mpr (by linarith only [hB₂p_le])
  obtain ⟨hS_ne, hσ_le, hheavy_gt⟩ :=
    sifting_extract_dense_heavy (card_bohr_pos Γ_R hρR_pos.le) hα₂_pos hdb rfl hXy₀
  exact ⟨S_of y₀, filter_subset _ R, hS_ne, hσ_le, hheavy_gt⟩

end Sifting

end Cslib.Combinatorics.Additive.KelleyMeka
