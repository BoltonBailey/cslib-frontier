/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Turán's Second Main Power-Sum Bounds

Foundational power-sum lower bounds and Chebyshev minimal-deviation bounds with constant
`8 * Real.exp 1` ([Turan1984]; [Montgomery1994]; [SosTuran1955]); downstream analytic number
theory consumers and `CslibFrontierResults/` registration (pending primary-source verification)
are tracked in #17938.

## Main results

* `Cslib.NumberTheory.TuranPowerSum.exists_mem_Icc_prod_abs_sub_ge`: Chebyshev minimal-deviation
  lower bound on `[a, b]`: for `1 ≤ n`, `a ≤ b`, and `x : Fin n → ℝ`, there exists
  `r ∈ Set.Icc a b` with `2 * ((b - a) / 4) ^ n ≤ ∏ j, |r - x j|`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem_of_antitone_pos`: scaling-invariant step
  assuming `Antitone (fun j => ‖z j‖)` and `0 < ‖z ⟨0, hn⟩‖`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem`: for `1 ≤ n`, `b z : Fin n → ℂ` with
  `Antitone (fun j => ‖z j‖)` and `1 ≤ ‖z ⟨0, hn⟩‖`,
  `(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
  `max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`.
* `Cslib.NumberTheory.TuranPowerSum.secondMainTheorem_one`: unordered unweighted variant
  (`b = 1`) assuming `∃ j₀, 1 ≤ ‖z j₀‖`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [V. T. Sós and P. Turán, *On some new theorems in the theory of Diophantine
  approximations*][SosTuran1955]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial

/-! ### Chebyshev minimal-deviation bound on `[a, b]` -/

/-- Foundational Chebyshev minimal-deviation lower bound on `[a, b]` (after [Montgomery1994];
not a registered cited-endpoint entry, tracked in #17938): for any `1 ≤ n`, `a ≤ b`, and
`x : Fin n → ℝ`, there exists `r ∈ Set.Icc a b` such that
`2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j|`. -/
theorem exists_mem_Icc_prod_abs_sub_ge {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (x : Fin n → ℝ) :
    ∃ r ∈ Set.Icc a b, 2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j| := by
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨a, Set.left_mem_Icc.mpr le_rfl, ?_⟩
    simp [zero_pow (by omega : n ≠ 0), Finset.prod_nonneg]
  let M : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hMmon : M.Monic := Polynomial.monic_prod_X_sub_C x _
  have hMdeg : M.natDegree = n := by
    simp [M]
  obtain ⟨r, hr_mem, hr_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) M.continuous.abs.continuousOn
  obtain ⟨r₁, hr₁_mem, hr₁_ne⟩ := (Set.Icc_infinite hab).exists_notMem_finset M.roots.toFinset
  have hr_pos : 0 < |M.eval r| :=
    (abs_pos.mpr fun h0 => hr₁_ne <| Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hMmon.ne_zero).mpr h0).trans_le (hr_max hr₁_mem)
  let C₀ := |M.eval r|
  let L : ℝ[X] := C ((a + b) / 2) + C ((b - a) / 2) * X
  let P : ℝ[X] := C C₀⁻¹ * M.comp L
  have hLdeg : L.natDegree = 1 := by
    dsimp only [L]
    rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by linarith)]
  have hLlead : L.leadingCoeff = (b - a) / 2 := by
    simp [L, Polynomial.leadingCoeff, hLdeg, Polynomial.coeff_C_succ]
  have hPdeg : P.degree ≤ n :=
    Polynomial.degree_le_natDegree.trans <| by
      exact_mod_cast (Polynomial.natDegree_C_mul_le _ _).trans <|
        Polynomial.natDegree_comp_le.trans (by rw [hMdeg, hLdeg, mul_one])
  have hPbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ 1 := fun u ⟨hu1, hu2⟩ => by
    have hle : |M.eval ((a + b) / 2 + (b - a) / 2 * u)| ≤ C₀ :=
      hr_max ⟨by nlinarith, by nlinarith⟩
    simp only [P, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, abs_mul, abs_inv]
    rw [abs_of_pos hr_pos, inv_mul_eq_div, div_le_one hr_pos]
    exact hle
  have hcoeff_P : P.coeff n = C₀⁻¹ * ((b - a) / 2) ^ n := by
    have hcomp_deg : (M.comp L).natDegree = n := by
      rw [Polynomial.natDegree_comp, hMdeg, hLdeg, mul_one]
    rw [Polynomial.coeff_C_mul, show (M.comp L).coeff n = (M.comp L).leadingCoeff by
      rw [Polynomial.leadingCoeff, hcomp_deg], Polynomial.leadingCoeff_comp (by omega),
      hMmon.leadingCoeff, one_mul, hLlead, hMdeg]
  have hcheb := Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one hPdeg hPbnd
  rw [hcoeff_P, inv_mul_le_iff₀ hr_pos] at hcheb
  have h2pow : (2 : ℝ) * ((b - a) / 4) ^ n ≤ C₀ := by
    have hn1 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hid : (2 : ℝ) * ((b - a) / 4) ^ n = ((b - a) / 2) ^ n / (2 : ℝ) ^ (n - 1) := by
      rw [show (b - a) / 4 = ((b - a) / 2) / 2 by ring, div_pow, hn1]
      field_simp
    rw [hid, div_le_iff₀ (by positivity)]
    linarith [hcheb]
  refine ⟨r, hr_mem, h2pow.trans_eq ?_⟩
  simp [C₀, M, Polynomial.eval_prod, abs_prod]

/-! ### Cauchy-integral evaluation on `|w| = r` -/

private lemma sub_ne_zero_of_norm_ne {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) : a - b ≠ 0 :=
  fun h0 => h (congrArg norm (sub_eq_zero.mp h0))

private lemma integral_turan_eval_eq_one {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) {z₀ : ℂ} (hz₀ : r < ‖z₀‖)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, ‖z j‖ < r) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z₀ ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
          (z₀ - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          ∏ j ∈ S, ((z₀ - z j) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z j)) = 1 := by
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr.trans hz₀)
  let g : ℂ → ℂ := fun u =>
    (z₀ * u) ^ m * ∏ j ∈ S, (u * (z₀ - z j) / (1 - z j * u))
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) r⁻¹) :=
    DifferentiableOn.mul (DifferentiableOn.pow (differentiableOn_id.const_mul z₀) m)
      (DifferentiableOn.fun_finsetProd fun j hj =>
        (differentiableOn_id.mul_const _).div
          ((differentiableOn_const _).sub (differentiableOn_id.const_mul (z j))) fun u hu h0 => by
            have hlt : ‖z j‖ * ‖u‖ < 1 :=
              (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) (norm_nonneg _)).trans_lt
                ((mul_lt_mul_of_pos_right (hS j hj) (inv_pos.mpr hr)).trans_eq
                  (mul_inv_cancel₀ hr.ne'))
            exact hlt.ne (by simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h0).symm))
  have hg_val : g z₀⁻¹ = 1 := by
    simp only [g, mul_inv_cancel₀ hz₀_ne, one_pow, one_mul]
    exact Finset.prod_eq_one fun j hj => by
      have hzj_ne : z₀ - z j ≠ 0 := sub_ne_zero_of_norm_ne (by linarith [hS j hj])
      field_simp [hz₀_ne, hzj_ne]
  have hcauchy := hg_diff.circleIntegral_sub_inv_smul
    (by rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hr hz₀)
  rw [hg_val, smul_eq_mul, mul_one] at hcauchy
  have hsub : (∮ u in C(0, r⁻¹), (u - z₀⁻¹)⁻¹ • g u) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z₀ ^ (m + 1) / (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
          (z₀ - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          ∏ j ∈ S, ((z₀ - z j) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z j)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ => deriv (circleMap 0 r⁻¹) φ • (circleMap 0 r⁻¹ φ - z₀⁻¹)⁻¹ • g (circleMap 0 r⁻¹ φ))
      (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [sub_self, sub_zero] at hcomp
    rw [circleIntegral, ← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hw_norm : ‖w‖ = r := by
      simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
    have hzw : z₀ - w ≠ 0 := sub_ne_zero_of_norm_ne (ne_of_gt (hw_norm.symm ▸ hz₀))
    have hu : circleMap 0 r⁻¹ (2 * Real.pi - θ) = w⁻¹ := by
      simp only [circleMap, zero_add, w, mul_inv, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
        Complex.exp_two_pi_mul_I, one_div]
    have hprod : ∏ j ∈ S, (w⁻¹ * (z₀ - z j) / (1 - z j * w⁻¹)) =
        ∏ j ∈ S, ((z₀ - z j) / (w - z j)) := Finset.prod_congr rfl fun j hj => by
      have hwj : w - z j ≠ 0 := sub_ne_zero_of_norm_ne (ne_of_gt (hw_norm.symm ▸ hS j hj))
      field_simp [hw0, hwj]
    have hwz_inv : w⁻¹ - z₀⁻¹ = (z₀ - w) / (w * z₀) := by field_simp [hw0, hz₀_ne]
    dsimp only [g]
    rw [deriv_circleMap, hu, hprod, hwz_inv,
      show (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w from rfl]
    simp only [smul_eq_mul, mul_pow, inv_pow, pow_succ']
    field_simp [hw0, hzw]
  rw [hsub] at hcauchy
  rw [show (2 * Real.pi : ℂ)⁻¹ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero], mul_assoc, hcauchy]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-! ### Turán telescoping identity and witness polynomial -/

private lemma turan_rational_telescoping {n : ℕ} (z : Fin n → ℂ) (w z₀ : ℂ) (k : ℕ)
    (hk : k ≤ n) (hw_ne : ∀ j < k, ∀ hj : j < n, w - z ⟨j, hj⟩ ≠ 0) (hz₀_ne : w - z₀ ≠ 0) :
    ∑ s ∈ range k,
        (∏ j ∈ Finset.Ico (s + 1) k, (if hj : j < n then z₀ - z ⟨j, hj⟩ else 1)) /
          (∏ j ∈ Finset.Ico s k, (if hj : j < n then w - z ⟨j, hj⟩ else 1)) =
      (1 - (∏ j ∈ range k, (if hj : j < n then z₀ - z ⟨j, hj⟩ else 1)) /
        (∏ j ∈ range k, (if hj : j < n then w - z ⟨j, hj⟩ else 1))) / (w - z₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have ih' := ih hk' (fun j hj => hw_ne j (Nat.lt_succ_of_lt hj))
      let num : ℕ → ℂ := fun j => if hj : j < n then z₀ - z ⟨j, hj⟩ else 1
      let den : ℕ → ℂ := fun j => if hj : j < n then w - z ⟨j, hj⟩ else 1
      have hden_ne : ∀ j < k + 1, den j ≠ 0 := fun j hj => by
        have hjn : j < n := lt_of_lt_of_le hj hk
        simp only [den, hjn, ↓reduceDIte]
        exact hw_ne j hj hjn
      have hstep : ∀ s ∈ range k,
          (∏ j ∈ Finset.Ico (s + 1) (k + 1), num j) / (∏ j ∈ Finset.Ico s (k + 1), den j) =
            (num k / den k) *
              ((∏ j ∈ Finset.Ico (s + 1) k, num j) / (∏ j ∈ Finset.Ico s k, den j)) :=
          fun s hs => by
        have hsk : s + 1 ≤ k := Finset.mem_range.mp hs
        rw [Finset.prod_Ico_succ_top hsk,
          Finset.prod_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.mp hs))]
        ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih']
      have hlast : (∏ j ∈ Finset.Ico (k + 1) (k + 1), num j) /
          (∏ j ∈ Finset.Ico k (k + 1), den j) = 1 / den k := by simp
      rw [hlast]
      have hprod_k : ∏ j ∈ range k, den j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          hden_ne j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have hden_k : den k ≠ 0 := hden_ne k (Nat.lt_succ_self k)
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hnum_k : num k = z₀ - z ⟨k, hk_lt⟩ := by simp [num, hk_lt]
      have hden_k' : den k = w - z ⟨k, hk_lt⟩ := by simp [den, hk_lt]
      rw [Finset.prod_range_succ num k, Finset.prod_range_succ den k, hnum_k, hden_k']
      rw [hden_k'] at hden_k
      generalize hPn : (∏ j ∈ range k, num j) = Pnum
      generalize hPd : (∏ j ∈ range k, den j) = Pden
      rw [hPd] at hprod_k
      field_simp [hprod_k, hden_k, hz₀_ne]
      ring

private noncomputable def secondMainIntegrand {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (s : ℕ) (θ : ℝ) : ℂ :=
  (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
    ∏ j ∈ Finset.Ico s n, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
      if hj : j < n then z ⟨j, hj⟩ else 0))⁻¹

private noncomputable def secondMainCoeff {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ) (s : ℕ) : ℂ :=
  -(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ

private noncomputable def secondMainWitnessPoly {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ)
    (k : ℕ) : ℂ[X] :=
  ∑ s ∈ range k,
    C (secondMainCoeff m r z s) * X ^ (m + 1) *
      ∏ j ∈ Finset.Ico (s + 1) n, (X - C (if hj : j < n then z ⟨j, hj⟩ else 0))

private lemma secondMainWitnessPoly_support {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (k : ℕ) :
    ∀ ν ∈ (secondMainWitnessPoly m r z k).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  let Q : ℂ[X] := ∑ s ∈ range k,
    C (secondMainCoeff m r z s) *
      ∏ j ∈ Finset.Ico (s + 1) n, (X - C (if hj : j < n then z ⟨j, hj⟩ else 0))
  have hP : secondMainWitnessPoly m r z k = X ^ (m + 1) * Q := by
    unfold secondMainWitnessPoly
    simp only [Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hQdeg : Q.natDegree ≤ n - 1 := by
    dsimp only [Q]
    nat_degree
    simp only [Nat.card_Ico]
    omega
  rw [hP]
  exact support_X_pow_mul_subset_Icc hn Q hQdeg

private lemma continuous_secondMainIntegrand {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (s : ℕ) :
    Continuous (secondMainIntegrand m r z s) := by
  unfold secondMainIntegrand
  refine Continuous.inv₀ (Continuous.mul (by fun_prop)
    (continuous_finsetProd _ fun _ _ => by fun_prop)) fun θ => ?_
  have hw : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    simp [Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  refine mul_ne_zero (pow_ne_zero _ (fun h0 => by
    have : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 0 := by rw [h0, norm_zero]
    linarith)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  have hjn : j < n := (Finset.mem_Ico.mp hj).2
  simp only [hjn, ↓reduceDIte]
  exact sub_ne_zero_of_norm_ne (by rw [hw]; exact hsep ⟨j, hjn⟩)

private lemma prod_Ico_sub_split {n : ℕ} (z : Fin n → ℂ) (c : ℂ) {a k : ℕ}
    (hak : a ≤ k) (hkn : k ≤ n) :
    ∏ j ∈ Finset.Ico a n, (c - if hj : j < n then z ⟨j, hj⟩ else 0) =
      (∏ j ∈ Finset.Ico a k, if hj : j < n then c - z ⟨j, hj⟩ else 1) *
        (∏ j ∈ Finset.Ico k n, if hj : j < n then c - z ⟨j, hj⟩ else 1) := by
  have hpre : ∏ j ∈ Finset.Ico a n, (c - if hj : j < n then z ⟨j, hj⟩ else 0) =
      ∏ j ∈ Finset.Ico a n, if hj : j < n then c - z ⟨j, hj⟩ else 1 :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
  exact hpre.trans (Finset.prod_Ico_consecutive _ hak hkn).symm

private lemma prod_Ico_div_eq_finset_filter {n k : ℕ} (z : Fin n → ℂ) (w z₀ : ℂ) :
    ∏ j ∈ Finset.Ico k n, ((z₀ - if hj : j < n then z ⟨j, hj⟩ else 0) /
        (w - if hj : j < n then z ⟨j, hj⟩ else 0)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ((z₀ - z j) / (w - z j)) :=
  Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ _ _ h => Fin.mk.inj h)
    (fun j hj => ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩)
    (fun j hj => by simp [(Finset.mem_Ico.mp hj).2])

private lemma secondMainWitnessPoly_eval_sum_eq {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (k : ℕ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (z₀ : ℂ) :
    (secondMainWitnessPoly m r z k).eval z₀ = -(2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ s ∈ range k, (z₀ ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ := by
  unfold secondMainWitnessPoly secondMainCoeff
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub]
  rw [Finset.sum_congr rfl fun s _ => show (-(2 * Real.pi : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ)) * z₀ ^ (m + 1) *
      ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0) =
      -(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (z₀ ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ by rw [intervalIntegral.integral_const_mul]; ring,
    ← Finset.mul_sum]
  congr 1
  exact (intervalIntegral.integral_finsetSum fun s _ => (continuous_const.mul
    (continuous_secondMainIntegrand m hr z hsep s)).intervalIntegrable 0 (2 * Real.pi)).symm

private lemma secondMainWitnessPoly_eval_large {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) {k : ℕ} (hk : k ≤ n) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖)
    (hS : ∀ j : Fin n, k ≤ j.val → ‖z j‖ < r) {i : Fin n} (hi : i.val < k) :
    (secondMainWitnessPoly m r z k).eval (z i) = 1 := by
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = r := fun θ => by
    simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j =>
    if hj : j.val < k then (hL j hj).ne else (hS j (Nat.le_of_not_lt hj)).ne'
  have hid_integrand : ∀ θ : ℝ, (∑ s ∈ range k, (z i ^ (m + 1) *
        ∏ j ∈ Finset.Ico (s + 1) n, (z i - if hj : j < n then z ⟨j, hj⟩ else 0)) *
        secondMainIntegrand m r z s θ) = -((z i ^ (m + 1) / (w θ ^ m * (z i - w θ))) *
        ∏ j ∈ Finset.Ico k n, ((z i - if hj : j < n then z ⟨j, hj⟩ else 0) /
          (w θ - if hj : j < n then z ⟨j, hj⟩ else 0))) := fun θ => by
    let num : ℕ → ℂ := fun j => if hj : j < n then z i - z ⟨j, hj⟩ else 1
    let den : ℕ → ℂ := fun j => if hj : j < n then w θ - z ⟨j, hj⟩ else 1
    have hsplit_term : ∀ s ∈ range k, (z i ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n,
          (z i - if hj : j < n then z ⟨j, hj⟩ else 0)) * secondMainIntegrand m r z s θ =
        (z i ^ (m + 1) / w θ ^ m) * ((∏ j ∈ Finset.Ico k n, num j) /
          (∏ j ∈ Finset.Ico k n, den j)) *
          ((∏ j ∈ Finset.Ico (s + 1) k, num j) / (∏ j ∈ Finset.Ico s k, den j)) := fun s hs => by
      have hs_lt : s < k := Finset.mem_range.mp hs
      dsimp only [secondMainIntegrand]
      change (z i ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n,
            (z i - if hj : j < n then z ⟨j, hj⟩ else 0)) *
          (w θ ^ m * ∏ j ∈ Finset.Ico s n, (w θ - if hj : j < n then z ⟨j, hj⟩ else 0))⁻¹ = _
      rw [prod_Ico_sub_split z (z i) hs_lt hk, prod_Ico_sub_split z (w θ) hs_lt.le hk]
      ring
    have hw0 : w θ ≠ 0 := fun h0 => hr.ne' (by rw [← hw_norm θ, h0, norm_zero])
    have hzw_ne : z i - w θ ≠ 0 := sub_ne_zero_of_norm_ne (by rw [hw_norm θ]; exact (hL i hi).ne')
    have hwz_ne : w θ - z i ≠ 0 := fun h0 => hzw_ne (by linear_combination -h0)
    have hprod_div : ∏ j ∈ Finset.Ico k n, ((z i - if hj : j < n then z ⟨j, hj⟩ else 0) /
        (w θ - if hj : j < n then z ⟨j, hj⟩ else 0)) =
        (∏ j ∈ Finset.Ico k n, num j) / (∏ j ∈ Finset.Ico k n, den j) := by
      rw [Finset.prod_div_distrib]
      congr 1 <;> exact Finset.prod_congr rfl fun j hj => by
        simp [num, den, (Finset.mem_Ico.mp hj).2]
    rw [Finset.sum_congr rfl hsplit_term, ← Finset.mul_sum,
      turan_rational_telescoping z (w θ) (z i) k hk
        (fun j hj hjn => sub_ne_zero_of_norm_ne (by rw [hw_norm θ]; exact (hL ⟨j, hjn⟩ hj).ne))
        hwz_ne, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [i.isLt]),
      zero_div, sub_zero, one_div, hprod_div]
    field_simp [pow_ne_zero m hw0, hzw_ne, hwz_ne]
    ring
  rw [secondMainWitnessPoly_eval_sum_eq m hr z k hsep (z i),
    intervalIntegral.integral_congr fun θ _ => hid_integrand θ,
    intervalIntegral.integral_neg, mul_neg, neg_mul, neg_neg,
    intervalIntegral.integral_congr fun θ _ =>
      congrArg _ (prod_Ico_div_eq_finset_filter z (w θ) (z i))]
  exact integral_turan_eval_eq_one m hr z (hL i hi) _ fun j hj => hS j (Finset.mem_filter.mp hj).2

private lemma secondMainWitnessPoly_eval_small {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) {k : ℕ} {j : Fin n} (hj : k ≤ j.val) :
    (secondMainWitnessPoly m r z k).eval (z j) = 0 := by
  unfold secondMainWitnessPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hmem : j.val ∈ Finset.Ico (s + 1) n :=
    Finset.mem_Ico.mpr ⟨Nat.le_trans (Finset.mem_range.mp hs) hj, j.isLt⟩
  have hprod : ∏ i ∈ Finset.Ico (s + 1) n, (z j - if hi : i < n then z ⟨i, hi⟩ else 0) = 0 :=
    Finset.prod_eq_zero hmem (by simp [j.isLt])
  rw [hprod, mul_zero]

private lemma norm_secondMainCoeff_le {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (s : ℕ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) :
    ‖secondMainCoeff m r z s‖ ≤
      r ^ (-(m : ℤ)) * (∏ j ∈ Finset.Ico s n,
        if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1)⁻¹ := by
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let denom : ℝ := ∏ j ∈ Finset.Ico s n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1
  have hdenom_pos : 0 < denom := Finset.prod_pos fun j _ => by
    split_ifs with hjn
    · exact abs_pos.mpr (sub_ne_zero.mpr (hsep ⟨j, hjn⟩))
    · exact zero_lt_one
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖secondMainIntegrand m r z s θ‖ ≤ r ^ (-(m : ℤ)) * denom⁻¹ := fun θ _ => by
    have hw : ‖w θ‖ = r := by
      simp [w, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
    have hlow : r ^ (m : ℤ) * denom ≤
        ‖w θ ^ m * ∏ j ∈ Finset.Ico s n,
          (w θ - if hj : j < n then z ⟨j, hj⟩ else 0)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_prod, hw, zpow_natCast]
      refine mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun j hj => ?_)
        (pow_nonneg hr.le m)
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp only [hjn, ↓reduceDIte, ← hw]
      exact abs_norm_sub_norm_le _ _
    dsimp only [secondMainIntegrand]
    rw [norm_inv]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [show (r ^ (-(m : ℤ)) * denom⁻¹)⁻¹ = r ^ m * denom by
      rw [mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv]]
    exact hlow
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hpi : ‖-(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_neg, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  unfold secondMainCoeff
  rw [norm_mul, hpi]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_left_comm (2 * Real.pi)⁻¹,
    inv_mul_cancel₀ (by positivity), mul_one]

private lemma prod_Ico_abs_sub_eq_prod {n : ℕ} (r : ℝ) (z : Fin n → ℂ) :
    (∏ j ∈ Finset.Ico 0 n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) =
      ∏ j : Fin n, |r - ‖z j‖| := by
  rw [Nat.Ico_zero_eq_range,
    Finset.prod_range (fun j => if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1)]
  exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]

private lemma prod_range_abs_sub_le_pow {n s k : ℕ} (hk : k ≤ n) (hsk : s < k) {r δ : ℝ}
    (z : Fin n → ℂ) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    (∏ j ∈ range s, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) ≤ δ ^ s := by
  have hfac : ∀ j ∈ range s, (if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) ≤ δ := fun j hj => by
    have hjk : j < k := lt_trans (Finset.mem_range.mp hj) hsk
    have hjn : j < n := lt_of_lt_of_le hjk hk
    simp only [hjn, ↓reduceDIte]
    have ⟨hlt, hle⟩ := hL ⟨j, hjn⟩ hjk
    rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  exact (Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) hfac).trans_eq (by simp)

private lemma geom_sum_quarter_half_le (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ 1 := by
  have hgeom : ∀ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s :=
    fun s _ => by
      have hpow : δ ^ s ≤ 1 := pow_le_one₀ hδ hδ1
      rw [pow_add]
      calc δ ^ s / ((2 : ℝ) ^ s * 2 ^ 2) ≤ 1 / ((2 : ℝ) ^ s * 2 ^ 2) := by gcongr
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by rw [one_div_pow]; ring
  refine (Finset.sum_le_sum hgeom).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k]
  have hgs : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1)) =
      (1 / 2 : ℝ) * (1 - (1 / 2) ^ k) := by ring
  rw [hgs]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma sum_norm_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ 1) :
    ((∏ j ∈ s, (X - C (f j))).sum fun _ a => ‖a‖) ≤ (2 : ℝ) ^ s.card := by
  refine (Finset.le_prod_of_submultiplicative_of_nonneg
    (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
    (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by rw [← C_1, Polynomial.sum_C_index norm_zero, norm_one])
    (Polynomial.sum_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le) _ _).trans ?_
  refine (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ))
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun j hj => ?_).trans_eq
    (by simp only [Finset.prod_const])
  refine (Polynomial.sum_sub_le_of_subadditive norm_zero norm_neg norm_add_le X _).trans ?_
  rw [← mul_one X, Polynomial.sum_X_mul_eq norm_zero, ← C_1,
    Polynomial.sum_C_index norm_zero, Polynomial.sum_C_index norm_zero, norm_one]
  linarith [hf j hj]

private lemma sum_norm_secondMainWitnessPoly_le {n : ℕ} (m : ℕ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Fin n → ℂ) (hz_le : ∀ j : Fin n, ‖z j‖ ≤ 1)
    (hsep : ∀ j : Fin n, r ≠ ‖z j‖)
    (hcheb : 2 * (δ / 4) ^ n ≤ ∏ j : Fin n, |r - ‖z j‖|) {k : ℕ} (hk : k ≤ n)
    (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    ((secondMainWitnessPoly m r z k).sum fun _ a => ‖a‖) ≤ r ^ (-(m : ℤ)) * (8 / δ) ^ n := by
  have hsum_le : ((secondMainWitnessPoly m r z k).sum fun _ a => ‖a‖) ≤
      ∑ s ∈ range k, ‖secondMainCoeff m r z s‖ * (2 : ℝ) ^ (n - (s + 1)) := by
    unfold secondMainWitnessPoly
    refine (le_sum_of_subadditive (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
      (by simp [Polynomial.sum_zero_index])
      (Polynomial.sum_add_le_of_subadditive norm_zero norm_add_le) _ _).trans
      (Finset.sum_le_sum fun s _ => ?_)
    have hc : ((C (secondMainCoeff m r z s) * X ^ (m + 1)).sum fun _ a => ‖a‖) ≤
        ‖secondMainCoeff m r z s‖ :=
      (Polynomial.sum_C_mul_le_of_submultiplicative
        norm_zero norm_add_le norm_mul_le _ _).trans_eq <| by
          rw [X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ norm_zero, norm_one, mul_one]
    have hp : ((∏ j ∈ Finset.Ico (s + 1) n,
        (X - C (if hj : j < n then z ⟨j, hj⟩ else 0))).sum fun _ a => ‖a‖) ≤
        (2 : ℝ) ^ (n - (s + 1)) :=
      (sum_norm_prod_X_sub_C_le (Finset.Ico (s + 1) n)
        (fun j => if hj : j < n then z ⟨j, hj⟩ else 0) fun j hj => by
          have hjn : j < n := (Finset.mem_Ico.mp hj).2
          simpa [hjn] using hz_le ⟨j, hjn⟩).trans_eq (by simp only [Nat.card_Ico])
    exact (Polynomial.sum_mul_le_of_submultiplicative
      norm_zero norm_add_le norm_mul_le _ _).trans
      (mul_le_mul hc hp (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  have hterm_le : ∀ s ∈ range k,
      ‖secondMainCoeff m r z s‖ * (2 : ℝ) ^ (n - (s + 1)) ≤
        r ^ (-(m : ℤ)) * (8 / δ) ^ n * (δ ^ s / (2 : ℝ) ^ (s + 2)) := fun s hs => by
    have hsk : s < k := Finset.mem_range.mp hs
    let P : ℕ → ℝ := fun s₀ => ∏ j ∈ Finset.Ico s₀ n, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1
    have hPs_pos : 0 < P s := Finset.prod_pos fun j _ => by
      split_ifs with hjn
      · exact abs_pos.mpr (sub_ne_zero.mpr (hsep ⟨j, hjn⟩))
      · exact zero_lt_one
    have hPs_inv : (P s)⁻¹ ≤ δ ^ s / (2 * (δ / 4) ^ n) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (δ / 4) ^ n), inv_mul_le_iff₀ hPs_pos]
      have hP0 : P 0 = (∏ j ∈ range s, if hj : j < n then |r - ‖z ⟨j, hj⟩‖| else 1) * P s := by
        simp only [P, ← Finset.prod_Ico_consecutive _ (Nat.zero_le s) (lt_of_lt_of_le hsk hk).le,
          Nat.Ico_zero_eq_range]
      exact (hcheb.trans_eq (prod_Ico_abs_sub_eq_prod r z).symm |>.trans (hP0.le.trans
        (mul_le_mul_of_nonneg_right (prod_range_abs_sub_le_pow hk hsk z hL) hPs_pos.le)))
        |>.trans_eq (mul_comm _ _)
    have hcoeff := (norm_secondMainCoeff_le m hr z s hsep).trans
      (mul_le_mul_of_nonneg_left hPs_inv (by positivity))
    refine (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq ?_
    rw [pow_sub₀ _ (by norm_num) (by omega), pow_add (2 : ℝ) s 2, pow_succ (2 : ℝ) s,
      div_pow, div_pow, show (8 : ℝ) ^ n = (2 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    field_simp
  refine hsum_le.trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_sum_quarter_half_le k hδ.le hδ1)
    (by positivity)).trans_eq (mul_one _)

private lemma turan_secondMain_const_le {n m : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : (if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)) ≤ r) :
    r ^ (-(m : ℤ)) *
      (8 / (1 - if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n))) ^ n ≤
      (8 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < m + n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmn0 : (m + n : ℝ) ≠ 0 := hmn_pos.ne'
  by_cases hm : m = 0
  · subst hm
    have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      simpa [one_div] using Real.one_add_inv_pow_le_exp (n := n)
    have h2 : Real.exp 1 ≤ (Real.exp 1) ^ n :=
      le_self_pow₀ (Real.one_le_exp (by norm_num)) (by omega : n ≠ 0)
    have h3 : (8 : ℝ) / (1 - 1 / (n + 1 : ℝ)) = 8 * (1 + 1 / n) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0, hn1]
      ring
    simp only [↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_add]
    rw [h3, mul_pow]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    rw [mul_div_cancel_right₀ _ hn0]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hr_pos : 0 < r := lt_of_lt_of_le (by simp only [hm, ↓reduceIte]; positivity) hr
    have hr_inv : r⁻¹ ≤ 1 + (n : ℝ) / m := by
      have hmn_div : 0 < (m : ℝ) / (m + n) := by positivity
      calc r⁻¹ ≤ ((m : ℝ) / (m + n))⁻¹ := inv_anti₀ hmn_div (by simpa [hm] using hr)
        _ = 1 + (n : ℝ) / m := by field_simp
    have h1 : r ^ (-(m : ℤ)) ≤ (Real.exp 1) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hr_inv m).trans
        ((Real.one_add_div_pow_le_exp (m := m) (x := (n : ℝ)) (by linarith)).trans_eq
          (by rw [← Real.exp_natCast_mul, mul_one]))
    have h2 : (8 / (1 - (m : ℝ) / (m + n))) ^ n = (8 * (m + n : ℝ) / n) ^ n := by
      congr 1
      field_simp [hn0, hmn0]
      ring
    simp only [hm, ↓reduceIte, h2]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring

private lemma antitone_filter_gt_lt {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ} {i : Fin n}
    (hi : i.val < (Finset.univ.filter (fun j : Fin n => r < f j)).card) : r < f i := by
  by_contra! hle
  have hsub : Finset.univ.filter (fun j : Fin n => r < f j) ⊆ Finset.Iio i := fun j hj =>
    Finset.mem_Iio.mpr <| by
      by_contra! hij
      exact absurd (hf hij) (not_le_of_gt (lt_of_le_of_lt hle (Finset.mem_filter.mp hj).2))
  have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
  omega

private lemma antitone_filter_gt_ge {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ}
    (hsep : ∀ j : Fin n, r ≠ f j) {j : Fin n}
    (hj : (Finset.univ.filter (fun j : Fin n => r < f j)).card ≤ j.val) : f j < r := by
  refine lt_of_le_of_ne ?_ (hsep j).symm
  by_contra! hgt
  have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun x : Fin n => r < f x) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hgt (hf (Finset.mem_Iic.mp hx))⟩
  have := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub)
  omega

private lemma secondMainTheorem_norm_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : ‖z ⟨0, hn⟩‖ = 1) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have : NeZero n := ⟨by omega⟩
  have hz0' : ‖z 0‖ = 1 := hz0
  let a : ℝ := if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)
  let δ : ℝ := 1 - a
  have ha_pos : 0 < a := by by_cases hm : m = 0 <;> simp only [a, hm, ↓reduceIte] <;> positivity
  have ha_lt : a < 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hm : m = 0
    · simp only [a, hm, ↓reduceIte]; rw [div_lt_one (by positivity)]; linarith
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      simp only [a, hm, ↓reduceIte]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr_mem, hcheb⟩ := exists_mem_Icc_prod_abs_sub_ge hn ha_lt.le (fun j => ‖z j‖)
  have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr_mem.1
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j h0 => by
    have h0' : ∏ i : Fin n, |r - ‖z i‖| = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    have hpos : 0 < 2 * (δ / 4) ^ n := by positivity
    linarith [hcheb]
  let S_large : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r < ‖z j‖)
  let k : ℕ := S_large.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (hz0'.symm ▸ hr_mem.2) (fun hr1 => hsep 0 hr1)⟩⟩
  have hk_le : k ≤ n := by simpa [k] using S_large.card_le_univ
  have hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ := fun i hi => antitone_filter_gt_lt hz_anti hi
  have hS : ∀ j : Fin n, k ≤ j.val → ‖z j‖ < r := fun j hj =>
    antitone_filter_gt_ge hz_anti hsep hj
  let P := secondMainWitnessPoly m r z k
  let k₀ : Fin n := ⟨k - 1, by omega⟩
  have hsum_eval : ∑ j : Fin n, b j * P.eval (z j) = ∑ j ∈ Finset.Iic k₀, b j := by
    rw [← Finset.univ_inter (Finset.Iic k₀), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k
    · have hmem : j ∈ Finset.Iic k₀ := Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_pred_of_lt hj))
      simp only [hmem, ↓reduceIte, P, secondMainWitnessPoly_eval_large m hr_pos z hk_le hL hS hj,
        mul_one]
    · have hjk : j ∉ Finset.Iic k₀ := fun h => by
        have hle := Fin.le_def.mp (Finset.mem_Iic.mp h); change j.val ≤ k - 1 at hle; omega
      simp [P, secondMainWitnessPoly_eval_small m r z (by omega : k ≤ j.val), hjk]
  have hC := (sum_norm_secondMainWitnessPoly_le m hr_pos (sub_pos.mpr ha_lt) (by linarith) z
    (fun j => hz0' ▸ hz_anti (Fin.zero_le j)) hsep (by simpa [δ] using hcheb) hk_le
    (fun i hi => ⟨hL i hi, by linarith [hz_anti (Fin.zero_le i), hz0', hr_mem.1]⟩)).trans
    (turan_secondMain_const_le hn hr_mem.1)
  have hmul := ((Finset.inf'_le (fun t : Fin n => ‖∑ j ∈ Finset.Iic t, b j‖)
    (Finset.mem_univ k₀)).trans <| hsum_eval ▸ norm_sum_eval_le_sum_norm_mul_sup hn m b z P
    (secondMainWitnessPoly_support hn m r z k)).trans (mul_le_mul_of_nonneg_right hC
    ((norm_nonneg _).trans (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))))
  refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, show (n : ℝ) / (8 * Real.exp 1 * (m + n : ℝ)) *
    (8 * Real.exp 1 * (m + n : ℝ) / n) = 1 by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hmn0 : (m + n : ℝ) ≠ 0 := by positivity
      field_simp, one_pow, one_mul]

/-- Foundational scaling-invariant step toward Turán's second main power-sum inequality (after
[Turan1984], [SosTuran1955], and [Montgomery1994]; not a registered
cited-endpoint entry, tracked in #17938): for `1 ≤ n`, `m : ℕ`, and `b z : Fin n → ℂ` with
`Antitone (fun j => ‖z j‖)` and `0 < ‖z ⟨0, hn⟩‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
`max_{m + 1 ≤ ν ≤ m + n} ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖`. -/
theorem secondMainTheorem_of_antitone_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : 0 < ‖z ⟨0, hn⟩‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖) := by
  let R : ℝ := ‖z ⟨0, hn⟩‖
  have hR : 0 ≤ R := hz0.le
  let z' : Fin n → ℂ := fun j => z j / (R : ℂ)
  have hz'_anti : Antitone (fun j => ‖z' j‖) := fun i j hij => by
    simp only [z', norm_div, Complex.norm_real, Real.norm_of_nonneg hR]
    exact div_le_div_of_nonneg_right (hz_anti hij) hR
  have hz'0 : ‖z' ⟨0, hn⟩‖ = 1 := by simp [z', R, Complex.norm_real, hz0.ne']
  refine (secondMainTheorem_norm_one hn m b z' hz'_anti hz'0).trans_eq ?_
  refine Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => ?_
  have hpow : ∀ j : Fin n, b j * z' j ^ ν = (R : ℂ) ^ (-(ν : ℤ)) * (b j * z j ^ ν) := fun j => by
    simp only [z', div_pow, zpow_neg, zpow_natCast]
    ring
  simp_rw [hpow, ← Finset.mul_sum, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg hR]
  dsimp only [R]

/-- Foundational `8 * Real.exp 1` step for Turán's second main power-sum inequality (after
[Turan1984], [SosTuran1955], and [Montgomery1994]; not a registered
cited-endpoint entry, tracked in #17938): for `1 ≤ n`, `m : ℕ`, and `b z : Fin n → ℂ` with
`‖z 0‖ ≥ ‖z 1‖ ≥ ⋯ ≥ ‖z (n - 1)‖` and `1 ≤ ‖z ⟨0, hn⟩‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n * min_{k} ‖∑ j ≤ k, b j‖ ≤`
`max_{m + 1 ≤ ν ≤ m + n} ‖∑ j, b j * z j ^ ν‖`. -/
theorem secondMainTheorem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : 1 ≤ ‖z ⟨0, hn⟩‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  refine (secondMainTheorem_of_antitone_pos hn m b z hz_anti (by positivity)).trans ?_
  refine Finset.sup'_le _ _ fun ν hν => ?_
  have hzpow : ‖z ⟨0, hn⟩‖ ^ (-(ν : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hz0 (by omega)
  exact (mul_le_of_le_one_left (norm_nonneg _) hzpow).trans
    (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖) hν)

/-- Unordered unweighted (`b = 1`) specialization of `secondMainTheorem`: for `m : ℕ`
and `z : Fin n → ℂ` with `∃ j₀, 1 ≤ ‖z j₀‖`,
`(n / (8 * Real.exp 1 * (m + n))) ^ n ≤ max_{m + 1 ≤ ν ≤ m + n} ‖∑ j, z j ^ ν‖`. -/
theorem secondMainTheorem_one {n : ℕ} (m : ℕ) (z : Fin n → ℂ)
    (hz : ∃ j₀ : Fin n, 1 ≤ ‖z j₀‖) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n ≤
      (Finset.Icc (m + 1) (m + n)).sup'
        ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by obtain ⟨j₀, _⟩ := hz; have := j₀.isLt; omega⟩⟩
        (fun ν => ‖∑ j, z j ^ ν‖) := by
  rcases hz with ⟨j₀, hj₀⟩
  have hn : 1 ≤ n := by have := j₀.isLt; omega
  have : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun j => ‖z j‖)
  have hz'_anti : Antitone (fun j => ‖z (σ j)‖) := Tuple.antitone_sortDesc (fun j => ‖z j‖)
  have hz'0 : 1 ≤ ‖z (σ ⟨0, hn⟩)‖ :=
    hj₀.trans (by simpa [σ] using hz'_anti (Fin.zero_le (σ.symm j₀)))
  have hinf : 1 ≤ (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun k : Fin n => ‖∑ _j ∈ Finset.Iic k, (1 : ℂ)‖) := by
    refine Finset.le_inf' _ _ fun k _ => ?_
    have hk_pos : 1 ≤ (Finset.Iic k).card :=
      Finset.card_pos.mpr ⟨⟨0, hn⟩, Finset.mem_Iic.mpr (Nat.zero_le k.val)⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    exact_mod_cast hk_pos
  have hmain := secondMainTheorem hn m (fun _ => (1 : ℂ)) (fun j => z (σ j)) hz'_anti hz'0
  refine (le_mul_of_one_le_right (by positivity) hinf).trans (hmain.trans_eq ?_)
  refine Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => ?_
  simp only [one_mul]
  rw [Equiv.sum_comp σ (fun j => z j ^ ν)]

end Cslib.NumberTheory.TuranPowerSum
