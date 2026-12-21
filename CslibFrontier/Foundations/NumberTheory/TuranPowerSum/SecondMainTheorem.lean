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
open Cslib.ForMathlib.Polynomial (sum_X_mul_eq sum_add_le_of_subadditive
  sum_mul_le_of_submultiplicative sum_sub_le_of_subadditive)

/-! ### Chebyshev minimal-deviation bound on `[a, b]` -/

/-- Foundational Chebyshev minimal-deviation lower bound on `[a, b]` (after [Montgomery1994];
not a registered cited-endpoint entry, tracked in #17938): for any `1 ≤ n`, `a ≤ b`, and
`x : Fin n → ℝ`, there exists `r ∈ Set.Icc a b` such that
`2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j|`. -/
theorem exists_mem_Icc_prod_abs_sub_ge {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (x : Fin n → ℝ) :
    ∃ r ∈ Set.Icc a b, 2 * ((b - a) / 4) ^ n ≤ ∏ j : Fin n, |r - x j| := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, Set.left_mem_Icc.mpr le_rfl,
      by simp [zero_pow (by omega : n ≠ 0), Finset.prod_nonneg]⟩
  let M : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hMmon : M.Monic := Polynomial.monic_prod_X_sub_C x _
  have hMdeg : M.natDegree = n := by simp [M]
  obtain ⟨r, hr_mem, hr_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) M.continuous.abs.continuousOn
  obtain ⟨r₁, hr₁_mem, hr₁_ne⟩ := (Set.Icc_infinite hab).exists_notMem_finset M.roots.toFinset
  have hr_pos : 0 < |M.eval r| :=
    (abs_pos.mpr fun h0 => hr₁_ne <| Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hMmon.ne_zero).mpr h0).trans_le (hr_max hr₁_mem)
  let L : ℝ[X] := C ((b - a) / 2) * X + C ((a + b) / 2)
  let P : ℝ[X] := C |M.eval r|⁻¹ * M.comp L
  have hLdeg : L.natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by linarith)]
  have hcheb := Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one (n := n) (P := P)
    (Polynomial.degree_le_natDegree.trans <| by
      exact_mod_cast (Polynomial.natDegree_C_mul_le _ _).trans <|
        Polynomial.natDegree_comp_le.trans (by rw [hMdeg, hLdeg, mul_one]))
    (fun u ⟨hu1, hu2⟩ => by
      simp only [P, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, abs_mul, abs_inv]
      rw [abs_of_pos hr_pos, inv_mul_eq_div, div_le_one hr_pos]
      exact hr_max ⟨by nlinarith, by nlinarith⟩)
  rw [Polynomial.coeff_C_mul, show (M.comp L).coeff n = (M.comp L).leadingCoeff by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_comp, hMdeg, hLdeg, mul_one],
    Polynomial.leadingCoeff_comp (by omega), hMmon.leadingCoeff, one_mul,
    show L.leadingCoeff = (b - a) / 2 by simp [L, Polynomial.leadingCoeff, hLdeg],
    hMdeg, inv_mul_le_iff₀ hr_pos] at hcheb
  refine ⟨r, hr_mem, ?_⟩
  rw [show ∏ j : Fin n, |r - x j| = |M.eval r| by simp [M, Polynomial.eval_prod, abs_prod],
    show (b - a) / 4 = ((b - a) / 2) / 2 by ring, div_pow,
    show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn],
    ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ (by positivity)]
  linarith

/-! ### Cauchy-integral evaluation on `|w| = r` -/

private lemma sub_ne_zero_of_norm_ne {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) : a - b ≠ 0 :=
  fun h0 => h (congrArg norm (sub_eq_zero.mp h0))

private lemma norm_circle_mul {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  simp [Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]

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
          ((differentiableOn_const _).sub (differentiableOn_id.const_mul (z j))) fun u hu h0 =>
            ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) (norm_nonneg _)).trans_lt
              ((mul_lt_mul_of_pos_right (hS j hj) (inv_pos.mpr hr)).trans_eq
                (mul_inv_cancel₀ hr.ne'))).ne
              (by simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h0).symm))
  have hcauchy := hg_diff.circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.mpr ((norm_inv z₀).symm ▸ inv_strictAnti₀ hr hz₀))
  rw [show g z₀⁻¹ = 1 by
      simp only [g, mul_inv_cancel₀ hz₀_ne, one_pow, one_mul]
      exact Finset.prod_eq_one fun j hj => by
        field_simp [hz₀_ne, sub_ne_zero_of_norm_ne (a := z₀) (b := z j) (by linarith [hS j hj])],
    circleIntegral, smul_eq_mul, mul_one] at hcauchy
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun φ => Complex.I⁻¹ * (deriv (circleMap 0 r⁻¹) φ •
      (circleMap 0 r⁻¹ φ - z₀⁻¹)⁻¹ • g (circleMap 0 r⁻¹ φ)))
    (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hcomp
  rw [show (1 : ℂ) = (2 * Real.pi : ℂ)⁻¹ * (Complex.I⁻¹ * (2 * Real.pi * Complex.I)) by
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero], ← hcauchy,
    ← intervalIntegral.integral_const_mul Complex.I⁻¹, ← hcomp]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => ?_)
  let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = r := norm_circle_mul hr θ
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hw_norm.symm ▸ hr)
  have hzw : z₀ - w ≠ 0 := sub_ne_zero_of_norm_ne (ne_of_gt (hw_norm.symm ▸ hz₀))
  dsimp only [g]
  rw [deriv_circleMap,
    show circleMap 0 r⁻¹ (2 * Real.pi - θ) = w⁻¹ by
      simp only [circleMap, w, zero_add, Complex.ofReal_inv, mul_inv, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
        Complex.exp_two_pi_mul_I,
        one_div],
    Finset.prod_congr rfl fun j hj =>
      show w⁻¹ * (z₀ - z j) / (1 - z j * w⁻¹) = (z₀ - z j) / (w - z j) by
      field_simp [hw0, sub_ne_zero_of_norm_ne (ne_of_gt (hw_norm.symm ▸ hS j hj))],
    show w⁻¹ - z₀⁻¹ = (z₀ - w) / (w * z₀) by field_simp [hw0, hz₀_ne]]
  change (z₀ ^ (m + 1) / (w ^ m * (z₀ - w))) * ∏ j ∈ S, ((z₀ - z j) / (w - z j)) = _
  simp only [smul_eq_mul, mul_pow, inv_pow, pow_succ']
  field_simp [hw0, hzw, Complex.I_ne_zero]

/-! ### Turán telescoping identity and witness polynomial -/

private def zExt {n : ℕ} (z : Fin n → ℂ) (j : ℕ) : ℂ :=
  if hj : j < n then z ⟨j, hj⟩ else 0

private lemma turan_rational_telescoping (a : ℕ → ℂ) (w z₀ : ℂ) (k : ℕ)
    (hw_ne : ∀ j < k, w - a j ≠ 0) (hz₀_ne : w - z₀ ≠ 0) :
    ∑ s ∈ range k,
        (∏ j ∈ Finset.Ico (s + 1) k, (z₀ - a j)) / (∏ j ∈ Finset.Ico s k, (w - a j)) =
      (1 - (∏ j ∈ range k, (z₀ - a j)) / (∏ j ∈ range k, (w - a j))) / (w - z₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hden_k : w - a k ≠ 0 := hw_ne k (Nat.lt_succ_self k)
    have hprod_k : ∏ j ∈ range k, (w - a j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hw_ne j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun s hs => by
        have hsk : s < k := Finset.mem_range.mp hs
        rw [Finset.prod_Ico_succ_top (by omega : s + 1 ≤ k), Finset.prod_Ico_succ_top hsk.le,
          mul_comm _ (z₀ - a k), mul_comm _ (w - a k), mul_div_mul_comm] :
        ∀ s ∈ range k, _ = ((z₀ - a k) / (w - a k)) * _),
      ← Finset.mul_sum, ih (fun j hj => hw_ne j (Nat.lt_succ_of_lt hj)), Finset.Ico_self,
      Finset.prod_empty, Nat.Ico_succ_singleton, Finset.prod_singleton, Finset.prod_range_succ,
      Finset.prod_range_succ]
    field_simp [hprod_k, hden_k, hz₀_ne]
    ring

private noncomputable def secondMainIntegrand {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (s : ℕ) (θ : ℝ) : ℂ :=
  (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
    ∏ j ∈ Finset.Ico s n, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - zExt z j))⁻¹

private noncomputable def secondMainCoeff {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ) (s : ℕ) : ℂ :=
  -(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), secondMainIntegrand m r z s θ

private noncomputable def secondMainWitnessPoly {n : ℕ} (m : ℕ) (r : ℝ) (z : Fin n → ℂ)
    (k : ℕ) : ℂ[X] :=
  ∑ s ∈ range k,
    C (secondMainCoeff m r z s) * X ^ (m + 1) *
      ∏ j ∈ Finset.Ico (s + 1) n, (X - C (zExt z j))

private lemma secondMainWitnessPoly_support {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) (k : ℕ) :
    ∀ ν ∈ (secondMainWitnessPoly m r z k).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  rw [show secondMainWitnessPoly m r z k = X ^ (m + 1) * ∑ s ∈ range k,
      C (secondMainCoeff m r z s) * ∏ j ∈ Finset.Ico (s + 1) n, (X - C (zExt z j)) by
    rw [secondMainWitnessPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine support_X_pow_mul_subset_Icc hn _ ?_
  nat_degree
  simp only [Nat.card_Ico]
  omega

private lemma continuous_secondMainIntegrand {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (s : ℕ) :
    Continuous (secondMainIntegrand m r z s) := by
  refine Continuous.inv₀ (Continuous.mul (by fun_prop)
    (continuous_finsetProd _ fun _ _ => by fun_prop)) fun θ => ?_
  have hw := norm_circle_mul hr θ
  refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp (hw.symm ▸ hr)))
    (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  have hjn : j < n := (Finset.mem_Ico.mp hj).2
  simpa only [zExt, hjn, ↓reduceDIte] using
    sub_ne_zero_of_norm_ne (hw.symm ▸ hsep ⟨j, hjn⟩)

private lemma prod_Ico_div_eq_finset_filter {n k : ℕ} (z : Fin n → ℂ) (w z₀ : ℂ) :
    ∏ j ∈ Finset.Ico k n, ((z₀ - zExt z j) / (w - zExt z j)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ((z₀ - z j) / (w - z j)) :=
  Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ _ _ h => Fin.mk.inj h)
    (fun j hj => ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, rfl⟩)
    (fun j hj => by simp [zExt, (Finset.mem_Ico.mp hj).2])

private lemma secondMainWitnessPoly_eval_sum_eq {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (k : ℕ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (z₀ : ℂ) :
    (secondMainWitnessPoly m r z k).eval z₀ = -(2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ s ∈ range k,
        (z₀ ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - zExt z j)) *
          secondMainIntegrand m r z s θ := by
  unfold secondMainWitnessPoly secondMainCoeff
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub]
  rw [intervalIntegral.integral_finsetSum (f := fun s θ =>
      (z₀ ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n, (z₀ - zExt z j)) *
        secondMainIntegrand m r z s θ) fun s _ =>
    (continuous_const.mul (continuous_secondMainIntegrand m hr z hsep s)).intervalIntegrable
      0 (2 * Real.pi), Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [intervalIntegral.integral_const_mul]
    ring

private lemma secondMainWitnessPoly_eval_large {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) {k : ℕ} (hk : k ≤ n) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖)
    (hS : ∀ j : Fin n, k ≤ j.val → ‖z j‖ < r) {i : Fin n} (hi : i.val < k) :
    (secondMainWitnessPoly m r z k).eval (z i) = 1 := by
  let w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  rw [secondMainWitnessPoly_eval_sum_eq m hr z k (fun j =>
      if hj : j.val < k then (hL j hj).ne else (hS j (Nat.le_of_not_lt hj)).ne') (z i),
    intervalIntegral.integral_congr (g := fun θ =>
      -((z i ^ (m + 1) / (w θ ^ m * (z i - w θ))) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), ((z i - z j) / (w θ - z j))))
      fun θ _ => by
        have hw_norm : ‖w θ‖ = r := norm_circle_mul hr θ
        have hw0 : w θ ≠ 0 := norm_pos_iff.mp (hw_norm.symm ▸ hr)
        have hzw_ne : z i - w θ ≠ 0 := sub_ne_zero_of_norm_ne (hw_norm.symm ▸ (hL i hi).ne')
        have hwz_ne : w θ - z i ≠ 0 := sub_ne_zero_of_norm_ne (hw_norm.symm ▸ (hL i hi).ne)
        dsimp only
        rw [← prod_Ico_div_eq_finset_filter, Finset.sum_congr rfl (fun s hs => by
            have hs_lt : s < k := Finset.mem_range.mp hs
            change (z i ^ (m + 1) * ∏ j ∈ Finset.Ico (s + 1) n, (z i - zExt z j)) *
              (w θ ^ m * ∏ j ∈ Finset.Ico s n, (w θ - zExt z j))⁻¹ = _
            rw [← Finset.prod_Ico_consecutive _ hs_lt hk,
              ← Finset.prod_Ico_consecutive _ hs_lt.le hk]
            ring : ∀ s ∈ range k, _ = (z i ^ (m + 1) / w θ ^ m) *
              ((∏ j ∈ Finset.Ico k n, (z i - zExt z j)) /
                (∏ j ∈ Finset.Ico k n, (w θ - zExt z j))) *
              ((∏ j ∈ Finset.Ico (s + 1) k, (z i - zExt z j)) /
                (∏ j ∈ Finset.Ico s k, (w θ - zExt z j)))),
          ← Finset.mul_sum, turan_rational_telescoping (zExt z) (w θ) (z i) k (fun j hj => by
            have hjn : j < n := hj.trans_le hk
            simpa only [zExt, hjn, ↓reduceDIte] using
              sub_ne_zero_of_norm_ne (hw_norm.symm ▸ (hL ⟨j, hjn⟩ hj).ne)) hwz_ne,
          Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [zExt, i.isLt]),
          zero_div, sub_zero, one_div, Finset.prod_div_distrib]
        field_simp [pow_ne_zero m hw0, hzw_ne, hwz_ne]
        ring,
    intervalIntegral.integral_neg, mul_neg, neg_mul, neg_neg]
  exact integral_turan_eval_eq_one m hr z (hL i hi) _ fun j hj => hS j (Finset.mem_filter.mp hj).2

private lemma secondMainWitnessPoly_eval_small {n : ℕ} (m : ℕ) (r : ℝ)
    (z : Fin n → ℂ) {k : ℕ} {j : Fin n} (hj : k ≤ j.val) :
    (secondMainWitnessPoly m r z k).eval (z j) = 0 := by
  unfold secondMainWitnessPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨Nat.le_trans (Finset.mem_range.mp hs) hj, j.isLt⟩)
    (by simp [zExt, j.isLt]), mul_zero]

private lemma prod_Ico_abs_sub_pos {n : ℕ} {r : ℝ} (z : Fin n → ℂ)
    (hsep : ∀ j : Fin n, r ≠ ‖z j‖) (s : ℕ) :
    0 < ∏ j ∈ Finset.Ico s n, |r - ‖zExt z j‖| :=
  Finset.prod_pos fun j hj => by
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    simpa only [zExt, hjn, ↓reduceDIte] using abs_pos.mpr (sub_ne_zero.mpr (hsep ⟨j, hjn⟩))

private lemma norm_secondMainCoeff_le {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℂ) (s : ℕ) (hsep : ∀ j : Fin n, r ≠ ‖z j‖) :
    ‖secondMainCoeff m r z s‖ ≤
      r ^ (-(m : ℤ)) * (∏ j ∈ Finset.Ico s n, |r - ‖zExt z j‖|)⁻¹ := by
  have hdenom_pos := prod_Ico_abs_sub_pos z hsep s
  rw [secondMainCoeff, norm_mul, norm_neg, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := r ^ (-(m : ℤ)) * (∏ j ∈ Finset.Ico s n, |r - ‖zExt z j‖|)⁻¹) fun θ _ => by
    have hw := norm_circle_mul hr θ
    rw [secondMainIntegrand, norm_inv]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv, norm_mul, norm_pow,
      Complex.norm_prod, hw]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun j _ => by simpa only [hw] using
        abs_norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (zExt z j))
      (pow_nonneg hr.le m)) (by positivity)).trans_eq ?_
  rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_left_comm (2 * Real.pi)⁻¹,
    inv_mul_cancel₀ (by positivity), mul_one]

private lemma prod_range_abs_sub_le_pow {n s k : ℕ} (hk : k ≤ n) (hsk : s < k) {r δ : ℝ}
    (z : Fin n → ℂ) (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    (∏ j ∈ range s, |r - ‖zExt z j‖|) ≤ δ ^ s := by
  refine (Finset.prod_le_prod₀ (g := fun _ => δ) (fun _ _ => abs_nonneg _) fun j hj => ?_).trans_eq
    (by simp only [Finset.prod_const, Finset.card_range])
  have hjk : j < k := (Finset.mem_range.mp hj).trans hsk
  have hjn : j < n := hjk.trans_le hk
  have ⟨hlt, hle⟩ := hL ⟨j, hjn⟩ hjk
  simpa only [zExt, hjn, ↓reduceDIte, abs_of_neg (sub_neg.mpr hlt), neg_sub] using hle

private lemma geom_sum_quarter_half_le (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ 1 := by
  have hgeom : ∀ s ∈ range k, δ ^ s / (2 : ℝ) ^ (s + 2) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s :=
    fun s _ => by
      have hpow : δ ^ s ≤ 1 := pow_le_one₀ hδ hδ1
      rw [pow_add, one_div_pow]
      exact (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hgeom).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k]
  linarith [show (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1)) =
    (1 / 2 : ℝ) * (1 - (1 / 2) ^ k) by ring, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

private lemma sum_norm_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ 1) :
    ((∏ j ∈ s, (X - C (f j))).sum fun _ a => ‖a‖) ≤ (2 : ℝ) ^ s.card := by
  refine (Finset.le_prod_of_submultiplicative_of_nonneg (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
    (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by rw [← C_1, Polynomial.sum_C_index norm_zero, norm_one])
    (sum_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le) _ _).trans <|
    (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun j hj =>
      (sum_sub_le_of_subadditive norm_zero norm_neg norm_add_le X _).trans <| by
        rw [← mul_one X, sum_X_mul_eq norm_zero, ← C_1,
          Polynomial.sum_C_index norm_zero, Polynomial.sum_C_index norm_zero, norm_one]
        linarith [hf j hj]).trans_eq (by simp only [Finset.prod_const])

private lemma sum_norm_secondMainWitnessPoly_le {n : ℕ} (m : ℕ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Fin n → ℂ) (hz_le : ∀ j : Fin n, ‖z j‖ ≤ 1)
    (hsep : ∀ j : Fin n, r ≠ ‖z j‖)
    (hcheb : 2 * (δ / 4) ^ n ≤ ∏ j : Fin n, |r - ‖z j‖|) {k : ℕ} (hk : k ≤ n)
    (hL : ∀ i : Fin n, i.val < k → r < ‖z i‖ ∧ ‖z i‖ - r ≤ δ) :
    ((secondMainWitnessPoly m r z k).sum fun _ a => ‖a‖) ≤ r ^ (-(m : ℤ)) * (8 / δ) ^ n := by
  have hP0_eq : ∏ j ∈ Finset.Ico 0 n, |r - ‖zExt z j‖| = ∏ j : Fin n, |r - ‖z j‖| := by
    rw [Nat.Ico_zero_eq_range, Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [zExt, j.isLt]
  refine (le_sum_of_subadditive (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
    (by simp [Polynomial.sum_zero_index])
    (sum_add_le_of_subadditive norm_zero norm_add_le) _ _).trans <|
    (Finset.sum_le_sum (g := fun s => r ^ (-(m : ℤ)) * (8 / δ) ^ n * (δ ^ s / (2 : ℝ) ^ (s + 2)))
      fun s hs => ?_).trans ?_
  · have hsk : s < k := Finset.mem_range.mp hs
    have hPs_pos := prod_Ico_abs_sub_pos z hsep s
    have hPs_inv : (∏ j ∈ Finset.Ico s n, |r - ‖zExt z j‖|)⁻¹ ≤ δ ^ s / (2 * (δ / 4) ^ n) := by
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hPs_pos]
      refine ((hcheb.trans_eq hP0_eq.symm).trans ?_).trans_eq (mul_comm _ _)
      rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le s) (hsk.trans_le hk).le,
        Nat.Ico_zero_eq_range]
      exact mul_le_mul_of_nonneg_right (prod_range_abs_sub_le_pow hk hsk z hL) hPs_pos.le
    refine ((sum_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le _ _).trans <|
      mul_le_mul
      ((show (C (secondMainCoeff m r z s) * X ^ (m + 1)).sum (fun _ a => ‖a‖) =
          ‖secondMainCoeff m r z s‖ by
        rw [Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.sum_monomial_index _ _ norm_zero]).trans_le
        ((norm_secondMainCoeff_le m hr z s hsep).trans
          (mul_le_mul_of_nonneg_left hPs_inv (by positivity))))
      ((sum_norm_prod_X_sub_C_le _ _ fun j hj => by
        have hjn : j < n := (Finset.mem_Ico.mp hj).2
        simpa only [zExt, hjn, ↓reduceDIte] using hz_le ⟨j, hjn⟩).trans_eq
        (congrArg ((2 : ℝ) ^ ·) (Nat.card_Ico (s + 1) n)))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_sub₀ _ (by norm_num) (by omega), pow_add (2 : ℝ) s 2, pow_succ (2 : ℝ) s, div_pow,
      div_pow, show (8 : ℝ) ^ n = (2 : ℝ) ^ n * (4 : ℝ) ^ n from
        ((mul_pow (2 : ℝ) 4 n).symm.trans (by norm_num)).symm]
    field_simp
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (geom_sum_quarter_half_le k hδ.le hδ1)
      (by positivity)).trans_eq (mul_one _)

private lemma turan_secondMain_const_le {n m : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : (if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)) ≤ r) :
    r ^ (-(m : ℤ)) *
      (8 / (1 - if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n))) ^ n ≤
      (8 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_add]
    rw [show (8 : ℝ) / (1 - 1 / (n + 1 : ℝ)) = 8 * (1 + 1 / n) by
        field_simp [hn0, show (n : ℝ) + 1 ≠ 0 by positivity]
        ring, mul_pow]
    exact (mul_le_mul_of_nonneg_left ((show (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 by
        simpa [one_div] using Real.one_add_inv_pow_le_exp (n := n)).trans
      (le_self_pow₀ (Real.one_le_exp (by norm_num)) (by omega : n ≠ 0))) (by positivity)).trans_eq
      (by rw [← mul_pow, mul_div_cancel_right₀ _ hn0])
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [hm, ↓reduceIte] at hr ⊢
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    rw [show (8 : ℝ) / (1 - (m : ℝ) / (m + n)) = 8 * (m + n : ℝ) / n by
      field_simp [hn0, show (m + n : ℝ) ≠ 0 by positivity]
      ring, zpow_neg, zpow_natCast, ← inv_pow]
    refine (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) ((inv_anti₀ (by positivity) hr).trans_eq
        (by field_simp : ((m : ℝ) / (m + n))⁻¹ = 1 + (n : ℝ) / m)) m).trans
        ((Real.one_add_div_pow_le_exp (m := m) (x := (n : ℝ)) (by linarith)).trans_eq
          (show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_natCast_mul, mul_one])))
      (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring

private lemma antitone_filter_gt_lt {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ} {i : Fin n}
    (hi : i.val < (Finset.univ.filter (fun j : Fin n => r < f j)).card) : r < f i := by
  by_contra! hle
  have := (Finset.card_le_card (s := Finset.univ.filter (fun j : Fin n => r < f j))
    (t := Finset.Iio i) fun j hj => Finset.mem_Iio.mpr <| by
      by_contra! hij
      exact (not_le_of_gt (hle.trans_lt (Finset.mem_filter.mp hj).2)) (hf hij)).trans_eq
    (Fin.card_Iio i)
  omega

private lemma antitone_filter_gt_ge {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {r : ℝ}
    (hsep : ∀ j : Fin n, r ≠ f j) {j : Fin n}
    (hj : (Finset.univ.filter (fun j : Fin n => r < f j)).card ≤ j.val) : f j < r := by
  refine lt_of_le_of_ne ?_ (hsep j).symm
  by_contra! hgt
  have := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card
    (s := Finset.Iic j) (t := Finset.univ.filter (fun x : Fin n => r < f x)) fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.trans_le (hf (Finset.mem_Iic.mp hx))⟩)
  omega

private lemma secondMainTheorem_norm_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz_anti : Antitone (fun j => ‖z j‖)) (hz0 : ‖z ⟨0, hn⟩‖ = 1) :
    (n / (8 * Real.exp 1 * (m + n : ℝ))) ^ n *
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n => ‖∑ j ∈ Finset.Iic k, b j‖) ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz0' : ‖z 0‖ = 1 := hz0
  let a : ℝ := if m = 0 then (1 : ℝ) / (n + 1) else (m : ℝ) / (m + n)
  have ha_pos : 0 < a := by by_cases hm : m = 0 <;> simp only [a, hm, ↓reduceIte] <;> positivity
  have ha_lt : a < 1 := by
    by_cases hm : m = 0 <;> simp only [a, hm, ↓reduceIte] <;>
      exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨r, hr_mem, hcheb⟩ := exists_mem_Icc_prod_abs_sub_ge hn ha_lt.le (fun j => ‖z j‖)
  have hr_pos : 0 < r := ha_pos.trans_le hr_mem.1
  have hsep : ∀ j : Fin n, r ≠ ‖z j‖ := fun j h0 => by
    linarith [hcheb, Finset.prod_eq_zero (Finset.mem_univ j)
      (f := fun i : Fin n => |r - ‖z i‖|) (by simp [h0]),
      show 0 < 2 * ((1 - a) / 4) ^ n by positivity]
  let k : ℕ := (Finset.univ.filter (fun j : Fin n => r < ‖z j‖)).card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (hz0.symm ▸ hr_mem.2) (hsep 0)⟩⟩
  have hk_le : k ≤ n := by
    simpa [k] using (Finset.univ.filter (fun j : Fin n => r < ‖z j‖)).card_le_univ
  let k₀ : Fin n := ⟨k - 1, by omega⟩
  have hsum_eval : ∑ j : Fin n, b j * (secondMainWitnessPoly m r z k).eval (z j) =
      ∑ j ∈ Finset.Iic k₀, b j := by
    rw [← Finset.univ_inter (Finset.Iic k₀), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < k
    · simp only [Finset.mem_Iic, Fin.le_def, k₀, show j.val ≤ k - 1 by omega, ↓reduceIte,
        secondMainWitnessPoly_eval_large m hr_pos z hk_le (fun _ => antitone_filter_gt_lt hz_anti)
          (fun _ => antitone_filter_gt_ge hz_anti hsep) hj, mul_one]
    · simp [Finset.mem_Iic, Fin.le_def, k₀, show ¬ j.val ≤ k - 1 by omega,
        secondMainWitnessPoly_eval_small m r z (by omega : k ≤ j.val)]
  refine (mul_le_mul_of_nonneg_left
    (((Finset.inf'_le (fun t : Fin n => ‖∑ j ∈ Finset.Iic t, b j‖) (Finset.mem_univ k₀)).trans <|
      hsum_eval ▸ norm_sum_eval_le_sum_norm_mul_sup hn m b z _
        (secondMainWitnessPoly_support hn m r z k)).trans (mul_le_mul_of_nonneg_right
      ((sum_norm_secondMainWitnessPoly_le m hr_pos (sub_pos.mpr ha_lt) (by linarith) z
        (fun j => hz0' ▸ hz_anti (Fin.zero_le j)) hsep hcheb hk_le
        (fun i hi => ⟨antitone_filter_gt_lt hz_anti hi,
          by linarith [hz_anti (Fin.zero_le i), hz0', hr_mem.1]⟩)).trans
        (turan_secondMain_const_le hn hr_mem.1))
      ((norm_nonneg _).trans (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))))) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, show (n : ℝ) / (8 * Real.exp 1 * (m + n : ℝ)) *
    (8 * Real.exp 1 * (m + n : ℝ) / n) = 1 by field_simp, one_pow, one_mul]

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
  let z' : Fin n → ℂ := fun j => z j / (R : ℂ)
  refine (secondMainTheorem_norm_one hn m b z' (fun i j hij => by
      simp only [z', norm_div, Complex.norm_real]
      exact div_le_div_of_nonneg_right (hz_anti hij) (norm_nonneg _))
    (by simp [z', R, Complex.norm_real, hz0.ne'])).trans_eq <|
    Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => by
      simp_rw [show ∀ j : Fin n, b j * z' j ^ ν = (R : ℂ) ^ (-(ν : ℤ)) * (b j * z j ^ ν) from
        fun j => by
          simp only [z', div_pow, zpow_neg, zpow_natCast]
          ring,
        ← Finset.mul_sum, norm_mul, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ R from hz0.le)]
      rfl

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
        (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
  (secondMainTheorem_of_antitone_pos hn m b z hz_anti (by positivity)).trans <|
    Finset.sup'_le _ _ fun _ hν =>
      (mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one_of_nonpos₀ hz0 (by omega))).trans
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
  have hn : 1 ≤ n := (Nat.zero_le _).trans_lt j₀.isLt
  have : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun j => ‖z j‖)
  refine (le_mul_of_one_le_right (by positivity) (Finset.le_inf' _ _ fun k _ => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact_mod_cast Finset.card_pos.mpr
        ⟨(⟨0, hn⟩ : Fin n), Finset.mem_Iic.mpr (Nat.zero_le k.val)⟩)).trans <|
    (secondMainTheorem hn m (fun _ => (1 : ℂ)) (fun j => z (σ j))
      (Tuple.antitone_sortDesc (fun j => ‖z j‖))
      (hj₀.trans (by
        simpa [σ] using Tuple.antitone_sortDesc (fun j => ‖z j‖)
          (Fin.zero_le (σ.symm j₀))))).trans_eq <|
    Finset.sup'_congr ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ rfl fun ν _ => by
      simp only [one_mul, Equiv.sum_comp σ (fun j => z j ^ ν)]

end Cslib.NumberTheory.TuranPowerSum
