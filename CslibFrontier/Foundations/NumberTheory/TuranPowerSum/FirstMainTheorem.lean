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
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán's First Main Power-Sum Bounds

Foundational power-sum lower bounds after Turán and Montgomery ([Turan1984];
[Montgomery1994]); downstream analytic number theory consumers and
`CslibFrontierResults/` registration (pending primary-source verification) are tracked in #17938.

## Main results

* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_comb`: combinatorial power-sum bound
  `‖∑ j, b j‖ ≤ (∑ k ∈ range n, (m + k).choose k * 2 ^ k)` times the max of
  `‖∑ j, b j * z j ^ ν‖` over `ν ∈ [m+1, m+n]`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem`: analytic `2 * Real.exp 1` bound
  `(n / (2 * Real.exp 1 * (m + n))) ^ n * ‖∑ j, b j‖ ≤ max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_m_zero`: `m = 0` specialization with factor
  `2 ^ n - 1`.
* `Cslib.NumberTheory.TuranPowerSum.firstMainTheorem_of_min_pos`: scaling version when `0 < r`
  and `r ≤ ‖z j‖` for all `j`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/

public section

namespace Cslib.NumberTheory.TuranPowerSum

open scoped BigOperators Polynomial
open Finset Polynomial
open Cslib.ForMathlib.Polynomial (sum_C_mul_le_of_submultiplicative sum_X_mul_eq
  sum_add_le_of_subadditive sum_mul_le_of_submultiplicative sum_sub_le_of_subadditive)

private noncomputable def firstMainWitnessPoly (w : ℕ → ℂ) (n m : ℕ) : ℂ[X] :=
  X ^ (m + 1) * ∑ k ∈ range n,
    C (w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)) *
      ∏ j ∈ range k, (1 - C (w j) * X)

private lemma firstMainWitnessPoly_support {w : ℕ → ℂ} {n m : ℕ} (hn : 1 ≤ n) :
    ∀ ν ∈ (firstMainWitnessPoly w n m).support, ν ∈ Finset.Icc (m + 1) (m + n) := by
  unfold firstMainWitnessPoly
  refine support_X_pow_mul_subset_Icc hn _ ?_
  nat_degree

private lemma firstMainWitnessPoly_eval {n m : ℕ} (z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (j : Fin n) :
    (firstMainWitnessPoly (fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0) n m).eval (z j) = 1 := by
  let w : ℕ → ℂ := fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0
  have hid := congrArg (Polynomial.eval (z j)) (prod_one_sub_mul_truncInvProd w n m)
  have hvanish : (∏ k ∈ range n, (1 - C (w k) * X)).eval (z j) = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) ?_
    simp [w, j.isLt, inv_mul_cancel₀ (hz j)]
  rw [Polynomial.eval_mul, hvanish, zero_mul, Polynomial.eval_sub, Polynomial.eval_one] at hid
  change 0 = 1 - (firstMainWitnessPoly w n m).eval (z j) at hid
  exact (sub_eq_zero.mp hid.symm).symm

private lemma sum_norm_firstMainWitnessPoly_le {w : ℕ → ℂ} {n m : ℕ}
    (hw : ∀ k < n, ‖w k‖ ≤ 1) :
    ((firstMainWitnessPoly w n m).sum fun _ a => ‖a‖) ≤
      ∑ k ∈ range n, ((m + k).choose k : ℝ) * (2 : ℝ) ^ k := by
  unfold firstMainWitnessPoly
  refine (sum_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le _ _).trans ?_
  rw [X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ norm_zero, norm_one, one_mul]
  refine (le_sum_of_subadditive (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
    (by simp [Polynomial.sum_zero_index])
    (sum_add_le_of_subadditive norm_zero norm_add_le) _ _).trans
    (Finset.sum_le_sum fun k hk => ?_)
  refine (sum_C_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le _ _).trans ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hhsymm : ‖w k * MvPolynomial.aeval (fun i : Fin (k + 1) => w i)
      (MvPolynomial.hsymm (Fin (k + 1)) ℂ m)‖ ≤ ((m + k).choose k : ℝ) := by
    have hle := norm_aeval_hsymm_fin_le w (k + 1) m fun i hi => hw i (by omega)
    rw [show k + 1 + m - 1 = m + k by omega, Nat.choose_symm_add] at hle
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (hw k hkn) hle (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hprod : ((∏ j ∈ range k, (1 - C (w j) * X)).sum fun _ a => ‖a‖) ≤ (2 : ℝ) ^ k := by
    refine (Finset.le_prod_of_submultiplicative_of_nonneg
      (fun p : ℂ[X] => p.sum fun _ a => ‖a‖)
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by rw [← C_1, Polynomial.sum_C_index norm_zero, norm_one])
      (sum_mul_le_of_submultiplicative norm_zero norm_add_le norm_mul_le) _ _).trans ?_
    refine (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun j hj => ?_).trans_eq (by simp)
    exact (sum_sub_le_of_subadditive norm_zero norm_neg norm_add_le 1 (C (w j) * X)).trans <| by
      rw [← C_1, Polynomial.sum_C_index norm_zero, norm_one, mul_comm, sum_X_mul_eq norm_zero,
        Polynomial.sum_C_index norm_zero]
      linarith [hw j ((Finset.mem_range.mp hj).trans hkn)]
  exact mul_le_mul hhsymm hprod (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-- Foundational combinatorial step toward Turán's first main power-sum inequality (after
[Turan1984] and [Montgomery1994]; not a registered cited-endpoint entry, tracked in #17938):
if `1 ≤ n` and `1 ≤ ‖z j‖` for all `j : Fin n`, then for every `m : ℕ` and `b : Fin n → ℂ`,
`‖∑ j, b j‖` is at most `(∑ k ∈ range n, (m + k).choose k * 2 ^ k)` times
`max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`. The literature cites this combinatorial factor as
sharp; sharpness is not formalized here. -/
theorem firstMainTheorem_comb {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ‖∑ j, b j‖ ≤
      (∑ k ∈ range n, ((m + k).choose k : ℝ) * (2 : ℝ) ^ k) *
        (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  let w : ℕ → ℂ := fun k => if h : k < n then (z ⟨k, h⟩)⁻¹ else 0
  have hzne : ∀ j : Fin n, z j ≠ 0 := fun j h0 => by
    have h1 := hz j
    rw [h0, norm_zero] at h1
    linarith
  have hw : ∀ k < n, ‖w k‖ ≤ 1 := fun k hk => by
    simp only [w, hk, ↓reduceDIte, norm_inv]
    exact inv_le_one_of_one_le₀ (hz ⟨k, hk⟩)
  have heval : ∑ j : Fin n, b j =
      ∑ j : Fin n, b j * (firstMainWitnessPoly w n m).eval (z j) :=
    Finset.sum_congr rfl fun j _ => by rw [firstMainWitnessPoly_eval z hzne j, mul_one]
  rw [heval]
  refine (norm_sum_eval_le_sum_norm_mul_sup hn m b z _
    (firstMainWitnessPoly_support hn)).trans ?_
  refine mul_le_mul_of_nonneg_right (sum_norm_firstMainWitnessPoly_le hw) ?_
  exact le_trans (norm_nonneg _) (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- Foundational `2 * Real.exp 1` step for Turán's first main power-sum inequality (after
[Turan1984] and [Montgomery1994]; not a registered cited-endpoint entry, tracked in #17938):
if `1 ≤ n` and `1 ≤ ‖z j‖` for all `j : Fin n`, then for every `m : ℕ` and `b : Fin n → ℂ`,
`(n / (2 * Real.exp 1 * (m + n))) ^ n * ‖∑ j, b j‖ ≤ max_{ν ∈ [m+1, m+n]} ‖∑ j, b j * z j ^ ν‖`. -/
theorem firstMainTheorem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n * ‖∑ j, b j‖ ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hcomb := firstMainTheorem_comb hn m b z hz
  have hconst := turan_firstMain_const_le m n hn
  have hsup_nn : 0 ≤ (Finset.Icc (m + 1) (m + n)).sup'
      ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun ν => ‖∑ j, b j * z j ^ ν‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hcomb' : ‖∑ j, b j‖ ≤ (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n *
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => ‖∑ j, b j * z j ^ ν‖) :=
    hcomb.trans (mul_le_mul_of_nonneg_right hconst hsup_nn)
  have hpos : 0 < (2 * Real.exp 1 * (m + n : ℝ) / n) ^ n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn_pos : (0 : ℝ) < m + n := by positivity
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hinv : (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n =
      ((2 * Real.exp 1 * (m + n : ℝ) / n) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv, inv_mul_le_iff₀ hpos]
  exact hcomb'

/-- Specialization of `firstMainTheorem_comb` at `m = 0`:
`‖∑ j, b j‖ ≤ (2 ^ n - 1) * max_{ν ∈ [1, n]} ‖∑ j, b j * z j ^ ν‖` (sharpness of the constant
in the literature is not formalized here). -/
theorem firstMainTheorem_m_zero {n : ℕ} (hn : 1 ≤ n) (b z : Fin n → ℂ)
    (hz : ∀ j : Fin n, 1 ≤ ‖z j‖) :
    ‖∑ j, b j‖ ≤
      ((2 : ℝ) ^ n - 1) *
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun ν => ‖∑ j, b j * z j ^ ν‖) := by
  have hcomb := firstMainTheorem_comb hn 0 b z hz
  have hsum2 : (∑ k ∈ range n, ((0 + k).choose k : ℝ) * (2 : ℝ) ^ k) = (2 : ℝ) ^ n - 1 := by
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    norm_num
  rw [← hsum2]
  simpa only [zero_add] using hcomb

/-- Scaled version of `firstMainTheorem` for `0 < r` and `∀ j, r ≤ ‖z j‖`. -/
theorem firstMainTheorem_of_min_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (b z : Fin n → ℂ) (hz : ∀ j : Fin n, r ≤ ‖z j‖) :
    (n / (2 * Real.exp 1 * (m + n : ℝ))) ^ n * ‖∑ j, b j‖ ≤
      (Finset.Icc (m + 1) (m + n)).sup' ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun ν => r ^ (-(ν : ℤ)) * ‖∑ j, b j * z j ^ ν‖) := by
  let z' : Fin n → ℂ := fun j => z j / (r : ℂ)
  have hz' : ∀ j : Fin n, 1 ≤ ‖z' j‖ := fun j => by
    simp only [z', norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (one_le_div hr).mpr (hz j)
  have hmain := firstMainTheorem hn m b z' hz'
  refine hmain.trans_eq ?_
  congr 1
  ext ν
  have hid : ∑ j : Fin n, b j * z' j ^ ν = ((r : ℂ) ^ (-(ν : ℤ))) * ∑ j : Fin n, b j * z j ^ ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z', div_pow, zpow_neg, zpow_natCast]
    ring
  rw [hid, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]

end Cslib.NumberTheory.TuranPowerSum
