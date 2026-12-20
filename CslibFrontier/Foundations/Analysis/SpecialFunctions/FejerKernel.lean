/-
Copyright (c) 2026 Davide Paglieri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Normalized Fejér Kernel and Chebyshev Cosine Realization

This module provides the normalized real Fejér kernel of order `r` (`Polynomial.fejerKernel`),
`fejerKernel r t = (1 / r) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - m / r) * cos (m * t))`, together with
its core analytical properties (`fejerKernel r 0 = 1`, evenness, nonnegativity, upper bound `≤ 1`,
and `2 / (r ^ 2 * (1 - cos t))` tail decay) and its degree-`(r - 1)` Chebyshev cosine realization
(`Polynomial.fejerCosPoly`).

## Main definitions

* `Polynomial.fejerKernel`: normalized Fejér kernel of order `r` (with interface expansion
  `Polynomial.fejerKernel_eq`).
* `Polynomial.fejerCosPoly`: degree-`(r - 1)` Chebyshev polynomial satisfying
  `(fejerCosPoly r θ₀).eval (cos θ) = (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2`.

## Main results

* `Polynomial.mul_fejerKernel_eq`: unnormalized cosine expansion `r * fejerKernel r t` for
  `1 ≤ r`.
* `Polynomial.fejerKernel_zero`, `Polynomial.fejerKernel_neg`, `Polynomial.fejerKernel_nonneg`,
  `Polynomial.fejerKernel_le_one`, `Polynomial.fejerKernel_le_div`: normalization, symmetry,
  range bounds, and pointwise tail decay.
* `Polynomial.eval_fejerCosPoly_cos`, `Polynomial.natDegree_fejerCosPoly_le`: Chebyshev evaluation
  identity and degree bound for `fejerCosPoly`.
-/

public section

open scoped BigOperators
open Finset Real

namespace Polynomial

/-- Normalized Fejér kernel of order `r` (for `r ≥ 1`):
`fejerKernel r t = (1 / r) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - m / r) * cos (m * t))`. -/
noncomputable def fejerKernel (r : ℕ) (t : ℝ) : ℝ :=
  (1 / (r : ℝ)) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t))

/-- Cosine-series expansion of `fejerKernel`. -/
theorem fejerKernel_eq (r : ℕ) (t : ℝ) :
    fejerKernel r t =
      (1 / (r : ℝ)) *
        (1 + 2 * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t)) := by
  rfl

/-- Unnormalized cosine-series expansion `r * fejerKernel r t` for `r ≥ 1`. -/
theorem mul_fejerKernel_eq {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    (r : ℝ) * fejerKernel r t =
      1 + 2 * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t) := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fejerKernel, one_div, ← mul_assoc, mul_inv_cancel₀ hrne, one_mul]

private noncomputable def dirichletSum (k : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Ico 1 (k + 1), Real.cos ((m : ℝ) * t)

private theorem dirichletSum_mul_one_sub_cos (k : ℕ) (t : ℝ) :
    dirichletSum k t * (1 - Real.cos t) =
      Real.cos ((k : ℝ) * t) - Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
  induction k with
  | zero =>
    simp only [dirichletSum, Ico_self, sum_empty, mul_zero, add_zero, one_mul, Nat.cast_zero,
      zero_mul, Real.cos_zero, zero_add, Nat.cast_one]
  | succ m ih =>
    have hstep : dirichletSum (m + 1) t =
        dirichletSum m t + 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) := by
      simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      ring
    have h1 := Real.cos_add (((m + 1 : ℕ) : ℝ) * t) t
    have h2 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * t) t
    rw [show ((m + 1 : ℕ) : ℝ) * t + t = ((m + 2 : ℕ) : ℝ) * t by push_cast; ring] at h1
    rw [show ((m + 1 : ℕ) : ℝ) * t - t = (m : ℝ) * t by push_cast; ring] at h2
    rw [hstep, add_mul, ih]
    linarith

private theorem sum_dirichletSum_eq (r : ℕ) (t : ℝ) :
    ∑ k ∈ range r, dirichletSum k t =
      (r : ℝ) + 2 * ∑ m ∈ Ico 1 r, ((r : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t) := by
  induction r with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, Ico_eq_empty (by omega : ¬(1 < 0)),
      mul_zero, add_zero]
  | succ k ih =>
    rw [sum_range_succ, ih]
    cases k with
    | zero =>
      simp only [dirichletSum, Nat.cast_zero, Nat.cast_one, Ico_self,
        Ico_eq_empty (by omega : ¬(1 < 0)), sum_empty, mul_zero, add_zero, zero_add]
    | succ s =>
      simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
      push_cast
      sum_ring

private theorem sq_mul_fejerKernel_eq {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    (r : ℝ) ^ 2 * fejerKernel r t = ∑ k ∈ range r, dirichletSum k t := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_dirichletSum_eq, sq, mul_assoc, mul_fejerKernel_eq hr, mul_add, mul_one,
    ← mul_assoc, mul_comm (r : ℝ) 2, mul_assoc, mul_sum]
  congr 2
  exact sum_congr rfl fun m _ => by field_simp [hrne]

end Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- Closed-form trigonometric identity for the normalized Fejér kernel:
`Polynomial.fejerKernel r t * (1 - cos t) = (1 - cos (r * t)) / r ^ 2` for `1 ≤ r`. -/
theorem fejerKernel_mul_one_sub_cos {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    _root_.Polynomial.fejerKernel r t * (1 - Real.cos t) =
      (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htele : (∑ k ∈ range r, _root_.Polynomial.dirichletSum k t) * (1 - Real.cos t) =
      1 - Real.cos ((r : ℝ) * t) := by
    rw [sum_mul, sum_congr rfl fun k _ => _root_.Polynomial.dirichletSum_mul_one_sub_cos k t,
      sum_range_sub' (fun k => Real.cos ((k : ℝ) * t)) r]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  rw [eq_div_iff (pow_ne_zero 2 hrne)]
  calc _root_.Polynomial.fejerKernel r t * (1 - Real.cos t) * (r : ℝ) ^ 2
      = ((r : ℝ) ^ 2 * _root_.Polynomial.fejerKernel r t) * (1 - Real.cos t) := by ring
    _ = 1 - Real.cos ((r : ℝ) * t) := by rw [_root_.Polynomial.sq_mul_fejerKernel_eq hr, htele]

end Cslib.ForMathlib.Polynomial

namespace Polynomial

/-- At `t = 0`, the normalized Fejér kernel equals `1` for every `r ≥ 1`. -/
theorem fejerKernel_zero {r : ℕ} (hr : 1 ≤ r) : fejerKernel r 0 = 1 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∀ n : ℕ, ∑ k ∈ range n, dirichletSum k 0 = (n : ℝ) ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast
      sum_ring [dirichletSum, mul_zero, Real.cos_zero, Nat.card_Ico, Nat.add_sub_cancel]
  exact mul_left_cancel₀ (pow_ne_zero 2 hrne) (by rw [sq_mul_fejerKernel_eq hr 0, hsum r, mul_one])

/-- Symmetry of the Fejér kernel: `fejerKernel r (-t) = fejerKernel r t`. -/
theorem fejerKernel_neg (r : ℕ) (t : ℝ) : fejerKernel r (-t) = fejerKernel r t := by
  simp only [fejerKernel, mul_neg, Real.cos_neg]

/-- Nonnegativity of the Fejér kernel: `0 ≤ fejerKernel r t` for all `r ≥ 1` and `t : ℝ`. -/
theorem fejerKernel_nonneg {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 0 ≤ fejerKernel r t := by
  by_cases hcos : Real.cos t = 1
  · have hfeq : fejerKernel r t = fejerKernel r 0 := by
      simp only [fejerKernel, mul_zero, Real.cos_zero]
      refine congrArg (fun S => (1 / (r : ℝ)) * (1 + 2 * S)) (sum_congr rfl fun m _ => ?_)
      have hcm : Real.cos ((m : ℝ) * t) = 1 := by
        simpa only [Int.cast_natCast, hcos, Chebyshev.T_eval_one] using
          (Chebyshev.T_real_cos t (m : ℤ)).symm
      rw [hcm]
    rw [hfeq, fejerKernel_zero hr]
    norm_num
  · have hpos : 0 < 1 - Real.cos t := by linarith [lt_of_le_of_ne (Real.cos_le_one t) hcos]
    have hrhs : 0 ≤ (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one ((r : ℝ) * t)]) (sq_nonneg _)
    nlinarith only [Cslib.ForMathlib.Polynomial.fejerKernel_mul_one_sub_cos hr t, hpos, hrhs]

/-- Upper bound `fejerKernel r t ≤ 1` for all `r ≥ 1` and `t : ℝ`. -/
theorem fejerKernel_le_one {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : fejerKernel r t ≤ 1 := by
  rw [← fejerKernel_zero hr]
  simp only [fejerKernel, mul_zero, Real.cos_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun m hm => ?_) (by norm_num))) (by positivity)
  have hcoeff : 0 ≤ 1 - (m : ℝ) / (r : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    exact Nat.cast_le.mpr (le_of_lt (mem_Ico.mp hm).right)
  exact mul_le_of_le_one_right hcoeff (Real.cos_le_one _)

/-- Pointwise decay of the Fejér kernel: `fejerKernel r t ≤ 2 / (r ^ 2 * (1 - cos t))`
whenever `1 ≤ r` and `0 < 1 - cos t`. -/
theorem fejerKernel_le_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < 1 - Real.cos t) :
    fejerKernel r t ≤ 2 / ((r : ℝ) ^ 2 * (1 - Real.cos t)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hrpos) ht),
    show fejerKernel r t * ((r : ℝ) ^ 2 * (1 - Real.cos t)) =
      (fejerKernel r t * (1 - Real.cos t)) * (r : ℝ) ^ 2 by ring,
    Cslib.ForMathlib.Polynomial.fejerKernel_mul_one_sub_cos hr t,
    div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hrpos))]
  linarith [Real.neg_one_le_cos ((r : ℝ) * t)]

/-- Even Fejér-cosine polynomial `A_{r, θ₀}(x)` satisfying
`A_{r, θ₀}(cos θ) = (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2`. -/
noncomputable def fejerCosPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (1 / (r : ℝ)) * (1 + C 2 * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * θ₀)) * Chebyshev.T ℝ (m : ℤ))

/-- Evaluation of `fejerCosPoly r θ₀` at `cos θ`. -/
theorem eval_fejerCosPoly_cos (r : ℕ) (θ₀ θ : ℝ) :
    (fejerCosPoly r θ₀).eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2 := by
  simp only [fejerCosPoly, fejerKernel, eval_mul, eval_add, eval_one, eval_C]
  rw [← coe_evalRingHom, map_sum]
  sum_ring [coe_evalRingHom, eval_mul, eval_C, Chebyshev.T_real_cos, Int.cast_natCast,
    mul_sub, mul_add, Real.cos_sub, Real.cos_add]

/-- Degree bound for `fejerCosPoly r θ₀`: `natDegree ≤ r - 1`. -/
theorem natDegree_fejerCosPoly_le (r : ℕ) (θ₀ : ℝ) :
    (fejerCosPoly r θ₀).natDegree ≤ r - 1 := by
  unfold fejerCosPoly
  nat_degree
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have := (mem_Ico.mp ‹_›).right
  omega

end Polynomial
