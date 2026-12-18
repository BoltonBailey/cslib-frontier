/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Finite sums with coefficients in `ZMod 2`

A coefficient in `𝔽₂ = ZMod 2` is `0` or `1`, so a finite linear combination over `𝔽₂` is the sum
of the vectors whose coefficient is nonzero, and a finite sum in `𝔽₂` is the parity of the number
of its nonzero terms. In particular the dot product with a binary vector `a` is the sum of the
entries on the support of `a`.

## Main results

* `Cslib.ForMathlib.sum_zmodTwo_smul_eq_sum_filter`: `∑ i ∈ s, a i • f i` is the sum of `f` over
  the `i ∈ s` with `a i ≠ 0`.
* `Cslib.ForMathlib.sum_zmodTwo_eq_card_filter`: `∑ i ∈ s, a i` is the number of `i ∈ s` with
  `a i ≠ 0`, cast to `ZMod 2`.
* `Cslib.ForMathlib.dotProduct_zmodTwo_eq_sum_filter`: `x ⬝ᵥ a` is the sum of `x i` over the `i`
  with `a i ≠ 0`.
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib

open Finset Matrix

/-- Over `𝔽₂`, a linear combination is the sum of the vectors with nonzero coefficient. -/
theorem sum_zmodTwo_smul_eq_sum_filter {α G : Type*} [AddCommMonoid G] [Module (ZMod 2) G]
    (s : Finset α) (a : α → ZMod 2) (f : α → G) :
    ∑ i ∈ s, a i • f i = ∑ i ∈ s with a i ≠ 0, f i := by
  classical
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases ZMod.eq_zero_or_one (a i) with h | h
  · simp [h]
  · simp [h, show (1 : ZMod 2) ≠ 0 by decide]

/-- Over `𝔽₂`, the sum of the coefficients is the parity of the number of nonzero ones. -/
theorem sum_zmodTwo_eq_card_filter {α : Type*} (s : Finset α) (a : α → ZMod 2) :
    ∑ i ∈ s, a i = (#{i ∈ s | a i ≠ 0} : ZMod 2) := by
  simpa using sum_zmodTwo_smul_eq_sum_filter s a (fun _ => (1 : ZMod 2))

/-- Over `𝔽₂`, the dot product with `a` is the sum of the entries at which `a` is nonzero. -/
theorem dotProduct_zmodTwo_eq_sum_filter {ι : Type*} [Fintype ι] (x a : ι → ZMod 2) :
    x ⬝ᵥ a = ∑ i with a i ≠ 0, x i := by
  simp only [dotProduct, mul_comm (x _), ← smul_eq_mul, sum_zmodTwo_smul_eq_sum_filter]

end Cslib.ForMathlib
