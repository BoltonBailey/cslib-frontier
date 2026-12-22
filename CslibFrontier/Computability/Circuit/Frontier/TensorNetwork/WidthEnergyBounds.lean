/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Physical widths and network energy

The square root of the energy bounds the total bit length of all wires.
A common width cap bounds this square root by the wire count times the cap.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset

/-- The total arc width is bounded by the square root of the network energy. -/
theorem WidthNetwork.sum_width_le_sqrt_energy {V E K : Type*} [Fintype E] {src dst : E → V}
    (M : WidthNetwork src dst K) :
    (∑ e, (M.width e : ℝ)) ≤ √M.energy := by
  apply Real.le_sqrt_of_sq_le
  simpa only [Finset.card_univ, WidthNetwork.energy] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun e => (M.width e : ℝ)))

/-- A uniform wire cap bounds the square root of the energy, even for an empty network. -/
theorem WidthNetwork.sqrt_energy_le {V E K : Type*} [Fintype E] {src dst : E → V}
    (M : WidthNetwork src dst K) {W : ℕ} (bound : ∀ e, M.width e ≤ W) :
    √M.energy ≤ Fintype.card E * (W : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have h : ∑ e, (M.width e : ℝ) ^ 2 ≤ ∑ _ : E, (W : ℝ) ^ 2 :=
    sum_le_sum fun e _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast bound e) _
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  rw [WidthNetwork.energy, mul_pow, sq (Fintype.card E : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end Cslib.Circuits.Frontier.ShrinkPacking
