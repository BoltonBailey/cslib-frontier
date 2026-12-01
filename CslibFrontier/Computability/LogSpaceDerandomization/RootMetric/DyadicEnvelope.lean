/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Floors
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One envelope for the prefixes of a dyadic slack schedule

The compression bound asks for one table `B` with `|e i| ≤ B * 2 ^ dyadicSlack m i` for every
prefix `i < m`. Here `B` is the sum of the tables `|e i| / 2 ^ dyadicSlack m i`. If the norm of
`e i` is at most `ε * (3 / 2) ^ dyadicSlack m i`, Minkowski's inequality bounds the norm of `B` by
`3 * ε`. In contrast to the pointwise maximum, there is no factor for the number of prefixes.

## Main definitions

* `Cslib.dyadicEnvelope`: the sum of the scaled tables.

## Main results

* `Cslib.rowNormPow_dyadicEnvelope_le`: the norm of the envelope.
-/

public section

open Finset Cslib.RowCompression
open scoped BigOperators

namespace Cslib

variable {Ω V I : Type*} [Fintype Ω] [Fintype V] {s : ℕ} {N u : ℝ} {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

/-- The sum of the tables `|e i|`, each scaled by `2 ^ dyadicSlack m i`. -/
@[expose] noncomputable def dyadicEnvelope (m : ℕ) (e : ℕ → V → V → ℝ) (x y : V) : ℝ :=
  ∑ i ∈ range m, (2 ^ dyadicSlack m i)⁻¹ * |e i x y|

omit [Fintype V] in
theorem dyadicEnvelope_nonneg (m : ℕ) (e : ℕ → V → V → ℝ) (x y : V) :
    0 ≤ dyadicEnvelope m e x y := by
  unfold dyadicEnvelope; positivity

omit [Fintype V] in
theorem abs_le_dyadicEnvelope_mul {m i : ℕ} (hi : i < m) (e : ℕ → V → V → ℝ) (x y : V) :
    |e i x y| ≤ dyadicEnvelope m e x y * 2 ^ dyadicSlack m i := by
  have h := single_le_sum (f := fun i => (2 ^ dyadicSlack m i : ℝ)⁻¹ * |e i x y|)
    (fun _ _ => by positivity) (mem_range.2 hi)
  exact (inv_mul_le_iff₀' (by positivity)).1 h

/-- The slacks of a dyadic schedule are distinct powers of two. -/
private theorem sum_pow_dyadicSlack_le (m : ℕ) :
    ∑ i ∈ range m, (3 / 4 : ℝ) ^ dyadicSlack m i ≤ 3 := by
  have h : ∑ i ∈ range m, (3 / 4 : ℝ) ^ dyadicSlack m i = ∑ j ∈ range m, (3 / 4) ^ 2 ^ j := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun i hi => by
      rw [dyadicSlack, show m - (m - 1 - i + 1) = i by have := mem_range.1 hi; omega]
  calc _ = ∑ j ∈ range m, (3 / 4 : ℝ) ^ 2 ^ j := h
    _ ≤ ∑ j ∈ range m, 3 / 4 * (3 / 4) ^ j := sum_le_sum fun j _ => by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self
    _ ≤ 3 := by
        rw [← mul_sum, geom_sum_eq (by norm_num)]
        have : (0 : ℝ) < (3 / 4) ^ m := by positivity
        have h : 3 / 4 * (((3 / 4 : ℝ) ^ m - 1) / (3 / 4 - 1)) = 3 - 3 * (3 / 4) ^ m := by
          field_simp
          ring
        linarith

/-- If the norms of the prefixes grow at most like `(3 / 2) ^ dyadicSlack m i`, the norm of their
envelope is bounded by a constant multiple, for any number of prefixes. -/
theorem rowNormPow_dyadicEnvelope_le (hs : s ≠ 0) (hNu : 0 ≤ N * u) {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {e : ℕ → V → V → ℝ}
    (he : ∀ i < m, rowNormPow s N u X Y (fun _ => e i) ≤ (ε * (3 / 2) ^ dyadicSlack m i) ^ s) :
    rowNormPow s N u X Y (fun _ => dyadicEnvelope m e) ≤ (3 * ε) ^ s := by
  refine (rowNormPow_sum_le_pow_sum hs hNu (range m) (fun i _ x y => |e i x y|)
    (fun i => (2 ^ dyadicSlack m i)⁻¹) (fun i => ε * (3 / 2) ^ dyadicSlack m i)
    (fun _ _ => by positivity) (fun _ _ => by positivity) fun i hi => ?_).trans ?_
  · simpa only [rowNormPow, abs_abs] using he i (mem_range.1 hi)
  · refine pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ s
    calc _ = ε * ∑ i ∈ range m, (3 / 4 : ℝ) ^ dyadicSlack m i := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [show (3 / 4 : ℝ) = 2⁻¹ * (3 / 2) by norm_num, mul_pow, inv_pow]
          ring
      _ ≤ 3 * ε := by nlinarith [sum_pow_dyadicSlack_le m]

end Cslib
