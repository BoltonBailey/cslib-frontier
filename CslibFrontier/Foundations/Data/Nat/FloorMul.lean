/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# Preserving floors of bounded multiples

`Cslib.ForMathlib.Nat.exists_den_floor_mul` gives one integer ratio that computes the natural floors
of all multiples up to a given bound by multiplication and natural division.
-/

open Finset

/-- Choose a positive denominator by maximizing the lower approximation
`⌊x * q⌋₊ / q`. Each positive multiplier is itself a candidate, so the same ratio
preserves all the requested floors, including exact integer products.
The extra candidate keeps the interval nonempty when `B = 0`. -/
public theorem Cslib.ForMathlib.Nat.exists_den_floor_mul {K : Type*}
    [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    (x : K) (B : ℕ) :
    ∃ q ∈ Icc 1 (B + 1), ∀ t ≤ B, ⌊x * q⌋₊ * t / q = ⌊x * t⌋₊ := by
  obtain ⟨q, hq, best⟩ := exists_max_image (Icc 1 (B + 1))
    (fun i : ℕ => (⌊x * i⌋₊ : K) / i) (nonempty_Icc.mpr (Nat.succ_pos B))
  have hq' : 0 < q := (mem_Icc.mp hq).1
  refine ⟨q, hq, fun t ht => ?_⟩
  rcases t.eq_zero_or_pos with rfl | ht'
  · simp
  have hqR : 0 < (q : K) := by positivity
  apply le_antisymm
  · rcases le_total x 0 with hx | hx
    · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg _))]
      simp
    rw [← Nat.floor_div_eq_div (K := K), Nat.cast_mul]
    apply Nat.floor_mono
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hqR).mpr (Nat.floor_le (by positivity)))
      (Nat.cast_nonneg _)
  · have h := (div_le_div_iff₀ (Nat.cast_pos.mpr ht') hqR).mp
      (best t (mem_Icc.mpr ⟨ht', Nat.le_succ_of_le ht⟩))
    rw [Nat.le_div_iff_mul_le hq']
    exact_mod_cast h
