/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Computability.Communication.Lifting.PairAverage
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Tactic.Linarith

/-!
# Sampling three positions per block of four

Fix all but one uniformly chosen bit in each block. A Fourier set meeting
a block in `a` positions survives that block with probability `1 - a / 4`.
Bernoulli's inequality bounds this by `(3/4)^a`, so independent choices
across blocks give a second-moment estimate with exponent `8/7`.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The selector names the one position in each block left free. -/
@[expose] def tripleSelected (s : ι → Fin 4) : Finset (ι × Fin 4) := {p | p.2 ≠ s p.1}

variable [DecidableEq ι]

private theorem prob_free_avoids_le (A : Finset (Fin 4)) :
    (𝔼 j, if j ∉ A then (1 : ℝ) else 0) ≤ (3 / 4 : ℝ) ^ #A := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]
  have h := card_filter_add_card_filter_not (s := univ) (· ∈ A)
  simp only [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at h
  have hc : (#A : ℝ) + #{j | j ∉ A} = 4 := by exact_mod_cast h
  have hp := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / 4 by norm_num) #A
  rw [show (1 + -1 / 4 : ℝ) = 3 / 4 by norm_num] at hp
  push_cast
  linarith only [hc, hp]

private theorem prob_subset_tripleSelected_le (S : Finset (ι × Fin 4)) :
    (𝔼 s : ι → Fin 4, if S ⊆ tripleSelected s then (1 : ℝ) else 0) ≤ (3 / 4 : ℝ) ^ #S := by
  let A (i : ι) : Finset (Fin 4) := {j : Fin 4 | (i, j) ∈ S}
  have hcard : ∑ i, #(A i) = #S := by
    simp only [A, card_filter]
    rw [← Fintype.sum_prod_type (fun p => if p ∈ S then 1 else (0 : ℕ)), sum_boole]
    simp
  have hsub (s : ι → Fin 4) : S ⊆ tripleSelected s ↔ ∀ i, s i ∉ A i := by
    constructor
    · intro h i hi
      exact (mem_filter.mp (h (mem_filter.mp hi).2)).2 rfl
    · rintro h ⟨i, j⟩ hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change j ≠ s i
      rintro rfl
      exact h i (mem_filter.mpr ⟨mem_univ _, hj⟩)
  calc
    _ = ∏ i, 𝔼 j, if j ∉ A i then (1 : ℝ) else 0 := by
      rw [Cslib.ForMathlib.Fintype.prod_expect (α := fun _ : ι => Fin 4)]
      apply expect_congr rfl
      intro s _
      simp only [prod_ite_zero, prod_const_one, mem_univ, forall_true_left, hsub]
    _ ≤ ∏ i, (3 / 4 : ℝ) ^ #(A i) := by
      exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by split <;> norm_num)
        (fun i _ => prob_free_avoids_le (A i))
    _ = _ := by rw [prod_pow_eq_pow_sum, hcard]

/-- Fixing three bits per block of four and averaging the remaining bits has
second moment at most the `8/7` power of the mean for functions valued in `[0,1]`. -/
theorem expect_sq_tripleAverage_le (f : (ι × Fin 4 → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (𝔼 s : ι → Fin 4, 𝔼 x : ι × Fin 4 → Bool,
      (𝔼 z, f ((tripleSelected s).piecewise x z)) ^ 2) ≤ (𝔼 x, f x) ^ (8 / 7 : ℝ) := by
  rw [show (8 / 7 : ℝ) = 2 / (1 + 3 / 4) by norm_num]
  exact expect_sq_subcubeAverage_le tripleSelected (by norm_num) (by norm_num)
    prob_subset_tripleSelected_le f hf

end Cslib.Communication.Lifting
