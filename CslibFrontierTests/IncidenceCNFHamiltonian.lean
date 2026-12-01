/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional

/-! Tests for the Hamiltonian cycle polynomial from the incidence-graph 2-CNF: signs by inversions,
a colored cycle cover solving the equations, and callers of the unconditional bounds. -/

public section

namespace CslibFrontierTests.IncidenceCNFHamiltonian

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF

-- The transposition of `Fin 2` has one inversion.
example : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by
  rw [Equiv.Perm.sign_eq_prod_inversions]
  decide

-- The rotation of `Fin 3` with no blue cycle solves the cycle-cover equations with root `0`.
example : CycleCover.IsSolution (0 : Fin 3) (CycleCover.enc (finRotate 3) ∅) :=
  (CycleCover.isSolution_iff 0 _).mpr ⟨finRotate 3, ∅, by decide, by simp, by simp, rfl⟩

-- Over every field of characteristic zero, circuits for `P` on `64 m²` vertices are large.
example : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, Arithmetic.ComputedWithin (P (Fin (64 * m ^ 2)) ℚ) s →
    (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < 25 * s + 2 := by
  obtain ⟨m₀, h⟩ := rpow_logb_lt_of_computedWithin_P 0 (.inl rfl)
  exact ⟨m₀, fun m hm s hs => h ℚ m hm _ le_rfl s hs⟩

-- So are deterministic decomposable circuits computing the 2-CNF.
example : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ c : Circuit Boolean.signature (64 * m ^ 2 + (64 * m ^ 2).choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn _ z) →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          25 * ((64 * m ^ 2 + (64 * m ^ 2).choose 2 + 4 * c.size : ℕ) : ℝ) + 2 := by
  obtain ⟨m₀, h⟩ := rpow_logb_lt_size_of_isDeterministicDecomposable
  exact ⟨m₀, fun m hm c hc hf => h m hm _ le_rfl c hc hf⟩

end CslibFrontierTests.IncidenceCNFHamiltonian
