/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Foundations.Combinatorics.Additive.BalogSzemerediGowers
import CslibFrontier.Foundations.Combinatorics.Additive.BinarySidon

/-!
# Ordinary-Import Regression Tests for Additive Combinatorics

Covers:
* Numeral sanity checks for `Nat.bitIndices.length`.
* Sidon boundary: `A = B = S = {0, v}` for a nonzero binary vector `v` is Sidon and contains
  `A + B`, demonstrating why `binarySidon_no_sumset` requires `3 ≤ B.card`.
* Nonempty positive-energy case of `balog_szemeredi_gowers_explicit`.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Additive

open Cslib Cslib.BitString Finset
open scoped Pointwise

example : (0 : ℕ).bitIndices.length = 0 := by decide
example : (1 : ℕ).bitIndices.length = 1 := by decide
example : (3 : ℕ).bitIndices.length = 2 := by decide
example : (4 : ℕ).bitIndices.length = 1 := by decide

/-- Boundary example for `binarySidon_no_sumset`: with `|A| = |B| = 2`, `A = B = S = {0, v}`
for a nonzero binary vector `v` is a binary Sidon set containing `A + B`. -/
theorem binarySidon_two_element_boundary :
    let v : BitString 1 := fun _ => true
    let S : Set (BitString 1) := {0, v}
    let A : Finset (BitString 1) := {0, v}
    IsBinarySidon S ∧ A.card = 2 ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S := by
  intro v S A
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb c hc d hd hab hcd hpair
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact (hcd rfl).elim
      · exact (hpair rfl).elim
      · exact (hpair (Set.pair_comm _ _)).elim
      · exact (hcd rfl).elim
    · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact (hcd rfl).elim
      · exact (hpair (Set.pair_comm _ _)).elim
      · exact (hpair rfl).elim
      · exact (hcd rfl).elim
    · exact (hab rfl).elim
  · decide
  · intro a ha b hb
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · left; exact BitString.add_self v

/-- Nonempty positive-energy exercise of `balog_szemeredi_gowers_explicit` on `Γ = {0, 1} ⊆ ZMod 2`
with `ξ = 1`. -/
theorem bsg_nonempty_positive_energy_example :
    ∃ Γ' ⊆ (Finset.univ : Finset (ZMod 2)),
      (1 / 4 : ℝ) * 1 * ((Finset.univ : Finset (ZMod 2)).card : ℝ) ≤ (Γ'.card : ℝ) ∧
        ((Γ' - Γ').card : ℝ) ≤ 16384 * (1 : ℝ)⁻¹ ^ 4 * (Γ'.card : ℝ) := by
  have hE : (1 : ℝ) * ((Finset.univ : Finset (ZMod 2)).card : ℝ) ^ 3 ≤
      (Finset.addEnergy (Finset.univ : Finset (ZMod 2)) (Finset.univ : Finset (ZMod 2)) : ℝ) := by
    have hcard : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
    have hen : Finset.addEnergy (Finset.univ : Finset (ZMod 2)) (Finset.univ : Finset (ZMod 2)) =
        8 := by
      rw [Finset.addEnergy_eq_card_filter]
      decide
    rw [hcard, hen]
    norm_num
  exact balog_szemeredi_gowers_explicit (Finset.univ : Finset (ZMod 2)) (by norm_num) hE

end CslibFrontierTests.Foundations.Combinatorics.Additive
