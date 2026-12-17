/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Rectifier.NormGraph
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for projective norm-graph `OR`-circuit lower bounds

Representative finite-field instantiation (`p = 3, s = 3`), non-vacuity boundary witnesses for
`projectiveNormMatrix` (`true` vs. `false` entry), and sharpness witnesses for
`card_prod_linear_system_le_factorial` (attaining `2 = 2!`) and `card_norm_system_le_factorial`.
-/

namespace CslibFrontierTests.NormGraph

open Cslib Cslib.Circuits Finset

/-- `p = 3, s = 3` (`t = 4`): `N = 54`, weight `1404`, `7`-rectangle-free, asymmetric Nechiporuk
gives `78 ≤ orComplexity` and `54 ^ 7 ≤ 36 ^ 4 * orComplexity ^ 4`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    Fintype.card (NormVertex 3 3) = 54 ∧
      boolMatrixWeight (projectiveNormMatrix 3 3) = 1404 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 3 3) 7 ∧
      (78 : ℕ) ≤ orComplexity (projectiveNormMatrix 3 3) ∧
      (54 ^ 7 : ℕ) ≤ (36 ^ 4 : ℕ) * (orComplexity (projectiveNormMatrix 3 3)) ^ 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (NormVertex 3 3) = 54 :=
    (card_normVertex 3 (by decide)).trans (by decide)
  have hw : boolMatrixWeight (projectiveNormMatrix 3 3) = 1404 :=
    (boolMatrixWeight_projectiveNormMatrix 3 (by decide)).trans (by decide)
  refine ⟨hcard, hw, (by decide : (3 : ℕ).factorial + 1 = 7) ▸
      isRectangleFreeMatrix_projectiveNormMatrix 3 (by decide), ?_, ?_⟩
  · obtain ⟨_, C, _, hCs⟩ := exists_computes_size_eq_orComplexity (projectiveNormMatrix 3 3)
    have h := weight_le_mul_orComplexity_projectiveNormMatrix 3 (s := 3) (by decide)
    rw [← hCs, ← Nat.cast_mul] at h
    have hnat : 3 ^ 3 * (3 - 1) * (3 ^ 3 - 1) ≤ 3 * (3 : ℕ).factorial * C.size :=
      Nat.cast_le.mp h
    norm_num [Nat.factorial] at hnat
    rw [← hCs]
    exact Nat.cast_le.mpr (by omega)
  · simpa [Nat.factorial, hcard] using
      pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix 3 (s := 3) (by decide)

/-- Non-vacuity of `projectiveNormMatrix 3 3`: `(⟨0, 1⟩, ⟨1, 1⟩)` is `true` while
`(⟨0, 1⟩, ⟨0, 1⟩)` is `false`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    projectiveNormMatrix 3 3 ⟨0, 1⟩ ⟨1, 1⟩ = true ∧
      projectiveNormMatrix 3 3 ⟨0, 1⟩ ⟨0, 1⟩ = false := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · rw [projectiveNormMatrix_apply, zero_add, map_one, mul_one, Units.val_one]
  · rw [Bool.eq_false_iff, ne_eq, projectiveNormMatrix_apply, add_zero, Algebra.norm_zero, mul_one,
      Units.val_one]
    exact zero_ne_one

/-- Sharpness witness for `card_prod_linear_system_le_factorial` at `s = 2` over `ℚ`:
`{![0, 1], ![1, 0]}` meets the `≤ 2!` bound with equality. -/
example :
    let S : Finset (Fin 2 → ℚ) := {![0, 1], ![1, 0]}
    #S = 2 ∧ #S ≤ (2 : ℕ).factorial := by
  intro S
  let a : Fin 2 → Fin 2 → ℚ := fun i _ => (i.val : ℚ)
  let b : Fin 2 → ℚ := fun _ => 0
  have hne : (![0, 1] : Fin 2 → ℚ) ≠ ![1, 0] := fun h => by
    have h0 := congrFun h 0; norm_num at h0
  refine ⟨by simp [S, hne],
    card_prod_linear_system_le_factorial a
      (fun _ i₁ i₂ h => Fin.ext (by dsimp only [a] at h; exact_mod_cast h)) b S
      fun x hx i => ?_⟩
  simp only [S, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> fin_cases i <;> simp [a, b, Fin.prod_univ_two]

/-- Direct witness for `card_norm_system_le_factorial` in `GaloisField 3 2`. -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    #({(2 : GaloisField 3 2)} : Finset (GaloisField 3 2)) = 1 ∧
      #({(2 : GaloisField 3 2)} : Finset (GaloisField 3 2)) ≤ (2 : ℕ).factorial := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Finset (GaloisField 3 2) := {2}
  let u : Fin 2 → GaloisField 3 2 := ![0, 1]
  have hu : Function.Injective u := fun i₁ i₂ h => by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [u] at h ⊢
  refine ⟨card_singleton _,
    card_norm_system_le_factorial (p := 3) (s := 2) (by decide) u hu (fun _ => 1) S ?_⟩
  intro y hy i
  obtain rfl : y = 2 := mem_singleton.mp hy
  fin_cases i
  · change Algebra.norm (ZMod 3) ((2 : GaloisField 3 2) - 0) = 1
    rw [sub_zero, show (2 : GaloisField 3 2) = algebraMap (ZMod 3) (GaloisField 3 2) 2 from rfl,
      Algebra.norm_algebraMap]
    have hdim : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := by
      have hcard := GaloisField.card 3 2 (by decide)
      have hpow := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
      rw [hcard, Nat.card_eq_fintype_card, ZMod.card 3] at hpow
      exact Nat.pow_right_injective (by decide : 1 < 3) hpow.symm
    rw [hdim, sq]; rfl
  · change Algebra.norm (ZMod 3) ((2 : GaloisField 3 2) - 1) = 1
    rw [show (2 : GaloisField 3 2) - 1 = 1 by ring, map_one]

end CslibFrontierTests.NormGraph
