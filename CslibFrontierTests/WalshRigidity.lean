/-
Copyright (c) 2026 Samuel Schlesinger, Shengye Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Shengye Tao
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.WalshRigidity
import Mathlib.Algebra.Field.ZMod

/-! Checked instances for Walsh band matrices, off-band counts, and Sylvester Hadamard rigidity. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WalshRigidity

open Finset Cslib
open Cslib.ForMathlib.Matrix (rigidity_sylvesterHadamard_le
  exists_rank_le_sylvesterHadamard_row_edits_le_of_row_sum_le)

example : ∃ A : Matrix (Finset (Fin 4)) (Finset (Fin 4)) (ZMod 3),
    A.rank ≤ 5 ∧ A {0, 1} {1, 2} = -1 ∧ A {0, 1} {0, 1, 2} = 1 := by
  obtain ⟨A, hr, h⟩ := exists_low_rank_eq_walsh_on_band (ZMod 3) 4 1 2
  exact ⟨A, hr.trans (by decide),
    (h {0, 1} {1, 2} (by decide) (by decide)).trans (by decide),
    (h {0, 1} {0, 1, 2} (by decide) (by decide)).trans (by decide)⟩

example : (∃ A : Matrix (Finset (Fin 3)) (Finset (Fin 3)) (ZMod 2), A.rank ≤ 1 ∧ A {0} {0} = 1) ∧
    (∃ A : Matrix (Finset (Fin 0)) (Finset (Fin 0)) ℚ, A.rank = 0) := by
  obtain ⟨A1, hr1, h1⟩ := exists_low_rank_eq_walsh_on_band (ZMod 2) 3 1 1
  obtain ⟨A0, hr0, _⟩ := exists_low_rank_eq_walsh_on_band ℚ 0 0 0
  exact ⟨⟨A1, hr1.trans (by decide), (h1 {0} {0} (by decide) (by decide)).trans (by decide)⟩,
    ⟨A0, Nat.eq_zero_of_le_zero (by simpa using hr0)⟩⟩

example : (Finset.univ.filter fun y : Finset (Fin 4) => 1 ≤ y.card ∧ y.card ≤ 2 ∧
      ((({0, 1} : Finset (Fin 4)) ∩ y).card < 1 ∨
        2 ≤ (({0, 1} : Finset (Fin 4)) ∩ y).card)).card = 4 ∧
    (Finset.univ.filter fun p : Finset (Fin 4) × Finset (Fin 4) =>
      1 ≤ p.1.card ∧ p.1.card ≤ 2 ∧ 1 ≤ p.2.card ∧ p.2.card ≤ 2 ∧
        ((p.1 ∩ p.2).card < 1 ∨ 2 ≤ (p.1 ∩ p.2).card)).card = 48 :=
  ⟨(Cslib.card_off_band_row 4 1 2 1 1 {0, 1}).trans (by decide),
    (Cslib.card_off_band_pair 4 1 2 1 1).trans (by decide)⟩

example (K : Type*) [Field K] : (Matrix.sylvesterHadamard K 8).rigidity 73 ≤ 9240 ∧
    ∃ B : Matrix (Fin 256) (Fin 256) K, B.rank ≤ 73 ∧
      ∀ i, ({j | Matrix.sylvesterHadamard K 8 i j ≠ B i j} : Set _).ncard ≤ 80 := by
  refine ⟨(rigidity_sylvesterHadamard_le K 8 2 6 1 3).trans (by decide), ?_⟩
  apply (exists_rank_le_sylvesterHadamard_row_edits_le_of_row_sum_le K 8 2 6 1 3 80 ?_).2
  intro a ha hlo hhi
  interval_cases a <;> decide

end CslibFrontierTests.WalshRigidity
