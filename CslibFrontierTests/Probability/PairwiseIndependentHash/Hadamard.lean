/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Probability.PairwiseIndependentHash.Hadamard

/-! # Tests for the Hadamard and simplex pairwise independent generators -/

namespace CslibFrontierTests.Probability.PairwiseIndependentHash.Hadamard

open Cslib.Probability

-- Ternary projective simplex generator: 3 trits yield (3^3 - 1) / (3 - 1) = 13 coordinates.
example : Fintype.card {v : Fin 3 → ZMod 3 // IsLeadingOne v} = 13 := by
  rw [card_isLeadingOne, ZMod.card]
  decide

example : IsPairwiseIndependentHash (simplexHash (F := ZMod 5) (k := 4)) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  isPairwiseIndependentHash_simplexHash

-- Binary Hadamard generator: 3 bits yield 7 pairwise independent bits; 20 bits yield 1,048,575.
example : Fintype.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 := by
  rw [card_hadamardHash_domain]
  decide

example : Fintype.card {v : Fin 20 → ZMod 2 // v ≠ 0} = 1048575 := by
  rw [card_hadamardHash_domain]
  decide

-- Vacuous k = 0 and singleton-domain k = 1 cases require no side conditions.
example : IsPairwiseIndependentHash (hadamardHash (k := 0)) :=
  isPairwiseIndependentHash_hadamardHash

example : Fintype.card (Fin 3 → ZMod 2) < Fintype.card ({v : Fin 3 → ZMod 2 // v ≠ 0} → ZMod 2) :=
  card_seed_lt_card_output_hadamardHash (by decide)

end CslibFrontierTests.Probability.PairwiseIndependentHash.Hadamard
