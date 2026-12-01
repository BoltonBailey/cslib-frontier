/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.StableMatching.Incentives
import CslibFrontier.Algorithms.Lean.StableMatching.Roommates
import Mathlib.Data.Fin.VecNotation

/-!
# Stable roommates problem: checked instances and separations

Public-surface client tests exercising `CslibFrontier/Algorithms/Lean/StableMatching/Roommates`
([GaleShapley1962]; [SchummerVohra2007], Section 10.4.3, pp. 261–262):

1. **Parity obstruction (`n = 3`)**: `isEmpty_roommatesMatching_of_odd` rules out any
   `RoommatesMatching 3`.
2. **Unique stability (`n = 2`)**: `RoommatesMatching.two` is the unique roommates matching on
   `Fin 2` and is stable on concrete preferences.
3. **Bipartite vs. non-bipartite separation on `n = 6`**:
   * Embedding Roth's `3 × 3` market (`MatchingMechanism.rothInstance.toRoommates`) produces a
     `6`-agent bipartite roommates instance in which `ofMatching rothProposerOptimal` and
     `ofMatching rothReceiverOptimal` are both stable, while `ofMatching 1` is unstable.
   * By contrast, `exists_not_exists_isStable_of_four_le` produces a `6`-agent non-bipartite
     roommates instance with no stable matching.
4. **Solvable vs. unsolvable separation on `n = 4`**:
   * A mutual-pairs `4`-agent roommates instance admits a concrete stable matching.
   * `galeShapleyFour` (NRTV §10.4.3, pp. 261–262) admits no stable matching, with each of the
     three perfect matchings of `Fin 4` blocked by `(0, 1)`, `(1, 2)`, and `(2, 0)` respectively.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.GameTheory.StableRoommates

open Cslib.Algorithms.Lean.StableMatching

/-! ### 1. Odd parity obstruction and `n = 2` uniqueness -/

example : IsEmpty (RoommatesMatching 3) :=
  isEmpty_roommatesMatching_of_odd (by decide : Odd 3)

private def twoInstance : RoommatesInstance 2 where
  pref := ![permOfInjective ![1, 0], permOfInjective ![0, 1]]

example : twoInstance.IsStable RoommatesMatching.two ∧
    (∀ μ : RoommatesMatching 2, μ = RoommatesMatching.two) ∧
    ∃ μ : RoommatesMatching 2, twoInstance.IsStable μ :=
  ⟨twoInstance.isStable_two, RoommatesMatching.eq_two, twoInstance.exists_isStable_two⟩

/-! ### 2. Solvable `n = 4` instance vs. Gale–Shapley `n = 4` nonexistence -/

/-- A `4`-agent roommates profile where `{0, 1}` and `{2, 3}` mutually rank each other first. -/
private def mutualPairsFour : RoommatesInstance 4 where
  pref := ![
    permOfInjective ![1, 2, 3, 0],
    permOfInjective ![0, 2, 3, 1],
    permOfInjective ![3, 0, 1, 2],
    permOfInjective ![2, 0, 1, 3]]

private def pair01_23 : RoommatesMatching 4 where
  partner := ![1, 0, 3, 2]
  no_fixed := by decide
  involutive i := by revert i; decide

private def pair03_12 : RoommatesMatching 4 where
  partner := ![3, 2, 1, 0]
  no_fixed := by decide
  involutive i := by revert i; decide

private def pair13_02 : RoommatesMatching 4 where
  partner := ![2, 3, 0, 1]
  no_fixed := by decide
  involutive i := by revert i; decide

example : mutualPairsFour.IsStable pair01_23 ∧ ¬ mutualPairsFour.IsStable pair03_12 := by
  decide

/-- The three matchings of `Fin 4` are blocked in `galeShapleyFour` by `(0, 1)`, `(1, 2)`, and
`(2, 0)` respectively (matching NRTV §10.4.3, p. 262 prose), and no stable matching exists. -/
example :
    RoommatesInstance.galeShapleyFour.IsBlockingPair pair03_12 0 1 ∧
    RoommatesInstance.galeShapleyFour.IsBlockingPair pair13_02 1 2 ∧
    RoommatesInstance.galeShapleyFour.IsBlockingPair pair01_23 2 0 ∧
    ¬ ∃ μ : RoommatesMatching 4, RoommatesInstance.galeShapleyFour.IsStable μ :=
  ⟨RoommatesInstance.isBlockingPair_cyclicInstance_zero le_rfl _ pair03_12 (by decide),
    RoommatesInstance.isBlockingPair_cyclicInstance_one le_rfl _ pair13_02 (by decide),
    RoommatesInstance.isBlockingPair_cyclicInstance_two le_rfl _ pair01_23 (by decide),
    RoommatesInstance.not_exists_isStable_galeShapleyFour⟩

/-- Even if agent `3`'s preferences are reversed, the cyclic `4`-agent profile still admits no
stable roommates matching. -/
example : ¬ ∃ μ : RoommatesMatching 4,
    (RoommatesInstance.cyclicInstance 4 le_rfl
      (fun _ => permOfInjective ![2, 1, 0, 3])).IsStable μ :=
  RoommatesInstance.not_exists_isStable_cyclicInstance le_rfl _

/-! ### 3. Bipartite vs. non-bipartite separation on `n = 6` -/

/-- Roth's `3 × 3` two-sided market embedded into a `6`-agent bipartite roommates instance preserves
stability and instability exactly (`isStable_toRoommates_ofMatching_iff`), contrasting with the
general `6`-agent nonexistence witness (`exists_not_exists_isStable_of_four_le`). -/
example :
    MatchingMechanism.rothInstance.toRoommates.IsStable
      (RoommatesMatching.ofMatching MatchingMechanism.rothProposerOptimal) ∧
    MatchingMechanism.rothInstance.toRoommates.IsStable
      (RoommatesMatching.ofMatching MatchingMechanism.rothReceiverOptimal) ∧
    ¬ MatchingMechanism.rothInstance.toRoommates.IsStable
      (RoommatesMatching.ofMatching (1 : Matching 3)) ∧
    (∃ μ : RoommatesMatching 6, MatchingMechanism.rothInstance.toRoommates.IsStable μ) ∧
    (∃ I : RoommatesInstance 6, ¬ ∃ μ : RoommatesMatching 6, I.IsStable μ) := by
  refine ⟨?_, ?_, ?_, MatchingMechanism.rothInstance.exists_isStable_toRoommates,
    RoommatesInstance.exists_not_exists_isStable_of_four_le (by decide)⟩
  · exact (MatchingMechanism.rothInstance.isStable_toRoommates_ofMatching_iff _).mpr (by decide)
  · exact (MatchingMechanism.rothInstance.isStable_toRoommates_ofMatching_iff _).mpr (by decide)
  · intro h
    have h1 : MatchingMechanism.rothInstance.IsStable (1 : Matching 3) :=
      (MatchingMechanism.rothInstance.isStable_toRoommates_ofMatching_iff _).mp h
    have hnot : ¬ MatchingMechanism.rothInstance.IsStable (1 : Matching 3) := by decide
    exact hnot h1

end CslibFrontierTests.GameTheory.StableRoommates
