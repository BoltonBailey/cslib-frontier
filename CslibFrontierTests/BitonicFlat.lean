/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat

/-!
# Ordinary-import tests for `CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat`

Checks padded `d × L` layer schedules with tied keys on distinct payloads, verifying both
inactive-layer identity and the descending tie-exchange convention.
-/

namespace CslibFrontierTests.BitonicFlat

open Cslib.BitonicSort

private abbrev Rec := ℕ × ℕ

private def tiedInput : Fin (2 ^ 2) → Rec
  | ⟨0, _⟩ => (2, 10)
  | ⟨1, _⟩ => (2, 20)
  | ⟨2, _⟩ => (1, 30)
  | ⟨3, _⟩ => (1, 40)

/-- Inactive padded coordinates (`sub > s`) act as the identity on tied-key inputs. -/
example : flatBitonicLayer Prod.fst 2 0 1 true tiedInput = tiedInput := rfl

example : flatBitonicLayer Prod.fst 2 1 2 true tiedInput = tiedInput := rfl

/-- In stage `0`, sublayer `0`: pair `(0, 1)` is ascending and keeps tied keys `(2, 10), (2, 20)`
in order, while pair `(2, 3)` is descending and exchanges tied keys `(1, 30), (1, 40)`. -/
example :
    flatBitonicLayer Prod.fst 2 0 0 true tiedInput =
      fun
        | ⟨0, _⟩ => (2, 10)
        | ⟨1, _⟩ => (2, 20)
        | ⟨2, _⟩ => (1, 40)
        | ⟨3, _⟩ => (1, 30) := by
  funext i
  fin_cases i <;> rfl

/-- The full `2 × 3` padded bitonic sort (`d = 2 ≤ L = 3`) sorts keys in ascending order while
preserving distinct payloads on tied keys. -/
example :
    flatBitonicSort Prod.fst 2 3 true tiedInput =
      fun
        | ⟨0, _⟩ => (1, 40)
        | ⟨1, _⟩ => (1, 30)
        | ⟨2, _⟩ => (2, 10)
        | ⟨3, _⟩ => (2, 20) := by
  funext i
  fin_cases i <;> rfl

example : Monotone (Prod.fst ∘ flatBitonicSort Prod.fst 2 3 true tiedInput) :=
  monotone_flatBitonicSort Prod.fst 2 3 (by omega) tiedInput

end CslibFrontierTests.BitonicFlat
