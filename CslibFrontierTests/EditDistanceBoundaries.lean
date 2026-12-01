/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
import CslibFrontier.Algorithms.Lean.EditDistance.HammingEmbedding
import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching

open Cslib.Algorithms.Lean.EditDistance

/-! Ordinary-import boundary regressions for `padEditEmbed` and `patternDist`. -/

/-- Equal-length Boolean inputs containing the separator `false` still have Hamming distance
preserved by `padEditEmbed`. -/
example :
    editDist Costs.unit (padEditEmbed false [false, true]) (padEditEmbed false [false, false]) =
      listHammingDist [false, true] [false, false] :=
  editDist_padEditEmbed_eq false (by rfl)

/-- Pattern `[1, 2]` matches strictly inside text `[0, 1, 2, 0]`. -/
example : patternDist [1, 2] [0, 1, 2, 0] = 0 := by
  decide

/-- Fresh-guard reduction on `[1, 2]` inside `[0, 1, 2, 0]` with guard `3` yields padded distance
`2 * 4 + 0 = 8`. -/
example :
    editDist Costs.unit
      (List.replicate [0, 1, 2, 0].length 3 ++ [1, 2] ++ List.replicate [0, 1, 2, 0].length 3)
      [0, 1, 2, 0] = 8 := by
  have h := editDist_unit_guard_pad_eq_patternDist 3 [1, 2] [0, 1, 2, 0] (by decide)
  have hp : patternDist [1, 2] [0, 1, 2, 0] = 0 := by decide
  rw [h, hp]
  rfl
