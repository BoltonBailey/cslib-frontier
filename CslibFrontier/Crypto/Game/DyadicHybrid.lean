/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid

/-!
# Dyadic-index padded hybrid games

A strict-PPT hybrid reduction over `R` rounds often samples an index uniformly from the
power-of-two range `0, …, dyadicSize R - 1` via `ProbComp.sampleDyadicIndex R` and outputs `false`
on out-of-range indices `j ≥ R`. Multiplying the resulting success probability by `dyadicSize R`
recovers the exact sum of the `R` active branch success probabilities (including `R = 0`).

## Main results

* `Cslib.Crypto.Game.succProbability_bind_sampleDyadicIndex_ite_lt`: scaling identity
  `dyadicSize R * succProbability (sampleDyadicIndex R >>= fun j => if j < R then g j else false)
  = ∑ j ∈ Finset.range R, succProbability (g j)`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- Scaling identity for a dyadic-index hybrid game padded with `PMF.pure false` on indices
`j ≥ R`: multiplying its success probability by `dyadicSize R` yields the sum of the `R` branch
success probabilities (including `R = 0`). -/
theorem succProbability_bind_sampleDyadicIndex_ite_lt (R : ℕ) (g : ℕ → Game) :
    (dyadicSize R : ℝ) *
        (succProbability ((ProbComp.eval (ProbComp.sampleDyadicIndex R)).bind fun j =>
          if j < R then g j else PMF.pure false) : ℝ) =
      ∑ j ∈ Finset.range R, (succProbability (g j) : ℝ) := by
  have hDpos : (dyadicSize R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos R).ne'
  rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin,
    Function.comp_def, mul_div_cancel₀ _ hDpos,
    Fin.sum_univ_eq_sum_range
      (fun j => (succProbability (if j < R then g j else PMF.pure false) : ℝ)),
    ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize R).le]
  rw [← add_zero (∑ j ∈ Finset.range R, (succProbability (g j) : ℝ))]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]
  · exact Finset.sum_eq_zero fun i hi => by
      simp [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), succProbability]

end Cslib.Crypto.Game
