/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for pairwise closeness with extra independent noise)

import CslibFrontier.Privacy.DifferentialPrivacy.ExtraNoise

/-!
# Pairwise closeness with extra independent noise: instances

* A uniform 8-bit secret seen through one sample with a Gaussian floor of variance at least `1`
  and, on top of it, a two-level dither `±M`: the means differ by at most `1 / 10`, so one guess
  succeeds with probability at most `exp (1 / 100 + log 100) / 256 + 1 / 100`, for every `M`. The
  dither alone gives no such bound: without the floor, two secrets whose means differ by neither
  `0` nor `2M` have disjoint supports, so their laws are `(ε, δ)`-close for no `δ < 1`.
-/

namespace Cslib.Privacy.ExtraNoiseTests

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- One scalar sample per secret `s : Fin 256` with mean `s / 2560`, a Gaussian floor of variance
`v ≥ 1` and a dither `±M` of law `ρ`: one guess finds a uniform secret with probability at most
`exp (1 / 100 + log 100) / 256 + 1 / 100`. -/
example {v : ℝ≥0} (hv : (1 : ℝ) ≤ v) (M : ℝ) {ρ : Measure (Fin 1 → Fin 1 → ℝ)}
    (hρ : ρ = (2⁻¹ : ℝ≥0∞) • (Measure.dirac (fun _ _ => M) + Measure.dirac (fun _ _ => -M)))
    {g : (Fin 1 → Fin 1 → ℝ) → Finset (Fin 256)} (hg : ∀ s, MeasurableSet {o | s ∈ g o})
    (hq : ∀ o, (g o).card ≤ 1) :
    ∑ s : Fin 256, (Fintype.card (Fin 256) : ℝ≥0∞)⁻¹ *
        ((Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 =>
          gaussianReal (((s : ℕ) : ℝ) / 2560) v) ∗ ρ) {o | s ∈ g o} ≤
      (1 : ℕ) * ENNReal.ofReal (Real.exp ((1 : ℕ) * (1 / 10) ^ 2 / 1 + Real.log (1 / (1 / 100)))) /
          Fintype.card (Fin 256) + ENNReal.ofReal (1 / 100) := by
  have : IsProbabilityMeasure ρ := ⟨by rw [hρ]; simp [ENNReal.inv_two_add_inv_two]⟩
  refine sum_inv_card_mul_measure_pi_gaussianReal_conv_mem_le
    (fun (s : Fin 256) _ _ => ((s : ℕ) : ℝ) / 2560) ρ (σsq := 1) one_pos hv (fun s s' _ => ?_)
    (by norm_num) hg hq
  have h0 : (0 : ℝ) ≤ (s : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (s' : ℕ) := Nat.cast_nonneg _
  have h1 : ((s : ℕ) : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ s.isLt
  have h1' : ((s' : ℕ) : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ s'.isLt
  rw [Fin.sum_univ_one]
  nlinarith

end Cslib.Privacy.ExtraNoiseTests
