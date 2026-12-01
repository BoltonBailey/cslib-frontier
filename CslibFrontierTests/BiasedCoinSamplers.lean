/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Probability.DDGTree.Digits

/-!
# Tests for biased-coin DDG-tree samplers (Arora–Barak 2007 draft, Lemmas 7.14 and 7.15)

Exercises the public interfaces of `CslibFrontier.Probability.DDGTree.Biased` and
`CslibFrontier.Probability.DDGTree.Digits`: von Neumann extraction at bias `1/3` (exactly `9/2`
expected flips), the failure at bias `0`, the digit-comparison tree at bias `1` (digits
`0.111⋯`) and `1/2`, exact two expected fair bits, and analytic geometrically weighted series
bounds (including the zero-weight boundary witnessing that `expectedCostWith` evaluates a
caller-supplied weight series rather than Turing-machine running time).
-/

public section

namespace Cslib.Tests.BiasedCoinSamplers

open scoped ENNReal unitInterval
open Cslib.Probability Cslib.Probability.DDGTree

/-- The bias `1/3`. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩

/-- Von Neumann's tree outputs a fair bit from a `1/3`-coin. -/
example : vonNeumann.GeneratesWith (PMF.coin third) (PMF.uniformOfFintype Bool) :=
  vonNeumann_generatesWith_coin (by norm_num [third]) (by norm_num [third])

/-- At bias `1/3` it reads exactly `1 / ((1/3)(2/3)) = 9/2` flips in expectation. -/
example : vonNeumann.expectedFlipsWith (PMF.coin third) = ENNReal.ofReal (9 / 2) := by
  rw [expectedFlipsWith_coin_vonNeumann (by norm_num [third]) (by norm_num [third])]
  norm_num [third]

/-- The fair-coin run is the general run on the uniform coin. -/
example (T : DDGTree Bool) (n : ℕ) : T.run n = T.runWith (PMF.uniformOfFintype Bool) n :=
  run_eq_runWith T n

/-- At bias `0` no coin-reading tree produces a fair bit. -/
example : ¬ ∃ T : DDGTree Bool, T.GeneratesWith (PMF.coin 0) (PMF.uniformOfFintype Bool) := by
  rw [exists_generatesWith_coin_iff]
  simp

/-- The digit sampler at `ρ = 1` uses the expansion `0.111⋯` and always outputs `true`. -/
example : (coinOfDigits fun _ => true).Generates (PMF.coin 1) :=
  coinOfDigits_generates (by
    simpa using (hasSum_geometric_two' (1 : ℝ)).congr_fun fun i => by
      simp [pow_succ, div_eq_mul_inv])

/-- The bias `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The digit sampler at `ρ = 1/2` uses the expansion `0.100⋯` and generates a fair coin. -/
example : (coinOfDigits fun i => decide (i = 0)).Generates (PMF.coin half) :=
  coinOfDigits_generates (by
    have h := hasSum_single (0 : ℕ)
      (f := fun i : ℕ => if decide (i = 0) then (2⁻¹ : ℝ) ^ (i + 1) else 0)
      (fun i hi => by simp [hi])
    simpa [half] using h)

/-- Whatever the bias, the digit sampler reads exactly two fair bits in expectation. -/
example (d : ℕ → Bool) : (coinOfDigits d).expectedFlips = 2 :=
  expectedFlips_coinOfDigits d

/-- A polynomially bounded caller-supplied weight has finite geometric expectation along
`coinOfDigits d` for any digit sequence `d`. -/
example (d : ℕ → Bool) :
    (coinOfDigits d).expectedCostWith (PMF.uniformOfFintype Bool)
      (fun n => (((n + 1) ^ 2 : ℕ) : ℝ≥0∞)) < ⊤ :=
  expectedCostWith_coinOfDigits_lt_top d
    (polynomiallyBounded_iff_le.mpr ⟨1, 2, fun n => by simp⟩)

/-- Boundary witness: `expectedCostWith` evaluates any caller-supplied weight series, so the zero
weight has cost `0` for every digit sequence `d` regardless of computability. -/
example (d : ℕ → Bool) :
    (coinOfDigits d).expectedCostWith (PMF.uniformOfFintype Bool) (fun _ => 0) = 0 := by
  simp [expectedCostWith_coinOfDigits]

end Cslib.Tests.BiasedCoinSamplers
