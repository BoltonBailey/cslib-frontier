/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT

/-!
# Fixed-power lower bounds for gap Max-3SAT

Under deterministic or randomized SH, the encoded arithmetic PCP reduction rules out time
with exponent power below a fixed positive threshold in the output clause count. The
reduction preserves the promise and incurs polynomial clause growth. The time bounds allow
a polynomial factor in the actual encoding length.

## Main results

* `Cslib.Complexity.exists_gapThreeSAT_power_lower_bounds`: fixed-power bounds for zero-error
  and bounded-error solvers under the corresponding satisfiability hypotheses.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem

/-- There is a positive integer `d` such that SH excludes zero-error solvers of the fixed
Max-3SAT gap at every positive power `p < 1 / d` of the clause count. Randomized SH excludes
two-sided bounded-error solvers at the same powers. The threshold comes from the polynomial
clause growth of the encoded arithmetic PCP reduction. -/
theorem exists_gapThreeSAT_power_lower_bounds :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
        encCNF ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
        encCNF ErrorModel.bounded List.length p) := by
  obtain ⟨f, C, d, hf, hyes, hno, hlen⟩ := exists_polynomial_clause_reduction_SAT_GapThreeSAT
  let μ (φ : CNF ℕ) := φ.numVars + φ.length + φ.vars.length
  have hsize (φ : CNF ℕ) :
      ((f φ).length + 1 : ℝ) ≤ (C + 1 : ℝ) * (μ φ + 1 : ℝ) ^ ((d + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hbase : φ.to3CNF.length + 1 ≤ μ φ + 1 := by
      dsimp only [μ]
      have := φ.length_to3CNF_le
      omega
    have hpow : (φ.to3CNF.length + 1) ^ d ≤ (μ φ + 1) ^ (d + 1) :=
      (Nat.pow_le_pow_left hbase d).trans (Nat.pow_le_pow_right (Nat.le_add_left _ _) (by omega))
    have hpos : 1 ≤ (μ φ + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hnat : (f φ).length + 1 ≤ (C + 1) * (μ φ + 1) ^ (d + 1) := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add ((hlen φ).trans (Nat.mul_le_mul_left C hpow)) hpos
    exact_mod_cast hnat
  refine ⟨d + 1, Nat.succ_pos _, fun p hp hp' => ⟨?_, ?_⟩⟩
  · intro hSH h
    apply hSH _ (mul_pos (by positivity) hp) hp'
    exact solvesWithErrorInPowerExpTime_deterministic_iff.mp
      (h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize (by positivity) hp.le)
  · intro hSH h
    apply hSH _ (mul_pos (by positivity) hp) hp'
    exact h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize (by positivity) hp.le

end Cslib.Complexity
