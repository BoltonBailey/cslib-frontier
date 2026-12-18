/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Complex/LogBounds.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Logarithm truncation and tail bounds for Weierstrass products

This file develops the finite truncation `Cslib.ForMathlib.Complex.partialLogSum` and infinite tail
`Cslib.ForMathlib.Complex.logTail` of the power series `-log (1 - z) = ∑_{k=1}^∞ z^k / k` on the
open unit disk, reusing Mathlib's `Complex.logTaylor`, `Complex.hasDerivAt_logTaylor`,
`Complex.hasSum_taylorSeries_neg_log'`, and `Complex.norm_log_one_sub_inv_add_logTaylor_neg_le` in
`Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`).

## Main definitions

* `Cslib.ForMathlib.Complex.partialLogSum`: the finite truncation `∑_{k=1}^m z^k / k`, defined
  directly as `-Complex.logTaylor (m + 1) (-z)`.
* `Cslib.ForMathlib.Complex.logTail`: the remainder `∑_{k>m} z^k / k` as a `tsum`.

## Main results

* `Cslib.ForMathlib.Complex.hasDerivAt_partialLogSum`: derivative of the finite truncation.
* `Cslib.ForMathlib.Complex.norm_partialLogSum_le_nat_mul_max_one_norm_pow`: norm bound for
  `partialLogSum m z` on all of `ℂ`.
* `Cslib.ForMathlib.Complex.hasSum_logTail`: shifted tail sum identity on `‖z‖ < 1`.
* `Cslib.ForMathlib.Complex.norm_logTail_le`: bound on `‖logTail m z‖` for `‖z‖ < 1`.
* `Cslib.ForMathlib.Complex.neg_log_one_sub_eq_partialLogSum_add_logTail`: decomposition
  `-log (1 - z) = partialLogSum m z + logTail m z` on `‖z‖ < 1`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Finset

namespace Cslib.ForMathlib.Complex

/-- The finite truncation `∑_{k=1}^m z^k / k` of `-log (1 - z)`, realized via Mathlib's
`Complex.logTaylor`. -/
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -Complex.logTaylor (m + 1) (-z)

/-- At `m = 0`, the truncated logarithm sum vanishes identically. -/
@[simp]
theorem partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, Complex.logTaylor_succ, Complex.logTaylor_zero]

/-- At `z = 0`, every truncated logarithm sum vanishes. -/
@[simp]
theorem partialLogSum_at_zero (m : ℕ) : partialLogSum m 0 = 0 := by
  simp [partialLogSum, Complex.logTaylor_at_zero]

/-- Recurrence for `partialLogSum` under incrementing the truncation degree. -/
theorem partialLogSum_succ (m : ℕ) (z : ℂ) :
    partialLogSum (m + 1) z = partialLogSum m z + z ^ (m + 1) / (m + 1) := by
  rw [partialLogSum, partialLogSum, Complex.logTaylor_succ, Pi.add_apply, neg_add]
  congr 1
  rw [pow_succ', mul_assoc, ← mul_pow]
  push_cast
  simp [neg_div]

/-- At `m = 1`, `partialLogSum 1 z = z`. -/
@[simp]
theorem partialLogSum_one (z : ℂ) : partialLogSum 1 z = z := by
  simp [partialLogSum_succ]

/-- Explicit finite-sum formula `∑_{k=1}^m z^k / k` for `partialLogSum m z`. -/
theorem partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero => simp
  | succ m hm => rw [partialLogSum_succ, hm, Finset.sum_range_succ]

/-- Derivative of the truncated logarithm series `partialLogSum m`, derived from Mathlib's
`Complex.hasDerivAt_logTaylor`. -/
theorem hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  refine (((Complex.hasDerivAt_logTaylor m (-z)).comp z
    (hasDerivAt_id z).neg).neg).congr_deriv ?_
  simp [← mul_pow]

/-- Each truncated logarithm sum `partialLogSum m` is entire. -/
@[fun_prop]
theorem differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (partialLogSum m) := fun z =>
  (hasDerivAt_partialLogSum m z).differentiableAt

/-- Coarse norm bound for `partialLogSum m z` valid across all of `ℂ`. -/
theorem norm_partialLogSum_le_nat_mul_max_one_norm_pow (m : ℕ) (z : ℂ) :
    ‖partialLogSum m z‖ ≤ (m : ℝ) * max 1 (‖z‖ ^ m) := by
  rw [partialLogSum_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range m, ‖z ^ (k + 1) / ((k : ℂ) + 1)‖
      ≤ ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_div, norm_pow]
        have hdenom : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1)
        have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
        have hk_le : k + 1 ≤ m := Nat.succ_le_iff.2 (Finset.mem_range.1 hk)
        have hpow : ‖z‖ ^ (k + 1) ≤ max 1 (‖z‖ ^ m) := by
          by_cases hz1 : ‖z‖ ≤ 1
          · exact (pow_le_one₀ (norm_nonneg z) hz1).trans (le_max_left _ _)
          · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hz1)) hk_le).trans (le_max_right _ _)
        rw [hdenom]
        exact (div_le_self (pow_nonneg (norm_nonneg z) _) h1).trans hpow
    _ = (m : ℝ) * max 1 (‖z‖ ^ m) := by simp

/-- The logarithm series tail `∑_{k=0}^∞ z^(m+1+k) / (m+1+k)`. -/
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)

/-- Defining infinite-sum formula for `logTail m z`. -/
theorem logTail_eq_tsum (m : ℕ) (z : ℂ) :
    logTail m z = ∑' k, z ^ (m + 1 + k) / (m + 1 + k) := by
  unfold logTail
  rfl

/-- On the open unit disk, the tail series of `-log (1 - z)` sums to
`-log (1 - z) - partialLogSum m z`. -/
theorem hasSum_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    HasSum (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ))
      (-Complex.log (1 - z) - partialLogSum m z) := by
  have hshift := (hasSum_nat_add_iff' m).2 (Complex.hasSum_taylorSeries_neg_log' hz)
  rw [← partialLogSum_eq_sum] at hshift
  refine hshift.congr_fun fun k => ?_
  have hidx : k + m + 1 = m + 1 + k := by omega
  rw [hidx]
  simp [Nat.cast_add, add_assoc, add_comm, add_left_comm]

/-- On the open unit disk, the tail series of `-log (1 - z)` is summable. -/
theorem summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) :=
  (hasSum_logTail hz m).summable

/-- Decomposition of `-log (1 - z)` into `partialLogSum m z + logTail m z` for `‖z‖ < 1`. -/
theorem neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -Complex.log (1 - z) = partialLogSum m z + logTail m z := by
  rw [logTail_eq_tsum, (hasSum_logTail hz m).tsum_eq, add_sub_cancel]

/-- Sharp tail bound `‖logTail m z‖ ≤ ‖z‖^(m+1) * (1 - ‖z‖)⁻¹ / (m + 1)` for `‖z‖ < 1`,
obtained from Mathlib's `Complex.norm_log_one_sub_inv_add_logTaylor_neg_le`. -/
theorem norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ / (m + 1) := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz)
  have hlog_inv : Complex.log (1 - z)⁻¹ = -Complex.log (1 - z) :=
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)
  have htail : logTail m z = Complex.log (1 - z)⁻¹ + Complex.logTaylor (m + 1) (-z) := by
    rw [logTail_eq_tsum, (hasSum_logTail hz m).tsum_eq, hlog_inv, partialLogSum]
    ring
  rw [htail]
  exact Complex.norm_log_one_sub_inv_add_logTaylor_neg_le m hz

/-- Bound on `logTail m z` on the closed disk `‖z‖ ≤ 1 / 2`. -/
theorem norm_logTail_le_two_mul_norm_pow_div {z : ℂ} (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) / (m + 1) := by
  have hz : ‖z‖ < 1 := lt_of_le_of_lt hzhalf (by norm_num)
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc ‖logTail m z‖
      ≤ ‖z‖ ^ (m + 1) * (1 - ‖z‖)⁻¹ / (m + 1) := norm_logTail_le hz m
    _ ≤ ‖z‖ ^ (m + 1) * 2 / (m + 1) := by gcongr
    _ = 2 * ‖z‖ ^ (m + 1) / (m + 1) := by ring

private example (z : ℂ) : partialLogSum 0 z = 0 := by simp
private example (z : ℂ) : partialLogSum 1 z = z := by simp

end Cslib.ForMathlib.Complex
