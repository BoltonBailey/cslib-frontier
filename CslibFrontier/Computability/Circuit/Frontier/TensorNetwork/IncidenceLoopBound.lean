/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.SqrtLog
import Mathlib.Tactic.Ring

/-!
# Time for the outer loop over degree arrays

For a linear degree cap, the binary logarithm of the number of degree arrays is
`O(√n log n)`: there are `⌈n^(1/4)⌉²` blocks and each degree has at most `K + 1` values.
For sufficiently large `n` this fits even the smaller scale `n / √log n`.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.exists_arrayCount_le` bounds the full degree-array
  loop by `2 ^ O(n / √log n)` for a linear cap.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.ForMathlib.Nat (ceilQuarter ceilQuarter_pow_four_le)

/-- The loop over all degree arrays with a linear cap fits into the exponential factor of
the contraction algorithm. -/
theorem exists_arrayCount_le (c : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K ≤ c * n,
    arrayCount K n ≤ 2 ^ (4 * (c + 2) * n / Nat.sqrt (Nat.log 2 n)) := by
  obtain ⟨n₀, ht⟩ := Filter.eventually_atTop.mp ((Nat.tendsto_log_atTop one_lt_two).eventually
    (Nat.eventually_mul_add_one_pow_le_pow 1 3 one_lt_two))
  refine ⟨max 2 n₀, fun n hn K hK => ?_⟩
  let t := Nat.log 2 n
  let J := ceilQuarter n
  have hn₂ : 2 ≤ n := by omega
  have hcube : (t + 1) ^ 3 ≤ n := (by simpa [t] using ht n (by omega) :
      (t + 1) ^ 3 ≤ 2 ^ t).trans (Nat.pow_log_le_self 2 (by omega))
  have hsq : ((J * J * (t + 1)) * t.sqrt) ^ 2 ≤ (4 * n) ^ 2 := by
    calc
      _ = J ^ 4 * ((t + 1) ^ 2 * t.sqrt ^ 2) := by ring
      _ ≤ (16 * n) * ((t + 1) ^ 2 * (t + 1)) := by
        gcongr
        · exact ceilQuarter_pow_four_le (by omega)
        · exact (Nat.sqrt_le' _).trans (Nat.le_succ _)
      _ = (16 * n) * (t + 1) ^ 3 := by ring
      _ ≤ 16 * n * n := Nat.mul_le_mul_left _ hcube
      _ = (4 * n) ^ 2 := by ring
  have hsmall := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hbase : K + 1 ≤ 2 ^ ((c + 2) * (t + 1)) := by
    calc
      _ ≤ (c + 1) * (n + 1) := by nlinarith
      _ ≤ 2 ^ (c + 1) * 2 ^ (t + 1) := Nat.mul_le_mul (Nat.lt_two_pow_self.le)
          (Nat.lt_pow_succ_log_self one_lt_two n)
      _ = 2 ^ ((c + 1) + (t + 1)) := (pow_add ..).symm
      _ ≤ 2 ^ ((c + 2) * (t + 1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    arrayCount K n ≤ (2 ^ ((c + 2) * (t + 1))) ^ (J * J) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (((c + 2) * (t + 1)) * (J * J)) := (pow_mul ..).symm
    _ ≤ 2 ^ (4 * (c + 2) * n / t.sqrt) := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (Nat.one_le_sqrt_log_two hn₂)).mpr
      calc
        _ = (c + 2) * (J * J * (t + 1) * t.sqrt) := by ring
        _ ≤ (c + 2) * (4 * n) := Nat.mul_le_mul_left _ hsmall
        _ = 4 * (c + 2) * n := by ring

end Cslib.Circuits.Frontier.IncidenceNetwork
