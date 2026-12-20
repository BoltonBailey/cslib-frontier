/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Partition.Basis
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsFinite
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsLower
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsUpper
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Andrews' conjecture on 3-regular and basis partitions

Andrews [Andrews2021, §6, p. 80] conjectured that the number `p₃(n)` of partitions of `n` with no
part divisible by `3` is at least the number `B(n)` of basis partitions of `n`, with strict
inequality for `n > 3`. The difference `p₃(n) - B(n)` is [OEISA350636]. This file states the
conjecture and proves it.

In this library `p₃(n)` is `#(Nat.Partition.restricted n (¬ 3 ∣ ·))`, Mathlib's count of partitions
of `n` into parts satisfying a predicate, whose generating function is
`Nat.Partition.hasProd_powerSeriesMk_card_restricted`. `B(n)` is
`#(Cslib.ForMathlib.Nat.Partition.basisPartitions n)`, with generating function
`Cslib.ForMathlib.Nat.Partition.hasSum_basisPartitions`. Both counts can be evaluated by the kernel
through `Cslib.ForMathlib.Nat.Partition.card_restricted_eq_restrictedCount` and
`Cslib.ForMathlib.Nat.Partition.card_basisPartitions`.

The proof has three parts:

* for `n < 10⁴` the kernel compares the two counts
  (`Cslib.ForMathlib.Nat.Partition.andrews_of_lt_ten_thousand`);
* `e^(103/50 · √n) ≤ 403 p₃(n)` for every `n`, by strong induction on the recurrence
  `n p₃(n) = ∑_{k ≤ n} σ(k) p₃(n - k)`, where `σ(k)` is the sum of the divisors of `k` not
  divisible by `3` (`Cslib.ForMathlib.Nat.Partition.exp_le_card_restricted`);
* `B(n) ≤ e^(nt + ψ̄/t) (β + √(6π / (5t)))` for `0 < t ≤ 1`, with `ψ̄ = 4843/5000` and
  `β = 1707/707`, from the generating function
  (`Cslib.ForMathlib.Nat.Partition.card_basisPartitions_le`).

For `n ≥ 10⁴`, write `y = √n` and take `t = (123/125) / y`: the upper bound for `B(n)` becomes
`e^(c y) (β + √(6π / (5t)))` with `c = 242107/123000 < 103/50`, and `403` times it is below
`e^(103/50 · y)`.

## Main definitions

* `Cslib.ForMathlib.Nat.Partition.AndrewsConjecture`: the statement of the conjecture.

## Main results

* `Cslib.ForMathlib.Nat.Partition.card_basisPartitions_le_card_restricted`: `B(n) ≤ p₃(n)` for
  every `n`.
* `Cslib.ForMathlib.Nat.Partition.card_basisPartitions_lt_card_restricted`: `B(n) < p₃(n)` for
  `n > 3`.
* `Cslib.ForMathlib.Nat.Partition.andrewsConjecture`: the conjecture holds.

## References

* [G. E. Andrews, *Partition identities for two-color partitions*][Andrews2021]
* [J. M. Nolan, C. D. Savage, H. S. Wilf, *Basis partitions*][NolanSavageWilf1998]
* [OEIS, *Number of basis partitions (or basic partitions) of n*][OEISA066447]
* [OEIS, entry A350636][OEISA350636]
-/

public section

open Finset Real Nat.Partition

namespace Cslib.ForMathlib.Nat.Partition

/-- **Andrews' conjecture** [Andrews2021, §6, Conjecture, p. 80]: for every `n`, the number of
partitions of `n` with no part divisible by `3` is at least the number of basis partitions of `n`
(`Cslib.ForMathlib.Nat.Partition.basisPartitions`), and strictly greater when `n > 3`.

Andrews does not define basis partitions; he uses only their generating function
[Andrews2021, eq. (3.6), p. 76], which he attributes to [NolanSavageWilf1998]. Here basis
partitions follow the definition `Cslib.ForMathlib.Nat.Partition.IsBasis` of
[NolanSavageWilf1998, §1], and `Cslib.ForMathlib.Nat.Partition.hasSum_basisPartitions` proves that
their generating function is eq. (3.6). The conjecture is proved as
`Cslib.ForMathlib.Nat.Partition.andrewsConjecture`. -/
@[expose] def AndrewsConjecture : Prop :=
  ∀ n : ℕ, #(basisPartitions n) ≤ #(restricted n (¬ 3 ∣ ·)) ∧
    (3 < n → #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)))

/-- `e^(γ y) ≥ 9400 (1 + γ (y - 100))` for `γ = 103/50 - 242107/123000 = 11273/123000`. -/
private theorem le_exp_gap (y : ℝ) (hy : 100 ≤ y) :
    9400 * (1 + 11273 / 123000 * (y - 100)) ≤ exp (11273 / 123000 * y) := by
  have h1 : (1433 / 1230 : ℝ) ≤ exp (203 / 1230) := by
    linarith [Real.add_one_le_exp (203 / 1230 : ℝ)]
  have h2 : 1 + 11273 / 123000 * (y - 100) ≤ exp (11273 / 123000 * (y - 100)) := by
    linarith [Real.add_one_le_exp (11273 / 123000 * (y - 100))]
  have hmul : (9400 : ℝ) ≤ 2.7182818283 ^ 9 * (1433 / 1230) := by norm_num
  real_log [Real.exp_one_gt_d9, h1, h2, hmul]

/-- The conjecture's strict inequality for `n ≥ 10⁴`, from `exp_le_card_restricted` and
`card_basisPartitions_le` at `t = (123/125) / √n`. -/
private theorem card_basisPartitions_lt_of_ten_thousand_le {n : ℕ} (hn : 10000 ≤ n) :
    #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)) := by
  have hn' : (100 : ℝ) ^ 2 ≤ n := by exact_mod_cast (show 100 ^ 2 ≤ n by omega)
  set y := √(n : ℝ)
  have hyy : y ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hy : 100 ≤ y := Real.le_sqrt_of_sq_le hn'
  have hy0 : 0 < y := by linarith
  have ht0 : 0 < 123 / 125 / y := by positivity
  have hB := card_basisPartitions_le ht0 ((div_le_one hy0).mpr (by linarith)) n
  rw [show (n : ℝ) * (123 / 125 / y) + 4843 / 5000 / (123 / 125 / y) = 242107 / 123000 * y by
    rw [← hyy]; field_simp; ring] at hB
  have hs : √(6 * π / (5 * (123 / 125 / y))) ≤ 1958 / 1000 * (5 + y / 20) := by
    have hπ : 50 / 41 * π ≤ (1958 / 1000) ^ 2 := by linarith [Real.pi_lt_d4]
    have h2 : √y ≤ 5 + y / 20 := by nlinarith [Real.sq_sqrt hy0.le, sq_nonneg (√y - 10)]
    have hpi0 := Real.pi_pos
    real_log [hπ, h2]
  have hE0 : 0 < exp (242107 / 123000 * y) := exp_pos _
  have hP : exp (103 / 50 * y) ≤ 403 * #(restricted n (¬ 3 ∣ ·)) := exp_le_card_restricted n
  rw [show 103 / 50 * y = 242107 / 123000 * y + 11273 / 123000 * y by ring, exp_add] at hP
  have hkey : 403 * (1707 / 707 + 1958 / 1000 * (5 + y / 20)) <
      9400 * (1 + 11273 / 123000 * (y - 100)) := by nlinarith
  have hlt : (#(basisPartitions n) : ℝ) < #(restricted n (¬ 3 ∣ ·)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hE0.le, mul_lt_mul_of_pos_left hkey hE0,
      mul_le_mul_of_nonneg_left (le_exp_gap y hy) hE0.le]
  exact_mod_cast hlt

/-- For `n > 3`, there are more partitions of `n` with no part divisible by `3` than basis
partitions of `n`: the strict half of `AndrewsConjecture`. -/
theorem card_basisPartitions_lt_card_restricted {n : ℕ} (hn : 3 < n) :
    #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)) := by
  rcases lt_or_ge n 10000 with h | h
  · exact (andrews_of_lt_ten_thousand h).2 hn
  · exact card_basisPartitions_lt_of_ten_thousand_le h

/-- There are at least as many partitions of `n` with no part divisible by `3` as basis partitions
of `n`: the first half of `AndrewsConjecture`. -/
theorem card_basisPartitions_le_card_restricted (n : ℕ) :
    #(basisPartitions n) ≤ #(restricted n (¬ 3 ∣ ·)) := by
  rcases lt_or_ge n 10000 with h | h
  · exact (andrews_of_lt_ten_thousand h).1
  · exact (card_basisPartitions_lt_of_ten_thousand_le h).le

/-- **Andrews' conjecture holds**: for every `n`, the number of partitions of `n` with no part
divisible by `3` is at least the number of basis partitions of `n`, and strictly greater when
`n > 3`. -/
theorem andrewsConjecture : AndrewsConjecture := fun n =>
  ⟨card_basisPartitions_le_card_restricted n, card_basisPartitions_lt_card_restricted⟩

end Cslib.ForMathlib.Nat.Partition
