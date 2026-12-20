/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Divisors
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# A divisor-sum recurrence for restricted partitions

Let `p_S(n)` be the number of partitions of `n` into parts satisfying a predicate `S`, and
`σ_S(k) = ∑_{d ∣ k, S d} d`. Then
`n p_S(n) = ∑_{k = 1}^{n} σ_S(k) p_S(n - k)`.

For `S = (¬ 3 ∣ ·)` this is the recurrence used in the elementary lower bound for 3-regular
partitions (`Cslib.ForMathlib.Nat.Partition.AndrewsConjecture`). The proof takes the logarithmic
derivative of the generating function: `X G' = G ∑_{S d} d X^d / (1 - X^d)` for the finite products
`G = ∏_{i < k} restrictedFactor S i`.

## Main results

* `Cslib.ForMathlib.Nat.Partition.mul_card_restricted`: the recurrence.
-/

public section

open Finset PowerSeries Nat.Partition Cslib.ForMathlib.PowerSeries

namespace Cslib.ForMathlib.Nat.Partition

variable (p : ℕ → Prop) [DecidablePred p]

/-- The term `d X^d / (1 - X^d)` of the logarithmic derivative, for `d = i + 1` satisfying `p`. -/
private noncomputable def logTerm (i : ℕ) : ℚ⟦X⟧ :=
  if p (i + 1) then C ((i + 1 : ℕ) : ℚ) * X ^ (i + 1) * (1 - X ^ (i + 1))⁻¹ else 0

private theorem X_mul_derivative_restrictedFactor (i : ℕ) :
    X * d⁄dX (restrictedFactor p i) = restrictedFactor p i * logTerm p i := by
  rw [restrictedFactor_def, logTerm]
  split_ifs
  · rw [derivative_inv', map_sub, derivative_one, derivative_X_pow, Nat.add_sub_cancel]
    ring
  · rw [derivative_one, mul_zero, mul_zero]

private theorem X_mul_derivative_prod (k : ℕ) :
    X * d⁄dX (∏ i ∈ range k, restrictedFactor p i) =
      (∏ i ∈ range k, restrictedFactor p i) * ∑ i ∈ range k, logTerm p i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination restrictedFactor p k * ih +
      (∏ i ∈ range k, restrictedFactor p i) * X_mul_derivative_restrictedFactor p k

private theorem coeff_logTerm (i b : ℕ) :
    coeff b (logTerm p i) = if p (i + 1) ∧ (i + 1) ∣ b ∧ b ≠ 0 then ((i + 1 : ℕ) : ℚ) else 0 := by
  unfold logTerm
  by_cases hp : p (i + 1)
  · rw [ite_eq_left hp, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hib : i + 1 ≤ b
    · have hd : (i + 1) ∣ b - (i + 1) ↔ (i + 1) ∣ b :=
        ⟨fun h => by simpa [Nat.sub_add_cancel hib] using Nat.dvd_add h (dvd_refl (i + 1)),
          fun h => Nat.dvd_sub h (dvd_refl _)⟩
      rw [ite_eq_left hib, coeff_inv_one_sub_X_pow (Nat.succ_pos i)]
      by_cases h : (i + 1) ∣ b
      · rw [ite_eq_left (hd.mpr h), ite_eq_left ⟨hp, h, by omega⟩, mul_one]
      · rw [ite_eq_right fun h' => h (hd.mp h'), ite_eq_right fun h' => h h'.2.1, mul_zero]
    · rw [ite_eq_right hib, mul_zero,
        ite_eq_right fun h => hib (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1)]
  · rw [ite_eq_right hp, map_zero, ite_eq_right fun h => hp h.1]

private theorem coeff_sum_logTerm {k b : ℕ} (hb : b ≤ k) :
    coeff b (∑ i ∈ range k, logTerm p i) = ∑ d ∈ b.divisors with p d, (d : ℚ) := by
  let g : ℕ → ℚ := fun d => if p d ∧ d ∣ b ∧ b ≠ 0 then (d : ℚ) else 0
  have hsum : ∑ i ∈ range k, coeff b (logTerm p i) = ∑ d ∈ range (k + 1), g d := by
    rw [sum_range_succ']
    simp [g, coeff_logTerm]
  rw [map_sum, hsum, sum_filter]
  refine (sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm.trans (sum_congr rfl fun d hd => ?_)
  · have := Nat.divisor_le hd
    rw [mem_range]
    omega
  · simp only [Nat.mem_divisors, not_and_or] at hd
    simp only [g]
    split_ifs with h
    · tauto
    · rfl
  · rw [Nat.mem_divisors] at hd
    simp only [g, hd, ne_eq, not_false_eq_true, and_true]

/-- **Divisor-sum recurrence** for partitions into parts satisfying `p`:
`n p(n) = ∑_{k = 1}^{n} σ(k) p(n - k)`, where `σ(k)` is the sum of the divisors of `k` that
satisfy `p`. -/
theorem mul_card_restricted (n : ℕ) :
    n * #(restricted n p) =
      ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with p d, d) * #(restricted (n - k) p) := by
  have h := congrArg (coeff n) (X_mul_derivative_prod p n)
  rcases n with _ | n
  · simp
  rw [coeff_succ_X_mul, coeff_derivative, coeff_prod_restrictedFactor,
    mul_comm (∏ i ∈ range (n + 1), restrictedFactor p i), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i _ * coeff j _), sum_range_succ',
    coeff_sum_logTerm p (Nat.zero_le _), Nat.divisors_zero, filter_empty, sum_empty, zero_mul,
    add_zero, ← card_restricted_eq_restrictedCount] at h
  have hI : Icc 1 (n + 1) = (range (n + 1)).map (addRightEmbedding 1) := by
    ext k
    simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · exact fun hk => ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have key : ∀ i ∈ range (n + 1), coeff (i + 1) (∑ j ∈ range (n + 1), logTerm p j) *
      coeff (n + 1 - (i + 1)) (∏ j ∈ range (n + 1), restrictedFactor p j) =
      (((∑ d ∈ (i + 1).divisors with p d, d) * #(restricted (n + 1 - (i + 1)) p) : ℕ) : ℚ) := by
    intro i hi
    rw [coeff_sum_logTerm p (by simpa using hi), coeff_prod_restrictedFactor,
      ← card_restricted_eq_restrictedCount_of_le p (by omega)]
    push_cast
    rfl
  rw [sum_congr rfl key, ← Nat.cast_sum] at h
  rw [hI, sum_map]
  simp only [addRightEmbedding_apply]
  have h' : (((n + 1) * #(restricted (n + 1) p) : ℕ) : ℚ) = ((∑ x ∈ range (n + 1),
      (∑ d ∈ (x + 1).divisors with p d, d) * #(restricted (n + 1 - (x + 1)) p) : ℕ) : ℚ) := by
    rw [← h]
    push_cast
    ring
  exact_mod_cast h'

end Cslib.ForMathlib.Nat.Partition
