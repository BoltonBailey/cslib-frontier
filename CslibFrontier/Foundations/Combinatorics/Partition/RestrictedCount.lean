/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Counting restricted partitions by dynamic programming

`Cslib.ForMathlib.Nat.Partition.restrictedCount p k m` is the number of partitions of `m` into
parts that satisfy `p` and are at most `k`, computed by the recursion on `k` that multiplies the
generating function by one factor `1 / (1 - X ^ k)` at a time.
`Cslib.ForMathlib.Nat.Partition.card_restricted_eq_restrictedCount` identifies
`restrictedCount p n n` with the number of partitions of `n` into parts satisfying `p` (Mathlib's
`Nat.Partition.restricted`), so that values can be checked by kernel computation.

The proof reads the coefficient of `X ^ n` off Mathlib's product formula
`Nat.Partition.hasProd_powerSeriesMk_card_restricted`: every factor for a part larger than `n` is
`1` modulo `X ^ (n + 1)`.

## Main definitions

* `Cslib.ForMathlib.Nat.Partition.restrictedCount`: the dynamic-programming count.
* `Cslib.ForMathlib.Nat.Partition.restrictedFactor`: the factor `1 / (1 - X ^ (i + 1))` of the
  generating function.

## Main results

* `Cslib.ForMathlib.PowerSeries.coeff_inv_one_sub_X_pow`: the coefficients of `1 / (1 - X ^ k)`.
* `Cslib.ForMathlib.PowerSeries.inv_one_sub_X_pow_eq_tsum`:
  `(1 - X ^ (i + 1))⁻¹ = ∑' j, X ^ ((i + 1) * j)` in the formal power series topology.
* `Cslib.ForMathlib.PowerSeries.coeff_mul_of_X_pow_dvd_sub_one`: a factor that is `1` modulo
  `X ^ (n + 1)` does not change the coefficient of `X ^ n`.
* `Cslib.ForMathlib.Nat.Partition.coeff_prod_restrictedFactor`: `restrictedCount` reads
  coefficients of the product.
* `Cslib.ForMathlib.Nat.Partition.card_restricted_eq_restrictedCount`: the count is correct
  (`card_restricted_eq_restrictedCount_of_le` for any bound `k ≥ n` on the parts).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Cslib.ForMathlib.PowerSeries

/-- The coefficients of `1 / (1 - X ^ k)` are `1` at the multiples of `k` and `0` elsewhere. -/
theorem coeff_inv_one_sub_X_pow {K : Type*} [Field K] {k : ℕ} (hk : 0 < k) (j : ℕ) :
    coeff j ((1 - X ^ k : K⟦X⟧)⁻¹) = if k ∣ j then 1 else 0 := by
  have h0 : constantCoeff (1 - X ^ k : K⟦X⟧) ≠ 0 := by simp [hk.ne']
  suffices (1 - X ^ k : K⟦X⟧)⁻¹ = mk fun j => if k ∣ j then 1 else 0 by rw [this, coeff_mk]
  refine (inv_eq_iff_mul_eq_one h0).mpr (ext fun i => ?_)
  rw [mul_sub, mul_one, map_sub, mul_comm, coeff_X_pow_mul', coeff_mk, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hk.ne']
  by_cases hki : k ≤ i
  · have hdvd : k ∣ i - k ↔ k ∣ i :=
      ⟨fun h => by simpa [Nat.sub_add_cancel hki] using Nat.dvd_add h (dvd_refl k),
        fun h => Nat.dvd_sub h (dvd_refl k)⟩
    rw [ite_eq_left hki, ite_eq_right hi.ne']
    by_cases h : k ∣ i <;> simp [h, hdvd]
  · rw [ite_eq_right hki, ite_eq_right hi.ne', ite_eq_right fun h => hki (Nat.le_of_dvd hi h),
      sub_zero]

/-- In `K⟦X⟧` with the formal power series topology over a discrete field `K`,
`(1 - X ^ (i + 1))⁻¹ = ∑' j, X ^ ((i + 1) * j)`. -/
theorem inv_one_sub_X_pow_eq_tsum {K : Type*} [TopologicalSpace K] [DiscreteTopology K] [Field K]
    (i : ℕ) :
    (1 - X ^ (i + 1) : K⟦X⟧)⁻¹ = ∑' j : ℕ, X ^ ((i + 1) * j) := by
  have h0 : constantCoeff (1 - X ^ (i + 1) : K⟦X⟧) ≠ 0 := by simp
  refine ((eq_inv_iff_mul_eq_one h0).mpr ?_).symm
  simp_rw [pow_mul]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

end Cslib.ForMathlib.PowerSeries

open Nat.Partition Cslib.ForMathlib.PowerSeries

namespace Cslib.ForMathlib.Nat.Partition

variable (p : ℕ → Prop) [DecidablePred p]

/-- `restrictedCount p k m` is the number of partitions of `m` into parts that satisfy `p` and are
at most `k` (`Cslib.ForMathlib.Nat.Partition.card_restricted_eq_restrictedCount` for `k = m`). A
partition into parts at most `k + 1` is one into parts at most `k` together with `j` cells of parts
equal to `k + 1`, where `k + 1` divides `j` and `j = 0` unless `p (k + 1)`. -/
@[expose] def restrictedCount : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ j ∈ range (m + 1),
      if (p (k + 1) ∧ (k + 1) ∣ j) ∨ j = 0 then restrictedCount k (m - j) else 0

/-- The factor `1 / (1 - X ^ (i + 1))` of the generating function of partitions into parts
satisfying `p`, or `1` when `i + 1` does not satisfy `p`. -/
noncomputable def restrictedFactor (i : ℕ) : ℚ⟦X⟧ := if p (i + 1) then (1 - X ^ (i + 1))⁻¹ else 1

theorem restrictedFactor_def (i : ℕ) :
    restrictedFactor p i = if p (i + 1) then (1 - X ^ (i + 1))⁻¹ else 1 := by
  rw [restrictedFactor]

private theorem coeff_factor (i j : ℕ) :
    coeff j (restrictedFactor p i) = if (p (i + 1) ∧ (i + 1) ∣ j) ∨ j = 0 then 1 else 0 := by
  unfold restrictedFactor
  split_ifs with hp h h
  · rw [coeff_inv_one_sub_X_pow (Nat.succ_pos i),
      ite_eq_left (h.elim And.right fun h => h ▸ dvd_zero _)]
  · simp_all [coeff_inv_one_sub_X_pow (Nat.succ_pos i)]
  · simp_all [coeff_one]
  · simp_all [coeff_one]

/-- `restrictedCount p k m` is the coefficient of `X ^ m` in `∏_{i < k} restrictedFactor p i`. -/
theorem coeff_prod_restrictedFactor (k m : ℕ) :
    coeff m (∏ i ∈ range k, restrictedFactor p i) = restrictedCount p k m := by
  induction k generalizing m with
  | zero => simp [restrictedCount, coeff_one]
  | succ k ih =>
    rw [prod_range_succ_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      restrictedCount, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_factor, ih]
    split_ifs <;> simp

/-- Multiplying by a series that is `1` modulo `X ^ (n + 1)` keeps the coefficient of `X ^ n`. -/
theorem _root_.Cslib.ForMathlib.PowerSeries.coeff_mul_of_X_pow_dvd_sub_one
    {R : Type*} [CommRing R] {A B : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ B - 1) :
    coeff n (A * B) = coeff n A := by
  obtain ⟨C, hC⟩ := h
  have : A * B = A + X ^ (n + 1) * (A * C) := by
    rw [← mul_left_comm, ← hC]
    ring
  rw [this, map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

private theorem X_pow_dvd_restrictedFactor_sub_one {n i : ℕ} (hi : n ≤ i) :
    X ^ (n + 1) ∣ restrictedFactor p i - 1 := by
  unfold restrictedFactor
  split_ifs
  · have h0 : constantCoeff (1 - X ^ (i + 1) : ℚ⟦X⟧) ≠ 0 := by simp
    have : (1 - X ^ (i + 1) : ℚ⟦X⟧)⁻¹ - 1 = X ^ (i + 1) * (1 - X ^ (i + 1))⁻¹ := by
      have := PowerSeries.inv_mul_cancel _ h0
      linear_combination this
    rw [this]
    exact (pow_dvd_pow X (by omega)).mul_right _
  · simp

/-- The number of partitions of `n` into parts satisfying `p` is `restrictedCount p k n` for every
`k ≥ n`: parts larger than `n` cannot occur. -/
theorem card_restricted_eq_restrictedCount_of_le {n k : ℕ} (hnk : n ≤ k) :
    #(restricted n p) = restrictedCount p k n := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have hlim : HasProd (restrictedFactor p) (PowerSeries.mk fun n => (#(restricted n p) : ℚ)) := by
    convert hasProd_powerSeriesMk_card_restricted ℚ p using 1
    ext1 i
    unfold restrictedFactor
    split_ifs
    exacts [Cslib.ForMathlib.PowerSeries.inv_one_sub_X_pow_eq_tsum i, rfl]
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hlim
  have hconst : Filter.Tendsto (fun s => coeff n (∏ i ∈ s, restrictedFactor p i)) Filter.atTop
      (nhds (coeff n (∏ i ∈ range k, restrictedFactor p i))) := by
    refine tendsto_atTop_of_eventually_const fun s (hs : s ≥ range k) => ?_
    rw [← prod_sdiff hs, mul_comm, coeff_mul_of_X_pow_dvd_sub_one]
    refine prod_induction _ (fun g => X ^ (n + 1) ∣ g - 1) (fun a b ha hb => ?_) (by simp)
      fun i hi => X_pow_dvd_restrictedFactor_sub_one p
        (hnk.trans (by simpa using (mem_sdiff.mp hi).2))
    have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [this]
    exact (ha.mul_right b).add hb
  have := tendsto_nhds_unique (hlim n) hconst
  rw [coeff_mk, coeff_prod_restrictedFactor] at this
  exact_mod_cast this

/-- The number of partitions of `n` into parts satisfying `p` is `restrictedCount p n n`. -/
theorem card_restricted_eq_restrictedCount (n : ℕ) :
    #(restricted n p) = restrictedCount p n n :=
  card_restricted_eq_restrictedCount_of_le p le_rfl

end Cslib.ForMathlib.Nat.Partition
