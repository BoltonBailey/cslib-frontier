/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib.NumberTheory.ModularForms.JacobiTheta`)

public import CslibFrontier.Init
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import CslibFrontier.Foundations.Combinatorics.GaussianBinomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi's Triple Product Identity and Theta Product Factorizations

Formalizes Jacobi's triple product identity for `q z : ℂ` with `‖q‖ < 1` and `z ≠ 0`, deduces
the infinite product factorizations and nonvanishing of `theta3` and `theta4`, and gives bridges
to Mathlib's `jacobiTheta` and `jacobiTheta₂`.

The proof of `jacobiTripleProduct_hasProd` rewrites each finite partial product as a single
`q ^ 2`-geometric product of length `2 * N`, applies the finite `q`-binomial theorem
(`Cslib.prod_one_add_mul_pow_eq_sum_gaussBinom`) together with the `q`-Pochhammer identity derived
from `Cslib.geom_sum_mul_gaussBinom` and `geom_sum_mul_neg`, and passes to `N → ∞` via Tannery's
dominated convergence theorem (`tendsto_tsum_of_dominated_convergence`).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.theta3`: the Jacobi theta constant `∑' k : ℤ, q ^ (k ^ 2)`.
* `Cslib.ForMathlib.NumberTheory.theta4`: the alternating Jacobi theta constant
  `∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.summable_pow_sq_mul_zpow`: unconditional summability (equivalent
  to absolute convergence in `ℂ`) of `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` for `‖q‖ < 1`.
* `Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_hasProd` and
  `Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_tsum`: Jacobi's triple product identity for
  `‖q‖ < 1` and `z ≠ 0`.
* `Cslib.ForMathlib.NumberTheory.theta3_hasProd` and
  `Cslib.ForMathlib.NumberTheory.theta4_hasProd`: infinite product factorizations for `theta3` and
  `theta4`.
* `Cslib.ForMathlib.NumberTheory.theta3_ne_zero` and
  `Cslib.ForMathlib.NumberTheory.theta4_ne_zero`: nonvanishing of `theta3` and `theta4` on
  `‖q‖ < 1`.
* `Cslib.ForMathlib.NumberTheory.jacobiTheta_hasProd` and
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_hasProd`: infinite product factorizations for
  Mathlib's `jacobiTheta` and `jacobiTheta₂` on `0 < τ.im`.

## Interface and bridge lemmas

* `Cslib.ForMathlib.NumberTheory.theta3_neg`, `Cslib.ForMathlib.NumberTheory.theta4_neg`,
  `Cslib.ForMathlib.NumberTheory.theta3_zero`, `Cslib.ForMathlib.NumberTheory.theta4_zero`,
  `Cslib.ForMathlib.NumberTheory.theta3_eq_one_add_two_mul_tsum`,
  `Cslib.ForMathlib.NumberTheory.theta3_ofReal_re`, and
  `Cslib.ForMathlib.NumberTheory.theta4_ofReal_re`: basic symmetries, boundary values, folded
  `ℕ`-series, and real-part projections for `theta3` and `theta4`.
* `Cslib.ForMathlib.NumberTheory.jacobiTheta_eq_theta3`,
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_eq_tsum`, and
  `Cslib.ForMathlib.NumberTheory.jacobiTheta₂_half_eq_theta4`: `tsum_congr` bridges to Mathlib's
  `jacobiTheta` and `jacobiTheta₂`.

## References

* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum* [Jacobi1829], §§63–64
  (§64 triple product identity; §63 eq. (1.) for `Θ`).
-/

public section

namespace Cslib.ForMathlib.NumberTheory

open Complex Filter Finset
open scoped BigOperators Topology

/-! ### Summability and multipliability preliminaries -/

private lemma summable_pow_sq_mul_pow {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c) :
    Summable fun n : ℕ => r ^ (n ^ 2) * c ^ n := by
  have hlim : Tendsto (fun K : ℕ => r ^ K * c) atTop (𝓝 (0 * c)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c
  rw [zero_mul] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hK0 : 0 ≤ r ^ K * c := mul_nonneg (pow_nonneg hr0 K) hc
  have hshift : Summable fun n : ℕ => r ^ ((n + K) ^ 2) * c ^ (n + K) := by
    refine (summable_geometric_of_lt_one hK0 hK).of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hc _)) fun n => ?_
    have hexp : K * (n + K) ≤ (n + K) ^ 2 := by nlinarith
    have hpow : r ^ ((n + K) ^ 2) ≤ (r ^ K) ^ (n + K) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr0 hr1.le hexp
    have hle : r ^ ((n + K) ^ 2) * c ^ (n + K) ≤ (r ^ K * c) ^ (n + K) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hc _)
    have hge : (r ^ K * c) ^ (n + K) ≤ (r ^ K * c) ^ n :=
      pow_le_pow_of_le_one hK0 hK.le (Nat.le_add_right n K)
    exact hle.trans hge
  exact (summable_nat_add_iff K).mp hshift

private lemma summable_norm_pow_sq_mul_zpow {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℤ => ‖q ^ (k ^ 2) * z ^ k‖ := by
  refine .of_nat_of_neg_add_one ?_ ?_
  · refine (summable_pow_sq_mul_pow (norm_nonneg q) hq (norm_nonneg z)).congr fun n => ?_
    have hsq : ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [norm_mul, hsq, zpow_natCast, zpow_natCast, norm_pow, norm_pow]
  · refine ((summable_nat_add_iff 1).mpr
        (summable_pow_sq_mul_pow (norm_nonneg q) hq (inv_nonneg.mpr (norm_nonneg z)))).congr
      fun n => ?_
    have hsq : ((-(n + 1 : ℤ)) ^ 2 : ℤ) = ((n + 1) ^ 2 : ℕ) := by push_cast; ring
    have hneg : -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [norm_mul, norm_zpow, norm_zpow, hsq, hneg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]

/-- Unconditional summability (equivalent to absolute convergence in `ℂ`) of the bilateral theta
series `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` on the open unit disk `‖q‖ < 1` (at `z = 0`, using Lean's
`0 ^ k = 0` convention for `k < 0`), deduced from summability of the norms
`‖q ^ (k ^ 2) * z ^ k‖`. -/
theorem summable_pow_sq_mul_zpow {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℤ => q ^ (k ^ 2) * z ^ k :=
  (summable_norm_pow_sq_mul_zpow hq).of_norm

private lemma summable_norm_const_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (k₀ s : ℕ)
    (hs : 0 < s) :
    Summable fun n : ℕ => ‖c * q ^ (s * n + k₀)‖ := by
  have hs_lt : ‖q‖ ^ s < 1 := pow_lt_one₀ (norm_nonneg q) hq hs.ne'
  have hg := (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) s) hs_lt).mul_left
    (‖c‖ * ‖q‖ ^ k₀)
  refine hg.congr fun n => ?_
  rw [norm_mul, norm_pow, pow_add, pow_mul]
  ring

private lemma multipliable_one_add_const_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (k₀ s : ℕ)
    (hs : 0 < s) :
    Multipliable fun n : ℕ => 1 + c * q ^ (s * n + k₀) :=
  multipliable_one_add_of_summable (summable_norm_const_mul_pow hq c k₀ s hs)

private lemma multipliable_one_sub_two_mul {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1 - q ^ (2 * (n + 1)) := by
  simpa only [sub_eq_add_neg, neg_one_mul, mul_add, mul_one] using
    multipliable_one_add_const_mul_pow hq (-1) 2 2 (by norm_num)

private lemma multipliable_jtpFactor {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Multipliable fun n : ℕ =>
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹) := by
  have h (w : ℂ) : Multipliable fun n : ℕ => 1 + q ^ (2 * n + 1) * w := by
    simpa only [mul_comm w] using multipliable_one_add_const_mul_pow hq w 1 2 (by norm_num)
  exact ((multipliable_one_sub_two_mul hq).mul (h z)).mul (h z⁻¹)

private lemma tprod_one_add_const_mul_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (k₀ s : ℕ) (hk : 0 < k₀) (hs : 0 < s) :
    ∏' n : ℕ, (1 + c * q ^ (s * n + k₀)) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun n h => lt_irrefl (1 : ℝ) ?_)
    (summable_norm_const_mul_pow hq c k₀ s hs)
  have hlt : ‖c * q ^ (s * n + k₀)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) hc).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq (by positivity))
  rwa [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt

private lemma tprod_one_sub_two_mul_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) ≠ 0 := by
  simpa only [sub_eq_add_neg, neg_one_mul, mul_add, mul_one] using
    tprod_one_add_const_mul_pow_ne_zero hq (-1) (by norm_num) 2 2 (by norm_num) (by norm_num)

/-! ### Finite `q`-binomial identity and dominated convergence -/

private noncomputable def qPochhammer {R : Type*} [CommRing R] (r : R) (m : ℕ) : R :=
  ∏ j ∈ range m, (1 - r ^ (j + 1))

private lemma qPochhammer_ne_zero {r : ℂ} (hr : ‖r‖ < 1) (m : ℕ) : qPochhammer r m ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ h => (pow_lt_one₀ (norm_nonneg r) hr j.succ_ne_zero).ne
    (by rw [← norm_pow, ← sub_eq_zero.mp h, norm_one])

private lemma qPochhammer_mul_gaussBinom {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    ∀ {k : ℕ}, k ≤ n →
      qPochhammer r k * qPochhammer r (n - k) * Cslib.gaussBinom r n k = qPochhammer r n := by
  intro k hk
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    have habs := congrArg (· * (1 - r)) (Cslib.geom_sum_mul_gaussBinom r n k)
    simp only [mul_right_comm _ _ (1 - r), geom_sum_mul_neg] at habs
    have hp (m : ℕ) : qPochhammer r (m + 1) = qPochhammer r m * (1 - r ^ (m + 1)) :=
      prod_range_succ _ m
    rw [← ih (Nat.le_of_succ_le hk), hp, show n - k = n - (k + 1) + 1 by omega, hp,
      show n - (k + 1) + 1 = n - k by omega]
    linear_combination -(qPochhammer r k * qPochhammer r (n - (k + 1))) * habs

private lemma jtpProd_range_eq_sum {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    (∏ n ∈ range N,
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
    ∑' k : ℤ,
      if |k| ≤ (N : ℤ) then
        (qPochhammer (q ^ 2) N * qPochhammer (q ^ 2) (2 * N) /
          (qPochhammer (q ^ 2) (N - k.natAbs) * qPochhammer (q ^ 2) (N + k.natAbs))) *
          (q ^ (k ^ 2) * z ^ k)
      else 0 := by
  have hprod : (∏ n ∈ range N, (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
      q ^ (N ^ 2) * z⁻¹ ^ N *
        ∏ i ∈ range (2 * N), (1 + z * q / q ^ (2 * N) * (q ^ 2) ^ i) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, ih, show range (2 * (N + 1)) = range (2 * N + 1 + 1) from rfl,
        prod_range_succ, prod_range_succ',
        show ∏ i ∈ range (2 * N), (1 + z * q / q ^ (2 * (N + 1)) * (q ^ 2) ^ (i + 1)) =
            ∏ i ∈ range (2 * N), (1 + z * q / q ^ (2 * N) * (q ^ 2) ^ i) from
          prod_congr rfl fun i _ => by
            rw [pow_succ _ i, show 2 * (N + 1) = 2 * N + 2 from rfl, pow_add]
            field_simp,
        add_sq N 1, mul_add 2 N 1, pow_succ (q ^ 2) (2 * N), pow_right_comm q 2 (2 * N)]
      simp only [pow_add, pow_succ, pow_zero, mul_one]
      field_simp
      ring
  rw [prod_mul_distrib, prod_mul_distrib, ← show qPochhammer (q ^ 2) N =
      ∏ n ∈ range N, (1 - q ^ (2 * (n + 1))) by simp [qPochhammer, pow_mul],
    mul_assoc, ← prod_mul_distrib, hprod, ← mul_assoc (qPochhammer (q ^ 2) N),
    Cslib.prod_one_add_mul_pow_eq_sum_gaussBinom, mul_sum,
    tsum_eq_sum (s := (range (2 * N + 1)).image fun j : ℕ => (j : ℤ) - N) fun k hk =>
      ite_eq_right fun h => ?_, sum_image fun _ _ _ _ h => by omega]
  · refine sum_congr rfl fun j hj => ?_
    have hjle : j ≤ 2 * N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    set k : ℤ := (j : ℤ) - N
    have hq2 : ‖q ^ 2‖ < 1 := (norm_pow q 2).trans_lt (pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
    have hc : 2 * j.choose 2 + j = j ^ 2 := by
      rw [Nat.two_mul_choose_two, ← Nat.mul_add_one]
      cases j <;> simp [sq]
    have hqpow : q ^ (N ^ 2) * (q ^ 2) ^ j.choose 2 * (q / q ^ (2 * N)) ^ j = q ^ (k ^ 2) := by
      rw [← Int.natAbs_sq k, ← Nat.cast_pow, zpow_natCast, div_pow, mul_div_assoc',
        div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hq0)), ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, add_assoc (N ^ 2), hc, ← pow_add,
        show N ^ 2 + j ^ 2 = k.natAbs ^ 2 + 2 * N * j by
          zify
          rw [sq_abs, show k = (j : ℤ) - N from rfl]
          ring]
    have hsym : qPochhammer (q ^ 2) (N - k.natAbs) * qPochhammer (q ^ 2) (N + k.natAbs) =
        qPochhammer (q ^ 2) j * qPochhammer (q ^ 2) (2 * N - j) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [show j = N + k.natAbs by omega, show 2 * N - _ = N - k.natAbs by omega, mul_comm]
      · rw [show j = N - k.natAbs by omega, show 2 * N - _ = N + k.natAbs by omega]
    rw [ite_eq_left (abs_le.mpr ⟨by omega, by omega⟩), div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (qPochhammer_ne_zero hq2 _) (qPochhammer_ne_zero hq2 _)),
      ← qPochhammer_mul_gaussBinom (q ^ 2) (2 * N) hjle, ← hsym, ← hqpow,
      show k = (j : ℤ) - N from rfl, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    simp only [div_eq_mul_inv, inv_pow, mul_pow]
    ring
  · have := abs_le.mp h
    exact hk (mem_image.mpr ⟨(N + k).toNat, mem_range.mpr (by omega), by omega⟩)

private lemma jacobiTripleProduct_hasProd_zero {z : ℂ} :
    HasProd (fun n : ℕ =>
      (1 - (0 : ℂ) ^ (2 * (n + 1))) * (1 + (0 : ℂ) ^ (2 * n + 1) * z) *
        (1 + (0 : ℂ) ^ (2 * n + 1) * z⁻¹))
      (∑' k : ℤ, (0 : ℂ) ^ (k ^ 2) * z ^ k) := by
  rw [tsum_eq_single (0 : ℤ) fun k hk => by simp [zero_zpow _ (by positivity : k ^ 2 ≠ 0)]]
  simp

/-- **Jacobi's triple product identity** (`HasProd` form): for `q z : ℂ` with `‖q‖ < 1` and
`z ≠ 0`,
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)`
converges unconditionally to `∑' k : ℤ, q ^ (k ^ 2) * z ^ k` ([Jacobi1829], §64). -/
theorem jacobiTripleProduct_hasProd {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd (fun n : ℕ =>
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹))
      (∑' k : ℤ, q ^ (k ^ 2) * z ^ k) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact jacobiTripleProduct_hasProd_zero
  rw [(multipliable_jtpFactor hq z).hasProd_iff_tendsto_nat]
  simp_rw [jtpProd_range_eq_sum hq0 hq hz]
  have hL_ne := tprod_one_sub_two_mul_ne_zero hq
  have hL_lim : Tendsto (qPochhammer (q ^ 2)) atTop (𝓝 (∏' n : ℕ, (1 - q ^ (2 * (n + 1))))) :=
    (multipliable_one_sub_two_mul hq).tendsto_prod_tprod_nat.congr fun m => by
      simp only [qPochhammer, ← pow_mul]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hL_lim)
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ (hL_lim.inv₀ hL_ne))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨0, rfl⟩)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ ⟨0, rfl⟩)
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_pow_sq_mul_zpow hq (z := z)).mul_left (C ^ 2 * D ^ 2)) (fun k => ?_) ?_
  · refine Tendsto.congr' ((eventually_ge_atTop k.natAbs).mono fun N hN =>
        (ite_eq_left (abs_le.mpr (by omega))).symm)
      (by simpa [div_self (mul_ne_zero hL_ne hL_ne)] using
        ((hL_lim.mul (hL_lim.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega)
          tendsto_id))).div ((hL_lim.comp (tendsto_sub_atTop_nat k.natAbs)).mul
            (hL_lim.comp (tendsto_add_atTop_nat k.natAbs)))
          (mul_ne_zero hL_ne hL_ne)).mul_const (q ^ (k ^ 2) * z ^ k))
  · refine Eventually.of_forall fun N k => ?_
    split_ifs <;> simp only [norm_mul, div_eq_mul_inv, mul_inv, sq C, sq D, norm_zero]
    · gcongr <;> first | exact hC _ ⟨_, rfl⟩ | exact hD _ ⟨_, rfl⟩
    · positivity

/-- **Jacobi's triple product identity** (`tprod` form): for `q z : ℂ` with `‖q‖ < 1` and
`z ≠ 0`,
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹) =`
`∑' k : ℤ, q ^ (k ^ 2) * z ^ k` ([Jacobi1829], §64). -/
theorem jacobiTripleProduct_tsum {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' n : ℕ,
      (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * z) * (1 + q ^ (2 * n + 1) * z⁻¹)) =
    ∑' k : ℤ, q ^ (k ^ 2) * z ^ k :=
  (jacobiTripleProduct_hasProd hq hz).tprod_eq

/-! ### Jacobi theta constants `θ₃` and `θ₄` and Mathlib `jacobiTheta` bridges -/

/-- Jacobi's third theta constant `θ₃(q) = ∑' k : ℤ, q ^ (k ^ 2)`. -/
@[expose] noncomputable def theta3 (q : ℂ) : ℂ := ∑' k : ℤ, q ^ (k ^ 2)

/-- Jacobi's fourth theta constant `θ₄(q) = ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)`. -/
@[expose] noncomputable def theta4 (q : ℂ) : ℂ := ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k ^ 2)

/-- Negating the nome exchanges `theta3` and `theta4`: `theta3 (-q) = theta4 q`. -/
theorem theta3_neg (q : ℂ) : theta3 (-q) = theta4 q := by
  refine tsum_congr fun k => ?_
  rw [show -q = (-1 : ℂ) * q by ring, mul_zpow, neg_one_zpow_eq_ite, neg_one_zpow_eq_ite, sq]
  simp only [Int.even_mul, or_self]

/-- Negating the nome exchanges `theta4` and `theta3`: `theta4 (-q) = theta3 q`. -/
theorem theta4_neg (q : ℂ) : theta4 (-q) = theta3 q := by
  rw [← theta3_neg, neg_neg]

@[simp] theorem theta3_zero : theta3 0 = 1 := by
  rw [theta3, tsum_eq_single (0 : ℤ)]
  · simp
  · intro k hk
    exact zero_zpow _ (by positivity)

@[simp] theorem theta4_zero : theta4 0 = 1 := by
  rw [← theta3_neg, neg_zero, theta3_zero]

/-- Folded `ℕ`-indexed series for `theta3`: `theta3 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)`
when `‖q‖ < 1`. -/
theorem theta3_eq_one_add_two_mul_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  have hs : Summable fun k : ℤ => q ^ (k ^ 2) := by
    simpa only [one_zpow, mul_one] using summable_pow_sq_mul_zpow hq (z := 1)
  have hev : Function.Even fun k : ℤ => q ^ (k ^ 2) := fun k => by simp
  rw [theta3, tsum_int_eq_zero_add_two_mul_tsum_pnat hev hs,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => q ^ ((n : ℤ) ^ 2))]
  simp only [zero_pow two_ne_zero, zpow_zero, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  congr 2 with n

/-- For real `q`, `(theta3 q).re = ∑' k : ℤ, q ^ (k ^ 2)`. -/
theorem theta3_ofReal_re (q : ℝ) : (theta3 q).re = ∑' k : ℤ, q ^ (k ^ 2) := by
  have h : theta3 q = ((∑' k : ℤ, q ^ (k ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => by simp
  rw [h, Complex.ofReal_re]

/-- For real `q`, `(theta4 q).re = ∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2)`. -/
theorem theta4_ofReal_re (q : ℝ) : (theta4 q).re = ∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2) := by
  have h : theta4 q = ((∑' k : ℤ, (-1 : ℝ) ^ k * q ^ (k ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => by simp
  rw [h, Complex.ofReal_re]

/-- Product factorization of `theta3` (specializing `jacobiTripleProduct_hasProd` at `z = 1`,
matching `Θ(K)` from [Jacobi1829], §63 eq. (1.) via §64's denominator `∏ (1 - q ^ (2n))`):
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 = theta3 q`. -/
theorem theta3_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2) (theta3 q) := by
  rw [theta3]
  simpa only [one_zpow, mul_one, inv_one, sq, mul_assoc] using
    jacobiTripleProduct_hasProd hq one_ne_zero

/-- Product factorization of `theta4` (specializing `jacobiTripleProduct_hasProd` at `z = -1`,
matching `Θ(0)` from [Jacobi1829], §63 eq. (1.) via §64's denominator `∏ (1 - q ^ (2n))`):
`∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2 = theta4 q`. -/
theorem theta4_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2) (theta4 q) := by
  have h := jacobiTripleProduct_hasProd hq (z := -1) (by norm_num)
  have hsum : (∑' k : ℤ, q ^ (k ^ 2) * (-1 : ℂ) ^ k) = theta4 q :=
    tsum_congr fun k => mul_comm (q ^ (k ^ 2)) _
  rw [hsum] at h
  refine h.congr_fun fun n => ?_
  simp only [inv_neg, inv_one, mul_neg_one, ← sub_eq_add_neg, sq, mul_assoc]

/-- Nonvanishing of `theta3` on the open unit disk `‖q‖ < 1`. -/
theorem theta3_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta3 q ≠ 0 := by
  have h2 := multipliable_one_add_const_mul_pow hq 1 1 2 (by norm_num)
  have hprod : HasProd (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2)
      ((∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + (1 : ℂ) * q ^ (2 * n + 1))) ^ 2) := by
    simpa only [one_mul] using (multipliable_one_sub_two_mul hq).hasProd.mul (h2.hasProd.pow 2)
  rw [(theta3_hasProd hq).unique hprod]
  exact mul_ne_zero (tprod_one_sub_two_mul_ne_zero hq)
    (pow_ne_zero 2
      (tprod_one_add_const_mul_pow_ne_zero hq 1 (by norm_num) 1 2 (by norm_num) (by norm_num)))

/-- Nonvanishing of `theta4` on the open unit disk `‖q‖ < 1`. -/
theorem theta4_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta4 q ≠ 0 := by
  rw [← theta3_neg]
  exact theta3_ne_zero (by simpa only [norm_neg] using hq)

/-- Bridge from Mathlib's `jacobiTheta` to `theta3`:
`jacobiTheta τ = theta3 (Complex.exp (Real.pi * Complex.I * τ))`. -/
theorem jacobiTheta_eq_theta3 (τ : ℂ) :
    jacobiTheta τ = theta3 (Complex.exp (Real.pi * Complex.I * τ)) := by
  refine tsum_congr fun k => ?_
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- Bridge from Mathlib's two-variable `jacobiTheta₂` to the bilateral triple-product series. -/
theorem jacobiTheta₂_eq_tsum (z τ : ℂ) :
    jacobiTheta₂ z τ = ∑' k : ℤ,
      Complex.exp (Real.pi * Complex.I * τ) ^ (k ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ k := by
  refine tsum_congr fun k => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Half-period specialization of Mathlib's `jacobiTheta₂` equals `theta4`:
`jacobiTheta₂ (1 / 2) τ = theta4 (Complex.exp (Real.pi * Complex.I * τ))`. -/
theorem jacobiTheta₂_half_eq_theta4 (τ : ℂ) :
    jacobiTheta₂ (1 / 2) τ = theta4 (Complex.exp (Real.pi * Complex.I * τ)) := by
  rw [jacobiTheta₂_eq_tsum]
  refine tsum_congr fun k => ?_
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [h1, mul_comm]

/-- Infinite product factorization of Mathlib's two-variable `jacobiTheta₂` for `0 < τ.im`. -/
theorem jacobiTheta₂_hasProd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ =>
      (1 - Complex.exp (Real.pi * Complex.I * τ) ^ (2 * (n + 1))) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * z)) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1) *
          (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹))
      (jacobiTheta₂ z τ) := by
  rw [jacobiTheta₂_eq_tsum]
  refine jacobiTripleProduct_hasProd ?_ (Complex.exp_ne_zero _)
  rw [Complex.norm_exp, show (Real.pi * Complex.I * τ).re = -Real.pi * τ.im by
    simp [Complex.mul_re]]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hτ)

/-- Infinite product factorization of Mathlib's `jacobiTheta` for `0 < τ.im`. -/
theorem jacobiTheta_hasProd {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ =>
      (1 - Complex.exp (Real.pi * Complex.I * τ) ^ (2 * (n + 1))) *
        (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1)) ^ 2)
      (jacobiTheta τ) := by
  simpa only [jacobiTheta_eq_jacobiTheta₂, mul_zero, Complex.exp_zero, mul_one, inv_one, sq,
    mul_assoc] using jacobiTheta₂_hasProd 0 hτ

end Cslib.ForMathlib.NumberTheory
