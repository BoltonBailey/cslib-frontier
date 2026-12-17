/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.PadicArithmetic

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Finset

/-!
# Monic Krawtchouk Recurrence, Vieta Variance, and Extreme-Root Ratios

This module establishes the algebraic backbone shared by the non-binary and binary
Tietäväinen–van Lint–Zinoviev–Leontiev elimination proofs:

1. **Monic Krawtchouk polynomials and 3-term recurrence:** `monicKraw`, `muK`, `betaK`, and
   `monicKraw_three_term`.
2. **Exact mean and variance of Lloyd roots (`lloyd_roots_vieta_and_var`):** derived purely from
   the 3-term recurrence trace formulas (`monicKraw_vieta_trace`) and Vieta's formulas
   (`prod_X_sub_C_vieta`).
3. **Extreme-root ratio bounds (`root_ratio_primePow`) and sphere-volume cardinality:**
   deduced from the prime-to-`p` root product identity of `PadicArithmetic`.

## Main definitions

* `Cslib.Code.TietavainenGolay.monicKraw`, `Cslib.Code.TietavainenGolay.muK`,
  `Cslib.Code.TietavainenGolay.betaK`: monic Krawtchouk polynomials and their 3-term recurrence
  coefficients.
* `Cslib.Code.TietavainenGolay.PrimePowRootRatio`: bundled extreme-root ratio inequalities
  `r * x₀ ≤ t * x_{e-1}` deduced from the `p`-free root product identity.

## Main results

* `Cslib.Code.TietavainenGolay.monicKraw_three_term`: monic 3-term Krawtchouk recurrence.
* `Cslib.Code.TietavainenGolay.lloyd_roots_vieta_and_var`: exact mean and variance of the `e`
  Lloyd roots.
* `Cslib.Code.TietavainenGolay.root_ratio_primePow`: extreme-root ratio bounds (`2x₀ ≤ x_{e-1}`,
  `3x₀ ≤ x_{e-1}`, or `3x₀ ≤ 2x_{e-1}`) by prime characteristic.

## Implementation notes

* The mean and variance formulas are obtained in `ℚ` directly from the leading coefficients of the
  3-term recurrence, avoiding any `Real` or floating-point analysis.
* `root_ratio_primePow` sorts the image of an injective prime-to-`p` map via
  `exists_strictMono_reordering_of_injective` and compares against minimal `p`-free products.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Monic Krawtchouk Recurrence and Vieta Mean / Variance -/

section MonicKrawtchouk

/-- Monic rescaling of `Polynomial.krawtchoukPoly ℚ q m j`. -/
@[expose] noncomputable def monicKraw (q m j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹) *
    Polynomial.krawtchoukPoly ℚ (q : ℚ) m j

/-- Diagonal coefficient `μ_k` in the monic Krawtchouk 3-term recurrence. -/
@[expose] def muK (q m k : ℕ) : ℚ :=
  (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) / (q : ℚ)

/-- Off-diagonal coefficient `β_k` in the monic Krawtchouk 3-term recurrence. -/
@[expose] def betaK (q m k : ℕ) : ℚ :=
  (k : ℚ) * ((m : ℚ) - (k : ℚ) + 1) * ((q : ℚ) - 1) / ((q : ℚ) ^ 2)

/-- The degree-`0` monic Krawtchouk polynomial is `1`. -/
lemma monicKraw_zero (q m : ℕ) : monicKraw q m 0 = 1 := by
  simp [monicKraw]

/-- The degree-`1` monic Krawtchouk polynomial is `X - μ₀`. -/
lemma monicKraw_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    monicKraw q m 1 = Polynomial.X - Polynomial.C (muK q m 0) := by
  unfold monicKraw muK
  rw [Polynomial.krawtchoukPoly_one]
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero, add_zero,
    div_eq_mul_inv]
  rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
  have h1 : (-1 : ℚ) * (q : ℚ)⁻¹ * ((m : ℚ) * ((q : ℚ) - 1)) =
      -(((m : ℚ) * ((q : ℚ) - 1)) * (q : ℚ)⁻¹) := by ring
  have h2 : (-1 : ℚ) * (q : ℚ)⁻¹ * (q : ℚ) = -1 := by field_simp [hq0]
  rw [h1, h2, map_neg, map_neg, map_one]
  ring

/-- Monic 3-term Krawtchouk recurrence `P_{j+2} = (X - μ_{j+1}) P_{j+1} - β_{j+1} P_j`. -/
lemma monicKraw_three_term {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    monicKraw q m (j + 2) =
      (Polynomial.X - Polynomial.C (muK q m (j + 1))) * monicKraw q m (j + 1) -
      Polynomial.C (betaK q m (j + 1)) * monicKraw q m j := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hrec := Polynomial.krawtchoukPoly_three_term (q : ℚ) m j
  unfold monicKraw muK betaK
  have hfac2 : ((j + 2).factorial : ℚ) = ((j + 2 : ℚ)) * ((j + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac1 : ((j + 1).factorial : ℚ) = ((j + 1 : ℚ)) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hL :
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 2).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        Polynomial.krawtchoukPoly ℚ (q : ℚ) m (j + 2) =
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        (Polynomial.C ((j + 2 : ℚ)) * Polynomial.krawtchoukPoly ℚ (q : ℚ) m (j + 2)) := by
    rw [← mul_assoc, ← map_mul, hfac2]
    congr 2
    ring
  rw [hL, hrec, mul_sub]
  congr 1
  · rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
    conv_rhs => rw [sub_mul, ← map_mul]
    have h1 : (-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹ *
        (((m : ℚ) - (j + 1 : ℚ)) * ((q : ℚ) - 1) + (j + 1 : ℚ)) =
        -((((m : ℚ) - ((j + 1 : ℕ) : ℚ)) * ((q : ℚ) - 1) + ((j + 1 : ℕ) : ℚ)) / (q : ℚ) *
          ((-1 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 1))⁻¹)) := by
      rw [pow_succ (-1 : ℚ) (j + 1), pow_succ (q : ℚ) (j + 1), mul_inv]
      push_cast
      field_simp [hq0]
    have h2 : (-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹ * (q : ℚ) =
        -((-1 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 1))⁻¹) := by
      rw [pow_succ (-1 : ℚ) (j + 1), pow_succ (q : ℚ) (j + 1), mul_inv]
      field_simp [hq0]
    rw [h1, h2, map_neg, map_neg]
    ring
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [hfac1, pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j,
      pow_succ (q : ℚ) (j + 1), pow_succ (q : ℚ) j, mul_inv, mul_inv]
    push_cast
    field_simp [hq0]
    ring

private lemma monicKraw_natDegree_and_coeff {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    (monicKraw q m j).natDegree = j ∧ (monicKraw q m j).coeff j = 1 := by
  unfold monicKraw
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hfac : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc_ne : (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num)) hfac)
      (inv_ne_zero (pow_ne_zero j hq0))
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_krawtchoukPoly hq0 m j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_krawtchoukPoly_self, div_eq_mul_inv]
    calc
      (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹ * ((-(q : ℚ)) ^ j * (j.factorial : ℚ)⁻¹)
          = ((-1 : ℚ) * -(q : ℚ)) ^ j * ((q : ℚ) ^ j)⁻¹ *
              ((j.factorial : ℚ) * (j.factorial : ℚ)⁻¹) := by
            rw [mul_pow]
            ring
      _ = 1 := by
            rw [neg_mul_neg, one_mul, mul_inv_cancel₀ (pow_ne_zero j hq0),
              mul_inv_cancel₀ hfac, mul_one]

private lemma monicKraw_vieta_trace {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    (j = 0 ∨ -(monicKraw q m j).coeff (j - 1) = ∑ k ∈ range j, muK q m k) ∧
    (j ≤ 1 ∨
      (-(monicKraw q m j).coeff (j - 1)) ^ 2 - 2 * (monicKraw q m j).coeff (j - 2) =
        ∑ k ∈ range j, muK q m k ^ 2 + 2 * ∑ k ∈ range j, betaK q m k) := by
  induction j with
  | zero => exact ⟨Or.inl rfl, Or.inl (by omega)⟩
  | succ j ih =>
    cases j with
    | zero =>
      refine ⟨Or.inr ?_, Or.inl (by omega)⟩
      rw [monicKraw_one hq m, Finset.sum_range_one]
      simp
    | succ j =>
      have hrec := monicKraw_three_term hq m j
      have hdeg1 := monicKraw_natDegree_and_coeff hq m (j + 1)
      have hdeg0 := monicKraw_natDegree_and_coeff hq m j
      have hc1_eq : (monicKraw q m (j + 2)).coeff (j + 1) =
          (monicKraw q m (j + 1)).coeff j - muK q m (j + 1) := by
        rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hdeg1.right,
          mul_one]
        have hlt : (monicKraw q m j).natDegree < j + 1 := by
          rw [hdeg0.left]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
      have hih1 : -(monicKraw q m (j + 1)).coeff j = ∑ k ∈ range (j + 1), muK q m k := by
        rcases ih.left with h0 | h1
        · omega
        · simpa using h1
      have hs1 : -(monicKraw q m (j + 2)).coeff (j + 1) = ∑ k ∈ range (j + 2), muK q m k := by
        rw [hc1_eq, Finset.sum_range_succ, ← hih1]
        ring
      refine ⟨Or.inr hs1, Or.inr ?_⟩
      have hc2_eq : (monicKraw q m (j + 2)).coeff j =
          (if j = 0 then 0 else (monicKraw q m (j + 1)).coeff (j - 1)) -
            muK q m (j + 1) * (monicKraw q m (j + 1)).coeff j -
            betaK q m (j + 1) := by
        rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hdeg0.right, mul_one]
        cases j with
        | zero => simp
        | succ k => simp [Polynomial.coeff_X_mul]
      cases j with
      | zero =>
        simp only [Nat.add_sub_cancel, ite_true] at hc2_eq ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hb0 : betaK q m 0 = 0 := by simp [betaK]
        have h0c : (monicKraw q m 1).coeff 0 = -muK q m 0 := by
          rw [monicKraw_one hq m]
          simp
        rw [hs1, Finset.sum_range_succ, Finset.sum_range_one, hc2_eq, h0c, hb0]
        ring
      | succ k =>
        have hih2 : (-(monicKraw q m (k + 2)).coeff (k + 1)) ^ 2 -
            2 * (monicKraw q m (k + 2)).coeff k =
            ∑ i ∈ range (k + 2), muK q m i ^ 2 + 2 * ∑ i ∈ range (k + 2), betaK q m i := by
          rcases ih.right with hle | h2
          · omega
          · simpa using h2
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hc2_eq
        have hsub1 : k + 1 + 2 - 1 = k + 2 := by omega
        have hsub2 : k + 1 + 2 - 2 = k + 1 := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ (fun i => muK q m i ^ 2),
          Finset.sum_range_succ (fun i => betaK q m i), hc1_eq, hc2_eq]
        linarith [hih2]

private lemma sum_muK_eq {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    2 * (q : ℚ) * ((e : ℚ) + ∑ k ∈ range e, muK q m k) =
      (e : ℚ) * (2 * (((m + 1 : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hstep : 2 * (q : ℚ) * (1 + muK q m e) =
        2 * (q : ℚ) + 2 * (((m : ℚ) - (e : ℚ)) * ((q : ℚ) - 1) + (e : ℚ)) := by
      unfold muK
      field_simp [hq0]
    linarith [ih, hstep]

private lemma sum_varK_eq {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    12 * (q : ℚ) ^ 2 *
        ((e : ℚ) * (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k) -
          (∑ k ∈ range e, muK q m k) ^ 2) =
      (e : ℚ) ^ 2 * ((e : ℚ) - 1) *
        (12 * ((q : ℚ) - 1) * ((m + 1 : ℚ) - (e : ℚ)) + ((e : ℚ) + 1) * (q : ℚ) ^ 2) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hS1 : ∀ k : ℕ, (q : ℚ) * ∑ i ∈ range k, muK q m i =
      (k : ℚ) * (m : ℚ) * ((q : ℚ) - 1) - ((q : ℚ) - 2) * (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, mul_add, ihk]
      unfold muK
      push_cast
      field_simp [hq0]
      ring
  have hS2 : ∀ k : ℕ, 6 * (q : ℚ) ^ 2 *
      (∑ i ∈ range k, muK q m i ^ 2 + 2 * ∑ i ∈ range k, betaK q m i) =
      6 * (k : ℚ) * (m : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 -
      6 * (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) - 2) * (k : ℚ) * ((k : ℚ) - 1) +
      ((q : ℚ) - 2) ^ 2 * (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) +
      6 * ((q : ℚ) - 1) * (k : ℚ) * ((k : ℚ) - 1) * (m : ℚ) -
      2 * ((q : ℚ) - 1) * (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 4) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hterm : 6 * (q : ℚ) ^ 2 * (muK q m k ^ 2 + 2 * betaK q m k) =
          6 * (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) ^ 2 +
          12 * ((k : ℚ) * ((m : ℚ) - (k : ℚ) + 1) * ((q : ℚ) - 1)) := by
        unfold muK betaK
        field_simp [hq0]
        ring
      have hlin : 6 * (q : ℚ) ^ 2 *
          ((∑ i ∈ range k, muK q m i ^ 2 + muK q m k ^ 2) +
            2 * (∑ i ∈ range k, betaK q m i + betaK q m k)) =
          6 * (q : ℚ) ^ 2 * (∑ i ∈ range k, muK q m i ^ 2 + 2 * ∑ i ∈ range k, betaK q m i) +
          6 * (q : ℚ) ^ 2 * (muK q m k ^ 2 + 2 * betaK q m k) := by ring
      rw [hlin, ihk, hterm]
      push_cast
      ring
  have h1 := hS1 e
  have h2 := hS2 e
  have hcomb :
      12 * (q : ℚ) ^ 2 *
        ((e : ℚ) * (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k) -
          (∑ k ∈ range e, muK q m k) ^ 2) =
      2 * (e : ℚ) * (6 * (q : ℚ) ^ 2 *
        (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k)) -
      12 * ((q : ℚ) * ∑ k ∈ range e, muK q m k) ^ 2 := by ring
  rw [hcomb, h1, h2]
  ring

private lemma prod_X_sub_C_vieta {ι : Type*} (s : Finset ι) (y : ι → ℚ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).natDegree = s.card ∧
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff s.card = 1 ∧
    (s.card = 0 ∨
      -(∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 1) = ∑ i ∈ s, y i) ∧
    (s.card ≤ 1 ∨
      (-(∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 1)) ^ 2 -
        2 * (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 2) =
      ∑ i ∈ s, y i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))
    have hPmon : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, ih.left, ih.right.left]
    have hlin : (Polynomial.X - Polynomial.C (y a)).Monic := Polynomial.monic_X_sub_C (y a)
    have hdeg : ((Polynomial.X - Polynomial.C (y a)) * P).natDegree = s.card + 1 := by
      rw [Polynomial.natDegree_mul hlin.ne_zero hPmon.ne_zero, Polynomial.natDegree_X_sub_C,
        ih.left, add_comm]
    have htop : ((Polynomial.X - Polynomial.C (y a)) * P).coeff (s.card + 1) = 1 := by
      have hlt : P.natDegree < s.card + 1 := by
        rw [ih.left]
        omega
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        ih.right.left, Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        mul_zero, sub_zero]
    have hc1 : ((Polynomial.X - Polynomial.C (y a)) * P).coeff s.card =
        (if s.card = 0 then 0 else P.coeff (s.card - 1)) - y a := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih.right.left, mul_one]
      cases hsc : s.card with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    have hs1 : -((Polynomial.X - Polynomial.C (y a)) * P).coeff s.card =
        ∑ i ∈ insert a s, y i := by
      rw [Finset.sum_insert ha, hc1]
      cases hsc : s.card with
      | zero =>
        rw [Finset.card_eq_zero.mp hsc]
        simp
      | succ k =>
        have hih1 : -P.coeff k = ∑ i ∈ s, y i := by
          rcases ih.right.right.left with h0 | h1
          · omega
          · simpa [hsc] using h1
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        linarith
    refine ⟨hdeg, htop, Or.inr (by simpa using hs1), ?_⟩
    cases hsc : s.card with
    | zero => exact Or.inl (by omega)
    | succ k =>
      right
      rw [Finset.sum_insert ha]
      have hih1 : -P.coeff k = ∑ i ∈ s, y i := by
        rcases ih.right.right.left with h0 | h1
        · omega
        · simpa [hsc] using h1
      have hc2 : ((Polynomial.X - Polynomial.C (y a)) * P).coeff k =
          (if k = 0 then 0 else P.coeff (k - 1)) - y a * P.coeff k := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul]
      simp only [Nat.add_sub_cancel]
      rw [← hsc]
      cases k with
      | zero =>
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hsc
        have hP1 : P = Polynomial.X - Polynomial.C (y b) := by simp [P]
        have hPb : P.coeff 0 = -y b := by
          rw [hP1]
          simp
        have hsc1 : ({b} : Finset ι).card + 1 - 2 = 0 := by simp
        simp only [ite_true] at hc2
        rw [hs1, hsc1, hc2, Finset.sum_insert ha, Finset.sum_singleton, Finset.sum_singleton, hPb]
        ring
      | succ m =>
        have hih2 : (-P.coeff (m + 1)) ^ 2 - 2 * P.coeff m = ∑ i ∈ s, y i ^ 2 := by
          rcases ih.right.right.right with hle | h2
          · omega
          · simpa [hsc] using h2
        have hscm : s.card + 1 - 2 = m + 1 := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hc2
        rw [hs1, hscm, hc2, Finset.sum_insert ha, ← hih1, ← hih2]
        ring

/-- Shifting a Lloyd splitting by `X ↦ X + 1` gives the monic Krawtchouk factorization over
`x i - 1`. -/
private lemma monicKraw_eq_prod_sub_one {q m e : ℕ} (hq : 1 ≤ q) {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q (m + 1) e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    monicKraw q m e = ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have h1 := congr_arg (fun P : Polynomial ℚ => P.comp (Polynomial.X + 1)) hsplit
  have hcomp_id : (Polynomial.X - 1 : Polynomial ℚ).comp (Polynomial.X + 1) = Polynomial.X := by
    simp
  rw [Polynomial.mul_comp, Polynomial.C_comp, lloydPoly_eq_krawtchouk_comp,
    Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X] at h1
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp] at h1
  have hprod : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).comp (Polynomial.X + 1) =
      ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]
    ring
  rw [hprod] at h1
  unfold monicKraw
  have h2 := congr_arg (fun P : Polynomial ℚ => Polynomial.C (((q : ℚ) ^ e)⁻¹) * P) h1
  rw [← mul_assoc (Polynomial.C (((q : ℚ) ^ e)⁻¹)), ← map_mul,
    ← mul_assoc (Polynomial.C (((q : ℚ) ^ e)⁻¹)), ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero e hq0), map_one, one_mul] at h2
  rw [← h2]
  congr 2
  ring

/-- Exact Vieta mean and variance identities for the `e` roots of `lloydPoly q n e`. -/
lemma lloyd_roots_vieta_and_var {q n e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) (hn : 1 ≤ n)
    {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q n e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    2 * (q : ℚ) * ((∑ i : Fin e, (x i : ℚ)) / (e : ℚ)) =
      2 * (((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1) ∧
    12 * (q : ℚ) ^ 2 *
        ∑ i : Fin e, ((x i : ℚ) - (∑ j : Fin e, (x j : ℚ)) / (e : ℚ)) ^ 2 =
      (e : ℚ) * ((e : ℚ) - 1) *
        (12 * ((q : ℚ) - 1) * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1) * (q : ℚ) ^ 2) := by
  have he0 : (e : ℚ) ≠ 0 := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Compare Vieta sums of `∏ (X - (x i - 1))` against the monic Krawtchouk trace formulas.
  have hcomp : monicKraw q m e = ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) :=
    monicKraw_eq_prod_sub_one hq hsplit
  have hv := prod_X_sub_C_vieta (univ : Finset (Fin e)) (fun i : Fin e => (x i : ℚ) - 1)
  have ht := monicKraw_vieta_trace hq m e
  rw [← hcomp] at hv
  simp only [Finset.card_univ, Fintype.card_fin] at hv
  have hs1_eq : ∑ i : Fin e, ((x i : ℚ) - 1) = ∑ k ∈ range e, muK q m k := by
    rcases hv.right.right.left with h0 | hv1
    · omega
    · rcases ht.left with h0 | ht1
      · omega
      · exact hv1.symm.trans ht1
  have hsum_x : ∑ i : Fin e, (x i : ℚ) = (e : ℚ) + ∑ k ∈ range e, muK q m k := by
    have hsub : ∑ i : Fin e, ((x i : ℚ) - 1) = (∑ i : Fin e, (x i : ℚ)) - (e : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    linarith [hs1_eq]
  have hmu : 2 * (q : ℚ) * ((∑ i : Fin e, (x i : ℚ)) / (e : ℚ)) =
      2 * ((((m + 1 : ℕ) : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1) := by
    have hsm := sum_muK_eq hq m e
    rw [← hsum_x] at hsm
    push_cast
    field_simp [he0]
    linarith [hsm]
  refine ⟨hmu, ?_⟩
  by_cases he1 : e = 1
  · subst he1
    simp
  -- Translate the shifted second moment into the centered variance sum.
  have hs2_eq : ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 =
      ∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k := by
    rcases hv.right.right.right with hle | hv2
    · omega
    · rcases ht.right with hle | ht2
      · omega
      · exact hv2.symm.trans ht2
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hvar_id : (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 - (∑ i : Fin e, ((x i : ℚ) - 1)) ^ 2 := by
    have hshift : ∀ i : Fin e, (x i : ℚ) - μ = ((x i : ℚ) - 1) - (μ - 1) := fun i => by ring
    simp_rw [hshift]
    have hexp : ∑ i : Fin e, (((x i : ℚ) - 1) - (μ - 1)) ^ 2 =
        (∑ i : Fin e, ((x i : ℚ) - 1) ^ 2) -
          2 * (μ - 1) * (∑ i : Fin e, ((x i : ℚ) - 1)) +
          (e : ℚ) * (μ - 1) ^ 2 := by
      have h1 : ∀ i : Fin e, (((x i : ℚ) - 1) - (μ - 1)) ^ 2 =
          ((x i : ℚ) - 1) ^ 2 - 2 * (μ - 1) * ((x i : ℚ) - 1) + (μ - 1) ^ 2 := fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    have hmu1 : (e : ℚ) * (μ - 1) = ∑ i : Fin e, ((x i : ℚ) - 1) := by
      have hμe : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ he0
      have hsub : ∑ i : Fin e, ((x i : ℚ) - 1) = (∑ i : Fin e, (x i : ℚ)) - (e : ℚ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith
    nlinarith [hmu1]
  have hsv := sum_varK_eq hq m e
  rw [← hs1_eq, ← hs2_eq, ← hvar_id] at hsv
  push_cast at hsv ⊢
  apply mul_left_cancel₀ he0
  linarith [hsv]

end MonicKrawtchouk

/-! ### Extreme-Root Ratio Bounds and Sphere-Volume Code Cardinality -/

section RootRatios

/-- Inductive lower bound along a strictly increasing sequence `b : Fin e → ℕ`. -/
private lemma fin_strictMono_ge {e : ℕ} {b : Fin e → ℕ} (g : ℕ → ℕ) (hb : StrictMono b)
    (h0 : ∀ i : Fin e, i.val = 0 → g 0 ≤ b i)
    (hstep : ∀ (ip i : Fin e), ip.val + 1 = i.val → g ip.val ≤ b ip → b ip < b i →
      g i.val ≤ b i)
    (i : Fin e) : g i.val ≤ b i := by
  induction hn : i.val generalizing i with
  | zero => exact h0 i hn
  | succ k ih =>
    let ip : Fin e := ⟨k, by omega⟩
    have hlt : ip < i := by
      change k < i.val
      omega
    exact hn ▸ hstep ip i hn.symm (ih ip rfl) (hb hlt)

/-- Every entry of a strictly increasing `x : Fin e → ℕ` lies between its endpoints `x 0` and
`x (e - 1)`. -/
lemma fin_strictMono_ends {e : ℕ} {x : Fin e → ℕ}
    (hx : StrictMono x) (i : Fin e) :
    x ⟨0, Nat.pos_of_ne_zero (by have := i.isLt; omega)⟩ ≤ x i ∧
      x i ≤ x ⟨e - 1, by have := i.isLt; omega⟩ := by
  have hle0 : (⟨0, Nat.pos_of_ne_zero (by have := i.isLt; omega)⟩ : Fin e) ≤ i :=
    Nat.zero_le i.val
  have hle1 : i ≤ ⟨e - 1, by have := i.isLt; omega⟩ := by
    change i.val ≤ e - 1
    have := i.isLt
    omega
  exact ⟨hx.monotone hle0, hx.monotone hle1⟩

/-- Any injective sequence `a : Fin e → ℕ` can be sorted into a strictly increasing sequence
`b : Fin e → ℕ` having the same range and product. -/
private lemma exists_strictMono_reordering_of_injective {e : ℕ} {a : Fin e → ℕ}
    (hinj : Function.Injective a) :
    ∃ b : Fin e → ℕ, StrictMono b ∧ (∏ i : Fin e, b i) = (∏ i : Fin e, a i) ∧
      (∀ y, (∃ i, b i = y) ↔ (∃ i, a i = y)) := by
  set S : Finset ℕ := univ.image a
  have hScard : S.card = e := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  set emb : Fin e ↪o ℕ := S.orderEmbOfFin hScard
  refine ⟨emb, emb.strictMono, ?_, ?_⟩
  · have hpeq : ∏ i : Fin e, emb i = ∏ y ∈ S, y := by
      refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.orderEmbOfFin_mem S hScard i
      · intro i₁ _ i₂ _ h
        exact emb.injective h
      · intro y hy
        have hr : y ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin S hScard]
          exact hy
        obtain ⟨i, rfl⟩ := hr
        exact ⟨i, mem_univ i, rfl⟩
      · intro _ _
        rfl
    rw [hpeq, Finset.prod_image (fun i _ j _ h => hinj h)]
  · intro y
    constructor
    · rintro ⟨i, rfl⟩
      have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S hScard i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have hm : a j ∈ S := Finset.mem_image_of_mem a (mem_univ j)
      have hr : a j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin S hScard]
        exact hm
      exact hr

private lemma primeToPart2_fac_lt_doubleFac {e : ℕ} (he : 2 ≤ e) :
    primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * i + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : e = 1
    · subst he2
      have h2pow : (2 : ℕ) = 2 ^ 1 := rfl
      have h1 : primeToPartAux 2 (2 : ℕ).factorial = 1 := by
        rw [Nat.factorial_two, h2pow]
        exact (padicVal_pow_self le_rfl).left
      rw [h1, Finset.prod_range_succ, Finset.prod_range_one]
      norm_num
    · have he' : 2 ≤ e := by omega
      have hih := ih he'
      rw [Nat.factorial_succ,
        (padicVal_mul Nat.prime_two (Nat.succ_ne_zero e) (Nat.factorial_ne_zero e)).left,
        Finset.prod_range_succ, mul_comm (primeToPartAux 2 (e + 1))]
      have hle : primeToPartAux 2 (e + 1) ≤ 2 * e + 1 :=
        (primeToPart_le 2 (e + 1)).trans (by omega)
      have hpos : 1 ≤ primeToPartAux 2 (e + 1) := primeToPart_pos (Nat.succ_ne_zero e)
      exact Nat.mul_lt_mul_of_lt_of_le' hih hle (by omega)

private lemma primeToPart3_fac_lt_prod {e : ℕ} (he : 3 ≤ e) :
    primeToPartAux 3 e.factorial < ∏ i ∈ range e, (3 * (i / 2) + (i % 2) + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he3 : e = 2
    · subst he3
      have h1 : primeToPartAux 3 (3 : ℕ).factorial = 2 := by
        have h6 : (3 : ℕ).factorial = 2 * 3 ^ 1 := by decide
        exact (primeToPart_and_padicVal_unique (Nat.le_succ 2) (by decide) h6.symm).left
      have h2 : ∏ i ∈ range 3, (3 * (i / 2) + (i % 2) + 1) = 8 := by decide
      rw [h1, h2]
      decide
    · have he' : 3 ≤ e := by omega
      have hih := ih he'
      rw [Nat.factorial_succ,
        (padicVal_mul Nat.prime_three (Nat.succ_ne_zero e) (Nat.factorial_ne_zero e)).left,
        Finset.prod_range_succ, mul_comm (primeToPartAux 3 (e + 1))]
      have hle : primeToPartAux 3 (e + 1) ≤ 3 * (e / 2) + (e % 2) + 1 :=
        (primeToPart_le 3 (e + 1)).trans (by omega)
      have hpos : 1 ≤ primeToPartAux 3 (e + 1) := primeToPart_pos (Nat.succ_ne_zero e)
      exact Nat.mul_lt_mul_of_lt_of_le' hih hle (by omega)

private lemma ratio_of_same_primeToPart {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    {i j : Fin e} (hij : i ≠ j) (hpart : primeToPartAux p (x i) = primeToPartAux p (x j)) :
    p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  have hi_ne : x i ≠ x j := hx_mono.injective.ne hij
  have hfi := primeToPart_mul_pow_padicVal p (x i)
  have hfj := primeToPart_mul_pow_padicVal p (x j)
  have hvi_ne : padicValAux p (x i) ≠ padicValAux p (x j) := by
    intro hveq
    apply hi_ne
    rw [← hfi, ← hfj, hpart, hveq]
  have hstep : ∀ {u v : Fin e}, primeToPartAux p (x u) = primeToPartAux p (x v) →
      padicValAux p (x u) < padicValAux p (x v) → p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
    intro u v hpuv hlt
    have hpu := primeToPart_mul_pow_padicVal p (x u)
    have hpv := primeToPart_mul_pow_padicVal p (x v)
    have hpow : p * p ^ padicValAux p (x u) ≤ p ^ padicValAux p (x v) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hmul : p * x u ≤ x v := by
      rw [← hpu, ← hpv, hpuv]
      calc p * (primeToPartAux p (x v) * p ^ padicValAux p (x u))
          = primeToPartAux p (x v) * (p * p ^ padicValAux p (x u)) := by ring
        _ ≤ primeToPartAux p (x v) * p ^ padicValAux p (x v) := Nat.mul_le_mul_left _ hpow
    have h0u := (fin_strictMono_ends hx_mono u).left
    have hve := (fin_strictMono_ends hx_mono v).right
    exact (Nat.mul_le_mul_left p h0u).trans (hmul.trans hve)
  rcases lt_or_gt_of_ne hvi_ne with hlt | hgt
  · exact hstep hpart hlt
  · exact hstep hpart.symm hgt

/-- Bundled extreme-root ratio inequalities `r * x₀ ≤ t * x_{e-1}` for the Lloyd roots over a
prime-power alphabet of characteristic `p`. -/
structure PrimePowRootRatio (p e : ℕ) (he : 2 ≤ e) (x : Fin e → ℕ) : Prop where
  /-- In characteristic `2`, `2 * x₀ ≤ x_{e-1}`. -/
  ratio_p2 : p = 2 → 2 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩
  /-- In characteristic `3` with `e ≥ 3`, `3 * x₀ ≤ x_{e-1}`. -/
  ratio_p3_ge3 : p = 3 → 3 ≤ e → 3 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩
  /-- For every odd prime `p ≥ 3`, `3 * x₀ ≤ 2 * x_{e-1}`. -/
  ratio_odd : 3 ≤ p → 3 * x ⟨0, by omega⟩ ≤ 2 * x ⟨e - 1, by omega⟩

/-- Extreme-root ratio inequalities forced by
`(∏ primeToPartAux p (x i)) = primeToPartAux p e!`. -/
lemma root_ratio_primePow {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hprod : (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial) :
    PrimePowRootRatio p e he x := by
  let a : Fin e → ℕ := fun i => primeToPartAux p (x i)
  have ha_ne0 : ∀ i : Fin e, x i ≠ 0 := by
    intro i h0
    have ha0 : a i = 0 := Nat.eq_zero_of_le_zero (h0 ▸ primeToPart_le p 0)
    have hp0 : (∏ j : Fin e, primeToPartAux p (x j)) = 0 := Finset.prod_eq_zero (mem_univ i) ha0
    have hpos := primeToPart_pos (p := p) (Nat.factorial_ne_zero e)
    rw [hprod] at hp0
    omega
  have ha_pos : ∀ i : Fin e, 1 ≤ a i := fun i => primeToPart_pos (ha_ne0 i)
  have ha_ndvd : ∀ i : Fin e, ¬ p ∣ a i := fun i => not_dvd_primeToPart hp.two_le (ha_ne0 i)
  have hnot_inj : ¬ Function.Injective a → p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
    intro hinj
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hpart, hij⟩ := hinj
    exact ratio_of_same_primeToPart hp he hx_mono hij hpart
  refine ⟨?_, ?_, ?_⟩
  · -- Characteristic `2`: `a` cannot be injective because `primeToPart₂(e!) < ∏_{i<e} (2i + 1)`.
    rintro rfl
    by_cases hinj : Function.Injective a
    · exfalso
      obtain ⟨b, hb_mono, hb_prod, hb_iff⟩ := exists_strictMono_reordering_of_injective hinj
      have hb_odd : ∀ i : Fin e, 1 ≤ b i ∧ ¬ 2 ∣ b i := fun i => by
        obtain ⟨j, hj⟩ := (hb_iff (b i)).mp ⟨i, rfl⟩
        exact ⟨hj ▸ ha_pos j, hj ▸ ha_ndvd j⟩
      have hge : ∏ i ∈ range e, (2 * i + 1) ≤ ∏ i : Fin e, b i := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => 2 * i + 1) e]
        refine Finset.prod_le_prod fun i _ =>
          fin_strictMono_ge (fun k => 2 * k + 1) hb_mono ?_ ?_ i
        · intro j _
          have h1 := (hb_odd j).left
          omega
        · intro jp j _ _ _
          have h1 := (hb_odd jp).right
          have h2 := (hb_odd j).right
          omega
      rw [hb_prod, hprod] at hge
      exact absurd hge (not_le.mpr (primeToPart2_fac_lt_doubleFac he))
    · exact hnot_inj hinj
  · -- Characteristic `3`, `e ≥ 3`: `a` cannot be injective by `primeToPart3_fac_lt_prod`.
    rintro rfl he3
    by_cases hinj : Function.Injective a
    · exfalso
      obtain ⟨b, hb_mono, hb_prod, hb_iff⟩ := exists_strictMono_reordering_of_injective hinj
      have hb_3 : ∀ i : Fin e, 1 ≤ b i ∧ ¬ 3 ∣ b i := fun i => by
        obtain ⟨j, hj⟩ := (hb_iff (b i)).mp ⟨i, rfl⟩
        exact ⟨hj ▸ ha_pos j, hj ▸ ha_ndvd j⟩
      have hge : ∏ i ∈ range e, (3 * (i / 2) + (i % 2) + 1) ≤ ∏ i : Fin e, b i := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => 3 * (i / 2) + (i % 2) + 1) e]
        refine Finset.prod_le_prod fun i _ =>
          fin_strictMono_ge (fun k => 3 * (k / 2) + (k % 2) + 1) hb_mono ?_ ?_ i
        · intro j _
          have h1 := (hb_3 j).left
          omega
        · intro jp j _ _ _
          have h1 := (hb_3 jp).right
          have h2 := (hb_3 j).right
          omega
      rw [hb_prod, hprod] at hge
      exact absurd hge (not_le.mpr (primeToPart3_fac_lt_prod he3))
    · exact hnot_inj hinj
  · -- Odd prime `p ≥ 3`: either `a` collides (ratio `≥ p ≥ 3/2`) or `a` hits `{1, 2, …, e}`.
    intro hp3
    by_cases hinj : Function.Injective a
    · obtain ⟨b, hb_mono, hb_prod, hb_iff⟩ := exists_strictMono_reordering_of_injective hinj
      have hb_pos : ∀ i : Fin e, 1 ≤ b i := fun i => by
        obtain ⟨j, hj⟩ := (hb_iff (b i)).mp ⟨i, rfl⟩
        exact hj ▸ ha_pos j
      have hge_term : ∀ i : Fin e, i.val + 1 ≤ b i :=
        fin_strictMono_ge (fun k => k + 1) hb_mono (fun j _ => hb_pos j)
          (fun _ _ _ _ _ => by omega)
      have hfac_eq : ∏ i : Fin e, (i.val + 1) = e.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) e,
          Finset.prod_range_add_one_eq_factorial]
      have hle_fac : ∏ i : Fin e, b i ≤ ∏ i : Fin e, (i.val + 1) := by
        rw [hb_prod, hprod, hfac_eq]
        exact primeToPart_le p e.factorial
      have hbe : ∀ i : Fin e, b i = i.val + 1 := by
        intro i
        by_contra hne
        have hlt : i.val + 1 < b i := lt_of_le_of_ne (hge_term i) (Ne.symm hne)
        have hstrict : ∏ j : Fin e, (j.val + 1) < ∏ j : Fin e, b j := by
          rw [← Finset.mul_prod_erase univ (fun j : Fin e => j.val + 1) (mem_univ i),
            ← Finset.mul_prod_erase univ b (mem_univ i)]
          have hrest : ∏ j ∈ univ.erase i, (j.val + 1) ≤ ∏ j ∈ univ.erase i, b j :=
            Finset.prod_le_prod fun j _ => hge_term j
          have hpos_r : 0 < ∏ j ∈ univ.erase i, (j.val + 1) :=
            Finset.prod_pos fun j _ => Nat.succ_pos _
          exact Nat.mul_lt_mul_of_lt_of_le' hlt hrest hpos_r
        omega
      obtain ⟨i₁, hi₁⟩ := (hb_iff 1).mp ⟨⟨0, by omega⟩, hbe ⟨0, by omega⟩⟩
      obtain ⟨i₂, hi₂⟩ := (hb_iff 2).mp ⟨⟨1, by omega⟩, hbe ⟨1, by omega⟩⟩
      have hx1 : x i₁ = p ^ padicValAux p (x i₁) := by
        simpa [show primeToPartAux p (x i₁) = 1 from hi₁] using
          (primeToPart_mul_pow_padicVal p (x i₁)).symm
      have hx2 : x i₂ = 2 * p ^ padicValAux p (x i₂) := by
        simpa [show primeToPartAux p (x i₂) = 2 from hi₂] using
          (primeToPart_mul_pow_padicVal p (x i₂)).symm
      obtain ⟨h01, h1e⟩ := fin_strictMono_ends hx_mono i₁
      obtain ⟨h02, h2e⟩ := fin_strictMono_ends hx_mono i₂
      by_cases hv : padicValAux p (x i₁) ≤ padicValAux p (x i₂)
      · have hpow : p ^ padicValAux p (x i₁) ≤ p ^ padicValAux p (x i₂) :=
          Nat.pow_le_pow_right hp.pos hv
        have h2x1 : 2 * x i₁ ≤ x i₂ := by
          rw [hx1, hx2]
          exact Nat.mul_le_mul_left 2 hpow
        omega
      · have hpow : p * p ^ padicValAux p (x i₂) ≤ p ^ padicValAux p (x i₁) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have h3x2 : 3 * x i₂ ≤ 2 * x i₁ := by
          rw [hx1, hx2]
          have h3p : 3 * p ^ padicValAux p (x i₂) ≤ p * p ^ padicValAux p (x i₂) :=
            Nat.mul_le_mul_right _ hp3
          omega
        omega
    · have hpr := hnot_inj hinj
      have h3x0 : 3 * x ⟨0, by omega⟩ ≤ p * x ⟨0, by omega⟩ := Nat.mul_le_mul_right _ hp3
      omega

/-- Deduce exact code cardinality `q ^ k` when the sphere-packing volume equals `q ^ s` with
`k + s = n`. -/
lemma card_of_perfectCode_sphereVol_pow {α : Type u} [Fintype α] [DecidableEq α]
    {n e q s k : ℕ} (hq : Fintype.card α = q)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    (hvol : ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j = q ^ s)
    (hks : k + s = n) : C.card = q ^ k := by
  have hqs_pos : 0 < q ^ s := by
    rw [← hvol, Finset.sum_range_succ']
    simp
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  have hqpow : q ^ n = q ^ k * q ^ s := by rw [← pow_add, hks]
  rw [hq, hvol, hqpow] at hpack
  exact Nat.eq_of_mul_eq_mul_right hqs_pos hpack

end RootRatios

end Cslib.Code.TietavainenGolay
