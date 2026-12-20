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
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  unfold monicKraw muK
  rw [Polynomial.krawtchoukPoly_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero, add_zero]
  rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul,
    show (-1 : ℚ) * (q : ℚ)⁻¹ * (q : ℚ) = -1 by field_simp,
    show (-1 : ℚ) * (q : ℚ)⁻¹ * ((m : ℚ) * ((q : ℚ) - 1)) =
      -(((m : ℚ) * ((q : ℚ) - 1)) / (q : ℚ)) by ring]
  simp only [map_neg, map_one]
  ring

/-- Monic 3-term Krawtchouk recurrence `P_{j+2} = (X - μ_{j+1}) P_{j+1} - β_{j+1} P_j`. -/
lemma monicKraw_three_term {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    monicKraw q m (j + 2) =
      (Polynomial.X - Polynomial.C (muK q m (j + 1))) * monicKraw q m (j + 1) -
      Polynomial.C (betaK q m (j + 1)) * monicKraw q m j := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hrec := Polynomial.krawtchoukPoly_three_term (q : ℚ) m j
  unfold monicKraw muK betaK
  have hL :
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 2).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        Polynomial.krawtchoukPoly ℚ (q : ℚ) m (j + 2) =
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        (Polynomial.C ((j + 2 : ℚ)) * Polynomial.krawtchoukPoly ℚ (q : ℚ) m (j + 2)) := by
    rw [← mul_assoc, ← map_mul, Nat.factorial_succ]
    congr 2
    push_cast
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
      rw [pow_succ (-1 : ℚ), pow_succ (q : ℚ), mul_inv]
      push_cast
      field_simp [hq0]
    have h2 : (-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹ * (q : ℚ) =
        -((-1 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 1))⁻¹) := by
      rw [pow_succ (-1 : ℚ), pow_succ (q : ℚ), mul_inv]
      field_simp [hq0]
    rw [h1, h2, map_neg, map_neg]
    ring
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [Nat.factorial_succ, pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j,
      pow_succ (q : ℚ) (j + 1), pow_succ (q : ℚ) j, mul_inv, mul_inv]
    push_cast
    field_simp [hq0]
    ring

/-- Degree, leading coefficient, and first two power-sum Vieta traces for any monic polynomial
sequence obeying `P (j + 1) = (X - C (μ j)) * P j - C (β j) * P (j - 1)` with `P 0 = 1` and
`β 0 = 0`. -/
private lemma three_term_vieta_trace (P : ℕ → Polynomial ℚ) (μ β : ℕ → ℚ)
    (h0 : P 0 = 1) (hβ0 : β 0 = 0)
    (hrec : ∀ j, P (j + 1) = (Polynomial.X - Polynomial.C (μ j)) * P j -
      Polynomial.C (β j) * P (j - 1)) (j : ℕ) :
    (P j).natDegree = j ∧ (P j).coeff j = 1 ∧
    -(if j = 0 then 0 else (P j).coeff (j - 1)) = ∑ k ∈ range j, μ k ∧
    (if j = 0 then 0 else (P j).coeff (j - 1)) ^ 2 -
      2 * (if j ≤ 1 then 0 else (P j).coeff (j - 2)) =
      ∑ k ∈ range j, μ k ^ 2 + 2 * ∑ k ∈ range j, β k := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | j
    · simp [h0]
    · obtain ⟨hdj, hcj, hs1j, hs2j⟩ := ih j (Nat.lt_succ_self j)
      have hcoeff_rec : ∀ k, (P (j + 1)).coeff k =
          (if k = 0 then 0 else (P j).coeff (k - 1)) - μ j * (P j).coeff k -
            β j * (P (j - 1)).coeff k := fun k => by
        rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul]
        cases k <;> simp [Polynomial.coeff_X_mul]
      have hβ_zero : ∀ k, j ≤ k → β j * (P (j - 1)).coeff k = 0 := fun k hk => by
        rcases j with _ | m
        · simp [hβ0]
        · have hdm := (ih m (by omega)).1
          simp only [Nat.add_sub_cancel]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      have htop : (P (j + 1)).coeff (j + 1) = 1 := by
        rw [hcoeff_rec, hβ_zero _ (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P j).natDegree < j + 1)]
        simp [hcj]
      have hdeg : (P (j + 1)).natDegree = j + 1 := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [hcoeff_rec, hβ_zero k (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P j).natDegree < k)]
          split_ifs
          · omega
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P j).natDegree < k - 1)]
            ring)
        (Polynomial.le_natDegree_of_ne_zero (by simp [htop]))
      have hc1 : (P (j + 1)).coeff j = (if j = 0 then 0 else (P j).coeff (j - 1)) - μ j := by
        rw [hcoeff_rec, hcj, mul_one, hβ_zero _ le_rfl, sub_zero]
      have hc2 : (if j + 1 ≤ 1 then 0 else (P (j + 1)).coeff (j + 1 - 2)) =
          (if j ≤ 1 then 0 else (P j).coeff (j - 2)) -
            μ j * (if j = 0 then 0 else (P j).coeff (j - 1)) - β j := by
        rcases j with _ | k
        · simp [hβ0]
        · have hck := (ih k (by omega)).2.1
          have hne : ¬ k + 1 + 1 ≤ 1 := by omega
          simp only [hne, ite_false, show k + 1 + 1 - 2 = k by omega, hcoeff_rec k,
            show k + 1 - 1 = k by omega, hck, mul_one, Nat.succ_ne_zero]
          cases k <;> simp
      refine ⟨hdeg, htop, ?_, ?_⟩
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sum_range_succ, hc1]
        linarith
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, sum_range_succ, hc1, hc2]
        have hring :
            ((if j = 0 then 0 else (P j).coeff (j - 1)) - μ j) ^ 2 -
              2 * ((if j ≤ 1 then 0 else (P j).coeff (j - 2)) -
                μ j * (if j = 0 then 0 else (P j).coeff (j - 1)) - β j) =
            ((if j = 0 then 0 else (P j).coeff (j - 1)) ^ 2 -
              2 * (if j ≤ 1 then 0 else (P j).coeff (j - 2))) + μ j ^ 2 + 2 * β j := by ring
        rw [hring, hs2j]
        ring

private lemma sum_muK_eq {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    2 * (q : ℚ) * ((e : ℚ) + ∑ k ∈ range e, muK q m k) =
      (e : ℚ) * (2 * (((m + 1 : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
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
  have hS2 : 6 * (q : ℚ) ^ 2 *
      (∑ i ∈ range e, muK q m i ^ 2 + 2 * ∑ i ∈ range e, betaK q m i) =
      6 * (e : ℚ) * (m : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 -
      6 * (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) - 2) * (e : ℚ) * ((e : ℚ) - 1) +
      ((q : ℚ) - 2) ^ 2 * (e : ℚ) * ((e : ℚ) - 1) * (2 * (e : ℚ) - 1) +
      6 * ((q : ℚ) - 1) * (e : ℚ) * ((e : ℚ) - 1) * (m : ℚ) -
      2 * ((q : ℚ) - 1) * (e : ℚ) * ((e : ℚ) - 1) * (2 * (e : ℚ) - 4) := by
    induction e with
    | zero => simp
    | succ k ihk =>
      rw [sum_range_succ, sum_range_succ]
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
  have hS1 : 2 * (q : ℚ) * ∑ k ∈ range e, muK q m k =
      (e : ℚ) * (2 * (((m + 1 : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1)) -
        2 * (q : ℚ) * (e : ℚ) := by
    linarith [sum_muK_eq hq m e]
  have hcomb :
      12 * (q : ℚ) ^ 2 *
        ((e : ℚ) * (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k) -
          (∑ k ∈ range e, muK q m k) ^ 2) =
      2 * (e : ℚ) * (6 * (q : ℚ) ^ 2 *
        (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k)) -
      3 * (2 * (q : ℚ) * ∑ k ∈ range e, muK q m k) ^ 2 := by ring
  rw [hcomb, hS1, hS2]
  ring

/-- Shifting a Lloyd splitting by `X ↦ X + 1` gives the monic Krawtchouk factorization over
`x i - 1`. -/
private lemma monicKraw_eq_prod_sub_one {q m e : ℕ} (hq : 1 ≤ q) {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q (m + 1) e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    monicKraw q m e = ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have h1 := congr_arg (fun P : Polynomial ℚ => P.comp (Polynomial.X + 1)) hsplit
  simp only [Polynomial.mul_comp, Polynomial.C_comp, lloydPoly_eq_krawtchouk_comp,
    Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
    add_sub_cancel_right, Polynomial.comp_X, Polynomial.prod_comp] at h1
  have hprod : ∏ i : Fin e, (Polynomial.X + 1 - Polynomial.C (x i : ℚ)) =
      ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) :=
    prod_congr rfl fun i _ => by
      rw [map_sub, map_one]
      ring
  rw [hprod] at h1
  have h2 := congr_arg (Polynomial.C (((q : ℚ) ^ e)⁻¹) * ·) h1
  simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero e hq0),
    map_one, one_mul] at h2
  rw [monicKraw, ← h2]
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
  let y : ℕ → ℚ := fun k => if h : k < e then (x ⟨k, h⟩ : ℚ) - 1 else 0
  have hy_eq : ∀ i : Fin e, y i = (x i : ℚ) - 1 := fun i => by simp [y, i.isLt]
  have hcomp : monicKraw q m e = ∏ k ∈ range e, (Polynomial.X - Polynomial.C (y k)) := by
    rw [monicKraw_eq_prod_sub_one hq hsplit, ← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun i _ => by rw [hy_eq]
  have ht := three_term_vieta_trace (monicKraw q m) (muK q m) (betaK q m)
    (monicKraw_zero q m) (by simp [betaK]) (fun j => by
      rcases j with _ | j
      · simp [monicKraw_zero, monicKraw_one hq, betaK]
      · exact monicKraw_three_term hq m j) e
  have hv := three_term_vieta_trace (fun j => ∏ k ∈ range j, (Polynomial.X - Polynomial.C (y k)))
    y 0 (by simp) rfl (fun j => by simp [prod_range_succ, mul_comm]) e
  rw [← hcomp] at hv
  have hs1_eq : ∑ i : Fin e, ((x i : ℚ) - 1) = ∑ k ∈ range e, muK q m k := by
    rw [← Fin.sum_univ_eq_sum_range y e] at hv
    simpa [hy_eq] using hv.2.2.1.symm.trans ht.2.2.1
  have hs2_eq : ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 =
      ∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => y k ^ 2) e] at hv
    simpa [hy_eq] using hv.2.2.2.symm.trans ht.2.2.2
  have hsub_sum : ∑ i : Fin e, ((x i : ℚ) - 1) = (∑ i : Fin e, (x i : ℚ)) - (e : ℚ) := by
    simp [sum_sub_distrib]
  refine ⟨?_, ?_⟩
  · have hsm := sum_muK_eq hq m e
    rw [show (∑ i : Fin e, (x i : ℚ)) = (e : ℚ) + ∑ k ∈ range e, muK q m k by
      linarith [hs1_eq, hsub_sum]]
    push_cast
    field_simp [he0]
    rw [hsm]
    ring
  · set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
    have hvar_id : (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 - (∑ i : Fin e, ((x i : ℚ) - 1)) ^ 2 := by
      have hexp : ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
          (∑ i : Fin e, ((x i : ℚ) - 1) ^ 2) - 2 * (μ - 1) * (∑ i : Fin e, ((x i : ℚ) - 1)) +
            (e : ℚ) * (μ - 1) ^ 2 := by
        simp_rw [show ∀ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
          ((x i : ℚ) - 1) ^ 2 - 2 * (μ - 1) * ((x i : ℚ) - 1) + (μ - 1) ^ 2 from fun _ => by ring]
        simp [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have hmu1 : (e : ℚ) * (μ - 1) = ∑ i : Fin e, ((x i : ℚ) - 1) := by
        have hμe : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ he0
        linarith [hsub_sum]
      rw [hexp]
      nlinarith [hmu1]
    have hsv := sum_varK_eq hq m e
    rw [← hs1_eq, ← hs2_eq, ← hvar_id] at hsv
    push_cast at hsv ⊢
    exact mul_left_cancel₀ he0 (by linarith [hsv])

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
    exact hn ▸ hstep ⟨k, by omega⟩ i hn.symm (ih ⟨k, by omega⟩ rfl)
      (hb (Fin.mk_lt_mk.mpr (by omega)))

/-- Every entry of a strictly increasing `x : Fin e → ℕ` lies between its endpoints `x 0` and
`x (e - 1)`. -/
lemma fin_strictMono_ends {e : ℕ} {x : Fin e → ℕ}
    (hx : StrictMono x) (i : Fin e) :
    x ⟨0, Nat.pos_of_ne_zero (by have := i.isLt; omega)⟩ ≤ x i ∧
      x i ≤ x ⟨e - 1, by have := i.isLt; omega⟩ :=
  ⟨hx.monotone (Nat.zero_le _), hx.monotone (show i.val ≤ e - 1 by omega)⟩

/-- Any injective sequence `a : Fin e → ℕ` can be sorted into a strictly increasing sequence
`b : Fin e → ℕ` having the same range and product. -/
private lemma exists_strictMono_reordering_of_injective {e : ℕ} {a : Fin e → ℕ}
    (hinj : Function.Injective a) :
    ∃ b : Fin e → ℕ, StrictMono b ∧ (∏ i : Fin e, b i) = (∏ i : Fin e, a i) ∧
      (∀ y, (∃ i, b i = y) ↔ (∃ i, a i = y)) := by
  set S : Finset ℕ := univ.image a
  have hScard : S.card = e := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  set emb : Fin e ↪o ℕ := S.orderEmbOfFin hScard
  have himg : univ.image emb = S := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    exact Set.ext_iff.mp (range_orderEmbOfFin S hScard) y
  refine ⟨emb, emb.strictMono, ?_, fun y => ?_⟩
  · calc ∏ i : Fin e, emb i = ∏ y ∈ univ.image emb, y :=
          (prod_image (f := id) (fun _ _ _ _ h => emb.injective h)).symm
      _ = ∏ y ∈ S, y := by rw [himg]
      _ = ∏ i : Fin e, a i := prod_image (f := id) (fun _ _ _ _ h => hinj h)
  · simpa [S, mem_image] using Finset.ext_iff.mp himg y

private lemma primeToPart_fac_lt_prod {p e₀ e : ℕ} (hp : Nat.Prime p) (g : ℕ → ℕ)
    (he₀ : e₀ ≤ e) (hbase : primeToPartAux p e₀.factorial < ∏ i ∈ range e₀, g i)
    (hstep : ∀ k, e₀ ≤ k → k + 1 ≤ g k) :
    primeToPartAux p e.factorial < ∏ i ∈ range e, g i := by
  induction e, he₀ using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rw [Nat.factorial_succ,
      (padicVal_mul hp (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)).1,
      prod_range_succ, mul_comm (primeToPartAux p (k + 1))]
    exact Nat.mul_lt_mul_of_lt_of_le' ih ((primeToPart_le p (k + 1)).trans (hstep k hk))
      (primeToPart_pos (Nat.succ_ne_zero k))

private lemma ratio_of_same_primeToPart {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    {i j : Fin e} (hij : i ≠ j) (hpart : primeToPartAux p (x i) = primeToPartAux p (x j)) :
    p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  have hstep : ∀ {u v : Fin e}, primeToPartAux p (x u) = primeToPartAux p (x v) →
      padicValAux p (x u) < padicValAux p (x v) →
      p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
    intro u v hpuv hlt
    have hpow : p * p ^ padicValAux p (x u) ≤ p ^ padicValAux p (x v) :=
      pow_succ' p _ ▸ Nat.pow_le_pow_right hp.pos hlt
    have hmul : p * x u ≤ x v := by
      rw [← primeToPart_mul_pow_padicVal p (x u), ← primeToPart_mul_pow_padicVal p (x v),
        hpuv, mul_left_comm]
      exact Nat.mul_le_mul_left _ hpow
    exact (Nat.mul_le_mul_left p (fin_strictMono_ends hx_mono u).1).trans
      (hmul.trans (fin_strictMono_ends hx_mono v).2)
  have hvi_ne : padicValAux p (x i) ≠ padicValAux p (x j) := fun hveq =>
    hx_mono.injective.ne hij <| by
      rw [← primeToPart_mul_pow_padicVal p (x i), ← primeToPart_mul_pow_padicVal p (x j),
        hpart, hveq]
  exact (lt_or_gt_of_ne hvi_ne).elim (hstep hpart) (hstep hpart.symm)

private lemma ratio_of_primeToPart_lb {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hprod : (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial)
    (g : ℕ → ℕ) (hg0 : g 0 ≤ 1)
    (hgstep : ∀ a b, ¬ p ∣ a → ¬ p ∣ b → a < b → ∀ k, g k ≤ a → g (k + 1) ≤ b)
    (hlt : primeToPartAux p e.factorial < ∏ i ∈ range e, g i) :
    p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  by_cases hinj : Function.Injective (fun i => primeToPartAux p (x i))
  · exfalso
    have hx_ne0 : ∀ i : Fin e, x i ≠ 0 := fun i h0 => by
      have hp0 : (∏ j : Fin e, primeToPartAux p (x j)) = 0 :=
        prod_eq_zero (mem_univ i) (Nat.eq_zero_of_le_zero (h0 ▸ primeToPart_le p 0))
      have hpos := primeToPart_pos (p := p) (Nat.factorial_ne_zero e)
      omega
    obtain ⟨b, hb_mono, hb_prod, hb_iff⟩ := exists_strictMono_reordering_of_injective hinj
    have hb_prop : ∀ i : Fin e, 1 ≤ b i ∧ ¬ p ∣ b i := fun i => by
      obtain ⟨j, hj⟩ := (hb_iff (b i)).mp ⟨i, rfl⟩
      exact ⟨hj ▸ primeToPart_pos (hx_ne0 j), hj ▸ not_dvd_primeToPart hp.two_le (hx_ne0 j)⟩
    have hge : ∏ i ∈ range e, g i ≤ ∏ i : Fin e, b i := by
      rw [← Fin.prod_univ_eq_prod_range g e]
      refine prod_le_prod fun i _ => fin_strictMono_ge g hb_mono
        (fun j _ => hg0.trans (hb_prop j).1)
        (fun jp j hstep hle hlt' => hstep ▸
          hgstep (b jp) (b j) (hb_prop jp).2 (hb_prop j).2 hlt' jp.val hle) i
    rw [hb_prod, hprod] at hge
    omega
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hpart, hij⟩ := hinj
    exact ratio_of_same_primeToPart hp he hx_mono hij hpart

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
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine ratio_of_primeToPart_lb hp he hx_mono hprod (fun k => 2 * k + 1) le_rfl
      (fun a b ha hb hlt k hk => by omega)
      (primeToPart_fac_lt_prod hp _ he ?_ (fun k _ => by omega))
    rw [show (2 : ℕ).factorial = 2 ^ 1 from rfl, (padicVal_pow_self (p := 2) le_rfl).1]
    decide
  · rintro rfl he3
    refine ratio_of_primeToPart_lb hp he hx_mono hprod (fun k => 3 * (k / 2) + k % 2 + 1) le_rfl
      (fun a b ha hb hlt k hk => by omega)
      (primeToPart_fac_lt_prod hp _ he3 ?_ (fun k _ => by omega))
    rw [(primeToPart_and_padicVal_unique (Nat.le_succ 2) (by decide)
      (by decide : 2 * 3 ^ 1 = (3 : ℕ).factorial)).1]
    decide
  · intro hp3
    by_cases hinj : Function.Injective (fun i => primeToPartAux p (x i))
    · obtain ⟨b, hb_mono, hb_prod, hb_iff⟩ := exists_strictMono_reordering_of_injective hinj
      have hb_pos : ∀ i : Fin e, 1 ≤ b i := fun i =>
        Nat.pos_of_ne_zero <| prod_ne_zero_iff.mp
          ((hb_prod.trans hprod).symm ▸ Nat.ne_of_gt (primeToPart_pos (Nat.factorial_ne_zero e)))
          i (mem_univ i)
      have hge_term : ∀ i : Fin e, i.val + 1 ≤ b i :=
        fin_strictMono_ge (· + 1) hb_mono (fun j _ => hb_pos j) (fun _ _ _ _ _ => by omega)
      have hle_fac : ∏ i : Fin e, b i ≤ ∏ i : Fin e, (i.val + 1) := by
        rw [hb_prod, hprod, Fin.prod_univ_eq_prod_range (· + 1) e, prod_range_add_one_eq_factorial]
        exact primeToPart_le p e.factorial
      have hbe : ∀ i : Fin e, b i = i.val + 1 := fun i => by
        by_contra hne
        have hstrict : ∏ j : Fin e, (j.val + 1) < ∏ j : Fin e, b j := by
          rw [← mul_prod_erase univ (fun j : Fin e => j.val + 1) (mem_univ i),
            ← mul_prod_erase univ b (mem_univ i)]
          exact Nat.mul_lt_mul_of_lt_of_le' (lt_of_le_of_ne (hge_term i) (Ne.symm hne))
            (prod_le_prod fun j _ => hge_term j) (prod_pos fun j _ => Nat.succ_pos _)
        omega
      obtain ⟨i₁, hi₁⟩ := (hb_iff 1).mp ⟨⟨0, by omega⟩, hbe ⟨0, by omega⟩⟩
      obtain ⟨i₂, hi₂⟩ := (hb_iff 2).mp ⟨⟨1, by omega⟩, hbe ⟨1, by omega⟩⟩
      have hx1 : x i₁ = p ^ padicValAux p (x i₁) := by
        simpa [hi₁] using (primeToPart_mul_pow_padicVal p (x i₁)).symm
      have hx2 : x i₂ = 2 * p ^ padicValAux p (x i₂) := by
        simpa [hi₂] using (primeToPart_mul_pow_padicVal p (x i₂)).symm
      obtain ⟨h01, h1e⟩ := fin_strictMono_ends hx_mono i₁
      obtain ⟨h02, h2e⟩ := fin_strictMono_ends hx_mono i₂
      by_cases hv : padicValAux p (x i₁) ≤ padicValAux p (x i₂)
      · have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos hv)
        omega
      · have := pow_succ' p (padicValAux p (x i₂)) ▸
          Nat.pow_le_pow_right hp.pos (by omega : padicValAux p (x i₂) + 1 ≤ padicValAux p (x i₁))
        have := Nat.mul_le_mul_right (p ^ padicValAux p (x i₂)) hp3
        omega
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hpart, hij⟩ := hinj
      have hpr := ratio_of_same_primeToPart hp he hx_mono hij hpart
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
    rw [← hvol, sum_range_succ']
    simp
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  have hqpow : q ^ n = q ^ k * q ^ s := by rw [← pow_add, hks]
  rw [hq, hvol, hqpow] at hpack
  exact Nat.eq_of_mul_eq_mul_right hqs_pos hpack

end RootRatios

end Cslib.Code.TietavainenGolay
