/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.LloydRoots
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Binary Prime-Power Elimination (`q = p^f ≥ 3, e ≥ 2`)

This module proves the non-binary half of the Tietäväinen–van Lint–Zinoviev–Leontiev theorem:
over any prime-power alphabet `|α| = p^f ≥ 3`, the only nontrivial `e`-perfect code with `e ≥ 2`
and `n ≥ 2e + 1` has ternary Golay parameters `(n, q, e) = (11, 3, 2)` and cardinality `3^6`
(`primePow_q_ge3_e_ge2_classification`).

## Main results

* `Cslib.Code.TietavainenGolay.primePow_q_ge3_e_ge2_classification`: complete elimination of all
  prime-power parameters `q = p^f ≥ 3, e ≥ 2, n ≥ 2e + 1` except `(11, 3, 2)`.

## Implementation notes

* Combining the Lloyd root mean/variance identities (`lloyd_roots_vieta_and_var`) with an
  extreme-root ratio `r * x₀ ≤ t * x_{e-1}` yields a quadratic upper bound on `A = (n - e)(q - 1)`
  (`var_ineq_of_root_ratio`), which conflicts with the exponential lower bound
  `p^(e*f - (e - 2)/(p - 1)) + 1 ≤ n` in every regime (`p = 2, f ≥ 2`, `p = 3, f = 1, e ≥ 3`,
  `p = 3, f ≥ 2`, and `p ≥ 5`).
* The unique finite window `q = 3, e = 2, 10 ≤ n ≤ 16` is checked by prime-to-`3` factorization of
  `sphereVol 3 n 2 = 2n^2 + 1` (`ternary_e2_eq_11`), leaving only `n = 11`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Variance Inequality from Extreme-Root Ratios -/

section VarianceInequality

private lemma var_ineq_of_root_ratio {q n e r t : ℕ} (hq : 2 ≤ q) (he : 2 ≤ e) (hen : e ≤ n)
    (htr : t < r) {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hratio : r * x ⟨0, by omega⟩ ≤ t * x ⟨e - 1, by omega⟩)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q n e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) + 2 * e * (e ^ 2 - 1) * q ^ 2) := by
  have hv := lloyd_roots_vieta_and_var (by omega) (by omega) (by omega) hsplit
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  set x0 : ℚ := (x ⟨0, by omega⟩ : ℚ)
  set xe : ℚ := (x ⟨e - 1, by omega⟩ : ℚ)
  have he_pos : (0 : ℚ) < (e : ℚ) := by positivity
  have h0_lt : (⟨0, by omega⟩ : Fin e) < ⟨e - 1, by omega⟩ := by
    change 0 < e - 1
    omega
  -- Bound `(r - t) * μ < r * (xe - x0)` and compare `(xe - x0)^2` to `2 * ∑ (x_i - μ)^2`.
  have hmu_lt : μ < xe := by
    have hstr : ∑ i : Fin e, (x i : ℚ) < ∑ _i : Fin e, xe :=
      sum_lt_sum (fun i _ => Nat.cast_le.mpr (fin_strictMono_ends hx_mono i).2)
        ⟨⟨0, by omega⟩, mem_univ _, Nat.cast_lt.mpr (hx_mono h0_lt)⟩
    rw [div_lt_iff₀ he_pos]
    simpa [mul_comm] using hstr
  have hgap : ((r : ℚ) - (t : ℚ)) * μ < (r : ℚ) * (xe - x0) := by
    have hrat_q : (r : ℚ) * x0 ≤ (t : ℚ) * xe := by
      dsimp only [x0, xe]
      exact_mod_cast hratio
    have hrt : (t : ℚ) < (r : ℚ) := Nat.cast_lt.mpr htr
    nlinarith
  have hcs : (xe - x0) ^ 2 ≤ 2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have h2sum : (x0 - μ) ^ 2 + (xe - μ) ^ 2 ≤ ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
      have hle := sum_le_sum_of_subset_of_nonneg
        (subset_univ ({⟨0, by omega⟩, ⟨e - 1, by omega⟩} : Finset (Fin e)))
        (fun i _ _ => sq_nonneg ((x i : ℚ) - μ))
      rwa [sum_pair h0_lt.ne] at hle
    nlinarith [sq_nonneg ((xe - μ) + (x0 - μ))]
  have hmu_pos : 0 < μ := by
    have hA_nn : (0 : ℚ) ≤ ((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1) := by cast_nlinarith [hen, hq]
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    nlinarith [hv.1]
  have hsq : ((r : ℚ) - (t : ℚ)) ^ 2 * μ ^ 2 <
      (r : ℚ) ^ 2 * (2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by
    have hrt : (0 : ℚ) < (r : ℚ) - (t : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr htr)
    have h1 : (((r : ℚ) - (t : ℚ)) * μ) ^ 2 < ((r : ℚ) * (xe - x0)) ^ 2 := by
      nlinarith [mul_pos hrt hmu_pos]
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (r : ℚ))]
  have hmul : 3 * ((r : ℚ) - (t : ℚ)) ^ 2 * (2 * (q : ℚ) * μ) ^ 2 <
      2 * (r : ℚ) ^ 2 * (12 * (q : ℚ) ^ 2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by
    nlinarith [mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℚ) < 12 * (q : ℚ) ^ 2)]
  rw [hv.1, hv.2] at hmul
  have hq_ineq :
      ((3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 : ℕ) : ℚ) <
      ((r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) +
        2 * e * (e ^ 2 - 1) * q ^ 2) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub htr.le, Nat.cast_sub hen, Nat.cast_sub (show 1 ≤ q by omega),
      Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_sub (show 1 ≤ e ^ 2 by nlinarith)]
    convert hmul using 1
    ring
  exact_mod_cast hq_ineq

private lemma refute_var_of_S1_S2 {q e r t A : ℕ} (htr : t < r) (he : 2 ≤ e) (hq : 2 ≤ q)
    (hS1 : 2 * r ^ 2 * e * (e - 1) ≤ (r - t) ^ 2 * A)
    (hS2 : r ^ 2 * e * (e - 1) * q ≤ 6 * (r - t) ^ 2 * A)
    (hineq : 3 * (r - t) ^ 2 * (2 * A + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * A + 2 * e * (e ^ 2 - 1) * q ^ 2)) : False := by
  have hrt1 : (1 : ℤ) ≤ ((r - t : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ r - t by omega)
  zify [show 1 ≤ e by omega, show 1 ≤ e ^ 2 by nlinarith] at hS1 hS2 hineq
  have h1 : (24 : ℤ) * r ^ 2 * e * (e - 1) * A ≤ 12 * ((r - t : ℕ) : ℤ) ^ 2 * A ^ 2 := by
    nlinarith
  have h2 : (2 : ℤ) * r ^ 2 * e * (e ^ 2 - 1) * q ^ 2 ≤
      12 * ((r - t : ℕ) : ℤ) ^ 2 * A * q * (e + 1) := by
    have : (0 : ℤ) ≤ q * (e + 1) := by positivity
    nlinarith [show (2 : ℤ) * r ^ 2 * e * (e ^ 2 - 1) * q ^ 2 =
      2 * (r ^ 2 * e * (e - 1) * q) * (q * (e + 1)) by ring]
  have h3 : (0 : ℤ) < 3 * ((r - t : ℕ) : ℤ) ^ 2 * q ^ 2 * (e + 1) ^ 2 := by positivity
  nlinarith

private lemma refute_var_of_exp_bound {q n e r t c M : ℕ}
    (htr : t < r) (he : 2 ≤ e) (hq : 2 ≤ q)
    (hn : M + 1 ≤ n) (heb : c * e * (e - 1) * q + e ≤ M)
    (h1 : 2 * r ^ 2 ≤ (r - t) ^ 2 * c * q * (q - 1))
    (h2 : r ^ 2 ≤ 6 * (r - t) ^ 2 * c * (q - 1))
    (hineq : 3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) + 2 * e * (e ^ 2 - 1) * q ^ 2)) :
    False := by
  have hA : c * e * (e - 1) * q * (q - 1) ≤ (n - e) * (q - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hS1_a := Nat.mul_le_mul_right (e * (e - 1)) h1
  have hS1_b := Nat.mul_le_mul_left ((r - t) ^ 2) hA
  have hS2_a := Nat.mul_le_mul_right (e * (e - 1) * q) h2
  have hS2_b := Nat.mul_le_mul_left (6 * (r - t) ^ 2) hA
  exact refute_var_of_S1_S2 htr he hq (by linarith) (by linarith) hineq

end VarianceInequality

/-! ### Exponential Lower Bounds by Prime Characteristic -/

section ExponentialBounds

private lemma quad_linear_step_le {A B x y c : ℕ}
    (h1 : x * (x - 1) ≤ y * (y - 1) * c) (h2 : x ≤ y * c) :
    A * x * (x - 1) + B * x ≤ (A * y * (y - 1) + B * y) * c := by
  have := Nat.mul_le_mul_left A h1
  have := Nat.mul_le_mul_left B h2
  linarith

private lemma quad_linear_step_succ_le {a q c e : ℕ} (hc : 3 ≤ c) (he : 2 ≤ e) :
    a * (e + 1) * e * q + (e + 1) ≤ (a * e * (e - 1) * q + e) * c := by
  have h1 : (e + 1) * e ≤ e * (e - 1) * c := by
    zify [show 1 ≤ e by omega] at hc he ⊢
    have : (e : ℤ) + 1 ≤ ((e : ℤ) - 1) * (c : ℤ) := by nlinarith
    nlinarith
  have h := quad_linear_step_le (A := a * q) (B := 1) (x := e + 1) (y := e) (c := c)
    (by rwa [Nat.add_sub_cancel]) (by nlinarith)
  simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using h

private lemma exp_bound_p2_f2 {e : ℕ} (he : 2 ≤ e) :
    8 * e * (e - 1) ≤ 3 * (2 ^ (e + 2) + 1 - e) := by
  have hpow : 3 * e * (e - 1) + e ≤ 2 ^ (e + 2) := by
    by_cases he2 : e = 2
    · subst he2
      decide
    · have he3 : 3 ≤ e := by omega
      clear he he2
      induction e, he3 using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ]
        have hstep : 3 * (k + 1) * k + (k + 1) ≤ (3 * k * (k - 1) + k) * 2 := by
          have hq : (k + 1) * (k + 1 - 1) ≤ k * (k - 1) * 2 := by
            rw [Nat.add_sub_cancel]
            zify [show 1 ≤ k by omega]
            nlinarith
          simpa using quad_linear_step_le (A := 3) (B := 1) (x := k + 1) (y := k) (c := 2)
            hq (by omega)
        exact hstep.trans (Nat.mul_le_mul_right 2 ih)
  have h1 : 3 * e * (e - 1) ≤ 2 ^ (e + 2) + 1 - e := by omega
  nlinarith

private lemma exp_bound_p2_fge3 {f e : ℕ} (hf : 3 ≤ f) (he : 2 ≤ e) :
    2 * e * (e - 1) * 2 ^ f + e ≤ 2 ^ (e * (f - 1) + 2) := by
  induction e, he using Nat.le_induction with
  | base =>
    have h8 : 2 ^ 3 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
    rw [show 2 * (f - 1) + 2 = f * 2 by omega, pow_mul]
    nlinarith
  | succ k hk ih =>
    have h4 : 2 ^ 2 ≤ 2 ^ (f - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show (k + 1) * (f - 1) + 2 = k * (f - 1) + 2 + (f - 1) by ring, pow_add]
    exact (quad_linear_step_succ_le (by decide) hk).trans
      ((Nat.mul_le_mul_right 4 ih).trans (Nat.mul_le_mul_left _ h4))

private lemma exp_bound_p3_fge2 {f e : ℕ} (hf : 2 ≤ f) (he : 2 ≤ e) :
    3 * e * (e - 1) * 3 ^ f + e ≤ 3 ^ (e * f - (e - 2) / 2) := by
  have h9 : 3 ^ 2 ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hf
  induction e, he using Nat.le_induction with
  | base =>
    rw [show 2 * f - (2 - 2) / 2 = f * 2 by omega, pow_mul]
    nlinarith
  | succ k hk ih =>
    have hsub : k * f - (k - 2) / 2 + 1 ≤ (k + 1) * f - (k + 1 - 2) / 2 := by
      have hkf : k ≤ k * f := Nat.le_mul_of_pos_right k (by omega)
      have hadd : (k + 1) * f = k * f + f := by ring
      omega
    exact (quad_linear_step_succ_le le_rfl hk).trans <|
      (Nat.mul_le_mul_right 3 ih).trans (pow_succ 3 _ ▸ Nat.pow_le_pow_right (by decide) hsub)

private lemma exp_bound_p3_f1_ge5 {e : ℕ} (he : 5 ≤ e) :
    9 * e * (e - 1) ≤ 4 * (3 ^ (e - (e - 2) / 2) + 1 - e) := by
  have hmain : ∀ k, 5 ≤ k → 9 * k * (k - 1) + 4 * k ≤ 4 * 3 ^ (k - (k - 2) / 2) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk6 : k ≤ 6
      · interval_cases k <;> decide
      · have hih := ih (k - 2) (by omega) (by omega)
        rw [show k - (k - 2) / 2 = (k - 2 - (k - 2 - 2) / 2) + 1 by omega, pow_succ]
        have hstep : 9 * k * (k - 1) + 4 * k ≤
            (9 * (k - 2) * (k - 2 - 1) + 4 * (k - 2)) * 3 :=
          quad_linear_step_le (A := 9) (B := 4) (x := k) (y := k - 2) (c := 3)
            (by
              rw [Nat.sub_sub]
              zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]
              nlinarith [show (7 : ℤ) ≤ k by omega])
            (by omega)
        linarith [Nat.mul_le_mul_right 3 hih]
  have := hmain e he
  omega

private lemma exp_bound_pge5 {p f e : ℕ} (hp : 5 ≤ p) (hf : 1 ≤ f) (he : 2 ≤ e) :
    2 * e * (e - 1) * p ^ f + e ≤ p ^ (e * f - (e - 2) / (p - 1)) := by
  have hq5 : 5 ≤ p ^ f := hp.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) hf))
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hle4 : e ≤ 4
    · rw [Nat.div_eq_of_lt (by omega : e - 2 < p - 1), Nat.sub_zero, mul_comm e f, pow_mul]
      have h25 : 5 ^ 2 ≤ (p ^ f) ^ 2 := Nat.pow_le_pow_left hq5 2
      have h125 : 5 ^ 3 ≤ (p ^ f) ^ 3 := Nat.pow_le_pow_left hq5 3
      interval_cases e
      · nlinarith
      · rw [pow_succ]
        nlinarith
      · rw [pow_succ]
        nlinarith
    · have hih := ih (e - 2) (by omega) (by omega)
      have hdiv_step : (e - 2) / (p - 1) ≤ (e - 2 - 2) / (p - 1) + 1 := by
        have h1 : (e - 2) / (p - 1) ≤ (e - 4 + (p - 1)) / (p - 1) :=
          Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ (by omega), show e - 4 = e - 2 - 2 by omega] at h1
        exact h1
      have hsub_ge : (e - 2) * f - (e - 2 - 2) / (p - 1) + 1 ≤ e * f - (e - 2) / (p - 1) := by
        have hmul : e * f = (e - 2) * f + 2 * f := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hb1 : e - 2 ≤ (e - 2) * f := Nat.le_mul_of_pos_right _ hf
        have hb2 : (e - 2 - 2) / (p - 1) ≤ e - 2 - 2 := Nat.div_le_self _ _
        omega
      have hpow : p ^ ((e - 2) * f - (e - 2 - 2) / (p - 1)) * 5 ≤
          p ^ (e * f - (e - 2) / (p - 1)) :=
        (Nat.mul_le_mul_left _ hp).trans <|
          pow_succ p _ ▸ Nat.pow_le_pow_right (by omega) hsub_ge
      have hstep : 2 * e * (e - 1) * p ^ f + e ≤
          (2 * (e - 2) * (e - 2 - 1) * p ^ f + (e - 2)) * 5 := by
        have h := quad_linear_step_le (A := 2 * p ^ f) (B := 1) (x := e) (y := e - 2) (c := 5)
          (by
            rw [Nat.sub_sub]
            zify [show 1 ≤ e by omega, show 2 ≤ e by omega, show 3 ≤ e by omega]
            nlinarith [show (5 : ℤ) ≤ e by omega, sq_nonneg ((e : ℤ) - 5)])
          (by omega)
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      exact hstep.trans ((Nat.mul_le_mul_right 5 hih).trans hpow)

end ExponentialBounds

/-! ### Finite Window Check and Non-Binary Prime-Power Classification -/

section NonBinaryClassification

private lemma ternary_e2_eq_11 {α : Type u} [Fintype α] [DecidableEq α]
    {n : ℕ} (hq : Fintype.card α = 3 ^ 1) (hn10 : 10 ≤ n) (hn16 : n ≤ 16)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 2 C) :
    n = 11 ∧ C.card = 3 ^ 6 := by
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode Nat.prime_three hq hC
  have hpt1 : primeToPartAux 3 (sphereVol 3 n 2) = 1 := by
    rw [pow_one] at hvol
    exact hvol ▸ (padicVal_pow_self (Nat.le_succ 2)).1
  have hn11 : n = 11 := by
    interval_cases n
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 67) (v := 1)
        (by decide) (by decide) (by decide))
    · rfl
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 289) (v := 0)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 113) (v := 1)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 131) (v := 1)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 451) (v := 0)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor (Nat.le_succ 2) (a := 19) (v := 3)
        (by decide) (by decide) (by decide))
  subst hn11
  exact ⟨rfl, card_of_perfectCode_sphereVol_pow (q := 3) (s := 5) (k := 6)
    (by simpa using hq) hC (by decide) rfl⟩

/-- Eliminate characteristic `p = 2` with extension degree `f ≥ 2` and radius `e ≥ 2`. -/
private lemma elim_p2_f_ge2 {f n e : ℕ} (hf2 : 2 ≤ f) (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n)
    (hn_raw : 2 ^ (e * f - (e - 2) / (2 - 1)) + 1 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hrat : 2 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (2 ^ f) n e =
      Polynomial.C (((2 ^ f : ℕ) : ℚ) ^ e) *
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    False := by
  set q := 2 ^ f
  have hq2 : 2 ≤ q := (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hf2)
  have hineq := var_ineq_of_root_ratio hq2 he (by omega) (by omega : 1 < 2)
    hx_mono (by simpa using hrat) hsplit
  have hE : e * f - (e - 2) / (2 - 1) = e * (f - 1) + 2 := by
    have hmul : e * f = e * (f - 1) + e := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ f)]
    simp only [Nat.reduceSub, Nat.div_one]
    omega
  have hn_lb : 2 ^ (e * (f - 1) + 2) + 1 ≤ n := hE ▸ hn_raw
  by_cases hf2eq : f = 2
  · subst hf2eq
    have h8 : 8 * e * (e - 1) ≤ (n - e) * (q - 1) :=
      (exp_bound_p2_f2 he).trans (by
        have hsub : 2 ^ (e + 2) + 1 - e ≤ n - e := by
          have : 2 ^ (e + 2) + 1 ≤ n := by simpa using hn_lb
          omega
        change 3 * (2 ^ (e + 2) + 1 - e) ≤ (n - e) * 3
        linarith)
    exact refute_var_of_S1_S2 (q := q) (e := e) (r := 2) (t := 1) (A := (n - e) * (q - 1))
      (by omega) he hq2 (by simpa using h8)
      (by
        change 4 * e * (e - 1) * 4 ≤ 6 * 1 * ((n - e) * (q - 1))
        have h16 : 4 * e * (e - 1) * 4 = 2 * (8 * e * (e - 1)) := by ring
        omega)
      hineq
  · have hf3 : 3 ≤ f := by omega
    have hq8 : 8 ≤ q := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hf3)
    have hq7 : 7 ≤ q - 1 := by omega
    exact refute_var_of_exp_bound (by omega : 1 < 2) he hq2 hn_lb (exp_bound_p2_fge3 hf3 he)
      (by nlinarith) (by omega) hineq

/-- Eliminate ternary (`q = 3`) perfect codes with radius `e ≥ 3`. -/
private lemma elim_p3_f1_e_ge3 {n e : ℕ} (he3 : 3 ≤ e) (hn : 2 * e + 1 ≤ n)
    (hn_raw : 3 ^ (e * 1 - (e - 2) / (3 - 1)) + 1 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hrat : 3 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (3 ^ 1) n e =
      Polynomial.C (((3 ^ 1 : ℕ) : ℚ) ^ e) *
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    False := by
  have hineq := var_ineq_of_root_ratio (q := 3 ^ 1) (by decide) (by omega) (by omega)
    (by omega : 1 < 3) hx_mono (by simpa using hrat) hsplit
  by_cases he4 : e ≤ 4
  · interval_cases e
    · norm_num at hn_raw hineq
      zify [show 3 ≤ n by omega] at hn_raw hineq
      nlinarith
    · norm_num at hn_raw hineq
      zify [show 4 ≤ n by omega] at hn_raw hineq
      nlinarith
  · have heb := exp_bound_p3_f1_ge5 (by omega : 5 ≤ e)
    have hA : 2 * (3 ^ (e - (e - 2) / 2) + 1 - e) ≤ (n - e) * (3 ^ 1 - 1) := by
      have : 3 ^ (e - (e - 2) / 2) + 1 ≤ n := by simpa using hn_raw
      omega
    exact refute_var_of_S1_S2 (q := 3 ^ 1) (e := e) (r := 3) (t := 1)
      (A := (n - e) * (3 ^ 1 - 1)) (by omega) (by omega) (by decide)
      (by linarith) (by linarith) hineq

/-- Complete non-binary prime-power classification for `e ≥ 2`: over any finite alphabet of size
`q = p^f ≥ 3`, every `e`-perfect code with `e ≥ 2` and `n ≥ 2e + 1` has ternary Golay parameters
`(n, q, e) = (11, 3, 2)` and cardinality `3^6`. -/
lemma primePow_q_ge3_e_ge2_classification {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hq : Fintype.card α = p ^ f)
    (hq3 : 3 ≤ p ^ f) (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    n = 11 ∧ p ^ f = 3 ∧ e = 2 ∧ C.card = 3 ^ 6 := by
  have hf : 1 ≤ f := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq3
  have hq2 : 2 ≤ p ^ f := by omega
  obtain ⟨x, hx_mono, _, _, hsplit⟩ := lloyd_theorem (by omega) (by omega) (by omega) hC
  rw [hq] at hsplit
  have hprod := primePow_lloyd_prod_primeToPart hp hq hC hsplit
  have hlen := primePow_lloyd_length_lb hp (by omega) (by omega) hsplit
  have hrat := root_ratio_primePow hp he hx_mono hprod
  -- Dispatch by characteristic `p = 2`, `p = 3`, or `p ≥ 5`.
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    have hf2 : 2 ≤ f := by
      by_contra hlt
      have : f = 1 := by omega
      subst this
      norm_num at hq3
    exact elim_p2_f_ge2 hf2 he hn hlen hx_mono (hrat.ratio_p2 rfl) hsplit
  · by_cases hp3 : p = 3
    · subst hp3
      by_cases hf1 : f = 1
      · subst hf1
        by_cases he2 : e = 2
        · -- Unique survivor window: `q = 3, e = 2, 10 ≤ n ≤ 16`.
          subst he2
          have hineq := var_ineq_of_root_ratio hq2 (by omega) (by omega)
            (by omega : 2 < 3) hx_mono (hrat.ratio_odd (by omega)) hsplit
          have hn_ge10 : 10 ≤ n := by
            norm_num at hlen
            exact hlen
          have hn_le16 : n ≤ 16 := by
            norm_num at hineq
            zify [show 2 ≤ n by omega] at hineq ⊢
            nlinarith
          obtain ⟨hn11, hC6⟩ := ternary_e2_eq_11 hq hn_ge10 hn_le16 hC
          exact ⟨hn11, rfl, rfl, hC6⟩
        · exact False.elim <| elim_p3_f1_e_ge3 (by omega) hn hlen hx_mono
            (hrat.ratio_p3_ge3 rfl (by omega)) hsplit
      · exfalso
        have hf2 : 2 ≤ f := by omega
        have hineq := var_ineq_of_root_ratio hq2 he (by omega)
          (by omega : 2 < 3) hx_mono (hrat.ratio_odd (by omega)) hsplit
        have hq9 : 9 ≤ 3 ^ f :=
          (by decide : 9 = 3 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) hf2)
        have hq8 : 8 ≤ 3 ^ f - 1 := by omega
        exact refute_var_of_exp_bound (by omega : 2 < 3) he hq2 (by simpa using hlen)
          (exp_bound_p3_fge2 hf2 he) (by nlinarith) (by omega) hineq
    · exfalso
      have hp5 : 5 ≤ p := by
        have := hp.two_le
        have : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        omega
      have hineq := var_ineq_of_root_ratio hq2 he (by omega)
        (by omega : 2 < 3) hx_mono (hrat.ratio_odd (by omega)) hsplit
      have hq5 : 5 ≤ p ^ f :=
        hp5.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hf))
      have hq4 : 4 ≤ p ^ f - 1 := by omega
      exact refute_var_of_exp_bound (by omega : 2 < 3) he hq2 hlen
        (exp_bound_pge5 hp5 hf he) (by nlinarith) (by omega) hineq

end NonBinaryClassification

end Cslib.Code.TietavainenGolay
