/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trigonometric Positivity for Dirichlet `L`-Functions

Intermediate unregistered step module in the Dirichlet `L`-function zero-free region series
establishing the von Mangoldt Dirichlet series identity for `-deriv (LFunction χ) s / LFunction χ s`
on `1 < s.re`, general cosine-polynomial positivity for `-Re(L'/L(σ + k * t * I, χ ^ k))`, and
its classical `3-4-1`, `(1 + χ)`, and `(1 + χ₁)(1 + χ₂)` specializations.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.neg_logDeriv_LFunction_eq_LSeries`:
  `-deriv (LFunction χ) s / LFunction χ s = LSeries (↗χ * ↗Λ) s` for `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_nonneg`:
  `0 ≤ ∑ k ∈ S, a k * (-deriv (LFunction (χ ^ k)) (σ + (k * t : ℝ) * I) / ...).re` whenever
  `∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ)` and `1 < σ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_sum_neg_logDeriv_LFunction_three_four_one`,
  `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_one_add_char_nonneg`, and
  `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_two_quad_nonneg`:
  the `3-4-1`, `(1 + χ)`, and `(1 + χ₁)(1 + χ₂)` logarithmic-derivative positivity inequalities.

## References

* H. Kadiri, *An Explicit Zero-Free Region for the Dirichlet L-Functions* [Kadiri2005LFunctions]
  (§1, p. 2, unsmoothed `κ = δ = 0`, `f ≡ 1` cosine-polynomial reduction; note
  `re_sum_neg_logDeriv_LFunction_nonneg` drops the paper's `a k ≥ 0` side condition).
* H. Davenport, *Multiplicative Number Theory* [Davenport2000] (topic-level background).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open Complex Finset
open ArithmeticFunction hiding log
open DirichletCharacter (LFunction)
open scoped BigOperators LSeries.notation

variable {N : ℕ} [NeZero N]

/-- For `1 < s.re`, `-deriv (LFunction χ) s / LFunction χ s` equals the Dirichlet series of
`n ↦ χ (n : ZMod N) * Λ n`. -/
theorem neg_logDeriv_LFunction_eq_LSeries (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -deriv (LFunction χ) s / LFunction χ s = LSeries (↗χ * ↗Λ) s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

omit [NeZero N] in
private lemma unit_char_mul_cpow_re_eq_cos (χ : DirichletCharacter ℂ N) {n : ℕ}
    (hn : IsUnit (n : ZMod N)) (hn_pos : 0 < n) {σ t : ℝ} (k : ℕ) :
    let w : ℂ := χ (n : ZMod N) * (n : ℂ) ^ (-(t : ℂ) * I)
    ((χ ^ k) (n : ZMod N) * (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I))).re =
      (n : ℝ) ^ (-σ) * Real.cos (k * w.arg) := by
  intro w
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_mul, ← hn.unit_spec, χ.unit_norm_eq_one, one_mul,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    simp
  have hexp : Complex.exp ((w.arg : ℂ) * I) = w := by
    simpa only [hw_norm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
  have hw_pow : Complex.exp (((k * w.arg : ℝ) : ℂ) * I) = w ^ k := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_natCast_mul, hexp]
  have hpow : (n : ℂ) ^ (-((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ k := by
    rw [neg_add, ← Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
      show -((k : ℂ) * (t : ℂ) * I) = (k : ℂ) * (-(t : ℂ) * I) by ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn_pos.ne'),
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.cpow_nat_mul]
  rw [← hn.unit_spec, MulChar.pow_apply_coe, hn.unit_spec, hpow, mul_left_comm, ← mul_pow,
    show χ (n : ZMod N) * (n : ℂ) ^ (-(t : ℂ) * I) = w from rfl,
    ← hw_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **General Cosine-Polynomial Positivity for `-Re(L'/L)`** (`[Kadiri2005LFunctions]`, §1, p. 2,
unsmoothed `κ = δ = 0`, `f ≡ 1` case): for `1 < σ`, `t : ℝ`, and any trigonometric cosine
polynomial `θ ↦ ∑ k ∈ S, a k * cos (k * θ)` that is everywhere nonnegative on `ℝ`,
`0 ≤ ∑ k ∈ S, a k * (-deriv (LFunction (χ ^ k)) (σ + k * t * I) / LFunction (χ ^ k) ...).re`. -/
theorem re_sum_neg_logDeriv_LFunction_nonneg (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {S : Finset ℕ} {a : ℕ → ℝ}
    (hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ S, a k * Real.cos (k * θ)) :
    0 ≤ ∑ k ∈ S, a k *
      (-deriv (LFunction (χ ^ k)) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) /
        LFunction (χ ^ k) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)).re := by
  have hs : ∀ k : ℕ, 1 < ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I).re := fun k => by simpa using hσ
  have hsum : ∀ k ∈ S, Summable (fun n : ℕ => a k *
      (LSeries.term (↗(χ ^ k) * ↗Λ) ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I) n).re) := fun k _ =>
    (Complex.reCLM.summable
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ k) (hs k))).mul_left (a k)
  rw [Finset.sum_congr rfl fun k _ => by
      rw [neg_logDeriv_LFunction_eq_LSeries (χ ^ k) (hs k), LSeries,
        Complex.re_tsum (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ k) (hs k)),
        ← tsum_mul_left],
    ← Summable.tsum_finsetSum hsum]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  by_cases hunit : IsUnit (n : ZMod N)
  · set w : ℂ := χ (n : ZMod N) * (n : ℂ) ^ (-(t : ℂ) * I)
    rw [Finset.sum_congr rfl fun k _ => by
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
          mul_right_comm, mul_comm _ ((Λ n : ℝ) : ℂ), Complex.re_ofReal_mul,
          unit_char_mul_cpow_re_eq_cos χ hunit (Nat.pos_of_ne_zero hn) k,
          mul_left_comm (a k) (Λ n), mul_left_comm (a k) ((n : ℝ) ^ (-σ)), ← mul_assoc],
      ← Finset.mul_sum]
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (hP w.arg)
  · refine Finset.sum_nonneg fun k _ => ?_
    simp [LSeries.term_of_ne_zero hn, MulChar.map_nonunit _ hunit]

/-- **Classical `3-4-1` Inequality for `-Re(L'/L)`**: for `1 < σ` and `t : ℝ`,
`0 ≤ 3 * (-L'/L(σ, 1)).re + 4 * (-L'/L(σ + t*I, χ)).re + (-L'/L(σ + 2*t*I, χ^2)).re`. -/
theorem re_sum_neg_logDeriv_LFunction_three_four_one (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        4 * (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
          LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
          LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  let a : ℕ → ℝ := fun k => match k with | 0 => 3 | 1 => 4 | 2 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ ({0, 1, 2} : Finset ℕ), a k * Real.cos (k * θ) := fun θ => by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
      Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_one, one_mul, Nat.cast_ofNat, a]
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (1 + Real.cos θ)]
  have h := re_sum_neg_logDeriv_LFunction_nonneg χ hσ t hP
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
    OfNat.zero_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, OfNat.one_ne_ofNat,
    pow_zero, pow_one, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero, Nat.cast_one,
    one_mul, Nat.cast_ofNat, a] at h
  linarith

/-- **One-Plus-Character `(1 + χ)` Positivity for `-Re(L'/L)`**: for any `χ` and `1 < σ`,
`0 ≤ (-deriv (LFunction 1) σ / LFunction 1 σ).re + (-deriv (LFunction χ) σ / LFunction χ σ).re`. -/
theorem re_neg_logDeriv_LFunction_one_add_char_nonneg (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        (-deriv (LFunction χ) σ / LFunction χ σ).re := by
  let a : ℕ → ℝ := fun k => match k with | 0 => 1 | 1 => 1 | _ => 0
  have hP : ∀ θ : ℝ, 0 ≤ ∑ k ∈ ({0, 1} : Finset ℕ), a k * Real.cos (k * θ) := fun θ => by
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_one, one_mul, a]
    linarith [Real.neg_one_le_cos θ]
  have h := re_sum_neg_logDeriv_LFunction_nonneg χ hσ 0 hP
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton, pow_zero, pow_one, zero_mul, Complex.ofReal_zero,
    add_zero, mul_zero, one_mul, a] at h
  exact h

/-- **Two-Character `(1 + χ₁)(1 + χ₂)` Positivity for `-Re(L'/L)`**: if `χ₁ ^ 2 = 1` and
`1 < σ`, then for any character `χ₂`,
`0 ≤ (-L'/L(σ, 1)).re + (-L'/L(σ, χ₁)).re + (-L'/L(σ, χ₂)).re + (-L'/L(σ, χ₁ * χ₂)).re`. -/
theorem re_neg_logDeriv_LFunction_two_quad_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N}
    (h1 : χ₁ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
          LFunction (1 : DirichletCharacter ℂ N) σ).re +
        (-deriv (LFunction χ₁) σ / LFunction χ₁ σ).re +
        (-deriv (LFunction χ₂) σ / LFunction χ₂ σ).re +
        (-deriv (LFunction (χ₁ * χ₂)) σ / LFunction (χ₁ * χ₂) σ).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_LFunction_eq_LSeries 1 hσc, neg_logDeriv_LFunction_eq_LSeries χ₁ hσc,
    neg_logDeriv_LFunction_eq_LSeries χ₂ hσc, neg_logDeriv_LFunction_eq_LSeries (χ₁ * χ₂) hσc]
  have hs := fun ψ : DirichletCharacter ℂ N =>
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hσc
  have hre : ∀ ψ : DirichletCharacter ℂ N,
      Summable (fun n => (LSeries.term (↗ψ * ↗Λ) (σ : ℂ) n).re) := fun ψ =>
    Complex.reCLM.summable (hs ψ)
  unfold LSeries
  rw [Complex.re_tsum (hs 1), Complex.re_tsum (hs χ₁), Complex.re_tsum (hs χ₂),
    Complex.re_tsum (hs (χ₁ * χ₂)), ← (hre 1).tsum_add (hre χ₁),
    ← ((hre 1).add (hre χ₁)).tsum_add (hre χ₂),
    ← (((hre 1).add (hre χ₁)).add (hre χ₂)).tsum_add (hre (χ₁ * χ₂))]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  by_cases hunit : IsUnit (n : ZMod N)
  · have hq1 : χ₁ (n : ZMod N) = 1 ∨ χ₁ (n : ZMod N) = -1 := by
      rw [← sq_eq_one_iff, ← χ₁.pow_apply' two_ne_zero, h1, MulChar.one_apply hunit]
    have hterm : ∀ ψ : DirichletCharacter ℂ N,
        (LSeries.term (↗ψ * ↗Λ) (σ : ℂ) n).re =
          (ψ (n : ZMod N)).re * (Λ n * (n : ℝ) ^ (-σ)) := fun ψ => by
      rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), mul_assoc, ← Complex.ofReal_mul,
        mul_comm (ψ (n : ZMod N)), Complex.re_ofReal_mul, mul_comm]
    rw [hterm 1, hterm χ₁, hterm χ₂, hterm (χ₁ * χ₂), MulChar.one_apply hunit, Complex.one_re,
      MulChar.mul_apply]
    have hre2 : -1 ≤ (χ₂ (n : ZMod N)).re :=
      (abs_le.mp ((Complex.abs_re_le_norm (χ₂ (n : ZMod N))).trans (χ₂.norm_le_one _))).1
    have hweight : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
      mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rcases hq1 with h | h <;> rw [h]
    · simp only [one_mul, Complex.one_re]
      nlinarith
    · simp only [neg_one_mul, Complex.neg_re, Complex.one_re]
      ring_nf
      exact le_refl 0
  · simp [LSeries.term_of_ne_zero hn, MulChar.map_nonunit _ hunit]

/-! ### Non-vacuity check -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ 4)) 2 /
          LFunction (1 : DirichletCharacter ℂ 4) 2).re +
        4 * (-deriv (LFunction χ₄) ((2 : ℂ) + (1 : ℂ) * I) /
          LFunction χ₄ ((2 : ℂ) + (1 : ℂ) * I)).re +
        (-deriv (LFunction (χ₄ ^ 2)) ((2 : ℂ) + ((2 * 1 : ℝ) : ℂ) * I) /
          LFunction (χ₄ ^ 2) ((2 : ℂ) + ((2 * 1 : ℝ) : ℂ) * I)).re ∧
    0 ≤ (-deriv (LFunction (1 : DirichletCharacter ℂ 4)) 2 /
          LFunction (1 : DirichletCharacter ℂ 4) 2).re +
        (-deriv (LFunction χ₄) 2 / LFunction χ₄ 2).re +
        (-deriv (LFunction (1 : DirichletCharacter ℂ 4)) 2 /
          LFunction (1 : DirichletCharacter ℂ 4) 2).re +
        (-deriv (LFunction (χ₄ * 1)) 2 / LFunction (χ₄ * 1) 2).re := by
  intro χ₄
  have hq : χ₄ ^ 2 = 1 := by
    ext u
    have hu : ∀ v : (ZMod 4)ˣ, (v : ZMod 4) = 1 ∨ (v : ZMod 4) = 3 := by decide
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    rcases hu u with h | h
    · simp [χ₄, h]
    · simp [χ₄, MulChar.ringHomComp_apply, h, show ZMod.χ₄ 3 = -1 by decide]
  exact ⟨re_sum_neg_logDeriv_LFunction_three_four_one χ₄ (by norm_num) 1,
    re_neg_logDeriv_LFunction_two_quad_nonneg hq (by norm_num)⟩

end Cslib.ForMathlib.NumberTheory.DirichletL
