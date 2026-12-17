/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive
import CslibFrontier.Foundations.NumberTheory.LargeSieve.HilbertInequality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Large Sieve and Uniform-Spacing Mean-Value Bound

This module provides foundational step infrastructure (toward downstream consumers and
`CslibFrontierResults/` registration tracked in `#17923`) for the multiplicative large sieve
inequality over primitive Dirichlet characters and Montgomery and Vaughan's uniform-spacing
mean-value bound for Dirichlet polynomials (after [MontgomeryVaughan1974]; [IwaniecKowalski2004];
[Davenport2000]):

## Main results

* `Cslib.NumberTheory.LargeSieve.multiplicative_largeSieve` and
  `Cslib.NumberTheory.LargeSieve.dual_multiplicative_largeSieve`: foundational steps toward
  `#17923` for the primal and dual multiplicative large sieve inequalities with constant
  `N + Q ^ 2`.
* `Cslib.NumberTheory.LargeSieve.integral_norm_sq_dirichletPoly_sub_le`: foundational step toward
  `#17923` for the uniform-spacing (`δ = 1 / N`) mean-value bound
  `|∫ t in 0..T, ‖∑ n ∈ Icc 1 N, a n * n ^ (-t * I)‖^2 - T * ∑ n ∈ Icc 1 N, ‖a n‖^2| ≤
    2 * π * N * ∑ n ∈ Icc 1 N, ‖a n‖^2`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset

/-! ### Multiplicative large sieve via Gauss sums -/

private lemma primitive_char_sum_mul_gaussSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + N), a n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        χ⁻¹ r * ∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ) := by
  have hchar : ∀ n : ℤ, χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        χ⁻¹ r * (Real.fourierChar ((r : ℝ) / q * n) : ℂ) := by
    intro n
    have hdft := hχ.inv.fourierTransform_eq_inv_mul_gaussSum (-(n : ZMod q))
    rw [inv_inv, neg_neg] at hdft
    rw [← hdft, ZMod.dft_apply]
    have hsum_range : ∑ j : ZMod q, ZMod.stdAddChar (-(j * -(n : ZMod q))) • χ⁻¹ j =
        ∑ r ∈ Finset.range q, χ⁻¹ r * (Real.fourierChar ((r : ℝ) / q * n) : ℂ) := by
      refine Finset.sum_bij (fun (j : ZMod q) _ => j.val)
        (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
        (fun _ _ _ _ h => ZMod.val_injective q h)
        (fun r hr => ⟨(r : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun j _ => ?_)
      rw [smul_eq_mul, mul_comm, mul_neg, neg_neg]
      conv_lhs => rw [← ZMod.natCast_zmod_val j]
      congr 1
      rw [← Int.cast_natCast j.val, ← Int.cast_mul, ZMod.stdAddChar_coe, Real.fourierChar_apply]
      congr 1
      push_cast
      ring
    rw [hsum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hcop
    · rfl
    · have hnu : ¬IsUnit (r : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu, zero_mul]
  rw [Finset.sum_mul]
  calc ∑ n ∈ Finset.Ioc M (M + N), a n * χ n * gaussSum χ⁻¹ ZMod.stdAddChar
      = ∑ n ∈ Finset.Ioc M (M + N), ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          a n * (χ⁻¹ r * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_assoc, hchar n, Finset.mul_sum]
    _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          χ⁻¹ r * ∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring

private lemma sum_dirichletCharacter_norm_sq_eq {q : ℕ} [NeZero q] (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), χ⁻¹ r * F r‖ ^ 2 =
      (q.totient : ℝ) *
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖F r‖ ^ 2 := by
  classical
  let S := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have horthog_c : ((∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 : ℝ) : ℂ) =
      (((q.totient : ℝ) * ∑ r ∈ S, ‖F r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, Finset.sum_mul,
      star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ r ∈ S, ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S,
          χ⁻¹ r * F r * star (χ⁻¹ t * F t) =
        ∑ r ∈ S, ∑ t ∈ S, (F r * star (F t)) *
          ∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * χ t := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [star_mul, MulChar.star_apply', inv_inv]
      ring
    rw [hswap]
    have hcollapse : ∀ r ∈ S, ∑ t ∈ S, (F r * star (F t)) *
          ∑ χ : DirichletCharacter ℂ q, χ⁻¹ r * χ t =
        (q.totient : ℂ) * (F r * star (F r)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr'.2
      have hinner : ∀ t : ℕ, ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) * χ t =
          if (r : ZMod q) = (t : ZMod q) then (q.totient : ℂ) else 0 := fun t => by
        have hinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) = χ (r : ZMod q)⁻¹ := fun χ => by
          rw [MulChar.inv_apply_eq_inv']
          exact inv_eq_of_mul_eq_one_left (by
            rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hunit (r : ZMod q)).mpr rfl, map_one])
        simp_rw [hinv]
        exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (t : ZMod q)
      simp_rw [hinner]
      rw [Finset.sum_eq_single r (fun t ht htr => ?_) (fun hnr => (hnr hr).elim),
        ite_eq_left rfl, mul_comm]
      have ht' := Finset.mem_filter.mp ht
      have hne_mod : (r : ZMod q) ≠ (t : ZMod q) := fun hmod => htr.symm <| by
        have hval := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr'.1),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ht'.1)] at hval
      rw [ite_eq_right hne_mod, mul_zero]
    rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum]
  simpa only [Complex.ofReal_re] using congrArg Complex.re horthog_c

open scoped Classical in
private lemma sum_primitive_dirichletCharacter_norm_sq_le {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) / q.totient *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  let S := (Finset.range q).filter (fun r => Nat.Coprime r q)
  let F : ℕ → ℂ := fun r =>
    ∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)
  have hprim : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      (q : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 = ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 := by
    intro χ hχ
    have hχ' := (Finset.mem_filter.mp hχ).2
    have hgs := DirichletCharacter.norm_gaussSum_stdAddChar hχ'.inv
    rw [← primitive_char_sum_mul_gaussSum hχ' a M N, norm_mul, mul_pow, hgs,
      Real.sq_sqrt (Nat.cast_nonneg q), mul_comm]
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_mul_eq_mul_div, div_le_iff₀ htot_pos]
  calc (q : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2
      = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hprim
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ r ∈ S, χ⁻¹ r * F r‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = (q.totient : ℝ) * ∑ r ∈ S, ‖F r‖ ^ 2 := sum_dirichletCharacter_norm_sq_eq F
    _ = (∑ r ∈ S, ‖F r‖ ^ 2) * q.totient := mul_comm _ _

open scoped Classical in
/-- Foundational step toward `#17923` (after [IwaniecKowalski2004]; [Davenport2000];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`):
multiplicative large sieve inequality over primitive Dirichlet characters with constant
`(N : ℝ) + (Q : ℝ) ^ 2`. -/
theorem multiplicative_largeSieve (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        (q : ℝ) / q.totient *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  calc ∑ q ∈ Finset.Icc 1 Q,
          (q : ℝ) / q.totient *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N),
              a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum fun q hq =>
          sum_primitive_dirichletCharacter_norm_sq_le (Finset.mem_Icc.mp hq).1 a M N
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 :=
        farey_largeSieve Q a M N

open scoped Classical in
/-- Foundational step toward `#17923` (after [IwaniecKowalski2004]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): dual multiplicative large sieve
inequality obtained via `dual_norm_sq_le` from `multiplicative_largeSieve`. -/
theorem dual_multiplicative_largeSieve (Q : ℕ)
    (b : ∀ q : ℕ, DirichletCharacter ℂ q → ℂ) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc M (M + N),
        ‖∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            (((q : ℝ) / q.totient).sqrt : ℂ) * b q χ * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖b q χ‖ ^ 2 := by
  let s : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma
      (fun q => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
  let K : (Σ q : ℕ, DirichletCharacter ℂ q) → ℤ → ℂ := fun p n =>
    (((p.1 : ℝ) / p.1.totient).sqrt : ℂ) * p.2 n
  have hprimal : ∀ a : ℤ → ℂ,
      ∑ p ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * K p n‖ ^ 2 ≤
        ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
    intro a
    have heq : ∑ p ∈ s, ‖∑ n ∈ Finset.Ioc M (M + N), a n * K p n‖ ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ n‖ ^ 2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hfactor : ∑ n ∈ Finset.Ioc M (M + N), a n * K ⟨q, χ⟩ n =
          (((q : ℝ) / q.totient).sqrt : ℂ) * ∑ n ∈ Finset.Ioc M (M + N), a n * χ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by
          simp only [K]
          ring
      rw [hfactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
    exact heq ▸ multiplicative_largeSieve Q a M N
  have hdual := dual_norm_sq_le (Finset.Ioc M (M + N)) s (fun n p => K p n) (by positivity)
    hprimal (fun p => b p.1 p.2)
  have hL : ∑ n ∈ Finset.Ioc M (M + N), ‖∑ p ∈ s, b p.1 p.2 * K p n‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (M + N), ‖∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (((q : ℝ) / q.totient).sqrt : ℂ) * b q χ * χ n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun χ _ => ?_
    simp only [K]
    ring
  have hR : ∑ p ∈ s, ‖b p.1 p.2‖ ^ 2 = ∑ q ∈ Finset.Icc 1 Q,
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖b q χ‖ ^ 2 := by
    rw [Finset.sum_sigma]
  simpa only [hL, hR] using hdual

/-! ### Dirichlet polynomial mean-value theorem -/

private lemma cpow_neg_mul_I_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (Real.log n : ℂ)) * (t : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.natCast_log]
  congr 1
  ring

private lemma cpow_mul_star_cpow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
  have hstar : star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.exp ((Complex.I * (Real.log n : ℂ)) * (t : ℂ)) := by
    rw [cpow_neg_mul_I_eq_exp hn, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [cpow_neg_mul_I_eq_exp hm, hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma log_sub_log_ge_of_mem_Icc {m n N : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hne : m ≠ n) :
    (N : ℝ)⁻¹ ≤ |Real.log m - Real.log n| := by
  wlog hlt : m < n generalizing m n
  · rw [abs_sub_comm]
    exact this hn1 hnN hm1 hmN hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
  rw [Real.log_div hm_pos.ne' hn_pos.ne'] at hlog
  have h1 : (1 : ℝ) ≤ (n : ℝ) - m := by linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast hlt]
  have hn_le : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have h2 : (N : ℝ)⁻¹ ≤ ((n : ℝ) - m) / n := by
    calc (N : ℝ)⁻¹ = 1 / N := (one_div _).symm
      _ ≤ 1 / n := one_div_le_one_div_of_le hn_pos hn_le
      _ ≤ ((n : ℝ) - m) / n := by gcongr
  have hdiff : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp [hn_pos.ne']
  rw [abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr (Real.log_le_log hm_pos (by exact_mod_cast hlt.le)))]
  linarith

private lemma integral_norm_sq_dirichletPoly_eq (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    (((∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 : ℝ) : ℂ) =
      ((∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          a m * star (a n) / ((Real.log m - Real.log n : ℝ) : ℂ)) -
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
          (a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)) *
            star (a n * (n : ℂ) ^ (-(T : ℂ) * Complex.I)) /
            ((Real.log m - Real.log n : ℝ) : ℂ)) / Complex.I := by
  let s : Finset ℕ := Finset.Icc 1 N
  let uT : ℕ → ℂ := fun m => a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)
  have hpt : ∀ t : ℝ, ((‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ((‖a m‖ ^ 2 : ℝ) : ℂ) + ∑ m ∈ s, ∑ n ∈ s.erase m,
        (a m * star (a n)) *
          Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [complex_norm_sq_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      simp [Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hm).1]
    · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      rw [star_mul, ← cpow_mul_star_cpow (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp (Finset.erase_subset m s hn)).1 t]
      ring
  have hint_eq : (∫ t in (0 : ℝ)..T,
        ((‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
      ((T * ∑ m ∈ s, ‖a m‖ ^ 2 : ℝ) : ℂ) + ∑ m ∈ s, ∑ n ∈ s.erase m,
        ∫ t in (0 : ℝ)..T, (a m * star (a n)) *
          Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      Complex.real_smul, sub_zero, intervalIntegral.integral_finsetSum (fun m _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    · push_cast
      ring
    · exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_finsetSum (fun n _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal, hint_eq]
  have hoff : ∑ m ∈ s, ∑ n ∈ s.erase m, ∫ t in (0 : ℝ)..T, (a m * star (a n)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) =
      (∑ m ∈ s, ∑ n ∈ s.erase m, a m * star (a n) / ((Real.log m - Real.log n : ℝ) : ℂ) -
        ∑ m ∈ s, ∑ n ∈ s.erase m, uT m * star (uT n) / ((Real.log m - Real.log n : ℝ) : ℂ)) /
          Complex.I := by
    have hdiv : (∑ m ∈ s, ∑ n ∈ s.erase m, a m * star (a n) / ((Real.log m - Real.log n : ℝ) : ℂ) -
          ∑ m ∈ s, ∑ n ∈ s.erase m,
            uT m * star (uT n) / ((Real.log m - Real.log n : ℝ) : ℂ)) / Complex.I =
        ∑ m ∈ s, ∑ n ∈ s.erase m,
          (a m * star (a n) - uT m * star (uT n)) /
            (Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ)) := by
      simp only [div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [mul_inv]
      ring
    rw [hdiv]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp (Finset.erase_subset m s hn)).1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_ne : Real.log n - Real.log m ≠ 0 := fun h0 =>
      (Finset.mem_erase.mp hn).1
        (Nat.cast_injective (Real.log_injOn_pos hn_pos hm_pos (sub_eq_zero.mp h0)))
    have hc : Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlog_ne)
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show uT m * star (uT n) = (a m * star (a n)) *
        Complex.exp (Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) * (T : ℂ)) by
      simp only [uT, star_mul, ← cpow_mul_star_cpow hm1 hn1 T]
      ring]
    have hdiff_ne : ((Real.log m - Real.log n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (fun h0 => hlog_ne (by linarith))
    rw [show Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ) =
      -(Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ)) by
        push_cast
        ring]
    field_simp [Complex.I_ne_zero, hdiff_ne]
    ring
  rw [hoff]
  push_cast
  ring

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): uniform-spacing (`δ = 1 / N`)
Montgomery–Vaughan mean-value bound for Dirichlet polynomials, giving error
`2 * π * N * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2` (rather than the weighted `∑ n * ‖a n‖ ^ 2`
refinement). -/
theorem integral_norm_sq_dirichletPoly_sub_le (N : ℕ) (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      2 * Real.pi * N * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, mul_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, sub_self, abs_zero, le_rfl]
  let s : Finset ℕ := Finset.Icc 1 N
  let uT : ℕ → ℂ := fun m => a m * (m : ℂ) ^ (-(T : ℂ) * Complex.I)
  let H : (ℕ → ℂ) → ℂ := fun u => ∑ m ∈ s, ∑ n ∈ s.erase m,
    u m * star (u n) / ((Real.log m - Real.log n : ℝ) : ℂ)
  have hsep : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → (N : ℝ)⁻¹ ≤ |Real.log m - Real.log n| :=
    fun m hm n hn hne => log_sub_log_ge_of_mem_Icc (Finset.mem_Icc.mp hm).1
      (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hne
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hHa : ‖H a‖ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have h := hilbert_inequality s (fun m => Real.log m) a (inv_pos.mpr hN_pos) hsep
    rwa [inv_inv] at h
  have hHuT : ‖H uT‖ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have h := hilbert_inequality s (fun m => Real.log m) uT (inv_pos.mpr hN_pos) hsep
    rw [inv_inv] at h
    refine h.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun m hm => by
      simp [uT, Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hm).1]
  calc |(∫ t in (0 : ℝ)..T, ‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑ m ∈ s, ‖a m‖ ^ 2|
      = ‖(((∫ t in (0 : ℝ)..T, ‖∑ m ∈ s, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑ m ∈ s, ‖a m‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖(H a - H uT) / Complex.I‖ := by rw [integral_norm_sq_dirichletPoly_eq]
    _ = ‖H a - H uT‖ := by simp [Complex.norm_I]
    _ ≤ ‖H a‖ + ‖H uT‖ := norm_sub_le _ _
    _ ≤ Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 + Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 :=
        add_le_add hHa hHuT
    _ = 2 * Real.pi * N * ∑ m ∈ s, ‖a m‖ ^ 2 := by ring

end Cslib.NumberTheory.LargeSieve
