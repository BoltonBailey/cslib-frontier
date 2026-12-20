/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GramBasis
public import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GridsAndRodrigues
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Uniform Polynomial Approximations of Monomials

Establishes quantitative upper and lower bounds for the uniform (`L^∞`) approximation error
of monomials
`X^k` (and general degree `≤ k` polynomials) by polynomials of degree `< k` over the uniform
discrete grids `doutSet n` and `dinSet n` on `[-1, 1]`.

## Main results

* `abs_gramPoly_eval_le_sqrt`: pointwise bound `|φ_d(x)| ≤ √n` on `dinSet n`.
* `exists_natDegree_lt_approx_X_pow_doutSet_gram`,
  `exists_natDegree_lt_approx_poly_doutSet`: degree `< k` uniform approximations to `X^k`
  and arbitrary degree `≤ k` polynomials on `doutSet n`.
* `exists_mem_dinSet_gramCoeff_le`: discrete orthogonality lower bound showing any degree `< k`
  approximation to `p` (with `deg p ≤ k < n`) incurs error at least `|gramCoeff n k p|` on
  `dinSet n`.
* `exists_mem_doutSet_of_dinSet`: shift transfer of `L^∞` lower bounds from `dinSet n` to
  `doutSet n`.
* `exists_mem_doutSet_le_sub_X_pow`, `exists_mem_doutSet_le_sub_poly`: quantitative uniform
  lower bounds `(2n)^{-k} √((n+k)!/(n-k)!)` on `doutSet n` for any degree `< k` approximation.
-/

public section

namespace Cslib.DiscreteChebyshev

open Polynomial Finset
open scoped BigOperators

/-! ### Gram Coefficient Algebra and Pointwise Bounds -/

theorem gramCoeff_add_left (n d : ℕ) (p q : ℝ[X]) :
    gramCoeff n d (p + q) = gramCoeff n d p + gramCoeff n d q := by
  simp only [gramCoeff_def, gramInner_add_left]

theorem gramCoeff_smul_left (n d : ℕ) (c : ℝ) (p : ℝ[X]) :
    gramCoeff n d (C c * p) = c * gramCoeff n d p := by
  simp only [gramCoeff_def, gramInner_smul_left]

theorem gramCoeff_sub_left (n d : ℕ) (p q : ℝ[X]) :
    gramCoeff n d (p - q) = gramCoeff n d p - gramCoeff n d q := by
  rw [sub_eq_add_neg, show -q = C (-1 : ℝ) * q by simp, gramCoeff_add_left, gramCoeff_smul_left]
  ring

theorem gramCoeff_eq_zero_of_natDegree_lt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) {p : ℝ[X]}
    (hp : p.natDegree < d) : gramCoeff n d p = 0 := by
  rcases d with _ | d
  · omega
  · rw [gramCoeff_def, eq_sum_gramCoeff hn (Nat.lt_of_succ_lt hd) (Nat.lt_succ_iff.1 hp),
      gramInner_sum_left]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hed : e < d + 1 := Finset.mem_range.1 he
    rw [gramInner_smul_left, gramInner_gramPoly hn (hed.trans hd) hd, ite_eq_right hed.ne, mul_zero]

theorem gramInner_self_eq_sum_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    gramInner n p p = ∑ d ∈ range (k + 1), (gramCoeff n d p) ^ 2 := by
  calc gramInner n p p
      = gramInner n (∑ d ∈ range (k + 1), C (gramCoeff n d p) * gramPoly n d) p := by
        rw [← eq_sum_gramCoeff hn hk hp]
    _ = ∑ d ∈ range (k + 1), (gramCoeff n d p) ^ 2 := by
        simp only [gramInner_sum_left, gramInner_smul_left, gramInner_symm _ (gramPoly n _),
          ← gramCoeff_def, sq]

/-- Pointwise bound `|φ_d(x)| ≤ √n` at points of `dinSet n`, from `(φ_d, φ_d) = 1`. -/
theorem abs_gramPoly_eval_le_sqrt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) (i : Fin n) :
    |(gramPoly n d).eval (dinPoint n i)| ≤ Real.sqrt (n : ℝ) := by
  have horth := gramInner_gramPoly hn hd hd
  simp only [↓reduceIte, gramInner_def, ← sq, one_div_mul_eq_div] at horth
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.2 (by omega))] at horth
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, ← horth]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ (gramPoly n d).eval (dinPoint n j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem abs_gramPoly_eval_mem_dinSet_le {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) {y : ℝ}
    (hy : y ∈ dinSet n) : |(gramPoly n d).eval y| ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨i, rfl⟩ := mem_dinSet_iff.1 hy
  exact abs_gramPoly_eval_le_sqrt hn hd i

/-! ### Uniform Approximation Upper Bounds over `doutSet n` -/

/-- For `1 ≤ k < n`, there exists a polynomial `p` of degree `< k` approximating `X^k` on
`doutSet n` with error at most
`2 √(n + 1) * (2 n)^{-k} * √((n + k + 1)! / (n - k + 1)!)`. -/
theorem exists_natDegree_lt_approx_X_pow_doutSet_gram {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : k < n) :
    ∃ p : ℝ[X], p.natDegree < k ∧
      ∀ x ∈ doutSet n,
        |p.eval x - x ^ k| ≤
          2 * Real.sqrt (n + 1 : ℝ) * (2 * (n : ℝ))⁻¹ ^ k *
            Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hk1 : k < n + 1 := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let s : ℝ := (n + 1 : ℝ) / (n : ℝ)
  let q : ℝ[X] := ∑ d ∈ range k, C (gramCoeff (n + 1) d (X ^ k)) * gramPoly (n + 1) d
  have hq_deg : q.natDegree < k := by
    have _ (d : ℕ) (hd : d ∈ range k) :=
      (gramPoly_natDegree_and_leadingCoeff hn1 (d := d)
        (Nat.lt_trans (Finset.mem_range.1 hd) hk1)).1
    nat_degree
  let p : ℝ[X] := C (s ^ k) * q.comp (C s⁻¹ * X)
  refine ⟨p, by nat_degree, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (doutSet_eq_stretch hn ▸ hx)
  have hs_ne : s ≠ 0 := by positivity
  have hexp := eq_sum_gramCoeff hn1 hk1 (natDegree_X_pow_le k)
  rw [Finset.sum_range_succ] at hexp
  have hev := congrArg (eval y) hexp
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
  have hdiff : p.eval (s * y) - (s * y) ^ k =
      -(s ^ k * gramCoeff (n + 1) k (X ^ k) * (gramPoly (n + 1) k).eval y) := by
    have hs_inv : s⁻¹ * (s * y) = y := by field_simp
    simp only [p, eval_mul, eval_C, eval_comp, eval_X, hs_inv, mul_pow]
    linear_combination -s ^ k * hev
  have hgram : |gramCoeff (n + 1) k (X ^ k)| ≤ 2 * (2 * (n + 1 : ℝ))⁻¹ ^ k *
      Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
    have hnn : 0 ≤ gramCoeff (n + 1) k (X ^ k) :=
      (gramCoeff_X_pow_eq hn1 hk1).symm ▸ by positivity
    rw [abs_of_nonneg hnn]
    simpa [show n + 1 + k = n + k + 1 by omega, show n + 1 - k = n - k + 1 by omega] using
      (gramCoeff_X_pow_bounds hn1 hk1).2
  have hpow : s ^ k * (2 * (n + 1 : ℝ))⁻¹ ^ k = (2 * (n : ℝ))⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    dsimp only [s]
    field_simp
  have hphi : |(gramPoly (n + 1) k).eval y| ≤ Real.sqrt (n + 1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using abs_gramPoly_eval_mem_dinSet_le hn1 hk1 hy
  calc |p.eval (s * y) - (s * y) ^ k|
      = s ^ k * |gramCoeff (n + 1) k (X ^ k)| * |(gramPoly (n + 1) k).eval y| := by
        rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ s ^ k * (2 * (2 * (n + 1 : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ))) *
          Real.sqrt (n + 1 : ℝ) := by gcongr
    _ = 2 * Real.sqrt (n + 1 : ℝ) * (s ^ k * (2 * (n + 1 : ℝ))⁻¹ ^ k) *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by ring
    _ = _ := by rw [hpow]

/-- For `1 ≤ k < n`, there exists a degree `< k` polynomial approximating `X^k` on `doutSet n`
with error at most `6 √(n + 1) (2(n+1))^{-k} √((n+k+1)! / (n-k+1)!)`. -/
theorem exists_natDegree_lt_approx_X_pow_doutSet {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : k < n) :
    ∃ p : ℝ[X], p.natDegree < k ∧
      ∀ x ∈ doutSet n,
        |p.eval x - x ^ k| ≤
          6 * Real.sqrt (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ ^ k *
            Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
  obtain ⟨p, hp_deg, hp_err⟩ := exists_natDegree_lt_approx_X_pow_doutSet_gram hn hk hkn
  refine ⟨p, hp_deg, fun x hx ↦ (hp_err x hx).trans ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hstretch : ((n + 1 : ℝ) / (n : ℝ)) ^ k ≤ 3 := calc
    ((n + 1 : ℝ) / (n : ℝ)) ^ k = (1 + 1 / (n : ℝ)) ^ k := by rw [add_div, div_self hn0]
    _ ≤ Real.exp (1 / (n : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) k
    _ = Real.exp ((k : ℝ) / (n : ℝ)) := by rw [← Real.exp_natCast_mul, mul_one_div]
    _ ≤ Real.exp 1 :=
        Real.exp_le_exp.2 ((div_le_one (Nat.cast_pos.2 hn)).2 (by exact_mod_cast hkn.le))
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hpow : (2 * (n : ℝ))⁻¹ ^ k =
      ((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * (n + 1 : ℝ))⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc 2 * Real.sqrt (n + 1 : ℝ) * (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ))
      ≤ 2 * Real.sqrt (n + 1 : ℝ) * (3 * (2 * (n + 1 : ℝ))⁻¹ ^ k) *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
        rw [hpow]
        gcongr
    _ = _ := by ring

private theorem natDegree_sub_lt_of_coeff_eq {k : ℕ} (hk : 1 ≤ k) {p q : ℝ[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) (h : p.coeff k = q.coeff k) :
    (p - q).natDegree < k := by
  have hle : (p - q).natDegree ≤ k := by nat_degree
  refine ((natDegree_le_iff_coeff_eq_zero (n := k - 1)).2 fun N hN ↦ ?_).trans_lt (by omega)
  by_cases hNk : N = k
  · simp [hNk, h]
  · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt (by omega))

/-- Generalization of `exists_natDegree_lt_approx_X_pow_doutSet_gram` to an arbitrary
polynomial `P` of degree `≤ k`. -/
theorem exists_natDegree_lt_approx_poly_doutSet {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    ∃ p : ℝ[X], p.natDegree < k ∧
      ∀ x ∈ doutSet n,
        |p.eval x - P.eval x| ≤
          |P.coeff k| * (2 * Real.sqrt (n + 1 : ℝ) * (2 * (n : ℝ))⁻¹ ^ k *
            Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ))) := by
  obtain ⟨q, hq_deg, hq_err⟩ := exists_natDegree_lt_approx_X_pow_doutSet_gram hn hk hkn
  have _ := natDegree_sub_lt_of_coeff_eq hk hP (q := C (P.coeff k) * X ^ k)
    (by nat_degree) (by simp)
  refine ⟨P - C (P.coeff k) * X ^ k + C (P.coeff k) * q, by nat_degree, fun x hx ↦ ?_⟩
  have hev : (P - C (P.coeff k) * X ^ k + C (P.coeff k) * q).eval x - P.eval x =
      P.coeff k * (q.eval x - x ^ k) := by
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hev, abs_mul]
  exact mul_le_mul_of_nonneg_left (hq_err x hx) (abs_nonneg _)

/-! ### Uniform Approximation Lower Bounds over `dinSet n` and `doutSet n` -/

/-- Any degree `< k` polynomial approximating `p` (with `deg p ≤ k < n`) incurs error at least
`|gramCoeff n k p|` at some point of `dinSet n`. -/
theorem exists_mem_dinSet_gramCoeff_le {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {p q : ℝ[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree < k) :
    ∃ x ∈ dinSet n, |gramCoeff n k p| ≤ |p.eval x - q.eval x| := by
  let r : ℝ[X] := p - q
  have hgram : gramCoeff n k r = gramCoeff n k p := by
    rw [gramCoeff_sub_left, gramCoeff_eq_zero_of_natDegree_lt hn hkn hq, sub_zero]
  have hsq_le : (gramCoeff n k p) ^ 2 ≤ gramInner n r r := by
    rw [← hgram, gramInner_self_eq_sum_sq hn hkn (by nat_degree)]
    exact Finset.single_le_sum (f := fun d ↦ (gramCoeff n d r) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self k))
  rw [gramInner_def, one_div_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 hn)] at hsq_le
  by_contra! hlt
  have hsum_lt : ∑ i : Fin n, r.eval (dinPoint n i) * r.eval (dinPoint n i) <
      ∑ _i : Fin n, (gramCoeff n k p) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ by
      rw [← sq]
      exact sq_lt_sq.2 (by simpa only [r, eval_sub] using hlt _ (dinPoint_mem_dinSet n i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  linarith

/-- Uniform approximation lower bounds on `dinSet n` transfer unchanged to `doutSet n`. -/
theorem exists_mem_doutSet_of_dinSet {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) {ε : ℝ}
    (hdin : ∀ q : ℝ[X], q.natDegree < k → ∃ x ∈ dinSet n, ε ≤ |p.eval x - q.eval x|) :
    ∀ q' : ℝ[X], q'.natDegree < k → ∃ x ∈ doutSet n, ε ≤ |p.eval x - q'.eval x| := by
  intro q' hq'
  let a : ℝ := 1 / (n : ℝ)
  have _ : (p - p.comp (X + C a)).natDegree < k := by
    rcases lt_or_eq_of_le hp with hlt | rfl
    · nat_degree
    · have h1 : (p.comp (X + C a)).natDegree = p.natDegree := by
        rw [natDegree_comp, natDegree_X_add_C, mul_one]
      refine natDegree_sub_lt_of_coeff_eq hk le_rfl h1.le ?_
      rw [coeff_natDegree, ← h1, coeff_natDegree, leadingCoeff_comp (by simp),
        (monic_X_add_C a).leadingCoeff, one_pow, mul_one]
  let q : ℝ[X] := q'.comp (X + C a) + (p - p.comp (X + C a))
  obtain ⟨t, ht, hε⟩ := hdin q (by nat_degree)
  refine ⟨t + a, add_inv_mem_doutSet_of_mem_dinSet hn ht, ?_⟩
  have hev : p.eval (t + a) - q'.eval (t + a) = p.eval t - q.eval t := by
    simp only [q, eval_add, eval_sub, eval_comp, eval_X, eval_C]
    ring
  rwa [hev]

/-- Scaling identity on `dinSet (n + 1)` giving the exact constant `1` for `doutSet n`. -/
theorem stretch_gramCoeff_X_pow_ge {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) :
    (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤
      ((n + 1 : ℝ) / (n : ℝ)) ^ k * gramCoeff (n + 1) k (X ^ k) := by
  rw [gramCoeff_X_pow_eq (by omega) (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcomb :
      Real.sqrt ((((n + 1) - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ)) =
      Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (n + 1) + k = (n + k) + 1 by omega, show (n + 1) - k = (n - k) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    have hne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  have hpow : ((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k =
      (2 * (n : ℝ))⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp
  have hnk_ge_one : 1 ≤ Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) := by
    rw [Real.one_le_sqrt, one_le_div (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))
      ≤ (2 * (n : ℝ))⁻¹ ^ k * (Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) := by
        rw [← mul_assoc]
        gcongr
        exact le_mul_of_one_le_right (by positivity) hnk_ge_one
    _ ≤ (2 * (n : ℝ))⁻¹ ^ k * (Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) /
          Real.sqrt (techProd k) :=
        le_div_self (by positivity) (Real.sqrt_pos.2 (techProd_pos k))
          (Real.sqrt_le_one.2 (techProd_le_one k))
    _ = _ := by
        rw [← hpow, ← hcomb]
        ring

/-- Lower bound for any degree `< k` polynomial approximating a degree `≤ k < n` polynomial `P`
over `doutSet n`. -/
theorem exists_mem_doutSet_le_sub_poly {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {P q : ℝ[X]}
    (hP : P.natDegree ≤ k) (hq : q.natDegree < k) :
    ∃ x ∈ doutSet n,
      |P.coeff k| *
          ((2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) ≤
        |P.eval x - q.eval x| := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hk1 : k < n + 1 := by omega
  let s : ℝ := (n + 1 : ℝ) / (n : ℝ)
  let P_in : ℝ[X] := P.comp (C s * X)
  let q_in : ℝ[X] := q.comp (C s * X)
  obtain ⟨y, hy, hy_err⟩ :=
    exists_mem_dinSet_gramCoeff_le hn1 hk1 (p := P_in) (q := q_in) (by nat_degree) (by nat_degree)
  refine ⟨s * y, (doutSet_eq_stretch hn).symm ▸ Finset.mem_image_of_mem _ hy, ?_⟩
  have hcoeff_in : gramCoeff (n + 1) k P_in =
      P.coeff k * (s ^ k * gramCoeff (n + 1) k (X ^ k)) := by
    let rem : ℝ[X] := P_in - C (P.coeff k * s ^ k) * X ^ k
    have hrem_eq : rem = (P - C (P.coeff k) * X ^ k).comp (C s * X) := by
      simp only [rem, P_in, sub_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
        ← mul_assoc, ← C_mul]
    have _ := natDegree_sub_lt_of_coeff_eq (by omega) hP (q := C (P.coeff k) * X ^ k)
      (by nat_degree) (by simp)
    have hrem_deg : rem.natDegree < k := by nat_degree [hrem_eq]
    have hP_in_eq : P_in = rem + C (P.coeff k * s ^ k) * X ^ k := (sub_add_cancel _ _).symm
    rw [hP_in_eq, gramCoeff_add_left, gramCoeff_eq_zero_of_natDegree_lt hn1 hk1 hrem_deg,
      zero_add, gramCoeff_smul_left]
    ring
  have hnonneg : 0 ≤ gramCoeff (n + 1) k (X ^ k) :=
    (gramCoeff_X_pow_eq hn1 hk1).symm ▸ by positivity
  have hbound : |P.coeff k| *
      ((2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) ≤
      |gramCoeff (n + 1) k P_in| := by
    rw [hcoeff_in, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hnonneg)]
    exact mul_le_mul_of_nonneg_left (stretch_gramCoeff_X_pow_ge hn hkn) (abs_nonneg _)
  simpa only [P_in, q_in, eval_comp, eval_mul, eval_C, eval_X] using hbound.trans hy_err

/-- For integers `k < n`, any degree `< k` polynomial approximating `X^k` over `doutSet n` has
error at least `(2n)^{-k} √((n + k)! / (n - k)!)`. -/
theorem exists_mem_doutSet_le_sub_X_pow {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {p : ℝ[X]}
    (hp : p.natDegree < k) :
    ∃ x ∈ doutSet n,
      (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤
        |p.eval x - x ^ k| := by
  obtain ⟨x, hx, h⟩ := exists_mem_doutSet_le_sub_poly hn hkn (natDegree_X_pow_le k) hp
  simp only [coeff_X_pow_self, abs_one, one_mul, eval_pow, eval_X, abs_sub_comm (x ^ k)] at h
  exact ⟨x, hx, h⟩

end Cslib.DiscreteChebyshev
