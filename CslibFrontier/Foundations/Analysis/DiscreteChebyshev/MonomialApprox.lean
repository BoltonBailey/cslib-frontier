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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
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
  have h : p - q = p + C (-1 : ℝ) * q := by simp only [map_neg, map_one]; ring
  rw [h, gramCoeff_add_left, gramCoeff_smul_left]
  ring

theorem gramCoeff_eq_zero_of_natDegree_lt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) {p : ℝ[X]}
    (hp : p.natDegree < d) : gramCoeff n d p = 0 := by
  rcases d with _ | d
  · omega
  · have hp_le : p.natDegree ≤ d := Nat.lt_succ_iff.1 hp
    have hexp := eq_sum_gramCoeff hn (Nat.lt_of_succ_lt hd) hp_le
    rw [gramCoeff_def]
    conv_lhs => rw [hexp]
    have hsum_add (s : Finset ℕ) (f : ℕ → ℝ[X]) (hf : ∀ e ∈ s, e < d + 1) :
        gramInner n (∑ e ∈ s, f e) (gramPoly n (d + 1)) =
          ∑ e ∈ s, gramInner n (f e) (gramPoly n (d + 1)) := by
      induction s using Finset.induction_on with
      | empty => simp [gramInner_zero_left]
      | insert e s hes ihs =>
        rw [Finset.sum_insert hes, Finset.sum_insert hes, gramInner_add_left,
          ihs fun e' he' ↦ hf e' (Finset.mem_insert_of_mem he')]
    rw [hsum_add _ _ fun e he ↦ Finset.mem_range.1 he]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hed : e < d + 1 := Finset.mem_range.1 he
    rw [gramInner_smul_left, gramInner_gramPoly hn (hed.trans hd) hd,
      ite_eq_right_iff.2 (fun h ↦ absurd h hed.ne), mul_zero]

theorem gramInner_self_eq_sum_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    gramInner n p p = ∑ d ∈ range (k + 1), (gramCoeff n d p) ^ 2 := by
  have hexp := eq_sum_gramCoeff hn hk hp
  have hsum_left (s : Finset ℕ) (f : ℕ → ℝ[X]) (q : ℝ[X]) :
      gramInner n (∑ d ∈ s, f d) q = ∑ d ∈ s, gramInner n (f d) q := by
    induction s using Finset.induction_on with
    | empty => simp [gramInner_zero_left]
    | insert d s hds ihs =>
      rw [Finset.sum_insert hds, Finset.sum_insert hds, gramInner_add_left, ihs]
  have hsum_right (s : Finset ℕ) (q : ℝ[X]) (f : ℕ → ℝ[X]) :
      gramInner n q (∑ d ∈ s, f d) = ∑ d ∈ s, gramInner n q (f d) := by
    rw [gramInner_symm, hsum_left]
    refine Finset.sum_congr rfl fun d _ ↦ gramInner_symm n (f d) q
  conv_lhs => rw [hexp]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d < n := (Finset.mem_range.1 hd).trans_le hk
  rw [gramInner_smul_left, hsum_right, Finset.sum_eq_single d]
  · rw [gramInner_symm, gramInner_smul_left, gramInner_symm,
      gramInner_gramPoly hn hdn hdn, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), mul_one, sq]
  · intro e he hne
    have hen : e < n := (Finset.mem_range.1 he).trans_le hk
    rw [gramInner_symm, gramInner_smul_left, gramInner_symm,
      gramInner_gramPoly hn hdn hen, ite_eq_right_iff.2 (fun h ↦ absurd h hne.symm)]
    simp
  · intro hmem
    exact absurd hd hmem

/-- Pointwise bound `|φ_d(x)| ≤ √n` at points of `dinSet n`, from `(φ_d, φ_d) = 1`. -/
theorem abs_gramPoly_eval_le_sqrt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) (i : Fin n) :
    |(gramPoly n d).eval (dinPoint n i)| ≤ Real.sqrt (n : ℝ) := by
  have horth := gramInner_gramPoly hn hd hd
  rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), gramInner_def] at horth
  have hsum : ∑ j : Fin n, ((gramPoly n d).eval (dinPoint n j)) ^ 2 = (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp at horth
    exact horth
  have hle : ((gramPoly n d).eval (dinPoint n i)) ^ 2 ≤ (n : ℝ) := by
    calc ((gramPoly n d).eval (dinPoint n i)) ^ 2
        ≤ ∑ j : Fin n, ((gramPoly n d).eval (dinPoint n j)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ ((gramPoly n d).eval (dinPoint n j)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = (n : ℝ) := hsum
  have hsq' : |(gramPoly n d).eval (dinPoint n i)| ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hle
  exact (abs_le_of_sq_le_sq' (by simpa [sq_abs] using hsq') (Real.sqrt_nonneg _)).2

theorem abs_gramPoly_eval_mem_dinSet_le {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) {y : ℝ}
    (hy : y ∈ dinSet n) : |(gramPoly n d).eval y| ≤ Real.sqrt (n : ℝ) := by
  rw [mem_dinSet_iff] at hy
  obtain ⟨i, rfl⟩ := hy
  exact abs_gramPoly_eval_le_sqrt hn hd i

/-! ### Uniform Approximation Upper Bounds over `doutSet n` -/

private theorem stretch_pow_le_three {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n + 1 : ℝ) / (n : ℝ)) ^ k ≤ 3 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
  have hle_exp : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have hpow : (1 + 1 / (n : ℝ)) ^ k ≤ (Real.exp (1 / (n : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) hle_exp k
  have hexp_mul : (Real.exp (1 / (n : ℝ))) ^ k = Real.exp ((k : ℝ) / (n : ℝ)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hk
  calc ((n + 1 : ℝ) / (n : ℝ)) ^ k
      = (1 + 1 / (n : ℝ)) ^ k := by rw [h1]
    _ ≤ (Real.exp (1 / (n : ℝ))) ^ k := hpow
    _ = Real.exp ((k : ℝ) / (n : ℝ)) := hexp_mul
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hkn
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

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
  have hn1_0 : (n + 1 : ℝ) ≠ 0 := by positivity
  let s : ℝ := (n + 1 : ℝ) / (n : ℝ)
  let p0 : ℝ[X] := C (s ^ k) * X ^ k
  have hp0_deg : p0.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le k)
  have hexp := eq_sum_gramCoeff hn1 hk1 hp0_deg
  let q : ℝ[X] := ∑ d ∈ range k, C (gramCoeff (n + 1) d p0) * gramPoly (n + 1) d
  have hq_deg : q.natDegree < k := by
    rcases k with _ | m
    · omega
    · have hle : q.natDegree ≤ m := by
        refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
        have hdm : d ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
        exact (natDegree_C_mul_le _ _).trans
          ((gramPoly_natDegree_and_leadingCoeff hn1 (by omega)).1.le.trans hdm)
      omega
  let p : ℝ[X] := q.comp (C s⁻¹ * X)
  have hp_deg : p.natDegree < k := by
    have hlin : (C s⁻¹ * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt (by simpa using hq_deg)
  refine ⟨p, hp_deg, fun x hx ↦ ?_⟩
  rw [doutSet_eq_stretch hn, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hs_ne : s ≠ 0 := by positivity
  have hp_eval : p.eval (s * y) = q.eval y := by
    simp only [p, eval_comp, eval_mul, eval_C, eval_X]
    congr 1
    field_simp
  have hp0_eval : p0.eval y = (s * y) ^ k := by
    simp only [p0, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  have hdecomp := congrArg (fun r : ℝ[X] ↦ r.eval y) hexp
  rw [← coe_evalRingHom, map_sum, Finset.sum_range_succ] at hdecomp
  have hq_eval : q.eval y =
      ∑ d ∈ range k, gramCoeff (n + 1) d p0 * (gramPoly (n + 1) d).eval y := by
    dsimp [q]
    rw [← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C]
  have hdiff : p.eval (s * y) - (s * y) ^ k =
      -(gramCoeff (n + 1) k p0 * (gramPoly (n + 1) k).eval y) := by
    rw [hp_eval, ← hp0_eval, hq_eval]
    simp only [coe_evalRingHom, eval_mul, eval_C] at hdecomp
    linarith
  rw [hdiff, abs_neg, abs_mul]
  have hcoeff : |gramCoeff (n + 1) k p0| = s ^ k * gramCoeff (n + 1) k (X ^ k) := by
    have h0 : gramCoeff (n + 1) k p0 = s ^ k * gramCoeff (n + 1) k (X ^ k) :=
      gramCoeff_smul_left (n + 1) k (s ^ k) (X ^ k)
    have hnonneg : 0 ≤ gramCoeff (n + 1) k (X ^ k) := by
      rw [gramCoeff_X_pow_eq hn1 hk1]
      positivity
    rw [h0, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) k) hnonneg)]
  have hgram_ub := (gramCoeff_X_pow_bounds hn1 hk1).2
  have hphi_ub : |(gramPoly (n + 1) k).eval y| ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    abs_gramPoly_eval_mem_dinSet_le hn1 hk1 hy
  have hprod_eq : s ^ k * (2 * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k *
      Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ))) =
      2 * (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
    have hfac_eq1 : (n + 1) + k = n + k + 1 := by omega
    have hfac_eq2 : (n + 1) - k = n - k + 1 := by omega
    have hs_pow : s ^ k * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k = (2 * (n : ℝ))⁻¹ ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp [s]
      push_cast
      field_simp
    rw [hfac_eq1, hfac_eq2]
    calc s ^ k * (2 * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)))
        = 2 * (s ^ k * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k) *
            Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by ring
      _ = 2 * (2 * (n : ℝ))⁻¹ ^ k *
            Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
          rw [hs_pow]
  calc |gramCoeff (n + 1) k p0| * |(gramPoly (n + 1) k).eval y|
      ≤ (s ^ k * (2 * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k *
          Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ)))) *
          Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [hcoeff]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hgram_ub (by positivity))
          hphi_ub (abs_nonneg _) (by positivity)
    _ = 2 * Real.sqrt (n + 1 : ℝ) * (2 * (n : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
        rw [hprod_eq]
        push_cast
        ring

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
  have hstretch : ((n + 1 : ℝ) / (n : ℝ)) ^ k ≤ 3 := stretch_pow_le_three hn hkn.le
  have hpow : (2 * (n : ℝ))⁻¹ ^ k =
      ((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * (n + 1 : ℝ))⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc 2 * Real.sqrt (n + 1 : ℝ) * (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ))
      = 2 * Real.sqrt (n + 1 : ℝ) *
          (((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * (n + 1 : ℝ))⁻¹ ^ k) *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
        rw [hpow]
    _ ≤ 2 * Real.sqrt (n + 1 : ℝ) * (3 * (2 * (n + 1 : ℝ))⁻¹ ^ k) *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by
        gcongr
    _ = 6 * Real.sqrt (n + 1 : ℝ) * (2 * (n + 1 : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k + 1).factorial : ℝ) / ((n - k + 1).factorial : ℝ)) := by ring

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
  let r : ℝ[X] := P - C (P.coeff k) * X ^ k
  have hr_deg : r.natDegree < k := by
    have hcm : (C (P.coeff k) * X ^ k).natDegree ≤ k :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le k)
    have hle : r.natDegree ≤ k := (natDegree_sub_le_of_le hP hcm).trans_eq (max_self _)
    have htop : r.coeff k = 0 := by
      simp only [r, coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, sub_self]
    by_contra! hge
    have hreq : r.natDegree = k := by omega
    have hne : r.coeff k ≠ 0 := by
      conv_lhs => arg 2; rw [← hreq]
      exact leadingCoeff_ne_zero.2 (by intro h0; simp [h0] at hreq; omega)
    exact hne htop
  let p : ℝ[X] := r + C (P.coeff k) * q
  have hp_deg : p.natDegree < k := by
    have hcqm : (C (P.coeff k) * q).natDegree < k :=
      (natDegree_C_mul_le _ _).trans_lt hq_deg
    have hle : p.natDegree ≤ max r.natDegree (C (P.coeff k) * q).natDegree := natDegree_add_le _ _
    exact hle.trans_lt (max_lt hr_deg hcqm)
  refine ⟨p, hp_deg, fun x hx ↦ ?_⟩
  have hev : p.eval x - P.eval x = P.coeff k * (q.eval x - x ^ k) := by
    simp only [p, r, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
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
  have hr_deg : r.natDegree ≤ k := (natDegree_sub_le_of_le hp hq.le).trans_eq (max_self _)
  have hgram : gramCoeff n k r = gramCoeff n k p := by
    rw [gramCoeff_sub_left, gramCoeff_eq_zero_of_natDegree_lt hn hkn hq, sub_zero]
  have hinner := gramInner_self_eq_sum_sq hn hkn hr_deg
  have hk_mem : k ∈ range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have hsq_le : (gramCoeff n k p) ^ 2 ≤ gramInner n r r := by
    rw [← hgram, hinner]
    exact Finset.single_le_sum (f := fun d ↦ (gramCoeff n d r) ^ 2) (fun _ _ ↦ sq_nonneg _) hk_mem
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_contra! hlt
  have hlt_i : ∀ i : Fin n, (r.eval (dinPoint n i)) ^ 2 < (gramCoeff n k p) ^ 2 := fun i ↦ by
    have hi : dinPoint n i ∈ dinSet n := dinPoint_mem_dinSet n i
    have hlt' := hlt (dinPoint n i) hi
    have hev : r.eval (dinPoint n i) = p.eval (dinPoint n i) - q.eval (dinPoint n i) := by
      simp [r]
    rw [hev]
    exact sq_lt_sq.2 (by simpa [abs_of_nonneg (abs_nonneg _)] using hlt')
  have hsum_lt :
      ∑ i : Fin n, r.eval (dinPoint n i) * r.eval (dinPoint n i) < n * (gramCoeff n k p) ^ 2 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin n, r.eval (dinPoint n i) * r.eval (dinPoint n i)
        = ∑ i : Fin n, (r.eval (dinPoint n i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      _ < ∑ _i : Fin n, (gramCoeff n k p) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt_i i
      _ = n * (gramCoeff n k p) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hgram_lt : gramInner n r r < (gramCoeff n k p) ^ 2 := by
    rw [gramInner_def]
    calc (1 / (n : ℝ)) * ∑ i : Fin n, r.eval (dinPoint n i) * r.eval (dinPoint n i)
        < (1 / (n : ℝ)) * (n * (gramCoeff n k p) ^ 2) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (gramCoeff n k p) ^ 2 := by field_simp
  linarith

private theorem natDegree_sub_comp_add_C_lt {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (a : ℝ) : (p - p.comp (X + C a)).natDegree < k := by
  by_cases hlt : p.natDegree < k
  · have hc_deg : (p.comp (X + C a)).natDegree < k := by
      have hlin : (X + C a).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by simp [natDegree_X, natDegree_C])
      exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt (by simpa using hlt)
    exact (natDegree_sub_le _ _).trans_lt (max_lt hlt hc_deg)
  · have hpeq : p.natDegree = k := by omega
    have hlin_deg : (X + C a).natDegree = 1 := by
      rw [← one_mul X]
      exact natDegree_linear one_ne_zero
    have hlin_lead : (X + C a).leadingCoeff = 1 := by
      rw [← one_mul X]
      exact leadingCoeff_linear one_ne_zero
    have hc_deg : (p.comp (X + C a)).natDegree = k := by
      rw [natDegree_comp, hpeq, hlin_deg, mul_one]
    have hc_lead : (p.comp (X + C a)).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hlin_lead, one_pow, mul_one]
    have hle : (p - p.comp (X + C a)).natDegree ≤ k :=
      (natDegree_sub_le_of_le hpeq.le hc_deg.le).trans_eq (max_self _)
    have htop : (p - p.comp (X + C a)).coeff k = 0 := by
      rw [coeff_sub]
      have h1 : p.coeff k = p.leadingCoeff := by
        conv_lhs => rw [← hpeq]
        exact coeff_natDegree
      have h2 : (p.comp (X + C a)).coeff k = (p.comp (X + C a)).leadingCoeff := by
        conv_lhs => rw [← hc_deg]
        exact coeff_natDegree
      rw [h1, h2, hc_lead, sub_self]
    by_contra! hge
    have hdeq : (p - p.comp (X + C a)).natDegree = k := by omega
    have hne : (p - p.comp (X + C a)).coeff k ≠ 0 := by
      conv_lhs => rw [← hdeq]
      exact leadingCoeff_ne_zero.2 (by intro h0; simp [h0] at hdeq; omega)
    exact hne htop

/-- Uniform approximation lower bounds on `dinSet n` transfer unchanged to `doutSet n`. -/
theorem exists_mem_doutSet_of_dinSet {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) {ε : ℝ}
    (hdin : ∀ q : ℝ[X], q.natDegree < k → ∃ x ∈ dinSet n, ε ≤ |p.eval x - q.eval x|) :
    ∀ q' : ℝ[X], q'.natDegree < k → ∃ x ∈ doutSet n, ε ≤ |p.eval x - q'.eval x| := by
  intro q' hq'
  let a : ℝ := 1 / (n : ℝ)
  let q : ℝ[X] := q'.comp (X + C a) + (p - p.comp (X + C a))
  have hlin_deg : (X + C a).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp [natDegree_X, natDegree_C])
  have hcomp_q : (q'.comp (X + C a)).natDegree < k :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin_deg)).trans_lt (by simpa using hq')
  have hsub_deg : (p - p.comp (X + C a)).natDegree < k := natDegree_sub_comp_add_C_lt hk hp a
  have hq_deg : q.natDegree < k :=
    (natDegree_add_le _ _).trans_lt (max_lt hcomp_q hsub_deg)
  obtain ⟨t, ht, hε⟩ := hdin q hq_deg
  refine ⟨t + a, add_inv_mem_doutSet_of_mem_dinSet hn ht, ?_⟩
  have hev : p.eval (t + a) - q'.eval (t + a) = p.eval t - q.eval t := by
    simp only [q, eval_add, eval_sub, eval_comp, eval_X, eval_C]
    ring
  rw [hev]
  exact hε

/-- Scaling identity on `dinSet (n + 1)` giving the exact constant `1` for `doutSet n`. -/
theorem stretch_gramCoeff_X_pow_ge {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) :
    (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤
      ((n + 1 : ℝ) / (n : ℝ)) ^ k * gramCoeff (n + 1) k (X ^ k) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hk1 : k < n + 1 := by omega
  rw [gramCoeff_X_pow_eq hn1 hk1]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac_num : ((n + 1 + k).factorial : ℝ) = (n + k + 1 : ℝ) * ((n + k).factorial : ℝ) := by
    rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hfac_den : ((n + 1 - k).factorial : ℝ) =
      ((n - k + 1 : ℕ) : ℝ) * ((n - k).factorial : ℝ) := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show n - k + 1 = n - k + 1 by rfl]
  have hcomb :
      Real.sqrt ((((n + 1) - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ)) =
      Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (n + 1) + k = n + 1 + k by omega, show (n + 1) - k = n + 1 - k by omega,
      hfac_num, hfac_den]
    have heq_sub : (((n + 1 - k : ℕ) : ℝ)) = ((n - k + 1 : ℕ) : ℝ) := by
      congr 1; omega
    rw [heq_sub]
    have hne1 : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hne2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  have hpow : ((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k =
      (2 * (n : ℝ))⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp
  have htech_ub : Real.sqrt (techProd k) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using techProd_le_one k⟩
  have hnk_ge_one : 1 ≤ Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) := by
    rw [Real.one_le_sqrt, one_le_div hn1_pos]
    have hk_nonneg : (0 : ℝ) ≤ k := by positivity
    linarith
  have hrew : ((n + 1 : ℝ) / (n : ℝ)) ^ k *
      ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k *
        Real.sqrt ((((n + 1) - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ)) /
        Real.sqrt (techProd k)) =
      (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) /
        Real.sqrt (techProd k) := by
    calc ((n + 1 : ℝ) / (n : ℝ)) ^ k *
          ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k *
            Real.sqrt ((((n + 1) - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ)) /
            Real.sqrt (techProd k))
        = (((n + 1 : ℝ) / (n : ℝ)) ^ k * (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ^ k) *
            (Real.sqrt ((((n + 1) - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              Real.sqrt ((((n + 1) + k).factorial : ℝ) / (((n + 1) - k).factorial : ℝ))) /
            Real.sqrt (techProd k) := by ring
      _ = (2 * (n : ℝ))⁻¹ ^ k *
            (Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
              Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) /
            Real.sqrt (techProd k) := by rw [hpow, hcomb]
      _ = _ := by ring
  rw [hrew]
  calc (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))
      = (2 * (n : ℝ))⁻¹ ^ k * 1 *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by ring
    _ ≤ (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
        gcongr
    _ ≤ (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt ((n + k + 1 : ℝ) / (n + 1 : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) /
          Real.sqrt (techProd k) :=
        le_div_self (by positivity) (Real.sqrt_pos.2 (techProd_pos k)) htech_ub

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
  have hlin : (C s * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hP_in_deg : P_in.natDegree ≤ k :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans (by simpa using hP)
  have hq_in_deg : q_in.natDegree < k :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt (by simpa using hq)
  obtain ⟨y, hy, hy_err⟩ := exists_mem_dinSet_gramCoeff_le hn1 hk1 hP_in_deg hq_in_deg
  have hy_out : s * y ∈ doutSet n := by
    rw [doutSet_eq_stretch hn]
    exact Finset.mem_image_of_mem _ hy
  refine ⟨s * y, hy_out, ?_⟩
  have hdiff : P.eval (s * y) - q.eval (s * y) = P_in.eval y - q_in.eval y := by
    simp [P_in, q_in, eval_comp, eval_mul, eval_C, eval_X]
  have hcoeff_in : gramCoeff (n + 1) k P_in =
      P.coeff k * (s ^ k * gramCoeff (n + 1) k (X ^ k)) := by
    let rem : ℝ[X] := P_in - C (P.coeff k * s ^ k) * X ^ k
    have hrem_deg : rem.natDegree < k := by
      have hk0 : k ≠ 0 := by omega
      have hP_lt : (P - C (P.coeff k) * X ^ k).natDegree < k := by
        have hcm0 : (C (P.coeff k) * X ^ k).natDegree ≤ k :=
          (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le k)
        have hle0 : (P - C (P.coeff k) * X ^ k).natDegree ≤ k :=
          (natDegree_sub_le_of_le hP hcm0).trans_eq (max_self _)
        have ht0 : (P - C (P.coeff k) * X ^ k).coeff k = 0 := by
          simp only [coeff_sub, coeff_C_mul, coeff_X_pow_self, mul_one, sub_self]
        by_contra! hge
        have hdeq : (P - C (P.coeff k) * X ^ k).natDegree = k := by omega
        have hne : (P - C (P.coeff k) * X ^ k).coeff k ≠ 0 := by
          have hl : (P - C (P.coeff k) * X ^ k).leadingCoeff ≠ 0 :=
            leadingCoeff_ne_zero.2 fun h0 ↦ by rw [h0, natDegree_zero] at hdeq; omega
          have hc : (P - C (P.coeff k) * X ^ k).coeff (P - C (P.coeff k) * X ^ k).natDegree =
              (P - C (P.coeff k) * X ^ k).leadingCoeff := coeff_natDegree
          rw [hdeq] at hc
          rw [hc]
          exact hl
        exact hne ht0
      have hcomp_add : P_in = (P - C (P.coeff k) * X ^ k).comp (C s * X) +
          (C (P.coeff k) * X ^ k).comp (C s * X) := by
        dsimp [P_in]
        rw [sub_comp]
        ring
      have hcomp_mon : (C (P.coeff k) * X ^ k).comp (C s * X) =
          C (P.coeff k * s ^ k) * X ^ k := by
        simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
        rw [← mul_assoc, ← C_mul]
      have hrem_eq : rem = (P - C (P.coeff k) * X ^ k).comp (C s * X) := by
        dsimp [rem]
        rw [hcomp_add, hcomp_mon]
        ring
      rw [hrem_eq]
      exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt (by simpa using hP_lt)
    have hP_in_eq : P_in = rem + C (P.coeff k * s ^ k) * X ^ k := by dsimp [rem]; ring
    rw [hP_in_eq, gramCoeff_add_left, gramCoeff_eq_zero_of_natDegree_lt hn1 hk1 hrem_deg,
      zero_add, gramCoeff_smul_left]
    ring
  have hbound : |P.coeff k| *
      ((2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) ≤
      |gramCoeff (n + 1) k P_in| := by
    have hnonneg : 0 ≤ gramCoeff (n + 1) k (X ^ k) := by
      rw [gramCoeff_X_pow_eq hn1 hk1]
      positivity
    rw [hcoeff_in, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) k) hnonneg)]
    exact mul_le_mul_of_nonneg_left (stretch_gramCoeff_X_pow_ge hn hkn) (abs_nonneg _)
  rw [hdiff]
  exact hbound.trans hy_err

/-- For integers `k < n`, any degree `< k` polynomial approximating `X^k` over `doutSet n` has
error at least `(2n)^{-k} √((n + k)! / (n - k)!)`. -/
theorem exists_mem_doutSet_le_sub_X_pow {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {p : ℝ[X]}
    (hp : p.natDegree < k) :
    ∃ x ∈ doutSet n,
      (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤
        |p.eval x - x ^ k| := by
  obtain ⟨x, hx, h⟩ := exists_mem_doutSet_le_sub_poly hn hkn (natDegree_X_pow_le k) hp
  refine ⟨x, hx, ?_⟩
  simp only [coeff_X_pow_self, abs_one, one_mul, eval_pow, eval_X] at h
  rwa [abs_sub_comm]

end Cslib.DiscreteChebyshev
