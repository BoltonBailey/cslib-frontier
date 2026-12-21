/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.Data.MvPolynomial.TopDegreeProd
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange

/-!
# Dyson's Constant-Term Theorem and Forbidden-Difference Grid Avoidance

Strictly zero-`Real` and zero-`Complex` formalization of F. J. Dyson's (1962) constant-term
theorem via I. J. Good's (1970) polynomial Lagrange-interpolation proof [Dyson1962] [Gunson1962]
[Wilson1962] [Good1970], together with the Dyson–Nullstellensatz forbidden-difference grid
avoidance theorem [Alon1999] [KarasevPetrov2012]:

* `good_dyson_recurrence`: Good's exact polynomial recurrence for the Dyson constant term.
* `dyson_constant_term_int`, `dyson_constant_term_commRing`: Dyson's constant-term identity over
  `ℤ` and every commutative ring with both index/sign conventions.
* `dyson_grid_nonvanishing`: forbidden-difference grid avoidance over every integral domain.

## Main definitions

* `Cslib.Combinatorics.CombinatorialNullstellensatz.dysonPoly`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.dysonTargetExp`

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.good_dyson_recurrence`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_constant_term_int`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_constant_term_commRing`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_grid_nonvanishing`

## References

* [F. J. Dyson, *Statistical theory of the energy levels of complex systems. I*][Dyson1962]
* [J. Gunson, *Proof of a conjecture by Dyson in the statistical theory of energy
  levels*][Gunson1962]
* [K. G. Wilson, *Proof of a conjecture by Dyson*][Wilson1962]
* [I. J. Good, *Short proof of a conjecture by Dyson*][Good1970]
* [N. Alon, *Combinatorial Nullstellensatz*][Alon1999]
* [R. N. Karasev, F. V. Petrov, *Partitions of nonzero elements of a finite field into
  pairs*][KarasevPetrov2012]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CombinatorialNullstellensatz

open scoped BigOperators
open Cslib.ForMathlib.MvPolynomial

universe u

/-- Homogeneous Dyson polynomial `∏_i ∏_{j ≠ i} (X_j - X_i)^{a_i}` clearing denominators of
Dyson's Laurent product `∏_{i ≠ j} (1 - X_i / X_j)^{a_i}` by `∏_j X_j^{(∑_i a_i) - a_j}`. -/
@[expose] noncomputable def dysonPoly (R : Type u) [CommRing R] {n : ℕ}
    (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j - MvPolynomial.X i) ^ a i

/-- Target exponent `d_j = (∑_i a_i) - a_j` corresponding to the Laurent constant term `[X^0]`. -/
@[expose] noncomputable def dysonTargetExp {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin n => (∑ i : Fin n, a i) - a j

private theorem dysonTargetExp_apply {n : ℕ} (a : Fin n → ℕ) (j : Fin n) :
    dysonTargetExp a j = (∑ i : Fin n, a i) - a j := rfl

private theorem map_dysonPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (a : Fin n → ℕ) :
    MvPolynomial.map φ (dysonPoly R a) = dysonPoly S a := by
  simp only [dysonPoly, map_prod, map_pow, map_sub, MvPolynomial.map_X]

private theorem dysonPoly_eq_update_mul {R : Type u} [CommRing R] {n : ℕ}
    (a : Fin n → ℕ) {k : Fin n} (hk : 1 ≤ a k) :
    dysonPoly R a =
      dysonPoly R (Function.update a k (a k - 1)) *
        ∏ j ∈ Finset.univ.erase k, (MvPolynomial.X j - MvPolynomial.X k) := by
  rw [dysonPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), dysonPoly,
    Finset.prod_apply_update_of_mem (Finset.mem_univ k)
      (fun i m => ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j - MvPolynomial.X i) ^ m),
    mul_right_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by rw [← pow_succ, Nat.sub_add_cancel hk]

private theorem lagrange_sum_eq_one {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {x : Fin n → ℚ} (hx : Function.Injective x) :
    ∑ k ∈ S, ∏ i ∈ S.erase k, x i * (x i - x k)⁻¹ = 1 := by
  have h0 := congrArg (Polynomial.eval 0) (Lagrange.sum_basis (v := x) (s := S) hx.injOn hS)
  rw [Polynomial.eval_one, Polynomial.eval_finsetSum] at h0
  refine (Finset.sum_congr rfl fun k _ => (Finset.prod_congr rfl fun i _ => by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub, ← neg_sub (x i) (x k), inv_neg, neg_mul_neg, mul_comm]).trans
    (Polynomial.eval_prod _ _ 0).symm).trans h0

private theorem erase_eq_pos_erase_union_zero {n : ℕ} (a : Fin n → ℕ) {k : Fin n} (hk : 1 ≤ a k) :
    Finset.univ.erase k =
      (Finset.univ.filter fun j : Fin n => 1 ≤ a j).erase k ∪
        Finset.univ.filter (fun j : Fin n => a j = 0) ∧
    Disjoint ((Finset.univ.filter fun j : Fin n => 1 ≤ a j).erase k)
      (Finset.univ.filter fun j : Fin n => a j = 0) :=
  ⟨Finset.ext fun _ => by simp; grind,
    Finset.disjoint_left.mpr fun _ h₁ h₂ => by simp at h₁ h₂; omega⟩

private theorem good_dyson_eval_eq_of_injective {n : ℕ} (a : Fin n → ℕ)
    (hS_ne : (Finset.univ.filter fun k : Fin n => 1 ≤ a k).Nonempty)
    {x : Fin n → ℚ} (hx_inj : Function.Injective x) :
    let S : Finset (Fin n) := Finset.univ.filter fun k => 1 ≤ a k
    let Z : Finset (Fin n) := Finset.univ.filter fun j => a j = 0
    MvPolynomial.eval x (dysonPoly ℚ a) =
      MvPolynomial.eval x
        (∑ k ∈ S, dysonPoly ℚ (Function.update a k (a k - 1)) *
          (∏ i ∈ S.erase k, MvPolynomial.X i) *
          (∏ j ∈ Z, (MvPolynomial.X j - MvPolynomial.X k))) := by
  intro S Z
  rw [← mul_one (MvPolynomial.eval x (dysonPoly ℚ a)), ← lagrange_sum_eq_one hS_ne hx_inj,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).2
  obtain ⟨hpart_eq, hpart_disj⟩ := erase_eq_pos_erase_union_zero a hk1
  rw [dysonPoly_eq_update_mul a hk1, hpart_eq, Finset.prod_union hpart_disj]
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_X, mul_assoc]
  rw [mul_comm (∏ j ∈ Z, (x j - x k)), ← mul_assoc (∏ i ∈ S.erase k, (x i - x k)),
    ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) <| congrArg (· * _) <| Finset.prod_congr rfl fun i hi => by
    rw [mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase hi))),
      mul_one]

private theorem good_dyson_poly_identity {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    dysonPoly ℤ a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        dysonPoly ℤ (Function.update a k (a k - 1)) *
          (∏ i ∈ (Finset.univ.filter (fun k : Fin n => 1 ≤ a k)).erase k, MvPolynomial.X i) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => a j = 0),
            (MvPolynomial.X j - MvPolynomial.X k)) := by
  have hS_ne : (Finset.univ.filter fun k : Fin n => 1 ≤ a k).Nonempty :=
    (Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin n, a i ≠ 0)).imp fun i ⟨_, hi⟩ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
  refine sub_eq_zero.mp <| MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  rw [map_zero]
  set D := MvPolynomial.map (Int.castRingHom ℚ) _
  let M := D.totalDegree + 1
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun i => (Finset.range M).image fun t => ((M * i.val + t : ℕ) : ℚ))
    (fun i => by
      rw [Finset.card_image_of_injective _ fun _ _ h => Nat.add_left_cancel (Nat.cast_injective h),
        Finset.card_range]
      exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i))
    fun x hxG => ?_
  have hx_inj : Function.Injective x := fun i₁ i₂ heq => by
    obtain ⟨t₁, ht₁, hx₁⟩ := Finset.mem_image.mp (hxG i₁)
    obtain ⟨t₂, ht₂, hx₂⟩ := Finset.mem_image.mp (hxG i₂)
    have hnat : M * i₁.val + t₁ = M * i₂.val + t₂ :=
      Nat.cast_injective (hx₁.trans (heq.trans hx₂.symm))
    exact Fin.ext (by simp only [Finset.mem_range] at ht₁ ht₂; nlinarith)
  simpa [D, map_dysonPoly] using sub_eq_zero.mpr (good_dyson_eval_eq_of_injective a hS_ne hx_inj)

private theorem degreeOf_dysonPoly_of_zero {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (b : Fin n → ℕ) {r : Fin n} (hr : b r = 0) :
    (dysonPoly R b).degreeOf r ≤ ∑ i : Fin n, b i := by
  refine (MvPolynomial.degreeOf_prod_le r _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rcases eq_or_ne i r with rfl | hir
  · simp [hr]
  · refine (MvPolynomial.degreeOf_prod_le r _ _).trans
      ((Finset.sum_le_sum (g := fun j => if j = r then b i else 0) fun j _ =>
        (MvPolynomial.degreeOf_pow_le r _ _).trans <| by
          have := MvPolynomial.degreeOf_sub_le r
            (MvPolynomial.X j : MvPolynomial (Fin n) R) (MvPolynomial.X i)
          by_cases hjr : j = r
          · simp_all [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne, Ne.symm]
            nlinarith
          · simp_all [MvPolynomial.degreeOf_X_of_ne, Ne.symm]).trans ?_)
    simp only [Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
    split_ifs <;> omega

private theorem sum_update_pred {n : ℕ} (a : Fin n → ℕ) {k : Fin n} (hk : 1 ≤ a k) :
    ∑ i : Fin n, Function.update a k (a k - 1) i = (∑ i : Fin n, a i) - 1 := by
  have := Finset.sum_apply_update_add_of_mem (Finset.mem_univ k) (fun _ x => x) a (a k - 1)
  omega

private theorem dysonTargetExp_eq_update_add {n : ℕ} (a : Fin n → ℕ)
    {k : Fin n} (hk1 : 1 ≤ a k) :
    dysonTargetExp a =
      dysonTargetExp (Function.update a k (a k - 1)) +
        ∑ j ∈ Finset.univ.erase k, Finsupp.single j 1 := by
  ext j
  simp only [add_apply, sum_apply, dysonTargetExp_apply, sum_update_pred a hk1,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
  rcases eq_or_ne j k with rfl | hjk
  · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]; omega
  · have := Finset.add_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j) (Finset.mem_univ k) hjk
    simp only [Function.update_of_ne hjk, hjk, ne_eq, not_false_eq_true, ↓reduceIte]; omega

private theorem good_dyson_proper_subset_coeff_zero {n : ℕ} (a : Fin n → ℕ)
    (hpos : 1 ≤ ∑ i : Fin n, a i) {k : Fin n} (hk1 : 1 ≤ a k)
    {T : Finset (Fin n)}
    (hTsub : T ⊆ Finset.univ.filter fun j : Fin n => a j = 0)
    (hTne : T ≠ ∅) :
    let S : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ a i
    let Z : Finset (Fin n) := Finset.univ.filter fun j => a j = 0
    (dysonPoly ℤ (Function.update a k (a k - 1)) * (∏ i ∈ S.erase k, MvPolynomial.X i) *
      (((-1) ^ T.card * ∏ j ∈ Z \ T, MvPolynomial.X j) * ∏ _j ∈ T, MvPolynomial.X k)).coeff
        (dysonTargetExp a) = 0 := by
  intro S Z
  obtain ⟨r, hrT⟩ := Finset.ne_empty_iff_nonempty.mp hTne
  have har0 : a r = 0 := (Finset.mem_filter.mp (hTsub hrT)).2
  have hrk : r ≠ k := fun h => absurd (h ▸ har0) (by omega)
  rw [mul_assoc, MvPolynomial.prod_X_eq_monomial, MvPolynomial.prod_X_eq_monomial,
    MvPolynomial.prod_X_eq_monomial, ← map_one MvPolynomial.C, ← map_neg, ← map_pow,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs with hle
  · refine mul_eq_zero_of_left (MvPolynomial.notMem_support_iff.mp <|
      MvPolynomial.notMem_support_of_degreeOf_lt r ?_) _
    have hd1 : (dysonPoly ℤ (Function.update a k (a k - 1))).degreeOf r ≤ (∑ i, a i) - 1 :=
      sum_update_pred a hk1 ▸ degreeOf_dysonPoly_of_zero _ (by simp [hrk, har0])
    have hmr : ((∑ j ∈ S.erase k, Finsupp.single j (1 : ℕ)) +
        ((∑ j ∈ Z \ T, Finsupp.single j (1 : ℕ)) + ∑ _j ∈ T, Finsupp.single k (1 : ℕ))) r = 0 := by
      simp [S, Z, Finsupp.single_apply, hrT, hrk.symm, har0]
    simp only [Finsupp.tsub_apply, dysonTargetExp_apply, hmr, har0, Nat.sub_zero]; omega
  · rfl

/-- I. J. Good's (1970) exact polynomial recurrence for Dyson's constant-term coefficient
[Good1970]. -/
theorem good_dyson_recurrence {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    (dysonPoly ℤ a).coeff (dysonTargetExp a) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        (dysonPoly ℤ (Function.update a k (a k - 1))).coeff
          (dysonTargetExp (Function.update a k (a k - 1))) := by
  rw [good_dyson_poly_identity a hpos, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).2
  rw [Finset.prod_sub (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) ℤ))
      (fun _ => MvPolynomial.X k),
    Finset.mul_sum, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _) fun T hT hTne =>
      good_dyson_proper_subset_coeff_zero a hpos hk1 (Finset.mem_powerset.mp hT) hTne,
    Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, Finset.prod_empty, mul_one, mul_assoc]
  obtain ⟨hunion, hdisj⟩ := erase_eq_pos_erase_union_zero a hk1
  rw [← Finset.prod_union hdisj, ← hunion, MvPolynomial.prod_X_eq_monomial,
    dysonTargetExp_eq_update_add a hk1, MvPolynomial.coeff_mul_monomial, mul_one]

private theorem multinomial_pascal_univ {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    Nat.multinomial Finset.univ a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        Nat.multinomial Finset.univ (Function.update a k (a k - 1)) := by
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := Finset.univ) fun i _ => Nat.factorial_pos (a i)) ?_
  rw [Nat.multinomial_spec, Finset.mul_sum, Finset.sum_congr
      (s₁ := Finset.univ.filter fun k : Fin n => 1 ≤ a k) rfl fun k hk => by
    have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Nat.mul_factorial_pred (by omega : a k ≠ 0), mul_assoc (a k),
      ← Finset.prod_apply_update_of_mem (Finset.mem_univ k)
        (fun _ (m : ℕ) => m.factorial) a (a k - 1),
      mul_assoc, Nat.multinomial_spec, sum_update_pred a hk1],
    ← Finset.sum_mul, Finset.sum_filter_of_ne fun _ _ h => by omega,
    Nat.mul_factorial_pred (by omega)]

/-- F. J. Dyson's (1962) constant-term theorem over `ℤ` ([Dyson1962], [Gunson1962], [Wilson1962],
[Good1970]): for every `n : ℕ` and `a : Fin n → ℕ`,
`[∏_j X_j^{N - a_j}] dysonPoly ℤ a = + N! / ∏_i a_i!`. -/
theorem dyson_constant_term_int {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, (a i).factorial) ∣ (∑ i : Fin n, a i).factorial ∧
    (dysonPoly ℤ a).coeff (dysonTargetExp a) =
      (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : ℤ) ∧
    (dysonPoly ℤ a).coeff (dysonTargetExp a) = (Nat.multinomial Finset.univ a : ℤ) := by
  have hmain (N : ℕ) : ∀ b : Fin n → ℕ, ∑ i : Fin n, b i = N →
      (dysonPoly ℤ b).coeff (dysonTargetExp b) = (Nat.multinomial Finset.univ b : ℤ) := by
    induction N with
    | zero =>
      intro b hb
      have hb0 : ∀ i, b i = 0 := fun i => Finset.sum_eq_zero_iff.mp hb i (Finset.mem_univ i)
      simp [dysonPoly, Nat.multinomial, hb0,
        show dysonTargetExp b = 0 from Finsupp.ext fun j => by simp [dysonTargetExp_apply, hb0]]
    | succ N ih =>
      intro b hb
      rw [good_dyson_recurrence b (by omega), multinomial_pascal_univ b (by omega), Nat.cast_sum]
      exact Finset.sum_congr rfl fun k hk => ih _ <| by
        rw [sum_update_pred b (Finset.mem_filter.mp hk).2, hb, Nat.add_sub_cancel]
  exact ⟨Nat.prod_factorial_dvd_factorial_sum Finset.univ a, hmain _ a rfl, hmain _ a rfl⟩

private theorem dysonPoly_swap (R : Type u) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    dysonPoly R a =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j) ^ a j :=
  Finset.prod_comm' fun i j => by simp [ne_comm]

private theorem dysonPoly_neg_flip (R : Type u) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) ^ a i) =
      MvPolynomial.C ((-1 : R) ^ ((n - 1) * ∑ i : Fin n, a i)) * dysonPoly R a := by
  have hfac (i j : Fin n) :
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) ^ a i =
      MvPolynomial.C ((-1 : R) ^ a i) * (MvPolynomial.X j - MvPolynomial.X i) ^ a i := by
    rw [← neg_sub (MvPolynomial.X j), neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  simp_rw [hfac, Finset.prod_mul_distrib, dysonPoly]
  simp [Finset.prod_const, ← pow_mul, mul_comm (a _), Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]

/-- All-`CommRing` Dyson constant-term theorem covering `(X_j - X_i)^{a_i}`, the reindexed
equivalent `(X_i - X_j)^{a_j}` (`+1` sign), and `(X_i - X_j)^{a_i}` (`(-1)^{(n-1) ∑ a_i}` sign)
[Dyson1962] [Good1970]. -/
theorem dyson_constant_term_commRing (R : Type u) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    dysonPoly R a =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j) ^ a j) ∧
    (dysonPoly R a).coeff (dysonTargetExp a) =
      (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : R) ∧
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) ^ a i).coeff
        (dysonTargetExp a) =
      (-1 : R) ^ ((n - 1) * ∑ i : Fin n, a i) *
        (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : R) := by
  have hcoeff : (dysonPoly R a).coeff (dysonTargetExp a) =
      (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : R) := by
    rw [← map_dysonPoly (Int.castRingHom R), MvPolynomial.coeff_map,
      (dyson_constant_term_int a).2.1, eq_intCast, Int.cast_natCast]
  exact ⟨dysonPoly_swap _ _, hcoeff,
    by rw [dysonPoly_neg_flip _ _, MvPolynomial.coeff_C_mul, hcoeff]⟩

private theorem degree_dysonTargetExp {n : ℕ} (a : Fin n → ℕ) :
    (dysonTargetExp a).degree = (n - 1) * ∑ i : Fin n, a i := by
  rw [Finsupp.degree_eq_sum, show ∑ j : Fin n, dysonTargetExp a j =
    (∑ _ : Fin n, ∑ i, a i) - ∑ j, a j from Finset.sum_tsub_distrib _ fun j _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)]
  simp [Nat.sub_one_mul]

/-- Dyson–Nullstellensatz forbidden-difference grid avoidance theorem over every integral domain
`R` [Alon1999] [Dyson1962] [KarasevPetrov2012]: for arbitrary forbidden-difference sets `B i j` of
size `a i` (`i ≠ j`), if the multinomial coefficient `(∑ a_i)! / ∏ a_i!` is nonzero in `R` and
`(∑ a_i) - a_j < |S_j|` for every `j` (beating greedy `2 (n - 1) r + 1` down to `(n - 1) r + 1`
in the uniform case `a_i = r`), then there exists `x ∈ ∏ S_j` avoiding `x_j - x_i ∈ B i j` for all
`i ≠ j`. -/
theorem dyson_grid_nonvanishing {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} (a : Fin n → ℕ)
    (hne : (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : R) ≠ 0)
    (B : Fin n → Fin n → Finset R) (hB : ∀ i j : Fin n, i ≠ j → (B i j).card = a i)
    (S : Fin n → Finset R) (hS : ∀ j : Fin n, (∑ i : Fin n, a i) - a j < (S j).card) :
    ∃ x : Fin n → R, (∀ j : Fin n, x j ∈ S j) ∧
      ∀ i j : Fin n, i ≠ j → ∀ c ∈ B i j, x j - x i ≠ c := by
  let F (i j : Fin n) : MvPolynomial (Fin n) R :=
    ∏ c ∈ B i j, (MvPolynomial.X j - MvPolynomial.X i - MvPolynomial.C c)
  let P : MvPolynomial (Fin n) R := ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, F i j
  have hF_deg (i j : Fin n) (hj : j ∈ Finset.univ.erase i) : (F i j).totalDegree ≤ a i := by
    dsimp only [F]
    total_degree [hB i j (Finset.ne_of_mem_erase hj).symm]
  have hinner_deg (i : Fin n) : (∏ j ∈ Finset.univ.erase i, F i j).totalDegree ≤ (n - 1) * a i := by
    total_degree [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hcoeff_eq : P.coeff (dysonTargetExp a) = (dysonPoly R a).coeff (dysonTargetExp a) :=
    coeff_prod_eq_of_top_degree_eq _ _ _ (fun i => (n - 1) * a i) (fun i _ => hinner_deg i)
      (fun i _ q hq => coeff_prod_eq_of_top_degree_eq _ _ _ (fun _ => a i) (hF_deg i)
        (fun j hj m hm => by
          have hcard := hB i j (Finset.ne_of_mem_erase hj).symm
          rw [← hcard, ← Finset.prod_const]
          exact coeff_prod_eq_of_top_degree_eq (B i j) _ _ (fun _ => 1)
            (fun _ _ => by total_degree)
            (fun _ _ _ hk => coeff_eq_of_totalDegree_sub_lt (by simp) hk)
            m (by simpa [hcard] using hm))
        q (by simpa using hq))
      _ (by rw [← Finset.mul_sum, degree_dysonTargetExp])
  have hcoeff : P.coeff (dysonTargetExp a) ≠ 0 :=
    hcoeff_eq.symm ▸ (dyson_constant_term_commRing R a).2.1.symm ▸ hne
  have hdeg : P.totalDegree = (dysonTargetExp a).degree :=
    le_antisymm ((MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun i _ => hinner_deg i).trans_eq
        (by rw [← Finset.mul_sum, degree_dysonTargetExp]))
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff))
  obtain ⟨x, hxS, hxeval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    P (dysonTargetExp a) hcoeff hdeg S hS
  refine ⟨x, hxS, fun i j hij c hc hxeq => hxeval ?_⟩
  simp only [P, F, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) <| Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) <|
    Finset.prod_eq_zero hc (sub_eq_zero.mpr hxeq)

end Cslib.Combinatorics.CombinatorialNullstellensatz
