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

universe u

/-- Homogeneous Dyson polynomial `∏_i ∏_{j ≠ i} (X_j - X_i)^{a_i}` clearing denominators of
Dyson's Laurent product `∏_{i ≠ j} (1 - X_i / X_j)^{a_i}` by `∏_j X_j^{(∑_i a_i) - a_j}`. -/
@[expose] noncomputable def dysonPoly (R : Type u) [CommRing R] {n : ℕ}
    (a : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j - MvPolynomial.X i) ^ a i

/-- Target exponent `d_j = (∑_i a_i) - a_j` corresponding to the Laurent constant term `[X^0]`. -/
@[expose] noncomputable def dysonTargetExp {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin n => (∑ i : Fin n, a i) - a j

@[local simp]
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
  unfold dysonPoly
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Finset.prod_apply_update_of_mem (Finset.mem_univ k)
      (fun i m => ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j - MvPolynomial.X i) ^ m),
    mul_right_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_succ, Nat.sub_add_cancel hk]

private theorem lagrange_sum_eq_one {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {x : Fin n → ℚ} (hx : Function.Injective x) :
    ∑ k ∈ S, ∏ i ∈ S.erase k, x i * (x i - x k)⁻¹ = 1 := by
  have h0 := congrArg (Polynomial.eval 0) (Lagrange.sum_basis (v := x) (s := S) hx.injOn hS)
  rw [Polynomial.eval_one, Polynomial.eval_finsetSum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub]
  rw [← neg_sub (x i) (x k), inv_neg, neg_mul_neg, mul_comm]

private theorem erase_eq_pos_erase_union_zero {n : ℕ} (a : Fin n → ℕ) {k : Fin n} (hk : 1 ≤ a k) :
    Finset.univ.erase k =
      (Finset.univ.filter fun j : Fin n => 1 ≤ a j).erase k ∪
        Finset.univ.filter (fun j : Fin n => a j = 0) ∧
    Disjoint ((Finset.univ.filter fun j : Fin n => 1 ≤ a j).erase k)
      (Finset.univ.filter fun j : Fin n => a j = 0) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun j hjS hjZ => ?_⟩
  · ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    grind
  · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjZ
    omega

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
  have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).right
  obtain ⟨hpart_eq, hpart_disj⟩ := erase_eq_pos_erase_union_zero a hk1
  rw [dysonPoly_eq_update_mul a hk1, hpart_eq, Finset.prod_union hpart_disj]
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_X]
  have hcancel :
      (∏ i ∈ S.erase k, (x i - x k)) * (∏ i ∈ S.erase k, x i * (x i - x k)⁻¹) =
        ∏ i ∈ S.erase k, x i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : x i - x k ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase hi))
    rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
  calc
    MvPolynomial.eval x (dysonPoly ℚ (Function.update a k (a k - 1))) *
        ((∏ i ∈ S.erase k, (x i - x k)) * (∏ j ∈ Z, (x j - x k))) *
        ∏ i ∈ S.erase k, x i * (x i - x k)⁻¹
        = MvPolynomial.eval x (dysonPoly ℚ (Function.update a k (a k - 1))) *
            ((∏ i ∈ S.erase k, (x i - x k)) * ∏ i ∈ S.erase k, x i * (x i - x k)⁻¹) *
            (∏ j ∈ Z, (x j - x k)) := by ring
    _ = MvPolynomial.eval x (dysonPoly ℚ (Function.update a k (a k - 1))) *
          (∏ i ∈ S.erase k, x i) * (∏ j ∈ Z, (x j - x k)) := by rw [hcancel]

private theorem good_dyson_poly_identity {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    dysonPoly ℤ a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        dysonPoly ℤ (Function.update a k (a k - 1)) *
          (∏ i ∈ (Finset.univ.filter (fun k : Fin n => 1 ≤ a k)).erase k, MvPolynomial.X i) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => a j = 0),
            (MvPolynomial.X j - MvPolynomial.X k)) := by
  let S : Finset (Fin n) := Finset.univ.filter fun k => 1 ≤ a k
  let Z : Finset (Fin n) := Finset.univ.filter fun j => a j = 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin n, a i ≠ 0)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
  let diffZ : MvPolynomial (Fin n) ℤ :=
    dysonPoly ℤ a -
      ∑ k ∈ S, dysonPoly ℤ (Function.update a k (a k - 1)) *
        (∏ i ∈ S.erase k, MvPolynomial.X i) *
        (∏ j ∈ Z, (MvPolynomial.X j - MvPolynomial.X k))
  suffices hdiff : diffZ = 0 from sub_eq_zero.mp hdiff
  refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  rw [map_zero]
  let D : MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ) diffZ
  let M : ℕ := D.totalDegree + 1
  let G : Fin n → Finset ℚ := fun i =>
    (Finset.range M).image fun t => ((M * i.val + t : ℕ) : ℚ)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D G ?_ ?_
  · intro i
    rw [Finset.card_image_of_injective _ fun t₁ t₂ h => by
      have := Nat.cast_injective h
      omega, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · intro x hxG
    have hx_inj : Function.Injective x := fun i₁ i₂ heq => by
      rcases Finset.mem_image.mp (hxG i₁) with ⟨t₁, ht₁, hx₁⟩
      rcases Finset.mem_image.mp (hxG i₂) with ⟨t₂, ht₂, hx₂⟩
      rw [Finset.mem_range] at ht₁ ht₂
      have hnat : M * i₁.val + t₁ = M * i₂.val + t₂ :=
        Nat.cast_injective (hx₁.trans (heq.trans hx₂.symm))
      have hdiv : (M * i₁.val + t₁) / M = (M * i₂.val + t₂) / M := congrArg (· / M) hnat
      rw [Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
        Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂, add_zero, add_zero] at hdiv
      exact Fin.ext hdiv
    have hD_eq : D =
        dysonPoly ℚ a -
          ∑ k ∈ S, dysonPoly ℚ (Function.update a k (a k - 1)) *
            (∏ i ∈ S.erase k, MvPolynomial.X i) *
            (∏ j ∈ Z, (MvPolynomial.X j - MvPolynomial.X k)) := by
      simp only [D, diffZ, map_sub, map_sum, map_mul, map_prod, MvPolynomial.map_X, map_dysonPoly]
    rw [hD_eq, map_sub, sub_eq_zero]
    exact good_dyson_eval_eq_of_injective a hS_ne hx_inj

private theorem degreeOf_prod_eq_zero {R : Type u} [CommRing R] {ι σ : Type*}
    (r : σ) (s : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ x ∈ s, (f x).degreeOf r = 0) : (∏ x ∈ s, f x).degreeOf r = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero <| (MvPolynomial.degreeOf_prod_le r s f).trans
    (Finset.sum_eq_zero hf).le

private theorem degreeOf_dysonPoly_of_zero {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (b : Fin n → ℕ) {r : Fin n} (hr : b r = 0) :
    (dysonPoly R b).degreeOf r ≤ ∑ i : Fin n, b i := by
  unfold dysonPoly
  refine (MvPolynomial.degreeOf_prod_le r _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hir : i = r
  · subst hir
    simp [hr]
  · refine (MvPolynomial.degreeOf_prod_le r _ _).trans ?_
    rw [Finset.sum_eq_single r
      (fun j _ hjr => Nat.eq_zero_of_le_zero <| (MvPolynomial.degreeOf_pow_le r _ _).trans <| by
        have h0 : (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf r = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le r _ _).trans
            (by simp [MvPolynomial.degreeOf_X_of_ne (Ne.symm hjr),
              MvPolynomial.degreeOf_X_of_ne (Ne.symm hir)]))
        simp [h0])
      (fun h => absurd (Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r⟩) h)]
    refine (MvPolynomial.degreeOf_pow_le r _ _).trans ?_
    have h1 : (MvPolynomial.X r - MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf r ≤ 1 :=
      (MvPolynomial.degreeOf_sub_le r _ _).trans
        (by simp [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne (Ne.symm hir)])
    exact (Nat.mul_le_mul_left (b i) h1).trans (by simp)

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
  by_cases hjk : j = k
  · subst hjk
    have hle : a j ≤ ∑ i : Fin n, a i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    omega
  · have hle : a j + a k ≤ ∑ i : Fin n, a i :=
      Finset.add_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hjk
    simp only [Function.update_of_ne hjk, hjk, ne_eq, not_false_eq_true, ↓reduceIte]
    omega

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
  let ak : Fin n → ℕ := Function.update a k (a k - 1)
  obtain ⟨r, hrT⟩ := Finset.ne_empty_iff_nonempty.mp hTne
  have har0 : a r = 0 := (Finset.mem_filter.mp (hTsub hrT)).right
  have hrk : r ≠ k := fun h => by
    subst h
    omega
  have hd1 : (dysonPoly ℤ ak).degreeOf r ≤ (∑ i : Fin n, a i) - 1 := by
    rw [← sum_update_pred a hk1]
    exact degreeOf_dysonPoly_of_zero ak (by simp [ak, hrk, har0])
  have hd2 : (∏ i ∈ S.erase k, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).degreeOf r = 0 :=
    degreeOf_prod_eq_zero r _ _ fun i hi => MvPolynomial.degreeOf_X_of_ne <| fun h => by
      subst h
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).right).right
      omega
  have hd_sign : ((-1 : MvPolynomial (Fin n) ℤ) ^ T.card).degreeOf r = 0 := by
    rw [← map_one MvPolynomial.C, ← map_neg, ← map_pow, MvPolynomial.degreeOf_C]
  have hd3 : (∏ j ∈ Z \ T, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ)).degreeOf r = 0 :=
    degreeOf_prod_eq_zero r _ _ fun j hj =>
      MvPolynomial.degreeOf_X_of_ne (fun h => (Finset.mem_sdiff.mp hj).right (h ▸ hrT))
  have hd4 : (∏ _j ∈ T, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ)).degreeOf r = 0 :=
    degreeOf_prod_eq_zero r _ _ fun _ _ => MvPolynomial.degreeOf_X_of_ne hrk
  have hdeg_r :
      (dysonPoly ℤ ak * (∏ i ∈ S.erase k, MvPolynomial.X i) *
        (((-1) ^ T.card * ∏ j ∈ Z \ T, MvPolynomial.X j) * ∏ _j ∈ T, MvPolynomial.X k)).degreeOf r <
        dysonTargetExp a r := by
    have hleft := MvPolynomial.degreeOf_mul_le r
      (dysonPoly ℤ ak) (∏ i ∈ S.erase k, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))
    have hsign := MvPolynomial.degreeOf_mul_le r
      ((-1 : MvPolynomial (Fin n) ℤ) ^ T.card) (∏ j ∈ Z \ T, MvPolynomial.X j)
    have hright := (MvPolynomial.degreeOf_mul_le r
      ((-1 : MvPolynomial (Fin n) ℤ) ^ T.card * ∏ j ∈ Z \ T, MvPolynomial.X j)
      (∏ _j ∈ T, MvPolynomial.X k)).trans (Nat.add_le_add_right hsign _)
    have htot := (MvPolynomial.degreeOf_mul_le r _ _).trans (Nat.add_le_add hleft hright)
    rw [dysonTargetExp_apply, har0, Nat.sub_zero]
    omega
  by_contra hne
  exact Nat.not_lt.mpr
    (MvPolynomial.le_degreeOf_of_mem_support r (MvPolynomial.mem_support_iff.mpr hne)) hdeg_r

/-- I. J. Good's (1970) exact polynomial recurrence for Dyson's constant-term coefficient
[Good1970]. -/
theorem good_dyson_recurrence {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    (dysonPoly ℤ a).coeff (dysonTargetExp a) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        (dysonPoly ℤ (Function.update a k (a k - 1))).coeff
          (dysonTargetExp (Function.update a k (a k - 1))) := by
  rw [good_dyson_poly_identity a hpos, MvPolynomial.coeff_sum]
  let Z : Finset (Fin n) := Finset.univ.filter fun j => a j = 0
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).right
  rw [Finset.prod_sub (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) ℤ))
      (fun _ => MvPolynomial.X k) Z,
    Finset.mul_sum, MvPolynomial.coeff_sum,
    Finset.sum_eq_single ∅
      (fun T hT hTne =>
        good_dyson_proper_subset_coeff_zero a hpos hk1 (Finset.mem_powerset.mp hT) hTne)
      (fun h => absurd (Finset.empty_mem_powerset Z) h),
    Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty, Finset.prod_empty, mul_one,
    mul_assoc]
  obtain ⟨hunion, hdisj⟩ := erase_eq_pos_erase_union_zero a hk1
  rw [← Finset.prod_union hdisj, ← hunion, MvPolynomial.prod_X_eq_monomial,
    dysonTargetExp_eq_update_add a hk1, MvPolynomial.coeff_mul_monomial, mul_one]

private theorem multinomial_pascal_univ {n : ℕ} (a : Fin n → ℕ) (hpos : 1 ≤ ∑ i : Fin n, a i) :
    Nat.multinomial Finset.univ a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
        Nat.multinomial Finset.univ (Function.update a k (a k - 1)) := by
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := Finset.univ) fun i _ => Nat.factorial_pos (a i)) ?_
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ a k),
      (∏ i : Fin n, (a i).factorial) *
          Nat.multinomial Finset.univ (Function.update a k (a k - 1)) =
        a k * ((∑ i : Fin n, a i) - 1).factorial := fun k hk => by
    have hk1 : 1 ≤ a k := (Finset.mem_filter.mp hk).right
    have hprod_eq : ∏ i : Fin n, (a i).factorial =
        a k * ∏ i : Fin n, (Function.update a k (a k - 1) i).factorial := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        Finset.prod_apply_update_of_mem (Finset.mem_univ k) (fun _ (m : ℕ) => m.factorial)
          a (a k - 1),
        ← mul_assoc, Nat.mul_factorial_pred (by omega : a k ≠ 0)]
    rw [hprod_eq, mul_assoc, Nat.multinomial_spec, sum_update_pred a hk1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    Finset.sum_filter_of_ne (fun _ _ h => Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)),
    Nat.mul_factorial_pred (by omega : ∑ i : Fin n, a i ≠ 0)]

/-- F. J. Dyson's (1962) constant-term theorem over `ℤ` ([Dyson1962], [Gunson1962], [Wilson1962],
[Good1970]): for every `n : ℕ` and `a : Fin n → ℕ`,
`[∏_j X_j^{N - a_j}] dysonPoly ℤ a = + N! / ∏_i a_i!`. -/
theorem dyson_constant_term_int {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, (a i).factorial) ∣ (∑ i : Fin n, a i).factorial ∧
    (dysonPoly ℤ a).coeff (dysonTargetExp a) =
      (((∑ i : Fin n, a i).factorial / ∏ i : Fin n, (a i).factorial : ℕ) : ℤ) ∧
    (dysonPoly ℤ a).coeff (dysonTargetExp a) = (Nat.multinomial Finset.univ a : ℤ) := by
  have hmain : ∀ N : ℕ, ∀ b : Fin n → ℕ, ∑ i : Fin n, b i = N →
      (dysonPoly ℤ b).coeff (dysonTargetExp b) = (Nat.multinomial Finset.univ b : ℤ) := by
    intro N
    induction N with
    | zero =>
      intro b hb
      have hb0 : ∀ i : Fin n, b i = 0 := fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hb.le)
      have hpoly : dysonPoly ℤ b = 1 := by
        simp [dysonPoly, hb0]
      have hexp : dysonTargetExp b = 0 := by
        ext j
        simp [hb, hb0 j]
      have hmult : Nat.multinomial Finset.univ b = 1 := by
        simp [Nat.multinomial, hb0]
      simp [hpoly, hexp, hmult]
    | succ N ih =>
      intro b hb
      have hpos : 1 ≤ ∑ i : Fin n, b i := by omega
      rw [good_dyson_recurrence b hpos, multinomial_pascal_univ b hpos, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ih _ ?_
      rw [sum_update_pred b (Finset.mem_filter.mp hk).right, hb, Nat.add_sub_cancel]
  have heq := hmain (∑ i : Fin n, a i) a rfl
  exact ⟨Nat.prod_factorial_dvd_factorial_sum Finset.univ a, heq, heq⟩

private theorem dysonPoly_swap (R : Type u) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    dysonPoly R a =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j) ^ a j :=
  Finset.prod_comm' fun i j => by simp [ne_comm]

private theorem dysonPoly_neg_flip (R : Type u) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) ^ a i) =
      MvPolynomial.C ((-1 : R) ^ ((n - 1) * ∑ i : Fin n, a i)) * dysonPoly R a := by
  have hfac : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) R) ^ a i =
        MvPolynomial.C ((-1 : R) ^ a i) *
          (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R) ^ a i := fun i j _ => by
    rw [← neg_sub (MvPolynomial.X j) (MvPolynomial.X i), neg_eq_neg_one_mul, mul_pow,
      map_pow, map_neg, map_one]
  trans ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.C ((-1 : R) ^ a i) *
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) R) ^ a i)
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hfac i j hj
  · simp_rw [Finset.prod_mul_distrib]
    change (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, MvPolynomial.C ((-1 : R) ^ a i)) *
      dysonPoly R a = _
    congr 1
    simp_rw [← map_prod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (a _), Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum]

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
      (dyson_constant_term_int a).right.left]
    simp only [eq_intCast, Int.cast_natCast]
  refine ⟨dysonPoly_swap R a, hcoeff, ?_⟩
  rw [dysonPoly_neg_flip R a, MvPolynomial.coeff_C_mul, hcoeff]

private theorem degree_dysonTargetExp {n : ℕ} (a : Fin n → ℕ) :
    (dysonTargetExp a).degree = (n - 1) * ∑ i : Fin n, a i := by
  rw [Finsupp.degree_eq_sum]
  cases n with
  | zero => simp
  | succ m =>
    have htsub :
        ∑ j : Fin (m + 1), ((∑ i : Fin (m + 1), a i) - a j) =
          (∑ _j : Fin (m + 1), ∑ i : Fin (m + 1), a i) - ∑ j : Fin (m + 1), a j :=
      Finset.sum_tsub_distrib _ fun j _ =>
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp [dysonTargetExp_apply, htsub, Nat.succ_mul]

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
  let F : Fin n → Fin n → MvPolynomial (Fin n) R := fun i j =>
    ∏ c ∈ B i j, (MvPolynomial.X j - MvPolynomial.X i - MvPolynomial.C c)
  let G : Fin n → Fin n → MvPolynomial (Fin n) R := fun i j =>
    (MvPolynomial.X j - MvPolynomial.X i) ^ a i
  let P : MvPolynomial (Fin n) R := ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, F i j
  have hF_deg : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, (F i j).totalDegree ≤ a i :=
    fun i j hj => by
      dsimp only [F]
      total_degree [hB i j (Finset.ne_of_mem_erase hj).symm]
  have hinner_deg : ∀ i : Fin n, (∏ j ∈ Finset.univ.erase i, F i j).totalDegree ≤ (n - 1) * a i :=
    fun i => by total_degree [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hcoeff_eq : P.coeff (dysonTargetExp a) = (dysonPoly R a).coeff (dysonTargetExp a) :=
    Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq Finset.univ
      (fun i => ∏ j ∈ Finset.univ.erase i, F i j) (fun i => ∏ j ∈ Finset.univ.erase i, G i j)
      (fun i => (n - 1) * a i) (fun i _ => hinner_deg i)
      (fun i _ q hq => Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq
        (Finset.univ.erase i) (F i) (G i) (fun _ => a i) (fun j hj => hF_deg i j hj)
        (fun j hj m hm => by
          dsimp only [F, G]
          have hcard := hB i j (Finset.ne_of_mem_erase hj).symm
          rw [← hcard, ← Finset.prod_const]
          exact Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq (B i j)
            (fun c => MvPolynomial.X j - MvPolynomial.X i - MvPolynomial.C c)
            (fun _ => MvPolynomial.X j - MvPolynomial.X i) (fun _ => 1)
            (fun _ _ => by total_degree)
            (fun c _ k hk =>
              Cslib.ForMathlib.MvPolynomial.coeff_eq_of_totalDegree_sub_lt (by simp) hk)
            m (by simpa [hcard] using hm))
        q (by simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using hq))
      (dysonTargetExp a) (by rw [← Finset.mul_sum, degree_dysonTargetExp])
  have hcoeff : P.coeff (dysonTargetExp a) ≠ 0 := by
    rw [hcoeff_eq, (dyson_constant_term_commRing R a).right.left]
    exact hne
  have hdeg_le : P.totalDegree ≤ (n - 1) * ∑ i : Fin n, a i :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun i _ => hinner_deg i).trans_eq (Finset.mul_sum _ _ _).symm
  have hdeg_eq : P.totalDegree = (dysonTargetExp a).degree :=
    le_antisymm (hdeg_le.trans_eq (degree_dysonTargetExp a).symm)
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff))
  obtain ⟨x, hxS, hxeval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    P (dysonTargetExp a) hcoeff hdeg_eq S hS
  refine ⟨x, hxS, fun i j hij c hc hxeq => hxeval ?_⟩
  simp only [P, F, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  refine Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      (Finset.prod_eq_zero hc (sub_eq_zero.mpr hxeq)))

end Cslib.Combinatorics.CombinatorialNullstellensatz
