/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Ring.GeomSum

/-!
# Truncated Polynomial Jet Algebra and Origin-Regular Inversion

This module builds the canonical degree-`≤ D` truncated polynomial jet layer over
`MvPolynomial.truncateTotalDegree` (from
`CslibFrontier/Foundations/Data/MvPolynomial/TruncateTotalDegree.lean`):

* Truncated multiplication (`mulTrunc`) and powering (`powTrunc`) forming a commutative,
  associative, unital degree-`≤ D` jet algebra with base-change and variable-renaming equivariance.
* Vanishing constant term (`HasZeroConst`) with nilpotency (`powTrunc_eq_zero_of_hasZeroConst`) and
  origin-regularity (`IsOriginRegular`).
* Computable geometric-series truncated inversion (`invTrunc`) satisfying the exact jet inverse laws
  `mulTrunc_invTrunc_self`, `invTrunc_mulTrunc_self`, `eq_invTrunc_of_mulTrunc_eq_one`,
  `invTrunc_mulTrunc`, and `invTrunc_invTrunc`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open scoped BigOperators
open MvPolynomial

section JetAlgebra

variable {σ τ K L : Type*}

/-- Truncating by total degree is additive. -/
theorem truncateTotalDegree_add [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    truncateTotalDegree D (p + q) = truncateTotalDegree D p + truncateTotalDegree D q := by
  simpa only [truncateTotalDegreeₗ_apply] using map_add (truncateTotalDegreeₗ D) p q

@[local simp] private theorem truncateTotalDegree_sub [CommRing K] (D : ℕ)
    (p q : MvPolynomial σ K) :
    truncateTotalDegree D (p - q) = truncateTotalDegree D p - truncateTotalDegree D q := by
  simpa only [truncateTotalDegreeₗ_apply] using map_sub (truncateTotalDegreeₗ D) p q

@[local simp] private theorem truncateTotalDegree_neg [CommRing K] (D : ℕ)
    (p : MvPolynomial σ K) :
    truncateTotalDegree D (-p) = -truncateTotalDegree D p := by
  simpa only [truncateTotalDegreeₗ_apply] using map_neg (truncateTotalDegreeₗ D) p

/-- Truncating by total degree fixes every constant polynomial `C c`. -/
theorem truncateTotalDegree_C [CommSemiring K] (D : ℕ) (c : K) :
    truncateTotalDegree D (C c : MvPolynomial σ K) = C c :=
  truncateTotalDegree_eq_self ((totalDegree_C c).trans_le (Nat.zero_le D))

/-- Truncating by total degree preserves the constant term. -/
@[simp] theorem constantCoeff_truncateTotalDegree [CommSemiring K] (D : ℕ)
    (p : MvPolynomial σ K) :
    constantCoeff (truncateTotalDegree D p) = constantCoeff p := by
  simp only [constantCoeff_eq, coeff_truncateTotalDegree, map_zero, Nat.zero_le, ↓reduceIte]

/-- Nested total-degree truncations collapse to the smaller degree bound. -/
theorem truncateTotalDegree_truncateTotalDegree_of_le [CommSemiring K] {D₁ D₂ : ℕ}
    (h : D₁ ≤ D₂) (p : MvPolynomial σ K) :
    truncateTotalDegree D₁ (truncateTotalDegree D₂ p) = truncateTotalDegree D₁ p := by
  ext m
  simp only [coeff_truncateTotalDegree]
  split_ifs <;> first | rfl | omega

private theorem truncateTotalDegree_monomial [CommSemiring K] (D : ℕ) (m : σ →₀ ℕ) (a : K) :
    truncateTotalDegree D (monomial m a) = if m.degree ≤ D then monomial m a else 0 := by
  classical
  ext n
  rw [coeff_truncateTotalDegree]
  split_ifs with hn hm hm
  · rfl
  · rw [coeff_monomial, ite_eq_right fun (h : n = m) => hm (h ▸ hn),
      AddMonoidAlgebra.coeff_zero, zero_apply]
  · rw [coeff_monomial, ite_eq_right fun (h : n = m) => hn (h ▸ hm)]
  · rw [AddMonoidAlgebra.coeff_zero, zero_apply]

/-- For `1 ≤ D`, total-degree truncation fixes every variable `X x`. -/
theorem truncateTotalDegree_X_of_pos [CommSemiring K] {D : ℕ} (hD : 1 ≤ D) (x : σ) :
    truncateTotalDegree D (X x : MvPolynomial σ K) = X x := by
  rw [X, truncateTotalDegree_monomial, ite_eq_left (by simpa using hD)]

/-- At degree `0`, every variable truncates to `0`. -/
@[simp] theorem truncateTotalDegree_X_zero [CommSemiring K] (x : σ) :
    truncateTotalDegree 0 (X x : MvPolynomial σ K) = 0 := by
  simp [X, truncateTotalDegree_monomial]

/-- Variable renaming commutes with total-degree truncation for arbitrary maps `f : σ → τ`. -/
theorem rename_truncateTotalDegree [CommSemiring K] (f : σ → τ) (D : ℕ) (p : MvPolynomial σ K) :
    rename f (truncateTotalDegree D p) = truncateTotalDegree D (rename f p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have hdeg : (Finsupp.mapDomain f m).degree = m.degree :=
      Finsupp.sum_mapDomain_index_addMonoidHom (fun _ => AddMonoidHom.id ℕ)
    rw [truncateTotalDegree_monomial, rename_monomial, truncateTotalDegree_monomial, hdeg]
    split_ifs <;> simp only [map_zero, rename_monomial]
  | add p q ihp ihq =>
    rw [truncateTotalDegree_add, map_add, ihp, ihq, map_add, truncateTotalDegree_add]

/-- Degree-`≤ D` truncated product of two multivariate polynomials. -/
noncomputable def mulTrunc [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) : MvPolynomial σ K :=
  truncateTotalDegree D (p * q)

/-- Degree-`≤ D` truncated `n`-th power of a multivariate polynomial. -/
noncomputable def powTrunc [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    MvPolynomial σ K :=
  truncateTotalDegree D (p ^ n)

/-- Defining equation of `mulTrunc`. -/
theorem mulTrunc_def [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    mulTrunc D p q = truncateTotalDegree D (p * q) := by rfl

/-- Defining equation of `powTrunc`. -/
theorem powTrunc_def [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    powTrunc D p n = truncateTotalDegree D (p ^ n) := by rfl

/-- `mulTrunc D p q` has total degree at most `D`. -/
theorem totalDegree_mulTrunc_le [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    (mulTrunc D p q).totalDegree ≤ D := by
  exact totalDegree_truncateTotalDegree_le D (p * q)

/-- `powTrunc D p n` has total degree at most `D`. -/
theorem totalDegree_powTrunc_le [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    (powTrunc D p n).totalDegree ≤ D := by
  exact totalDegree_truncateTotalDegree_le D (p ^ n)

/-- Truncating `mulTrunc D p q` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_mulTrunc [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    truncateTotalDegree D (mulTrunc D p q) = mulTrunc D p q := by
  exact truncateTotalDegree_idem D (p * q)

/-- Truncating `powTrunc D p n` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_powTrunc [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K)
    (n : ℕ) :
    truncateTotalDegree D (powTrunc D p n) = powTrunc D p n := by
  exact truncateTotalDegree_idem D (p ^ n)

/-- The constant term of `mulTrunc D p q` is the product of constant terms. -/
@[simp] theorem constantCoeff_mulTrunc [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    constantCoeff (mulTrunc D p q) = constantCoeff p * constantCoeff q := by
  rw [mulTrunc_def, constantCoeff_truncateTotalDegree, map_mul]

/-- The constant term of `powTrunc D p n` is the `n`-th power of the constant term. -/
@[simp] theorem constantCoeff_powTrunc [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    constantCoeff (powTrunc D p n) = constantCoeff p ^ n := by
  rw [powTrunc_def, constantCoeff_truncateTotalDegree, map_pow]

/-- Left truncation invariance of `mulTrunc`. -/
@[simp] theorem mulTrunc_truncateTotalDegree_left [CommSemiring K] (D : ℕ)
    (p q : MvPolynomial σ K) :
    mulTrunc D (truncateTotalDegree D p) q = mulTrunc D p q := by
  classical
  ext m
  simp only [mulTrunc_def, coeff_truncateTotalDegree]
  split_ifs with hm
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdeg : x.1.degree + x.2.degree = m.degree := by
      rw [← Finset.mem_antidiagonal.mp hx, map_add]
    rw [coeff_truncateTotalDegree, ite_eq_left (by omega : x.1.degree ≤ D)]
  · rfl

/-- Commutativity of `mulTrunc`. -/
theorem mulTrunc_comm [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    mulTrunc D p q = mulTrunc D q p := by
  rw [mulTrunc_def, mulTrunc_def, mul_comm]

/-- Right truncation invariance of `mulTrunc`. -/
@[simp] theorem mulTrunc_truncateTotalDegree_right [CommSemiring K] (D : ℕ)
    (p q : MvPolynomial σ K) :
    mulTrunc D p (truncateTotalDegree D q) = mulTrunc D p q := by
  rw [mulTrunc_comm, mulTrunc_truncateTotalDegree_left, mulTrunc_comm]

/-- Two-sided truncation invariance of `mulTrunc`. -/
theorem mulTrunc_truncateTotalDegree [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    mulTrunc D (truncateTotalDegree D p) (truncateTotalDegree D q) = mulTrunc D p q := by
  rw [mulTrunc_truncateTotalDegree_left, mulTrunc_truncateTotalDegree_right]

/-- Associativity of `mulTrunc`. -/
theorem mulTrunc_assoc [CommSemiring K] (D : ℕ) (p q r : MvPolynomial σ K) :
    mulTrunc D (mulTrunc D p q) r = mulTrunc D p (mulTrunc D q r) := by
  rw [mulTrunc_def D p q, mulTrunc_truncateTotalDegree_left, mulTrunc_def D q r,
    mulTrunc_truncateTotalDegree_right, mulTrunc_def, mulTrunc_def, mul_assoc]

/-- Left identity of `mulTrunc`. -/
@[simp] theorem mulTrunc_one_left [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D 1 p = truncateTotalDegree D p := by rw [mulTrunc_def, one_mul]

/-- Right identity of `mulTrunc`. -/
@[simp] theorem mulTrunc_one_right [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D p 1 = truncateTotalDegree D p := by rw [mulTrunc_def, mul_one]

/-- Left zero absorption of `mulTrunc`. -/
@[simp] theorem mulTrunc_zero_left [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D 0 p = 0 := by rw [mulTrunc_def, zero_mul, truncateTotalDegree_zero]

/-- Right zero absorption of `mulTrunc`. -/
@[simp] theorem mulTrunc_zero_right [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D p 0 = 0 := by rw [mulTrunc_def, mul_zero, truncateTotalDegree_zero]

/-- Left distributivity of `mulTrunc` over addition. -/
theorem mulTrunc_add_left [CommSemiring K] (D : ℕ) (p q r : MvPolynomial σ K) :
    mulTrunc D (p + q) r = mulTrunc D p r + mulTrunc D q r := by
  rw [mulTrunc_def, mulTrunc_def, mulTrunc_def, add_mul, truncateTotalDegree_add]

/-- Right distributivity of `mulTrunc` over addition. -/
theorem mulTrunc_add_right [CommSemiring K] (D : ℕ) (p q r : MvPolynomial σ K) :
    mulTrunc D p (q + r) = mulTrunc D p q + mulTrunc D p r := by
  rw [mulTrunc_comm, mulTrunc_add_left, mulTrunc_comm D q, mulTrunc_comm D r]

/-- Left scalar linearity of `mulTrunc`. -/
theorem mulTrunc_smul_left [CommSemiring K] (D : ℕ) (c : K) (p q : MvPolynomial σ K) :
    mulTrunc D (c • p) q = c • mulTrunc D p q := by
  rw [mulTrunc_def, mulTrunc_def, smul_mul_assoc, truncateTotalDegree_smul]

/-- Right scalar linearity of `mulTrunc`. -/
theorem mulTrunc_smul_right [CommSemiring K] (D : ℕ) (c : K) (p q : MvPolynomial σ K) :
    mulTrunc D p (c • q) = c • mulTrunc D p q := by
  rw [mulTrunc_comm, mulTrunc_smul_left, mulTrunc_comm]

/-- Left finite-sum distributivity of `mulTrunc`. -/
theorem mulTrunc_sum_left [CommSemiring K] {ι : Type*} (D : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) (q : MvPolynomial σ K) :
    mulTrunc D (∑ i ∈ s, f i) q = ∑ i ∈ s, mulTrunc D (f i) q := by
  simp only [mulTrunc_def, Finset.sum_mul, truncateTotalDegree_sum]

/-- Right finite-sum distributivity of `mulTrunc`. -/
theorem mulTrunc_sum_right [CommSemiring K] {ι : Type*} (D : ℕ) (s : Finset ι)
    (p : MvPolynomial σ K) (f : ι → MvPolynomial σ K) :
    mulTrunc D p (∑ i ∈ s, f i) = ∑ i ∈ s, mulTrunc D p (f i) := by
  simp only [mulTrunc_def, Finset.mul_sum, truncateTotalDegree_sum]

/-- Monotonicity of `mulTrunc` under lowering the truncation degree. -/
theorem truncateTotalDegree_mulTrunc_of_le [CommSemiring K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p q : MvPolynomial σ K) :
    truncateTotalDegree D₁ (mulTrunc D₂ p q) = mulTrunc D₁ p q := by
  exact truncateTotalDegree_truncateTotalDegree_of_le h (p * q)

/-- Base-change equivariance of `mulTrunc`. -/
theorem map_mulTrunc [CommSemiring K] [CommSemiring L] (φ : K →+* L) (D : ℕ)
    (p q : MvPolynomial σ K) :
    map φ (mulTrunc D p q) = mulTrunc D (map φ p) (map φ q) := by
  rw [mulTrunc_def, mulTrunc_def, map_truncateTotalDegree, map_mul]

/-- Variable-renaming equivariance of `mulTrunc`. -/
theorem rename_mulTrunc [CommSemiring K] (f : σ → τ) (D : ℕ) (p q : MvPolynomial σ K) :
    rename f (mulTrunc D p q) = mulTrunc D (rename f p) (rename f q) := by
  rw [mulTrunc_def, mulTrunc_def, rename_truncateTotalDegree, map_mul]

/-- Zero power under `powTrunc`. -/
@[simp] theorem powTrunc_zero [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    powTrunc D p 0 = 1 := by rw [powTrunc_def, pow_zero, truncateTotalDegree_one]

/-- First power under `powTrunc`. -/
@[simp] theorem powTrunc_one [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    powTrunc D p 1 = truncateTotalDegree D p := by rw [powTrunc_def, pow_one]

/-- Successor recurrence for `powTrunc`. -/
theorem powTrunc_succ [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    powTrunc D p (n + 1) = mulTrunc D (powTrunc D p n) p := by
  rw [powTrunc_def, pow_succ, ← mulTrunc_def, ← mulTrunc_truncateTotalDegree_left, ← powTrunc_def]

/-- Additive exponent law for `powTrunc`. -/
theorem powTrunc_add [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (m n : ℕ) :
    powTrunc D p (m + n) = mulTrunc D (powTrunc D p m) (powTrunc D p n) := by
  rw [powTrunc_def, pow_add, ← mulTrunc_def, ← mulTrunc_truncateTotalDegree,
    ← powTrunc_def, ← powTrunc_def]

/-- `powTrunc` depends only on the degree-`≤ D` truncation of its base. -/
@[simp] theorem powTrunc_truncateTotalDegree [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K)
    (n : ℕ) :
    powTrunc D (truncateTotalDegree D p) n = powTrunc D p n := by
  induction n with
  | zero => simp
  | succ n ih => rw [powTrunc_succ, ih, mulTrunc_truncateTotalDegree_right, ← powTrunc_succ]

/-- Monotonicity of `powTrunc` under lowering the truncation degree. -/
theorem truncateTotalDegree_powTrunc_of_le [CommSemiring K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p : MvPolynomial σ K) (n : ℕ) :
    truncateTotalDegree D₁ (powTrunc D₂ p n) = powTrunc D₁ p n := by
  exact truncateTotalDegree_truncateTotalDegree_of_le h (p ^ n)

/-- Base-change equivariance of `powTrunc`. -/
theorem map_powTrunc [CommSemiring K] [CommSemiring L] (φ : K →+* L) (D : ℕ)
    (p : MvPolynomial σ K) (n : ℕ) :
    map φ (powTrunc D p n) = powTrunc D (map φ p) n := by
  rw [powTrunc_def, powTrunc_def, map_truncateTotalDegree, map_pow]

/-- Variable-renaming equivariance of `powTrunc`. -/
theorem rename_powTrunc [CommSemiring K] (f : σ → τ) (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    rename f (powTrunc D p n) = powTrunc D (rename f p) n := by
  rw [powTrunc_def, powTrunc_def, rename_truncateTotalDegree, map_pow]

/-- Truncating a list product of polynomials depends only on the truncated factors. -/
theorem truncateTotalDegree_list_prod [CommSemiring K] (D : ℕ) (ps : List (MvPolynomial σ K)) :
    truncateTotalDegree D ps.prod =
      truncateTotalDegree D (ps.map (truncateTotalDegree D)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mulTrunc_def, ← mulTrunc_truncateTotalDegree, ih, mulTrunc_truncateTotalDegree_right,
      mulTrunc_def]

/-! ### Vanishing Constant Term and Origin-Regularity -/

/-- A multivariate polynomial has vanishing constant term when `constantCoeff q = 0`. -/
def HasZeroConst [CommSemiring K] (q : MvPolynomial σ K) : Prop :=
  constantCoeff q = 0

/-- Characterization of `HasZeroConst`. -/
theorem hasZeroConst_iff [CommSemiring K] (q : MvPolynomial σ K) :
    HasZeroConst q ↔ constantCoeff q = 0 := by rfl

/-- Zero has vanishing constant term. -/
@[simp] theorem hasZeroConst_zero [CommSemiring K] : HasZeroConst (0 : MvPolynomial σ K) := by
  exact map_zero constantCoeff

/-- Every variable has vanishing constant term. -/
@[simp] theorem hasZeroConst_X [CommSemiring K] (x : σ) :
    HasZeroConst (X x : MvPolynomial σ K) := by
  exact MvPolynomial.constantCoeff_X K x

/-- Truncation preserves `HasZeroConst`. -/
@[simp] theorem hasZeroConst_truncateTotalDegree_iff [CommSemiring K] (D : ℕ)
    (q : MvPolynomial σ K) :
    HasZeroConst (truncateTotalDegree D q) ↔ HasZeroConst q := by
  simp only [hasZeroConst_iff, constantCoeff_truncateTotalDegree]

/-- Addition preserves `HasZeroConst`. -/
theorem HasZeroConst.add [CommSemiring K] {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) : HasZeroConst (p + q) := by
  rw [hasZeroConst_iff, map_add, (hasZeroConst_iff p).mp hp, (hasZeroConst_iff q).mp hq, add_zero]

/-- Negation preserves `HasZeroConst`. -/
theorem HasZeroConst.neg [CommRing K] {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    HasZeroConst (-q) := by
  rw [hasZeroConst_iff, map_neg, (hasZeroConst_iff q).mp hq, neg_zero]

/-- Subtraction preserves `HasZeroConst`. -/
theorem HasZeroConst.sub [CommRing K] {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) : HasZeroConst (p - q) := by
  rw [hasZeroConst_iff, map_sub, (hasZeroConst_iff p).mp hp, (hasZeroConst_iff q).mp hq, sub_zero]

/-- Scalar multiplication preserves `HasZeroConst`. -/
theorem HasZeroConst.smul [CommSemiring K] (c : K) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    HasZeroConst (c • q) := by
  rw [hasZeroConst_iff, smul_eq_C_mul, map_mul, constantCoeff_C, (hasZeroConst_iff q).mp hq,
    mul_zero]

/-- `mulTrunc` preserves `HasZeroConst` from the left factor. -/
theorem HasZeroConst.mulTrunc_left [CommSemiring K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) : HasZeroConst (mulTrunc D p q) := by
  rw [hasZeroConst_iff, constantCoeff_mulTrunc, (hasZeroConst_iff p).mp hp, zero_mul]

/-- `mulTrunc` preserves `HasZeroConst` from the right factor. -/
theorem HasZeroConst.mulTrunc_right [CommSemiring K] (D : ℕ) {p q : MvPolynomial σ K}
    (hq : HasZeroConst q) : HasZeroConst (mulTrunc D p q) := by
  rw [hasZeroConst_iff, constantCoeff_mulTrunc, (hasZeroConst_iff q).mp hq, mul_zero]

/-- Ring homomorphisms preserve `HasZeroConst`. -/
theorem HasZeroConst.map [CommSemiring K] [CommSemiring L] (φ : K →+* L) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) : HasZeroConst (map φ q) := by
  rw [hasZeroConst_iff, constantCoeff_map, (hasZeroConst_iff q).mp hq, map_zero]

/-- Variable renaming preserves `HasZeroConst`. -/
@[simp] theorem hasZeroConst_rename_iff [CommSemiring K] (f : σ → τ) (q : MvPolynomial σ K) :
    HasZeroConst (rename f q) ↔ HasZeroConst q := by
  simp only [hasZeroConst_iff, constantCoeff_rename]

/-- Every monomial of total degree `< k` vanishes in `q ^ k` when `constantCoeff q = 0`. -/
theorem coeff_pow_eq_zero_of_hasZeroConst [CommSemiring K] {q : MvPolynomial σ K}
    (hq : HasZeroConst q) {k : ℕ} :
    ∀ {m : σ →₀ ℕ}, m.degree < k → (q ^ k).coeff m = 0 := by
  classical
  induction k with
  | zero => exact fun hm => (Nat.not_lt_zero _ hm).elim
  | succ k ih =>
    intro m hm
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hdeg : x.1.degree + x.2.degree = m.degree := by
      rw [← Finset.mem_antidiagonal.mp hx, map_add]
    by_cases h1 : x.1.degree < k
    · rw [ih h1, zero_mul]
    · have h2 : x.2.degree = 0 := by omega
      rw [(Finsupp.degree_eq_zero_iff x.2).mp h2, ← constantCoeff_eq, (hasZeroConst_iff q).mp hq,
        mul_zero]

/-- Nilpotency in the degree-`≤ D` jet ring: `powTrunc D q k = 0` whenever `HasZeroConst q` and
`D < k`. -/
theorem powTrunc_eq_zero_of_hasZeroConst [CommSemiring K] {q : MvPolynomial σ K}
    (hq : HasZeroConst q) {D k : ℕ} (hk : D < k) :
    powTrunc D q k = 0 := by
  ext m
  rw [powTrunc_def, coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hm
  · exact coeff_pow_eq_zero_of_hasZeroConst hq (hm.trans_lt hk)
  · rfl

/-- A multivariate polynomial is origin-regular when its constant term is a unit in `K`. -/
def IsOriginRegular [CommSemiring K] (p : MvPolynomial σ K) : Prop :=
  IsUnit (constantCoeff p)

/-- Characterization of `IsOriginRegular`. -/
theorem isOriginRegular_iff [CommSemiring K] (p : MvPolynomial σ K) :
    IsOriginRegular p ↔ IsUnit (constantCoeff p) := by rfl

/-- Over a field `K`, a polynomial is origin-regular iff its constant term is nonzero. -/
theorem isOriginRegular_iff_ne_zero [Field K] (p : MvPolynomial σ K) :
    IsOriginRegular p ↔ constantCoeff p ≠ 0 := by rw [isOriginRegular_iff, isUnit_iff_ne_zero]

/-- `1` is origin-regular. -/
@[simp] theorem isOriginRegular_one [CommSemiring K] :
    IsOriginRegular (1 : MvPolynomial σ K) := by
  rw [isOriginRegular_iff, map_one]
  exact isUnit_one

/-- Truncation preserves `IsOriginRegular`. -/
@[simp] theorem isOriginRegular_truncateTotalDegree_iff [CommSemiring K] (D : ℕ)
    (p : MvPolynomial σ K) :
    IsOriginRegular (truncateTotalDegree D p) ↔ IsOriginRegular p := by
  simp only [isOriginRegular_iff, constantCoeff_truncateTotalDegree]

/-- `mulTrunc` preserves origin-regularity. -/
theorem IsOriginRegular.mulTrunc [CommSemiring K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : IsOriginRegular p) (hq : IsOriginRegular q) :
    IsOriginRegular (mulTrunc D p q) := by
  rw [isOriginRegular_iff, constantCoeff_mulTrunc]
  exact ((isOriginRegular_iff p).mp hp).mul ((isOriginRegular_iff q).mp hq)

/-- Adding a vanishing-constant polynomial to `1` yields an origin-regular polynomial. -/
theorem isOriginRegular_one_add_of_hasZeroConst [CommSemiring K] {q : MvPolynomial σ K}
    (hq : HasZeroConst q) : IsOriginRegular (1 + q) := by
  rw [isOriginRegular_iff, map_add, map_one, (hasZeroConst_iff q).mp hq, add_zero]
  exact isUnit_one

/-- Variable renaming preserves `IsOriginRegular`. -/
@[simp] theorem isOriginRegular_rename_iff [CommSemiring K] (f : σ → τ) (p : MvPolynomial σ K) :
    IsOriginRegular (rename f p) ↔ IsOriginRegular p := by
  simp only [isOriginRegular_iff, constantCoeff_rename]

/-- Field homomorphisms reflect and preserve `IsOriginRegular`. -/
@[simp] theorem isOriginRegular_map_iff [Field K] [Field L] (φ : K →+* L)
    (p : MvPolynomial σ K) :
    IsOriginRegular (map φ p) ↔ IsOriginRegular p := by
  rw [isOriginRegular_iff_ne_zero, isOriginRegular_iff_ne_zero, constantCoeff_map,
    map_ne_zero_iff φ (RingHom.injective φ)]

/-- Field homomorphisms reflect and preserve `HasZeroConst`. -/
@[simp] theorem hasZeroConst_map_iff [Field K] [Field L] (φ : K →+* L)
    (q : MvPolynomial σ K) :
    HasZeroConst (map φ q) ↔ HasZeroConst q := by
  rw [hasZeroConst_iff, hasZeroConst_iff, constantCoeff_map,
    map_eq_zero_iff φ (RingHom.injective φ)]

/-! ### Computable Origin-Regular Truncated Inversion -/

/-- Truncated geometric-series inverse of `p` up to total degree `D`: writing `c = constantCoeff p`
and `r = -(c⁻¹ • (p - C c))`, computes `c⁻¹ • ∑_{k=0}^D powTrunc D r k`. -/
noncomputable def invTrunc [Field K] (D : ℕ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  let c := constantCoeff p
  let r := -(c⁻¹ • (p - C c))
  c⁻¹ • ∑ k ∈ Finset.range (D + 1), powTrunc D r k

/-- Defining equation of `invTrunc`. -/
theorem invTrunc_def [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    invTrunc D p =
      (constantCoeff p)⁻¹ •
        ∑ k ∈ Finset.range (D + 1),
          powTrunc D (-((constantCoeff p)⁻¹ • (p - C (constantCoeff p)))) k := by rfl

private theorem hasZeroConst_invTrunc_rem [Field K] (p : MvPolynomial σ K) :
    HasZeroConst (-((constantCoeff p)⁻¹ • (p - C (constantCoeff p)))) := by
  simp [hasZeroConst_iff, smul_eq_C_mul]

/-- `invTrunc D p` has total degree at most `D`. -/
theorem totalDegree_invTrunc_le [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    (invTrunc D p).totalDegree ≤ D := by
  total_degree [invTrunc_def, totalDegree_powTrunc_le]

/-- Truncating `invTrunc D p` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_invTrunc [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    truncateTotalDegree D (invTrunc D p) = invTrunc D p :=
  truncateTotalDegree_eq_self (totalDegree_invTrunc_le D p)

/-- `invTrunc D p` depends only on the degree-`≤ D` truncation of `p`. -/
@[simp] theorem invTrunc_truncateTotalDegree [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    invTrunc D (truncateTotalDegree D p) = invTrunc D p := by
  simp only [invTrunc_def, constantCoeff_truncateTotalDegree]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← powTrunc_truncateTotalDegree D (-((constantCoeff p)⁻¹ • (p - C (constantCoeff p)))) k]
  simp only [truncateTotalDegree_neg, truncateTotalDegree_smul, truncateTotalDegree_sub,
    truncateTotalDegree_C]

/-- Lowering the truncation degree commutes with `invTrunc` unconditionally. -/
theorem truncateTotalDegree_invTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p : MvPolynomial σ K) :
    truncateTotalDegree D₁ (invTrunc D₂ p) = invTrunc D₁ p := by
  rw [invTrunc_def, invTrunc_def, truncateTotalDegree_smul, truncateTotalDegree_sum]
  congr 1
  rw [Finset.sum_congr rfl fun k _ => truncateTotalDegree_powTrunc_of_le h _ k]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk => ?_
  exact powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_invTrunc_rem p)
    (Nat.lt_of_not_ge (by simpa using hk))

/-- Right truncated inverse law: `mulTrunc D p (invTrunc D p) = 1` for origin-regular `p`. -/
theorem mulTrunc_invTrunc_self [Field K] (D : ℕ) {p : MvPolynomial σ K}
    (hp : IsOriginRegular p) :
    mulTrunc D p (invTrunc D p) = 1 := by
  have hc : constantCoeff p ≠ 0 := (isOriginRegular_iff_ne_zero p).mp hp
  set c := constantCoeff p
  set r := -(c⁻¹ • (p - C c))
  have hp_eq : c⁻¹ • p = 1 - r := by
    simp only [r, sub_neg_eq_add, smul_sub, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one,
      add_sub_cancel]
  have hsum : ∑ k ∈ Finset.range (D + 1), powTrunc D r k =
      truncateTotalDegree D (∑ k ∈ Finset.range (D + 1), r ^ k) := by
    simp only [truncateTotalDegree_sum, powTrunc_def]
  rw [invTrunc_def, mulTrunc_smul_right, ← mulTrunc_smul_left, hp_eq, hsum,
    mulTrunc_truncateTotalDegree_right, mulTrunc_def, mul_comm, geom_sum_mul_neg,
    truncateTotalDegree_sub, truncateTotalDegree_one, ← powTrunc_def,
    powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_invTrunc_rem p) (Nat.lt_succ_self D), sub_zero]

/-- Left truncated inverse law: `mulTrunc D (invTrunc D p) p = 1` for origin-regular `p`. -/
theorem invTrunc_mulTrunc_self [Field K] (D : ℕ) {p : MvPolynomial σ K}
    (hp : IsOriginRegular p) :
    mulTrunc D (invTrunc D p) p = 1 := by rw [mulTrunc_comm, mulTrunc_invTrunc_self D hp]

/-- Constant term of `invTrunc D p` is `(constantCoeff p)⁻¹` (unconditionally, with `0⁻¹ = 0`). -/
@[simp] theorem constantCoeff_invTrunc [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    constantCoeff (invTrunc D p) = (constantCoeff p)⁻¹ := by
  by_cases hc : constantCoeff p = 0
  · rw [invTrunc_def, hc, inv_zero, zero_smul, map_zero]
  · have h1 := congrArg constantCoeff
      (mulTrunc_invTrunc_self D ((isOriginRegular_iff_ne_zero p).mpr hc))
    rw [constantCoeff_mulTrunc, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1

/-- `invTrunc D p` is origin-regular whenever `p` is. -/
theorem isOriginRegular_invTrunc [Field K] (D : ℕ) {p : MvPolynomial σ K}
    (hp : IsOriginRegular p) : IsOriginRegular (invTrunc D p) := by
  rw [isOriginRegular_iff_ne_zero, constantCoeff_invTrunc]
  exact inv_ne_zero ((isOriginRegular_iff_ne_zero p).mp hp)

/-- Uniqueness of degree-`≤ D` truncated inverses. -/
theorem eq_invTrunc_of_mulTrunc_eq_one [Field K] {D : ℕ} {p q : MvPolynomial σ K}
    (hp : IsOriginRegular p) (hq : q.totalDegree ≤ D) (h : mulTrunc D p q = 1) :
    q = invTrunc D p := by
  rw [← truncateTotalDegree_eq_self hq, ← mulTrunc_one_left D q, ← invTrunc_mulTrunc_self D hp,
    mulTrunc_assoc, h, mulTrunc_one_right, truncateTotalDegree_invTrunc]

/-- The truncated inverse of `1` is `1`. -/
@[simp] theorem invTrunc_one [Field K] (D : ℕ) :
    invTrunc D (1 : MvPolynomial σ K) = 1 :=
  (eq_invTrunc_of_mulTrunc_eq_one isOriginRegular_one (by simp) (by simp)).symm

/-- The truncated inverse of a nonzero constant `C c` is `C c⁻¹`. -/
theorem invTrunc_C [Field K] (D : ℕ) {c : K} (hc : c ≠ 0) :
    invTrunc D (C c : MvPolynomial σ K) = C c⁻¹ := by
  refine (eq_invTrunc_of_mulTrunc_eq_one ?_ ((totalDegree_C _).trans_le (Nat.zero_le D)) ?_).symm
  · rwa [isOriginRegular_iff_ne_zero, constantCoeff_C]
  · rw [mulTrunc_def, ← map_mul, mul_inv_cancel₀ hc, map_one, truncateTotalDegree_one]

/-- `invTrunc` is multiplicative on origin-regular polynomials. -/
theorem invTrunc_mulTrunc [Field K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : IsOriginRegular p) (hq : IsOriginRegular q) :
    invTrunc D (mulTrunc D p q) = mulTrunc D (invTrunc D p) (invTrunc D q) := by
  refine (eq_invTrunc_of_mulTrunc_eq_one (hp.mulTrunc D hq) (totalDegree_mulTrunc_le D _ _) ?_).symm
  rw [← mulTrunc_assoc, mulTrunc_comm D p q, mulTrunc_assoc D q, mulTrunc_invTrunc_self D hp,
    mulTrunc_one_right, mulTrunc_truncateTotalDegree_left, mulTrunc_invTrunc_self D hq]

/-- `invTrunc` is an involution on origin-regular degree-`≤ D` jets. -/
theorem invTrunc_invTrunc [Field K] (D : ℕ) {p : MvPolynomial σ K} (hp : IsOriginRegular p) :
    invTrunc D (invTrunc D p) = truncateTotalDegree D p :=
  (eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_invTrunc D hp)
    (totalDegree_truncateTotalDegree_le D p)
    (by rw [mulTrunc_truncateTotalDegree_right, invTrunc_mulTrunc_self D hp])).symm

/-- Base-change equivariance of `invTrunc`. -/
theorem map_invTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (p : MvPolynomial σ K) :
    map φ (invTrunc D p) = invTrunc D (map φ p) := by
  simp only [invTrunc_def, smul_eq_C_mul, map_mul, map_C, map_inv₀, constantCoeff_map, map_sum,
    map_powTrunc, map_neg, map_sub]

/-- Variable-renaming equivariance of `invTrunc`. -/
theorem rename_invTrunc [Field K] (f : σ → τ) (D : ℕ) (p : MvPolynomial σ K) :
    rename f (invTrunc D p) = invTrunc D (rename f p) := by
  simp only [invTrunc_def, smul_eq_C_mul, map_mul, rename_C, constantCoeff_rename, map_sum,
    rename_powTrunc, map_neg, map_sub]

end JetAlgebra

end Cslib.Circuits.Arithmetic
