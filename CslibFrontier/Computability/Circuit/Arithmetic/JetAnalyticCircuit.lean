/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Truncated Polynomial Jets, Origin-Regular Division, and Analytic Oracle Circuits

This module builds the canonical truncated-jet arithmetic layer over
`MvPolynomial.truncateTotalDegree` (from
`CslibFrontier/Foundations/Data/MvPolynomial/TruncateTotalDegree.lean`) and defines arithmetic
circuits with origin-regular division and analytic jet oracles
(`exp`, `log(1 + ·)`, `(1 + ·)^γ`):

1. **Truncated polynomial jet algebra**: `mulTrunc` and `powTrunc` define a commutative,
   associative, unital degree-`≤ D` jet multiplication on `MvPolynomial σ K`, together with
   vanishing-constant nilpotency (`HasZeroConst`, `powTrunc_eq_zero_of_hasZeroConst`) and
   origin-regular geometric-series inversion (`IsOriginRegular`, `invTrunc`,
   `mulTrunc_invTrunc_self`, `eq_invTrunc_of_mulTrunc_eq_one`, `invTrunc_mulTrunc`).
2. **Truncated analytic oracle jets**: `expTrunc`, `logOneAddTrunc`, and `powOneAddTrunc`
   (using generalized binomial coefficients `genBinom`), satisfying the formal jet identities
   `expTrunc_add`, `expTrunc_neg`, `invTrunc_expTrunc`, `powOneAddTrunc_add_exp`,
   `powOneAddTrunc_natCast`, `powOneAddTrunc_neg_one`, `expTrunc_logOneAddTrunc`,
   `logOneAddTrunc_expTrunc_sub_one`, and `logOneAddTrunc_mulTrunc` over characteristic-zero
   fields, together with base-change (`map_*`) and variable-renaming (`rename_*`) equivariance.
3. **Origin-regular division and analytic oracle circuits**: `JetAnalyticGate` and
   `JetAnalyticCircuit` model topologically ordered unlayered DAGs supporting constants,
   variables, affine sums, scaled products, origin-regular divisions, and analytic jet oracles.
   The origin well-formedness predicate `JetAnalyticCircuit.IsOriginWellFormed` is proved
   independent of the truncation degree (`JetAnalyticCircuit.isOriginWellFormed_iff_of_degree`),
   evaluation is consistent across truncation degrees (`JetAnalyticCircuit.evalJet_trunc_mono`),
   commutes with field homomorphisms (`JetAnalyticCircuit.evalJet_mapRing`) and variable
   renamings (`JetAnalyticCircuit.evalJet_renameVars`), and embeds every unbounded fan-in
   `SPCircuit K N` exactly (`JetAnalyticCircuit.ofSPCircuit`,
   `JetAnalyticCircuit.evalJet_ofSPCircuit`).

## Main definitions

* `Cslib.Circuits.Arithmetic.mulTrunc`, `Cslib.Circuits.Arithmetic.powTrunc`: degree-`≤ D`
  truncated multiplication and powering on `MvPolynomial σ K`.
* `Cslib.Circuits.Arithmetic.HasZeroConst`, `Cslib.Circuits.Arithmetic.IsOriginRegular`:
  vanishing and invertible constant-term predicates.
* `Cslib.Circuits.Arithmetic.invTrunc`: geometric-series truncated inverse of an origin-regular
  polynomial.
* `Cslib.Circuits.Arithmetic.genBinom`, `Cslib.Circuits.Arithmetic.expTrunc`,
  `Cslib.Circuits.Arithmetic.logOneAddTrunc`, `Cslib.Circuits.Arithmetic.powOneAddTrunc`:
  generalized binomial coefficients and degree-`≤ D` analytic oracle jets.
* `Cslib.Circuits.Arithmetic.JetAnalyticGate`, `Cslib.Circuits.Arithmetic.JetAnalyticCircuit`:
  origin-regular division and analytic oracle DAG circuits.
* `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.evalJet`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.IsOriginWellFormed`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.ofSPCircuit`: truncated jet semantics,
  origin well-formedness, and the `SPCircuit` embedding.

## Main results

* `Cslib.Circuits.Arithmetic.mulTrunc_invTrunc_self`,
  `Cslib.Circuits.Arithmetic.eq_invTrunc_of_mulTrunc_eq_one`,
  `Cslib.Circuits.Arithmetic.invTrunc_mulTrunc`: exact jet inverse laws for origin-regular
  polynomials.
* `Cslib.Circuits.Arithmetic.expTrunc_add`, `Cslib.Circuits.Arithmetic.invTrunc_expTrunc`,
  `Cslib.Circuits.Arithmetic.powOneAddTrunc_add_exp`,
  `Cslib.Circuits.Arithmetic.expTrunc_logOneAddTrunc`,
  `Cslib.Circuits.Arithmetic.logOneAddTrunc_mulTrunc`: formal analytic functional identities
  modulo total degree `> D`.
* `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.isOriginWellFormed_iff_of_degree`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.evalJet_trunc_mono`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.evalJet_mapRing`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.evalJet_renameVars`,
  `Cslib.Circuits.Arithmetic.JetAnalyticCircuit.evalJet_ofSPCircuit`: degree independence of
  well-formedness, truncation monotonicity, base-change and renaming equivariance, and exact
  `SPCircuit` simulation.
-/

public section

namespace Cslib.Circuits.Arithmetic

open scoped BigOperators
open MvPolynomial

universe u v w

/-! ## Section 1: Truncated Polynomial Jets and Origin-Regular Inversion -/

section JetAlgebra

variable {σ τ K L : Type*}

/-- Truncating by total degree preserves the constant term. -/
@[simp] theorem constantCoeff_truncateTotalDegree [CommSemiring K] (D : ℕ)
    (p : MvPolynomial σ K) :
    constantCoeff (truncateTotalDegree D p) = constantCoeff p := by
  rw [constantCoeff_eq, coeff_truncateTotalDegree]
  simp only [map_zero, Nat.zero_le, ↓reduceIte, constantCoeff_eq]

/-- Nested total-degree truncations collapse to the smaller degree bound. -/
theorem truncateTotalDegree_truncateTotalDegree_of_le [CommSemiring K] {D₁ D₂ : ℕ}
    (h : D₁ ≤ D₂) (p : MvPolynomial σ K) :
    truncateTotalDegree D₁ (truncateTotalDegree D₂ p) = truncateTotalDegree D₁ p := by
  ext m
  simp only [coeff_truncateTotalDegree]
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

/-- For `1 ≤ D`, total-degree truncation fixes every variable `X x`. -/
theorem truncateTotalDegree_X_of_pos [CommSemiring K] {D : ℕ} (hD : 1 ≤ D) (x : σ) :
    truncateTotalDegree D (X x : MvPolynomial σ K) = X x := by
  refine truncateTotalDegree_eq_self ?_
  rw [X]
  exact (totalDegree_monomial_le (Finsupp.single x 1) 1).trans
    (by simp only [Finsupp.sum_single_index, id_eq]; exact hD)

/-- At degree `0`, every variable truncates to `0`. -/
@[simp] theorem truncateTotalDegree_X_zero [CommSemiring K] (x : σ) :
    truncateTotalDegree 0 (X x : MvPolynomial σ K) = 0 := by
  classical
  ext m
  rw [coeff_truncateTotalDegree, coeff_X, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with h1 h2
  · subst h2
    simp only [Finsupp.degree_single, Nat.le_zero, one_ne_zero] at h1
  · rfl
  · rfl

private theorem truncateTotalDegree_monomial [CommSemiring K] (D : ℕ) (m : σ →₀ ℕ) (a : K) :
    truncateTotalDegree D (monomial m a) = if m.degree ≤ D then monomial m a else 0 := by
  classical
  ext n
  rw [coeff_truncateTotalDegree]
  by_cases hm : m.degree ≤ D
  · rw [ite_eq_left hm]
    by_cases hn : n.degree ≤ D
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, coeff_monomial, ite_eq_right (fun h : n = m => hn (h ▸ hm))]
  · rw [ite_eq_right hm, AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hn : n.degree ≤ D
    · rw [ite_eq_left hn, coeff_monomial, ite_eq_right (fun h : n = m => hm (h ▸ hn))]
    · rw [ite_eq_right hn]

/-- Variable renaming commutes with total-degree truncation for arbitrary maps `f : σ → τ`. -/
theorem rename_truncateTotalDegree [CommSemiring K] (f : σ → τ) (D : ℕ) (p : MvPolynomial σ K) :
    rename f (truncateTotalDegree D p) = truncateTotalDegree D (rename f p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have hdeg : (Finsupp.mapDomain f m).degree = m.degree := by
      simp only [Finsupp.degree]
      exact Finsupp.sum_mapDomain_index_addMonoidHom (fun _ => AddMonoidHom.id ℕ)
    rw [truncateTotalDegree_monomial, rename_monomial, truncateTotalDegree_monomial, hdeg]
    split_ifs <;> simp only [map_zero, rename_monomial]
  | add p q ihp ihq =>
    have hadd₁ : truncateTotalDegree D (p + q) =
        truncateTotalDegree D p + truncateTotalDegree D q := by
      simpa only [truncateTotalDegreeₗ_apply] using map_add (truncateTotalDegreeₗ D) p q
    have hadd₂ : truncateTotalDegree D (rename f p + rename f q) =
        truncateTotalDegree D (rename f p) + truncateTotalDegree D (rename f q) := by
      simpa only [truncateTotalDegreeₗ_apply] using
        map_add (truncateTotalDegreeₗ D) (rename f p) (rename f q)
    rw [hadd₁, map_add, ihp, ihq, map_add, hadd₂]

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
  rw [mulTrunc_def]
  exact totalDegree_truncateTotalDegree_le D (p * q)

/-- `powTrunc D p n` has total degree at most `D`. -/
theorem totalDegree_powTrunc_le [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) (n : ℕ) :
    (powTrunc D p n).totalDegree ≤ D := by
  rw [powTrunc_def]
  exact totalDegree_truncateTotalDegree_le D (p ^ n)

/-- Truncating `mulTrunc D p q` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_mulTrunc [CommSemiring K] (D : ℕ) (p q : MvPolynomial σ K) :
    truncateTotalDegree D (mulTrunc D p q) = mulTrunc D p q := by
  rw [mulTrunc_def]
  exact truncateTotalDegree_idem D (p * q)

/-- Truncating `powTrunc D p n` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_powTrunc [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K)
    (n : ℕ) :
    truncateTotalDegree D (powTrunc D p n) = powTrunc D p n := by
  rw [powTrunc_def]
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
  rw [mulTrunc_def, mulTrunc_def, coeff_truncateTotalDegree, coeff_truncateTotalDegree]
  by_cases hm : m.degree ≤ D
  · rw [ite_eq_left hm, ite_eq_left hm, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdeg : x.1.degree + x.2.degree = m.degree := by
      rw [← Finset.mem_antidiagonal.mp hx, map_add]
    rw [coeff_truncateTotalDegree, ite_eq_left (by omega : x.1.degree ≤ D)]
  · rw [ite_eq_right hm, ite_eq_right hm]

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
    mulTrunc D 1 p = truncateTotalDegree D p := by
  rw [mulTrunc_def, one_mul]

/-- Right identity of `mulTrunc`. -/
@[simp] theorem mulTrunc_one_right [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D p 1 = truncateTotalDegree D p := by
  rw [mulTrunc_def, mul_one]

/-- Left zero absorption of `mulTrunc`. -/
@[simp] theorem mulTrunc_zero_left [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D 0 p = 0 := by
  rw [mulTrunc_def, zero_mul, truncateTotalDegree_zero]

/-- Right zero absorption of `mulTrunc`. -/
@[simp] theorem mulTrunc_zero_right [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    mulTrunc D p 0 = 0 := by
  rw [mulTrunc_def, mul_zero, truncateTotalDegree_zero]

/-- Left distributivity of `mulTrunc` over addition. -/
theorem mulTrunc_add_left [CommSemiring K] (D : ℕ) (p q r : MvPolynomial σ K) :
    mulTrunc D (p + q) r = mulTrunc D p r + mulTrunc D q r := by
  rw [mulTrunc_def, mulTrunc_def, mulTrunc_def, add_mul]
  simpa only [truncateTotalDegreeₗ_apply] using
    map_add (truncateTotalDegreeₗ D) (p * r) (q * r)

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
  rw [mulTrunc_def, Finset.sum_mul, truncateTotalDegree_sum]
  exact Finset.sum_congr rfl fun _ _ => (mulTrunc_def D _ _).symm

/-- Right finite-sum distributivity of `mulTrunc`. -/
theorem mulTrunc_sum_right [CommSemiring K] {ι : Type*} (D : ℕ) (s : Finset ι)
    (p : MvPolynomial σ K) (f : ι → MvPolynomial σ K) :
    mulTrunc D p (∑ i ∈ s, f i) = ∑ i ∈ s, mulTrunc D p (f i) := by
  rw [mulTrunc_comm, mulTrunc_sum_left]
  exact Finset.sum_congr rfl fun _ _ => mulTrunc_comm D _ p

/-- Monotonicity of `mulTrunc` under lowering the truncation degree. -/
theorem truncateTotalDegree_mulTrunc_of_le [CommSemiring K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p q : MvPolynomial σ K) :
    truncateTotalDegree D₁ (mulTrunc D₂ p q) = mulTrunc D₁ p q := by
  rw [mulTrunc_def, mulTrunc_def]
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
    powTrunc D p 0 = 1 := by
  rw [powTrunc_def, pow_zero, truncateTotalDegree_one]

/-- First power under `powTrunc`. -/
@[simp] theorem powTrunc_one [CommSemiring K] (D : ℕ) (p : MvPolynomial σ K) :
    powTrunc D p 1 = truncateTotalDegree D p := by
  rw [powTrunc_def, pow_one]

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
  | zero => simp only [powTrunc_zero]
  | succ n ih =>
    rw [powTrunc_succ, ih, mulTrunc_truncateTotalDegree_right, ← powTrunc_succ]

/-- Monotonicity of `powTrunc` under lowering the truncation degree. -/
theorem truncateTotalDegree_powTrunc_of_le [CommSemiring K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p : MvPolynomial σ K) (n : ℕ) :
    truncateTotalDegree D₁ (powTrunc D₂ p n) = powTrunc D₁ p n := by
  rw [powTrunc_def, powTrunc_def]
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
  | nil => simp only [List.map_nil, List.prod_nil]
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
  rw [hasZeroConst_iff, map_zero]

/-- Every variable has vanishing constant term. -/
@[simp] theorem hasZeroConst_X [CommSemiring K] (x : σ) :
    HasZeroConst (X x : MvPolynomial σ K) := by
  rw [hasZeroConst_iff]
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
  | zero =>
    intro m hm
    exact (Nat.not_lt_zero _ hm).elim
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
    IsOriginRegular p ↔ constantCoeff p ≠ 0 := by
  rw [isOriginRegular_iff, isUnit_iff_ne_zero]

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

/-- `invTrunc D p` has total degree at most `D`. -/
theorem totalDegree_invTrunc_le [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    (invTrunc D p).totalDegree ≤ D := by
  rw [invTrunc_def]
  exact (totalDegree_smul_le _ _).trans
    (totalDegree_finsetSum_le fun k _ => totalDegree_powTrunc_le D _ k)

/-- Truncating `invTrunc D p` at `D` leaves it unchanged. -/
@[simp] theorem truncateTotalDegree_invTrunc [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    truncateTotalDegree D (invTrunc D p) = invTrunc D p :=
  truncateTotalDegree_eq_self (totalDegree_invTrunc_le D p)

/-- `invTrunc D p` depends only on the degree-`≤ D` truncation of `p`. -/
@[simp] theorem invTrunc_truncateTotalDegree [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    invTrunc D (truncateTotalDegree D p) = invTrunc D p := by
  rw [invTrunc_def, invTrunc_def, constantCoeff_truncateTotalDegree]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : truncateTotalDegree D (p - C (constantCoeff p)) =
      truncateTotalDegree D p - C (constantCoeff p) := by
    have h1 := map_sub (truncateTotalDegreeₗ (V := σ) (R := K) D) p (C (constantCoeff p))
    simpa only [truncateTotalDegreeₗ_apply,
      truncateTotalDegree_eq_self ((totalDegree_C _).trans_le (Nat.zero_le D))] using h1
  have hneg :
      truncateTotalDegree D (-((constantCoeff p)⁻¹ • (p - C (constantCoeff p)))) =
        -((constantCoeff p)⁻¹ • (truncateTotalDegree D p - C (constantCoeff p))) := by
    have h2 := map_neg (truncateTotalDegreeₗ (V := σ) (R := K) D)
      ((constantCoeff p)⁻¹ • (p - C (constantCoeff p)))
    simpa only [truncateTotalDegreeₗ_apply, truncateTotalDegree_smul, hsub] using h2
  rw [← hneg, powTrunc_truncateTotalDegree]

/-- Lowering the truncation degree commutes with `invTrunc` unconditionally. -/
theorem truncateTotalDegree_invTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (p : MvPolynomial σ K) :
    truncateTotalDegree D₁ (invTrunc D₂ p) = invTrunc D₁ p := by
  rw [invTrunc_def, invTrunc_def, truncateTotalDegree_smul, truncateTotalDegree_sum]
  set c := constantCoeff p
  set r := -(c⁻¹ • (p - C c))
  by_cases hc : c = 0
  · simp only [hc, inv_zero, zero_smul]
  · have hr : HasZeroConst r := by
      rw [hasZeroConst_iff, map_neg, smul_eq_C_mul, map_mul, constantCoeff_C, map_sub,
        constantCoeff_C, sub_self, mul_zero, neg_zero]
    congr 1
    rw [Finset.sum_congr rfl fun k _ => truncateTotalDegree_powTrunc_of_le h r k]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk => ?_
    exact powTrunc_eq_zero_of_hasZeroConst hr (Nat.lt_of_not_ge (by simpa using hk))

/-- Right truncated inverse law: `mulTrunc D p (invTrunc D p) = 1` for origin-regular `p`. -/
theorem mulTrunc_invTrunc_self [Field K] (D : ℕ) {p : MvPolynomial σ K}
    (hp : IsOriginRegular p) :
    mulTrunc D p (invTrunc D p) = 1 := by
  have hc : constantCoeff p ≠ 0 := (isOriginRegular_iff_ne_zero p).mp hp
  set c := constantCoeff p
  set r := -(c⁻¹ • (p - C c))
  have hr : HasZeroConst r := by
    rw [hasZeroConst_iff, map_neg, smul_eq_C_mul, map_mul, constantCoeff_C, map_sub,
      constantCoeff_C, sub_self, mul_zero, neg_zero]
  have hp_eq : c⁻¹ • p = 1 - r := by
    simp only [r, sub_neg_eq_add, smul_sub, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one]
    ring
  rw [invTrunc_def, mulTrunc_smul_right, ← mulTrunc_smul_left, hp_eq]
  have hsum : ∑ k ∈ Finset.range (D + 1), powTrunc D r k =
      truncateTotalDegree D (∑ k ∈ Finset.range (D + 1), r ^ k) := by
    rw [truncateTotalDegree_sum]
    exact Finset.sum_congr rfl fun _ _ => powTrunc_def D r _
  rw [hsum, mulTrunc_truncateTotalDegree_right, mulTrunc_def, mul_comm, geom_sum_mul_neg]
  have hsub := map_sub (truncateTotalDegreeₗ (V := σ) (R := K) D) (1 : MvPolynomial σ K)
    (r ^ (D + 1))
  rw [truncateTotalDegreeₗ_apply, truncateTotalDegreeₗ_apply, truncateTotalDegreeₗ_apply,
    truncateTotalDegree_one, ← powTrunc_def,
    powTrunc_eq_zero_of_hasZeroConst hr (Nat.lt_succ_self D), sub_zero] at hsub
  exact hsub

/-- Left truncated inverse law: `mulTrunc D (invTrunc D p) p = 1` for origin-regular `p`. -/
theorem invTrunc_mulTrunc_self [Field K] (D : ℕ) {p : MvPolynomial σ K}
    (hp : IsOriginRegular p) :
    mulTrunc D (invTrunc D p) p = 1 := by
  rw [mulTrunc_comm, mulTrunc_invTrunc_self D hp]

/-- Constant term of `invTrunc D p` is `(constantCoeff p)⁻¹` (unconditionally, with `0⁻¹ = 0`). -/
@[simp] theorem constantCoeff_invTrunc [Field K] (D : ℕ) (p : MvPolynomial σ K) :
    constantCoeff (invTrunc D p) = (constantCoeff p)⁻¹ := by
  by_cases hc : constantCoeff p = 0
  · rw [invTrunc_def, hc, inv_zero, zero_smul, map_zero]
  · have hp : IsOriginRegular p := (isOriginRegular_iff_ne_zero p).mpr hc
    have h1 := congrArg constantCoeff (mulTrunc_invTrunc_self D hp)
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
  calc
    q = truncateTotalDegree D q := (truncateTotalDegree_eq_self hq).symm
    _ = mulTrunc D 1 q := (mulTrunc_one_left D q).symm
    _ = mulTrunc D (mulTrunc D (invTrunc D p) p) q := by rw [invTrunc_mulTrunc_self D hp]
    _ = mulTrunc D (invTrunc D p) (mulTrunc D p q) := mulTrunc_assoc D _ _ _
    _ = mulTrunc D (invTrunc D p) 1 := by rw [h]
    _ = invTrunc D p := by rw [mulTrunc_one_right, truncateTotalDegree_invTrunc]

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
  calc
    mulTrunc D (mulTrunc D p q) (mulTrunc D (invTrunc D p) (invTrunc D q))
      = mulTrunc D (mulTrunc D (mulTrunc D p q) (invTrunc D p)) (invTrunc D q) :=
          (mulTrunc_assoc D _ _ _).symm
    _ = mulTrunc D (mulTrunc D (mulTrunc D p (invTrunc D p)) q) (invTrunc D q) := by
          rw [mulTrunc_comm D p q, mulTrunc_assoc D q p (invTrunc D p), mulTrunc_comm D q]
    _ = mulTrunc D (truncateTotalDegree D q) (invTrunc D q) := by
          rw [mulTrunc_invTrunc_self D hp, mulTrunc_one_left]
    _ = 1 := by rw [mulTrunc_truncateTotalDegree_left, mulTrunc_invTrunc_self D hq]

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

/-! ## Section 2: Truncated Analytic Oracle Jets (`exp`, `log(1 + ·)`, `(1 + ·)^γ`) -/

section AnalyticJets

variable {σ τ K L : Type*}

/-- Generalized binomial coefficient `γ * (γ - 1) * ⋯ * (γ - k + 1) / k!`. -/
def genBinom [Field K] (γ : K) (k : ℕ) : K :=
  (k.factorial : K)⁻¹ * ∏ j ∈ Finset.range k, (γ - (j : K))

/-- Defining equation of `genBinom`. -/
theorem genBinom_def [Field K] (γ : K) (k : ℕ) :
    genBinom γ k = (k.factorial : K)⁻¹ * ∏ j ∈ Finset.range k, (γ - (j : K)) := by rfl

/-- `genBinom γ 0 = 1`. -/
@[simp] theorem genBinom_zero [Field K] (γ : K) : genBinom γ 0 = 1 := by
  simp only [genBinom_def, Nat.factorial_zero, Nat.cast_one, inv_one, Finset.range_zero,
    Finset.prod_empty, mul_one]

/-- `genBinom γ 1 = γ`. -/
@[simp] theorem genBinom_one [Field K] (γ : K) : genBinom γ 1 = γ := by
  simp only [genBinom_def, Nat.factorial_one, Nat.cast_one, inv_one, Finset.range_one,
    Finset.prod_singleton, Nat.cast_zero, sub_zero, one_mul]

/-- `genBinom 0 (k + 1) = 0`. -/
@[simp] theorem genBinom_zero_succ [Field K] (k : ℕ) : genBinom (0 : K) (k + 1) = 0 := by
  rw [genBinom_def, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k))]
  · rw [mul_zero]
  · simp only [Nat.cast_zero, sub_zero]

/-- `genBinom` commutes with field homomorphisms. -/
theorem map_genBinom [Field K] [Field L] (φ : K →+* L) (γ : K) (k : ℕ) :
    φ (genBinom γ k) = genBinom (φ γ) k := by
  simp only [genBinom_def, map_mul, map_inv₀, map_natCast, map_prod, map_sub]

/-- Over characteristic zero, `genBinom (n : K) k = Nat.choose n k`. -/
theorem genBinom_natCast [Field K] [CharZero K] (n k : ℕ) :
    genBinom (n : K) k = (Nat.choose n k : K) := by
  rw [genBinom_def, ← _root_.descPochhammer_eval_eq_prod_range, mul_comm, ← div_eq_mul_inv,
    ← Nat.cast_choose_eq_descPochhammer_div]

/-- Over characteristic zero, `genBinom (-1) k = (-1)^k`. -/
theorem genBinom_neg_one [Field K] [CharZero K] (k : ℕ) :
    genBinom (-1 : K) k = (-1 : K) ^ k := by
  rw [genBinom_def]
  have hprod : ∏ j ∈ Finset.range k, ((-1 : K) - (j : K)) = (-1 : K) ^ k * (k.factorial : K) := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      ring
  rw [hprod, ← mul_assoc, mul_comm ((k.factorial : K)⁻¹), mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), mul_one]

/-- Over a characteristic-zero field, `genBinom` coincides with Mathlib's `Ring.choose`. -/
private theorem genBinom_eq_ringChoose [Field K] [CharZero K] (γ : K) (k : ℕ) :
    genBinom γ k = Ring.choose γ k := by
  rw [Ring.choose_eq_smul, smul_eq_mul, genBinom_def]
  congr 1
  rw [← _root_.descPochhammer_eval_eq_prod_range, ← descPochhammer_map (algebraMap ℤ K),
    Polynomial.eval_map, ← Polynomial.eval₂_smulOneHom_eq_smeval ℤ]
  congr 1
  exact Subsingleton.elim _ _

/-- Chu–Vandermonde identity for `genBinom` over characteristic-zero fields. -/
theorem genBinom_add [Field K] [CharZero K] (α β : K) (k : ℕ) :
    genBinom (α + β) k = ∑ ij ∈ Finset.antidiagonal k, genBinom α ij.1 * genBinom β ij.2 := by
  simp only [genBinom_eq_ringChoose]
  exact Ring.add_choose_eq k (Commute.all α β)

/-- Degree-`≤ D` truncated exponential jet `∑_{k=0}^D (k!)⁻¹ • powTrunc D q k`. -/
noncomputable def expTrunc [Field K] (D : ℕ) (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), (k.factorial : K)⁻¹ • powTrunc D q k

/-- Degree-`≤ D` truncated logarithm jet `log(1 + q)` up to degree `D`. -/
noncomputable def logOneAddTrunc [Field K] (D : ℕ) (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.Icc 1 D, ((-1 : K) ^ (k + 1) * (k : K)⁻¹) • powTrunc D q k

/-- Degree-`≤ D` truncated analytic power jet `(1 + q)^γ` up to degree `D`. -/
noncomputable def powOneAddTrunc [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), genBinom γ k • powTrunc D q k

/-- Defining equation of `expTrunc`. -/
theorem expTrunc_def [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    expTrunc D q = ∑ k ∈ Finset.range (D + 1), (k.factorial : K)⁻¹ • powTrunc D q k := by rfl

/-- Defining equation of `logOneAddTrunc`. -/
theorem logOneAddTrunc_def [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    logOneAddTrunc D q =
      ∑ k ∈ Finset.Icc 1 D, ((-1 : K) ^ (k + 1) * (k : K)⁻¹) • powTrunc D q k := by rfl

/-- Defining equation of `powOneAddTrunc`. -/
theorem powOneAddTrunc_def [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    powOneAddTrunc D γ q = ∑ k ∈ Finset.range (D + 1), genBinom γ k • powTrunc D q k := by rfl

/-- `expTrunc D q` has total degree at most `D`. -/
theorem totalDegree_expTrunc_le [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    (expTrunc D q).totalDegree ≤ D := by
  rw [expTrunc_def]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_smul_le _ _).trans (totalDegree_powTrunc_le D q k)

/-- `logOneAddTrunc D q` has total degree at most `D`. -/
theorem totalDegree_logOneAddTrunc_le [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    (logOneAddTrunc D q).totalDegree ≤ D := by
  rw [logOneAddTrunc_def]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_smul_le _ _).trans (totalDegree_powTrunc_le D q k)

/-- `powOneAddTrunc D γ q` has total degree at most `D`. -/
theorem totalDegree_powOneAddTrunc_le [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    (powOneAddTrunc D γ q).totalDegree ≤ D := by
  rw [powOneAddTrunc_def]
  exact totalDegree_finsetSum_le fun k _ =>
    (totalDegree_smul_le _ _).trans (totalDegree_powTrunc_le D q k)

/-- `expTrunc D q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem expTrunc_truncateTotalDegree [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    expTrunc D (truncateTotalDegree D q) = expTrunc D q := by
  simp only [expTrunc_def, powTrunc_truncateTotalDegree]

/-- `logOneAddTrunc D q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem logOneAddTrunc_truncateTotalDegree [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    logOneAddTrunc D (truncateTotalDegree D q) = logOneAddTrunc D q := by
  simp only [logOneAddTrunc_def, powTrunc_truncateTotalDegree]

/-- `powOneAddTrunc D γ q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem powOneAddTrunc_truncateTotalDegree [Field K] (D : ℕ) (γ : K)
    (q : MvPolynomial σ K) :
    powOneAddTrunc D γ (truncateTotalDegree D q) = powOneAddTrunc D γ q := by
  simp only [powOneAddTrunc_def, powTrunc_truncateTotalDegree]

/-- Constant term of a truncated power-series sum evaluated at a vanishing-constant polynomial. -/
private theorem constantCoeff_sum_powTrunc [CommSemiring K] (D : ℕ) (a : ℕ → K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    constantCoeff (∑ k ∈ Finset.range (D + 1), a k • powTrunc D q k) = a 0 := by
  rw [map_sum, Finset.sum_eq_single 0]
  · rw [powTrunc_zero, smul_eq_C_mul, map_mul, constantCoeff_C, map_one, mul_one]
  · intro k _ hk
    rw [smul_eq_C_mul, map_mul, constantCoeff_powTrunc, (hasZeroConst_iff q).mp hq,
      zero_pow hk, mul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim

/-- For `HasZeroConst q`, `constantCoeff (expTrunc D q) = 1`. -/
theorem constantCoeff_expTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    constantCoeff (expTrunc D q) = 1 := by
  rw [expTrunc_def]
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one] using
    constantCoeff_sum_powTrunc D (fun k => (k.factorial : K)⁻¹) hq

/-- For `HasZeroConst q`, `expTrunc D q` is origin-regular. -/
theorem isOriginRegular_expTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    IsOriginRegular (expTrunc D q) := by
  rw [isOriginRegular_iff, constantCoeff_expTrunc D hq]
  exact isUnit_one

/-- For `HasZeroConst q`, `logOneAddTrunc D q` has vanishing constant term. -/
theorem hasZeroConst_logOneAddTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    HasZeroConst (logOneAddTrunc D q) := by
  rw [hasZeroConst_iff, logOneAddTrunc_def, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  rw [smul_eq_C_mul, map_mul, constantCoeff_powTrunc, (hasZeroConst_iff q).mp hq,
    zero_pow hk0, mul_zero]

/-- For `HasZeroConst q`, `constantCoeff (powOneAddTrunc D γ q) = 1`. -/
theorem constantCoeff_powOneAddTrunc [Field K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    constantCoeff (powOneAddTrunc D γ q) = 1 := by
  rw [powOneAddTrunc_def]
  simpa only [genBinom_zero] using constantCoeff_sum_powTrunc D (genBinom γ) hq

/-- For `HasZeroConst q`, `powOneAddTrunc D γ q` is origin-regular. -/
theorem isOriginRegular_powOneAddTrunc [Field K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    IsOriginRegular (powOneAddTrunc D γ q) := by
  rw [isOriginRegular_iff, constantCoeff_powOneAddTrunc D γ hq]
  exact isUnit_one

private theorem truncateTotalDegree_sum_powTrunc_of_le [CommSemiring K] {D₁ D₂ : ℕ}
    (h : D₁ ≤ D₂) (a : ℕ → K) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (∑ k ∈ Finset.range (D₂ + 1), a k • powTrunc D₂ q k) =
      ∑ k ∈ Finset.range (D₁ + 1), a k • powTrunc D₁ q k := by
  rw [truncateTotalDegree_sum]
  rw [Finset.sum_congr rfl fun k _ => by
    rw [truncateTotalDegree_smul, truncateTotalDegree_powTrunc_of_le h]]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk => ?_
  rw [powTrunc_eq_zero_of_hasZeroConst hq (Nat.lt_of_not_ge (by simpa using hk)), smul_zero]

/-- Lowering the truncation degree commutes with `expTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_expTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (expTrunc D₂ q) = expTrunc D₁ q :=
  truncateTotalDegree_sum_powTrunc_of_le h (fun k => (k.factorial : K)⁻¹) hq

/-- Lowering the truncation degree commutes with `logOneAddTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_logOneAddTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (logOneAddTrunc D₂ q) = logOneAddTrunc D₁ q := by
  rw [logOneAddTrunc_def, logOneAddTrunc_def, truncateTotalDegree_sum]
  rw [Finset.sum_congr rfl fun k _ => by
    rw [truncateTotalDegree_smul, truncateTotalDegree_powTrunc_of_le h]]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun k hk2 hk1 => ?_
  have hlt : D₁ < k := by
    have h1 := (Finset.mem_Icc.mp hk2).1
    simp only [Finset.mem_Icc, h1, true_and, not_le] at hk1
    exact hk1
  rw [powTrunc_eq_zero_of_hasZeroConst hq hlt, smul_zero]

/-- Lowering the truncation degree commutes with `powOneAddTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_powOneAddTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (γ : K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (powOneAddTrunc D₂ γ q) = powOneAddTrunc D₁ γ q :=
  truncateTotalDegree_sum_powTrunc_of_le h (genBinom γ) hq

/-- Base-change equivariance of `expTrunc`. -/
theorem map_expTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (q : MvPolynomial σ K) :
    map φ (expTrunc D q) = expTrunc D (map φ q) := by
  rw [expTrunc_def, expTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_inv₀, map_natCast, map_powTrunc]

/-- Base-change equivariance of `logOneAddTrunc`. -/
theorem map_logOneAddTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (q : MvPolynomial σ K) :
    map φ (logOneAddTrunc D q) = logOneAddTrunc D (map φ q) := by
  rw [logOneAddTrunc_def, logOneAddTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_mul, map_pow, map_neg, map_one,
    map_inv₀, map_natCast, map_powTrunc]

/-- Base-change equivariance of `powOneAddTrunc`. -/
theorem map_powOneAddTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (γ : K)
    (q : MvPolynomial σ K) :
    map φ (powOneAddTrunc D γ q) = powOneAddTrunc D (φ γ) (map φ q) := by
  rw [powOneAddTrunc_def, powOneAddTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_genBinom, map_powTrunc]

/-- Variable-renaming equivariance of `expTrunc`. -/
theorem rename_expTrunc [Field K] (f : σ → τ) (D : ℕ) (q : MvPolynomial σ K) :
    rename f (expTrunc D q) = expTrunc D (rename f q) := by
  rw [expTrunc_def, expTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-- Variable-renaming equivariance of `logOneAddTrunc`. -/
theorem rename_logOneAddTrunc [Field K] (f : σ → τ) (D : ℕ) (q : MvPolynomial σ K) :
    rename f (logOneAddTrunc D q) = logOneAddTrunc D (rename f q) := by
  rw [logOneAddTrunc_def, logOneAddTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-- Variable-renaming equivariance of `powOneAddTrunc`. -/
theorem rename_powOneAddTrunc [Field K] (f : σ → τ) (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    rename f (powOneAddTrunc D γ q) = powOneAddTrunc D γ (rename f q) := by
  rw [powOneAddTrunc_def, powOneAddTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-! ### Formal Analytic Jet Identities -/

/-- `expTrunc D 0 = 1`. -/
@[simp] theorem expTrunc_zero [Field K] (D : ℕ) :
    expTrunc D (0 : MvPolynomial σ K) = 1 := by
  rw [expTrunc_def, Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, powTrunc_zero, one_smul]
  · intro k _ hk
    rw [powTrunc_def, zero_pow hk, truncateTotalDegree_zero, smul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim

/-- `logOneAddTrunc D 0 = 0`. -/
@[simp] theorem logOneAddTrunc_zero [Field K] (D : ℕ) :
    logOneAddTrunc D (0 : MvPolynomial σ K) = 0 := by
  rw [logOneAddTrunc_def]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  rw [powTrunc_def, zero_pow hk0, truncateTotalDegree_zero, smul_zero]

/-- `powOneAddTrunc D 0 q = 1`. -/
@[simp] theorem powOneAddTrunc_zero_exp [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    powOneAddTrunc D 0 q = 1 := by
  rw [powOneAddTrunc_def, Finset.sum_eq_single 0]
  · simp only [genBinom_zero, powTrunc_zero, one_smul]
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [genBinom_zero_succ, zero_smul]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim

/-- `powOneAddTrunc D 1 q = 1 + truncateTotalDegree D q` (for `1 ≤ D`). -/
theorem powOneAddTrunc_one_exp [Field K] {D : ℕ} (hD : 1 ≤ D) (q : MvPolynomial σ K) :
    powOneAddTrunc D 1 q = 1 + truncateTotalDegree D q := by
  rw [powOneAddTrunc_def]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (D + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), genBinom_zero, powTrunc_zero,
      genBinom_one, powTrunc_one, one_smul]
  · intro k _ hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    have hzero : ∏ j ∈ Finset.range k, ((1 : K) - (j : K)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k)) (by simp)
    rw [genBinom_def, hzero, mul_zero, zero_smul]

private theorem sum_range_sq_filter_eq_biUnion (D : ℕ) :
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun x : ℕ × ℕ => x.1 + x.2 ≤ D) =
      (Finset.range (D + 1)).biUnion Finset.antidiagonal := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_antidiagonal]
  exact ⟨fun ⟨_, hij⟩ => ⟨i + j, by omega, rfl⟩,
    fun ⟨k, hk, hijk⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩

private theorem pairwiseDisjoint_antidiagonal (D : ℕ) :
    (Finset.range (D + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
  intro k₁ _ k₂ _ hne
  change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((Finset.mem_antidiagonal.mp hx₁).symm.trans (Finset.mem_antidiagonal.mp hx₂))

/-- Cauchy-product truncation for finite power-series sums on vanishing-constant inputs. -/
private theorem mulTrunc_sum_powTrunc [CommRing K] (D : ℕ) (a b : ℕ → K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    mulTrunc D (∑ i ∈ Finset.range (D + 1), a i • powTrunc D q i)
      (∑ j ∈ Finset.range (D + 1), b j • powTrunc D q j) =
      ∑ k ∈ Finset.range (D + 1),
        (∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2) • powTrunc D q k := by
  classical
  rw [mulTrunc_sum_left]
  simp_rw [mulTrunc_sum_right, mulTrunc_smul_left, mulTrunc_smul_right, smul_smul, ← powTrunc_add]
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 ≤ D) fun x _ hne =>
    by_contra fun hgt => hne (by
      rw [powTrunc_eq_zero_of_hasZeroConst hq (Nat.lt_of_not_ge hgt), smul_zero])]
  rw [sum_range_sq_filter_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_antidiagonal D)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal.mp hij]

private theorem mulTrunc_powTrunc_eq_zero_of_hasZeroConst [CommSemiring K] {D a b : ℕ}
    {p q : MvPolynomial σ K} (hp : HasZeroConst p) (hq : HasZeroConst q) (hab : D < a + b) :
    mulTrunc D (powTrunc D p a) (powTrunc D q b) = 0 := by
  classical
  ext m
  rw [powTrunc_def, powTrunc_def, mulTrunc_truncateTotalDegree, mulTrunc_def,
    coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hm
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hdeg : y.1.degree + y.2.degree = m.degree := by
      rw [← Finset.mem_antidiagonal.mp hy, map_add]
    by_cases h1 : y.1.degree < a
    · rw [coeff_pow_eq_zero_of_hasZeroConst hp h1, zero_mul]
    · rw [coeff_pow_eq_zero_of_hasZeroConst hq (by omega), mul_zero]
  · rfl

/-- Multiplicative addition law for `expTrunc` on vanishing-constant polynomials. -/
theorem expTrunc_add [Field K] [CharZero K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) :
    expTrunc D (p + q) = mulTrunc D (expTrunc D p) (expTrunc D q) := by
  classical
  rw [expTrunc_def, expTrunc_def, expTrunc_def, mulTrunc_sum_left]
  simp_rw [mulTrunc_sum_right, mulTrunc_smul_left, mulTrunc_smul_right, smul_smul]
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 ≤ D) fun x _ hne =>
    by_contra fun hgt => hne (by
      rw [mulTrunc_powTrunc_eq_zero_of_hasZeroConst hp hq (Nat.lt_of_not_ge hgt), smul_zero])]
  rw [sum_range_sq_filter_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_antidiagonal D)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [powTrunc_def, add_pow, truncateTotalDegree_sum, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
  rw [powTrunc_def, powTrunc_def, mulTrunc_truncateTotalDegree, mulTrunc_def,
    mul_comm (p ^ i * q ^ (k - i)), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
    truncateTotalDegree_smul, smul_smul]
  congr 1
  have hcast : (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) =
      (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hne1 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hne2 : ((k - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
  rw [← hcast]

/-- Multiplicative inverse law for `expTrunc` on vanishing-constant polynomials. -/
theorem expTrunc_neg [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    mulTrunc D (expTrunc D q) (expTrunc D (-q)) = 1 := by
  rw [← expTrunc_add D hq hq.neg, add_neg_cancel, expTrunc_zero]

/-- The truncated inverse of `expTrunc D q` is `expTrunc D (-q)`. -/
theorem invTrunc_expTrunc [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    invTrunc D (expTrunc D q) = expTrunc D (-q) :=
  (eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_expTrunc D hq)
    (totalDegree_expTrunc_le D (-q)) (expTrunc_neg D hq)).symm

/-- Additive exponent law for `powOneAddTrunc` on vanishing-constant polynomials. -/
theorem powOneAddTrunc_add_exp [Field K] [CharZero K] (D : ℕ) (α β : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (α + β) q = mulTrunc D (powOneAddTrunc D α q) (powOneAddTrunc D β q) := by
  rw [powOneAddTrunc_def, powOneAddTrunc_def, powOneAddTrunc_def,
    mulTrunc_sum_powTrunc D (genBinom α) (genBinom β) hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [genBinom_add]

/-- Natural-number exponents in `powOneAddTrunc` coincide with `powTrunc D (1 + q) n`. -/
theorem powOneAddTrunc_natCast [Field K] [CharZero K] (D n : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (n : K) q = powTrunc D (1 + q) n := by
  rw [powOneAddTrunc_def, powTrunc_def, add_comm (1 : MvPolynomial σ K) q, add_pow,
    truncateTotalDegree_sum]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          truncateTotalDegree D (q ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : MvPolynomial σ K)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) • powTrunc D q k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
      truncateTotalDegree_smul, powTrunc_def]
  rw [hsum]
  by_cases hDn : D ≤ n
  · refine (Finset.sum_congr rfl fun k _ => by rw [genBinom_natCast]).trans ?_
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hDn)) fun k _ hk => ?_
    rw [powTrunc_eq_zero_of_hasZeroConst hq (Nat.lt_of_not_ge (by simpa using hk)), smul_zero]
  · refine (Finset.sum_congr rfl fun k _ => by rw [genBinom_natCast]).trans ?_
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_ge hDn)))
      fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa using hk)), Nat.cast_zero, zero_smul]

/-- Exponent `-1` in `powOneAddTrunc` coincides with `invTrunc D (1 + q)`. -/
theorem powOneAddTrunc_neg_one [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (-1 : K) q = invTrunc D (1 + q) := by
  refine eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_one_add_of_hasZeroConst hq)
    (totalDegree_powOneAddTrunc_le D (-1) q) ?_
  have h1 : powOneAddTrunc D (1 : K) q = truncateTotalDegree D (1 + q) := by
    simpa only [Nat.cast_one, powTrunc_one] using powOneAddTrunc_natCast D 1 hq
  rw [← mulTrunc_truncateTotalDegree_left, ← h1, ← powOneAddTrunc_add_exp D 1 (-1) hq,
    add_neg_cancel, powOneAddTrunc_zero_exp]

/-- The truncated inverse of `powOneAddTrunc D γ q` is `powOneAddTrunc D (-γ) q`. -/
theorem invTrunc_powOneAddTrunc [Field K] [CharZero K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    invTrunc D (powOneAddTrunc D γ q) = powOneAddTrunc D (-γ) q := by
  refine (eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_powOneAddTrunc D γ hq)
    (totalDegree_powOneAddTrunc_le D (-γ) q) ?_).symm
  rw [← powOneAddTrunc_add_exp D γ (-γ) hq, add_neg_cancel, powOneAddTrunc_zero_exp]

/-! ### Formal Power Series Substitution Bridge (`expTrunc` and `logOneAddTrunc` as Inverses) -/

private noncomputable def seriesEvalTrunc [CommRing K] (D : ℕ) (f : PowerSeries K)
    (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), PowerSeries.coeff k f • powTrunc D q k

private theorem seriesEvalTrunc_one [CommRing K] (D : ℕ) (q : MvPolynomial σ K) :
    seriesEvalTrunc D (1 : PowerSeries K) q = 1 := by
  rw [seriesEvalTrunc, Finset.sum_eq_single 0]
  · simp only [PowerSeries.coeff_one, ↓reduceIte, powTrunc_zero, one_smul]
  · intro k _ hk
    simp only [PowerSeries.coeff_one, hk, ↓reduceIte, zero_smul]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim

private theorem seriesEvalTrunc_mul [CommRing K] (D : ℕ) (f g : PowerSeries K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    mulTrunc D (seriesEvalTrunc D f q) (seriesEvalTrunc D g q) =
      seriesEvalTrunc D (f * g) q := by
  rw [seriesEvalTrunc, seriesEvalTrunc, seriesEvalTrunc,
    mulTrunc_sum_powTrunc D (fun k => PowerSeries.coeff k f) (fun k => PowerSeries.coeff k g) hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul]

private theorem seriesEvalTrunc_pow [CommRing K] (D : ℕ) (f : PowerSeries K) (n : ℕ)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    powTrunc D (seriesEvalTrunc D f q) n = seriesEvalTrunc D (f ^ n) q := by
  induction n with
  | zero => rw [powTrunc_zero, pow_zero, seriesEvalTrunc_one]
  | succ n ih =>
    rw [powTrunc_succ, ih, seriesEvalTrunc_mul D (f ^ n) f hq, ← pow_succ]

private theorem coeff_powerSeries_pow_eq_zero [CommRing K] {g : PowerSeries K}
    (hg : PowerSeries.constantCoeff g = 0) {d e : ℕ} (hde : e < d) :
    PowerSeries.coeff e (g ^ d) = 0 := by
  induction d generalizing e with
  | zero => exact (Nat.not_lt_zero _ hde).elim
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < d
    · rw [ih h1, zero_mul]
    · have hx2 : x.2 = 0 := by omega
      rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hg, mul_zero]

private theorem seriesEvalTrunc_subst [CommRing K] (D : ℕ) (f g : PowerSeries K)
    (hg : PowerSeries.constantCoeff g = 0) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    seriesEvalTrunc D f (seriesEvalTrunc D g q) =
      seriesEvalTrunc D (f.subst g) q := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [seriesEvalTrunc]
  simp_rw [seriesEvalTrunc_pow D g _ hq, seriesEvalTrunc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_smul, PowerSeries.coeff_subst' hsub f e]
  congr 1
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (D + 1))]
  · rfl
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    refine Finset.mem_range.mpr ?_
    by_contra hge
    have heD : e ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hed : e < d := by omega
    exact hd (by rw [coeff_powerSeries_pow_eq_zero hg hed, mul_zero])

private theorem seriesEvalTrunc_exp [Field K] [CharZero K] (D : ℕ) (q : MvPolynomial σ K) :
    seriesEvalTrunc D (PowerSeries.exp K) q = expTrunc D q := by
  rw [seriesEvalTrunc, expTrunc_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]

private theorem seriesEvalTrunc_log [Field K] [CharZero K] (D : ℕ) (q : MvPolynomial σ K) :
    seriesEvalTrunc D (PowerSeries.log K) q = logOneAddTrunc D q := by
  rw [seriesEvalTrunc, logOneAddTrunc_def]
  have hsub : Finset.Icc 1 D ⊆ Finset.range (D + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [PowerSeries.coeff_log, ite_eq_right hk0, div_eq_mul_inv, map_mul, map_pow, map_neg,
      map_one, map_inv₀, map_natCast]
  · intro k hk hni
    have hk0 : k = 0 := by
      have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Finset.mem_Icc, hkD, and_true, not_le] at hni
      omega
    rw [hk0, PowerSeries.coeff_log, ite_eq_left rfl, zero_smul]

private theorem seriesEvalTrunc_X [CommRing K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    seriesEvalTrunc D (PowerSeries.X : PowerSeries K) q = truncateTotalDegree D q := by
  rw [seriesEvalTrunc]
  cases D with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X,
      zero_smul]
    ext m
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, coeff_truncateTotalDegree]
    split_ifs with hm
    · rw [(Finsupp.degree_eq_zero_iff m).mp (Nat.le_zero.mp hm), ← constantCoeff_eq,
        (hasZeroConst_iff q).mp hq]
    · rfl
  | succ D =>
    rw [Finset.sum_eq_single 1]
    · simp only [PowerSeries.coeff_one_X, one_smul, powTrunc_one]
    · intro k _ hk
      simp only [PowerSeries.coeff_X, ite_eq_right hk, zero_smul]
    · intro h1
      exact (h1 (Finset.mem_range.mpr (by omega))).elim

/-- `expTrunc` is a left inverse to `logOneAddTrunc` modulo total degree `> D`. -/
theorem expTrunc_logOneAddTrunc [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    expTrunc D (logOneAddTrunc D q) = 1 + truncateTotalDegree D q := by
  rw [← seriesEvalTrunc_exp, ← seriesEvalTrunc_log,
    seriesEvalTrunc_subst D (PowerSeries.exp K) (PowerSeries.log K)
      PowerSeries.constantCoeff_log hq, PowerSeries.subst_exp_log K]
  have hadd : seriesEvalTrunc D (1 + PowerSeries.X : PowerSeries K) q =
      seriesEvalTrunc D 1 q + seriesEvalTrunc D PowerSeries.X q := by
    simp only [seriesEvalTrunc, map_add, add_smul, Finset.sum_add_distrib]
  rw [hadd, seriesEvalTrunc_one, seriesEvalTrunc_X D hq]

/-- `logOneAddTrunc (· - 1)` is a left inverse to `expTrunc` modulo total degree `> D`. -/
theorem logOneAddTrunc_expTrunc_sub_one [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    logOneAddTrunc D (expTrunc D q - 1) = truncateTotalDegree D q := by
  have hexp : expTrunc D q - 1 = seriesEvalTrunc D (PowerSeries.exp K - 1) q := by
    rw [← seriesEvalTrunc_exp, ← seriesEvalTrunc_one D q]
    simp only [seriesEvalTrunc, map_sub, sub_smul, Finset.sum_sub_distrib]
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp K - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  rw [hexp, ← seriesEvalTrunc_log,
    seriesEvalTrunc_subst D (PowerSeries.log K) (PowerSeries.exp K - 1) hconst hq,
    PowerSeries.subst_log_exp_sub_one K, seriesEvalTrunc_X D hq]

/-- Logarithmic product identity modulo total degree `> D`:
`log(1 + p + q + p*q) = log(1 + p) + log(1 + q)`. -/
theorem logOneAddTrunc_mulTrunc [Field K] [CharZero K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) :
    logOneAddTrunc D (p + q + mulTrunc D p q) = logOneAddTrunc D p + logOneAddTrunc D q := by
  set u := logOneAddTrunc D p
  set v := logOneAddTrunc D q
  have hu : HasZeroConst u := hasZeroConst_logOneAddTrunc D hp
  have hv : HasZeroConst v := hasZeroConst_logOneAddTrunc D hq
  have hexp : expTrunc D (u + v) - 1 = truncateTotalDegree D (p + q + mulTrunc D p q) := by
    rw [expTrunc_add D hu hv, expTrunc_logOneAddTrunc D hp, expTrunc_logOneAddTrunc D hq]
    have hmul :
        mulTrunc D (1 + truncateTotalDegree D p) (1 + truncateTotalDegree D q) =
          1 + truncateTotalDegree D (p + q + mulTrunc D p q) := by
      rw [mulTrunc_add_left, mulTrunc_add_right, mulTrunc_add_right, mulTrunc_one_left,
        mulTrunc_one_left, mulTrunc_one_right, mulTrunc_truncateTotalDegree,
        truncateTotalDegree_one, truncateTotalDegree_idem, truncateTotalDegree_idem]
      have hlin := map_add (truncateTotalDegreeₗ (V := σ) (R := K) D) (p + q) (mulTrunc D p q)
      have hlin2 := map_add (truncateTotalDegreeₗ (V := σ) (R := K) D) p q
      simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_mulTrunc] at hlin hlin2
      rw [hlin, hlin2]
      ring
    rw [hmul, add_sub_cancel_left]
  calc
    logOneAddTrunc D (p + q + mulTrunc D p q)
      = logOneAddTrunc D (truncateTotalDegree D (p + q + mulTrunc D p q)) :=
          (logOneAddTrunc_truncateTotalDegree D _).symm
    _ = logOneAddTrunc D (expTrunc D (u + v) - 1) := by rw [hexp]
    _ = truncateTotalDegree D (u + v) := logOneAddTrunc_expTrunc_sub_one D (hu.add hv)
    _ = u + v := truncateTotalDegree_eq_self
          ((totalDegree_add u v).trans
            (max_le (totalDegree_logOneAddTrunc_le D p) (totalDegree_logOneAddTrunc_le D q)))

end AnalyticJets

/-! ## Section 3: Origin-Regular Division and Analytic Oracle Circuits -/

/-- A gate of an origin-regular division and analytic-oracle arithmetic circuit at node index
`idx`, reading only strictly earlier nodes `Fin idx`. -/
inductive JetAnalyticGate (K : Type u) (σ : Type v) (idx : ℕ) : Type max u v
  /-- A field constant `c`. -/
  | const (c : K)
  /-- An input variable `x`. -/
  | var (x : σ)
  /-- An affine linear combination `constTerm + ∑ (w, c) ∈ wires, c • val(w)`. -/
  | sum (constTerm : K) (wires : List (Fin idx × K))
  /-- A scaled product `scale • ∏ w ∈ wires, val(w)`. -/
  | prod (scale : K) (wires : List (Fin idx))
  /-- Origin-regular division `num / den`. -/
  | regDiv (num den : Fin idx)
  /-- Analytic exponential oracle `exp(arg)`. -/
  | exp (arg : Fin idx)
  /-- Analytic logarithm oracle `log(1 + arg)`. -/
  | log1p (arg : Fin idx)
  /-- Analytic power oracle `(1 + arg)^γ`. -/
  | pow1p (γ : K) (arg : Fin idx)

namespace JetAnalyticGate

variable {K : Type u} {L : Type w} {σ : Type v} {τ : Type*} {idx : ℕ}

/-- Binary addition gate `a + b` encoded as an affine sum gate. -/
def add [Zero K] [One K] (a b : Fin idx) : JetAnalyticGate K σ idx :=
  .sum 0 [(a, 1), (b, 1)]

/-- Binary multiplication gate `a * b` encoded as a scaled product gate. -/
def mul [One K] (a b : Fin idx) : JetAnalyticGate K σ idx :=
  .prod 1 [a, b]

/-- Specification of `JetAnalyticGate.add`. -/
theorem add_eq [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx) = .sum 0 [(a, 1), (b, 1)] := by rfl

/-- Specification of `JetAnalyticGate.mul`. -/
theorem mul_eq [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx) = .prod 1 [a, b] := by rfl

/-- Indicator for origin-regular division gates. -/
def isRegDiv : JetAnalyticGate K σ idx → Bool
  | .regDiv _ _ => true
  | _ => false

/-- Indicator for analytic oracle gates (`exp`, `log1p`, `pow1p`). -/
def isAnalyticOracle : JetAnalyticGate K σ idx → Bool
  | .exp _ | .log1p _ | .pow1p _ _ => true
  | _ => false

@[simp] theorem isRegDiv_const (c : K) :
    (const c : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_var (x : σ) :
    (var x : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_sum (c : K) (w : List (Fin idx × K)) :
    (sum c w : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_prod (c : K) (w : List (Fin idx)) :
    (prod c w : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_regDiv (a b : Fin idx) :
    (regDiv a b : JetAnalyticGate K σ idx).isRegDiv = true := by rfl
@[simp] theorem isRegDiv_exp (a : Fin idx) :
    (exp a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_log1p (a : Fin idx) :
    (log1p a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_pow1p (γ : K) (a : Fin idx) :
    (pow1p γ a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_add [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_mul [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx).isRegDiv = false := by rfl

@[simp] theorem isAnalyticOracle_const (c : K) :
    (const c : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_var (x : σ) :
    (var x : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_sum (c : K) (w : List (Fin idx × K)) :
    (sum c w : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_prod (c : K) (w : List (Fin idx)) :
    (prod c w : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_regDiv (a b : Fin idx) :
    (regDiv a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_exp (a : Fin idx) :
    (exp a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_log1p (a : Fin idx) :
    (log1p a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_pow1p (γ : K) (a : Fin idx) :
    (pow1p γ a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_add [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_mul [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl

/-- Map all scalar coefficients in a gate along a ring homomorphism `φ : K →+* L`. -/
def mapRing [Semiring K] [Semiring L] (φ : K →+* L) :
    JetAnalyticGate K σ idx → JetAnalyticGate L σ idx
  | .const c => .const (φ c)
  | .var x => .var x
  | .sum c wires => .sum (φ c) (wires.map fun p => (p.1, φ p.2))
  | .prod s wires => .prod (φ s) wires
  | .regDiv num den => .regDiv num den
  | .exp arg => .exp arg
  | .log1p arg => .log1p arg
  | .pow1p γ arg => .pow1p (φ γ) arg

/-- Rename variables in a gate along `f : σ → τ`. -/
def renameVars (f : σ → τ) : JetAnalyticGate K σ idx → JetAnalyticGate K τ idx
  | .const c => .const c
  | .var x => .var (f x)
  | .sum c wires => .sum c wires
  | .prod s wires => .prod s wires
  | .regDiv num den => .regDiv num den
  | .exp arg => .exp arg
  | .log1p arg => .log1p arg
  | .pow1p γ arg => .pow1p γ arg

@[simp] theorem isRegDiv_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (g : JetAnalyticGate K σ idx) : (g.mapRing φ).isRegDiv = g.isRegDiv := by
  cases g <;> rfl

@[simp] theorem isAnalyticOracle_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (g : JetAnalyticGate K σ idx) : (g.mapRing φ).isAnalyticOracle = g.isAnalyticOracle := by
  cases g <;> rfl

@[simp] theorem isRegDiv_renameVars (f : σ → τ) (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).isRegDiv = g.isRegDiv := by
  cases g <;> rfl

@[simp] theorem isAnalyticOracle_renameVars (f : σ → τ) (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).isAnalyticOracle = g.isAnalyticOracle := by
  cases g <;> rfl

/-- Evaluate one `JetAnalyticGate` at truncation degree `D` given values of earlier nodes. -/
noncomputable def evalJet [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) :
    JetAnalyticGate K σ idx → MvPolynomial σ K
  | .const c => C c
  | .var x => truncateTotalDegree D (X x)
  | .sum c wires => C c + (wires.map fun p => p.2 • env p.1).sum
  | .prod s wires => truncateTotalDegree D (C s * (wires.map env).prod)
  | .regDiv num den => mulTrunc D (env num) (invTrunc D (env den))
  | .exp arg => expTrunc D (env arg)
  | .log1p arg => logOneAddTrunc D (env arg)
  | .pow1p γ arg => powOneAddTrunc D γ (env arg)

@[simp] theorem evalJet_const [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (c : K) :
    (const c).evalJet D env = C c := by rfl

@[simp] theorem evalJet_var [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (x : σ) :
    (var x).evalJet D env = truncateTotalDegree D (X x) := by rfl

@[simp] theorem evalJet_sum [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (c : K) (wires : List (Fin idx × K)) :
    (sum c wires).evalJet D env = C c + (wires.map fun p => p.2 • env p.1).sum := by rfl

@[simp] theorem evalJet_prod [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (s : K) (wires : List (Fin idx)) :
    (prod s wires).evalJet D env = truncateTotalDegree D (C s * (wires.map env).prod) := by rfl

@[simp] theorem evalJet_regDiv [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (num den : Fin idx) :
    (regDiv num den).evalJet D env = mulTrunc D (env num) (invTrunc D (env den)) := by rfl

@[simp] theorem evalJet_exp [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (arg : Fin idx) :
    (exp arg).evalJet D env = expTrunc D (env arg) := by rfl

@[simp] theorem evalJet_log1p [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (arg : Fin idx) :
    (log1p arg).evalJet D env = logOneAddTrunc D (env arg) := by rfl

@[simp] theorem evalJet_pow1p [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (γ : K) (arg : Fin idx) :
    (pow1p γ arg).evalJet D env = powOneAddTrunc D γ (env arg) := by rfl

@[simp] theorem evalJet_add [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (a b : Fin idx) :
    (add a b).evalJet D env = env a + env b := by
  simp only [add_eq, evalJet_sum, map_zero, List.map_cons, List.map_nil, one_smul,
    List.sum_cons, List.sum_nil, add_zero, zero_add]

@[simp] theorem evalJet_mul [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (a b : Fin idx) :
    (mul a b).evalJet D env = mulTrunc D (env a) (env b) := by
  simp only [mul_eq, evalJet_prod, map_one, one_mul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mulTrunc_def]

/-- Depth contribution of one `JetAnalyticGate` given depths of earlier nodes. -/
def depthStep (env : Fin idx → ℕ) : JetAnalyticGate K σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.foldl (fun acc p => max acc (env p.1 + 1)) 0
  | .prod _ wires => wires.foldl (fun acc w => max acc (env w + 1)) 0
  | .regDiv num den => max (env num) (env den) + 1
  | .exp arg | .log1p arg | .pow1p _ arg => env arg + 1

@[simp] theorem depthStep_const (env : Fin idx → ℕ) (c : K) :
    (const c : JetAnalyticGate K σ idx).depthStep env = 0 := by rfl

@[simp] theorem depthStep_var (env : Fin idx → ℕ) (x : σ) :
    (var x : JetAnalyticGate K σ idx).depthStep env = 0 := by rfl

@[simp] theorem depthStep_sum (env : Fin idx → ℕ) (c : K) (wires : List (Fin idx × K)) :
    (sum c wires : JetAnalyticGate K σ idx).depthStep env =
      wires.foldl (fun acc p => max acc (env p.1 + 1)) 0 := by rfl

@[simp] theorem depthStep_prod (env : Fin idx → ℕ) (s : K) (wires : List (Fin idx)) :
    (prod s wires : JetAnalyticGate K σ idx).depthStep env =
      wires.foldl (fun acc w => max acc (env w + 1)) 0 := by rfl

@[simp] theorem depthStep_regDiv (env : Fin idx → ℕ) (num den : Fin idx) :
    (regDiv num den : JetAnalyticGate K σ idx).depthStep env =
      max (env num) (env den) + 1 := by rfl

@[simp] theorem depthStep_exp (env : Fin idx → ℕ) (arg : Fin idx) :
    (exp arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl

@[simp] theorem depthStep_log1p (env : Fin idx → ℕ) (arg : Fin idx) :
    (log1p arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl

@[simp] theorem depthStep_pow1p (env : Fin idx → ℕ) (γ : K) (arg : Fin idx) :
    (pow1p γ arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl

@[simp] theorem depthStep_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (env : Fin idx → ℕ) (g : JetAnalyticGate K σ idx) :
    (g.mapRing φ).depthStep env = g.depthStep env := by
  cases g with
  | sum c wires =>
    simp only [mapRing, depthStep, List.foldl_map]
  | _ => rfl

@[simp] theorem depthStep_renameVars (f : σ → τ) (env : Fin idx → ℕ)
    (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).depthStep env = g.depthStep env := by
  cases g <;> rfl

end JetAnalyticGate

/-- An unlayered arithmetic circuit with origin-regular division and analytic jet oracles.
Acyclicity is enforced structurally by indexing the gate at node `k` over `Fin k.val`. -/
structure JetAnalyticCircuit (K : Type u) (σ : Type v) : Type max u v where
  /-- Number of nodes in the circuit DAG. -/
  numNodes : ℕ
  /-- The gate at each topologically ordered node `k`. -/
  gates : ∀ k : Fin numNodes, JetAnalyticGate K σ k.val
  /-- The designated output node. -/
  output : Fin numNodes

namespace JetAnalyticCircuit

variable {K : Type u} {L : Type w} {σ : Type v} {τ : Type*}

/-- Generic bottom-up evaluation over the prefix `0, …, n - 1` of a `JetAnalyticCircuit`. -/
def foldPrefix {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α) :
    (n : ℕ) → n ≤ C.numNodes → Fin n → α
  | 0, _, i => i.elim0
  | n + 1, hn, i =>
    let prev := foldPrefix C step n (Nat.le_of_succ_le hn)
    if h : i.val < n then prev ⟨i.val, h⟩
    else step prev (C.gates ⟨n, hn⟩)

/-- Evaluate a generic bottom-up fold at node `k` of `C`. -/
def foldNode {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) : α :=
  foldPrefix C step C.numNodes le_rfl k

private theorem foldPrefix_eq_of_le {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ C.numNodes) (i : Fin m) :
    foldPrefix C step n hn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ =
      foldPrefix C step m (Nat.le_trans hmn hn) i := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm
    exact i.elim0
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hi : i.val < n := Nat.lt_of_lt_of_le i.isLt hmn'
      simp only [foldPrefix, hi, ↓reduceDIte]
      exact ih hmn' (Nat.le_of_succ_le hn)

/-- One-step unfolding equation for `foldNode`. -/
theorem foldNode_eq {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) :
    C.foldNode step k =
      step (fun j : Fin k.val => C.foldNode step ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
        (C.gates k) := by
  have h1 := foldPrefix_eq_of_le C step (m := k.val + 1) (n := C.numNodes) k.isLt le_rfl
    ⟨k.val, Nat.lt_succ_self k.val⟩
  rw [foldNode, h1]
  simp only [foldPrefix, Nat.lt_irrefl, ↓reduceDIte]
  congr 1
  funext j
  exact (foldPrefix_eq_of_le C step (Nat.le_of_lt k.isLt) le_rfl j).symm

/-- Specification of `foldPrefix` at the full node count. -/
theorem foldPrefix_eq_foldNode {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) :
    C.foldPrefix step C.numNodes le_rfl k = C.foldNode step k := by rfl

/-- Number of nodes of `C`. -/
def size (C : JetAnalyticCircuit K σ) : ℕ := C.numNodes

/-- Specification of `JetAnalyticCircuit.size`. -/
@[simp] theorem size_eq (C : JetAnalyticCircuit K σ) : C.size = C.numNodes := by rfl

/-- Depth of node `k` in `C`. -/
def nodeDepth (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNode (fun env g => g.depthStep env) k

/-- One-step unfolding of `nodeDepth`. -/
theorem nodeDepth_eq (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    C.nodeDepth k =
      (C.gates k).depthStep
        (fun j : Fin k.val => C.nodeDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.foldNode_eq (fun env g => g.depthStep env) k

/-- Depth of `C`, measured at its designated output node. -/
def depth (C : JetAnalyticCircuit K σ) : ℕ :=
  C.nodeDepth C.output

/-- Specification of `JetAnalyticCircuit.depth`. -/
theorem depth_eq (C : JetAnalyticCircuit K σ) : C.depth = C.nodeDepth C.output := by rfl

/-- Number of origin-regular division gates in `C`. -/
def divCount (C : JetAnalyticCircuit K σ) : ℕ :=
  ((Finset.univ : Finset (Fin C.numNodes)).filter fun k => (C.gates k).isRegDiv = true).card

/-- Number of analytic oracle gates (`exp`, `log1p`, `pow1p`) in `C`. -/
def analyticOracleCount (C : JetAnalyticCircuit K σ) : ℕ :=
  ((Finset.univ : Finset (Fin C.numNodes)).filter
    fun k => (C.gates k).isAnalyticOracle = true).card

/-- Specification of `divCount`. -/
theorem divCount_eq (C : JetAnalyticCircuit K σ) :
    C.divCount =
      ((Finset.univ : Finset (Fin C.numNodes)).filter
        fun k => (C.gates k).isRegDiv = true).card := by rfl

/-- Specification of `analyticOracleCount`. -/
theorem analyticOracleCount_eq (C : JetAnalyticCircuit K σ) :
    C.analyticOracleCount =
      ((Finset.univ : Finset (Fin C.numNodes)).filter
        fun k => (C.gates k).isAnalyticOracle = true).card := by rfl

/-- A circuit is division-free when it contains no `.regDiv` gates. -/
def IsDivFree (C : JetAnalyticCircuit K σ) : Prop :=
  C.divCount = 0

/-- A circuit is oracle-free (regular-division / arithmetic only) when it contains no analytic
oracle gates (`exp`, `log1p`, `pow1p`). -/
def IsOracleFree (C : JetAnalyticCircuit K σ) : Prop :=
  C.analyticOracleCount = 0

/-- Characterization of `IsDivFree`. -/
theorem isDivFree_iff (C : JetAnalyticCircuit K σ) :
    C.IsDivFree ↔ ∀ k : Fin C.numNodes, (C.gates k).isRegDiv = false := by
  simp only [IsDivFree, divCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- Characterization of `IsOracleFree`. -/
theorem isOracleFree_iff (C : JetAnalyticCircuit K σ) :
    C.IsOracleFree ↔ ∀ k : Fin C.numNodes, (C.gates k).isAnalyticOracle = false := by
  simp only [IsOracleFree, analyticOracleCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- Degree-`≤ D` truncated jet computed at node `k` of `C`. -/
noncomputable def evalJetNode [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) : MvPolynomial σ K :=
  C.foldNode (fun env g => g.evalJet D env) k

/-- One-step unfolding of `evalJetNode`. -/
theorem evalJetNode_eq [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    C.evalJetNode D k =
      (C.gates k).evalJet D
        (fun j : Fin k.val => C.evalJetNode D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.foldNode_eq (fun env g => g.evalJet D env) k

/-- Degree-`≤ D` truncated jet computed at the output of `C`. -/
noncomputable def evalJet [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) : MvPolynomial σ K :=
  C.evalJetNode D C.output

/-- Specification of `evalJet`. -/
theorem evalJet_eq [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    C.evalJet D = C.evalJetNode D C.output := by rfl

/-- A circuit is origin-well-formed at degree `D` when every `regDiv` denominator is
origin-regular (`constantCoeff ≠ 0`) and every analytic oracle argument (`exp`, `log1p`, `pow1p`)
has vanishing constant term (`constantCoeff = 0`). -/
def IsOriginWellFormed [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .regDiv _ den => IsOriginRegular (C.evalJetNode D ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩)
    | .exp arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .log1p arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .pow1p _ arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .const _ | .var _ | .sum _ _ | .prod _ _ => True

/-- Unfolding characterization of `IsOriginWellFormed`. -/
theorem isOriginWellFormed_iff [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    C.IsOriginWellFormed D ↔
      ∀ k : Fin C.numNodes,
        match C.gates k with
        | .regDiv _ den =>
            IsOriginRegular (C.evalJetNode D ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩)
        | .exp arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .log1p arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .pow1p _ arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .const _ | .var _ | .sum _ _ | .prod _ _ => True := by rfl

/-- Every division-free and oracle-free circuit is automatically origin-well-formed. -/
theorem isOriginWellFormed_of_isDivFree_of_isOracleFree [Field K] (D : ℕ)
    {C : JetAnalyticCircuit K σ} (hdiv : C.IsDivFree) (hor : C.IsOracleFree) :
    C.IsOriginWellFormed D := by
  intro k
  have hd := (isDivFree_iff C).mp hdiv k
  have ho := (isOracleFree_iff C).mp hor k
  cases hg : C.gates k <;> simp only [hg, JetAnalyticGate.isRegDiv_regDiv,
    JetAnalyticGate.isAnalyticOracle_exp, JetAnalyticGate.isAnalyticOracle_log1p,
    JetAnalyticGate.isAnalyticOracle_pow1p, Bool.true_eq_false] at hd ho ⊢

/-- Map scalar coefficients of `C` along a ring homomorphism `φ : K →+* L`. -/
@[expose, implicit_reducible] def mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : JetAnalyticCircuit L σ where
  numNodes := C.numNodes
  gates := fun k => (C.gates k).mapRing φ
  output := C.output

/-- Rename variables of `C` along `f : σ → τ`. -/
@[expose, implicit_reducible] def renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    JetAnalyticCircuit K τ where
  numNodes := C.numNodes
  gates := fun k => (C.gates k).renameVars f
  output := C.output

@[simp] theorem numNodes_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).numNodes = C.numNodes := rfl

@[simp] theorem gates_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    (C.mapRing φ).gates k = (C.gates k).mapRing φ := rfl

@[simp] theorem output_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).output = C.output := rfl

theorem size_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).size = C.size := by rfl

@[simp] theorem divCount_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).divCount = C.divCount := by
  simp only [divCount_eq, gates_mapRing, JetAnalyticGate.isRegDiv_mapRing]
  rfl

@[simp] theorem analyticOracleCount_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) :
    (C.mapRing φ).analyticOracleCount = C.analyticOracleCount := by
  simp only [analyticOracleCount_eq, gates_mapRing, JetAnalyticGate.isAnalyticOracle_mapRing]
  rfl

private theorem nodeDepth_eq_of_depthStep {K₁ K₂ σ₁ σ₂ : Type*}
    (C₁ : JetAnalyticCircuit K₁ σ₁) (C₂ : JetAnalyticCircuit K₂ σ₂)
    (hnum : C₁.numNodes = C₂.numNodes)
    (hstep : ∀ (k : Fin C₁.numNodes) (env : Fin k.val → ℕ),
      (C₁.gates k).depthStep env = (C₂.gates (Fin.cast hnum k)).depthStep env)
    (k : Fin C₁.numNodes) :
    C₁.nodeDepth k = C₂.nodeDepth (Fin.cast hnum k) := by
  induction k using (measure (Fin.val : Fin C₁.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [nodeDepth_eq, nodeDepth_eq, hstep]
    congr 1
    funext j
    exact ih ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt

@[simp] theorem depth_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).depth = C.depth :=
  nodeDepth_eq_of_depthStep (C.mapRing φ) C rfl
    (fun k env => JetAnalyticGate.depthStep_mapRing φ env (C.gates k)) C.output

@[simp] theorem numNodes_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).numNodes = C.numNodes := rfl

@[simp] theorem gates_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    (C.renameVars f).gates k = (C.gates k).renameVars f := rfl

@[simp] theorem output_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).output = C.output := rfl

theorem size_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).size = C.size := by rfl

@[simp] theorem divCount_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).divCount = C.divCount := by
  simp only [divCount_eq, gates_renameVars, JetAnalyticGate.isRegDiv_renameVars]
  rfl

@[simp] theorem analyticOracleCount_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).analyticOracleCount = C.analyticOracleCount := by
  simp only [analyticOracleCount_eq, gates_renameVars, JetAnalyticGate.isAnalyticOracle_renameVars]
  rfl

@[simp] theorem depth_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).depth = C.depth :=
  nodeDepth_eq_of_depthStep (C.renameVars f) C rfl
    (fun k env => JetAnalyticGate.depthStep_renameVars f env (C.gates k)) C.output

/-! ### Core Semantic Theorems -/

private theorem totalDegree_list_sum_le [CommSemiring K] (D : ℕ) (ps : List (MvPolynomial σ K))
    (hps : ∀ p ∈ ps, p.totalDegree ≤ D) : ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp only [List.sum_nil, totalDegree_zero, Nat.zero_le]
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (totalDegree_add p ps.sum).trans
      (max_le (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem p hq)))

/-- Every node of `C` evaluates to a polynomial of total degree at most `D`. -/
theorem totalDegree_evalJetNode_le [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) :
    (C.evalJetNode D k).totalDegree ≤ D := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [evalJetNode_eq]
    cases C.gates k with
    | const c => exact (totalDegree_C c).trans_le (Nat.zero_le D)
    | var x => exact totalDegree_truncateTotalDegree_le D (X x)
    | sum c wires =>
      rw [JetAnalyticGate.evalJet_sum]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_C c).trans_le (Nat.zero_le D)) ?_)
      refine totalDegree_list_sum_le D _ fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
      exact (totalDegree_smul_le _ _).trans (ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt)
    | prod s wires => exact totalDegree_truncateTotalDegree_le D _
    | regDiv num den => exact totalDegree_mulTrunc_le D _ _
    | exp arg => exact totalDegree_expTrunc_le D _
    | log1p arg => exact totalDegree_logOneAddTrunc_le D _
    | pow1p γ arg => exact totalDegree_powOneAddTrunc_le D γ _

/-- The output of `C` at truncation degree `D` has total degree at most `D`. -/
theorem totalDegree_evalJet_le [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    (C.evalJet D).totalDegree ≤ D :=
  C.totalDegree_evalJetNode_le D C.output

private theorem constantCoeff_evalJetNode_eq_of_wf [Field K] (C : JetAnalyticCircuit K σ)
    (D₁ D₂ : ℕ) (hWF : C.IsOriginWellFormed D₂) (k : Fin C.numNodes) :
    constantCoeff (C.evalJetNode D₁ k) = constantCoeff (C.evalJetNode D₂ k) := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    have hwk := hWF k
    rw [evalJetNode_eq, evalJetNode_eq]
    cases hg : C.gates k with
    | const c => rfl
    | var x => simp only [JetAnalyticGate.evalJet_var, constantCoeff_truncateTotalDegree]
    | sum c wires =>
      simp only [JetAnalyticGate.evalJet_sum, map_add, map_list_sum, List.map_map]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, smul_eq_C_mul, map_mul,
        ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt]
    | prod s wires =>
      simp only [JetAnalyticGate.evalJet_prod, constantCoeff_truncateTotalDegree, map_mul,
        map_list_prod, List.map_map]
      congr 2
      refine List.map_congr_left fun w _ => ih ⟨w.val, Nat.lt_trans w.isLt k.isLt⟩ w.isLt
    | regDiv num den =>
      simp only [JetAnalyticGate.evalJet_regDiv, constantCoeff_mulTrunc, constantCoeff_invTrunc,
        ih ⟨num.val, Nat.lt_trans num.isLt k.isLt⟩ num.isLt,
        ih ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩ den.isLt]
    | exp arg =>
      simp only [hg] at hwk
      have harg1 : HasZeroConst (C.evalJetNode D₁ ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩) := by
        rw [hasZeroConst_iff, ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
        exact (hasZeroConst_iff _).mp hwk
      rw [JetAnalyticGate.evalJet_exp, JetAnalyticGate.evalJet_exp,
        constantCoeff_expTrunc D₁ harg1, constantCoeff_expTrunc D₂ hwk]
    | log1p arg =>
      simp only [hg] at hwk
      have harg1 : HasZeroConst (C.evalJetNode D₁ ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩) := by
        rw [hasZeroConst_iff, ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
        exact (hasZeroConst_iff _).mp hwk
      rw [JetAnalyticGate.evalJet_log1p, JetAnalyticGate.evalJet_log1p,
        (hasZeroConst_iff _).mp (hasZeroConst_logOneAddTrunc D₁ harg1),
        (hasZeroConst_iff _).mp (hasZeroConst_logOneAddTrunc D₂ hwk)]
    | pow1p γ arg =>
      simp only [hg] at hwk
      have harg1 : HasZeroConst (C.evalJetNode D₁ ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩) := by
        rw [hasZeroConst_iff, ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
        exact (hasZeroConst_iff _).mp hwk
      rw [JetAnalyticGate.evalJet_pow1p, JetAnalyticGate.evalJet_pow1p,
        constantCoeff_powOneAddTrunc D₁ γ harg1, constantCoeff_powOneAddTrunc D₂ γ hwk]

/-- Origin well-formedness is an intrinsic property of a circuit, independent of truncation
degree. -/
theorem isOriginWellFormed_iff_of_degree [Field K] (C : JetAnalyticCircuit K σ) (D₁ D₂ : ℕ) :
    C.IsOriginWellFormed D₁ ↔ C.IsOriginWellFormed D₂ := by
  have himp : ∀ a b : ℕ, C.IsOriginWellFormed b → C.IsOriginWellFormed a := by
    intro a b hWF k
    have hwk := hWF k
    cases hg : C.gates k with
    | regDiv num den =>
      simp only [hg] at hwk ⊢
      rw [isOriginRegular_iff, constantCoeff_evalJetNode_eq_of_wf C a b hWF]
      exact (isOriginRegular_iff _).mp hwk
    | exp arg =>
      simp only [hg] at hwk ⊢
      rw [hasZeroConst_iff, constantCoeff_evalJetNode_eq_of_wf C a b hWF]
      exact (hasZeroConst_iff _).mp hwk
    | log1p arg =>
      simp only [hg] at hwk ⊢
      rw [hasZeroConst_iff, constantCoeff_evalJetNode_eq_of_wf C a b hWF]
      exact (hasZeroConst_iff _).mp hwk
    | pow1p γ arg =>
      simp only [hg] at hwk ⊢
      rw [hasZeroConst_iff, constantCoeff_evalJetNode_eq_of_wf C a b hWF]
      exact (hasZeroConst_iff _).mp hwk
    | const _ | var _ | sum _ _ | prod _ _ => trivial
  exact ⟨himp D₂ D₁, himp D₁ D₂⟩

private theorem truncateTotalDegree_list_sum [CommSemiring K] (D : ℕ)
    (ps : List (MvPolynomial σ K)) :
    truncateTotalDegree D ps.sum = (ps.map (truncateTotalDegree D)).sum := by
  have h := map_list_sum (truncateTotalDegreeₗ (V := σ) (R := K) D) ps
  have hfn : (truncateTotalDegreeₗ (V := σ) (R := K) D : MvPolynomial σ K → MvPolynomial σ K) =
      truncateTotalDegree D := funext (truncateTotalDegreeₗ_apply D)
  simpa only [truncateTotalDegreeₗ_apply, hfn] using h

/-- Consistency across truncation degrees for every node of a well-formed circuit. -/
theorem evalJetNode_trunc_mono [Field K] (C : JetAnalyticCircuit K σ) {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) (hWF : C.IsOriginWellFormed D₂) (k : Fin C.numNodes) :
    truncateTotalDegree D₁ (C.evalJetNode D₂ k) = C.evalJetNode D₁ k := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    have hwk := hWF k
    rw [evalJetNode_eq, evalJetNode_eq]
    cases hg : C.gates k with
    | const c => exact truncateTotalDegree_eq_self ((totalDegree_C c).trans_le (Nat.zero_le D₁))
    | var x => exact truncateTotalDegree_truncateTotalDegree_of_le hD (X x)
    | sum c wires =>
      simp only [JetAnalyticGate.evalJet_sum]
      have hadd := map_add (truncateTotalDegreeₗ (V := σ) (R := K) D₁) (MvPolynomial.C c)
        (wires.map fun p => p.2 • C.evalJetNode D₂ ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩).sum
      simp only [truncateTotalDegreeₗ_apply,
        truncateTotalDegree_eq_self ((totalDegree_C c).trans_le (Nat.zero_le D₁)),
        truncateTotalDegree_list_sum, List.map_map] at hadd
      rw [hadd]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, truncateTotalDegree_smul,
        ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt]
    | prod s wires =>
      simp only [JetAnalyticGate.evalJet_prod]
      rw [truncateTotalDegree_truncateTotalDegree_of_le hD, ← mulTrunc_def,
        ← mulTrunc_truncateTotalDegree_right, truncateTotalDegree_list_prod, List.map_map,
        mulTrunc_truncateTotalDegree_right, mulTrunc_def]
      congr 3
      refine List.map_congr_left fun w _ => ih ⟨w.val, Nat.lt_trans w.isLt k.isLt⟩ w.isLt
    | regDiv num den =>
      simp only [JetAnalyticGate.evalJet_regDiv]
      rw [truncateTotalDegree_mulTrunc_of_le hD, ← mulTrunc_truncateTotalDegree,
        truncateTotalDegree_invTrunc_of_le hD, ← invTrunc_truncateTotalDegree D₁,
        ih ⟨num.val, Nat.lt_trans num.isLt k.isLt⟩ num.isLt,
        ih ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩ den.isLt]
    | exp arg =>
      simp only [hg] at hwk
      rw [JetAnalyticGate.evalJet_exp, JetAnalyticGate.evalJet_exp,
        truncateTotalDegree_expTrunc_of_le hD hwk, ← expTrunc_truncateTotalDegree D₁,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | log1p arg =>
      simp only [hg] at hwk
      rw [JetAnalyticGate.evalJet_log1p, JetAnalyticGate.evalJet_log1p,
        truncateTotalDegree_logOneAddTrunc_of_le hD hwk, ← logOneAddTrunc_truncateTotalDegree D₁,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | pow1p γ arg =>
      simp only [hg] at hwk
      rw [JetAnalyticGate.evalJet_pow1p, JetAnalyticGate.evalJet_pow1p,
        truncateTotalDegree_powOneAddTrunc_of_le hD γ hwk,
        ← powOneAddTrunc_truncateTotalDegree D₁ γ,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]

/-- Consistency across truncation degrees for well-formed circuits:
`D₁ ≤ D₂ → truncateTotalDegree D₁ (C.evalJet D₂) = C.evalJet D₁`. -/
theorem evalJet_trunc_mono [Field K] (C : JetAnalyticCircuit K σ) {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) (hWF : C.IsOriginWellFormed D₂) :
    truncateTotalDegree D₁ (C.evalJet D₂) = C.evalJet D₁ :=
  C.evalJetNode_trunc_mono hD hWF C.output

/-- Base-change equivariance at every node of `C`. -/
theorem evalJetNode_mapRing [Field K] [Field L] (φ : K →+* L) (D : ℕ)
    (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    map φ (C.evalJetNode D k) = (C.mapRing φ).evalJetNode D k := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [evalJetNode_eq, evalJetNode_eq, gates_mapRing]
    cases C.gates k with
    | const c => simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_const, map_C]
    | var x =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_var, map_truncateTotalDegree,
        map_X]
    | sum c wires =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_sum, map_add, map_C,
        map_list_sum, List.map_map]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, smul_eq_C_mul, map_mul, map_C,
        ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt]
    | prod s wires =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_prod, map_truncateTotalDegree,
        map_mul, map_C, map_list_prod, List.map_map]
      congr 3
      refine List.map_congr_left fun w _ => ih ⟨w.val, Nat.lt_trans w.isLt k.isLt⟩ w.isLt
    | regDiv num den =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_regDiv, map_mulTrunc,
        map_invTrunc, ih ⟨num.val, Nat.lt_trans num.isLt k.isLt⟩ num.isLt,
        ih ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩ den.isLt]
    | exp arg =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_exp, map_expTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | log1p arg =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_log1p, map_logOneAddTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | pow1p γ arg =>
      simp only [JetAnalyticGate.mapRing, JetAnalyticGate.evalJet_pow1p, map_powOneAddTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]

/-- Base-change equivariance of `evalJet` along any field homomorphism `φ : K →+* L`. -/
theorem evalJet_mapRing [Field K] [Field L] (φ : K →+* L) (D : ℕ) (C : JetAnalyticCircuit K σ) :
    map φ (C.evalJet D) = (C.mapRing φ).evalJet D :=
  C.evalJetNode_mapRing φ D C.output

/-- Field homomorphisms preserve and reflect `IsOriginWellFormed`. -/
theorem isOriginWellFormed_mapRing_iff [Field K] [Field L] (φ : K →+* L) (D : ℕ)
    (C : JetAnalyticCircuit K σ) :
    (C.mapRing φ).IsOriginWellFormed D ↔ C.IsOriginWellFormed D := by
  constructor <;> intro hWF k
  · have hwk := hWF k
    cases hg : C.gates k <;>
      simp only [gates_mapRing, hg, JetAnalyticGate.mapRing,
        ← evalJetNode_mapRing φ D C, isOriginRegular_map_iff, hasZeroConst_map_iff] at hwk ⊢ <;>
      exact hwk
  · have hwk := hWF k
    cases hg : C.gates k <;>
      simp only [gates_mapRing, hg, JetAnalyticGate.mapRing,
        ← evalJetNode_mapRing φ D C, isOriginRegular_map_iff, hasZeroConst_map_iff] at hwk ⊢ <;>
      exact hwk

/-- Variable-renaming equivariance at every node of `C`. -/
theorem evalJetNode_renameVars [Field K] (f : σ → τ) (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) :
    rename f (C.evalJetNode D k) = (C.renameVars f).evalJetNode D k := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [evalJetNode_eq, evalJetNode_eq, gates_renameVars]
    cases C.gates k with
    | const c => simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_const, rename_C]
    | var x =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_var,
        rename_truncateTotalDegree, rename_X]
    | sum c wires =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_sum, map_add, rename_C,
        map_list_sum, List.map_map]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, smul_eq_C_mul, map_mul, rename_C,
        ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt]
    | prod s wires =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_prod,
        rename_truncateTotalDegree, map_mul, rename_C, map_list_prod, List.map_map]
      congr 3
      refine List.map_congr_left fun w _ => ih ⟨w.val, Nat.lt_trans w.isLt k.isLt⟩ w.isLt
    | regDiv num den =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_regDiv, rename_mulTrunc,
        rename_invTrunc, ih ⟨num.val, Nat.lt_trans num.isLt k.isLt⟩ num.isLt,
        ih ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩ den.isLt]
    | exp arg =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_exp, rename_expTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | log1p arg =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_log1p, rename_logOneAddTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]
    | pow1p γ arg =>
      simp only [JetAnalyticGate.renameVars, JetAnalyticGate.evalJet_pow1p, rename_powOneAddTrunc,
        ih ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩ arg.isLt]

/-- Variable-renaming equivariance of `evalJet`. -/
theorem evalJet_renameVars [Field K] (f : σ → τ) (D : ℕ) (C : JetAnalyticCircuit K σ) :
    rename f (C.evalJet D) = (C.renameVars f).evalJet D :=
  C.evalJetNode_renameVars f D C.output

/-- Variable renaming preserves and reflects `IsOriginWellFormed`. -/
theorem isOriginWellFormed_renameVars_iff [Field K] (f : σ → τ) (D : ℕ)
    (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).IsOriginWellFormed D ↔ C.IsOriginWellFormed D := by
  constructor <;> intro hWF k
  · have hwk := hWF k
    cases hg : C.gates k <;>
      simp only [gates_renameVars, hg, JetAnalyticGate.renameVars,
        ← evalJetNode_renameVars f D C, isOriginRegular_rename_iff,
        hasZeroConst_rename_iff] at hwk ⊢ <;>
      exact hwk
  · have hwk := hWF k
    cases hg : C.gates k <;>
      simp only [gates_renameVars, hg, JetAnalyticGate.renameVars,
        ← evalJetNode_renameVars f D C, isOriginRegular_rename_iff,
        hasZeroConst_rename_iff] at hwk ⊢ <;>
      exact hwk

/-! ### Exact `SPCircuit` Bridge -/

private def spWireToFin {N g : ℕ} : Wire N g → Fin (N + g)
  | .input i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N g)⟩
  | .gate j => ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩

private theorem spLine_wire_lt {N g : ℕ} {p : Program (sigmaPiSignature K) N g} {k : Fin g}
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) {r : Fin g} (hr : wires j = .gate r) :
    r < k := by
  have h : ∀ (l : Line (sigmaPiSignature K) N g), p.lines k = l →
      ∀ (j : Fin l.op.arity), l.wires j = .gate r → r < k := by
    rintro l rfl j hj
    exact p.lt_of_lines_wires_eq_gate k j r hj
  exact h ⟨op, wires⟩ hl j hr

private def spLineWireToFin {N g : ℕ} (p : Program (sigmaPiSignature K) N g) (k : Fin g)
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) : Fin (N + k.val) :=
  match hr : wires j with
  | .input i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N k.val)⟩
  | .gate r => ⟨N + r.val, Nat.add_lt_add_left (spLine_wire_lt hl j hr) N⟩

private def spGateAt [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) (idx : Fin (N + C.size)) :
    JetAnalyticGate K (Fin N) idx.val :=
  if h : idx.val < N then
    .var ⟨idx.val, h⟩
  else
    let k : Fin C.size := ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
    let castW (w : Fin (N + k.val)) : Fin idx.val :=
      ⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.add_sub_of_le (Nat.le_of_not_lt h))⟩
    match hl : C.program.lines k with
    | ⟨.const a, _⟩ => .const a
    | ⟨.add m c, _⟩ =>
        .sum 0 ((List.finRange m).map fun j => (castW (spLineWireToFin C.program k hl j), c j))
    | ⟨.mul m, _⟩ =>
        .prod 1 ((List.finRange m).map fun j => castW (spLineWireToFin C.program k hl j))

/-- Embed an unbounded fan-in arithmetic circuit `SPCircuit K N` as a division-free and
oracle-free `JetAnalyticCircuit K (Fin N)` with `N + C.size` nodes. -/
def ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) : JetAnalyticCircuit K (Fin N) where
  numNodes := N + C.size
  gates := spGateAt C
  output := spWireToFin (C.outputs 0)

/-- `ofSPCircuit C` has `N + C.size` nodes. -/
@[simp] theorem numNodes_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).numNodes = N + C.size := by rfl

/-- `ofSPCircuit C` has size `N + C.size`. -/
theorem size_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).size = N + C.size := by rfl

/-- `ofSPCircuit C` is division-free. -/
theorem isDivFree_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).IsDivFree := by
  rw [isDivFree_iff]
  intro idx
  change (spGateAt C idx).isRegDiv = false
  unfold spGateAt
  split_ifs with h
  · rfl
  · dsimp only
    split <;> rfl

/-- `ofSPCircuit C` is oracle-free. -/
theorem isOracleFree_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).IsOracleFree := by
  rw [isOracleFree_iff]
  intro idx
  change (spGateAt C idx).isAnalyticOracle = false
  unfold spGateAt
  split_ifs with h
  · rfl
  · dsimp only
    split <;> rfl

/-- `ofSPCircuit C` is origin-well-formed at every truncation degree `D`. -/
theorem isOriginWellFormed_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N) :
    (ofSPCircuit C).IsOriginWellFormed D :=
  isOriginWellFormed_of_isDivFree_of_isOracleFree D
    (isDivFree_ofSPCircuit C) (isOracleFree_ofSPCircuit C)

private theorem spLineWireToFin_val {N g : ℕ} (p : Program (sigmaPiSignature K) N g) (k : Fin g)
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) :
    (spLineWireToFin p k hl j).val = (spWireToFin (wires j)).val := by
  unfold spLineWireToFin
  split <;> rename_i hr <;> dsimp only <;> rw [hr] <;> rfl

private theorem spFinToWire_spWireToFin {N g : ℕ} (w : Wire N g) :
    (if h : (spWireToFin w).val < N then Wire.input ⟨(spWireToFin w).val, h⟩
     else Wire.gate ⟨(spWireToFin w).val - N,
       Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (spWireToFin w).isLt⟩) = w := by
  cases w with
  | input i => simp only [spWireToFin, i.isLt, ↓reduceDIte, Fin.eta]
  | gate k =>
    have hnot : ¬ N + k.val < N := Nat.not_lt.mpr (Nat.le_add_right N k.val)
    simp only [spWireToFin, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem evalJetNode_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N)
    (idx : Fin (ofSPCircuit C).numNodes) :
    (ofSPCircuit C).evalJetNode D idx =
      truncateTotalDegree D
        (C.program.trace (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin N))) X
          (if h : idx.val < N then .input ⟨idx.val, h⟩
           else .gate ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩)) := by
  let trace := C.program.trace (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin N))) X
  induction idx using (measure (Fin.val : Fin (ofSPCircuit C).numNodes → ℕ)).wf.induction with
  | h idx ih =>
    rw [evalJetNode_eq]
    change (spGateAt C idx).evalJet D _ = _
    unfold spGateAt
    split_ifs with h
    · simp only [JetAnalyticGate.evalJet_var, Program.trace_input]
    · set k : Fin C.size := ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
      have harg : ∀ {op : SigmaPiOp K} {wires : Fin op.arity → Wire N C.size}
          (hl : C.program.lines k = ⟨op, wires⟩) (j : Fin op.arity),
          (ofSPCircuit C).evalJetNode D
            ⟨(spLineWireToFin C.program k hl j).val,
              Nat.lt_trans (Nat.lt_of_lt_of_eq (spLineWireToFin C.program k hl j).isLt
                (Nat.add_sub_of_le (Nat.le_of_not_lt h))) idx.isLt⟩ =
            truncateTotalDegree D (trace (wires j)) := by
        intro op wires hl j
        have hlt := Nat.lt_of_lt_of_eq (spLineWireToFin C.program k hl j).isLt
          (Nat.add_sub_of_le (Nat.le_of_not_lt h))
        rw [ih _ hlt]
        have hv := spLineWireToFin_val C.program k hl j
        have hw := spFinToWire_spWireToFin (wires j)
        congr 1
        simpa only [hv] using congrArg trace hw
      dsimp only
      split
      · rename_i a _ hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp only [JetAnalyticGate.evalJet_const, sigmaPiInterpretationWith_const,
          truncateTotalDegree_eq_self ((totalDegree_C a).trans_le (Nat.zero_le D))]
      · rename_i m c wires hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp only [JetAnalyticGate.evalJet_sum, map_zero, zero_add, List.map_map,
          sigmaPiInterpretationWith_add, truncateTotalDegree_sum]
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, ← smul_eq_C_mul, truncateTotalDegree_smul]
        exact congrArg (c j • ·) (harg hl j)
      · rename_i m wires hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp only [JetAnalyticGate.evalJet_prod, map_one, one_mul, List.map_map,
          sigmaPiInterpretationWith_mul]
        conv_rhs => rw [Fin.prod_univ_def, truncateTotalDegree_list_prod, List.map_map]
        congr 2
        exact List.map_congr_left fun j _ => harg hl j

/-- Exact simulation theorem: `ofSPCircuit C` computes `truncateTotalDegree D C.polynomial` at
every truncation degree `D`. -/
theorem evalJet_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N) :
    (ofSPCircuit C).evalJet D = truncateTotalDegree D C.polynomial := by
  rw [evalJet_eq, SPCircuit.polynomial, Circuit.eval, evalJetNode_ofSPCircuit]
  change truncateTotalDegree D
    (C.program.trace (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin N))) X
      (if h : (spWireToFin (C.outputs 0)).val < N then .input ⟨(spWireToFin (C.outputs 0)).val, h⟩
       else .gate ⟨(spWireToFin (C.outputs 0)).val - N, _⟩)) = _
  rw [spFinToWire_spWireToFin]
  rfl

end JetAnalyticCircuit

end Cslib.Circuits.Arithmetic
