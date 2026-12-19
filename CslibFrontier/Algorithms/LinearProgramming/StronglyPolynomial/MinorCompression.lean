/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Minor Counting and Dissociated Generator Bounds

This module formalizes the polynomial coefficient-mass counting argument and dissociated minor
cardinality bound (Lemma 3.1 / Section 3 of [OpenAI2026StronglyPolynomialLP]).

Every square minor of an `rD × N` and `rE × N` matrix pair (`rD + rE = N`) is an integer
multivariate polynomial in `N²` indeterminates of total degree at most `N` and coefficient `ℓ₁`
mass at most `N!`. Any family of nonzero minors whose approximate base-2 logarithms are
dissociated (`IsDissociated`, distinct subset sums separated by more than `2`) produces pairwise
distinct sums of subset products, forcing cardinality at most `(7 N² + 8) log₂(N + 1)`
(`dissociated_nonzeroPairMinor_card_le`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.symbolicMinor`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.SquareMinorIndex`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PairMinorIndex`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinorPolynomial`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinorValue`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.NonzeroPairMinor`: symbolic and
  evaluated square minors of a complementary matrix pair.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.IsDissociated`: logarithmic dissociation
  predicate (`2 < |∑_{i ∈ A} l i - ∑_{i ∈ B} l i|` for `A ≠ B`).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinorKey`: canonical injective key
  providing a computable `LinearOrder` on `PairMinorIndex rD rE n`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.eval_symbolicMinor`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.coeffNorm1_symbolicMinor_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinor_subset_product_count`:
  symbolic determinant evaluation and subset-product counting inequality.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dissociated_subsetProduct_subsetSum_injOn`:
  injectivity of subset sums of subset products on a dissociated family.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dissociated_minor_card_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dissociated_nonzeroPairMinor_card_le`:
  the `≤ (7 N² + 8) log₂(N + 1)` cardinality bound on dissociated minors.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinorKey_bits_le`: polynomial
  bit-length bound on canonical minor keys.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 3
  (Lemma 3.1)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{Mass,Determinants,Counting,Bound}`,
  `OAI.Optimization.LinearProgramming.Compression.{SeparationBasic,SeparationLogs}`,
  `OAI.Optimization.LinearProgramming.Compression.{SeparationDominance,Separation}`, and
  `OAI.Optimization.LinearProgramming.Compression.{MinorIndex,MinorOrder}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset
open scoped BigOperators

section SymbolicMinors

/-- Determinant polynomial on a `k × k` array of indeterminates. -/
@[expose] noncomputable def symbolicMinor {σ : Type*} {k : ℕ} (entry : Fin k → Fin k → σ) :
    MvPolynomial σ ℤ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.X (entry i j))

/-- Evaluating `symbolicMinor entry` at `v` yields the determinant of the evaluated matrix. -/
@[simp]
theorem eval_symbolicMinor {σ R : Type*} [CommRing R] {k : ℕ}
    (entry : Fin k → Fin k → σ) (v : σ → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) v (symbolicMinor entry) =
      Matrix.det (Matrix.of fun i j => v (entry i j)) := by
  rw [symbolicMinor, RingHom.map_det]
  congr 1
  ext i j
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- Every permutation term in a `k × k` determinant has total degree at most `k`. -/
theorem totalDegree_symbolicMinor_le {σ : Type*} {k : ℕ} (entry : Fin k → Fin k → σ) :
    (symbolicMinor entry).totalDegree ≤ k := by
  classical
  rw [symbolicMinor, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun π _ => ?_
  have hp : (∏ i, (MvPolynomial.X (entry (π i) i) : MvPolynomial σ ℤ)).totalDegree ≤ k := by
    simpa using MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun i => (MvPolynomial.X (entry (π i) i) : MvPolynomial σ ℤ))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hp

/-- A `k × k` symbolic determinant has integer coefficient `ℓ₁` norm at most `k!`. -/
theorem coeffNorm1_symbolicMinor_le {σ : Type*} {k : ℕ} (entry : Fin k → Fin k → σ) :
    MvPolynomial.coeffNorm1 (symbolicMinor entry) ≤ k.factorial := by
  classical
  rw [symbolicMinor, Matrix.det_apply]
  apply (MvPolynomial.coeffNorm1_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), 1 := by
      apply Finset.sum_le_sum
      intro π _
      have hp : MvPolynomial.coeffNorm1
          (∏ i, (MvPolynomial.X (entry (π i) i) : MvPolynomial σ ℤ)) ≤ 1 := by
        simpa using MvPolynomial.coeffNorm1_prod_le Finset.univ
          (fun i => (MvPolynomial.X (entry (π i) i) : MvPolynomial σ ℤ))
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hp
    _ = k.factorial := by simp [Fintype.card_perm]

/-- Canonical sorted row/column index for a square submatrix of a `rows × cols` matrix. -/
abbrev SquareMinorIndex (rows cols : ℕ) :=
  Σ k : Fin (cols + 1), (Fin k.val ↪o Fin rows) × (Fin k.val ↪o Fin cols)

/-- Finiteness of `SquareMinorIndex rows cols`. -/
noncomputable instance squareMinorIndexFintype (rows cols : ℕ) :
    Fintype (SquareMinorIndex rows cols) := by
  classical
  letI (k r : ℕ) : Fintype (Fin k ↪o Fin r) :=
    Fintype.ofInjective (fun e : Fin k ↪o Fin r => (e : Fin k → Fin r)) DFunLike.coe_injective
  unfold SquareMinorIndex
  infer_instance

/-- Square minor index ranging over both matrices `D` (`rD × n`) and `E` (`rE × n`). -/
abbrev PairMinorIndex (rD rE n : ℕ) := SquareMinorIndex rD n ⊕ SquareMinorIndex rE n

/-- Entry indeterminate index for the matrix pair `(D, E)`. -/
abbrev PairVariable (rD rE n : ℕ) := (Fin rD ⊕ Fin rE) × Fin n

/-- Total number of entry indeterminates equals `n ^ 2` when `rD + rE = n`. -/
theorem card_pairVariable {rD rE n : ℕ} (h : rD + rE = n) :
    Fintype.card (PairVariable rD rE n) = n ^ 2 := by
  simp [PairVariable, h, pow_two]

/-- Symbolic determinant polynomial associated with a `PairMinorIndex`. -/
@[expose] noncomputable def pairMinorPolynomial {rD rE n : ℕ} :
    PairMinorIndex rD rE n → MvPolynomial (PairVariable rD rE n) ℤ
  | .inl ⟨_, row, col⟩ => symbolicMinor fun i j => (Sum.inl (row i), col j)
  | .inr ⟨_, row, col⟩ => symbolicMinor fun i j => (Sum.inr (row i), col j)

/-- Evaluated determinant of the minor indexed by `PairMinorIndex` in a commutative ring `R`. -/
@[expose] noncomputable def pairMinorValue {R : Type*} [CommRing R] {rD rE n : ℕ}
    (D : Matrix (Fin rD) (Fin n) R) (E : Matrix (Fin rE) (Fin n) R) :
    PairMinorIndex rD rE n → R
  | .inl ⟨_, row, col⟩ => (D.submatrix row col).det
  | .inr ⟨_, row, col⟩ => (E.submatrix row col).det

/-- Entry-wise valuation of `PairVariable` from matrices `D` and `E`. -/
@[expose] def pairValuation {R : Type*} {rD rE n : ℕ}
    (D : Matrix (Fin rD) (Fin n) R) (E : Matrix (Fin rE) (Fin n) R)
    (x : PairVariable rD rE n) : R :=
  Sum.elim (fun i => D i x.2) (fun i => E i x.2) x.1

/-- Evaluating `pairMinorPolynomial u` at `pairValuation D E` gives `pairMinorValue D E u`. -/
@[simp]
theorem eval_pairMinorPolynomial {R : Type*} [CommRing R] {rD rE n : ℕ}
    (D : Matrix (Fin rD) (Fin n) R) (E : Matrix (Fin rE) (Fin n) R)
    (u : PairMinorIndex rD rE n) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (pairValuation D E) (pairMinorPolynomial u) =
      pairMinorValue D E u := by
  rcases u with ⟨k, row, col⟩ | ⟨k, row, col⟩ <;> exact eval_symbolicMinor _ _

/-- Every minor polynomial of an `rD × n`, `rE × n` pair has total degree at most `n`. -/
theorem totalDegree_pairMinorPolynomial_le {rD rE n : ℕ} (u : PairMinorIndex rD rE n) :
    (pairMinorPolynomial u).totalDegree ≤ n := by
  rcases u with ⟨k, row, col⟩ | ⟨k, row, col⟩ <;>
    exact (totalDegree_symbolicMinor_le _).trans (Nat.le_of_lt_succ k.isLt)

/-- Every minor polynomial of an `rD × n`, `rE × n` pair has coefficient `ℓ₁` norm at most `n!`. -/
theorem coeffNorm1_pairMinorPolynomial_le {rD rE n : ℕ} (u : PairMinorIndex rD rE n) :
    MvPolynomial.coeffNorm1 (pairMinorPolynomial u) ≤ n.factorial := by
  rcases u with ⟨k, row, col⟩ | ⟨k, row, col⟩ <;>
    exact (coeffNorm1_symbolicMinor_le _).trans (Nat.factorial_le (Nat.le_of_lt_succ k.isLt))

end SymbolicMinors

section PolynomialCounting

/-- Cardinality upper bound for an injective family of bounded-degree, bounded-coefficient
integer multivariate polynomials. -/
theorem card_le_of_bounded_integer_polynomials {ι σ : Type*} [Fintype σ]
    (S : Finset ι) (p : ι → MvPolynomial σ ℤ) (D C : ℕ)
    (hdeg : ∀ i ∈ S, (p i).totalDegree ≤ D)
    (hcoeff : ∀ i ∈ S, ∀ m, ((p i).coeff m).natAbs ≤ C)
    (hinj : Set.InjOn p S) : S.card ≤ (2 * C + 1) ^ ((D + 1) ^ Fintype.card σ) := by
  classical
  let exponent (a : σ → Fin (D + 1)) : σ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (a j : ℕ))
  let encode (i : S) (a : σ → Fin (D + 1)) : Fin (2 * C + 1) :=
    let z := (p i).coeff (exponent a)
    ⟨(z + (C : ℤ)).toNat, by
      have hz := hcoeff i i.property (exponent a)
      change z.natAbs ≤ C at hz
      omega⟩
  have hencode : Function.Injective encode := by
    intro i j h
    apply Subtype.ext
    apply hinj i.property j.property
    ext m
    by_cases hm : ∀ k, m k ≤ D
    · let a : σ → Fin (D + 1) := fun k => ⟨m k, Nat.lt_succ_of_le (hm k)⟩
      have hexp : exponent a = m := by ext k; simp [exponent, a]
      have hz := congrArg Fin.val (congrFun h a)
      change ((p i).coeff (exponent a) + (C : ℤ)).toNat =
        ((p j).coeff (exponent a) + (C : ℤ)).toNat at hz
      rw [hexp] at hz
      have hi := hcoeff i i.property m
      have hj := hcoeff j j.property m
      omega
    · have hzero (k : S) : (p k).coeff m = 0 := by
        by_contra hne
        apply hm
        intro l
        exact ((MvPolynomial.monomial_le_degreeOf l (MvPolynomial.mem_support_iff.mpr hne)).trans
          ((p k).degreeOf_le_totalDegree l)).trans (hdeg k k.property)
      rw [hzero i, hzero j]
  simpa using Fintype.card_le_of_injective encode hencode

/-- Subset-sum-of-subset-products counting bound from degree and product-coefficient bounds. -/
theorem subset_product_count {ι σ R : Type*} [Fintype σ] [CommRing R]
    (J : Finset ι) (P : ι → MvPolynomial σ ℤ) (eval : MvPolynomial σ ℤ →+* R) (D Q : ℕ)
    (hdeg : ∀ i ∈ J, (P i).totalDegree ≤ D)
    (hcoeff : ∀ A ⊆ J, ∀ m, ((∏ i ∈ A, P i).coeff m).natAbs ≤ Q)
    (hinj : Set.InjOn (fun U : Finset (Finset ι) => ∑ A ∈ U, ∏ i ∈ A, eval (P i))
      (↑J.powerset.powerset : Set (Finset (Finset ι)))) :
    2 ^ (2 ^ J.card) ≤ (2 ^ (J.card + 1) * Q + 1) ^ ((D * J.card + 1) ^ Fintype.card σ) := by
  classical
  let polys (U : Finset (Finset ι)) := ∑ A ∈ U, ∏ i ∈ A, P i
  have hdeg' (U : Finset (Finset ι)) (hU : U ∈ J.powerset.powerset) :
      (polys U).totalDegree ≤ D * J.card := by
    refine MvPolynomial.totalDegree_finsetSum_le fun A hA => ?_
    have hAJ := Finset.mem_powerset.mp (Finset.mem_powerset.mp hU hA)
    calc
      _ ≤ ∑ i ∈ A, (P i).totalDegree := MvPolynomial.totalDegree_finsetProd A P
      _ ≤ ∑ _i ∈ A, D := Finset.sum_le_sum fun i hi => hdeg i (hAJ hi)
      _ = D * A.card := by simp [Nat.mul_comm]
      _ ≤ D * J.card := Nat.mul_le_mul_left _ (Finset.card_le_card hAJ)
  have hcoeff' (U : Finset (Finset ι)) (hU : U ∈ J.powerset.powerset) (m : σ →₀ ℕ) :
      ((polys U).coeff m).natAbs ≤ 2 ^ J.card * Q := by
    have hcard : U.card ≤ 2 ^ J.card := by
      simpa using Finset.card_le_card (Finset.mem_powerset.mp hU)
    have hterm (A) (hA : A ∈ U) : |(∏ i ∈ A, P i).coeff m| ≤ (Q : ℤ) := by
      have h := hcoeff A (Finset.mem_powerset.mp (Finset.mem_powerset.mp hU hA)) m
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    have htotal : |(polys U).coeff m| ≤ (U.card : ℤ) * Q := by
      unfold polys
      rw [MvPolynomial.coeff_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_sum hterm
    have htotal' : ((polys U).coeff m).natAbs ≤ U.card * Q := by
      rw [← Int.natCast_natAbs] at htotal
      exact_mod_cast htotal
    exact htotal'.trans (Nat.mul_le_mul_right Q hcard)
  have hpoly : Set.InjOn polys (↑J.powerset.powerset : Set (Finset (Finset ι))) := by
    intro U hU V hV heq
    apply hinj hU hV
    simpa [polys] using congrArg eval heq
  have h := card_le_of_bounded_integer_polynomials J.powerset.powerset polys _ _ hdeg' hcoeff' hpoly
  simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- Uniform degree and coefficient-mass bounds imply the subset-product counting inequality. -/
theorem subset_product_count_of_mass {ι σ R : Type*} [Fintype σ] [CommRing R]
    (J : Finset ι) (P : ι → MvPolynomial σ ℤ) (eval : MvPolynomial σ ℤ →+* R) (D M : ℕ)
    (hM : 0 < M) (hdeg : ∀ i ∈ J, (P i).totalDegree ≤ D)
    (hmass : ∀ i ∈ J, MvPolynomial.coeffNorm1 (P i) ≤ M)
    (hinj : Set.InjOn (fun U : Finset (Finset ι) => ∑ A ∈ U, ∏ i ∈ A, eval (P i))
      (↑J.powerset.powerset : Set (Finset (Finset ι)))) :
    2 ^ (2 ^ J.card) ≤ (2 ^ (J.card + 1) * M ^ J.card + 1) ^
      ((D * J.card + 1) ^ Fintype.card σ) := by
  apply subset_product_count J P eval D (M ^ J.card) hdeg _ hinj
  intro A hAJ m
  calc
    _ ≤ MvPolynomial.coeffNorm1 (∏ i ∈ A, P i) := MvPolynomial.natAbs_coeff_le_coeffNorm1 _ _
    _ ≤ ∏ i ∈ A, MvPolynomial.coeffNorm1 (P i) := MvPolynomial.coeffNorm1_prod_le ..
    _ ≤ ∏ _i ∈ A, M := Finset.prod_le_prod fun i hi => hmass i (hAJ hi)
    _ = M ^ A.card := by simp
    _ ≤ M ^ J.card := Nat.pow_le_pow_right hM (Finset.card_le_card hAJ)

/-- Specialization of the subset-product counting inequality to square minors of `(D, E)`. -/
theorem pairMinor_subset_product_count {R : Type*} [CommRing R] {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) R) (E : Matrix (Fin rE) (Fin N) R)
    (hrows : rD + rE = N) (J : Finset (PairMinorIndex rD rE N))
    (hinj : Set.InjOn (fun U : Finset (Finset (PairMinorIndex rD rE N)) =>
      ∑ A ∈ U, ∏ i ∈ A, pairMinorValue D E i) J.powerset.powerset) :
    2 ^ (2 ^ J.card) ≤ (2 ^ (J.card + 1) * N.factorial ^ J.card + 1) ^
      ((N * J.card + 1) ^ (N ^ 2)) := by
  rw [← card_pairVariable hrows]
  apply subset_product_count_of_mass J pairMinorPolynomial
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (pairValuation D E)) N N.factorial
    (Nat.factorial_pos N) (fun i _ => totalDegree_pairMinorPolynomial_le i)
    (fun i _ => coeffNorm1_pairMinorPolynomial_le i)
  simpa only [eval_pairMinorPolynomial] using hinj

end PolynomialCounting

section DoubleCountingBounds

/-- Integer-power form of the first logarithm of the subset-product counting inequality. -/
theorem two_pow_le_of_subset_product_count {N s : ℕ} (hN : 1 ≤ N) (hs : s ≤ (N + 1) ^ 6)
    (hcount : (2 : ℕ) ^ (2 ^ s) ≤
      (2 ^ (s + 1) * N.factorial ^ s + 1) ^ ((N * s + 1) ^ (N ^ 2))) :
    (2 : ℕ) ^ s ≤ (N + 1) ^ (7 * N ^ 2 + 8) := by
  have hfac : N.factorial ≤ 2 ^ (N ^ 2) := calc
    N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left N.lt_two_pow_self.le N
    _ = _ := by rw [← pow_mul, pow_two]
  have hD : 1 ≤ (N + 1) ^ 6 := pow_pos (Nat.succ_pos N) 6
  have hbase : 2 ^ (s + 1) * N.factorial ^ s + 1 ≤ 2 ^ ((N + 1) ^ 8) := by
    let k := s + 1 + N ^ 2 * s
    have hk : 2 ^ (s + 1) * N.factorial ^ s ≤ 2 ^ k := calc
      _ ≤ 2 ^ (s + 1) * (2 ^ (N ^ 2)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfac _)
      _ = _ := by rw [← pow_mul, ← pow_add]
    have hpos : 0 < 2 ^ k := by positivity
    have he : k + 1 ≤ (N + 1) ^ 6 * (N ^ 2 + 3) := by
      dsimp only [k]
      nlinarith [Nat.mul_le_mul_left (N ^ 2) hs]
    have hquad : N ^ 2 + 3 ≤ (N + 1) ^ 2 := by nlinarith
    calc
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ ((N + 1) ^ 6 * (N ^ 2 + 3)) := Nat.pow_le_pow_right (by decide) he
      _ ≤ 2 ^ ((N + 1) ^ 6 * (N + 1) ^ 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hquad)
      _ = _ := by rw [← pow_add]
  have hmon : N * s + 1 ≤ (N + 1) ^ 7 := by
    calc
      N * s + 1 ≤ N * (N + 1) ^ 6 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
      _ ≤ N * (N + 1) ^ 6 + (N + 1) ^ 6 := Nat.add_le_add_left hD _
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := hcount
    _ ≤ (2 ^ ((N + 1) ^ 8)) ^ ((N * s + 1) ^ (N ^ 2)) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ ((N + 1) ^ 8)) ^ (((N + 1) ^ 7) ^ (N ^ 2)) :=
      Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hmon _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.add_comm 8]

/-- Base-2 logarithmic cardinality bound for a family of size at most `(N + 1)^6`. -/
theorem log_bound_of_subset_product_count {N s : ℕ} (hN : 1 ≤ N) (hs : s ≤ (N + 1) ^ 6)
    (hcount : (2 : ℕ) ^ (2 ^ s) ≤
      (2 ^ (s + 1) * N.factorial ^ s + 1) ^ ((N * s + 1) ^ (N ^ 2))) :
    (s : ℝ) ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
  have h : (2 : ℝ) ^ s ≤ ((N : ℝ) + 1) ^ (7 * N ^ 2 + 8 : ℕ) := by
    exact_mod_cast two_pow_le_of_subset_product_count hN hs hcount
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hl

/-- The cutoff `(N + 1)^6` strictly dominates `(7 N^2 + 8) log₂(N + 1)`. -/
theorem log_bound_lt_cutoff (N : ℕ) :
    (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) < ((N : ℝ) + 1) ^ 6 := by
  have hr : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast N.lt_two_pow_self
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
  calc
    _ ≤ (7 * (N : ℝ) ^ 2 + 8) * N := mul_le_mul_of_nonneg_left hl (by positivity)
    _ < _ := by
      cases N with
      | zero => norm_num
      | succ n =>
        push_cast
        have hn : 0 ≤ (n : ℝ) := by positivity
        ring_nf
        nlinarith [show 0 ≤ (n : ℝ) ^ 3 by positivity, show 0 ≤ (n : ℝ) ^ 4 by positivity,
          show 0 ≤ (n : ℝ) ^ 5 by positivity, show 0 ≤ (n : ℝ) ^ 6 by positivity]

/-- Subset-counting up to the `(N + 1)^6` cutoff suffices to bound the full family cardinality. -/
theorem log_bound_of_subset_counts {ι : Type*} {N : ℕ} (hN : 1 ≤ N) (J : Finset ι)
    (hcount : ∀ t ⊆ J, t.card ≤ (N + 1) ^ 6 →
      (2 : ℕ) ^ (2 ^ t.card) ≤
        (2 ^ (t.card + 1) * N.factorial ^ t.card + 1) ^ ((N * t.card + 1) ^ (N ^ 2))) :
    (J.card : ℝ) ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
  have hcut : J.card < (N + 1) ^ 6 := by
    by_contra! hlarge
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hlarge
    have hsmall := log_bound_of_subset_product_count hN hcard.le (hcount t ht hcard.le)
    rw [hcard] at hsmall
    have hs : ((N : ℝ) + 1) ^ 6 ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
      exact_mod_cast hsmall
    exact (log_bound_lt_cutoff N).not_ge hs
  exact log_bound_of_subset_product_count hN hcut.le (hcount J (Finset.Subset.refl _) hcut.le)

/-- Proxy precision `2 ^ (-(100 (N + 1)^3 + 7))` loses at most `1/4` bit over `(N + 1)^6` terms. -/
theorem proxy_error_at_cutoff (N : ℕ) :
    4 * ((N : ℝ) + 1) ^ 6 * (1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ)) ≤ 1 := by
  have hlin : N + 1 ≤ 2 ^ N := N.lt_two_pow_self
  have hexp : 2 + N * 6 ≤ 100 * (N + 1) ^ 3 + 7 := by
    nlinarith [show 0 ≤ N ^ 3 by positivity, show 0 ≤ N ^ 2 by positivity]
  have hnat : 4 * (N + 1) ^ 6 ≤ 2 ^ (100 * (N + 1) ^ 3 + 7) := calc
    4 * (N + 1) ^ 6 ≤ 4 * (2 ^ N) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin _)
    _ = 2 ^ (2 + N * 6) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
  have hreal : 4 * ((N : ℝ) + 1) ^ 6 ≤ 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ) := by exact_mod_cast hnat
  rw [mul_one_div, div_le_one (by positivity)]
  exact hreal

end DoubleCountingBounds

section DissociationSeparation

/-- Distinct subset sums of the proxy logarithms `l` on `J` differ by strictly more than `2`. -/
@[expose] def IsDissociated {ι : Type*} (l : ι → ℝ) (J : Finset ι) : Prop :=
  ∀ A ⊆ J, ∀ B ⊆ J, A ≠ B → 2 < |(∑ i ∈ A, l i) - ∑ i ∈ B, l i|

/-- Downward monotonicity of `IsDissociated`. -/
theorem IsDissociated.mono {ι : Type*} {l : ι → ℝ} {I J : Finset ι}
    (h : IsDissociated l J) (hIJ : I ⊆ J) : IsDissociated l I :=
  fun A hA B hB hAB => h A (hA.trans hIJ) B (hB.trans hIJ) hAB

private theorem sum_on_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : s ⊆ t) (f : ι → ℝ) :
    (∑ i ∈ t, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_extend_by_zero s f]
  exact (Finset.sum_subset h fun i _ hi => by simp [hi]).symm

/-- Cancellation on `A ∩ B` bounds the difference of subset-sum errors by `|J| * η`. -/
theorem subsetSum_sub_error {ι : Type*} {J A B : Finset ι}
    (hA : A ⊆ J) (hB : B ⊆ J) (e : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (he : ∀ i ∈ J, |e i| ≤ η) :
    |(∑ i ∈ A, e i) - ∑ i ∈ B, e i| ≤ (J.card : ℝ) * η := by
  classical
  rw [← sum_on_subset hA e, ← sum_on_subset hB e, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ J, η := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h₁ : i ∈ A <;> by_cases h₂ : i ∈ B <;> simp [h₁, h₂, hη, he i hi]
    _ = _ := by simp

/-- Proxy dissociation with total error `|J| * η ≤ 1` leaves true-log separation `> 1`. -/
theorem IsDissociated.true_log_separation {ι : Type*}
    {l ell : ι → ℝ} {J : Finset ι} (hd : IsDissociated l J)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : (J.card : ℝ) * η ≤ 1)
    (herr : ∀ i ∈ J, |l i - ell i| ≤ η)
    {A B : Finset ι} (hA : A ⊆ J) (hB : B ⊆ J) (hne : A ≠ B) :
    1 < |(∑ i ∈ A, ell i) - ∑ i ∈ B, ell i| := by
  have he := (subsetSum_sub_error hA hB (fun i => l i - ell i) hη herr).trans hsmall
  have hd' := hd A hA B hB hne
  simp only [Finset.sum_sub_distrib] at he
  set p := (∑ i ∈ A, l i) - ∑ i ∈ B, l i
  set q := (∑ i ∈ A, ell i) - ∑ i ∈ B, ell i
  have he' : |p - q| ≤ 1 := by
    convert he using 2
    dsimp [p, q]
    ring
  have htriangle : |p| ≤ |p - q| + |q| := by simpa using abs_add_le (p - q) q
  change 2 < |p| at hd'
  linarith

private theorem factor_two_of_log_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.logb 2 x + 1 < Real.logb 2 y) : 2 * x < y := by
  apply (Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) hy).mp
  rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num)]
  linarith

/-- Distinct subset products on a dissociated family are separated by a strict factor of `2`. -/
theorem IsDissociated.subsetProduct_doubling {ι : Type*}
    {l x : ι → ℝ} {J : Finset ι} (hd : IsDissociated l J)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : (J.card : ℝ) * η ≤ 1)
    (hn : ∀ i ∈ J, x i ≠ 0) (herr : ∀ i ∈ J, |l i - Real.logb 2 (|x i|)| ≤ η)
    {A B : Finset ι} (hA : A ⊆ J) (hB : B ⊆ J) (hne : A ≠ B) :
    2 * |∏ i ∈ A, x i| < |∏ i ∈ B, x i| ∨
    2 * |∏ i ∈ B, x i| < |∏ i ∈ A, x i| := by
  have hsep := hd.true_log_separation hη hsmall herr hA hB hne
  simp only [Real.logb_abs] at hsep
  have hAn : ∀ i ∈ A, x i ≠ 0 := fun i hi => hn i (hA hi)
  have hBn : ∀ i ∈ B, x i ≠ 0 := fun i hi => hn i (hB hi)
  rw [← Real.logb_prod A x hAn, ← Real.logb_prod B x hBn] at hsep
  have hAp := abs_pos.mpr (Finset.prod_ne_zero_iff.mpr hAn)
  have hBp := abs_pos.mpr (Finset.prod_ne_zero_iff.mpr hBn)
  rcases lt_abs.mp hsep with h | h
  · right; apply factor_two_of_log_lt hBp hAp; simp only [Real.logb_abs]; linarith
  · left; apply factor_two_of_log_lt hAp hBp; simp only [Real.logb_abs]; linarith

private theorem sum_abs_lt_of_doubling {ι : Type*} (f : ι → ℝ) (s : Finset ι) :
    (∀ i ∈ s, f i ≠ 0) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * |f i| < |f j| ∨ 2 * |f j| < |f i|) →
    ∀ b : ℝ, 0 < b → (∀ i ∈ s, 2 * |f i| < b) → ∑ i ∈ s, |f i| < b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hn h b hb hu
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => |f i|) hs
      have hmpos : 0 < |f m| := abs_pos.mpr (hn m hm)
      have hlow (i) (hi : i ∈ s.erase m) : 2 * |f i| < |f m| := by
        obtain ⟨him, his⟩ := Finset.mem_erase.mp hi
        exact (h i his m hm him).resolve_right (by linarith [hmax i his])
      have hrest := ih (s.erase m) (Finset.erase_ssubset hm)
        (fun i hi => hn i (Finset.mem_of_mem_erase hi))
        (fun i hi j hj => h i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
        |f m| hmpos hlow
      rw [← Finset.sum_erase_add _ _ hm]
      linarith [hu m hm]
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using hb

private theorem sum_ne_zero_of_doubling {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hn : ∀ i ∈ s, f i ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * |f i| < |f j| ∨ 2 * |f j| < |f i|) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => |f i|) hs
  have hmpos : 0 < |f m| := abs_pos.mpr (hn m hm)
  have hrest := sum_abs_lt_of_doubling f (s.erase m)
    (fun i hi => hn i (Finset.mem_of_mem_erase hi))
    (fun i hi j hj => h i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
    |f m| hmpos (fun i hi => by
      obtain ⟨him, his⟩ := Finset.mem_erase.mp hi
      exact (h i his m hm him).resolve_right (by linarith [hmax i his]))
  intro hz
  have hcancel : ∑ i ∈ s.erase m, f i = -f m := by linarith [Finset.sum_erase_add s f hm]
  have htriangle := Finset.abs_sum_le_sum_abs f (s.erase m)
  rw [hcancel, abs_neg] at htriangle
  exact hrest.not_ge htriangle

/-- Pairwise factor-of-2 magnitude separation implies injectivity of signed subset sums. -/
theorem subsetSum_injOn_of_doubling {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hn : ∀ i ∈ s, f i ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * |f i| < |f j| ∨ 2 * |f j| < |f i|) :
    Set.InjOn (fun t : Finset ι => ∑ i ∈ t, f i) (↑s.powerset : Set (Finset ι)) := by
  classical
  intro a ha b hb heq
  have ha' := Finset.mem_powerset.mp ha
  have hb' := Finset.mem_powerset.mp hb
  let g (i : ι) := (if i ∈ a then f i else 0) - (if i ∈ b then f i else 0)
  let d := s.filter fun i => g i ≠ 0
  have hsum (t : Finset ι) (ht : t ⊆ s) :
      (∑ i ∈ s, if i ∈ t then f i else 0) = ∑ i ∈ t, f i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨ht hi, hi⟩⟩
  have hzero : ∑ i ∈ d, g i = 0 := calc
    _ = ∑ i ∈ s, g i := Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hd => by
      by_contra hgi
      exact hd (Finset.mem_filter.mpr ⟨hi, hgi⟩))
    _ = 0 := by simp [g, Finset.sum_sub_distrib, hsum a ha', hsum b hb', heq]
  have hneq (i) (hi : i ∈ d) : g i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hgabs (i) (hi : i ∈ d) : |g i| = |f i| := by
    have hgi := hneq i hi
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all [g]
  have hg0 (i) (hi : i ∈ s) : g i = 0 := by
    by_contra hgi
    have hd : d.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    apply sum_ne_zero_of_doubling d g hd hneq _ hzero
    intro j hj k hk hjk
    simpa only [hgabs j hj, hgabs k hk] using
      h j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk
  ext i
  constructor
  · intro hai
    by_contra hbi
    simpa [g, hai, hbi, hn i (ha' hai)] using hg0 i (ha' hai)
  · intro hbi
    by_contra hai
    simpa [g, hai, hbi, hn i (hb' hbi)] using hg0 i (hb' hbi)

/-- All sums of distinct subset products are distinct for a dissociated family of proxy logs. -/
theorem dissociated_subsetProduct_subsetSum_injOn {ι : Type*}
    {l x : ι → ℝ} {J : Finset ι} (hd : IsDissociated l J)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : (J.card : ℝ) * η ≤ 1)
    (hn : ∀ i ∈ J, x i ≠ 0) (herr : ∀ i ∈ J, |l i - Real.logb 2 (|x i|)| ≤ η) :
    Set.InjOn (fun U : Finset (Finset ι) => ∑ A ∈ U, ∏ i ∈ A, x i)
      (↑J.powerset.powerset : Set (Finset (Finset ι))) := by
  classical
  apply subsetSum_injOn_of_doubling J.powerset (fun A => ∏ i ∈ A, x i)
  · exact fun A hA => Finset.prod_ne_zero_iff.mpr fun i hi => hn i (Finset.mem_powerset.mp hA hi)
  · exact fun A hA B hB => hd.subsetProduct_doubling hη hsmall hn herr
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)

end DissociationSeparation

section MinorCardBound

variable {R : Type*} [CommRing R] {rD rE N : ℕ}

/-- Subtype of square minors of `(D, E)` with nonzero determinant. -/
abbrev NonzeroPairMinor (D : Matrix (Fin rD) (Fin N) R) (E : Matrix (Fin rE) (Fin N) R) :=
  {u : PairMinorIndex rD rE N // pairMinorValue D E u ≠ 0}

/-- `NonzeroPairMinor D E` is always finite. -/
theorem finite_nonzeroPairMinor (D : Matrix (Fin rD) (Fin N) R)
    (E : Matrix (Fin rE) (Fin N) R) : Finite (NonzeroPairMinor D E) := by
  classical
  infer_instance

/-- Lemma 3.1 of [OpenAI2026StronglyPolynomialLP]: any dissociated family of nonzero minors of
`(D, E)` (`rD + rE = N`) has cardinality at most `(7 N² + 8) log₂(N + 1)`. -/
theorem dissociated_minor_card_le {ι : Type*}
    (D : Matrix (Fin rD) (Fin N) R) (E : Matrix (Fin rE) (Fin N) R)
    (hN : 1 ≤ N) (hrows : rD + rE = N) (v : R →+* ℝ)
    (minor : ι → PairMinorIndex rD rE N) (J : Finset ι) (l : ι → ℝ)
    (hn : ∀ i ∈ J, v (pairMinorValue D E (minor i)) ≠ 0)
    (herr : ∀ i ∈ J, |l i - Real.logb 2 (|v (pairMinorValue D E (minor i))|)| ≤
      1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ))
    (hd : IsDissociated l J) :
    (J.card : ℝ) ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
  classical
  apply log_bound_of_subset_counts hN J
  intro t ht hcard
  let η : ℝ := 1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hc : (t.card : ℝ) ≤ ((N : ℝ) + 1) ^ 6 := by exact_mod_cast hcard
  have hsmall : (t.card : ℝ) * η ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_right hc hη
    have h₂ : 4 * ((N : ℝ) + 1) ^ 6 * η ≤ 1 := proxy_error_at_cutoff N
    have h₃ : 0 ≤ ((N : ℝ) + 1) ^ 6 * η := mul_nonneg (by positivity) hη
    linarith
  have hi := dissociated_subsetProduct_subsetSum_injOn (hd.mono ht) hη hsmall
    (fun i hit => hn i (ht hit)) (fun i hit => herr i (ht hit))
  rw [← card_pairVariable hrows]
  let ev := v.comp (MvPolynomial.eval₂Hom (Int.castRingHom R) (pairValuation D E))
  apply subset_product_count_of_mass t (fun i => pairMinorPolynomial (minor i)) ev N N.factorial
    (Nat.factorial_pos N) (fun i _ => totalDegree_pairMinorPolynomial_le (minor i))
    (fun i _ => coeffNorm1_pairMinorPolynomial_le (minor i))
  simpa only [ev, RingHom.comp_apply, eval_pairMinorPolynomial] using hi

/-- Intrinsic subtype form of Lemma 3.1 on `NonzeroPairMinor D E`. -/
theorem dissociated_nonzeroPairMinor_card_le
    (D : Matrix (Fin rD) (Fin N) R) (E : Matrix (Fin rE) (Fin N) R)
    (hN : 1 ≤ N) (hrows : rD + rE = N) (v : R →+* ℝ) (hv : Function.Injective v)
    (J : Finset (NonzeroPairMinor D E)) (l : NonzeroPairMinor D E → ℝ)
    (herr : ∀ i ∈ J, |l i - Real.logb 2 (|v (pairMinorValue D E i.val)|)| ≤
      1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ))
    (hd : IsDissociated l J) :
    (J.card : ℝ) ≤ (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
  apply dissociated_minor_card_le D E hN hrows v Subtype.val J l _ herr hd
  intro i _
  exact fun h => i.property (hv (h.trans v.map_zero.symm))

end MinorCardBound

section MinorOrdering

/-- Flat natural-number key for a square minor: size followed by paired row/column coordinates. -/
@[expose] def squareMinorKey {m n : ℕ} : SquareMinorIndex m n → List ℕ
  | ⟨k, rows, cols⟩ => k.val :: List.ofFn (fun j => Nat.pair (rows j).val (cols j).val)

private theorem squareMinorKey_injective {m n : ℕ} :
    Function.Injective (@squareMinorKey m n) := by
  rintro ⟨k, r, c⟩ ⟨l, t, d⟩ h
  obtain ⟨hk, hrest⟩ := List.cons.inj h
  obtain rfl := Fin.ext hk
  have hp := List.ofFn_injective hrest
  have he (j : Fin k.val) : (r j).val = (t j).val ∧ (c j).val = (d j).val :=
    Nat.pair_eq_pair.mp (congrFun hp j)
  have hr : r = t := DFunLike.ext _ _ fun j => Fin.ext (he j).1
  have hc : c = d := DFunLike.ext _ _ fun j => Fin.ext (he j).2
  rw [hr, hc]

/-- Flat natural-number key for `PairMinorIndex`, prefixing `0` for `D` and `1` for `E`. -/
@[expose] def pairMinorKey {rD rE n : ℕ} : PairMinorIndex rD rE n → List ℕ
  | .inl u => 0 :: squareMinorKey u
  | .inr u => 1 :: squareMinorKey u

/-- `pairMinorKey` is injective. -/
theorem pairMinorKey_injective {rD rE n : ℕ} : Function.Injective (@pairMinorKey rD rE n) := by
  rintro (u | u) (v | v) h
  · exact congrArg Sum.inl (squareMinorKey_injective (List.cons.inj h).2)
  · exact (Nat.zero_ne_one (List.cons.inj h).1).elim
  · exact (Nat.one_ne_zero (List.cons.inj h).1).elim
  · exact congrArg Sum.inr (squareMinorKey_injective (List.cons.inj h).2)

/-- Computable lexicographic linear order on `PairMinorIndex` pulled back along `pairMinorKey`. -/
instance pairMinorIndexLinearOrder (rD rE n : ℕ) : LinearOrder (PairMinorIndex rD rE n) :=
  LinearOrder.lift' pairMinorKey pairMinorKey_injective

@[simp, scoped grind =]
theorem pairMinor_le_iff_keys_le {rD rE n : ℕ} (u v : PairMinorIndex rD rE n) :
    u ≤ v ↔ pairMinorKey u ≤ pairMinorKey v := Iff.rfl

/-- Key length is bounded by `n + 2`. -/
theorem pairMinorKey_length_le {rD rE n : ℕ} (u : PairMinorIndex rD rE n) :
    (pairMinorKey u).length ≤ n + 2 := by
  cases u with
  | inl v => simp [pairMinorKey, squareMinorKey]; omega
  | inr v => simp [pairMinorKey, squareMinorKey]; omega

private theorem squareKey_entry_le {m n : ℕ} (hm : m ≤ n) (u : SquareMinorIndex m n)
    {x : ℕ} (hx : x ∈ squareMinorKey u) : x ≤ (n + 1) ^ 2 := by
  obtain ⟨k, r, c⟩ := u
  rcases List.mem_cons.mp hx with he | tail
  · change x = k.val at he
    rw [he]
    have hk := k.isLt
    nlinarith
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp tail
    refine (Nat.pair_lt_max_add_one_sq _ _).le.trans (Nat.pow_le_pow_left ?_ 2)
    exact Nat.succ_le_succ (max_le ((r j).isLt.le.trans hm) (c j).isLt.le)

/-- Every entry in `pairMinorKey u` is at most `(n + 1) ^ 2` when `rD + rE = n`. -/
theorem pairMinorKey_entry_le {rD rE n : ℕ} (hrows : rD + rE = n) (u : PairMinorIndex rD rE n)
    {x : ℕ} (hx : x ∈ pairMinorKey u) : x ≤ (n + 1) ^ 2 := by
  rcases u with u | u
  · rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.zero_le _
    · exact squareKey_entry_le (by omega) u ht
  · rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.one_le_pow _ _ (by omega)
    · exact squareKey_entry_le (by omega) u ht

private theorem keyBits_le_length (L : List ℕ) (b : ℕ) (h : ∀ x ∈ L, x ≤ b) :
    (L.map (fun x => x.log2 + 1)).sum ≤ L.length * (b + 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := Nat.add_le_add_right (a.log2_le_self.trans (h a List.mem_cons_self)) 1
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha ht

/-- Polynomial bit-length bound `(n + 2) * ((n + 1)^2 + 1)` on canonical minor keys. -/
theorem pairMinorKey_bits_le {rD rE n : ℕ} (hrows : rD + rE = n) (u : PairMinorIndex rD rE n) :
    ((pairMinorKey u).map (fun x => x.log2 + 1)).sum ≤ (n + 2) * ((n + 1) ^ 2 + 1) :=
  (keyBits_le_length _ _ fun _ h => pairMinorKey_entry_le hrows u h).trans
    (Nat.mul_le_mul_right _ (pairMinorKey_length_le u))

end MinorOrdering

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
