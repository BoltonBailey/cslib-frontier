/-
Copyright (c) 2026 The Tau Ceti contributors, Samuel Schlesinger, Brandon Weeks.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.FieldTheory.Finite.MinpolyRange
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Counting monic primitive polynomials

A primitive element has full degree. Taking minimal polynomials partitions the generators
of the multiplicative group into fibres of that degree, one for each monic primitive
polynomial. The count uses the totient of the group order.

## Main definitions

* `IsPrimitivePolynomial` tests monicity, irreducibility and the order of the quotient root.

## Main results

* `isPrimitivePolynomial_iff_exists_minpoly_eq` identifies the image in a finite field.
* `totient_eq_mul_ncard_isPrimitivePolynomial` counts the polynomials in each positive degree.

## References

* [Roth2006], Proposition 7.17 and Theorem 7.18, pp. 228–229. Both statements
  concern monic polynomials, so monicity is part of the predicate. The formula is
  cross-multiplied by the positive degree.
* Adapted `Polynomial.IsPrimitivePolynomial`, `isPrimitivePolynomial_iff_orderOf_eq`,
  `isPrimitivePolynomial_iff_exists_minpoly_eq`, `card_filter_minpoly_eq`,
  `totient_eq_finrank_mul_ncard_isPrimitivePolynomial` and
  `totient_eq_mul_ncard_isPrimitivePolynomial` from
  TauCeti/FieldTheory/Finite/PrimitivePolynomial/Basic.lean at
  `0e9d92a3853f25ee45d1b1d8c857c001e078f638`. The degree argument uses divisibility
  of root orders. The restricted fibre count is now a step in the proof of
  `count_in_extension`, using the unrestricted count from `MinpolyRange`.
  The Tau Ceti contributors released the source under Apache 2.0.
-/

public section

namespace Cslib

open Polynomial Module Finset

variable {F : Type*} [Field F] {p : F[X]}

/-- A monic irreducible over a finite field whose quotient root generates the multiplicative
group. Writing the order plus one rules out infinite fields, whose natural cardinal is zero.
This differs from `Polynomial.IsPrimitive`, which concerns common factors of coefficients. -/
structure IsPrimitivePolynomial (p : F[X]) : Prop where
  /-- We count the monic representative of each associate class. -/
  monic : p.Monic
  /-- The quotient by the polynomial is a field. -/
  irreducible : Irreducible p
  /-- The class of X generates the multiplicative group of the quotient. -/
  orderOf_root_add_one : orderOf (AdjoinRoot.root p) + 1 = Nat.card F ^ p.natDegree

/-- For a monic irreducible over a finite field, the order test works at any root in
any nontrivial algebra, even when multiplication is noncommutative. -/
theorem isPrimitivePolynomial_iff_orderOf_eq [Finite F] {L : Type*} [Ring L] [Nontrivial L]
    [Algebra F L] {x : L} (hx : aeval x p = 0) :
    IsPrimitivePolynomial p ↔
      p.Monic ∧ Irreducible p ∧ orderOf x = Nat.card F ^ p.natDegree - 1 := by
  rw [eq_tsub_iff_add_eq_of_le (pow_pos Nat.card_pos _)]
  constructor
  · intro hp
    exact ⟨hp.monic, hp.irreducible,
      by rw [orderOf_eq_orderOf_root hp.irreducible hx, hp.orderOf_root_add_one]⟩
  · rintro ⟨hm, hi, ho⟩
    exact ⟨hm, hi, by rwa [orderOf_eq_orderOf_root hi hx] at ho⟩

/-- In a finite field `L` extending `F`, the monic primitive polynomials of full degree are
exactly the minimal polynomials of generators of the multiplicative group. -/
theorem isPrimitivePolynomial_iff_exists_minpoly_eq (L : Type*) [Field L] [Algebra F L]
    [Finite L] : IsPrimitivePolynomial p ∧ p.natDegree = finrank F L ↔
      ∃ x : L, orderOf x = Nat.card L - 1 ∧ minpoly F x = p := by
  have : Finite F := Finite.of_injective _ (algebraMap F L).injective
  have : FiniteDimensional F L := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F)]
  constructor
  · rintro ⟨⟨hm, hi, ho⟩, hd⟩
    obtain ⟨x, rfl⟩ := (mem_range_minpoly_iff (L := L)).mpr ⟨hm, hi, hd.dvd⟩
    refine ⟨x, ?_, rfl⟩
    rw [orderOf_eq_orderOf_root hi (minpoly.aeval F x), ← hd, ← ho, Nat.add_sub_cancel]
  · rintro ⟨x, ho, rfl⟩
    have hx : IsIntegral F x := .of_finite F x
    have hi := minpoly.irreducible hx
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [orderOf_zero] at ho
      exact (Nat.sub_pos_of_lt (Nat.one_lt_pow finrank_pos.ne' hq)).ne ho
    have hd : (minpoly F x).natDegree = finrank F L := by
      apply Nat.dvd_antisymm (minpoly.degree_dvd hx)
      rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hq, ← ho]
      have := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact (natDegree_dvd_iff_orderOf_dvd hi (minpoly.aeval F x) hx0).mp dvd_rfl
    exact ⟨(isPrimitivePolynomial_iff_orderOf_eq (minpoly.aeval F x)).mpr
      ⟨minpoly.monic hx, hi, by rw [ho, hd]⟩, hd⟩

private theorem count_in_extension (F L : Type*) [Field F] [Field L] [Finite L]
    [Algebra F L] :
    (Nat.card L - 1).totient =
      finrank F L * {p : F[X] | IsPrimitivePolynomial p ∧ p.natDegree = finrank F L}.ncard := by
  classical
  let := Fintype.ofFinite L
  let n := Nat.card L - 1
  have hn : 0 < n := Nat.sub_pos_of_lt Finite.one_lt_card
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hζ : IsPrimitiveRoot (u : L) n := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hu, Nat.card_units]
  have hmem (x : L) : x ∈ primitiveRoots n L ↔ orderOf x = n :=
    (mem_primitiveRoots hn).trans IsPrimitiveRoot.iff_orderOf
  have himage : {p : F[X] | IsPrimitivePolynomial p ∧ p.natDegree = finrank F L} =
      ((primitiveRoots n L).image (minpoly F) : Set F[X]) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hmem,
      isPrimitivePolynomial_iff_exists_minpoly_eq L, n]
  rw [← hζ.card_primitiveRoots, himage, Set.ncard_coe_finset,
    card_eq_sum_card_image (minpoly F), mul_comm]
  refine (sum_congr rfl fun p hp => ?_).trans (sum_const_nat fun _ _ => rfl)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  have ho := (hmem x).mp hx
  obtain ⟨hp, hd⟩ := (isPrimitivePolynomial_iff_exists_minpoly_eq (F := F) L).mpr ⟨x, ho, rfl⟩
  have hf : {y ∈ primitiveRoots n L | minpoly F y = minpoly F x} =
      {y ∈ (univ : Finset L) | minpoly F y = minpoly F x} := by
    ext y
    rw [mem_filter, hmem, mem_filter, and_iff_right (mem_univ y), and_iff_right_iff_imp]
    intro hy
    rw [orderOf_eq_orderOf_root hp.irreducible (hy ▸ minpoly.aeval F y),
      ← orderOf_eq_orderOf_root hp.irreducible (minpoly.aeval F x), ho]
  rw [hf, card_filter_minpoly_eq, hd]

/-- The number of monic primitive polynomials of positive degree `r` over a field of
size `q`, multiplied by `r`, is Euler's totient of `q ^ r - 1`. -/
theorem totient_eq_mul_ncard_isPrimitivePolynomial (F : Type*) [Field F] [Finite F]
    {r : ℕ} (hr : 0 < r) :
    (Nat.card F ^ r - 1).totient =
      r * {p : F[X] | IsPrimitivePolynomial p ∧ p.natDegree = r}.ncard := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero r := ⟨hr.ne'⟩
  simpa only [FiniteField.finrank_extension, FiniteField.natCard_extension] using
    count_in_extension F (FiniteField.Extension F (ringChar F) r)

-- Truncated subtraction in the definition would incorrectly admit X over an infinite field.
private example {K : Type*} [Field K] [Infinite K] : ¬ IsPrimitivePolynomial (X : K[X]) := by
  rintro ⟨_, _, h⟩
  simp [Nat.card_eq_zero_of_infinite] at h

end Cslib
