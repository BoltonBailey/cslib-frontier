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
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# Minimal polynomials in a given finite field

Let `L` be a finite field containing `F`. The tower law restricts which degrees can
occur among the minimal polynomials over `F` of elements of `L`. Conversely, embedding
the field obtained by adjoining a root realizes every admissible polynomial.

## Main results

* `Cslib.mem_range_minpoly_iff` characterizes the image of the minimal polynomial map.
* `Cslib.card_filter_minpoly_eq` counts the elements in each nonempty fibre.

## References

* [Roth2006], §7.1, Proposition 7.9, p. 222. Roth defines the minimal polynomial as
  the product over the distinct conjugates. By Propositions 7.3–7.5 this is the monic
  irreducible annihilator used here.
* The reverse implication adapts the quotient embedding from
  `Irreducible.exists_aeval_eq_zero_of_natDegree_dvd_finrank` in
  TauCeti/FieldTheory/Finite/Irreducible.lean at
  `0e9d92a3853f25ee45d1b1d8c857c001e078f638` (Apache 2.0).
-/

public section

namespace Cslib

open Polynomial Module

/-- The minimal polynomials over `F` of elements of the finite field `L` are
precisely the monic irreducibles whose degree divides the extension degree. -/
theorem mem_range_minpoly_iff {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {p : F[X]} : p ∈ Set.range (minpoly F : L → F[X]) ↔
      p.Monic ∧ Irreducible p ∧ p.natDegree ∣ finrank F L := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : IsIntegral F x := .of_finite F x
    exact ⟨minpoly.monic hx, minpoly.irreducible hx, minpoly.degree_dvd hx⟩
  · rintro ⟨hm, hi, hd⟩
    have : Fact (Irreducible p) := ⟨hi⟩
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := AdjoinRoot p)
      (L := L) (finrank_quotient_span_eq_natDegree.dvd.trans hd)
    exact ⟨f (AdjoinRoot.root p),
      (minpoly.eq_of_irreducible_of_monic hi (AdjoinRoot.aeval_algHom_eq_zero p f) hm).symm⟩

/-- Each nonempty fibre of the minimal polynomial map in a finite field contains as many
elements as the degree of the polynomial. -/
theorem card_filter_minpoly_eq {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
    [DecidableEq F[X]] (x : L) :
    (Finset.univ.filter fun y : L => minpoly F y = minpoly F x).card =
      (minpoly F x).natDegree := by
  have hfiber : (Finset.univ.filter fun α : L => minpoly F α = minpoly F x) =
      ((minpoly F x).rootSet L).toFinset := by
    ext y
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y), Set.mem_toFinset,
      ← isConjRoot_iff_mem_minpoly_rootSet (.of_finite F x), isConjRoot_def, eq_comm]
  rw [hfiber, Set.toFinset_card, card_rootSet_eq_natDegree
    (Algebra.IsSeparable.isSeparable F x) (Normal.splits inferInstance x)]

end Cslib
