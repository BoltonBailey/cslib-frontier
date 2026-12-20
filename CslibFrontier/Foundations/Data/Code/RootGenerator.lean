/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Generator polynomial of a code with prescribed roots

Prescribing a root forces all its conjugates. Forming a finite set of minimal polynomials
before taking their product counts each conjugacy class exactly once.

## Main definitions

* `rootGenerator` takes the product of distinct minimal polynomials.
  Use `rootGenerator_eq_prod` with any choice of decidable equality.

## Main results

* `rootGenerator_monic` needs integrality only at the prescribed points.
* `rootGenerator_dvd_X_pow_sub_one` handles prescribed roots of unity.
* `natDegree_rootGenerator_le` bounds the degree by the number of classes
  times the extension degree.

* `rootGenerator_dvd_iff` identifies divisibility with vanishing at the prescribed roots.
* `aeval_rootGenerator_eq_zero_iff` describes the full set of roots in the extension.
* `rootGenerator_rootSet` reconstructs a monic separable polynomial from its roots.
* `exists_rootGenerator_eq` selects a set of roots with no repeated conjugacy class.
* `natDegree_rootGenerator` sums the degrees over the distinct minimal polynomials.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §§8.3–8.4, pp. 248–251][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial

variable (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] (s : Finset E)

open scoped Classical in
/-- Product of the distinct minimal polynomials over `F` of the elements of `s`.
For an algebraic extension, these factors are indexed by the conjugacy classes meeting
`s` since `IsConjRoot F x y` means equality of their minimal polynomials. -/
noncomputable def rootGenerator : F[X] := ∏ p ∈ s.image (minpoly F), p

/-- The defining product, using the caller's decidable equality on the base field. -/
theorem rootGenerator_eq_prod [dec : DecidableEq F] :
    rootGenerator F s = ∏ p ∈ s.image (minpoly F), p := by
  cases Subsingleton.elim (Classical.typeDecidableEq F) dec
  rfl

private theorem monic_of_mem_minpoly_image [DecidableEq F] (hs : ∀ x ∈ s, IsIntegral F x)
    (p : F[X]) (hp : p ∈ s.image (minpoly F)) : p.Monic := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact minpoly.monic (hs x hx)

/-- The generator is monic when all prescribed points are integral, including for
the empty set. The ambient extension may contain transcendental elements. -/
theorem rootGenerator_monic (hs : ∀ x ∈ s, IsIntegral F x) : (rootGenerator F s).Monic := by
  classical
  rw [rootGenerator_eq_prod]
  exact monic_prod_of_monic _ _ (monic_of_mem_minpoly_image F s hs)

/-- Each conjugacy class contributes its degree once to the generator degree. -/
theorem natDegree_rootGenerator [DecidableEq F] (hs : ∀ x ∈ s, IsIntegral F x) :
    (rootGenerator F s).natDegree = ∑ p ∈ s.image (minpoly F), p.natDegree := by
  rw [rootGenerator_eq_prod]
  exact natDegree_prod_of_monic _ _ (monic_of_mem_minpoly_image F s hs)

open scoped Classical in
private theorem pairwise_minpoly_image (hs : ∀ x ∈ s, IsIntegral F x) :
    (s.image (minpoly F) : Set F[X]).Pairwise IsCoprime := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  apply (minpoly.irreducible (hs x hx)).coprime_iff_not_dvd.mpr
  exact fun h => hab (isConjRoot_of_aeval_eq_zero (hs y hy)
    (minpoly.dvd_iff.mp h)).symm

variable {F} in
/-- A polynomial over the base field vanishes at the prescribed roots exactly when
the generator divides it. If a prescribed point is transcendental, the generator is zero
and only the zero polynomial vanishes there. -/
theorem rootGenerator_dvd_iff (p : F[X]) :
    rootGenerator F s ∣ p ↔ ∀ x ∈ s, aeval x p = 0 := by
  classical
  constructor
  · intro hp x hx
    exact minpoly.dvd_iff.mp ((Finset.dvd_prod_of_mem id (Finset.mem_image_of_mem
      (minpoly F) hx)).trans hp)
  · intro hp
    by_cases hz : p = 0
    · rw [hz]
      exact dvd_zero _
    have hs (x) (hx : x ∈ s) : IsIntegral F x :=
      IsAlgebraic.isIntegral ⟨p, hz, hp x hx⟩
    refine Finset.prod_dvd_of_coprime (s := id) (pairwise_minpoly_image F s hs) ?_
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact minpoly.dvd_iff.mpr (hp x hx)

/-- A set of `n`th roots of unity gives a divisor of `X ^ n - 1`. -/
theorem rootGenerator_dvd_X_pow_sub_one {s : Finset E} {n : ℕ} (h : ∀ x ∈ s, x ^ n = 1) :
    rootGenerator F s ∣ X ^ n - 1 := by
  rw [rootGenerator_dvd_iff]
  intro x hx
  simp [h x hx]

/-- The generator has as roots precisely the conjugates of the prescribed elements. -/
theorem aeval_rootGenerator_eq_zero_iff (hs : ∀ x ∈ s, IsIntegral F x) (y : E) :
    aeval y (rootGenerator F s) = 0 ↔ ∃ x ∈ s, IsConjRoot F x y := by
  classical
  rw [rootGenerator_eq_prod]
  simp only [map_prod, Finset.prod_eq_zero_iff, Finset.exists_mem_image]
  exact exists_congr fun x => and_congr_right fun hx =>
    (isConjRoot_iff_aeval_eq_zero (hs x hx)).symm

/-- A monic separable polynomial is recovered from its roots in any field extension
in which it splits. In [Roth2006], §8.3, pp. 248–249, the polynomial generates a cyclic code
and separability follows from the code length being prime to the characteristic. -/
theorem rootGenerator_rootSet {g : F[X]} (hg : g.Monic) (hsep : g.Separable)
    (hsplit : (g.map (algebraMap F E)).Splits) :
    rootGenerator F (g.rootSet E).toFinset = g := by
  have hs (x) (hx : x ∈ (g.rootSet E).toFinset) : IsIntegral F x :=
    (isAlgebraic_of_mem_rootSet (Set.mem_toFinset.mp hx)).isIntegral
  have hm := rootGenerator_monic F _ hs
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hm hg
  · simp [rootGenerator_dvd_iff, mem_rootSet_of_ne hg.ne_zero]
  · rw [← card_rootSet_eq_natDegree hsep hsplit, ← Set.toFinset_card,
      ← Set.ncard_eq_toFinset_card']
    refine le_trans (Set.ncard_le_ncard ?_) (ncard_rootSet_le _ E)
    intro x hx
    rw [mem_rootSet_of_ne hm.ne_zero]
    exact (rootGenerator_dvd_iff _ _).mp (dvd_refl _) x (Set.mem_toFinset.mpr hx)

/-- To recover a monic separable polynomial, one root from each conjugacy class
suffices. The selected roots have distinct minimal polynomials. In particular, the
expanded parity checks in [Roth2006], §8.3, p. 249 need only one block per class. -/
theorem exists_rootGenerator_eq {g : F[X]} (hg : g.Monic) (hsep : g.Separable)
    (hsplit : (g.map (algebraMap F E)).Splits) :
    ∃ s : Finset E, (s : Set E) ⊆ g.rootSet E ∧ Set.InjOn (minpoly F) (s : Set E) ∧
      rootGenerator F s = g := by
  classical
  obtain ⟨s, hs, hi, he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := (minpoly F : E → F[X])) (g.rootSet E) ((g.rootSet E).toFinset.image (minpoly F)) (by
      simp [Set.SurjOn])
  refine ⟨s, hs, hi, Eq.trans ?_ (rootGenerator_rootSet F hg hsep hsplit)⟩
  unfold rootGenerator
  rw [he]

/-- In an extension of degree `m`, each conjugacy class costs at most `m` dimensions. -/
theorem natDegree_rootGenerator_le [FiniteDimensional F E] [DecidableEq F] :
    (rootGenerator F s).natDegree ≤ (s.image (minpoly F)).card * Module.finrank F E := by
  rw [natDegree_rootGenerator F s (fun x _ => Algebra.IsIntegral.isIntegral x), ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  exact minpoly.natDegree_le x

end Cslib.Code
