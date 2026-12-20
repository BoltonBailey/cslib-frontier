/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartJacobian
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Standard projective chart coordinates form a transcendence basis

## Main definitions

`Cslib.ForMathlib.MvPolynomial.chartCoordinates` inverts the pivot and divides each other coordinate
by it.

## Main results

`Cslib.ForMathlib.MvPolynomial.chartCoordinates_involution` recovers the original coordinates on the
overlap. The finite sets of coordinates containing the pivot have the same algebraic rank after the
change. Thus `Cslib.ForMathlib.MvPolynomial.algebraicIndependent_chartCoordinates` and
`Cslib.ForMathlib.MvPolynomial.isTranscendenceBasis_chartCoordinates` hold for arbitrary index
types.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {k F I : Type*} [CommRing k] [Field F] [Algebra k F] [DecidableEq I]

/-- Evaluate the coordinate fractions in the chart with pivot `a`. -/
@[expose] noncomputable def chartCoordinates (a : I) (x : I → F) (i : I) : F :=
  eval x (chartNumerator (some a) i) / eval x (chartDenominator (some a))

theorem chartCoordinates_apply (a : I) (x : I → F) (i : I) :
    chartCoordinates a x i = (if i = a then 1 else x i) / x a := by
  simp [chartCoordinates, chartNumerator, chartDenominator, apply_ite (eval x), eq_comm]

/-- Changing the pivot twice recovers the coordinates on the overlap. -/
theorem chartCoordinates_involution (a : I) (x : I → F) (ha : x a ≠ 0) :
    chartCoordinates a (chartCoordinates a x) = x := by
  funext i
  by_cases hi : i = a <;> simp [chartCoordinates_apply, hi, ha]

open Algebra Set

private theorem isAlgebraic_of_chart (a : I) (x : I → F) (ha : x a ≠ 0)
    {S : Subalgebra k F} (i : I) (hp : chartCoordinates a x a ∈ S)
    (hi : chartCoordinates a x i ∈ S) : IsAlgebraic S (x i) := by
  have hn : (if i = a then 1 else chartCoordinates a x i) ∈ S := by
    split
    · exact S.one_mem
    · exact hi
  have he := congrFun (chartCoordinates_involution a x ha) i
  rw [← he, chartCoordinates_apply, div_eq_mul_inv]
  exact (isAlgebraic_algebraMap (⟨_, hn⟩ : S)).mul
    (isAlgebraic_algebraMap (⟨_, hp⟩ : S)).inv

/-- Changing the pivot preserves algebraic independence, even for infinitely many coordinates. -/
theorem algebraicIndependent_chartCoordinates (a : I) (x : I → F)
    (hx : AlgebraicIndependent k x) : AlgebraicIndependent k (chartCoordinates a x) := by
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr hx.algebraMap_injective
  have : IsDomain k := IsDomain.of_faithfulSMul k F
  let y := chartCoordinates a x
  let M := AlgebraicIndependent.matroid k F
  apply algebraicIndependent_of_finite_type
  intro t ht
  let s := insert a t
  have hs : s.Finite := ht.insert a
  have hspan : x '' s ⊆ M.closure (y '' s) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, hi, rfl⟩
    exact isAlgebraic_of_chart a x (hx.ne_zero a) i
      (subset_adjoin (mem_image_of_mem y (mem_insert a t)))
      (subset_adjoin (mem_image_of_mem y hi))
  have hind : M.Indep (x '' s) :=
    AlgebraicIndependent.image (s := s) (f := x) (hx.comp _ Subtype.val_injective)
  have hr : s.encard ≤ M.eRk (y '' s) := by
    have h := M.eRk_mono hspan
    rwa [hind.eRk_eq_encard, hx.injective.injOn.encard_image, M.eRk_closure_eq] at h
  have hc := hr.trans (M.eRk_le_encard _)
  have hinj := hs.injOn_of_encard_image_eq (le_antisymm (encard_image_le y s) hc)
  have hy : M.Indep (y '' s) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (hs.image y)).mpr
      (le_antisymm (M.eRk_le_encard _) ((encard_image_le y s).trans hr))
  let f : t → y '' s := fun i => ⟨y i, mem_image_of_mem y (subset_insert a t i.property)⟩
  have H : AlgebraicIndependent k ((↑) : y '' s → F) := hy
  exact H.comp f fun i j h => Subtype.ext (hinj (subset_insert a t i.property)
    (subset_insert a t j.property) (congrArg Subtype.val h))

/-- The transition to a standard chart preserves a transcendence basis. -/
theorem isTranscendenceBasis_chartCoordinates (a : I) (x : I → F)
    (hx : IsTranscendenceBasis k x) :
    IsTranscendenceBasis k (chartCoordinates a x) := by
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr hx.1.algebraMap_injective
  have : IsDomain k := IsDomain.of_faithfulSMul k F
  apply (algebraicIndependent_chartCoordinates a x hx.1).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply hx.isAlgebraic_iff.mpr
  exact fun i => isAlgebraic_of_chart a x (hx.1.ne_zero a) i
    (subset_adjoin (mem_range_self a)) (subset_adjoin (mem_range_self i))

end Cslib.ForMathlib.MvPolynomial
