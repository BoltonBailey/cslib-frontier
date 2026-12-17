/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPlacement
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Exterior values on a cone of sites

Let the sites of a spectral space carry a cone structure: a dilation by each positive factor
and a geodesic between any two sites. If the price of every nonzero tensor scales with a
common dilation of its sites and is convex along simultaneous geodesics, the same holds for
the exterior supplier value, because each sector score is a tensor price plus a bias term
that is linear in the biases. Together with diminishing increments over a common spanning
list, these rules make the exterior value a supplier value in the sense of the threshold-rank
calculus.

## Main definitions

* `Cslib.PartyTensor.SpectralSpace.HasHomogeneousPrice`,
  `Cslib.PartyTensor.SpectralSpace.HasConvexPrice`: the price of a nonzero tensor is positively
  homogeneous under dilation, and convex under geodesic interpolation, of its sites.
* `Cslib.PartyTensor.SpectralSpace.HasDiminishingIncrements`: diminishing increments of the
  exterior value for two lists added on opposite sides of a common spanning list.
* `Cslib.PartyTensor.SpectralSpace.toAdditiveSupplierValue`: the exterior value as an additive
  supplier value, given the three rules above.

## Main results

* `Cslib.PartyTensor.SpectralSpace.supplierValue_dilate`,
  `Cslib.PartyTensor.SpectralSpace.supplierValue_convex`: homogeneous and convex tensor prices
  make the exterior value homogeneous and jointly convex in the sites and biases.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

universe u

namespace Cslib.PartyTensor.SpectralSpace

variable {K : Type u} {E X : Type*} {I : Type} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [PseudoMetricSpace X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (S : SpectralSpace K X) (C : SubspaceExpr.SiteCone X)

/-- Dilating all sites dilates the price of each nonzero tensor by the same factor. -/
@[expose] def HasHomogeneousPrice : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (z : J → X) (T : PartyTensor K J)
    (y : ∀ j, T.Index j), T.entry y ≠ 0 → ∀ c : ℝ, 0 < c →
      S.toPricedSpace.price (fun j => C.dil c (z j)) T = c * S.toPricedSpace.price z T

/-- A nonzero tensor's price is convex under simultaneous geodesic interpolation of its sites. -/
@[expose] def HasConvexPrice : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (z₀ z₁ : J → X) (T : PartyTensor K J)
    (y : ∀ j, T.Index j), T.entry y ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      S.toPricedSpace.price (fun j => C.geo (z₀ j) (z₁ j) t) T ≤
        (1 - t) * S.toPricedSpace.price z₀ T + t * S.toPricedSpace.price z₁ T

/-- The score of a sector of the enumerated family, as a tensor price plus the bias credit. -/
private noncomputable def sectorScore (A : I → Submodule K E) (lab : I → X × ℝ)
    (w : SupplierSectorIndex (A ∘ (Fintype.equivFin I).symm)) : ℝ :=
  let e := (Fintype.equivFin I).symm
  (S.toPricedSpace.price (Prod.fst ∘ lab ∘ e) w.tensor + ∑ i, (lab (e i)).2 * w.degree i) /
    w.copies

private theorem value_eq_iSup (A : I → Submodule K E) (lab : I → X × ℝ) :
    S.supplierValue A lab = ⨆ w, S.sectorScore A lab w :=
  S.supplierValue_eq_enumeration _ A lab

private theorem sectorScore_le (A : I → Submodule K E) (lab : I → X × ℝ)
    (w : SupplierSectorIndex (A ∘ (Fintype.equivFin I).symm)) :
    S.sectorScore A lab w ≤ S.supplierValue A lab := by
  rw [S.supplierValue_eq_enumeration (Fintype.equivFin I).symm]
  exact w.score_le_value _ _ _

/-- The exterior supplier value is homogeneous whenever its underlying tensor prices are. A
family with no nonzero sector has value zero on both sides. -/
theorem supplierValue_dilate (hp : S.HasHomogeneousPrice C) (A : I → Submodule K E)
    (lab : I → X × ℝ) (c : ℝ) (hc : 0 < c) :
    S.supplierValue A (fun i => (C.dil c (lab i).1, c * (lab i).2)) =
      c * S.supplierValue A lab := by
  rw [value_eq_iSup, value_eq_iSup, Real.mul_iSup_of_nonneg hc.le]
  refine iSup_congr fun w => ?_
  obtain ⟨x, hx⟩ := w.nonzero
  have ht := hp (Prod.fst ∘ lab ∘ (Fintype.equivFin I).symm) w.tensor x hx c hc
  simp only [sectorScore]
  rw [← mul_div_assoc, mul_add, ← ht, mul_sum]
  simp only [mul_assoc]
  rfl

/-- Geodesic convexity of tensor prices gives joint convexity in the sites and biases. A
family with no nonzero sector has value zero on both sides. -/
theorem supplierValue_convex (hp : S.HasConvexPrice C) (A : I → Submodule K E)
    (l₀ l₁ : I → X × ℝ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.supplierValue A (fun i =>
      (C.geo (l₀ i).1 (l₁ i).1 t, (1 - t) * (l₀ i).2 + t * (l₁ i).2)) ≤
      (1 - t) * S.supplierValue A l₀ + t * S.supplierValue A l₁ := by
  rcases isEmpty_or_nonempty (SupplierSectorIndex (A ∘ (Fintype.equivFin I).symm)) with _ | _
  · simp only [value_eq_iSup, Real.iSup_of_isEmpty, mul_zero, add_zero, le_refl]
  rw [value_eq_iSup]
  refine ciSup_le fun w => le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (S.sectorScore_le A l₀ w) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (S.sectorScore_le A l₁ w) ht))
  obtain ⟨x, hx⟩ := w.nonzero
  have hprice := hp (Prod.fst ∘ l₀ ∘ (Fintype.equivFin I).symm)
    (Prod.fst ∘ l₁ ∘ (Fintype.equivFin I).symm) w.tensor x hx t ht ht'
  unfold sectorScore
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mul_add, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp only [Function.comp_def] at hprice ⊢
  linarith only [hprice]

open scoped Classical in
/-- The named-list form of diminishing increments: put two additional lists on opposite
sides of a common spanning list. -/
@[expose] def HasDiminishingIncrements : Prop :=
  ∀ {H : Type u} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (A : α → Submodule K H) (B : β → Submodule K H) (D : γ → Submodule K H)
    (a : α → X × ℝ) (b : β → X × ℝ) (d : γ → X × ℝ), (⨆ i, A i = ⊤) →
      S.supplierValue (Sum.elim (Sum.elim A B) D) (Sum.elim (Sum.elim a b) d) +
        S.supplierValue A a ≤
      S.supplierValue (Sum.elim A B) (Sum.elim a b) + S.supplierValue (Sum.elim A D) (Sum.elim a d)

/-- The choice of decidable equality on the finite party type does not affect the value. -/
private theorem value_classical_eq (A : I → Submodule K E) (lab : I → X × ℝ) :
    S.supplierValue A lab = @supplierValue K E X I _ _ _ _ _ _ S _ (Classical.decEq I) A lab :=
  congrArg (fun d : DecidableEq I => @supplierValue K E X I _ _ _ _ _ _ S _ d A lab)
    (Subsingleton.elim _ _)

open scoped Classical in
/-- The exterior value supplies the Section 9 threshold-rank interface, given homogeneity and
convexity of tensor prices and the common-list diminishing-increments bound. -/
noncomputable def toAdditiveSupplierValue (hd : S.HasHomogeneousPrice C) (hc : S.HasConvexPrice C)
    (hs : S.HasDiminishingIncrements) : SubspaceExpr.AdditiveSupplierValue.{u, 0} K C where
  val A lab := S.supplierValue A lab
  val_map u A lab := S.supplierValue_map u A lab
  val_congr A l B l' h := S.supplierValue_congr_labels A l B l' h
  continuous_val A _ := S.continuous_supplierValue A
  val_dilate A lab _ c hpos := S.supplierValue_dilate C hd A lab c hpos
  val_convex A l l' _ t ht ht' := S.supplierValue_convex C hc A l l' t ht ht'
  val_mono_bias A l l' _ hh := S.supplierValue_mono_bias A l l' hh
  val_shift A lab h t := S.supplierValue_shift A lab h t
  val_prod A B a b h h' := by
    simpa only [value_classical_eq] using S.supplierValue_productSummands A B a b h h'
  val_submod A a B b D d hA hAB := by
    have hv := hs A B D a b d hA
    have hab l : SubspaceExpr.labSum (Sum.elim A B) (Sum.elim a b) l =
        SubspaceExpr.labSum B b l := by
      rw [SubspaceExpr.labSum_sumElim, sup_eq_right.mpr (hAB l)]
    have hjoin l : SubspaceExpr.labSum (Sum.elim (Sum.elim A B) D) (Sum.elim (Sum.elim a b) d) l =
        SubspaceExpr.labSum (Sum.elim B D) (Sum.elim b d) l := by
      rw [SubspaceExpr.labSum_sumElim, hab, SubspaceExpr.labSum_sumElim]
    rw [S.supplierValue_congr_labels _ _ _ _ hjoin, S.supplierValue_congr_labels _ _ B b hab] at hv
    simp only [value_classical_eq] at hv
    linarith only [hv]

/-- Evaluating `toAdditiveSupplierValue` gives the exterior supplier value. -/
@[simp] theorem toAdditiveSupplierValue_val (hd : S.HasHomogeneousPrice C) (hc : S.HasConvexPrice C)
    (hs : S.HasDiminishingIncrements) {H : Type u} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (A : I → Submodule K H) (lab : I → X × ℝ) :
    (S.toAdditiveSupplierValue C hd hc hs).val A lab = S.supplierValue A lab :=
  (S.value_classical_eq A lab).symm

end Cslib.PartyTensor.SpectralSpace
