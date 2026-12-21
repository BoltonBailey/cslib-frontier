/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Polytope.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Compact convex polytopes in finite-dimensional normed spaces

This module develops compact convex polytopes in finite-dimensional real normed spaces,
establishing the equivalence between vertex-hull representations (`IsVPolytope`) and bounded
finite half-space intersections (`IsHPolytope`), along with faces (`IsPolytopeFace`), vertex
centroids (`vertexCentroid`), and closure under intersections, products, affine images, and affine
preimages.

## Main definitions

* `Cslib.Polyhedra.IsVPolytope`: a set equal to the convex hull of finitely many points.
* `Cslib.Polyhedra.IsHPolytope`: a bounded intersection of finitely many closed half-spaces.
* `Cslib.Polyhedra.IsPolytope`: compact convex polytopes (`IsVPolytope`).
* `Cslib.Polyhedra.IsPolytopeFace`: convex extreme subsets of a set.
* `Cslib.Polyhedra.vertexCentroid`: the centroid of the extreme points of a polytope.

## Main results

* `Cslib.Polyhedra.isHPolytope_iff_isVPolytope`: **Weyl–Minkowski theorem** for bounded polytopes,
  proved via Fourier–Motzkin elimination (`Matrix.FourierMotzkin.exists_projection`) and
  Krein–Milman (`closure_convexHull_extremePoints`).
* `Cslib.Polyhedra.IsPolytope.inter`, `Cslib.Polyhedra.IsPolytope.prod`,
  `Cslib.Polyhedra.IsPolytope.image`, `Cslib.Polyhedra.IsPolytope.preimage_inter`,
  `Cslib.Polyhedra.IsPolytope.pi`: closure of compact convex polytopes.
* `Cslib.Polyhedra.IsPolytopeFace.isExposed`, `Cslib.Polyhedra.IsPolytopeFace.isPolytope`: faces of
  polytopes are exposed and are themselves polytopes.
* `Cslib.Polyhedra.exists_isPolytopeFace_inter_eq`,
  `Cslib.Polyhedra.exists_isPolytopeFace_prod_eq`,
  `Cslib.Polyhedra.exists_isPolytopeFace_preimage_inter_eq`: characterization of faces of
  intersections, products, and affine preimage intersections.
* `Cslib.Polyhedra.vertexCentroid_notMem_of_ssubset`,
  `Cslib.Polyhedra.vertexCentroid_notMem_affineSpan_of_ssubset`: the vertex centroid of a polytope
  lies outside every proper face and its affine span.
* `Cslib.Polyhedra.exists_isPolytopeFace_ssubset_of_ne_vertexCentroid`: ray projection from the
  vertex centroid onto a proper face.

## References

* [RourkeSanderson1982] (background reference cited by issue #4325; specific chapter and theorem
  locators have not been verified against the original book).
-/

public section

namespace Cslib.Polyhedra

open Set Finset
open scoped Matrix

section BasicDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set in `E` is a **V-polytope** if it is the convex hull of a finite set of points. -/
@[expose] def IsVPolytope (P : Set E) : Prop :=
  ∃ S : Set E, S.Finite ∧ P = convexHull ℝ S

/-- A set in `E` is a bounded **H-polytope** if it is bounded and cut out by finitely many affine
inequalities `ℓ x ≤ 0`. -/
@[expose] def IsHPolytope (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ L : Set (E →ᵃ[ℝ] ℝ), L.Finite ∧ P = {x | ∀ ℓ ∈ L, ℓ x ≤ 0}

/-- A **compact convex polytope** in `E` (`IsVPolytope`, equivalent to `IsHPolytope` in finite
dimensions). -/
@[expose] def IsPolytope (P : Set E) : Prop :=
  IsVPolytope P

/-- A **face** of a convex set `P` is a convex extreme subset of `P`. For polytopes, this coincides
with exposed faces (`IsPolytopeFace.isExposed`). Only the real vector space structure is used, so
no norm is assumed. -/
@[expose] def IsPolytopeFace {V : Type*} [AddCommGroup V] [Module ℝ V] (P F : Set V) : Prop :=
  IsExtreme ℝ P F ∧ Convex ℝ F

/-- The **vertex centroid** of a polytope `P`, defined as the centroid of its finite set of extreme
points (or `0` when `P.extremePoints ℝ` is infinite). -/
noncomputable def vertexCentroid (P : Set E) : E :=
  open Classical in
  if h : (P.extremePoints ℝ).Finite then h.toFinset.centroid ℝ id else 0

/-! ### Basic properties of V-polytopes and H-polytopes -/

theorem isVPolytope_empty : IsVPolytope (∅ : Set E) :=
  ⟨∅, finite_empty, convexHull_empty.symm⟩

theorem isVPolytope_singleton (x : E) : IsVPolytope ({x} : Set E) :=
  ⟨{x}, finite_singleton x, (convexHull_singleton x).symm⟩

theorem isVPolytope_convexHull {S : Set E} (hS : S.Finite) : IsVPolytope (convexHull ℝ S) :=
  ⟨S, hS, rfl⟩

theorem IsVPolytope.convex {P : Set E} (hP : IsVPolytope P) : Convex ℝ P :=
  hP.elim fun S ⟨_, h⟩ => h ▸ convex_convexHull ℝ S

theorem IsVPolytope.isCompact {P : Set E} (hP : IsVPolytope P) : IsCompact P :=
  hP.elim fun _ ⟨hS, h⟩ => h ▸ hS.isCompact_convexHull ℝ

theorem IsVPolytope.isClosed {P : Set E} (hP : IsVPolytope P) : IsClosed P :=
  hP.isCompact.isClosed

theorem IsVPolytope.isBounded {P : Set E} (hP : IsVPolytope P) : Bornology.IsBounded P :=
  hP.isCompact.isBounded

theorem IsVPolytope.image {P : Set E} (hP : IsVPolytope P) (f : E →ᵃ[ℝ] F) :
    IsVPolytope (f '' P) :=
  hP.elim fun S ⟨hS, h⟩ => ⟨f '' S, hS.image f, h ▸ f.image_convexHull S⟩

theorem IsVPolytope.prod {P : Set E} {Q : Set F} (hP : IsVPolytope P) (hQ : IsVPolytope Q) :
    IsVPolytope (P ×ˢ Q) :=
  hP.elim fun S ⟨hS, h₁⟩ => hQ.elim fun T ⟨hT, h₂⟩ =>
    ⟨S ×ˢ T, hS.prod hT, h₁ ▸ h₂ ▸ (convexHull_prod S T).symm⟩

theorem isPolytope_empty : IsPolytope (∅ : Set E) := isVPolytope_empty

theorem isPolytope_singleton (x : E) : IsPolytope ({x} : Set E) := isVPolytope_singleton x

theorem isPolytope_convexHull {S : Set E} (hS : S.Finite) : IsPolytope (convexHull ℝ S) :=
  isVPolytope_convexHull hS

theorem IsPolytope.convex {P : Set E} (hP : IsPolytope P) : Convex ℝ P :=
  IsVPolytope.convex hP

theorem IsPolytope.isCompact {P : Set E} (hP : IsPolytope P) : IsCompact P :=
  IsVPolytope.isCompact hP

theorem IsPolytope.isClosed {P : Set E} (hP : IsPolytope P) : IsClosed P :=
  IsVPolytope.isClosed hP

theorem IsPolytope.isBounded {P : Set E} (hP : IsPolytope P) : Bornology.IsBounded P :=
  IsVPolytope.isBounded hP

theorem IsPolytope.prod {P : Set E} {Q : Set F} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (P ×ˢ Q) :=
  IsVPolytope.prod hP hQ

theorem IsPolytope.image {P : Set E} (hP : IsPolytope P) (f : E →ᵃ[ℝ] F) :
    IsPolytope (f '' P) :=
  IsVPolytope.image hP f

theorem IsPolytope.pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {P : ∀ i, Set (G i)} (hP : ∀ i, IsPolytope (P i)) :
    IsPolytope (Set.univ.pi P) := by
  classical
  choose S hS hPeq using hP
  exact ⟨Set.univ.pi S, Set.Finite.pi hS, Subset.antisymm
    (fun _ hx => mem_convexHull_pi fun i _ => hPeq i ▸ hx i trivial)
    (convexHull_min (Set.pi_mono fun i _ => hPeq i ▸ subset_convexHull ℝ _)
      (convex_pi fun i _ => hPeq i ▸ convex_convexHull ℝ (S i)))⟩

theorem isHPolytope_empty : IsHPolytope (∅ : Set E) :=
  ⟨Bornology.isBounded_empty, {AffineMap.const ℝ E (1 : ℝ)}, finite_singleton _, Set.ext fun _ => by
    simp only [mem_empty_iff_false, mem_ofPred_eq, mem_singleton_iff, forall_eq,
      AffineMap.const_apply, false_iff, not_le, zero_lt_one]⟩

/-- Any finite or infinite intersection of closed affine half-spaces is convex. -/
theorem convex_setOf_forall_le (L : Set (E →ᵃ[ℝ] ℝ)) :
    Convex ℝ {x : E | ∀ ℓ ∈ L, ℓ x ≤ 0} :=
  fun _ hx _ hy _ _ ha hb hab ℓ hℓ =>
    (convex_Iic (0 : ℝ)).affine_preimage ℓ (hx ℓ hℓ) (hy ℓ hℓ) ha hb hab

/-- The intersection of two affine half-space systems is cut out by their union. -/
theorem setOf_forall_le_inter (L₁ L₂ : Set (E →ᵃ[ℝ] ℝ)) :
    {x : E | ∀ ℓ ∈ L₁, ℓ x ≤ 0} ∩ {x : E | ∀ ℓ ∈ L₂, ℓ x ≤ 0} =
      {x : E | ∀ ℓ ∈ L₁ ∪ L₂, ℓ x ≤ 0} :=
  Set.ext fun _ => by simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_union, or_imp, forall_and]

private lemma preimage_setOf_forall_le (L : Set (F →ᵃ[ℝ] ℝ)) (f : E →ᵃ[ℝ] F) :
    f ⁻¹' {y : F | ∀ m ∈ L, m y ≤ 0} =
      {x : E | ∀ ℓ ∈ (fun m : F →ᵃ[ℝ] ℝ => m.comp f) '' L, ℓ x ≤ 0} :=
  Set.ext fun _ => by simp only [Set.mem_preimage, mem_ofPred_eq, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AffineMap.comp_apply]

theorem IsHPolytope.convex {P : Set E} (hP : IsHPolytope P) : Convex ℝ P :=
  hP.2.elim fun L ⟨_, h⟩ => h ▸ convex_setOf_forall_le L

theorem IsHPolytope.inter {P Q : Set E} (hP : IsHPolytope P) (hQ : IsHPolytope Q) :
    IsHPolytope (P ∩ Q) :=
  hP.2.elim fun LP ⟨hLP, hPe⟩ => hQ.2.elim fun LQ ⟨hLQ, hQe⟩ =>
    ⟨hP.1.subset inter_subset_left, LP ∪ LQ, hLP.union hLQ, hPe ▸ hQe ▸ setOf_forall_le_inter LP LQ⟩

theorem IsHPolytope.preimage_inter {P : Set E} {Q : Set F} (hP : IsHPolytope P)
    (hQ : IsHPolytope Q) (f : E →ᵃ[ℝ] F) : IsHPolytope (P ∩ f ⁻¹' Q) :=
  hP.2.elim fun LP ⟨hLP, hPe⟩ => hQ.2.elim fun LQ ⟨hLQ, hQe⟩ =>
    ⟨hP.1.subset inter_subset_left, LP ∪ (fun m : F →ᵃ[ℝ] ℝ => m.comp f) '' LQ,
      hLP.union (hLQ.image _), by rw [hPe, hQe, preimage_setOf_forall_le, setOf_forall_le_inter]⟩

theorem IsHPolytope.prod {P : Set E} {Q : Set F} (hP : IsHPolytope P) (hQ : IsHPolytope Q) :
    IsHPolytope (P ×ˢ Q) :=
  hP.2.elim fun LP ⟨hLP, hPe⟩ => hQ.2.elim fun LQ ⟨hLQ, hQe⟩ =>
    ⟨hP.1.prod hQ.1, (fun ℓ : E →ᵃ[ℝ] ℝ => ℓ.comp AffineMap.fst) '' LP ∪
      (fun m : F →ᵃ[ℝ] ℝ => m.comp AffineMap.snd) '' LQ, (hLP.image _).union (hLQ.image _),
      hPe ▸ hQe ▸ Set.ext fun _ => by simp only [mem_prod, mem_ofPred_eq, Set.mem_union,
        Set.mem_image, or_imp, forall_and, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, AffineMap.comp_apply, AffineMap.coe_fst, AffineMap.coe_snd]⟩

/-! ### Basic properties of faces -/

theorem IsPolytopeFace.subset {P F : Set E} (h : IsPolytopeFace P F) : F ⊆ P :=
  h.1.subset

theorem IsPolytopeFace.convex {P F : Set E} (h : IsPolytopeFace P F) : Convex ℝ F :=
  h.2

theorem IsPolytopeFace.isExtreme {P F : Set E} (h : IsPolytopeFace P F) : IsExtreme ℝ P F :=
  h.1

@[refl]
theorem IsPolytopeFace.refl {P : Set E} (hP : Convex ℝ P) : IsPolytopeFace P P :=
  ⟨IsExtreme.refl ℝ P, hP⟩

@[trans]
theorem IsPolytopeFace.trans {P Q R : Set E} (hPQ : IsPolytopeFace P Q) (hQR : IsPolytopeFace Q R) :
    IsPolytopeFace P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2⟩

theorem IsPolytopeFace.inter {P F₁ F₂ : Set E} (h₁ : IsPolytopeFace P F₁)
    (h₂ : IsPolytopeFace P F₂) : IsPolytopeFace P (F₁ ∩ F₂) :=
  ⟨h₁.1.inter h₂.1, h₁.2.inter h₂.2⟩

theorem IsPolytopeFace.empty {P : Set E} : IsPolytopeFace P ∅ :=
  ⟨⟨empty_subset P, fun _ _ _ _ _ hz => False.elim hz⟩, convex_empty⟩

theorem IsPolytopeFace.mono {P Q R : Set E} (hPR : IsPolytopeFace P R) (hQP : Q ⊆ P)
    (hRQ : R ⊆ Q) : IsPolytopeFace Q R :=
  ⟨hPR.1.mono hQP hRQ, hPR.2⟩

theorem IsPolytopeFace.inter_inter {P₁ P₂ F₁ F₂ : Set E} (h₁ : IsPolytopeFace P₁ F₁)
    (h₂ : IsPolytopeFace P₂ F₂) : IsPolytopeFace (P₁ ∩ P₂) (F₁ ∩ F₂) :=
  ⟨⟨inter_subset_inter h₁.1.subset h₂.1.subset, fun _ hx _ hy _ hz hzx =>
    ⟨h₁.1.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 hzx,
      h₂.1.left_mem_of_mem_openSegment hx.2 hy.2 hz.2 hzx⟩⟩, h₁.2.inter h₂.2⟩

theorem IsPolytopeFace.prod {P₁ : Set E} {P₂ : Set F} {F₁ : Set E} {F₂ : Set F}
    (h₁ : IsPolytopeFace P₁ F₁) (h₂ : IsPolytopeFace P₂ F₂) :
    IsPolytopeFace (P₁ ×ˢ P₂) (F₁ ×ˢ F₂) :=
  ⟨⟨prod_mono h₁.1.subset h₂.1.subset, fun _ hx _ hy _ hz ⟨a, b, ha, hb, hab, heq⟩ =>
    ⟨h₁.1.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 ⟨a, b, ha, hb, hab, congrArg Prod.fst heq⟩,
      h₂.1.left_mem_of_mem_openSegment hx.2 hy.2 hz.2 ⟨a, b, ha, hb, hab, congrArg Prod.snd heq⟩⟩⟩,
    h₁.2.prod h₂.2⟩

theorem IsPolytopeFace.preimage {P : Set E} {Q G : Set F} (hP : Convex ℝ P) (f : E →ᵃ[ℝ] F)
    (h : IsPolytopeFace Q G) : IsPolytopeFace (P ∩ f ⁻¹' Q) (P ∩ f ⁻¹' G) :=
  ⟨⟨inter_subset_inter_right P (preimage_mono h.1.subset), fun _ hx _ hy _ hz hzx =>
    ⟨hx.1, h.1.left_mem_of_mem_openSegment hx.2 hy.2 hz.2
      (image_openSegment ℝ f _ _ ▸ mem_image_of_mem f hzx)⟩⟩, hP.inter (h.2.affine_preimage f)⟩

theorem IsPolytopeFace.left_mem_of_smul_add_mem {P F : Set E} (hPF : IsPolytopeFace P F)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {a y : E} (ha : a ∈ P) (hy : y ∈ P)
    (hmem : c • a + (1 - c) • y ∈ F) : a ∈ F :=
  hc1.eq_or_lt.elim (fun h => by simpa only [h, one_smul, sub_self, zero_smul, add_zero] using hmem)
    fun hlt => hPF.isExtreme.left_mem_of_mem_openSegment ha hy hmem
      ⟨c, 1 - c, hc0, sub_pos.2 hlt, add_sub_cancel c 1, rfl⟩

end BasicDefs

section FiniteDim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsHPolytope.isClosed {P : Set E} (hP : IsHPolytope P) : IsClosed P := by
  rcases hP with ⟨_, _, _, rfl⟩
  simpa only [Set.ofPred_forall] using
    isClosed_biInter fun ℓ _ => isClosed_le ℓ.continuous_of_finiteDimensional continuous_const

theorem IsHPolytope.isCompact {P : Set E} (hP : IsHPolytope P) : IsCompact P :=
  Metric.isCompact_of_isClosed_isBounded hP.isClosed hP.1

omit [FiniteDimensional ℝ E] in
/-- Moving from `x` along the line through `y` preserves finitely many affine inequalities `ℓ ≤ 0`
at `±ε` for some `ε > 0`, provided every inequality active at `x` also vanishes at `y`. -/
private lemma exists_lineMap_mem_setOf_le {L : Set (E →ᵃ[ℝ] ℝ)} (hL : L.Finite)
    {x y : E} (hx : ∀ ℓ ∈ L, ℓ x ≤ 0) (heq : ∀ ℓ ∈ L, ℓ x = 0 → ℓ y = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ ℓ ∈ L, ℓ (AffineMap.lineMap x y (-ε)) ≤ 0) ∧
      (∀ ℓ ∈ L, ℓ (AffineMap.lineMap x y ε) ≤ 0) := by
  have h : ∀ᶠ t in nhds (0 : ℝ), ∀ ℓ ∈ L, ℓ (AffineMap.lineMap x y t) ≤ 0 :=
    hL.eventually_all.2 fun ℓ hℓ => by
      simp_rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      rcases (hx ℓ hℓ).lt_or_eq with hlt | h0
      · exact ((by fun_prop : Continuous fun t : ℝ => (1 - t) • ℓ x + t • ℓ y).tendsto'
          0 (ℓ x) (by simp)).eventually (Iic_mem_nhds hlt)
      · exact .of_forall fun t => by simp [h0, heq ℓ hℓ h0]
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, half_pos hδ, hmem ?_, hmem ?_⟩ <;>
    simp [abs_of_pos hδ, half_lt_self hδ]

omit [FiniteDimensional ℝ E] in
private lemma finite_extremePoints_of_isHPolytope {P : Set E} (hP : IsHPolytope P) :
    (P.extremePoints ℝ).Finite := by
  rcases hP with ⟨_, L, hL, rfl⟩
  refine hL.powerset.of_injOn (f := fun x => {ℓ ∈ L | ℓ x = 0}) (fun _ _ => sep_subset L _)
    fun x hx y _ hxy => by_contra fun hne => ?_
  obtain ⟨ε, hε, hx₁, hx₂⟩ := exists_lineMap_mem_setOf_le hL hx.1 fun ℓ hℓ h0 =>
    ((Set.ext_iff.1 hxy ℓ).1 ⟨hℓ, h0⟩).2
  have hmid : x ∈ openSegment ℝ (AffineMap.lineMap x y (-ε)) (AffineMap.lineMap x y ε) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [AffineMap.lineMap_apply_module]
      module⟩
  exact (AffineMap.lineMap_eq_left_iff.1
    ((mem_extremePoints.1 hx).2 _ hx₁ _ hx₂ hmid).1).elim hne fun h0 => by linarith

/-- Every bounded H-polytope is the convex hull of its finite set of extreme points, hence a
V-polytope. -/
theorem IsHPolytope.eq_convexHull_extremePoints {P : Set E} (hP : IsHPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  simpa only [((finite_extremePoints_of_isHPolytope hP).isClosed_convexHull ℝ).closure_eq, eq_comm]
    using closure_convexHull_extremePoints hP.isCompact hP.convex

theorem IsHPolytope.isVPolytope {P : Set E} (hP : IsHPolytope P) : IsVPolytope P :=
  ⟨P.extremePoints ℝ, finite_extremePoints_of_isHPolytope hP, hP.eq_convexHull_extremePoints⟩

theorem IsVPolytope.isHPolytope {P : Set E} (hP : IsVPolytope P) : IsHPolytope P := by
  classical
  rcases hP with ⟨S, hS, rfl⟩
  refine ⟨(hS.isCompact_convexHull ℝ).isBounded, ?_⟩
  let eE := (Module.finBasis ℝ E).equivFun
  let Sf := hS.toFinset
  let ι := (Bool × Option (Fin (Module.finrank ℝ E))) ⊕ Sf
  let A : Matrix ι Sf ℝ := Matrix.of fun
    | .inl (b, some k), v => cond b (eE v.val k) (-eE v.val k)
    | .inl (b, none), _ => cond b 1 (-1)
    | .inr v₀, v => if v = v₀ then -1 else 0
  let B : Matrix ι (Fin (Module.finrank ℝ E)) ℝ := Matrix.of fun
    | .inl (b, some k₀), k => if k = k₀ then cond b (-1) 1 else 0 | _, _ => 0
  let rhs : ι → ℝ := fun | .inl (b, none) => cond b 1 (-1) | _ => 0
  obtain ⟨ρ, _, T, _, _, hproj⟩ := Matrix.FourierMotzkin.exists_projection A B rhs
  let ℓ (r : ρ) : E →ᵃ[ℝ] ℝ :=
    (LinearMap.proj r ∘ₗ (T * B).mulVecLin ∘ₗ eE.toLinearMap).toAffineMap -
    AffineMap.const ℝ E ((T *ᵥ rhs) r)
  refine ⟨Set.range ℓ, Set.finite_range ℓ, Set.ext fun x => ?_⟩
  rw [show (x ∈ {x | ∀ m ∈ Set.range ℓ, m x ≤ 0}) ↔ (T * B) *ᵥ eE x ≤ T *ᵥ rhs by
    simp [ℓ, Pi.le_def], ← hproj (eE x)]
  have hsys (w : Sf → ℝ) : (A *ᵥ w + B *ᵥ eE x ≤ rhs) ↔
      (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∑ v, w v • v.val = x := by
    have hcomm (k) : ∑ v : Sf, eE v.val k * w v = ∑ v : Sf, w v * eE v.val k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [ι, Pi.le_def, Sum.forall, Prod.forall, Bool.forall_bool, Option.forall,
      Bool.cond_true, Bool.cond_false, Pi.add_apply, Matrix.mulVec, dotProduct, A, B, rhs,
      Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, neg_nonpos,
      neg_le_neg_iff, ← eE.injective.eq_iff, funext_iff, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    grind
  simp only [hsys]
  refine ⟨fun hx => ?_, fun ⟨w, h0, h1, hx⟩ =>
    mem_convexHull_of_exists_fintype w (·.val) h0 h1 (fun v => hS.mem_toFinset.1 v.property) hx⟩
  obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 (hS.coe_toFinset.symm ▸ hx)
  exact ⟨fun v => w v.val, fun v => h0 v v.property, (Finset.sum_coe_sort Sf w).trans h1,
    Finset.sum_coe_sort Sf (fun v => w v • v)⟩

/-- **Weyl–Minkowski theorem** for compact convex polytopes: a set is the convex hull of finitely
many points if and only if it is a bounded intersection of finitely many closed half-spaces. -/
theorem isHPolytope_iff_isVPolytope {P : Set E} : IsHPolytope P ↔ IsVPolytope P :=
  ⟨IsHPolytope.isVPolytope, IsVPolytope.isHPolytope⟩

theorem isPolytope_iff_isHPolytope {P : Set E} : IsPolytope P ↔ IsHPolytope P :=
  isHPolytope_iff_isVPolytope.symm

theorem IsPolytope.finite_extremePoints {P : Set E} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite :=
  finite_extremePoints_of_isHPolytope (isPolytope_iff_isHPolytope.1 hP)

theorem IsPolytope.eq_convexHull_extremePoints {P : Set E} (hP : IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) :=
  (isPolytope_iff_isHPolytope.1 hP).eq_convexHull_extremePoints

theorem IsPolytope.inter {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (P ∩ Q) :=
  ((isPolytope_iff_isHPolytope.1 hP).inter (isPolytope_iff_isHPolytope.1 hQ)).isVPolytope

theorem IsPolytope.preimage_inter {P : Set E} {Q : Set F} (hP : IsPolytope P)
    (hQ : IsPolytope Q) (f : E →ᵃ[ℝ] F) : IsPolytope (P ∩ f ⁻¹' Q) :=
  ((isPolytope_iff_isHPolytope.1 hP).preimage_inter
    (isPolytope_iff_isHPolytope.1 hQ) f).isVPolytope

theorem IsPolytope.inter_setOf_le {P : Set E} (hP : IsPolytope P) {L : Set (E →ᵃ[ℝ] ℝ)}
    (hL : L.Finite) : IsPolytope (P ∩ {x | ∀ ℓ ∈ L, ℓ x ≤ 0}) :=
  let ⟨_, LP, hLP, hPeq⟩ := isPolytope_iff_isHPolytope.1 hP
  IsHPolytope.isVPolytope ⟨hP.isBounded.subset inter_subset_left, LP ∪ L, hLP.union hL,
    hPeq ▸ setOf_forall_le_inter LP L⟩

/-! ### Faces and vertex centroids of polytopes -/

omit [FiniteDimensional ℝ E] in
theorem isExtreme_mem_of_sum_pos {P F : Set E} (hPF : IsExtreme ℝ P F) (hP : Convex ℝ P)
    {S : Finset E} (hSne : S.Nonempty) (hSP : (S : Set E) ⊆ P) (w : E → ℝ)
    (hwpos : ∀ v ∈ S, 0 < w v) (hwsum : ∑ v ∈ S, w v = 1) (hxF : (∑ v ∈ S, w v • v) ∈ F) :
    ∀ v ∈ S, v ∈ F := by
  classical
  have _ := hSne
  intro a ha
  have hsum := Finset.add_sum_erase S w ha
  have hvec := Finset.add_sum_erase S (fun v => w v • v) ha
  rcases (S.erase a).eq_empty_or_nonempty with hmt | hne
  · simp only [hmt, Finset.sum_empty, add_zero] at hsum hvec
    simpa only [← hvec, hsum.trans hwsum, one_smul] using hxF
  · have hsub := Finset.erase_subset a S
    have hr : 0 < ∑ v ∈ S.erase a, w v := Finset.sum_pos (fun v hv => hwpos v (hsub hv)) hne
    refine hPF.left_mem_of_mem_openSegment (hSP ha)
      (hP.centerMass_mem (fun v hv => (hwpos v (hsub hv)).le) hr fun v hv => hSP (hsub hv)) hxF
      ⟨w a, ∑ v ∈ S.erase a, w v, hwpos a ha, hr, hsum.trans hwsum,
        by simpa [Finset.centerMass, smul_inv_smul₀ hr.ne'] using hvec⟩

omit [FiniteDimensional ℝ E] in
/-- Any point in `convexHull ℝ (s : Set E) ∩ R`, where `(s : Set E) ⊆ Q` and `R` is extreme in
convex `Q`, lies in the convex hull of a nonempty subset `t ⊆ s` contained in `R`. -/
theorem exists_finset_subset_convexHull_of_isExtreme {s : Finset E} {Q R : Set E}
    (hQ : Convex ℝ Q) (hsQ : (s : Set E) ⊆ Q) (hQR : IsExtreme ℝ Q R)
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E) ∩ R) :
    ∃ t ⊆ s, t.Nonempty ∧ (t : Set E) ⊆ R ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx.1
  let t := s.filter (0 < w ·)
  have hsub := Finset.filter_subset (0 < w ·) s
  have hwt0 : ∀ v ∈ s, v ∉ t → w v = 0 := fun v hv hn =>
    le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hv, h⟩)) (hw0 v hv)
  have hw1' : ∑ v ∈ t, w v = 1 := (Finset.sum_subset hsub hwt0).trans hw1
  have htne : t.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by simp [h] at hw1'
  have hwx' : ∑ v ∈ t, w v • v = x :=
    (Finset.sum_subset hsub fun v hv hn => by simp [hwt0 v hv hn]).trans hwx
  exact ⟨t, hsub, htne, isExtreme_mem_of_sum_pos hQR hQ htne ((Finset.coe_subset.2 hsub).trans hsQ)
    w (fun _ hv => (Finset.mem_filter.1 hv).2) hw1' (hwx'.symm ▸ hx.2),
    Finset.mem_convexHull'.2 ⟨w, fun _ hv => (Finset.mem_filter.1 hv).2.le, hw1', hwx'⟩⟩

theorem IsPolytopeFace.eq_convexHull_extremePoints_inter {P F : Set E} (hP : IsPolytope P)
    (hPF : IsPolytopeFace P F) : F = convexHull ℝ (P.extremePoints ℝ ∩ F) := by
  classical
  refine Subset.antisymm (fun x hx => ?_) (convexHull_min inter_subset_right hPF.convex)
  have hVfin := hP.finite_extremePoints
  have hxV : x ∈ convexHull ℝ (hVfin.toFinset : Set E) :=
    hVfin.coe_toFinset.symm ▸ hP.eq_convexHull_extremePoints ▸ hPF.subset hx
  obtain ⟨S, hSV, _, hSF, hxS⟩ := exists_finset_subset_convexHull_of_isExtreme hP.convex
    (fun _ hv => (hVfin.mem_toFinset.1 hv).1) hPF.isExtreme ⟨hxV, hx⟩
  exact convexHull_mono (t := P.extremePoints ℝ ∩ F)
    (fun _ hv => ⟨hVfin.mem_toFinset.1 (hSV hv), hSF hv⟩) hxS

theorem IsPolytopeFace.isPolytope {P F : Set E} (hP : IsPolytope P) (hPF : IsPolytopeFace P F) :
    IsPolytope F :=
  ⟨P.extremePoints ℝ ∩ F, hP.finite_extremePoints.subset inter_subset_left,
    hPF.eq_convexHull_extremePoints_inter hP⟩

omit [FiniteDimensional ℝ E] in
theorem IsPolytopeFace.extremePoints_eq {P F : Set E} (hPF : IsPolytopeFace P F) :
    F.extremePoints ℝ = P.extremePoints ℝ ∩ F := by
  rw [hPF.isExtreme.extremePoints_eq, inter_comm]

theorem IsPolytope.extremePoints_nonempty {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty :=
  convexHull_nonempty_iff.1 (by rwa [← hP.eq_convexHull_extremePoints])

theorem vertexCentroid_eq_centroid {P : Set E} (hP : IsPolytope P) :
    vertexCentroid P = hP.finite_extremePoints.toFinset.centroid ℝ id := by
  unfold vertexCentroid
  rw [dite_eq_left hP.finite_extremePoints]

theorem vertexCentroid_mem {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    vertexCentroid P ∈ P := by
  simpa only [hP.finite_extremePoints.coe_toFinset, ← hP.eq_convexHull_extremePoints,
    ← vertexCentroid_eq_centroid hP] using Finset.centroid_mem_convexHull (R := ℝ) _
      (hP.finite_extremePoints.toFinset_nonempty.2 (hP.extremePoints_nonempty hne))

theorem vertexCentroid_notMem_of_ssubset {P F : Set E} (hP : IsPolytope P)
    (hPF : IsPolytopeFace P F) (hss : F ⊂ P) : vertexCentroid P ∉ F := by
  intro hbF
  have hVne := hP.finite_extremePoints.toFinset_nonempty.2
    (hP.extremePoints_nonempty ⟨_, hPF.subset hbF⟩)
  have hsum := Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hVne
  rw [vertexCentroid_eq_centroid hP, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hbF
  exact hss.not_subset <| hP.eq_convexHull_extremePoints.symm ▸
    hP.finite_extremePoints.coe_toFinset ▸ convexHull_min
      (isExtreme_mem_of_sum_pos hPF.isExtreme hP.convex hVne
        (fun _ hv => (hP.finite_extremePoints.mem_toFinset.1 hv).1) _
        (fun _ _ => by simpa using Finset.card_pos.2 hVne) hsum hbF) hPF.convex

private lemma isExposed_of_le_zero {R : Set E} {L₀ : Set (E →ᵃ[ℝ] ℝ)} (hL₀ : L₀.Finite)
    (hRle : ∀ x ∈ R, ∀ ℓ ∈ L₀, ℓ x ≤ 0) :
    IsExposed ℝ R {x ∈ R | ∀ ℓ ∈ L₀, ℓ x = 0} := by
  induction L₀, hL₀ using Set.Finite.induction_on with
  | empty => simpa using IsExposed.refl R
  | @insert ℓ s _ _ ih =>
    have heq : {x ∈ R | ∀ m ∈ insert ℓ s, m x = 0} =
        {x ∈ R | ℓ x = 0} ∩ {x ∈ R | ∀ m ∈ s, m x = 0} := Set.ext fun _ => by simp [and_left_comm]
    refine heq ▸ IsExposed.inter (fun ⟨y₀, hy₀R, hy₀0⟩ => ?_)
      (ih fun x hx m hm => hRle x hx m (mem_insert_of_mem ℓ hm))
    let g : StrongDual ℝ E := ⟨ℓ.linear, ℓ.linear.continuous_of_finiteDimensional⟩
    have hdiff (u v) : g u - g v = ℓ u - ℓ v := by
      simpa [g, ← map_sub] using ℓ.linear_apply_vsub u v
    exact ⟨g, Subset.antisymm
      (fun x ⟨hxR, hx0⟩ => ⟨hxR, fun y hy => by linarith [hdiff y x, hRle y hy ℓ (mem_insert ℓ s)]⟩)
      fun x ⟨hxR, hmax⟩ =>
        ⟨hxR, by linarith [hdiff y₀ x, hRle x hxR ℓ (mem_insert ℓ s), hmax y₀ hy₀R]⟩⟩

omit [FiniteDimensional ℝ E] in
theorem IsExposed.isPolytopeFace {P F : Set E} (hP : Convex ℝ P) (hPF : IsExposed ℝ P F) :
    IsPolytopeFace P F :=
  ⟨hPF.isExtreme, hPF.convex hP⟩

theorem isPolytopeFace_of_eq_zero {R : Set E} {LR : Set (E →ᵃ[ℝ] ℝ)} (hLR : LR.Finite)
    (hReq : R = {x | ∀ ℓ ∈ LR, ℓ x ≤ 0}) (hRc : Convex ℝ R)
    {L₀ : Set (E →ᵃ[ℝ] ℝ)} (hL₀ : L₀ ⊆ LR) :
    IsPolytopeFace R {x ∈ R | ∀ ℓ ∈ L₀, ℓ x = 0} :=
  IsExposed.isPolytopeFace hRc
    (isExposed_of_le_zero (hLR.subset hL₀) fun _ hx ℓ hℓ => (hReq ▸ hx) ℓ (hL₀ hℓ))

theorem IsPolytope.apply_vertexCentroid_lt {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty)
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓ_le : ∀ z ∈ P, ℓ z ≤ 0) {y : E} (hyP : y ∈ P) (hylt : ℓ y < 0) :
    ℓ (vertexCentroid P) < 0 := by
  refine (hℓ_le _ (vertexCentroid_mem hP hne)).lt_of_ne fun h0 => ?_
  have hF : IsPolytopeFace P {z ∈ P | ℓ z = 0} := by
    simpa using IsExposed.isPolytopeFace hP.convex
      (isExposed_of_le_zero (finite_singleton ℓ) (by simpa using hℓ_le))
  exact vertexCentroid_notMem_of_ssubset hP hF ⟨fun _ h => h.1, fun h => hylt.ne (h hyP).2⟩
    ⟨vertexCentroid_mem hP hne, h0⟩

theorem IsPolytopeFace.exists_eq_zero_of_isHPolytope {P F : Set E}
    {L : Set (E →ᵃ[ℝ] ℝ)} (hL : L.Finite) (hPL : P = {x | ∀ ℓ ∈ L, ℓ x ≤ 0})
    (hP : IsPolytope P) (hPF : IsPolytopeFace P F) (hne : F.Nonempty) :
    ∃ L₀ ⊆ L, F = {x ∈ P | ∀ ℓ ∈ L₀, ℓ x = 0} := by
  refine ⟨{ℓ ∈ L | ∀ y ∈ F, ℓ y = 0}, fun _ h => h.1,
    Subset.antisymm (fun x hx => ⟨hPF.subset hx, fun _ hℓ => hℓ.2 x hx⟩) fun z ⟨hzP, hzL₀⟩ => ?_⟩
  have hFp := hPF.isPolytope hP
  have hbF := vertexCentroid_mem hFp hne
  obtain ⟨ε, hε, hwP, _⟩ := exists_lineMap_mem_setOf_le hL (fun ℓ hℓ => (hPL ▸ hPF.subset hbF) ℓ hℓ)
    fun ℓ hℓL hb0 => hzL₀ ℓ ⟨hℓL, fun y hyF => by_contra fun hne0 =>
      hb0.not_lt <| hFp.apply_vertexCentroid_lt hne (fun w hw => (hPL ▸ hPF.subset hw) ℓ hℓL)
        hyF (((hPL ▸ hPF.subset hyF) ℓ hℓL).lt_of_ne hne0)⟩
  refine hPF.isExtreme.right_mem_of_mem_openSegment (hPL.ge hwP) hzP hbF ?_
  have h1 : (1 - ε / (1 + ε)) * (1 + ε) = 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by linarith), add_sub_cancel_right]
  simpa [h1] using lineMap_mem_openSegment ℝ (AffineMap.lineMap (vertexCentroid F) z (-ε)) z
    (t := ε / (1 + ε)) ⟨div_pos hε (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem IsPolytopeFace.isExposed {P F : Set E} (hP : IsPolytope P) (hPF : IsPolytopeFace P F) :
    IsExposed ℝ P F := fun hne =>
  let ⟨_, _, hL, hPL⟩ := isPolytope_iff_isHPolytope.1 hP
  let ⟨_, hL₀, hFeq⟩ := hPF.exists_eq_zero_of_isHPolytope hL hPL hP hne
  hFeq.symm ▸ isExposed_of_le_zero (hL.subset hL₀)
    (fun _ hx ℓ hℓ => (hPL ▸ hx) ℓ (hL₀ hℓ)) (hFeq ▸ hne)

theorem IsPolytopeFace.inter_affineSpan_eq {P F : Set E} (hP : IsPolytope P)
    (hPF : IsPolytopeFace P F) (hne : F.Nonempty) : P ∩ (affineSpan ℝ F : Set E) = F := by
  obtain ⟨_, _, hL, hPL⟩ := isPolytope_iff_isHPolytope.1 hP
  obtain ⟨_, _, hFeq⟩ := hPF.exists_eq_zero_of_isHPolytope hL hPL hP hne
  refine Subset.antisymm (fun x ⟨hxP, hxaff⟩ => hFeq ▸ ⟨hxP, fun ℓ hℓ => ?_⟩)
    (subset_inter hPF.subset (subset_affineSpan ℝ F))
  simpa using affineSpan_mono ℝ (image_subset_iff (t := ({0} : Set ℝ)).2 fun y hy =>
    (hFeq ▸ hy).2 ℓ hℓ) (AffineSubspace.map_span ℓ F ▸ AffineSubspace.mem_map_of_mem ℓ hxaff)

theorem vertexCentroid_notMem_affineSpan_of_ssubset {P F : Set E} (hP : IsPolytope P)
    (hPF : IsPolytopeFace P F) (hne : F.Nonempty) (hss : F ⊂ P) :
    vertexCentroid P ∉ affineSpan ℝ F := fun hmem =>
  vertexCentroid_notMem_of_ssubset hP hPF hss <| hPF.inter_affineSpan_eq hP hne ▸
    ⟨vertexCentroid_mem hP ⟨hne.some, hPF.subset hne.some_mem⟩, hmem⟩

theorem exists_isPolytopeFace_inter_setOf_le_eq_zero {P R F : Set E} (hP : IsPolytope P)
    {LR : Set (E →ᵃ[ℝ] ℝ)} (hLR : LR.Finite) (hR : R = {x | ∀ m ∈ LR, m x ≤ 0})
    (hF : IsPolytopeFace (P ∩ R) F) (hne : F.Nonempty) :
    ∃ P' L₀, IsPolytopeFace P P' ∧ L₀ ⊆ LR ∧ F = P' ∩ {x ∈ R | ∀ m ∈ L₀, m x = 0} := by
  obtain ⟨_, LP, hLP, hPeq⟩ := isPolytope_iff_isHPolytope.1 hP
  have hPR_eq : P ∩ R = {x | ∀ ℓ ∈ LP ∪ LR, ℓ x ≤ 0} :=
    hPeq.symm ▸ hR.symm ▸ setOf_forall_le_inter LP LR
  obtain ⟨K₀, hK₀, hFeq⟩ := hF.exists_eq_zero_of_isHPolytope (hLP.union hLR) hPR_eq
    (IsHPolytope.isVPolytope
      ⟨hP.isBounded.subset inter_subset_left, LP ∪ LR, hLP.union hLR, hPR_eq⟩) hne
  refine ⟨{x ∈ P | ∀ ℓ ∈ K₀ ∩ LP, ℓ x = 0}, K₀ ∩ LR,
    isPolytopeFace_of_eq_zero hLP hPeq hP.convex inter_subset_right, inter_subset_right,
    hFeq.trans (Set.ext fun x => ?_)⟩
  simp only [mem_inter_iff, mem_ofPred_eq]
  grind

theorem exists_isPolytopeFace_inter_setOf_le {P R F : Set E} (hP : IsPolytope P)
    {LR : Set (E →ᵃ[ℝ] ℝ)} (hLR : LR.Finite) (hR : R = {x | ∀ m ∈ LR, m x ≤ 0})
    (hF : IsPolytopeFace (P ∩ R) F) (hne : F.Nonempty) :
    ∃ P' R', IsPolytopeFace P P' ∧ IsPolytopeFace R R' ∧ F = P' ∩ R' :=
  let ⟨P', L₀, hPP', hL₀, hFeq⟩ := exists_isPolytopeFace_inter_setOf_le_eq_zero hP hLR hR hF hne
  ⟨P', {x ∈ R | ∀ m ∈ L₀, m x = 0}, hPP',
    isPolytopeFace_of_eq_zero hLR hR (hR ▸ convex_setOf_forall_le LR) hL₀, hFeq⟩

theorem exists_isPolytopeFace_inter_eq {P Q F : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hF : IsPolytopeFace (P ∩ Q) F) (hne : F.Nonempty) :
    ∃ P' Q', IsPolytopeFace P P' ∧ IsPolytopeFace Q Q' ∧ F = P' ∩ Q' :=
  let ⟨_, _, hLQ, hQeq⟩ := isPolytope_iff_isHPolytope.1 hQ
  exists_isPolytopeFace_inter_setOf_le hP hLQ hQeq hF hne

theorem exists_isPolytopeFace_preimage_inter_eq {P : Set E} {Q : Set F} (f : E →ᵃ[ℝ] F)
    (hP : IsPolytope P) (hQ : IsPolytope Q) {G : Set E}
    (hG : IsPolytopeFace (P ∩ f ⁻¹' Q) G) (hne : G.Nonempty) :
    ∃ P' Q', IsPolytopeFace P P' ∧ IsPolytopeFace Q Q' ∧ G = P' ∩ f ⁻¹' Q' := by
  obtain ⟨_, LQ, hLQ, hQeq⟩ := isPolytope_iff_isHPolytope.1 hQ
  obtain ⟨P', L₀, hPP', hL₀, hGeq⟩ := exists_isPolytopeFace_inter_setOf_le_eq_zero hP
    (hLQ.image _) (by rw [hQeq, preimage_setOf_forall_le]) hG hne
  refine ⟨P', {y ∈ Q | ∀ m ∈ {m ∈ LQ | m.comp f ∈ L₀}, m y = 0}, hPP',
    isPolytopeFace_of_eq_zero hLQ hQeq hQ.convex (fun _ h => h.1), hGeq.trans (Set.ext fun x => ?_)⟩
  simp only [mem_inter_iff, Set.mem_preimage, mem_ofPred_eq]
  grind [AffineMap.comp_apply]

/-- Every point `x ∈ P` other than `vertexCentroid P` lies on a closed segment from
`vertexCentroid P` to a point `y` in some proper nonempty face of `P`. -/
theorem exists_isPolytopeFace_ssubset_of_ne_vertexCentroid {P : Set E} (hP : IsPolytope P)
    {x : E} (hx : x ∈ P) (hxne : x ≠ vertexCentroid P) :
    ∃ F, IsPolytopeFace P F ∧ F.Nonempty ∧ F ⊂ P ∧
      ∃ y ∈ F, x ∈ segment ℝ (vertexCentroid P) y := by
  obtain ⟨hbnd, L, hL, hPL⟩ := isPolytope_iff_isHPolytope.1 hP
  let b := vertexCentroid P
  obtain ⟨C, hC⟩ := hbnd.subset_closedBall b
  let S : Set ℝ := Ici 1 ∩ AffineMap.lineMap b x ⁻¹' P
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Ici.inter (hP.isClosed.preimage
      (AffineMap.lineMap (k := ℝ) b x).continuous_of_finiteDimensional))
    fun t ⟨ht1, htP⟩ => ⟨ht1, (le_div_iff₀ (norm_sub_pos_iff.2 hxne)).2 <| by
      have h := hC htP
      rwa [mem_closedBall_iff_norm, ← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub,
        norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)] at h⟩
  obtain ⟨t₀, ⟨ht1, hyP⟩, hmax⟩ := hSc.exists_isMaxOn ⟨1, le_rfl, by simpa using hx⟩ continuousOn_id
  simp only [Set.mem_Ici, Set.mem_preimage] at ht1 hyP
  obtain ⟨ℓ₀, hℓ₀L, hy0, hb0⟩ : ∃ ℓ ∈ L, ℓ (AffineMap.lineMap b x t₀) = 0 ∧ ℓ b ≠ 0 := by
    by_contra! hall
    obtain ⟨ε, hε, hmem, _⟩ := exists_lineMap_mem_setOf_le hL (hPL.le hyP) hall
    have hmem' := hPL.ge hmem
    rw [← AffineMap.lineMap_apply_one_sub, sub_neg_eq_add, AffineMap.lineMap_lineMap_right] at hmem'
    nlinarith [show (1 + ε) * t₀ ≤ t₀ from hmax ⟨(by nlinarith : 1 ≤ (1 + ε) * t₀), hmem'⟩]
  refine ⟨{z ∈ P | ℓ₀ z = 0},
    by simpa using isPolytopeFace_of_eq_zero hL hPL hP.convex (singleton_subset_iff.2 hℓ₀L),
    ⟨_, hyP, hy0⟩, ⟨fun _ h => h.1, fun hsub => hb0 (hsub (vertexCentroid_mem hP ⟨x, hx⟩)).2⟩,
    _, ⟨hyP, hy0⟩, ?_⟩
  simpa [inv_mul_cancel₀ (by linarith : t₀ ≠ 0)] using
    lineMap_mem_segment ℝ b (AffineMap.lineMap b x t₀) (t := 1 / t₀)
      ⟨div_nonneg zero_le_one (by linarith), div_le_one_of_le₀ ht1 (by linarith)⟩

theorem IsPolytopeFace.simplex_convexHull_iff {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {F : Set E} :
    IsPolytopeFace (convexHull ℝ (s : Set E)) F ↔ ∃ t ⊆ s, F = convexHull ℝ (t : Set E) := by
  classical
  refine ⟨fun hPF => ⟨s.filter (· ∈ F), Finset.filter_subset _ _, Subset.antisymm (fun x hx => ?_)
    (convexHull_min (fun _ hv => (Finset.mem_filter.1 hv).2) hPF.convex)⟩, ?_⟩
  · have hFeq := hPF.eq_convexHull_extremePoints_inter (isPolytope_convexHull s.finite_toSet)
    refine convexHull_mono (fun _ hv => ?_) (hFeq ▸ hx)
    exact Finset.mem_coe.2 <| Finset.mem_filter.2 ⟨extremePoints_convexHull_subset hv.1, hv.2⟩
  · rintro ⟨t, hts, rfl⟩
    refine ⟨⟨convexHull_mono (Finset.coe_subset.2 hts),
      fun x hx y hy z hz ⟨a, b, ha, hb, hab, hzeq⟩ => ?_⟩, convex_convexHull ℝ _⟩
    obtain ⟨wx, hwx0, hwx1, rfl⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨wy, hwy0, hwy1, rfl⟩ := Finset.mem_convexHull'.1 hy
    let c : s → ℝ := fun v => a * wx v + b * wy v
    have hc1 : ∑ v : s, c v = 1 := by
      simp [c, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_attach, hwx1, hwy1, hab]
    have hcz : Finset.univ.affineCombination ℝ ((↑) : s → E) c = z := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hc1, ← hzeq]
      simp [c, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        Finset.sum_attach s (fun v => wx v • v), Finset.sum_attach s (fun v => wy v • v)]
    have hsupp : ∀ v ∈ s, v ∉ t → wx v = 0 := fun v hvs hvt => by
      have h0 : c ⟨v, hvs⟩ = 0 := hs.eq_zero_of_affineCombination_mem_affineSpan hc1
        (hcz.symm ▸ affineSpan_mono ℝ (s₂ := ((↑) : s → E) '' {u : s | u.val ∈ t})
          (fun u hu => ⟨⟨u, hts hu⟩, hu, rfl⟩) (convexHull_subset_affineSpan (t : Set E) hz))
        (Finset.mem_univ _) hvt
      nlinarith [hwx0 v hvs, hwy0 v hvs]
    exact Finset.mem_convexHull'.2 ⟨wx, fun v hv => hwx0 v (hts hv),
      (Finset.sum_subset hts hsupp).trans hwx1,
      Finset.sum_subset hts fun v hvs hvt => by simp [hsupp v hvs hvt]⟩

theorem exists_isPolytopeFace_prod_eq {P : Set E} {Q : Set F} (hP : IsPolytope P)
    (hQ : IsPolytope Q) {G : Set (E × F)} (hG : IsPolytopeFace (P ×ˢ Q) G) (hne : G.Nonempty) :
    ∃ P' Q', IsPolytopeFace P P' ∧ IsPolytopeFace Q Q' ∧ G = P' ×ˢ Q' := by
  obtain ⟨l, rfl⟩ := hG.isExposed (hP.prod hQ) hne
  let l₁ := l.comp (.inl ℝ E F)
  let l₂ := l.comp (.inr ℝ E F)
  have hadd (x y) : l (x, y) = l₁ x + l₂ y := by simpa [l₁, l₂] using l.map_add (x, 0) (0, y)
  refine ⟨l₁.toExposed P, l₂.toExposed Q,
    IsExposed.isPolytopeFace hP.convex ContinuousLinearMap.toExposed.isExposed,
    IsExposed.isPolytopeFace hQ.convex ContinuousLinearMap.toExposed.isExposed,
    Set.ext fun ⟨x, y⟩ => ⟨fun ⟨⟨hx, hy⟩, hmax⟩ =>
      ⟨⟨hx, fun x' hx' => by linarith [hadd x y, hadd x' y, hmax (x', y) ⟨hx', hy⟩]⟩,
        ⟨hy, fun y' hy' => by linarith [hadd x y, hadd x y', hmax (x, y') ⟨hx, hy'⟩]⟩⟩,
      fun ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ => ⟨⟨hx, hy⟩, fun ⟨x', y'⟩ ⟨hx', hy'⟩ => by
        linarith [hadd x y, hadd x' y', h1 x' hx', h2 y' hy']⟩⟩⟩

end FiniteDim

end Cslib.Polyhedra
