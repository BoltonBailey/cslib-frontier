/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.Geometry.Polyhedra.InequalitySystem
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import CslibFrontier.Foundations.Geometry.Polyhedra.RegularSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate steps for facet-count polytope extensions

Intermediate steps after [Yannakakis1991] and
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 1 and Section 3.1, Theorem 3] relating nonnegative
rank, polytope extensions (`Cslib.ForMathlib.HasPolytopeExtension`), and extended formulations
(`HasExtendedFormulation`); these declarations are intermediate library steps toward the geometric
facet-count equivalence and do not close the `#3611` objective. For a compact convex polytope
`P ⊆ ι → ℝ` (`[Fintype ι]`), these steps relate its slack matrix having nonnegative rank at most
`r` `(i)` (when `r > 0` or `P.Nontrivial`, i.e., `1 ≤ affineDim P`) to being the linear
projection of a polytope `Q` with at most `r` geometric facets
(`Cslib.ForMathlib.HasPolytopeExtension P r`, `(ii)`),
and relate `(ii)` to admitting an extended formulation with `r` inequalities
(`HasExtendedFormulation P r`, `(iii)`).

* **H-representation from geometric facets**
  (`Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le`): removing redundant inequalities from
  a bounded H-representation inside `affineSpan ℝ Q` leaves at most `(facets Q).ncard`
  inequalities, each cutting out a distinct geometric facet around `vertexCentroid Q`. Converting
  `affineSpan ℝ Q` to equations and projecting gives `(ii) ⇒ (iii)`
  (`Cslib.ForMathlib.HasPolytopeExtension.hasExtendedFormulation`).
* **Bounded polytope lift from a slack factorization**
  (`Cslib.ForMathlib.hasPolytopeExtension_of_nonnegRank_slackMatrix_le`): given
  `T * U = Cslib.ForMathlib.Matrix.slackMatrix A b V` with `T, U ≥ 0`, pruning zero columns of `T`
  yields a bounded slack-form polytope `Q` whose facets are cut out by `y k = 0`, giving
  `(i) ⇒ (ii)` with ≤ `r` facets.
* **Three-way equivalence steps**
  (`Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope`,
  `Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le`,
  `Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial`
  ): packages `(iii) ⇔ (ii)` for all polytopes and `(i) ⇔ (ii) ⇔ (iii)` both for `0 < r` (without
  dimension restriction) and for `P.Nontrivial` (`1 ≤ affineDim P`, for all `r : ℕ`), as steps
  toward Theorem 3.

## Main definitions

* `Cslib.ForMathlib.HasPolytopeExtension`: `P ⊆ ι → ℝ` is the coordinate projection of a compact
  convex polytope `Q ⊆ (ι → ℝ) × (Fin d → ℝ)` with at most `r` geometric facets (intermediate
  definition after [FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3 (ii)]).

## Main results

* `Cslib.ForMathlib.HasExtendedFormulation.of_le`: padding an extended formulation increases its
  inequality count from `s` to any `r ≥ s`.
* `Cslib.ForMathlib.extensionComplexity_le_iff_hasExtendedFormulation`:
  `extensionComplexity P ≤ r ↔ HasExtendedFormulation P r`.
* `Cslib.ForMathlib.hasPolytopeExtension_of_affineImage`,
  `Cslib.ForMathlib.hasPolytopeExtension_of_linearImage`,
  `Cslib.ForMathlib.hasPolytopeExtension_iff_exists_linearImage`: invariance under arbitrary
  finite-dimensional affine and linear projections.
* `Cslib.Polyhedra.IsPolytope.ncard_facets_le_of_ineq_eq`: any polytope defined by finitely many
  inequalities and equations has at most as many geometric facets as inequalities.
* `Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le`: minimal inequality description of a
  polytope inside its affine hull uses at most `(facets Q).ncard` inequalities.
* `Cslib.ForMathlib.HasPolytopeExtension.hasExtendedFormulation`,
  `Cslib.ForMathlib.HasExtendedFormulation.hasPolytopeExtension_of_isPolytope`,
  `Cslib.ForMathlib.hasPolytopeExtension_of_nonnegRank_slackMatrix_le`: the `(ii) ⇒ (iii)`,
  `(iii) ⇒ (ii)`, and `(i) ⇒ (ii)` step implications.
* `Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope`,
  `Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le`,
  `Cslib.ForMathlib.hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial`
  : equivalence steps after [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3].

## References

* [FioriniMassarPokuttaTiwaryDeWolf2015], Sections 1 and 3.1 (Lemma 2, Theorem 3)
* [Yannakakis1991]
-/

public section

open Matrix Set
open Cslib.ForMathlib.Matrix (slackMatrix)
open Cslib.ForMathlib.IsExtendedFormulation (extensionComplexity_le inter_mulVec_eq)
open scoped BigOperators

namespace Cslib.ForMathlib

section Definitions

/-- Intermediate definition after [FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1,
Theorem 3 (ii)] (helper definition, not a registered Theorem 3 endpoint): `P ⊆ ι → ℝ` has a
**polytope extension** with at most `r` facets if there exist `d : ℕ` and a compact convex polytope
`Q ⊆ (ι → ℝ) × (Fin d → ℝ)` whose first-coordinate projection equals `P` and which has at most
`r` geometric facets. -/
@[expose] def HasPolytopeExtension {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (Q : Set ((ι → ℝ) × (Fin d → ℝ))),
    Cslib.Polyhedra.IsPolytope Q ∧ Prod.fst '' Q = P ∧ (Cslib.Polyhedra.facets Q).ncard ≤ r

end Definitions

section ComplexityOrder

variable {K : Type*} [Semiring K] [PartialOrder K] {ι : Type*} [Fintype ι] {P : Set (ι → K)}

/-- Padding an extended formulation with trivial `0 ≤ 0` inequalities preserves feasibility and
increases the inequality count from `s` to any `r ≥ s`. -/
theorem HasExtendedFormulation.of_le {s r : ℕ} (hsr : s ≤ r)
    (h : HasExtendedFormulation P s) : HasExtendedFormulation P r := by
  rcases h with ⟨d, e, E, F, g, E', F', g', hEF⟩
  let E₁ : Matrix (Fin r) ι K := Matrix.of fun i j => if h : i.val < s then E ⟨i.val, h⟩ j else 0
  let F₁ : Matrix (Fin r) (Fin d) K :=
    Matrix.of fun i k => if h : i.val < s then F ⟨i.val, h⟩ k else 0
  let g₁ : Fin r → K := fun i => if h : i.val < s then g ⟨i.val, h⟩ else 0
  refine ⟨d, e, E₁, F₁, g₁, E', F', g', fun x => ?_⟩
  rw [hEF x]
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  constructor
  · intro hy i
    dsimp only [E₁, F₁, g₁]
    simp only [Matrix.of_apply, Pi.add_apply, mulVec, dotProduct]
    split_ifs with hi
    · exact hy ⟨i.val, hi⟩
    · simp only [zero_mul, Finset.sum_const_zero, add_zero, le_rfl]
  · intro hy i
    have hi := hy ⟨i.val, i.isLt.trans_le hsr⟩
    dsimp only [E₁, F₁, g₁] at hi
    simp only [Matrix.of_apply, Pi.add_apply, mulVec, dotProduct] at hi
    split_ifs at hi with hlt
    · exact hi
    · exact absurd i.isLt hlt

/-- `extensionComplexity P ≤ r` holds if and only if `P` admits an extended formulation with `r`
inequalities. -/
theorem extensionComplexity_le_iff_hasExtendedFormulation {r : ℕ} :
    extensionComplexity P ≤ r ↔ HasExtendedFormulation P r := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, _, _, _, hEF⟩ =>
    by simpa only [Fintype.card_fin] using IsExtendedFormulation.extensionComplexity_le hEF⟩
  by_contra hnot
  have hge : ((r + 1 : ℕ) : ℕ∞) ≤ extensionComplexity P := by
    rw [le_extensionComplexity_iff]
    intro s hs
    have hns : ¬ s ≤ r := fun hsr => hnot (HasExtendedFormulation.of_le hsr hs)
    exact Nat.cast_le.2 (by omega)
  have hlt : r + 1 ≤ r := Nat.cast_le.1 (hge.trans h)
  omega

end ComplexityOrder

end Cslib.ForMathlib

namespace Cslib.Polyhedra

section GeometryHelpers

open Module

/-- A set in a finite-dimensional real vector space has positive affine dimension if and only if
it is nontrivial (has at least two distinct points). -/
theorem affineDim_pos_iff_nontrivial {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} :
    1 ≤ affineDim P ↔ P.Nontrivial := by
  constructor
  · intro hdim
    rcases P.subsingleton_or_nontrivial with hsub | hPn
    · have hbot : vectorSpan ℝ P = ⊥ := (vectorSpan_eq_bot_iff_subsingleton ℝ).2 hsub
      have h0 : affineDim P = 0 := by rw [affineDim, hbot, finrank_bot]
      omega
    · exact hPn
  · rintro ⟨x, hx, y, hy, hne⟩
    have : Nontrivial (vectorSpan ℝ P) := ⟨⟨⟨x -ᵥ y, vsub_mem_vectorSpan ℝ hx hy⟩, 0, by
      simp only [ne_eq, Submodule.mk_eq_zero, vsub_eq_zero_iff_eq]
      exact hne⟩⟩
    exact Module.finrank_pos

private theorem isExtreme_image_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {Φ : V →ᵃ[ℝ] W} (hInj : Function.Injective Φ)
    {Q K : Set V} :
    IsExtreme ℝ (Φ '' Q) (Φ '' K) ↔ IsExtreme ℝ Q K := by
  constructor
  · intro hExt
    refine ⟨(Set.image_subset_image_iff hInj).1 hExt.subset, fun x hx y hy z hz hseg => ?_⟩
    have hseg' : Φ z ∈ openSegment ℝ (Φ x) (Φ y) :=
      image_openSegment ℝ Φ x y ▸ mem_image_of_mem Φ hseg
    obtain ⟨u, hu, huq⟩ := hExt.left_mem_of_mem_openSegment (mem_image_of_mem Φ hx)
      (mem_image_of_mem Φ hy) (mem_image_of_mem Φ hz) hseg'
    exact hInj huq ▸ hu
  · intro hExt
    refine ⟨Set.image_mono hExt.subset, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
    have hseg' : z ∈ openSegment ℝ x y := by
      rw [← image_openSegment ℝ Φ x y] at hseg
      exact (hInj.mem_set_image).1 hseg
    exact ⟨x, hExt.left_mem_of_mem_openSegment hx hy hz hseg', rfl⟩

private theorem affineDim_image_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Φ : E →ᵃ[ℝ] F} (hInj : Function.Injective Φ)
    (K : Set E) :
    affineDim (Φ '' K) = affineDim K := by
  have hker : Φ.linear.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hInj
    have h := Φ.map_vadd 0 v
    rw [vadd_eq_add, add_zero, vadd_eq_add, hv, zero_add] at h
    exact h
  have hspan : vectorSpan ℝ (Φ '' K) = (vectorSpan ℝ K).map Φ.linear :=
    (AffineMap.map_vectorSpan Φ).symm
  rw [affineDim, affineDim, hspan]
  exact ((vectorSpan ℝ K).equivMapOfInjective Φ.linear
    (LinearMap.ker_eq_bot.1 hker)).finrank_eq.symm

/-- An injective affine map preserves the set and count of geometric facets. -/
theorem ncard_facets_image_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Φ : E →ᵃ[ℝ] F} (hInj : Function.Injective Φ)
    (Q : Set E) :
    (facets (Φ '' Q)).ncard = (facets Q).ncard := by
  have hEq : facets (Φ '' Q) = Set.image Φ '' facets Q := by
    ext G
    constructor
    · rintro ⟨hPF, hGne, hdim⟩
      let K : Set E := Φ ⁻¹' G ∩ Q
      have hGeq : G = Φ '' K := by
        ext w
        refine ⟨fun hw => ?_, fun ⟨z, ⟨hzG, _⟩, hzw⟩ => hzw ▸ hzG⟩
        obtain ⟨z, hzQ, hzw⟩ := hPF.1.subset hw
        exact ⟨z, ⟨Set.mem_preimage.2 (hzw.symm ▸ hw), hzQ⟩, hzw⟩
      have hKfac : K ∈ facets Q := by
        refine ⟨⟨(isExtreme_image_of_injective hInj).1 (hGeq ▸ hPF.1), ?_⟩, ?_, ?_⟩
        · have hKeq : K = Φ ⁻¹' G := by
            ext z
            refine ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩
            obtain ⟨q, hq, hqw⟩ := hPF.1.subset hz
            exact hInj hqw ▸ hq
          exact hKeq ▸ hPF.2.affine_preimage Φ
        · obtain ⟨w, hw⟩ := hGne
          obtain ⟨z, hzQ, hzw⟩ := hPF.1.subset hw
          exact ⟨z, Set.mem_preimage.2 (hzw.symm ▸ hw), hzQ⟩
        · have hdim' : affineDim (Φ '' K) + 1 = affineDim (Φ '' Q) := hGeq ▸ hdim
          simpa only [affineDim_image_of_injective hInj] using hdim'
      exact ⟨K, hKfac, hGeq.symm⟩
    · rintro ⟨K, ⟨hPF, ⟨z, hz⟩, hdim⟩, rfl⟩
      refine ⟨⟨(isExtreme_image_of_injective hInj).2 hPF.1, hPF.2.affine_image Φ⟩,
        ⟨Φ z, z, hz, rfl⟩, ?_⟩
      simpa only [affineDim_image_of_injective hInj] using hdim
  rw [hEq]
  exact Set.InjOn.ncard_image fun _ _ _ _ h => Set.image_injective.2 hInj h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every compact convex polytope has finitely many geometric facets. -/
theorem IsPolytope.finite_facets [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsPolytope Q) :
    (facets Q).Finite := by
  classical
  obtain ⟨_, L, hL, hQL⟩ := isPolytope_iff_isHPolytope.1 hQ
  have := hL.to_subtype
  let sys : InequalitySystem E L := ⟨fun ℓ => -ℓ.val.linear, fun ℓ => ℓ.val 0⟩
  have hbody : sys.body = Q := by
    ext x
    rw [hQL]
    simp only [InequalitySystem.body, mem_ofPred_eq, Subtype.forall, sys, LinearMap.neg_apply]
    refine forall₂_congr fun ℓ _ => ?_
    have hval : ℓ x = ℓ.linear x + ℓ 0 := by
      simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd 0 x
    rw [hval]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [← hbody]
  exact InequalitySystem.finite_facets sys

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma setOf_ineq_and_eq_eq (L_ineq : Finset (E →ᵃ[ℝ] ℝ))
    (L_eq : Set (E →ᵃ[ℝ] ℝ)) :
    {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)} =
      {z | ∀ ℓ ∈ (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq, ℓ z ≤ 0} := by
  ext z
  simp only [mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨hi, he⟩ ℓ h => ?_, fun h => ⟨fun ℓ hℓ => h ℓ (.inl (.inl hℓ)), fun ℓ hℓ =>
    le_antisymm (h ℓ (.inl (.inr hℓ))) (neg_nonpos.1 (h (-ℓ) (.inr ⟨ℓ, hℓ, rfl⟩)))⟩⟩
  rcases h with (hℓ | hℓ) | ⟨m, hm, rfl⟩
  · exact hi ℓ hℓ
  · exact (he ℓ hℓ).le
  · simp only [FunLike.coe_neg, Pi.neg_apply, neg_nonpos]
    exact (he m hm).ge

/-- Any compact convex polytope cut out by a finite set `L_ineq` of affine inequalities `ℓ ≤ 0`
together with finitely many affine equations `L_eq` has at most `L_ineq.card` geometric facets. -/
theorem IsPolytope.ncard_facets_le_of_ineq_eq [FiniteDimensional ℝ E] {Q : Set E}
    (hQ : IsPolytope Q) (L_ineq : Finset (E →ᵃ[ℝ] ℝ)) {L_eq : Set (E →ᵃ[ℝ] ℝ)}
    (hLeq : L_eq.Finite)
    (hQeq : Q = {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)}) :
    (facets Q).ncard ≤ L_ineq.card := by
  classical
  let L_all : Set (E →ᵃ[ℝ] ℝ) := (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq
  have hLall : L_all.Finite := (L_ineq.finite_toSet.union hLeq).union (hLeq.image _)
  have hQL : Q = {z | ∀ ℓ ∈ L_all, ℓ z ≤ 0} := hQeq.trans (setOf_ineq_and_eq_eq L_ineq L_eq)
  have hsub : facets Q ⊆ (fun ℓ : E →ᵃ[ℝ] ℝ => {z ∈ Q | ℓ z = 0}) '' (L_ineq : Set _) := by
    intro G ⟨hPF, hGne, hdim⟩
    obtain ⟨L₀, hL₀, hGeq⟩ := hPF.exists_eq_zero_of_isHPolytope hLall hQL hQ hGne
    have hneq : G ≠ Q := fun hGQ => by
      rw [hGQ] at hdim
      omega
    obtain ⟨zQ, hzQ, hzGn⟩ : ∃ z ∈ Q, z ∉ G := by
      by_contra! hsubQ
      exact hneq (Subset.antisymm hPF.subset hsubQ)
    obtain ⟨ℓ, hℓ₀, hℓnz⟩ : ∃ ℓ ∈ L₀, ℓ zQ ≠ 0 := by
      by_contra! hzero
      exact hzGn (hGeq ▸ ⟨hzQ, hzero⟩)
    have hℓ_ineq : ℓ ∈ L_ineq := by
      rcases hL₀ hℓ₀ with (h | h) | ⟨m, hm, rfl⟩
      · exact h
      · exact absurd ((hQeq ▸ hzQ).2 ℓ h) hℓnz
      · change -(m zQ) ≠ 0 at hℓnz
        exact absurd ((hQeq ▸ hzQ).2 m hm) (neg_ne_zero.1 hℓnz)
    let W : Set E := {z ∈ Q | ℓ z = 0}
    have hWeq : W = {x ∈ Q | ∀ m ∈ ({ℓ} : Set (E →ᵃ[ℝ] ℝ)), m x = 0} := by
      ext z
      simp only [W, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    have hWF : IsPolytopeFace Q W :=
      hWeq ▸ isPolytopeFace_of_eq_zero hLall hQL (IsPolytope.convex hQ)
        (singleton_subset_iff.2 (hL₀ hℓ₀))
    have hGW : G ⊆ W := fun z hz => ⟨hPF.subset hz, (hGeq ▸ hz).2 ℓ hℓ₀⟩
    have hWQ : W ⊂ Q := ⟨hWF.subset, fun hsub => hℓnz (hsub hzQ).2⟩
    have hWdim_lt : affineDim W < affineDim Q := by
      refine Submodule.finrank_strictMono
        (lt_of_le_of_ne (vectorSpan_mono ℝ hWF.subset) fun heq => ?_)
      apply hWQ.ne
      have haff : affineSpan ℝ W = affineSpan ℝ Q :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
          ((direction_affineSpan ℝ W).trans (heq.trans (direction_affineSpan ℝ Q).symm))
          ((hGne.mono hGW).mono (subset_affineSpan ℝ W))
          (affineSpan_mono ℝ hWF.subset)
      exact (haff ▸ hWF.inter_affineSpan_eq hQ (hGne.mono hGW)).symm.trans
        (inter_eq_left.2 (subset_affineSpan ℝ Q))
    have hWG : W = G := by
      have hle : affineDim G ≤ affineDim W := Submodule.finrank_mono (vectorSpan_mono ℝ hGW)
      have hspan := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hGW)
        (show affineDim G = affineDim W by omega)
      have haff : affineSpan ℝ G = affineSpan ℝ W :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
          ((direction_affineSpan ℝ G).trans (hspan.trans (direction_affineSpan ℝ W).symm))
          (hGne.mono (subset_affineSpan ℝ G))
          (affineSpan_mono ℝ hGW)
      exact (hWF.inter_affineSpan_eq hQ (hGne.mono hGW)).symm.trans
        (haff ▸ hPF.inter_affineSpan_eq hQ hGne)
    exact ⟨ℓ, hℓ_ineq, hWG⟩
  refine (Set.ncard_le_ncard hsub ((L_ineq.finite_toSet).image _)).trans ?_
  exact (Set.ncard_image_le L_ineq.finite_toSet).trans_eq (Set.ncard_coe_finset L_ineq)

end GeometryHelpers

section IrredundantFacets

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
open Classical in
private lemma vectorSpan_facet_eq_inf_ker {Q : Set E} {Lmin : Finset (E →ᵃ[ℝ] ℝ)}
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    {ℓ : E →ᵃ[ℝ] ℝ} {p : E} (hpQ : p ∈ Q) (hp0 : ℓ p = 0)
    (hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0) :
    vectorSpan ℝ {z ∈ Q | ℓ z = 0} = vectorSpan ℝ Q ⊓ ℓ.linear.ker := by
  let F : Set E := {z ∈ Q | ℓ z = 0}
  refine le_antisymm (le_inf (vectorSpan_mono ℝ fun _ h => h.1) ?_) fun v ⟨hvQ, hvker⟩ => ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ℓ.linear_apply_vsub, vsub_eq_sub, ha.2, hb.2, sub_zero]
  · let sys : InequalitySystem (vectorSpan ℝ Q) Lmin :=
      ⟨fun m => -m.val.linear.comp (vectorSpan ℝ Q).subtype, fun m => m.val p⟩
    have h0 : (0 : vectorSpan ℝ Q) ∈ sys.body := fun m => by
      simpa [sys] using (hQmin ▸ hpQ).2 m.val m.property
    have hdir : (⟨v, hvQ⟩ : vectorSpan ℝ Q) ∈ sys.directions (sys.active 0) := by
      refine sys.mem_directions.2 fun m hm => ?_
      have hmℓ : m.val = ℓ := by
        by_contra hne
        have hlt := hp_strict m.val (Finset.mem_erase.2 ⟨hne, m.property⟩)
        have h0m : 0 = m.val p := by simpa [InequalitySystem.active, sys] using hm
        exact hlt.ne h0m.symm
      simp [sys, hmℓ, LinearMap.mem_ker.1 hvker]
    obtain ⟨s, hs_pos, hstep, _⟩ := InequalitySystem.exists_pos_step_mem_locus h0 hdir
    have hval (m : E →ᵃ[ℝ] ℝ) : m (p + s • v) = m.linear (s • v) + m p := by
      simpa only [add_comm p, vadd_eq_add] using m.map_vadd p (s • v)
    have hstep_mem : p + s • v ∈ F := by
      refine ⟨hQmin ▸ ⟨?_, fun m hm => ?_⟩, ?_⟩
      · rw [add_comm, ← vadd_eq_add]
        exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan
          (subset_affineSpan ℝ Q hpQ) ((vectorSpan ℝ Q).smul_mem s hvQ)
      · have hle := hstep ⟨m, hm⟩
        simp only [sys, zero_add, LinearMap.neg_apply, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.coe_smul_of_tower] at hle
        rw [hval]
        linarith
      · rw [hval, map_smul, LinearMap.mem_ker.1 hvker, smul_zero, zero_add, hp0]
    have hvsub : s • v ∈ vectorSpan ℝ F := by
      simpa only [vsub_eq_sub, add_sub_cancel_left] using
        vsub_mem_vectorSpan ℝ hstep_mem ⟨hpQ, hp0⟩
    simpa only [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul] using
      (vectorSpan ℝ F).smul_mem s⁻¹ hvsub

omit [FiniteDimensional ℝ E] in
open Classical in
private lemma minimal_ineq_witness {Q : Set E} (Lmin : Finset (E →ᵃ[ℝ] ℝ))
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    (hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}) :
    ∀ ℓ ∈ Lmin, ∃ w ∈ affineSpan ℝ Q, (∀ m ∈ Lmin.erase ℓ, m w ≤ 0) ∧ 0 < ℓ w := by
  intro ℓ hℓ
  have hsub : Q ⊆ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0} := fun z hz =>
    ⟨subset_affineSpan ℝ Q hz, fun m hm => (hQmin ▸ hz).2 m (Finset.erase_subset ℓ Lmin hm)⟩
  obtain ⟨w, ⟨hw_aff, hw_er⟩, hwQ⟩ :
      ∃ w ∈ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}, w ∉ Q := by
    by_contra! h
    exact hmin ℓ hℓ (Subset.antisymm hsub h)
  refine ⟨w, hw_aff, hw_er, ?_⟩
  by_contra! hle
  exact hwQ (hQmin ▸ ⟨hw_aff, fun m hm =>
    if heq : m = ℓ then heq ▸ hle else hw_er m (Finset.mem_erase.2 ⟨heq, hm⟩)⟩)

open Classical in
private lemma minimal_ineq_strict_point {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    (Lmin : Finset (E →ᵃ[ℝ] ℝ))
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    (hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}) :
    (∀ ℓ ∈ Lmin, ℓ (vertexCentroid Q) < 0) ∧
      ∀ ℓ ∈ Lmin, ∃ p ∈ Q, ℓ p = 0 ∧ ∀ m ∈ Lmin.erase ℓ, m p < 0 := by
  let b := vertexCentroid Q
  have hbQ : b ∈ Q := vertexCentroid_mem hQ hQne
  have hwit := minimal_ineq_witness Lmin hQmin hmin
  have hb_lt : ∀ ℓ ∈ Lmin, ℓ b < 0 := fun ℓ hℓ => by
    obtain ⟨w, hw_aff, _, hlw⟩ := hwit ℓ hℓ
    obtain ⟨y, hyQ, hynz⟩ : ∃ y ∈ Q, ℓ y ≠ 0 := by
      by_contra! hzero
      have hℓw := AffineMap.eqOn_affineSpan (g := (0 : E →ᵃ[ℝ] ℝ)) (fun y hy => hzero y hy) hw_aff
      exact hlw.ne' hℓw
    exact IsPolytope.apply_vertexCentroid_lt hQ hQne (fun z hz => (hQmin ▸ hz).2 ℓ hℓ) hyQ
      (((hQmin ▸ hyQ).2 ℓ hℓ).lt_of_ne hynz)
  refine ⟨hb_lt, fun ℓ hℓ => ?_⟩
  obtain ⟨w, hw_aff, hw_er, hlw⟩ := hwit ℓ hℓ
  have hlb := hb_lt ℓ hℓ
  have hdiff : 0 < ℓ w - ℓ b := sub_pos.2 (hlb.trans hlw)
  let t : ℝ := (-ℓ b) / (ℓ w - ℓ b)
  have ht0 : 0 < t := div_pos (neg_pos.2 hlb) hdiff
  have ht1 : t < 1 := (div_lt_one hdiff).2 (by linarith)
  let p := AffineMap.lineMap b w t
  have hp_eval (φ : E →ᵃ[ℝ] ℝ) : φ p = (1 - t) * φ b + t * φ w := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    ring
  have hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0 := fun m hm => by
    rw [hp_eval m]
    nlinarith [hb_lt m (Finset.erase_subset ℓ Lmin hm), hw_er m hm]
  have hp0 : ℓ p = 0 := by
    rw [hp_eval ℓ]
    linarith [div_mul_cancel₀ (-ℓ b) hdiff.ne']
  refine ⟨p, hQmin ▸ ⟨AffineMap.lineMap_mem t (subset_affineSpan ℝ Q hbQ) hw_aff, fun m hm => ?_⟩,
    hp0, hp_strict⟩
  exact if heq : m = ℓ then heq ▸ hp0.le else (hp_strict m (Finset.mem_erase.2 ⟨heq, hm⟩)).le

open Classical in
private lemma wall_mem_facets_of_strict_witness {Q : Set E} {L₀ : Set (E →ᵃ[ℝ] ℝ)}
    (hL₀ : L₀.Finite) (hQL₀ : Q = {z | ∀ ℓ ∈ L₀, ℓ z ≤ 0}) (hQ : IsPolytope Q)
    {Lmin : Finset (E →ᵃ[ℝ] ℝ)}
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    {b : E} (hbQ : b ∈ Q) {ℓ : E →ᵃ[ℝ] ℝ} (hℓL₀ : ℓ ∈ L₀) (hℓb : ℓ b < 0)
    {p : E} (hpQ : p ∈ Q) (hp0 : ℓ p = 0) (hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0) :
    {z ∈ Q | ℓ z = 0} ∈ facets Q := by
  have hWeq : {z ∈ Q | ℓ z = 0} = {z ∈ Q | ∀ m ∈ ({ℓ} : Set (E →ᵃ[ℝ] ℝ)), m z = 0} := by
    ext z
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  refine ⟨hWeq ▸ isPolytopeFace_of_eq_zero hL₀ hQL₀ (IsPolytope.convex hQ)
    (singleton_subset_iff.2 hℓL₀), ⟨p, hpQ, hp0⟩, ?_⟩
  let φ : vectorSpan ℝ Q →ₗ[ℝ] ℝ := ℓ.linear.domRestrict (vectorSpan ℝ Q)
  have hker_eq : Submodule.map (vectorSpan ℝ Q).subtype φ.ker = vectorSpan ℝ Q ⊓ ℓ.linear.ker := by
    ext v
    simp only [Submodule.mem_map, Submodule.coe_subtype, LinearMap.mem_ker,
      LinearMap.domRestrict_apply, Submodule.mem_inf, φ]
    exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ ⟨u.property, hu⟩, fun ⟨hvQ, hvk⟩ => ⟨⟨v, hvQ⟩, hvk, rfl⟩⟩
  have hdim_ker : affineDim {z ∈ Q | ℓ z = 0} = finrank ℝ φ.ker := by
    rw [affineDim, vectorSpan_facet_eq_inf_ker hQmin hpQ hp0 hp_strict, ← hker_eq]
    exact Submodule.finrank_map_subtype_eq _ _
  let u : vectorSpan ℝ Q := ⟨p -ᵥ b, vsub_mem_vectorSpan ℝ hpQ hbQ⟩
  have hφu : φ u ≠ 0 := by
    have hu : φ u = ℓ p - ℓ b := by
      simpa [φ, u, vsub_eq_sub] using ℓ.linear_apply_vsub p b
    linarith [hp0, hℓb]
  have hrange : φ.range = ⊤ := eq_top_iff.2 fun y _ =>
    ⟨(y / φ u) • u, by simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφu]⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_self] at hrn
  rw [hdim_ker, affineDim]
  omega

/-- **Irredundant facet H-representation of a polytope**: any compact convex polytope
`Q ⊆ E` is cut out inside `affineSpan ℝ Q` by a finite set `Lmin` of affine inequalities `ℓ ≤ 0`,
each defining a distinct geometric facet `{z ∈ Q | ℓ z = 0} ∈ facets Q`, so
`Lmin.card ≤ (facets Q).ncard`. -/
theorem IsPolytope.exists_irredundant_facets_le {Q : Set E} (hQ : IsPolytope Q) :
    ∃ Lmin : Finset (E →ᵃ[ℝ] ℝ),
      Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0} ∧
      Lmin.card ≤ (facets Q).ncard := by
  classical
  rcases Q.subsingleton_or_nontrivial with hQsub | hQn
  · refine ⟨∅, ?_, by simp⟩
    rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · ext z
      simp [AffineSubspace.span_empty]
    · ext z
      simp [hQsub.eq_singleton_of_mem hx₀, AffineSubspace.affineSpan_singleton]
  obtain ⟨_, L₀, hL₀, hQL₀⟩ := isPolytope_iff_isHPolytope.1 hQ
  let L0f : Finset (E →ᵃ[ℝ] ℝ) := hL₀.toFinset
  let Good (L : Finset (E →ᵃ[ℝ] ℝ)) : Prop :=
    Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ L, ℓ z ≤ 0}
  have hL0_good : Good L0f := by
    ext z
    simp only [L0f, hL₀.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun hz => ⟨subset_affineSpan ℝ Q hz, by rwa [hQL₀] at hz⟩,
      fun ⟨_, hz⟩ => by rwa [hQL₀]⟩
  obtain ⟨Lmin, hLmin_mem, hLmin_card⟩ := (L0f.powerset.filter Good).exists_min_image Finset.card
    ⟨L0f, Finset.mem_filter.2 ⟨Finset.mem_powerset_self L0f, hL0_good⟩⟩
  obtain ⟨hLmin_sub, hQmin⟩ := Finset.mem_filter.1 hLmin_mem
  have hLmin_sub' : Lmin ⊆ L0f := Finset.mem_powerset.1 hLmin_sub
  have hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0} :=
    fun ℓ hℓ hbad => by
      have hcard := hLmin_card (Lmin.erase ℓ) (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 ((Finset.erase_subset ℓ Lmin).trans hLmin_sub'), hbad⟩)
      have := Finset.card_erase_lt_of_mem hℓ
      omega
  obtain ⟨hb_lt, hpoint⟩ := minimal_ineq_strict_point hQ hQn.nonempty Lmin hQmin hmin
  choose p_of hpQ hp0 hp_strict using hpoint
  let wall (ℓ : E →ᵃ[ℝ] ℝ) : Set E := {z ∈ Q | ℓ z = 0}
  have hmaps : MapsTo wall (Lmin : Set (E →ᵃ[ℝ] ℝ)) (facets Q) := fun ℓ hℓ =>
    wall_mem_facets_of_strict_witness hL₀ hQL₀ hQ hQmin (vertexCentroid_mem hQ hQn.nonempty)
      (hL₀.mem_toFinset.1 (hLmin_sub' hℓ)) (hb_lt ℓ hℓ) (hpQ ℓ hℓ) (hp0 ℓ hℓ) (hp_strict ℓ hℓ)
  have hinj : InjOn wall (Lmin : Set (E →ᵃ[ℝ] ℝ)) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq => by
    by_contra hne
    have hmem2 : p_of ℓ₁ hℓ₁ ∈ wall ℓ₂ := heq ▸ ⟨hpQ ℓ₁ hℓ₁, hp0 ℓ₁ hℓ₁⟩
    linarith [hp_strict ℓ₁ hℓ₁ ℓ₂ (Finset.mem_erase.2 ⟨Ne.symm hne, hℓ₂⟩), hmem2.2]
  refine ⟨Lmin, hQmin, ?_⟩
  rw [← Set.ncard_coe_finset Lmin, ← hinj.ncard_image]
  exact Set.ncard_le_ncard hmaps.image_subset (IsPolytope.finite_facets hQ)

end IrredundantFacets

end Cslib.Polyhedra

namespace Cslib.ForMathlib

section AffineAndLinearProjections

open Cslib.Polyhedra

/-- Any affine image of a finite-dimensional compact convex polytope with at most `r` facets
yields a polytope extension with at most `r` facets. -/
theorem hasPolytopeExtension_of_affineImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {Q : Set E}
    (hQ : IsPolytope Q) (π : E →ᵃ[ℝ] (ι → ℝ)) (hπ : π '' Q = P) {r : ℕ}
    (hr : (facets Q).ncard ≤ r) :
    HasPolytopeExtension P r := by
  let d := Module.finrank ℝ E
  let eE : E ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun
  let Φ : E →ᵃ[ℝ] ((ι → ℝ) × (Fin d → ℝ)) :=
    { toFun := fun z => (π z, eE z)
      linear := π.linear.prod eE.toLinearMap
      map_vadd' := fun p v => by
        refine Prod.ext ?_ ?_
        · have h := π.map_vadd p v
          rwa [vadd_eq_add, vadd_eq_add] at h
        · change eE (v + p) = eE.toLinearMap v + eE p
          rw [map_add]
          rfl }
  have hInj : Function.Injective Φ := fun x y h =>
    eE.injective (by simpa [Φ] using congrArg Prod.snd h)
  refine ⟨d, Φ '' Q, IsPolytope.image hQ Φ, ?_,
    (ncard_facets_image_of_injective hInj Q).trans_le hr⟩
  rw [← hπ, Set.image_image]
  rfl

/-- Any linear image of a finite-dimensional compact convex polytope with at most `r` facets yields
a polytope extension with at most `r` facets. -/
theorem hasPolytopeExtension_of_linearImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {Q : Set E}
    (hQ : IsPolytope Q) (π : E →ₗ[ℝ] (ι → ℝ)) (hπ : π '' Q = P) {r : ℕ}
    (hr : (facets Q).ncard ≤ r) :
    HasPolytopeExtension P r :=
  hasPolytopeExtension_of_affineImage hQ π.toAffineMap hπ hr

/-- `HasPolytopeExtension P r` holds if and only if `P` is the image of some polytope
`Q ⊆ Fin d → ℝ` with at most `r` facets under a linear map. -/
theorem hasPolytopeExtension_iff_exists_linearImage {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {r : ℕ} :
    HasPolytopeExtension P r ↔
      ∃ (d : ℕ) (Q : Set (Fin d → ℝ)) (π : (Fin d → ℝ) →ₗ[ℝ] (ι → ℝ)),
        IsPolytope Q ∧ π '' Q = P ∧ (facets Q).ncard ≤ r := by
  constructor
  · rintro ⟨d, Q, hQ, hπ, hr⟩
    let E := (ι → ℝ) × (Fin d → ℝ)
    let m := Module.finrank ℝ E
    let eE : E ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ E).equivFun
    let π : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      (LinearMap.fst ℝ (ι → ℝ) (Fin d → ℝ)).comp eE.symm.toLinearMap
    refine ⟨m, eE.toLinearMap.toAffineMap '' Q, π,
      IsPolytope.image hQ eE.toLinearMap.toAffineMap, ?_, ?_⟩
    · rw [← hπ, Set.image_image]
      refine Set.image_congr fun z _ => ?_
      simp only [π, eE, LinearMap.coe_toAffineMap, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.fst_apply]
    · rw [ncard_facets_image_of_injective eE.injective Q]
      exact hr
  · rintro ⟨d, Q, π, hQ, hπ, hr⟩
    exact hasPolytopeExtension_of_linearImage hQ π hπ hr

end AffineAndLinearProjections

section PolytopeExtensionToEF

open Cslib.Polyhedra

open Classical in
private lemma affineMap_apply_pi {κ : Type*} [Fintype κ] (ℓ : (κ → ℝ) →ᵃ[ℝ] ℝ) (z : κ → ℝ) :
    ℓ z = (∑ j : κ, ℓ.linear (Pi.single j 1) * z j) + ℓ 0 := by
  have hval : ℓ z = ℓ.linear z + ℓ 0 := by
    simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd 0 z
  rw [hval]
  conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma hasExtendedFormulation_empty {ι : Type*} [Fintype ι] (r : ℕ) :
    HasExtendedFormulation (∅ : Set (ι → ℝ)) r := by
  refine HasExtendedFormulation.of_le (Nat.zero_le r) ?_
  refine ⟨0, 1, 0, 0, 0, 0, 0, fun _ => (1 : ℝ), fun x => ?_⟩
  simp only [Set.mem_empty_iff_false, Matrix.zero_mulVec, add_zero, le_rfl, true_and, false_iff,
    not_exists]
  intro _ h
  have h0 : (0 : ℝ) = 1 := by
    simpa only [Pi.zero_apply] using congrFun h 0
  exact zero_ne_one h0

private lemma extensionComplexity_le_of_irredundant_hrep {κ : Type*} [Fintype κ]
    {Q' : Set (κ → ℝ)} (hz₀ : ∃ z₀, z₀ ∈ Q') (Lmin : Finset ((κ → ℝ) →ᵃ[ℝ] ℝ))
    (hQ'min : Q' = {z ∈ (affineSpan ℝ Q' : Set (κ → ℝ)) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0}) :
    extensionComplexity Q' ≤ Lmin.card := by
  classical
  obtain ⟨z₀, hz₀⟩ := hz₀
  let W := vectorSpan ℝ Q'
  let eW : ((κ → ℝ) ⧸ W) ≃ₗ[ℝ] (Fin (Module.finrank ℝ ((κ → ℝ) ⧸ W)) → ℝ) :=
    (Module.finBasis ℝ _).equivFun
  let πW : (κ → ℝ) →ₗ[ℝ] _ := eW.toLinearMap.comp W.mkQ
  have hAff_eq (z : κ → ℝ) : z ∈ affineSpan ℝ Q' ↔ πW z = πW z₀ := by
    rw [← AffineSubspace.vsub_left_mem_direction_iff_mem (subset_affineSpan ℝ Q' hz₀),
      direction_affineSpan, vsub_eq_sub, ← Submodule.Quotient.mk_eq_zero W,
      ← Submodule.mkQ_apply W, ← eW.map_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
    simp only [πW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eq_comm]
  let s := Fintype.card Lmin
  let eL : Fin s ≃ Lmin := (Fintype.equivFin Lmin).symm
  let E : Matrix (Fin s) κ ℝ := Matrix.of fun i j => (eL i).val.linear (Pi.single j 1)
  let g : Fin s → ℝ := fun i => -(eL i).val 0
  have hQ'eq : Q' = {z | E *ᵥ z ≤ g} ∩ {z | LinearMap.toMatrix' πW *ᵥ z = πW z₀} := by
    rw [hQ'min]
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, hAff_eq, LinearMap.toMatrix'_mulVec]
    rw [and_comm]
    refine and_congr ⟨fun hz i => ?_, fun hz ℓ hℓ => ?_⟩ Iff.rfl
    · have hle := hz (eL i).val (eL i).property
      rw [affineMap_apply_pi] at hle
      simp only [E, g, mulVec, dotProduct, Matrix.of_apply]
      linarith
    · have hle := hz (eL.symm ⟨ℓ, hℓ⟩)
      simp only [E, g, mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply] at hle
      rw [affineMap_apply_pi]
      linarith
  rw [hQ'eq, ← Fintype.card_coe Lmin]
  simpa only [s, Fintype.card_fin] using extensionComplexity_le
    (inter_mulVec_eq (isExtendedFormulation_setOf_mulVec_le E g) (LinearMap.toMatrix' πW) (πW z₀))

/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3], `(ii) ⇒ (iii)`): if `P ⊆ ι → ℝ` is the
projection of a compact convex polytope `Q` with at most `r` geometric facets, then `P` has an
extended formulation with at most `r` inequalities. -/
theorem HasPolytopeExtension.hasExtendedFormulation {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {r : ℕ} (h : HasPolytopeExtension P r) : HasExtendedFormulation P r := by
  classical
  rcases h with ⟨d, Q, hQ, hπ, hr⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · rw [Set.image_empty] at hπ
    exact hπ ▸ hasExtendedFormulation_empty r
  let Φ : ((ι → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] (ι ⊕ Fin d → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow ι (Fin d) ℝ ℝ).symm
  let Q' : Set (ι ⊕ Fin d → ℝ) := Φ.toLinearMap.toAffineMap '' Q
  obtain ⟨Lmin, hQ'min, hLmin_card⟩ :=
    IsPolytope.exists_irredundant_facets_le (IsPolytope.image hQ Φ.toLinearMap.toAffineMap)
  let linProj : (ι ⊕ Fin d → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z i => z (.inl i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hproj : P = linProj '' Q' := by
    rw [← hπ, Set.image_image]
    rfl
  refine extensionComplexity_le_iff_hasExtendedFormulation.1 ?_
  calc extensionComplexity P = extensionComplexity (linProj '' Q') := by rw [hproj]
    _ ≤ extensionComplexity Q' := extensionComplexity_image_linearMap_le Q' linProj
    _ ≤ Lmin.card := extensionComplexity_le_of_irredundant_hrep (hQne.image _) Lmin hQ'min
    _ ≤ (facets Q').ncard := Nat.cast_le.2 hLmin_card
    _ = (facets Q).ncard := by rw [ncard_facets_image_of_injective Φ.injective Q]
    _ ≤ r := Nat.cast_le.2 hr

end PolytopeExtensionToEF

section SlackMatrixToPolytopeExtension

open Cslib.Polyhedra

open Classical in
private lemma mul_submatrix_active_cols {μ ν : Type*} {r : ℕ}
    (T : Matrix μ (Fin r) ℝ) (U : Matrix (Fin r) ν ℝ)
    (eρ : {k : Fin r // ∃ i : μ, T i k ≠ 0} ≃
      Fin (Fintype.card {k : Fin r // ∃ i : μ, T i k ≠ 0})) :
    Matrix.of (fun i k => T i (eρ.symm k).val) * Matrix.of (fun k j => U (eρ.symm k).val j) =
      T * U := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_equiv eρ.symm _ (fun k => T i k.val * U k.val j) (fun _ => rfl),
    ← Finset.sum_subtype (Finset.univ.filter fun k : Fin r => ∃ i : μ, T i k ≠ 0)
      (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun k => T i k * U k j)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have h0 : T i k = 0 := by_contra fun hne => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, i, hne⟩)
  simp only [h0, zero_mul]

private lemma slackLift_isBounded {ι μ : Type*} [Fintype ι] {d : ℕ}
    {P : Set (ι → ℝ)} (hPbd : Bornology.IsBounded P)
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {T' : Matrix μ (Fin d) ℝ}
    (hT' : ∀ i k, 0 ≤ T' i k) (hactive : ∀ k : Fin d, ∃ i : μ, T' i k ≠ 0)
    {Q : Set ((ι → ℝ) × (Fin d → ℝ))} (hQsubP : Prod.fst '' Q ⊆ P)
    (hQdef : ∀ z ∈ Q, (∀ k, 0 ≤ z.2 k) ∧ A *ᵥ z.1 + T' *ᵥ z.2 = b) :
    Bornology.IsBounded Q := by
  obtain ⟨Cx0, hCx0⟩ := isBounded_iff_forall_norm_le.1 hPbd
  let Cx := max Cx0 0
  have hCx_nn : 0 ≤ Cx := le_max_right _ _
  choose iOf hiOf using hactive
  let bound (k : Fin d) : ℝ := (|b (iOf k)| + (∑ j : ι, |A (iOf k) j|) * Cx) / T' (iOf k) k
  let Cy : ℝ := ∑ k : Fin d, bound k
  have hbound_nn (k : Fin d) : 0 ≤ bound k :=
    div_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hCx_nn)) (hT' (iOf k) k)
  refine isBounded_iff_forall_norm_le.2 ⟨max Cx Cy, fun z hz => ?_⟩
  rcases hQdef z hz with ⟨hy_nn, hEq⟩
  have hx_norm : ‖z.1‖ ≤ Cx := (hCx0 z.1 (hQsubP ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
  have hy_norm : ‖z.2‖ ≤ Cy := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => hbound_nn k)]
    intro k
    have hpos : 0 < T' (iOf k) k := (hT' (iOf k) k).lt_of_ne' (hiOf k)
    have hrow := congrFun hEq (iOf k)
    simp only [Pi.add_apply, mulVec, dotProduct] at hrow
    have hle_sum : T' (iOf k) k * z.2 k ≤ ∑ k' : Fin d, T' (iOf k) k' * z.2 k' :=
      Finset.single_le_sum (fun k' _ => mul_nonneg (hT' (iOf k) k') (hy_nn k')) (Finset.mem_univ k)
    have habs : |∑ j : ι, A (iOf k) j * z.1 j| ≤ (∑ j : ι, |A (iOf k) j|) * Cx :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, ← Real.norm_eq_abs (z.1 j)]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z.1 j).trans hx_norm) (abs_nonneg _)
    have hmul_le : T' (iOf k) k * z.2 k ≤ |b (iOf k)| + (∑ j : ι, |A (iOf k) j|) * Cx := by
      linarith [le_abs_self (b (iOf k)), (abs_le.1 habs).1]
    have hyk_le : z.2 k ≤ bound k := (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hmul_le)
    rw [Real.norm_eq_abs, abs_of_nonneg (hy_nn k)]
    exact hyk_le.trans (Finset.single_le_sum (fun k' _ => hbound_nn k') (Finset.mem_univ k))
  simpa only [Prod.norm_def] using max_le_max hx_norm hy_norm

private theorem hasPolytopeExtension_of_mul_eq_slackMatrix {ι μ ν : Type*} [Fintype ι]
    [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    {r : ℕ} {T : Matrix μ (Fin r) ℝ} {U : Matrix (Fin r) ν ℝ}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) (hTU : T * U = slackMatrix A b V) :
    HasPolytopeExtension P r := by
  classical
  let colActive := {k : Fin r // ∃ i : μ, T i k ≠ 0}
  let d := Fintype.card colActive
  let eρ : colActive ≃ Fin d := Fintype.equivFin colActive
  let T' : Matrix μ (Fin d) ℝ := Matrix.of fun i k => T i (eρ.symm k).val
  have hT' : ∀ i k, 0 ≤ T' i k := fun i k => hT i (eρ.symm k).val
  have hEF := isExtendedFormulation_of_mul_eq_slackMatrix hA hV hT'
    (fun k j => hU (eρ.symm k).val j) ((mul_submatrix_active_cols T U eρ).trans hTU)
  let Q : Set ((ι → ℝ) × (Fin d → ℝ)) :=
    {z | (∀ k : Fin d, 0 ≤ z.2 k) ∧ A *ᵥ z.1 + T' *ᵥ z.2 = b}
  have hπ : Prod.fst '' Q = P := by
    ext x
    rw [hEF x]
    simp only [Q, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, zero_mulVec,
      zero_add, neg_mulVec, one_mulVec, Pi.le_def, Pi.zero_apply, neg_nonpos]
    rfl
  let ineq (k : Fin d) : ((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ :=
    (-((LinearMap.proj k).comp (LinearMap.snd ℝ (ι → ℝ) (Fin d → ℝ)))).toAffineMap
  let eqMap (i : μ) : ((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp (A.mulVecLin.coprod T'.mulVecLin)).toAffineMap -
      AffineMap.const ℝ _ (b i)
  have hineq (k : Fin d) (z) : ineq k z = -z.2 k := rfl
  have heqMap (i : μ) (z) : eqMap i z = (A *ᵥ z.1 + T' *ᵥ z.2) i - b i := rfl
  let L_ineq := Finset.univ.image ineq
  let L_eq := Set.range eqMap
  have hLeq : L_eq.Finite := Set.finite_range eqMap
  have hQeq : Q = {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)} := by
    ext z
    simp only [Q, L_ineq, L_eq, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, hineq, heqMap, neg_nonpos, sub_eq_zero,
      funext_iff, Set.mem_ofPred_eq]
  have hQbd : Bornology.IsBounded Q := slackLift_isBounded
    (IsVPolytope.isBounded ⟨Set.range V, Set.finite_range V, hV⟩) hT'
    (fun k => (eρ.symm k).property) (fun _ hx => hπ ▸ hx) (fun _ hz => hz)
  have hQ : IsPolytope Q := isPolytope_iff_isHPolytope.2
    ⟨hQbd, (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq,
      (L_ineq.finite_toSet.union hLeq).union (hLeq.image _), by rw [hQeq, setOf_ineq_and_eq_eq]⟩
  refine ⟨d, Q, hQ, hπ, ?_⟩
  calc (facets Q).ncard ≤ L_ineq.card := IsPolytope.ncard_facets_le_of_ineq_eq hQ L_ineq hLeq hQeq
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := Finset.card_fin d
    _ ≤ r := by
      simpa only [d, Fintype.card_fin] using
        Fintype.card_subtype_le (fun k : Fin r => ∃ i : μ, T i k ≠ 0)

/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3], `(i) ⇒ (ii)`): if
`(slackMatrix A b V).nonnegRank ≤ r`, then `P` has a polytope extension with at most `r`
geometric facets. -/
theorem hasPolytopeExtension_of_nonnegRank_slackMatrix_le {ι μ ν : Type*} [Fintype ι]
    [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) {r : ℕ}
    (h : (slackMatrix A b V).nonnegRank ≤ r) :
    HasPolytopeExtension P r := by
  obtain ⟨T, U, hT, hU, hTU⟩ := (Matrix.nonnegRank_le_iff).1 h
  exact hasPolytopeExtension_of_mul_eq_slackMatrix hA hV hT hU hTU

end SlackMatrixToPolytopeExtension

section YannakakisTheorem3

open Cslib.Polyhedra

private lemma hasPolytopeExtension_of_subsingleton {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPsub : P.Subsingleton) (r : ℕ) : HasPolytopeExtension P r := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, ∅, isPolytope_empty, Set.image_empty _, ?_⟩
    have hfac : facets (∅ : Set ((ι → ℝ) × (Fin 0 → ℝ))) = ∅ := by
      ext G
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ⟨hPF, hGne, _⟩
      exact hGne.ne_empty (Set.subset_empty_iff.1 hPF.subset)
    rw [hfac, Set.ncard_empty]
    exact Nat.zero_le r
  · rw [hPsub.eq_singleton_of_mem hx₀]
    let Q : Set ((ι → ℝ) × (Fin 0 → ℝ)) := {(x₀, 0)}
    have hQdim : affineDim Q = 0 := by rw [affineDim, vectorSpan_singleton, finrank_bot]
    have hfac : facets Q = ∅ := by
      ext G
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ⟨_, _, hdim⟩
      omega
    exact ⟨0, Q, isPolytope_singleton _, Set.image_singleton, by
      rw [hfac, Set.ncard_empty]
      exact Nat.zero_le r⟩

/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3], `(iii) ⇒ (ii)`): every compact convex polytope
`P ⊆ ι → ℝ` admitting an extended formulation with `r` inequalities is the coordinate projection
of a polytope `Q` with at most `r` geometric facets. -/
theorem HasExtendedFormulation.hasPolytopeExtension_of_isPolytope {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsPolytope P) {r : ℕ} (h : HasExtendedFormulation P r) :
    HasPolytopeExtension P r := by
  classical
  rcases P.subsingleton_or_nontrivial with hPsub | hPn
  · exact hasPolytopeExtension_of_subsingleton hPsub r
  obtain ⟨S, hSfin, hPS⟩ := hP
  obtain ⟨_, L, hLfin, hPL⟩ := isPolytope_iff_isHPolytope.1 ⟨S, hSfin, hPS⟩
  have : Finite L := hLfin.to_subtype
  have : Finite S := hSfin.to_subtype
  let A : Matrix L ι ℝ := Matrix.of fun ℓ j => ℓ.val.linear (Pi.single j 1)
  let b : L → ℝ := fun ℓ => -ℓ.val 0
  let V : S → ι → ℝ := Subtype.val
  have hA : P = {x | A *ᵥ x ≤ b} := by
    rw [hPL]
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def, mulVec, dotProduct, A, b, Matrix.of_apply,
      Subtype.forall]
    refine forall₂_congr fun ℓ _ => ?_
    rw [affineMap_apply_pi ℓ x]
    exact ⟨fun hle => by linarith, fun hle => by linarith⟩
  have hV : P = convexHull ℝ (Set.range V) := by
    simpa only [V, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hPS
  have hxc : extensionComplexity P ≤ r := extensionComplexity_le_iff_hasExtendedFormulation.2 h
  rw [extensionComplexity_eq_nonnegRank_slackMatrix hA hV hPn] at hxc
  exact hasPolytopeExtension_of_nonnegRank_slackMatrix_le hA hV hxc

open _root_.Cslib.ForMathlib.HasExtendedFormulation (hasPolytopeExtension_of_isPolytope) in
/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3], `(iii) ⇔ (ii)`): a compact convex polytope
`P ⊆ ι → ℝ` has an extended formulation with `r` inequalities if and only if it is the projection
of a polytope `Q` with at most `r` geometric facets. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsPolytope P) {r : ℕ} :
    HasExtendedFormulation P r ↔ HasPolytopeExtension P r :=
  ⟨hasPolytopeExtension_of_isPolytope hP, HasPolytopeExtension.hasExtendedFormulation⟩

/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3], under `0 < r`): for any `r > 0`
and any polytope `P ⊆ ι → ℝ` presented by finite H- and V-representations `(A, b)` and `V`, the
following are equivalent:
(i) the slack matrix `Cslib.ForMathlib.Matrix.slackMatrix A b V` has nonnegative rank at most `r`;
(ii) `P` is the projection of a polytope with at most `r` geometric facets;
(iii) `P` has an extended formulation with `r` inequalities. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le {ι μ ν : Type*}
    [Fintype ι] [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ}
    {V : ν → ι → ℝ} (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    {r : ℕ} (hr : 0 < r) :
    (HasExtendedFormulation P r ↔ HasPolytopeExtension P r) ∧
      (HasPolytopeExtension P r ↔ (slackMatrix A b V).nonnegRank ≤ r) := by
  have hP : IsPolytope P := ⟨Set.range V, Set.finite_range V, hV⟩
  have h12 := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hP (r := r)
  have h13 : HasExtendedFormulation P r ↔ (slackMatrix A b V).nonnegRank ≤ r :=
    (extensionComplexity_le_iff_hasExtendedFormulation.symm).trans
      (extensionComplexity_le_iff_nonnegRank_slackMatrix_le hA hV hr)
  exact ⟨h12, h12.symm.trans h13⟩

/-- Intermediate step (not the registered Theorem 3 endpoint; a step after
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3], under `P.Nontrivial`): for any
nontrivial polytope `P ⊆ ι → ℝ` (equivalently `1 ≤ affineDim P`) presented by finite H- and
V-representations `(A, b)` and `V`, the three conditions (i) slack matrix nonnegative rank at most
`r`, (ii) polytope extension with at most `r` facets, and (iii) extended formulation with `r`
inequalities are equivalent for every `r : ℕ`. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    {ι μ ν : Type*} [Fintype ι] [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ}
    {b : μ → ℝ} {V : ν → ι → ℝ} (hA : P = {x | A *ᵥ x ≤ b})
    (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) {r : ℕ} :
    (HasExtendedFormulation P r ↔ HasPolytopeExtension P r) ∧
      (HasPolytopeExtension P r ↔ (slackMatrix A b V).nonnegRank ≤ r) := by
  have hPoly : IsPolytope P := ⟨Set.range V, Set.finite_range V, hV⟩
  have h12 := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hPoly (r := r)
  have h13 : HasExtendedFormulation P r ↔ (slackMatrix A b V).nonnegRank ≤ r := by
    rw [← extensionComplexity_le_iff_hasExtendedFormulation,
      extensionComplexity_eq_nonnegRank_slackMatrix hA hV hP]
  exact ⟨h12, h12.symm.trans h13⟩

end YannakakisTheorem3

end Cslib.ForMathlib
