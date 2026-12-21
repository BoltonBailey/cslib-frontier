/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/PiecewiseLinear.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Polyhedra.Complex

/-!
# Piecewise-linear maps on compact polyhedra

This module defines affine maps on subsets (`IsAffineOn`) and piecewise-linear (PL) maps on compact
polyhedra (`IsPLOn`), and establishes Rourke–Sanderson-style closure rules: continuity,
restriction to subpolyhedra, gluing on finite closed covers and piecewise unions, real linear
combinations, products/tuples, `min`/`max`/`abs`/finite suprema, composition, polyhedrality of
images and preimages, and triangulation compatibility.

## Main definitions

* `Cslib.Polyhedra.IsAffineOn`: `f` agrees with an affine map `E →ᵃ[ℝ] F` on a set `S`.
* `Cslib.Polyhedra.IsPLOn`: `f` is piecewise-linear on a compact polyhedron `P`, meaning `P` is a
  compact polyhedron covered by a finite polytopal complex on whose cells `f` is affine.

## Main results

* `Cslib.Polyhedra.isPLOn_iff_simplicialComplex`,
  `Cslib.Polyhedra.isPLOn_iff_finite_polytope_cover`: equivalent characterizations by finite
  simplicial complexes and finite polytope covers.
* `Cslib.Polyhedra.IsPLOn.continuousOn`: PL maps are continuous on `P`.
* `Cslib.Polyhedra.IsPLOn.restrict`, `Cslib.Polyhedra.IsPLOn.of_finiteCover`,
  `Cslib.Polyhedra.IsPLOn.piecewise_union`: restriction and gluing on finite closed covers.
* `Cslib.Polyhedra.IsPLOn.add`, `Cslib.Polyhedra.IsPLOn.sub`, `Cslib.Polyhedra.IsPLOn.smul`,
  `Cslib.Polyhedra.IsPLOn.sum`, `Cslib.Polyhedra.IsPLOn.prodMk`, `Cslib.Polyhedra.IsPLOn.pi`,
  `Cslib.Polyhedra.IsPLOn.min`, `Cslib.Polyhedra.IsPLOn.max`, `Cslib.Polyhedra.IsPLOn.abs`,
  `Cslib.Polyhedra.IsPLOn.comp`: Rourke–Sanderson-style closure rules.
* `Cslib.Polyhedra.IsPLOn.image_isPolyhedron`,
  `Cslib.Polyhedra.IsPLOn.preimage_inter_isPolyhedron`,
  `Cslib.Polyhedra.exists_triangulation_of_isPLOn_compatible`: images, preimages, and compatible
  triangulations under PL maps.

## References

* [RourkeSanderson1982] (background reference cited by issue #4325; specific chapter and theorem
  locators have not been verified against the original book).
* Issue #4325 notes (`STOC 1056 Lemma B.1` label; unverified against the primary manuscript).
-/

public section

namespace Cslib.Polyhedra

open Set Finset

section BasicAffine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map `f : E → F` is **affine on `S`** if it agrees on `S` with a global affine map
`g : E →ᵃ[ℝ] F`. -/
@[expose] def IsAffineOn (f : E → F) (S : Set E) : Prop :=
  ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g S

theorem IsAffineOn.congr {f f' : E → F} {S : Set E} (h : IsAffineOn f S)
    (heq : Set.EqOn f' f S) : IsAffineOn f' S :=
  h.imp fun _ hg => heq.trans hg

theorem IsAffineOn.mono {f : E → F} {S T : Set E} (hST : S ⊆ T) (h : IsAffineOn f T) :
    IsAffineOn f S :=
  h.imp fun _ hg => hg.mono hST

theorem isAffineOn_empty (f : E → F) : IsAffineOn f ∅ :=
  ⟨AffineMap.const ℝ E 0, fun _ h => False.elim h⟩

theorem IsAffineOn.const (S : Set E) (c : F) : IsAffineOn (fun _ => c) S :=
  ⟨AffineMap.const ℝ E c, fun _ _ => rfl⟩

theorem IsAffineOn.id (S : Set E) : IsAffineOn (id : E → E) S :=
  ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩

theorem IsAffineOn.affineMap (g : E →ᵃ[ℝ] F) (S : Set E) : IsAffineOn g S :=
  ⟨g, fun _ _ => rfl⟩

theorem IsAffineOn.add {f g : E → F} {S : Set E} (hf : IsAffineOn f S) (hg : IsAffineOn g S) :
    IsAffineOn (fun x => f x + g x) S :=
  hf.elim fun a ha => hg.elim fun b hb => ⟨a + b, fun _ hx => congrArg₂ (· + ·) (ha hx) (hb hx)⟩

theorem IsAffineOn.neg {f : E → F} {S : Set E} (hf : IsAffineOn f S) :
    IsAffineOn (fun x => -f x) S :=
  hf.elim fun a ha => ⟨-a, fun _ hx => congrArg (-·) (ha hx)⟩

theorem IsAffineOn.sub {f g : E → F} {S : Set E} (hf : IsAffineOn f S) (hg : IsAffineOn g S) :
    IsAffineOn (fun x => f x - g x) S :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem IsAffineOn.smul {f : E → F} {S : Set E} (c : ℝ) (hf : IsAffineOn f S) :
    IsAffineOn (fun x => c • f x) S :=
  hf.elim fun a ha => ⟨c • a, fun _ hx => congrArg (c • ·) (ha hx)⟩

theorem IsAffineOn.sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {S : Set E}
    (hf : ∀ i ∈ s, IsAffineOn (f i) S) :
    IsAffineOn (fun x => ∑ i ∈ s, f i x) S :=
  (sum_induction f (IsAffineOn · S) (fun _ _ => IsAffineOn.add) (.const S 0) hf).congr
    fun _ _ => (Finset.sum_apply _ _ _).symm

theorem IsAffineOn.prodMk {f : E → F} {g : E → G} {S : Set E} (hf : IsAffineOn f S)
    (hg : IsAffineOn g S) : IsAffineOn (fun x => (f x, g x)) S :=
  hf.elim fun a ha => hg.elim fun b hb => ⟨a.prod b, fun _ hx => Prod.ext (ha hx) (hb hx)⟩

theorem IsAffineOn.fst (S : Set (E × F)) : IsAffineOn (Prod.fst : E × F → E) S :=
  ⟨AffineMap.fst, fun _ _ => rfl⟩

theorem IsAffineOn.snd (S : Set (E × F)) : IsAffineOn (Prod.snd : E × F → F) S :=
  ⟨AffineMap.snd, fun _ _ => rfl⟩

theorem IsAffineOn.pi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] {f : ∀ i, E → H i}
    {S : Set E} (hf : ∀ i, IsAffineOn (f i) S) :
    IsAffineOn (fun x i => f i x) S :=
  ⟨AffineMap.pi fun i => (hf i).choose, fun _ hx => funext fun i => (hf i).choose_spec hx⟩

theorem IsAffineOn.comp {f : E → F} {g : F → G} {S : Set E} {T : Set F}
    (hf : IsAffineOn f S) (hg : IsAffineOn g T) (hST : MapsTo f S T) :
    IsAffineOn (g ∘ f) S :=
  hf.elim fun a ha => hg.elim fun b hb => ⟨b.comp a, (hb.comp_right hST).trans ha.comp_left⟩

theorem IsAffineOn.map_convex_combo {f : E → F} {S : Set E} (hf : IsAffineOn f S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (hab : a + b = 1)
    (hxy : a • x + b • y ∈ S) :
    f (a • x + b • y) = a • f x + b • f y := by
  rcases hf with ⟨g, hg⟩
  rw [hg hxy, hg hx, hg hy, eq_sub_of_add_eq hab, ← AffineMap.lineMap_apply_module,
    g.apply_lineMap, AffineMap.lineMap_apply_module]

end BasicAffine

section GeneralTarget

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsAffineOn.image_isPolytope {f : E → F} {P : Set E}
    (hP : IsPolytope P) (hf : IsAffineOn f P) : IsPolytope (f '' P) :=
  hf.elim fun g hg => hg.image_eq ▸ hP.image g

/-- Shared schema for functions on a compact polyhedron `P` satisfying a local cell predicate
`PropCell` on every cell of a finite polytopal complex covering `P`. -/
@[expose] def IsPiecewiseOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (PropCell : (E → F) → Set E → Prop) (P : Set E) (f : E → F) : Prop :=
  ∃ C : PolytopalComplex E, C.space = P ∧ ∀ Q ∈ C.cells, PropCell f Q

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPiecewiseOn_congr {PropCell : (E → F) → Set E → Prop}
    (hcongr : ∀ {g g' : E → F} {S : Set E}, Set.EqOn g' g S → PropCell g S → PropCell g' S)
    {P : Set E} {f f' : E → F} (hf : IsPiecewiseOn PropCell P f) (heq : Set.EqOn f' f P) :
    IsPiecewiseOn PropCell P f' :=
  hf.imp fun C ⟨hC, h⟩ => ⟨hC, fun _ hQ => hcongr (heq.mono (hC ▸ C.subset_space hQ)) (h _ hQ)⟩

omit [NormedSpace ℝ F] in
theorem isPiecewiseOn_continuousOn {PropCell : (E → F) → Set E → Prop}
    (hcont : ∀ {g : E → F} {S : Set E}, PropCell g S → ContinuousOn g S)
    {P : Set E} {f : E → F} (hf : IsPiecewiseOn PropCell P f) : ContinuousOn f P := by
  rcases hf with ⟨C, rfl, h⟩
  have := C.finite_cells.to_subtype
  rw [PolytopalComplex.space, biUnion_eq_iUnion]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun Q => (C.isPolytope_of_mem Q.property).isClosed) fun Q => hcont (h Q Q.property)

/-- A map `f : E → F` is **piecewise-linear on `P`** (`IsPLOn P f`) if `P` is a compact
polyhedron admitted as the space of a finite polytopal complex on whose cells `f` is affine. -/
@[expose] def IsPLOn (P : Set E) (f : E → F) : Prop :=
  IsPiecewiseOn IsAffineOn P f

theorem IsPLOn.congr {P : Set E} {f f' : E → F} (hf : IsPLOn P f) (heq : Set.EqOn f' f P) :
    IsPLOn P f' :=
  isPiecewiseOn_congr (fun heq hg => hg.congr heq) hf heq

theorem IsPLOn.neg {P : Set E} {f : E → F} (hf : IsPLOn P f) : IsPLOn P (fun x => -f x) :=
  hf.imp fun _ ⟨hC, h⟩ => ⟨hC, fun _ hQ => (h _ hQ).neg⟩

theorem IsPLOn.smul {P : Set E} (c : ℝ) {f : E → F} (hf : IsPLOn P f) :
    IsPLOn P (fun x => c • f x) :=
  hf.imp fun _ ⟨hC, h⟩ => ⟨hC, fun _ hQ => (h _ hQ).smul c⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPiecewiseOn_empty (PropCell : (E → F) → Set E → Prop) (f : E → F) :
    IsPiecewiseOn PropCell (∅ : Set E) f :=
  ⟨.empty, PolytopalComplex.space_empty, fun _ hQ =>
    (PolytopalComplex.empty.nonempty_of_mem hQ).elim fun _ hx =>
      (PolytopalComplex.space_empty (E := E) ▸ PolytopalComplex.empty.subset_space hQ hx).elim⟩

theorem isPLOn_empty (f : E → F) : IsPLOn (∅ : Set E) f :=
  isPiecewiseOn_empty IsAffineOn f

private lemma biUnion_cells_inter_preimage (CP : PolytopalComplex E) (CF : PolytopalComplex F)
    {f : E → F} {g : Set E → E → F} (hg : ∀ Q ∈ CP.cells, Set.EqOn f (g Q) Q) :
    (⋃ S ∈ (fun p : Set E × Set F => p.1 ∩ g p.1 ⁻¹' p.2) '' (CP.cells ×ˢ CF.cells), S) =
      CP.space ∩ f ⁻¹' CF.space := by
  ext x
  simp only [biUnion_image, mem_iUnion, mem_prod, Prod.exists, mem_inter_iff, Set.mem_preimage,
    PolytopalComplex.mem_space_iff, exists_prop]
  exact ⟨fun ⟨Q, R, ⟨hQ, hR⟩, hxQ, hxR⟩ => ⟨⟨Q, hQ, hxQ⟩, ⟨R, hR, hg Q hQ hxQ ▸ hxR⟩⟩,
    fun ⟨⟨Q, hQ, hxQ⟩, ⟨R, hR, hxR⟩⟩ => ⟨Q, R, ⟨hQ, hR⟩, hxQ, hg Q hQ hxQ ▸ hxR⟩⟩

end GeneralTarget

section SchemaFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPiecewiseOn_iff_simplicialComplex {F : Type*} {PropCell : (E → F) → Set E → Prop}
    (hmono : ∀ {g : E → F} {S T : Set E}, T ⊆ S → PropCell g S → PropCell g T)
    {P : Set E} {f : E → F} :
    IsPiecewiseOn PropCell P f ↔
      ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
        ∀ s ∈ K.faces, PropCell f (convexHull ℝ (s : Set E)) :=
  ⟨fun ⟨C, hC, hp⟩ => ⟨C.barycentricSubdivision, C.barycentricSubdivision_faces_finite,
      C.barycentricSubdivision_space.trans hC, fun _ hs =>
        (C.barycentricSubdivision_simplex_subset hs).elim fun _ ⟨hQ, hsub⟩ => hmono hsub (hp _ hQ)⟩,
    fun ⟨K, hfin, hK, hp⟩ => ⟨.ofSimplicialComplex K hfin,
      (PolytopalComplex.space_ofSimplicialComplex K hfin).trans hK, fun _ h =>
        (PolytopalComplex.cells_ofSimplicialComplex K hfin ▸ h).elim fun _ ⟨h, e⟩ => e ▸ hp _ h⟩⟩

theorem isPiecewiseOn_iff_finite_polytope_cover {F : Type*} {PropCell : (E → F) → Set E → Prop}
    (hmono : ∀ {g : E → F} {S T : Set E}, T ⊆ S → PropCell g S → PropCell g T)
    {P : Set E} {f : E → F} :
    IsPiecewiseOn PropCell P f ↔ ∃ ℱ : Set (Set E), ℱ.Finite ∧
      (∀ Q ∈ ℱ, IsPolytope Q ∧ PropCell f Q) ∧ P = ⋃ Q ∈ ℱ, Q :=
  ⟨fun ⟨C, hC, hp⟩ => ⟨C.cells, C.finite_cells, fun Q hQ => ⟨C.isPolytope_of_mem hQ, hp Q hQ⟩,
      hC.symm⟩,
    fun ⟨_, hℱ, hcov, hP⟩ => ⟨.ofFinitePolytopes hℱ fun _ h => (hcov _ h).1,
      (PolytopalComplex.space_ofFinitePolytopes hℱ _).trans hP.symm, fun _ hS =>
        (PolytopalComplex.ofFinitePolytopes_cell_subset hℱ _ hS).elim fun _ ⟨hQ, hSQ⟩ =>
          hmono hSQ (hcov _ hQ).2⟩⟩

theorem isPiecewiseOn_of_finiteCover {F : Type*} {PropCell : (E → F) → Set E → Prop}
    (hmono : ∀ {g : E → F} {S T : Set E}, T ⊆ S → PropCell g S → PropCell g T)
    {ι : Type*} [Finite ι] {P : Set E} {Q : ι → Set E}
    {f : E → F} (hcov : (⋃ i, Q i) = P) (hf : ∀ i, IsPiecewiseOn PropCell (Q i) f) :
    IsPiecewiseOn PropCell P f := by
  choose C hC using hf
  exact (isPiecewiseOn_iff_finite_polytope_cover (PropCell := PropCell) hmono).2
    ⟨⋃ i, (C i).cells, Set.finite_iUnion fun i => (C i).finite_cells,
      fun R hR => (mem_iUnion.1 hR).elim fun i hi => ⟨(C i).isPolytope_of_mem hi, (hC i).2 R hi⟩,
      (hcov.symm.trans (iUnion_congr fun i => (hC i).1.symm)).trans (biUnion_iUnion _ _).symm⟩

open Classical in
theorem isPiecewiseOn_piecewise_union {F : Type*} {PropCell : (E → F) → Set E → Prop}
    (hmono : ∀ {g : E → F} {S T : Set E}, T ⊆ S → PropCell g S → PropCell g T)
    (hcongr : ∀ {g g' : E → F} {S : Set E}, Set.EqOn g' g S → PropCell g S → PropCell g' S)
    {P Q : Set E} {f g : E → F}
    (hf : IsPiecewiseOn PropCell P f) (hg : IsPiecewiseOn PropCell Q g)
    (hagree : ∀ x ∈ P ∩ Q, f x = g x) :
    IsPiecewiseOn PropCell (P ∪ Q) (fun x => if x ∈ P then f x else g x) :=
  isPiecewiseOn_of_finiteCover (PropCell := PropCell) (f := fun x => if x ∈ P then f x else g x)
    hmono Set.union_eq_iUnion.symm fun
    | true => isPiecewiseOn_congr hcongr hf fun _ hx => ite_eq_left hx
    | false => isPiecewiseOn_congr hcongr hg fun x hx =>
        if hxP : x ∈ P then (ite_eq_left hxP).trans (hagree x ⟨hxP, hx⟩) else ite_eq_right hxP

theorem isPiecewiseOn_restrict {F : Type*} {PropCell : (E → F) → Set E → Prop}
    (hmono : ∀ {g : E → F} {S T : Set E}, T ⊆ S → PropCell g S → PropCell g T)
    {P Q : Set E} {f : E → F} (hf : IsPiecewiseOn PropCell P f)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) : IsPiecewiseOn PropCell Q f := by
  rcases hf with ⟨CP, rfl, hprop⟩
  obtain ⟨CQ, rfl⟩ := isPolyhedron_iff_exists_polytopalComplex.1 hQ
  exact (isPiecewiseOn_iff_finite_polytope_cover (PropCell := PropCell) hmono).2 ⟨_,
    (CP.finite_cells.prod CQ.finite_cells).image _,
    fun _ ⟨⟨RP, RQ⟩, ⟨hRP, hRQ⟩, h⟩ => h ▸ ⟨(CP.isPolytope_of_mem hRP).inter
      (CQ.isPolytope_of_mem hRQ), hmono inter_subset_left (hprop RP hRP)⟩,
    (inter_eq_right.2 hQP).symm.trans
      (biUnion_cells_inter_preimage CP CQ (f := id) (g := fun _ => id) fun _ _ _ _ => rfl).symm⟩

theorem isPiecewiseOn_exists_common_complex {F G : Type*}
    {Prop₁ : (E → F) → Set E → Prop} {Prop₂ : (E → G) → Set E → Prop}
    (hmono₁ : ∀ {f : E → F} {S T : Set E}, T ⊆ S → Prop₁ f S → Prop₁ f T)
    (hmono₂ : ∀ {g : E → G} {S T : Set E}, T ⊆ S → Prop₂ g S → Prop₂ g T)
    {P : Set E} {f : E → F} {g : E → G}
    (hf : IsPiecewiseOn Prop₁ P f) (hg : IsPiecewiseOn Prop₂ P g) :
    ∃ C : PolytopalComplex E, C.space = P ∧
      (∀ Q ∈ C.cells, Prop₁ f Q) ∧ (∀ Q ∈ C.cells, Prop₂ g Q) := by
  obtain ⟨⟨Cf, rfl, hp₁⟩, Cg, hCg, hp₂⟩ := And.intro hf hg
  obtain ⟨K, hKfin, hKsp, href⟩ := exists_common_refinement Cf Cg hCg.symm
  refine ⟨.ofSimplicialComplex K hKfin, by simp [hKsp], ?_, ?_⟩ <;>
    simp only [PolytopalComplex.cells_ofSimplicialComplex, mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
  · exact fun s hs => (href s hs).1.elim fun _ ⟨hR, hsub⟩ => hmono₁ hsub (hp₁ _ hR)
  · exact fun s hs => (href s hs).2.elim fun _ ⟨hR, hsub⟩ => hmono₂ hsub (hp₂ _ hR)

end SchemaFiniteDim

section FiniteDim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPLOn.isPolyhedron {P : Set E} {f : E → F} (hf : IsPLOn P f) : IsPolyhedron P :=
  hf.elim fun C ⟨hC, _⟩ => isPolyhedron_iff_exists_polytopalComplex.2 ⟨C, hC⟩

theorem IsAffineOn.continuousOn {f : E → F} {S : Set E} (hf : IsAffineOn f S) :
    ContinuousOn f S :=
  hf.elim fun g hg => g.continuous_of_finiteDimensional.continuousOn.congr hg

theorem isPLOn_iff_simplicialComplex {P : Set E} {f : E → F} :
    IsPLOn P f ↔ ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      ∀ s ∈ K.faces, IsAffineOn f (convexHull ℝ (s : Set E)) :=
  isPiecewiseOn_iff_simplicialComplex (fun hsub hg => hg.mono hsub)

theorem isPLOn_iff_finite_polytope_cover {P : Set E} {f : E → F} :
    IsPLOn P f ↔ ∃ ℱ : Set (Set E), ℱ.Finite ∧
      (∀ Q ∈ ℱ, IsPolytope Q ∧ IsAffineOn f Q) ∧ P = ⋃ Q ∈ ℱ, Q :=
  isPiecewiseOn_iff_finite_polytope_cover (fun hsub hg => hg.mono hsub)

theorem IsPLOn.affineMap {P : Set E} (hP : IsPolyhedron P) (g : E →ᵃ[ℝ] F) : IsPLOn P g :=
  (isPolyhedron_iff_exists_polytopalComplex.1 hP).imp fun _ hC => ⟨hC, fun Q _ => .affineMap g Q⟩

theorem IsPLOn.const {P : Set E} (hP : IsPolyhedron P) (c : F) :
    IsPLOn P (fun _ => c) :=
  IsPLOn.affineMap hP (AffineMap.const ℝ E c)

theorem IsPLOn.id {P : Set E} (hP : IsPolyhedron P) : IsPLOn P (id : E → E) :=
  IsPLOn.affineMap hP (AffineMap.id ℝ E)

theorem IsPLOn.continuousOn {P : Set E} {f : E → F} (hf : IsPLOn P f) : ContinuousOn f P :=
  isPiecewiseOn_continuousOn (fun h => h.continuousOn) hf

theorem IsPLOn.of_finiteCover {ι : Type*} [Finite ι] {P : Set E} {Q : ι → Set E}
    {f : E → F} (hcov : (⋃ i, Q i) = P) (hf : ∀ i, IsPLOn (Q i) f) : IsPLOn P f :=
  isPiecewiseOn_of_finiteCover (fun hsub hg => hg.mono hsub) hcov hf

open Classical in
theorem IsPLOn.piecewise_union {P Q : Set E} {f g : E → F} (hf : IsPLOn P f) (hg : IsPLOn Q g)
    (hagree : ∀ x ∈ P ∩ Q, f x = g x) :
    IsPLOn (P ∪ Q) (fun x => if x ∈ P then f x else g x) :=
  isPiecewiseOn_piecewise_union (fun h => (·.mono h)) (fun h => (·.congr h)) hf hg hagree

theorem IsPLOn.restrict {P Q : Set E} {f : E → F} (hf : IsPLOn P f)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) : IsPLOn Q f :=
  isPiecewiseOn_restrict (fun hsub hg => hg.mono hsub) hf hQ hQP

theorem IsPLOn.exists_common_complex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Set E} {f : E → F} {g : E → G}
    (hf : IsPLOn P f) (hg : IsPLOn P g) :
    ∃ C : PolytopalComplex E, C.space = P ∧
      (∀ Q ∈ C.cells, IsAffineOn f Q) ∧ (∀ Q ∈ C.cells, IsAffineOn g Q) :=
  isPiecewiseOn_exists_common_complex (fun h => (·.mono h)) (fun h => (·.mono h)) hf hg

theorem IsPLOn.add {P : Set E} {f g : E → F} (hf : IsPLOn P f) (hg : IsPLOn P g) :
    IsPLOn P (fun x => f x + g x) :=
  (hf.exists_common_complex hg).imp fun _ ⟨h, a, b⟩ => ⟨h, fun _ hQ => (a _ hQ).add (b _ hQ)⟩

theorem IsPLOn.sub {P : Set E} {f g : E → F} (hf : IsPLOn P f) (hg : IsPLOn P g) :
    IsPLOn P (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem IsPLOn.sum {ι : Type*} (s : Finset ι) {P : Set E} (hP : IsPolyhedron P)
    {f : ι → E → F} (hf : ∀ i ∈ s, IsPLOn P (f i)) :
    IsPLOn P (fun x => ∑ i ∈ s, f i x) :=
  (sum_induction f (IsPLOn P) (fun _ _ => IsPLOn.add) (.const hP 0) hf).congr
    fun _ _ => (Finset.sum_apply _ _ _).symm

theorem IsPLOn.prodMk {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Set E} {f : E → F} {g : E → G}
    (hf : IsPLOn P f) (hg : IsPLOn P g) : IsPLOn P (fun x => (f x, g x)) :=
  (hf.exists_common_complex hg).imp fun _ ⟨h, a, b⟩ => ⟨h, fun _ hQ => (a _ hQ).prodMk (b _ hQ)⟩

theorem IsPLOn.fst [FiniteDimensional ℝ F] {P : Set (E × F)} (hP : IsPolyhedron P) :
    IsPLOn P (Prod.fst : E × F → E) :=
  IsPLOn.affineMap hP AffineMap.fst

theorem IsPLOn.snd [FiniteDimensional ℝ F] {P : Set (E × F)} (hP : IsPolyhedron P) :
    IsPLOn P (Prod.snd : E × F → F) :=
  IsPLOn.affineMap hP AffineMap.snd

theorem IsPLOn.pi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {P : Set E} (hP : IsPolyhedron P)
    {f : ∀ i, E → H i} (hf : ∀ i, IsPLOn P (f i)) :
    IsPLOn P (fun x i => f i x) := by
  rcases isEmpty_or_nonempty ι with hemp | _
  · exact (IsPLOn.const hP isEmptyElim).congr fun _ _ => funext isEmptyElim
  · choose C hC using hf
    obtain ⟨K, hKfin, hKsp, href⟩ :=
      exists_common_refinement_of_finite_complexes C fun i => (hC i).1
    exact isPLOn_iff_simplicialComplex.2 ⟨K, hKfin, hKsp, fun s hs => IsAffineOn.pi fun i =>
      (href s hs i).elim fun _ ⟨hR, hsub⟩ => ((hC i).2 _ hR).mono hsub⟩

theorem IsPLOn.min {P : Set E} {f g : E → ℝ} (hf : IsPLOn P f) (hg : IsPLOn P g) :
    IsPLOn P (fun x => min (f x) (g x)) := by
  obtain ⟨C, rfl, hf', hg'⟩ := hf.exists_common_complex hg
  have := C.finite_cells.to_subtype
  refine IsPLOn.of_finiteCover (biUnion_eq_iUnion _ _).symm fun Q => ?_
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (hf' Q Q.property) (hg' Q Q.property)
  let D := (PolytopalComplex.ofPolytope (C.isPolytope_of_mem Q.property)).splitComplex (a - b)
  have hD : D.space = Q :=
    (PolytopalComplex.space_splitComplex _ _).trans (PolytopalComplex.space_ofPolytope _)
  refine ⟨D, hD, fun R hR => ?_⟩
  have hr : R ⊆ Q := hD ▸ D.subset_space hR
  exact (PolytopalComplex.splitComplex_signs hR).elim
    (fun h => ⟨a, fun x hx => by simpa [ha (hr hx), hb (hr hx)] using sub_nonpos.1 (h x hx)⟩)
    (fun h => ⟨b, fun x hx => by simpa [ha (hr hx), hb (hr hx)] using sub_nonneg.1 (h x hx)⟩)

theorem IsPLOn.max {P : Set E} {f g : E → ℝ} (hf : IsPLOn P f) (hg : IsPLOn P g) :
    IsPLOn P (fun x => max (f x) (g x)) :=
  (hf.neg.min hg.neg).neg.congr fun x _ => by simp only [min_neg_neg, neg_neg]

theorem IsPLOn.abs {P : Set E} {f : E → ℝ} (hf : IsPLOn P f) :
    IsPLOn P (fun x => |f x|) :=
  (hf.max hf.neg).congr fun x _ => by rw [abs_eq_max_neg]

theorem IsPLOn.finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {P : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsPLOn P (f i)) :
    IsPLOn P (fun x => s.sup' hs fun i => f i x) :=
  (Finset.sup'_induction hs f (p := IsPLOn P) (fun _ ha _ hb => ha.max hb) hf).congr
    fun _ _ => (Finset.sup'_apply hs f _).symm

theorem IsPLOn.finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {P : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsPLOn P (f i)) :
    IsPLOn P (fun x => s.inf' hs fun i => f i x) :=
  (Finset.inf'_induction hs f (p := IsPLOn P) (fun _ ha _ hb => ha.min hb) hf).congr
    fun _ _ => (Finset.inf'_apply hs f _).symm

/-- Pull back a finite polytopal complex `CF` covering a target region along a PL map `f : E → F`
defined on `P` to get a finite polytopal complex covering `P ∩ f ⁻¹' CF.space`, on each cell of
which `f` is affine and maps into a single cell of `CF`. -/
theorem IsPLOn.exists_preimage_complex [FiniteDimensional ℝ F] {P : Set E} {f : E → F}
    (hf : IsPLOn P f) (CF : PolytopalComplex F) :
    ∃ D : PolytopalComplex E, D.space = P ∩ f ⁻¹' CF.space ∧
      ∀ S ∈ D.cells, IsAffineOn f S ∧ ∃ R ∈ CF.cells, f '' S ⊆ R := by
  rcases hf with ⟨CP, rfl, haff⟩
  choose! aOf haOf using haff
  let ℱ := (fun p : Set E × Set F => p.1 ∩ aOf p.1 ⁻¹' p.2) '' (CP.cells ×ˢ CF.cells)
  have hℱ : ℱ.Finite := (CP.finite_cells.prod CF.finite_cells).image _
  have hpoly : ∀ S ∈ ℱ, IsPolytope S := fun _ ⟨⟨Q, R⟩, ⟨hQ, hR⟩, h⟩ =>
    h ▸ (CP.isPolytope_of_mem hQ).preimage_inter (CF.isPolytope_of_mem hR) (aOf Q)
  refine ⟨.ofFinitePolytopes hℱ hpoly, (PolytopalComplex.space_ofFinitePolytopes hℱ hpoly).trans
    (biUnion_cells_inter_preimage CP CF haOf), fun S hS => ?_⟩
  obtain ⟨_, ⟨⟨Q, R⟩, ⟨hQ, hR⟩, rfl⟩, h⟩ := PolytopalComplex.ofFinitePolytopes_cell_subset hℱ _ hS
  exact ⟨⟨aOf Q, (haOf Q hQ).mono (h.trans inter_subset_left)⟩, R, hR,
    fun _ ⟨_, hx, hEq⟩ => hEq ▸ haOf Q hQ (h hx).1 ▸ (h hx).2⟩

theorem IsPLOn.comp [FiniteDimensional ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Set E} {T : Set F} {f : E → F} {g : F → G}
    (hf : IsPLOn P f) (hg : IsPLOn T g) (hmaps : MapsTo f P T) :
    IsPLOn P (g ∘ f) :=
  hg.elim fun CT ⟨hCT, haff_g⟩ => (hf.exists_preimage_complex CT).imp fun _ ⟨hDsp, hDcell⟩ =>
    ⟨hDsp.trans (hCT ▸ inter_eq_left.2 hmaps), fun S hS =>
      let ⟨hS', R, hR, hsub⟩ := hDcell S hS
      hS'.comp (haff_g R hR) fun _ hx => hsub ⟨_, hx, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
theorem IsPLOn.image_isPolyhedron [FiniteDimensional ℝ F] {P : Set E} {f : E → F}
    (hf : IsPLOn P f) : IsPolyhedron (f '' P) :=
  hf.elim fun C ⟨hC, haff⟩ => hC ▸ isPolyhedron_iff_finite_union_polytopes.2
    ⟨(f '' ·) '' C.cells, C.finite_cells.image _,
      fun _ ⟨Q, hQ, hEq⟩ => hEq ▸ (haff Q hQ).image_isPolytope (C.isPolytope_of_mem hQ),
      by rw [PolytopalComplex.space, Set.image_iUnion₂, Set.biUnion_image]⟩

theorem IsPLOn.preimage_inter_isPolyhedron [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}
    {f : E → F} (hf : IsPLOn P f) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∩ f ⁻¹' Q) :=
  isPolyhedron_iff_exists_polytopalComplex.2 <| (isPolyhedron_iff_exists_polytopalComplex.1 hQ).elim
    fun CQ hCQ => (hf.exists_preimage_complex CQ).imp fun _ h => hCQ ▸ h.1

/-- Given a PL map `f : E → F` on `P` and a finite polytopal complex `CF` covering `f '' P`, there
is a finite triangulation `KE` of `P` on whose every simplex `f` is affine and maps into a single
cell of `CF`. Cited in issue #4325 notes as `STOC 1056 Lemma B.1(2)` (unverified against the
primary manuscript). -/
theorem exists_triangulation_of_isPLOn_compatible [FiniteDimensional ℝ F] {P : Set E} {f : E → F}
    (hf : IsPLOn P f) (CF : PolytopalComplex F) (hcov : f '' P ⊆ CF.space) :
    ∃ KE : Geometry.SimplicialComplex ℝ E, KE.faces.Finite ∧ KE.space = P ∧
      ∀ s ∈ KE.faces, IsAffineOn f (convexHull ℝ (s : Set E)) ∧
        ∃ R ∈ CF.cells, f '' convexHull ℝ (s : Set E) ⊆ R := by
  obtain ⟨D, hDsp, hDcell⟩ := hf.exists_preimage_complex CF
  exact ⟨D.barycentricSubdivision, D.barycentricSubdivision_faces_finite,
    (D.barycentricSubdivision_space.trans hDsp).trans (inter_eq_left.2 (image_subset_iff.1 hcov)),
    fun _ hs => let ⟨S, hSD, hsS⟩ := D.barycentricSubdivision_simplex_subset hs
      let ⟨haffS, R, hR, hsubR⟩ := hDcell S hSD
      ⟨haffS.mono hsS, R, hR, (image_mono hsS).trans hsubR⟩⟩

end FiniteDim

end Cslib.Polyhedra
