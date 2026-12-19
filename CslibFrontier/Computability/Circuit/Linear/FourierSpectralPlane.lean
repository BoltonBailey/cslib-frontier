/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.LabelCopying
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.SpectralConvexity
import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle

/-!
# Euclidean spectral prices, triangle half-perimeter law, and midpoint label copying

This module equips Euclidean spaces `EuclideanSpace ℝ (Fin k)` (in particular `Plane :=
EuclideanSpace ℝ (Fin 2)`) with their canonical dilation/geodesic cone `euclideanSiteCone` and
derives the Euclidean geometric laws needed for batched Fourier lower bounds directly on canonical
`Cslib.PartyTensor.SpectralSpace`:

1. **Homogeneous convex spectral space from `TwoCases.FlatCase`:**
   `exists_spectralEuclidean_of_flatCase` (and its planar specialization
   `exists_spectralPlane_of_flatCase`) produces a `SpectralSpace` whose tensor prices are
   positively `1`-homogeneous, jointly convex, sublinear (`price_add_le_of_homogeneous_convex`),
   and translation-invariant (`price_add_const_of_homogeneous_convex`).
2. **Exact triangle half-perimeter law:**
   Over any infinite field `K`, symmetrizing `S.delta` produces a
   `Cslib.Geometry.SymmetricSubmodularWidth`; combining `SymmetricSubmodularWidth.apply_triangle`
   with `SpectralSpace.two_mul_delta_le_perimeter` forces
   `S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2`
   (`delta_triangle_eq_half_perimeter`).
3. **Zero-cost midpoint copying:**
   Specializing `SpectralSpace.price_appendLabel_le` to opposite Euclidean points `z b = -z a` and
   origin `z c = 0` shows that copying a matched label to the midpoint has zero extra price
   (`price_appendLabel_midpoint_le`).

## Main definitions

* `Cslib.Circuits.euclideanSiteCone`: canonical dilation/geodesic cone on
  `EuclideanSpace ℝ (Fin k)`.
* `Cslib.Circuits.Plane`, `Cslib.Circuits.planeSiteCone`: planar (`k = 2`) abbreviations.

## Main results

* `Cslib.Circuits.exists_spectralEuclidean_of_flatCase`,
  `Cslib.Circuits.exists_spectralPlane_of_flatCase`: `TwoCases.FlatCase K` yields a homogeneous,
  jointly convex Euclidean (and planar) `SpectralSpace`.
* `Cslib.Circuits.price_add_le_of_homogeneous_convex`,
  `Cslib.Circuits.price_add_const_of_homogeneous_convex`: sublinearity and translation invariance.
* `Cslib.Circuits.delta_translate_of_homogeneous_convex`,
  `Cslib.Circuits.delta_add_le_of_homogeneous_convex`: translation invariance and Minkowski
  subadditivity of `S.delta`.
* `Cslib.Circuits.delta_triangle_eq_half_perimeter`, `Cslib.Circuits.price_unit_triangle`: exact
  Euclidean triangle half-perimeter formula for `S.delta` and `unit K (Fin 3) q`.
* `Cslib.Circuits.price_appendLabel_midpoint_le`: zero-cost copying to the origin from opposite
  sites.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 2
-/

public section

namespace Cslib.Circuits

open Finset Cslib.PartyTensor
open scoped Pointwise

/-- Canonical dilation and affine-segment `SiteCone` structure on `EuclideanSpace ℝ (Fin k)`. -/
@[expose] noncomputable def euclideanSiteCone (k : ℕ) :
    SubspaceExpr.SiteCone (EuclideanSpace ℝ (Fin k)) where
  tip := 0
  dil c x := c • x
  dil_one x := one_smul ℝ x
  dil_zero x := zero_smul ℝ x
  dil_mul c c' x := smul_smul c c' x
  continuous_dil x := continuous_id.smul continuous_const
  geo x y t := (1 - t) • x + t • y
  geo_self x t := by module
  geo_tip y t := by simp

/-- The Euclidean plane `ℝ²` used for planar spectral placements. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Canonical dilation and affine-segment `SiteCone` structure on `Plane`. -/
noncomputable abbrev planeSiteCone : SubspaceExpr.SiteCone Plane := euclideanSiteCone 2

private theorem isPointAt_euclidean {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    CAT0.IsPointAt x y t ((1 - t) • x + t • y) := by
  intro z
  have hz : z - ((1 - t) • x + t • y) = (1 - t) • (z - x) + t • (z - y) := by module
  have hxy : x - y = (z - y) - (z - x) := by abel
  have h1 := norm_add_sq_real ((1 - t) • (z - x)) (t • (z - y))
  have h2 := norm_sub_sq_real (z - y) (z - x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  rw [real_inner_comm (z - x) (z - y)] at h2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hz, hxy, h1, h2]
  exact le_of_eq (by ring)

/-- Under `TwoCases.FlatCase K`, `EuclideanSpace ℝ (Fin k)` admits a `SpectralSpace` whose
tensor prices are positively `1`-homogeneous and jointly convex. -/
theorem exists_spectralEuclidean_of_flatCase {K : Type} [Field K] (k : ℕ)
    (hflat : Arithmetic.Separation.TwoCases.FlatCase K) :
    ∃ S : SpectralSpace K (EuclideanSpace ℝ (Fin k)),
      S.HasHomogeneousPrice (euclideanSiteCone k) ∧ S.HasConvexPrice (euclideanSiteCone k) := by
  have hisPrice : IsPrice K (dist : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) :=
    isPrice_of_finset fun A => hflat k A (fun x => x.val)
  refine SpectralSpace.exists_homogeneous_convex_of_isPrice (euclideanSiteCone k) hisPrice
    (fun c hc x y => ?_) (fun x y t _ => isPointAt_euclidean x y t)
  simp only [euclideanSiteCone, dist_smul₀, Real.norm_of_nonneg hc.le]

/-- Under `TwoCases.FlatCase K`, the Euclidean plane admits a `SpectralSpace K Plane` whose
tensor prices are positively `1`-homogeneous and jointly convex. -/
theorem exists_spectralPlane_of_flatCase {K : Type} [Field K]
    (hflat : Arithmetic.Separation.TwoCases.FlatCase K) :
    ∃ S : SpectralSpace K Plane,
      S.HasHomogeneousPrice planeSiteCone ∧ S.HasConvexPrice planeSiteCone :=
  exists_spectralEuclidean_of_flatCase 2 hflat

section SublinearityAndTranslation

variable {K : Type*} [Field K] {k : ℕ} (S : SpectralSpace K (EuclideanSpace ℝ (Fin k)))

/-- Homogeneous and jointly convex Euclidean tensor prices are sublinear in the site placement. -/
theorem price_add_le_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    {I : Type} [Fintype I] [DecidableEq I] (x y : I → EuclideanSpace ℝ (Fin k))
    (t : PartyTensor K I) {v : ∀ i, t.Index i} (hv : t.entry v ≠ 0) :
    S.toPricedSpace.price (fun i => x i + y i) t ≤
      S.toPricedSpace.price x t + S.toPricedSpace.price y t := by
  have hhalf : (fun i => x i + y i) =
      fun i => (euclideanSiteCone k).dil 2 ((euclideanSiteCone k).geo (x i) (y i) (1 / 2)) := by
    funext i
    simp only [euclideanSiteCone]
    module
  rw [hhalf, hhom _ t v hv 2 (by norm_num)]
  have hc := hconv x y t v hv (1 / 2) (by norm_num) (by norm_num)
  linarith

/-- Homogeneous and jointly convex Euclidean tensor prices are invariant under translating all
sites by a common vector `w`. -/
theorem price_add_const_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    {I : Type} [Fintype I] [DecidableEq I] (x : I → EuclideanSpace ℝ (Fin k))
    (w : EuclideanSpace ℝ (Fin k)) (t : PartyTensor K I)
    {v : ∀ i, t.Index i} (hv : t.entry v ≠ 0) :
    S.toPricedSpace.price (fun i => x i + w) t = S.toPricedSpace.price x t := by
  have h1 := price_add_le_of_homogeneous_convex S hhom hconv x (fun _ => w) t hv
  rw [S.toPricedSpace.price_const w hv, add_zero] at h1
  have h2 := price_add_le_of_homogeneous_convex S hhom hconv (fun i => x i + w) (fun _ => -w) t hv
  simp only [add_neg_cancel_right, S.toPricedSpace.price_const (-w) hv, add_zero] at h2
  exact le_antisymm h1 h2

end SublinearityAndTranslation

section TriangleHalfPerimeter

variable {K : Type*} [Field K] {k : ℕ} (S : SpectralSpace K (EuclideanSpace ℝ (Fin k)))

private theorem image_equivFin_symm (A : Finset (EuclideanSpace ℝ (Fin k))) :
    (univ : Finset (Fin A.card)).image (fun i => (A.equivFin.symm i).val) = A := by
  ext x
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (A.equivFin.symm i).property,
    fun hx => ⟨A.equivFin ⟨x, hx⟩, by simp⟩⟩

/-- On a homogeneous, jointly convex Euclidean spectral space, `S.delta` is
translation-invariant. -/
theorem delta_translate_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    (A : Finset (EuclideanSpace ℝ (Fin k))) (w : EuclideanSpace ℝ (Fin k)) :
    S.delta (A.image (· + w)) = S.delta A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty]
  let z : Fin A.card → EuclideanSpace ℝ (Fin k) := fun i => (A.equivFin.symm i).val
  have hne : (unit K (Fin A.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have h := price_add_const_of_homogeneous_convex S hhom hconv z w (unit K (Fin A.card) 2) hne
  rw [S.price_unit_two, S.price_unit_two] at h
  have himg1 : univ.image (fun i => z i + w) = A.image (· + w) := by
    change univ.image ((· + w) ∘ z) = A.image (· + w)
    rw [← image_image, image_equivFin_symm A]
  rw [himg1, image_equivFin_symm A] at h
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h

private theorem delta_smul_pos_of_homogeneous
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (A : Finset (EuclideanSpace ℝ (Fin k))) {c : ℝ} (hc : 0 < c) :
    S.delta (A.image (c • ·)) = c * S.delta A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty]
  let z : Fin A.card → EuclideanSpace ℝ (Fin k) := fun i => (A.equivFin.symm i).val
  have hne : (unit K (Fin A.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have h := hhom z (unit K (Fin A.card) 2) (fun _ => (0 : Fin 2)) hne c hc
  rw [S.price_unit_two, S.price_unit_two] at h
  have himg1 : univ.image (fun i => c • z i) = A.image (c • ·) := by
    change univ.image ((c • ·) ∘ z) = A.image (c • ·)
    rw [← image_image, image_equivFin_symm A]
  simp only [euclideanSiteCone] at h
  rw [himg1, image_equivFin_symm A, ← mul_assoc] at h
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h

/-- On a homogeneous, jointly convex Euclidean spectral space, `S.delta` is subadditive under
Minkowski addition of finite site sets. -/
theorem delta_add_le_of_homogeneous_convex
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    (A B : Finset (EuclideanSpace ℝ (Fin k))) :
    S.delta (A + B) ≤ S.delta A + S.delta B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty, S.delta_nonneg]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [S.delta_empty, S.delta_nonneg]
  let z₁ : Fin A.card × Fin B.card → EuclideanSpace ℝ (Fin k) :=
    fun p => (A.equivFin.symm p.fst).val
  let z₂ : Fin A.card × Fin B.card → EuclideanSpace ℝ (Fin k) :=
    fun p => (B.equivFin.symm p.snd).val
  have hne : (unit K (Fin A.card × Fin B.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    simp [unit_entry]
  have h := price_add_le_of_homogeneous_convex S hhom hconv z₁ z₂
    (unit K (Fin A.card × Fin B.card) 2) hne
  rw [S.price_unit_two, S.price_unit_two, S.price_unit_two] at h
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have himg1 : univ.image z₁ = A := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, z₁]
    exact ⟨fun ⟨i, _, hi⟩ => hi ▸ (A.equivFin.symm i).property,
      fun hx => ⟨A.equivFin ⟨x, hx⟩, B.equivFin ⟨b₀, hb₀⟩, by simp⟩⟩
  have himg2 : univ.image z₂ = B := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, z₂]
    exact ⟨fun ⟨_, j, hj⟩ => hj ▸ (B.equivFin.symm j).property,
      fun hx => ⟨A.equivFin ⟨a₀, ha₀⟩, B.equivFin ⟨x, hx⟩, by simp⟩⟩
  have himg12 : univ.image (fun p => z₁ p + z₂ p) = A + B := by
    ext x
    simp only [mem_image, mem_univ, true_and, Prod.exists, mem_add, z₁, z₂]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨(A.equivFin.symm i).val, (A.equivFin.symm i).property,
        (B.equivFin.symm j).val, (B.equivFin.symm j).property, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨A.equivFin ⟨a, ha⟩, B.equivFin ⟨b, hb⟩, by simp⟩
  rw [himg12, himg1, himg2, ← add_mul] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp h

private theorem delta_mono_convexHull_of_infinite [Infinite K]
    {T A : Finset (EuclideanSpace ℝ (Fin k))}
    (hsub : (↑T : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ (↑A : Set _)) :
    S.delta T ≤ S.delta A := by
  have hunion : ∀ U : Finset (EuclideanSpace ℝ (Fin k)),
      (↑U : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ (↑A : Set _) →
      S.delta (A ∪ U) = S.delta A := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert x U hx ih =>
      intro hU
      have hU' : (↑U : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ (↑A : Set _) :=
        (coe_subset.mpr (subset_insert x U)).trans hU
      have hx_mem : x ∈ convexHull ℝ (↑(A ∪ U) : Set (EuclideanSpace ℝ (Fin k))) :=
        convexHull_mono (coe_subset.mpr subset_union_left) (hU (mem_coe.mpr (mem_insert_self x U)))
      have hfree := S.delta_insert_eq_of_mem_convexHull (E := EuclideanSpace ℝ (Fin k))
        convex_univ id (fun _ _ _ _ => rfl) (V := A ∪ U) (Set.subset_univ _) hx_mem
      simp only [id_eq, image_id] at hfree
      rw [union_insert, hfree, ih hU']
  exact (S.delta_mono subset_union_right).trans_eq (hunion T hsub)

private theorem image_neg_translate (A : Finset (EuclideanSpace ℝ (Fin k)))
    (v : EuclideanSpace ℝ (Fin k)) :
    (A.image (· + v)).image (- ·) = (A.image (- ·)).image (· + (-v)) := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a + v, ⟨a, ha, rfl⟩, by abel⟩

private theorem image_neg_involutive (A : Finset (EuclideanSpace ℝ (Fin k))) :
    (A.image (- ·)).image (- ·) = A := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩

private theorem image_neg_smul (A : Finset (EuclideanSpace ℝ (Fin k))) (c : ℝ) :
    (A.image (c • ·)).image (- ·) = (A.image (- ·)).image (c • ·) := by
  ext x; simp only [mem_image]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, by rw [smul_neg]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨c • a, ⟨a, ha, rfl⟩, by rw [smul_neg]⟩

private theorem image_neg_add (A B : Finset (EuclideanSpace ℝ (Fin k))) :
    (A + B).image (- ·) = A.image (- ·) + B.image (- ·) := by
  ext x; simp only [mem_image, mem_add]; constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩

private theorem subset_convexHull_neg {T A : Finset (EuclideanSpace ℝ (Fin k))}
    (hsub : (↑T : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ (↑A : Set _)) :
    (↑(T.image (- ·)) : Set (EuclideanSpace ℝ (Fin k))) ⊆ convexHull ℝ (↑(A.image (- ·)) : Set _) :=
  by
  rw [coe_image, coe_image]
  have himg := (-LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin k))).image_convexHull
    (↑A : Set _)
  change (- · : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) '' convexHull ℝ (↑A : Set _) =
    convexHull ℝ ((- · : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) '' (↑A : Set _))
    at himg
  rw [← himg]
  exact Set.image_mono hsub

private noncomputable def symmetrizedWidth [Infinite K]
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k)) :
    Cslib.Geometry.SymmetricSubmodularWidth (EuclideanSpace ℝ (Fin k)) where
  toFun A := (S.delta A + S.delta (A.image (- ·))) / 2
  map_translate A v := by
    rw [delta_translate_of_homogeneous_convex S hhom hconv A v, image_neg_translate,
      delta_translate_of_homogeneous_convex S hhom hconv _ (-v)]
  map_neg A := by rw [image_neg_involutive, add_comm]
  map_smul_pos A c hc := by
    rw [delta_smul_pos_of_homogeneous S hhom A hc, image_neg_smul,
      delta_smul_pos_of_homogeneous S hhom _ hc]; ring
  mono_convexHull T A _ hsub := by
    have h1 := delta_mono_convexHull_of_infinite S hsub
    have h2 := delta_mono_convexHull_of_infinite S (subset_convexHull_neg hsub)
    linarith
  add_le A B _ _ := by
    have h1 := delta_add_le_of_homogeneous_convex S hhom hconv A B
    have h2 := delta_add_le_of_homogeneous_convex S hhom hconv (A.image (- ·)) (B.image (- ·))
    rw [image_neg_add]; linarith
  map_pair u v := by
    rw [show ({u, v} : Finset (EuclideanSpace ℝ (Fin k))).image (- ·) = {-u, -v} by simp,
      S.delta_pair, S.delta_pair, dist_neg_neg]; ring
  submodular_inter A B hinter := by
    have h1 := S.delta_submod_of_infinite hinter
    have hinterEq : (A ∩ B).image (- ·) = A.image (- ·) ∩ B.image (- ·) :=
      image_inter _ _ neg_injective
    have h2 := S.delta_submod_of_infinite (hinterEq ▸ hinter.image (- ·))
    rw [image_union, hinterEq]; linarith

private theorem image_fin3 {X : Type*} [DecidableEq X] (a b c : X) :
    (univ : Finset (Fin 3)).image ![a, b, c] = {a, b, c} := by
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp

/-- **Exact triangle half-perimeter law:** on any homogeneous, jointly convex Euclidean spectral
space over an infinite field, `S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2`. -/
theorem delta_triangle_eq_half_perimeter [Infinite K]
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    (a b c : EuclideanSpace ℝ (Fin k)) :
    S.delta {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  have hsym := (symmetrizedWidth S hhom hconv).apply_triangle a b c
  change (S.delta {a, b, c} + S.delta (({a, b, c} : Finset _).image (- ·))) / 2 =
    (dist a b + dist b c + dist c a) / 2 at hsym
  have hneg : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin k))).image (- ·) = {-a, -b, -c} := by simp
  rw [hneg] at hsym
  have hub1 := S.two_mul_delta_le_perimeter ![a, b, c]
  have hub2 := S.two_mul_delta_le_perimeter ![-a, -b, -c]
  rw [image_fin3] at hub1 hub2
  change 2 * S.delta {a, b, c} ≤ dist a c + dist a b + dist b c at hub1
  change 2 * S.delta {-a, -b, -c} ≤ dist (-a) (-c) + dist (-a) (-b) + dist (-b) (-c) at hub2
  rw [dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_comm a c] at hub2
  rw [dist_comm a c] at hub1
  linarith

/-- On a homogeneous, jointly convex Euclidean spectral space over an infinite field, a `q`-valued
3-site diagonal at `![a, b, c]` has exact price
`((dist a b + dist b c + dist c a) / 2) * Real.log q`. -/
theorem price_unit_triangle [Infinite K]
    (hhom : S.HasHomogeneousPrice (euclideanSiteCone k))
    (hconv : S.HasConvexPrice (euclideanSiteCone k))
    (a b c : EuclideanSpace ℝ (Fin k)) {q : ℕ} (hq : 1 ≤ q) :
    S.toPricedSpace.price ![a, b, c] (unit K (Fin 3) q) =
      ((dist a b + dist b c + dist c a) / 2) * Real.log q := by
  change S.delta (univ.image ![a, b, c]) * Real.log (S.point ![a, b, c] (unit K (Fin 3) q)) = _
  rw [S.delta_mul_log_unit ![a, b, c] q hq, image_fin3,
    delta_triangle_eq_half_perimeter S hhom hconv a b c]

/-- Copying a matched label to the origin from two opposite Euclidean points has zero extra
price. -/
theorem price_appendLabel_midpoint_le [Infinite K]
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) (hne : ∃ y, t.entry y ≠ 0) (z : I → EuclideanSpace ℝ (Fin k))
    (a b c : I) {q : ℕ} (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b))
    (hopp : z b = -z a) (horig : z c = 0) :
    S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t := by
  have h := S.price_appendLabel_le t hne z a b c hA hB hmatch
  have hd : dist (z a) (-z a) = 2 * ‖z a‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (z a), norm_smul]
    norm_num
  simpa only [hopp, horig, dist_zero_right, norm_neg, hd, ← two_mul, sub_self, zero_div,
    zero_mul, add_zero] using h

end TriangleHalfPerimeter

end Cslib.Circuits
