/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend-Free Triangle Mean-Width Law and Odd-Harmonic Sharpness

Any translation-invariant, central-inversion-invariant, positively `1`-homogeneous,
convex-hull-monotone, Minkowski-subadditive, intersecting-submodular width functional `δ` on finite
subsets of a real normed space `E` normalized on pairs by `δ {u, v} = dist u v` evaluates on every
triangle `{v₁, v₂, v₃}` to its half-perimeter `(dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`
(`SymmetricSubmodularWidth.apply_triangle`).

Unlike the arithmetic restriction route through Behrend's 3-AP-free sets, the proof is purely
geometric and holds in every real seminormed vector space admitting a `SymmetricSubmodularWidth`
functional (note that `SymmetricSubmodularWidth` is uninhabited on `(Fin 3 → ℝ)` with the sup
norm—proved in `isEmpty_symmetricSubmodularWidth_fin3_sup`, where segment additivity and subset
monotonicity force `6 ≤ 4` for `{0, 2}³` inside the 4-generator body-diagonal zonotope—so the
theorems are vacuous there and non-vacuous/unique on `EuclideanSpace ℝ (Fin D)`):
1. Telescoping `⋃_{j=0}^m (S + {j • v})` with intersecting submodularity yields exact segment
   additivity `δ (S + {0, v}) = δ S + ‖v‖` (`SymmetricSubmodularWidth.add_segment`) and zonotope
   additivity `δ (∑ i ∈ s, {0, g i}) = ∑ i ∈ s, ‖g i‖` (`SymmetricSubmodularWidth.apply_zonotope`).
2. Covering the 5-point midpoint configuration `Q = {v₁, v₂, m₁₂, m₁₃, m₂₃}` by two midpoint
   parallelograms `A = {v₁, m₁₂, m₁₃, m₂₃}` and `B = {v₂, m₁₂, m₁₃, m₂₃}` whose intersection
   contains the homothetic copy `{m₁₂, m₁₃, m₂₃}` of `-{v₁, v₂, v₃} / 2`, while `Q - Q` contains all
   eight vertices of a shifted 3-segment zonotope of total length
   `(3 / 2) dist v₁ v₂ + (1 / 2) dist v₃ v₁ + (1 / 2) dist v₂ v₃`, forces the exact half-perimeter
   equality.

Central-inversion symmetry `δ (-S) = δ S` cannot be omitted: on `EuclideanSpace ℝ (Fin 2)`, the
planar odd-harmonic functional `planarOddHarmonicWidth ε` (`|ε| ≤ 1`) satisfies translation
invariance, positive `1`-homogeneity, convex-hull monotonicity, exact Minkowski additivity,
Euclidean wire normalization `∀ u v, F_ε {u, v} = dist u v`, and intersecting submodularity, yet for
`ε ≠ 0` takes distinct values on the equilateral triangle and its central inversion and deviates
from half-perimeter by `(3 √3 / 16) ε` (`planarOddHarmonicWidth_equilateralTriangle`).

## Main definitions

* `Cslib.Geometry.SymmetricSubmodularWidth`: axiomatic bundle for symmetric submodular width
  functionals on finite subsets of a real normed vector space.
* `Cslib.Geometry.TriangleSubmodularWidth`: axiomatic bundle replacing central-inversion symmetry
  `map_neg` by the triangle half-perimeter law `apply_triangle`.
* `Cslib.Geometry.SymmetricSubmodularWidth.toTriangleSubmodularWidth`: canonical embedding of
  every `SymmetricSubmodularWidth` into `TriangleSubmodularWidth` via `apply_triangle`.
* `Cslib.Geometry.planarOddHarmonicWidth`: planar support-function integral weighted by
  `(1 + ε cos(3θ)) / 2`.
* `Cslib.Geometry.planarMeanWidth`: concrete 2D `SymmetricSubmodularWidth` instance (`ε = 0`).
* `Cslib.Geometry.equilateralTriangle`: unit-circumradius equilateral triangle in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `Cslib.Geometry.SymmetricSubmodularWidth.union_eq_of_subset_convexHull`: convex-hull invariance
  `δ (S ∪ T) = δ S` when `T ⊆ convexHull ℝ S`.
* `Cslib.Geometry.SymmetricSubmodularWidth.add_segment`: segment additivity
  `δ (S + {0, v}) = δ S + ‖v‖` for nonempty `S`.
* `Cslib.Geometry.SymmetricSubmodularWidth.apply_zonotope`: zonotope evaluation
  `δ (∑ i ∈ s, {0, g i}) = ∑ i ∈ s, ‖g i‖` in arbitrary dimension.
* `Cslib.Geometry.SymmetricSubmodularWidth.apply_triangle`: Behrend-free triangle half-perimeter
  theorem `δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`.
* `Cslib.Geometry.TriangleSubmodularWidth.map_pair`,
  `Cslib.Geometry.TriangleSubmodularWidth.map_empty`,
  `Cslib.Geometry.TriangleSubmodularWidth.add_segment`,
  `Cslib.Geometry.TriangleSubmodularWidth.apply_zonotope`: pair normalization, empty-set
  vanishing, segment additivity, and zonotope evaluation without assuming central-inversion
  symmetry.
* `Cslib.Geometry.isEmpty_symmetricSubmodularWidth_fin3_sup`: `SymmetricSubmodularWidth` is
  uninhabited on `(Fin 3 → ℝ)` with the sup norm.
* `Cslib.Geometry.planarOddHarmonicWidth_pair`, `planarOddHarmonicWidth_add`,
  `planarOddHarmonicWidth_submodular_inter`, `planarOddHarmonicWidth_equilateralTriangle`,
  `planarOddHarmonicWidth_ne_halfPerimeter`: sharpness of central-inversion symmetry.
-/

public section

namespace Cslib.Geometry

open Finset
open scoped Pointwise

section GeneralNormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Symmetry-Free Segment Additivity:** For any real seminormed space `E` and any width functional
`δ : Finset E → ℝ` satisfying translation invariance, nonempty subset monotonicity, Minkowski
subadditivity, pair distance normalization, and intersecting submodularity (without requiring
central-inversion symmetry or positive homogeneity), Minkowski-adding `{0, v}` to any nonempty
finite set `S` increases `δ` by `‖v‖`. -/
theorem add_segment_of_submodular
    (δ : Finset E → ℝ)
    (h_translate : ∀ (S : Finset E) (v : E), δ (S.image (· + v)) = δ S)
    (h_mono : ∀ ⦃T S : Finset E⦄, T.Nonempty → T ⊆ S → δ T ≤ δ S)
    (h_add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → δ (A + B) ≤ δ A + δ B)
    (h_pair : ∀ (u v : E), δ {u, v} = dist u v)
    (h_submod : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B)
    ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hupper : δ (S + {0, v}) ≤ δ S + ‖v‖ :=
    (h_add_le hS ⟨0, by simp⟩).trans_eq (by rw [h_pair 0 v, dist_zero_left])
  refine le_antisymm hupper ?_
  by_contra! hlt
  set η : ℝ := δ S + ‖v‖ - δ (S + {0, v})
  have hη : 0 < η := by linarith
  let shift (j : ℕ) : Finset E := S.image (· + (j : ℝ) • v)
  let U (k : ℕ) : Finset E := (Finset.range (k + 1)).biUnion shift
  have hshift_zero : shift 0 = S := by
    ext x
    simp [shift]
  have hmem_U : ∀ j m, j ≤ m → shift j ⊆ U m := fun j m hjm =>
    Finset.subset_biUnion_of_mem shift (mem_range.mpr (Nat.lt_succ_of_le hjm))
  have hstep_eq : ∀ k, shift k ∪ shift (k + 1) = (S + {0, v}).image (· + (k : ℝ) • v) := by
    intro k
    ext x
    simp only [shift, mem_union, mem_image, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s + 0, ⟨s, hs, 0, .inl rfl, rfl⟩, by simp⟩
      · refine ⟨s + v, ⟨s, hs, v, .inr rfl, rfl⟩, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        module
    · rintro ⟨_, hadd, rfl⟩
      obtain ⟨s, hs, w, hw, rfl⟩ := hadd
      rcases hw with rfl | rfl
      · exact .inl ⟨s, hs, by simp⟩
      · refine .inr ⟨s, hs, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        module
  have hU_bound : ∀ k : ℕ, δ (U k) ≤ δ S + (k : ℝ) * (δ (S + {0, v}) - δ S) := by
    intro k
    induction k with
    | zero => simp [U, hshift_zero]
    | succ k ih =>
      have hsub_inter : shift k ⊆ U k ∩ (shift k ∪ shift (k + 1)) :=
        subset_inter (hmem_U k k le_rfl) subset_union_left
      have hne_shift : (shift k).Nonempty := hS.image _
      have hunion_eq : U k ∪ (shift k ∪ shift (k + 1)) = U (k + 1) := by
        rw [← union_assoc, union_eq_left.mpr (hmem_U k k le_rfl)]
        simp [U, Finset.range_add_one, union_comm]
      have hsub := h_submod (hne_shift.mono hsub_inter)
      have hlow_inter : δ S ≤ δ (U k ∩ (shift k ∪ shift (k + 1))) :=
        (h_translate S _).symm.trans_le (h_mono hne_shift hsub_inter)
      have hstep_val : δ (shift k ∪ shift (k + 1)) = δ (S + {0, v}) := by
        rw [hstep_eq k, h_translate]
      rw [hunion_eq, hstep_val] at hsub
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨s₀, hs₀⟩ := hS
  have hlin : ∀ m : ℕ, (m : ℝ) * η ≤ δ S := by
    intro m
    have hpair_sub : ({s₀, s₀ + (m : ℝ) • v} : Finset E) ⊆ U m := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hmem_U 0 m (Nat.zero_le m) (by simpa [hshift_zero] using hs₀)
      · rw [mem_singleton.mp hx]
        exact hmem_U m m le_rfl (mem_image.mpr ⟨s₀, hs₀, rfl⟩)
    have hdist : (m : ℝ) * ‖v‖ = δ {s₀, s₀ + (m : ℝ) • v} := by
      rw [h_pair, dist_eq_norm, show s₀ - (s₀ + (m : ℝ) • v) = -((m : ℝ) • v) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    have hle1 : (m : ℝ) * ‖v‖ ≤ δ (U m) := hdist ▸ h_mono ⟨s₀, by simp⟩ hpair_sub
    have hle2 := hU_bound m
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (δ S / η)
  linarith [(div_lt_iff₀ hη).mp hm, hlin m]

omit [NormedSpace ℝ E] in
private theorem zonotope_nonempty {ι : Type*} (s : Finset ι) (g : ι → E) :
    (∑ i ∈ s, ({0, g i} : Finset E)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Finset.Nonempty.add ⟨0, by simp⟩ ih

/-- A triangle-normalized submodular width functional on finite subsets of a real normed space `E`,
replacing the central-inversion symmetry axiom `map_neg` of `SymmetricSubmodularWidth` with the
triangle half-perimeter law `apply_triangle`. -/
structure TriangleSubmodularWidth (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] where
  /-- Evaluation of the width functional on a finite set of sites. -/
  toFun : Finset E → ℝ
  /-- Translation invariance `δ (S + v) = δ S`. -/
  map_translate : ∀ (S : Finset E) (v : E), toFun (S.image (· + v)) = toFun S
  /-- Positive `1`-homogeneity under dilation `c > 0`. -/
  map_smul_pos : ∀ (S : Finset E) {c : ℝ}, 0 < c → toFun (S.image (c • ·)) = c * toFun S
  /-- Convex-hull monotonicity: if nonempty `T` lies in `convexHull ℝ S`, then `δ T ≤ δ S`. -/
  mono_convexHull : ∀ ⦃T S : Finset E⦄, T.Nonempty →
    (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E) → toFun T ≤ toFun S
  /-- Minkowski subadditivity on nonempty finite sets. -/
  add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → toFun (A + B) ≤ toFun A + toFun B
  /-- Triangle half-perimeter law `δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`. -/
  apply_triangle : ∀ (v₁ v₂ v₃ : E),
    toFun {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2
  /-- Intersecting submodularity on finite sets with nonempty overlap. -/
  submodular_inter : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty →
    toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B

namespace TriangleSubmodularWidth

/-- Coercion from a `TriangleSubmodularWidth` to its underlying set function. -/
instance : CoeFun (TriangleSubmodularWidth E) fun _ => Finset E → ℝ := ⟨toFun⟩

variable (δ : TriangleSubmodularWidth E)

/-- Wire normalization on two-point sets, derived from `apply_triangle` on the degenerate triple
`{u, v, v}`. -/
theorem map_pair (u v : E) : δ {u, v} = dist u v := by
  have ht := δ.apply_triangle u v v
  rw [Finset.pair_eq_singleton, dist_self, dist_comm v u] at ht
  linarith

/-- A singleton has width `0`. -/
@[simp]
theorem map_singleton (u : E) : δ {u} = 0 := by
  simpa using δ.map_pair u u

/-- Every `TriangleSubmodularWidth` evaluates to `0` on `∅` (by positive `1`-homogeneity at
`c = 2`). -/
@[simp]
theorem map_empty : δ ∅ = 0 := by
  have h := δ.map_smul_pos ∅ (zero_lt_two : (0 : ℝ) < 2)
  rw [Finset.image_empty] at h
  linarith

/-- Subset monotonicity on nonempty finite sets. -/
theorem mono_subset ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.mono_convexHull hT ((Finset.coe_subset.mpr h).trans (subset_convexHull ℝ (↑S : Set E)))

/-- Widths of nonempty finite sets are nonnegative. -/
theorem nonneg ⦃S : Finset E⦄ (hS : S.Nonempty) : 0 ≤ δ S := by
  obtain ⟨u, hu⟩ := hS
  simpa [δ.map_singleton u] using δ.mono_subset (singleton_nonempty u) (singleton_subset_iff.mpr hu)

/-- Convex-hull invariance: adjoining finitely many points inside `convexHull ℝ S` to a nonempty
finite set `S` leaves `δ` unchanged. -/
theorem union_eq_of_subset_convexHull ⦃S T : Finset E⦄ (hS : S.Nonempty)
    (hT : (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E)) : δ (S ∪ T) = δ S :=
  le_antisymm
    (δ.mono_convexHull (hS.mono subset_union_left)
      (Finset.coe_union S T ▸ Set.union_subset (subset_convexHull ℝ (↑S : Set E)) hT))
    (δ.mono_subset hS subset_union_left)

/-- Translating via Minkowski addition with `{v}` preserves `δ`. -/
theorem map_add_singleton (S : Finset E) (v : E) : δ (S + {v}) = δ S := by
  rw [show S + {v} = S.image (· + v) by ext; simp only [mem_add, mem_singleton, mem_image,
    exists_eq_left]]
  exact δ.map_translate S v

/-- **Segment Additivity:** Minkowski-adding a segment `{0, v}` to any nonempty finite set `S`
increases `δ` by `‖v‖`. -/
theorem add_segment ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  add_segment_of_submodular δ δ.map_translate δ.mono_subset δ.add_le δ.map_pair δ.submodular_inter
    hS v

/-- **Zonotope Evaluation:** On any finite Minkowski sum of segments `{0, g i}`, `δ` equals the sum
of the segment lengths `∑ i ∈ s, ‖g i‖`, in arbitrary dimension. -/
theorem apply_zonotope {ι : Type*} (s : Finset ι) (g : ι → E) :
    δ (∑ i ∈ s, ({0, g i} : Finset E)) = ∑ i ∈ s, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact δ.map_singleton 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm ({0, g a} : Finset E),
      δ.add_segment (zonotope_nonempty s g) (g a), ih]
    ring

end TriangleSubmodularWidth

/-- A symmetric submodular width functional on finite subsets of a real seminormed space `E`,
capturing the structural properties satisfied by both Gaussian mean width and homogeneous Euclidean
shared-label spectral prices. Note: this structure is uninhabited on some normed spaces (such as
`(Fin 3 → ℝ)` with the sup norm, proved in `isEmpty_symmetricSubmodularWidth_fin3_sup`) and is
non-vacuously (and uniquely) inhabited on `EuclideanSpace ℝ (Fin D)`. -/
structure SymmetricSubmodularWidth (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] where
  /-- Evaluation of the width functional on a finite set of sites. -/
  toFun : Finset E → ℝ
  /-- Translation invariance `δ (S + v) = δ S`. -/
  map_translate : ∀ (S : Finset E) (v : E), toFun (S.image (· + v)) = toFun S
  /-- Central-inversion symmetry `δ (-S) = δ S`. -/
  map_neg : ∀ (S : Finset E), toFun (S.image (- ·)) = toFun S
  /-- Positive `1`-homogeneity under dilation `c > 0`. -/
  map_smul_pos : ∀ (S : Finset E) {c : ℝ}, 0 < c → toFun (S.image (c • ·)) = c * toFun S
  /-- Convex-hull monotonicity: if nonempty `T` lies in `convexHull ℝ S`, then `δ T ≤ δ S`. -/
  mono_convexHull : ∀ ⦃T S : Finset E⦄, T.Nonempty →
    (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E) → toFun T ≤ toFun S
  /-- Minkowski subadditivity on nonempty finite sets. -/
  add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → toFun (A + B) ≤ toFun A + toFun B
  /-- Wire normalization on two-point sets (including degenerate singletons `u = v`). -/
  map_pair : ∀ (u v : E), toFun {u, v} = dist u v
  /-- Intersecting submodularity on finite sets with nonempty overlap. -/
  submodular_inter : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty →
    toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B

namespace SymmetricSubmodularWidth

/-- Coercion from a `SymmetricSubmodularWidth` to its underlying set function. -/
instance : CoeFun (SymmetricSubmodularWidth E) fun _ => Finset E → ℝ := ⟨toFun⟩

variable (δ : SymmetricSubmodularWidth E)

private theorem map_sub_self_le ⦃Q : Finset E⦄ (hQ : Q.Nonempty) : δ (Q - Q) ≤ 2 * δ Q := by
  rw [sub_eq_add_neg]
  have hle := δ.add_le hQ hQ.neg
  have hneg : δ (-Q) = δ Q := δ.map_neg Q
  linarith

private theorem mono_subset_aux ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.mono_convexHull hT ((Finset.coe_subset.mpr h).trans (subset_convexHull ℝ (↑S : Set E)))

private theorem add_segment_aux ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  add_segment_of_submodular δ δ.map_translate δ.mono_subset_aux δ.add_le δ.map_pair
    δ.submodular_inter hS v

private theorem midpoint_parallelogram_eq_and_apply (u v w : E) :
    (({u} : Finset E) + {0, (1 / 2 : ℝ) • (v - u)} + {0, (1 / 2 : ℝ) • (w - u)}) =
      {u, (1 / 2 : ℝ) • (u + v), (1 / 2 : ℝ) • (u + w), (1 / 2 : ℝ) • (v + w)} ∧
    δ (({u} : Finset E) + {0, (1 / 2 : ℝ) • (v - u)} + {0, (1 / 2 : ℝ) • (w - u)}) =
      (dist u v + dist w u) / 2 := by
  constructor
  · ext x
    simp only [mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hab, c, hc, rfl⟩
      obtain ⟨_, rfl, b, hb, rfl⟩ := hab
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact .inl (by module)
      · exact .inr (.inr (.inl (by module)))
      · exact .inr (.inl (by module))
      · exact .inr (.inr (.inr (by module)))
    · intro hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact ⟨u + 0, ⟨u, rfl, 0, .inl rfl, rfl⟩, 0, .inl rfl, by module⟩
      · exact ⟨u + (1 / 2 : ℝ) • (v - u), ⟨u, rfl, _, .inr rfl, rfl⟩, 0, .inl rfl, by module⟩
      · exact ⟨u + 0, ⟨u, rfl, 0, .inl rfl, rfl⟩, _, .inr rfl, by module⟩
      · exact ⟨u + (1 / 2 : ℝ) • (v - u), ⟨u, rfl, _, .inr rfl, rfl⟩, _, .inr rfl, by module⟩
  · have h1 : ({u} : Finset E).Nonempty := singleton_nonempty u
    have hsing : δ {u} = 0 := by simpa using δ.map_pair u u
    rw [δ.add_segment_aux (h1.add ⟨0, by simp⟩), δ.add_segment_aux h1, hsing, zero_add,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      dist_eq_norm u v, norm_sub_rev u v, dist_eq_norm w u]
    ring

/-- **Behrend-Free Triangle Mean-Width Law:** For every triple of points `v₁, v₂, v₃` in `E`,
`δ {v₁, v₂, v₃}` equals the half-perimeter `(dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`. -/
theorem apply_triangle (v₁ v₂ v₃ : E) :
    δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2 := by
  let T : Finset E := {v₁, v₂, v₃}
  have hT_ne : T.Nonempty := ⟨v₁, by simp [T]⟩
  have hseg_ne : ∀ z : E, ({0, z} : Finset E).Nonempty := fun _ => ⟨0, by simp⟩
  -- Step 1: Lower bound via exact 3-edge zonotope inside T - T
  let ZT : Finset E := ({0, v₂ - v₁} : Finset E) + {0, v₃ - v₂} + {0, v₁ - v₃}
  have hZT_val : δ ZT = dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁ := by
    rw [δ.add_segment_aux ((hseg_ne _).add (hseg_ne _)), δ.add_segment_aux (hseg_ne _),
      δ.map_pair, dist_zero_left, dist_eq_norm v₁ v₂, norm_sub_rev v₁ v₂,
      dist_eq_norm v₂ v₃, norm_sub_rev v₂ v₃, dist_eq_norm v₃ v₁, norm_sub_rev v₃ v₁]
  have hZT_sub : ZT ⊆ T - T := by
    intro x hx
    simp only [ZT, mem_add, mem_insert, mem_singleton] at hx
    obtain ⟨_, hab, c, hc, rfl⟩ := hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₃, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₃, by simp [T], v₂, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₂, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₂, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₂, by simp [T], v₃, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₃, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₁, by simp [T], by abel⟩
  have hlower : dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁ ≤ 2 * δ T :=
    (hZT_val ▸ δ.mono_subset_aux (((hseg_ne _).add (hseg_ne _)).add (hseg_ne _)) hZT_sub).trans
      (δ.map_sub_self_le hT_ne)
  -- Step 2: Upper bound via 5-point midpoint parallelogram cover Q = A ∪ B
  let m₁₂ : E := (1 / 2 : ℝ) • (v₁ + v₂)
  let m₁₃ : E := (1 / 2 : ℝ) • (v₁ + v₃)
  let m₂₃ : E := (1 / 2 : ℝ) • (v₂ + v₃)
  let A : Finset E :=
    ({v₁} : Finset E) + {0, (1 / 2 : ℝ) • (v₂ - v₁)} + {0, (1 / 2 : ℝ) • (v₃ - v₁)}
  let B : Finset E :=
    ({v₂} : Finset E) + {0, (1 / 2 : ℝ) • (v₁ - v₂)} + {0, (1 / 2 : ℝ) • (v₃ - v₂)}
  have hA_eq : A = {v₁, m₁₂, m₁₃, m₂₃} := (δ.midpoint_parallelogram_eq_and_apply v₁ v₂ v₃).1
  have hA_val : δ A = (dist v₁ v₂ + dist v₃ v₁) / 2 :=
    (δ.midpoint_parallelogram_eq_and_apply v₁ v₂ v₃).2
  obtain ⟨hB_raw, hB_raw_val⟩ := δ.midpoint_parallelogram_eq_and_apply v₂ v₁ v₃
  have hB_eq : B = {v₂, m₁₂, m₁₃, m₂₃} := by
    simpa only [B, m₁₂, m₁₃, m₂₃, add_comm v₂ v₁, pair_comm] using hB_raw
  have hB_val : δ B = (dist v₁ v₂ + dist v₂ v₃) / 2 := by
    simpa only [B, dist_comm v₂ v₁, dist_comm v₃ v₂] using hB_raw_val
  -- Medial triangle M = {m₁₂, m₁₃, m₂₃} inside A ∩ B
  let M : Finset E := {m₁₂, m₁₃, m₂₃}
  have hM_ne : M.Nonempty := ⟨m₁₂, by simp [M]⟩
  have hM_sub : M ⊆ A ∩ B := by
    intro x hx
    simp only [M, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hA_eq, hB_eq]
  have hM_eq : M = ((T.image (- ·)).image ((1 / 2 : ℝ) • ·)).image
      (· + (1 / 2 : ℝ) • (v₁ + v₂ + v₃)) := by
    simp only [T, M, m₁₂, m₁₃, m₂₃, image_insert, image_singleton]
    rw [show (1 / 2 : ℝ) • (-v₁) + (1 / 2 : ℝ) • (v₁ + v₂ + v₃) = (1 / 2 : ℝ) • (v₂ + v₃) by module,
      show (1 / 2 : ℝ) • (-v₂) + (1 / 2 : ℝ) • (v₁ + v₂ + v₃) = (1 / 2 : ℝ) • (v₁ + v₃) by module,
      show (1 / 2 : ℝ) • (-v₃) + (1 / 2 : ℝ) • (v₁ + v₂ + v₃) = (1 / 2 : ℝ) • (v₁ + v₂) by module]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have hM_val : δ M = (1 / 2 : ℝ) * δ T := by
    rw [hM_eq, δ.map_translate, δ.map_smul_pos _ (by positivity : (0 : ℝ) < 1 / 2), δ.map_neg]
  have hinter_ge : (1 / 2 : ℝ) * δ T ≤ δ (A ∩ B) := hM_val ▸ δ.mono_subset_aux hM_ne hM_sub
  -- Shifted 3-segment zonotope ZQ inside Q - Q where Q = A ∪ B
  let Q : Finset E := A ∪ B
  have hQ_mem : v₁ ∈ Q ∧ v₂ ∈ Q ∧ m₁₂ ∈ Q ∧ m₁₃ ∈ Q ∧ m₂₃ ∈ Q := by
    simp [Q, hA_eq, hB_eq]
  let ZQ : Finset E :=
    ({v₁ - m₂₃} : Finset E) + {0, (3 / 2 : ℝ) • (v₂ - v₁)} +
      {0, (1 / 2 : ℝ) • (v₃ - v₁)} + {0, (1 / 2 : ℝ) • (v₃ - v₂)}
  have hq0 : ({v₁ - m₂₃} : Finset E).Nonempty := singleton_nonempty _
  have hZQ_sub : ZQ ⊆ Q - Q := by
    rcases hQ_mem with ⟨hv1, hv2, hm12, hm13, hm23⟩
    intro x hx
    simp only [ZQ, mem_add, mem_insert, mem_singleton] at hx
    obtain ⟨_, habc, c, hc, rfl⟩ := hx
    obtain ⟨_, hab, b, hb, rfl⟩ := habc
    obtain ⟨_, rfl, a, ha, rfl⟩ := hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact mem_sub.mpr ⟨v₁, hv1, m₂₃, hm23, by module⟩
    · exact mem_sub.mpr ⟨v₁, hv1, v₂, hv2, by module⟩
    · exact mem_sub.mpr ⟨v₁, hv1, m₁₂, hm12, by module⟩
    · exact mem_sub.mpr ⟨m₁₃, hm13, v₂, hv2, by module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, m₁₃, hm13, by module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, m₁₂, hm12, by module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, v₁, hv1, by module⟩
    · exact mem_sub.mpr ⟨m₂₃, hm23, v₁, hv1, by module⟩
  have hZQ_val : δ ZQ = (3 / 2 : ℝ) * dist v₁ v₂ + (1 / 2 : ℝ) * dist v₃ v₁ +
      (1 / 2 : ℝ) * dist v₂ v₃ := by
    have hsing0 : δ {v₁ - m₂₃} = 0 := by simpa using δ.map_pair (v₁ - m₂₃) (v₁ - m₂₃)
    rw [δ.add_segment_aux ((hq0.add (hseg_ne _)).add (hseg_ne _)),
      δ.add_segment_aux (hq0.add (hseg_ne _)), δ.add_segment_aux hq0, hsing0, zero_add,
      norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), dist_eq_norm v₁ v₂,
      norm_sub_rev v₁ v₂, dist_eq_norm v₃ v₁, dist_eq_norm v₂ v₃, norm_sub_rev v₂ v₃]
  have hQ_ge : (3 / 2 : ℝ) * dist v₁ v₂ + (1 / 2 : ℝ) * dist v₃ v₁ +
      (1 / 2 : ℝ) * dist v₂ v₃ ≤ 2 * δ Q :=
    (hZQ_val ▸ δ.mono_subset_aux (((hq0.add (hseg_ne _)).add (hseg_ne _)).add (hseg_ne _))
      hZQ_sub).trans (δ.map_sub_self_le ⟨v₁, hQ_mem.1⟩)
  linarith [δ.submodular_inter (hM_ne.mono hM_sub)]

/-- Every `SymmetricSubmodularWidth` yields a `TriangleSubmodularWidth` via the Behrend-free
triangle half-perimeter theorem `SymmetricSubmodularWidth.apply_triangle`. -/
@[expose] def toTriangleSubmodularWidth : TriangleSubmodularWidth E where
  toFun := δ.toFun
  map_translate := δ.map_translate
  map_smul_pos := δ.map_smul_pos
  mono_convexHull := δ.mono_convexHull
  add_le := δ.add_le
  apply_triangle := δ.apply_triangle
  submodular_inter := δ.submodular_inter

/-- Evaluating `δ.toTriangleSubmodularWidth` agrees with evaluating `δ`. -/
@[simp]
theorem toTriangleSubmodularWidth_apply (S : Finset E) :
    δ.toTriangleSubmodularWidth S = δ S :=
  rfl

/-- A singleton has width `0`. -/
@[simp]
theorem map_singleton (u : E) : δ {u} = 0 :=
  δ.toTriangleSubmodularWidth.map_singleton u

/-- Subset monotonicity on nonempty finite sets. -/
theorem mono_subset ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.toTriangleSubmodularWidth.mono_subset hT h

/-- Widths of nonempty finite sets are nonnegative. -/
theorem nonneg ⦃S : Finset E⦄ (hS : S.Nonempty) : 0 ≤ δ S :=
  δ.toTriangleSubmodularWidth.nonneg hS

/-- Convex-hull invariance: adjoining finitely many points inside `convexHull ℝ S` to a nonempty
finite set `S` leaves `δ` unchanged. -/
theorem union_eq_of_subset_convexHull ⦃S T : Finset E⦄ (hS : S.Nonempty)
    (hT : (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E)) : δ (S ∪ T) = δ S :=
  δ.toTriangleSubmodularWidth.union_eq_of_subset_convexHull hS hT

/-- Translating via Minkowski addition with `{v}` preserves `δ`. -/
theorem map_add_singleton (S : Finset E) (v : E) : δ (S + {v}) = δ S :=
  δ.toTriangleSubmodularWidth.map_add_singleton S v

/-- **Segment Additivity:** Minkowski-adding a segment `{0, v}` to any nonempty finite set `S`
increases `δ` by `‖v‖`. -/
theorem add_segment ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  δ.toTriangleSubmodularWidth.add_segment hS v

/-- **Zonotope Evaluation:** On any finite Minkowski sum of segments `{0, g i}`, `δ` equals the sum
of the segment lengths `∑ i ∈ s, ‖g i‖`, in arbitrary dimension. -/
theorem apply_zonotope {ι : Type*} (s : Finset ι) (g : ι → E) :
    δ (∑ i ∈ s, ({0, g i} : Finset E)) = ∑ i ∈ s, ‖g i‖ :=
  δ.toTriangleSubmodularWidth.apply_zonotope s g

end SymmetricSubmodularWidth

/-- No subset-monotone, pair-normalized, segment-additive functional exists on `(Fin 3 → ℝ)` with
the sup norm: the cube `{0, 2}³` has zonotope width `6` yet is a subset of the 4-generator
body-diagonal zonotope `{0, g₀} + {0, g₁} + {0, g₂} + {0, g₃}` of width `4`. -/
theorem not_segmentAdditive_fin3_sup [DecidableEq (Fin 3 → ℝ)]
    (f : Finset (Fin 3 → ℝ) → ℝ)
    (hmono : ∀ ⦃A B : Finset (Fin 3 → ℝ)⦄, A.Nonempty → A ⊆ B → f A ≤ f B)
    (hpair : ∀ u v : Fin 3 → ℝ, f {u, v} = dist u v)
    (hseg : ∀ ⦃S : Finset (Fin 3 → ℝ)⦄, S.Nonempty → ∀ v : Fin 3 → ℝ,
      f (S + ({0, v} : Finset (Fin 3 → ℝ))) = f S + ‖v‖) : False := by
  let e₀ : Fin 3 → ℝ := ![2, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 2, 0]
  let e₂ : Fin 3 → ℝ := ![0, 0, 2]
  let g₀ : Fin 3 → ℝ := ![1, 1, 1]
  let g₁ : Fin 3 → ℝ := ![1, 1, -1]
  let g₂ : Fin 3 → ℝ := ![1, -1, 1]
  let g₃ : Fin 3 → ℝ := ![-1, 1, 1]
  let C : Finset (Fin 3 → ℝ) := ({0, e₀} : Finset _) + {0, e₁} + {0, e₂}
  let Z : Finset (Fin 3 → ℝ) := ({0, g₀} : Finset _) + {0, g₁} + {0, g₂} + {0, g₃}
  have hne : ∀ v : Fin 3 → ℝ, ({0, v} : Finset (Fin 3 → ℝ)).Nonempty := fun _ => ⟨0, by simp⟩
  have hnorm_eq : ∀ (v : Fin 3 → ℝ) (c : ℝ) (i₀ : Fin 3), 0 ≤ c →
      (∀ i, ‖v i‖ ≤ c) → c ≤ ‖v i₀‖ → ‖v‖ = c := fun v c i₀ hc hle hge =>
    le_antisymm ((pi_norm_le_iff_of_nonneg hc).2 hle) (hge.trans (norm_le_pi_norm v i₀))
  have hne0 : ‖e₀‖ = 2 := hnorm_eq e₀ 2 0 (by norm_num) (fun i => by fin_cases i <;> simp [e₀])
    (by simp [e₀])
  have hne1 : ‖e₁‖ = 2 := hnorm_eq e₁ 2 1 (by norm_num) (fun i => by fin_cases i <;> simp [e₁])
    (by simp [e₁])
  have hne2 : ‖e₂‖ = 2 := hnorm_eq e₂ 2 2 (by norm_num) (fun i => by fin_cases i <;> simp [e₂])
    (by simp [e₂])
  have hng0 : ‖g₀‖ = 1 := hnorm_eq g₀ 1 0 (by norm_num) (fun i => by fin_cases i <;> simp [g₀])
    (by simp [g₀])
  have hng1 : ‖g₁‖ = 1 := hnorm_eq g₁ 1 0 (by norm_num) (fun i => by fin_cases i <;> simp [g₁])
    (by simp [g₁])
  have hng2 : ‖g₂‖ = 1 := hnorm_eq g₂ 1 0 (by norm_num) (fun i => by fin_cases i <;> simp [g₂])
    (by simp [g₂])
  have hng3 : ‖g₃‖ = 1 := hnorm_eq g₃ 1 0 (by norm_num) (fun i => by fin_cases i <;> simp [g₃])
    (by simp [g₃])
  have hmemZ : ∀ a ∈ ({0, g₀} : Finset (Fin 3 → ℝ)), ∀ b ∈ ({0, g₁} : Finset (Fin 3 → ℝ)),
      ∀ c ∈ ({0, g₂} : Finset (Fin 3 → ℝ)), ∀ d ∈ ({0, g₃} : Finset (Fin 3 → ℝ)),
      a + b + c + d ∈ Z := fun _ ha _ hb _ hc _ hd =>
    add_mem_add (add_mem_add (add_mem_add ha hb) hc) hd
  have hCZ : C ⊆ Z := by
    intro x hx
    simp only [C, mem_add, mem_insert, mem_singleton] at hx
    obtain ⟨_, hab, c, hc, rfl⟩ := hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hab
    have put : ∀ {y : Fin 3 → ℝ} (a b c d : Fin 3 → ℝ),
        a ∈ ({0, g₀} : Finset _) → b ∈ ({0, g₁} : Finset _) →
        c ∈ ({0, g₂} : Finset _) → d ∈ ({0, g₃} : Finset _) → y = a + b + c + d → y ∈ Z :=
      fun _ _ _ _ ha hb hc hd heq => heq ▸ hmemZ _ ha _ hb _ hc _ hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact put 0 0 0 0 (by simp) (by simp) (by simp) (by simp) (by ext i; fin_cases i <;> simp)
    · exact put 0 0 g₂ g₃ (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₂, g₂, g₃])
    · exact put 0 g₁ 0 g₃ (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₁, g₁, g₃])
    · exact put g₀ 0 0 g₃ (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₁, e₂, g₀, g₃])
    · exact put 0 g₁ g₂ 0 (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₀, g₁, g₂])
    · exact put g₀ 0 g₂ 0 (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₀, e₂, g₀, g₂])
    · exact put g₀ g₁ 0 0 (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₀, e₁, g₀, g₁])
    · exact put g₀ g₁ g₂ g₃ (by simp) (by simp) (by simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [e₀, e₁, e₂, g₀, g₁, g₂, g₃])
  have hC_val : f C = 6 := by
    dsimp only [C]
    rw [hseg ((hne _).add (hne _)), hseg (hne _), hpair, dist_zero_left, hne0, hne1, hne2]
    norm_num
  have hZ_val : f Z = 4 := by
    dsimp only [Z]
    rw [hseg (((hne _).add (hne _)).add (hne _)), hseg ((hne _).add (hne _)), hseg (hne _),
      hpair, dist_zero_left, hng0, hng1, hng2, hng3]
    norm_num
  linarith [hmono (((hne _).add (hne _)).add (hne _)) hCZ]

/-- `SymmetricSubmodularWidth` is uninhabited on `(Fin 3 → ℝ)` equipped with the sup norm. -/
theorem isEmpty_symmetricSubmodularWidth_fin3_sup [DecidableEq (Fin 3 → ℝ)] :
    IsEmpty (SymmetricSubmodularWidth (Fin 3 → ℝ)) :=
  ⟨fun δ => not_segmentAdditive_fin3_sup δ δ.mono_subset δ.map_pair
    (fun _ hS v => δ.add_segment hS v)⟩

end GeneralNormedSpace

/-! ### Planar Odd-Harmonic Sharpness Witness and 2D Mean Width -/

section PlanarSharpness

open MeasureTheory intervalIntegral

/-- Unit circle vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

private theorem inner_unitCircleVec (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitCircleVec θ) x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [unitCircleVec, mul_comm]

private theorem unitCircleVec_add_pi (θ : ℝ) :
    unitCircleVec (θ + Real.pi) = -unitCircleVec θ := by
  ext i
  fin_cases i <;> simp [unitCircleVec, Real.cos_add_pi, Real.sin_add_pi]

private theorem unitCircleVec_add_two_pi (θ : ℝ) :
    unitCircleVec (θ + 2 * Real.pi) = unitCircleVec θ := by
  ext i
  fin_cases i <;> simp [unitCircleVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem continuous_unitCircleVec : Continuous unitCircleVec :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

/-- Planar support-function functional weighted by `(1 + ε cos(3θ)) / 2` over `[0, 2π]`.
For `ε = 0` this is the Euclidean planar mean width; for `0 < |ε| ≤ 1` it satisfies every axiom of
`SymmetricSubmodularWidth` except central-inversion symmetry. -/
noncomputable def planarOddHarmonicWidth (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  if h : S.Nonempty then
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + ε * Real.cos (3 * θ)) * S.sup' h (fun x => inner ℝ (unitCircleVec θ) x)
  else 0

private theorem continuous_sup_inner {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    Continuous (fun θ : ℝ => S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact (not_nonempty_empty hS).elim
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [cons_empty, sup'_singleton]
      exact Continuous.inner continuous_unitCircleVec continuous_const
    · simp_rw [sup'_cons hs]
      exact (Continuous.inner continuous_unitCircleVec continuous_const).max (ih hs)

private theorem intervalIntegrable_oddHarmonic_sup (ε : ℝ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    IntervalIntegrable
      (fun θ => (1 + ε * Real.cos (3 * θ)) * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x))
      volume 0 (2 * Real.pi) :=
  ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
    (continuous_sup_inner hS)).intervalIntegrable _ _

private theorem oddHarmonicWeight_nonneg {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    0 ≤ 1 + ε * Real.cos (3 * θ) := by
  rcases hε with ⟨h1, h2⟩
  nlinarith [Real.neg_one_le_cos (3 * θ), Real.cos_le_one (3 * θ)]

private theorem integral_cos_nat_mul {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (Nat.cast_ne_zero.mpr hn),
    integral_cos, mul_zero, Real.sin_zero, sub_zero,
    show (n : ℝ) * (2 * Real.pi) = 0 + n * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_zero, smul_zero]

private theorem integral_sin_nat_mul {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) (Nat.cast_ne_zero.mpr hn),
    integral_sin, mul_zero, Real.cos_zero,
    Real.cos_nat_mul_two_pi, sub_self, smul_zero]

private theorem integral_trig_lincomb_zero {f g h : ℝ → ℝ} (c : ℝ)
    (hg : Continuous g) (hh : Continuous h) (heq : ∀ θ, f θ = (g θ + c * h θ) / 2)
    (hIg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0)
    (hIh : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  rw [show f = fun θ => (g θ + c * h θ) / 2 from funext heq, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      ((hh.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hIg, hIh]
  ring

private theorem integral_cos_three_mul_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * θ) * Real.cos θ = 0 :=
  integral_trig_lincomb_zero (g := fun θ => Real.cos ((4 : ℕ) * θ))
    (h := fun θ => Real.cos ((2 : ℕ) * θ)) 1 (by fun_prop) (by fun_prop) (fun θ => by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) * θ = 3 * θ + θ by ring,
        show (2 : ℝ) * θ = 3 * θ - θ by ring, Real.cos_add, Real.cos_sub]
      ring)
    (integral_cos_nat_mul (by decide)) (integral_cos_nat_mul (by decide))

private theorem integral_cos_three_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * θ) * Real.sin θ = 0 :=
  integral_trig_lincomb_zero (g := fun θ => Real.sin ((4 : ℕ) * θ))
    (h := fun θ => Real.sin ((2 : ℕ) * θ)) (-1) (by fun_prop) (by fun_prop) (fun θ => by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) * θ = 3 * θ + θ by ring,
        show (2 : ℝ) * θ = 3 * θ - θ by ring, Real.sin_add, Real.sin_sub]
      ring)
    (integral_sin_nat_mul (by decide)) (integral_sin_nat_mul (by decide))

private theorem integral_weight_mul_inner (ε : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v = 0 := by
  have heq : (fun θ : ℝ => (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v) =
      fun θ => v 0 * Real.cos θ + v 1 * Real.sin θ +
        (ε * v 0) * (Real.cos (3 * θ) * Real.cos θ) +
        (ε * v 1) * (Real.cos (3 * θ) * Real.sin θ) := funext fun θ => by
    rw [inner_unitCircleVec]
    ring
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ => v 0 * Real.cos θ) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => v 1 * Real.sin θ) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => (ε * v 0) * (Real.cos (3 * θ) * Real.cos θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ => (ε * v 1) * (Real.cos (3 * θ) * Real.sin θ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [integral_add ((hi1.add hi2).add hi3) hi4, integral_add (hi1.add hi2) hi3,
    integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, integral_cos_three_mul_cos, integral_cos_three_mul_sin]
  simp

private theorem integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hc : Continuous fun θ : ℝ => |Real.cos θ| := by fun_prop
  rw [← integral_add_adjacent_intervals ((hc.intervalIntegrable 0 (Real.pi / 2)).trans
        (hc.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2)))
      (hc.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi / 2))
      (hc.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have e1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := integral_congr fun θ hθ => by
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have e2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ := integral_congr fun θ hθ => by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  have e3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
      ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ := integral_congr fun θ hθ => by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    rw [abs_of_nonneg]
    rw [← Real.cos_sub_two_pi θ]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩
  have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [e1, e2, e3, intervalIntegral.integral_neg, integral_cos, integral_cos, integral_cos,
    Real.sin_pi_div_two, Real.sin_zero, hs3, Real.sin_two_pi]
  ring

private theorem integral_abs_inner_unitCircleVec (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (unitCircleVec θ) v| = 4 * ‖v‖ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  have hv0 : v 0 = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hv1 : v 1 = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have dinner : ∀ θ : ℝ, |inner ℝ (unitCircleVec θ) v| = ‖v‖ * |Real.cos (θ - z.arg)| := fun θ => by
    rw [inner_unitCircleVec, hv0, hv1,
      show Real.cos θ * (‖z‖ * Real.cos z.arg) + Real.sin θ * (‖z‖ * Real.sin z.arg) =
        ‖z‖ * (Real.cos θ * Real.cos z.arg + Real.sin θ * Real.sin z.arg) by ring,
      ← Real.cos_sub, abs_mul, abs_of_nonneg (norm_nonneg z), hz_norm]
  simp_rw [dinner]
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_right (fun x => |Real.cos x|) z.arg]
  have hper : Function.Periodic (fun x : ℝ => |Real.cos x|) (2 * Real.pi) := fun x => by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-z.arg) 0
  simp only [zero_add] at hshift
  rw [zero_sub, show 2 * Real.pi - z.arg = -z.arg + 2 * Real.pi by ring,
    hshift, integral_abs_cos_two_pi]
  ring

private theorem integral_cos_three_mul_abs_inner (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) v| = 0 := by
  let f : ℝ → ℝ := fun θ => Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) v|
  have hf_cont : Continuous f := (Real.continuous_cos.comp (by fun_prop)).mul
    (continuous_abs.comp (Continuous.inner continuous_unitCircleVec continuous_const))
  rw [← integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 Real.pi)
    (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))]
  have hcomp := (integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)).symm
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
  have hneg : ∀ θ : ℝ, f (θ + Real.pi) = -f θ := fun θ => by
    dsimp only [f]
    rw [show 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi, unitCircleVec_add_pi, inner_neg_left, abs_neg]
    ring
  rw [hcomp]
  simp_rw [hneg]
  rw [intervalIntegral.integral_neg, add_neg_cancel]

/-- Translation invariance of `planarOddHarmonicWidth ε`. -/
theorem planarOddHarmonicWidth_translate [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    planarOddHarmonicWidth ε (S.image (· + v)) = planarOddHarmonicWidth ε S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSv : (S.image (· + v)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSv, ↓reduceDIte]
    have hsup : ∀ θ : ℝ,
        (S.image (· + v)).sup' hSv (fun x => inner ℝ (unitCircleVec θ) x) =
          S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x) + inner ℝ (unitCircleVec θ) v := by
      intro θ
      rw [Finset.sup'_image]
      refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
      · rw [Function.comp_apply, inner_add_right]
        linarith [Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) hx]
      · obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup' hS (fun y => inner ℝ (unitCircleVec θ) y)
        rw [hmax, ← inner_add_right]
        exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) (y + v)) hx
    simp_rw [hsup, mul_add]
    have hi2 : IntervalIntegrable
        (fun θ => (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
        (Continuous.inner continuous_unitCircleVec continuous_const)).intervalIntegrable _ _
    rw [integral_add (intervalIntegrable_oddHarmonic_sup ε hS) hi2,
      integral_weight_mul_inner, add_zero]

/-- Central inversion flips the sign of the odd-harmonic parameter `ε`. -/
theorem planarOddHarmonicWidth_neg [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    planarOddHarmonicWidth ε (S.image (- ·)) = planarOddHarmonicWidth (-ε) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSn : (S.image (- ·)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSn, ↓reduceDIte]
    congr 1
    let g : ℝ → ℝ := fun θ =>
      (1 - ε * Real.cos (3 * θ)) * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)
    have hper : Function.Periodic g (2 * Real.pi) := fun θ => by
      dsimp only [g]
      have hc : Real.cos (3 * (θ + 2 * Real.pi)) = Real.cos (3 * θ) := by
        simpa [show 3 * (θ + 2 * Real.pi) = 3 * θ + 3 * (2 * Real.pi) by ring] using
          Real.cos_add_nat_mul_two_pi (3 * θ) 3
      simp_rw [hc, unitCircleVec_add_two_pi]
    have heq : ∀ θ : ℝ,
        (1 + ε * Real.cos (3 * θ)) *
            (S.image (- ·)).sup' hSn (fun x => inner ℝ (unitCircleVec θ) x) =
          g (θ + Real.pi) := fun θ => by
      dsimp only [g]
      have hc : Real.cos (3 * (θ + Real.pi)) = -Real.cos (3 * θ) := by
        rw [show 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_pi]
      have hsup : (S.image (- ·)).sup' hSn (fun x => inner ℝ (unitCircleVec θ) x) =
          S.sup' hS (fun x => inner ℝ (unitCircleVec (θ + Real.pi)) x) := by
        rw [Finset.sup'_image]
        congr 1
        ext x
        simp [unitCircleVec_add_pi]
      rw [hc, hsup]
      ring
    simp_rw [heq]
    rw [integral_comp_add_right g Real.pi, zero_add,
      show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    simp only [zero_add] at hshift
    rw [hshift]
    exact integral_congr fun θ _ => by dsimp only [g]; ring

/-- Positive `1`-homogeneity of `planarOddHarmonicWidth ε`. -/
theorem planarOddHarmonicWidth_smul_pos [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : 0 < c) :
    planarOddHarmonicWidth ε (S.image (c • ·)) = c * planarOddHarmonicWidth ε S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSc : (S.image (c • ·)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSc, ↓reduceDIte]
    have hsup : ∀ θ : ℝ,
        (S.image (c • ·)).sup' hSc (fun x => inner ℝ (unitCircleVec θ) x) =
          c * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x) := fun θ => by
      rw [Finset.sup'_image]
      refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
      · rw [Function.comp_apply, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) hx) hc.le
      · obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup' hS (fun y => inner ℝ (unitCircleVec θ) y)
        rw [hmax, ← real_inner_smul_right]
        exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) (c • y)) hx
    simp_rw [hsup, mul_left_comm _ c]
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Convex-hull monotonicity of `planarOddHarmonicWidth ε` for `ε ∈ [-1, 1]`. -/
theorem planarOddHarmonicWidth_mono_convexHull {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {T S : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.Nonempty)
    (hsub : (↑T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ convexHull ℝ (↑S : Set _)) :
    planarOddHarmonicWidth ε T ≤ planarOddHarmonicWidth ε S := by
  have hS : S.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1
    ((Finset.coe_nonempty.2 hT).mono hsub))
  simp only [planarOddHarmonicWidth, hT, hS, ↓reduceDIte]
  refine mul_le_mul_of_nonneg_left (integral_mono_on (by positivity)
    (intervalIntegrable_oddHarmonic_sup ε hT) (intervalIntegrable_oddHarmonic_sup ε hS)
    fun θ _ => mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun y hy => ?_)
      (oddHarmonicWeight_nonneg hε θ)) (by positivity)
  let M := S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)
  exact convexHull_min
    (fun x hx => Finset.le_sup' (fun z => inner ℝ (unitCircleVec θ) z) (Finset.mem_coe.mp hx))
    ((convex_Iic M).linear_preimage (innerSL ℝ (unitCircleVec θ)).toLinearMap) (hsub hy)

/-- Exact Minkowski additivity of `planarOddHarmonicWidth ε` on nonempty finite sets. -/
theorem planarOddHarmonicWidth_add [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hA : A.Nonempty) (hB : B.Nonempty) :
    planarOddHarmonicWidth ε (A + B) =
      planarOddHarmonicWidth ε A + planarOddHarmonicWidth ε B := by
  have hAB : (A + B).Nonempty := hA.add hB
  simp only [planarOddHarmonicWidth, hA, hB, hAB, ↓reduceDIte]
  have hsup : ∀ θ : ℝ,
      (A + B).sup' hAB (fun x => inner ℝ (unitCircleVec θ) x) =
        A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x) +
          B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x) := fun θ => by
    refine le_antisymm (Finset.sup'_le _ _ fun z hz => ?_) ?_
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [inner_add_right]
      exact add_le_add (Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) ha)
        (Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) hb)
    · obtain ⟨a, ha, ha_eq⟩ := A.exists_mem_eq_sup' hA (fun x => inner ℝ (unitCircleVec θ) x)
      obtain ⟨b, hb, hb_eq⟩ := B.exists_mem_eq_sup' hB (fun x => inner ℝ (unitCircleVec θ) x)
      rw [ha_eq, hb_eq, ← inner_add_right]
      exact Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) (add_mem_add ha hb)
  simp_rw [hsup, mul_add]
  rw [integral_add (intervalIntegrable_oddHarmonic_sup ε hA)
    (intervalIntegrable_oddHarmonic_sup ε hB), mul_add]

/-- Euclidean wire normalization: for every `ε : ℝ` and all `u, v`, `planarOddHarmonicWidth ε`
agrees identically with Euclidean distance `dist u v` on two-point sets. -/
theorem planarOddHarmonicWidth_pair [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planarOddHarmonicWidth ε {u, v} = dist u v := by
  set w := v - u with hw_def
  have himg : ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).image (· + u) = {u, v} := by
    simp [image_insert, image_singleton, hw_def]
  rw [← himg, planarOddHarmonicWidth_translate]
  have hne : ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, by simp⟩
  simp only [planarOddHarmonicWidth, hne, ↓reduceDIte]
  have hsup : ∀ θ : ℝ,
      ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).sup' hne
          (fun x => inner ℝ (unitCircleVec θ) x) =
        (1 / 2 : ℝ) * inner ℝ (unitCircleVec θ) w +
          (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w| := fun θ => by
    rw [sup'_insert ⟨w, by simp⟩, sup'_singleton, inner_zero_right]
    rcases le_total 0 (inner ℝ (unitCircleVec θ) w) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
    · rw [max_eq_left h, abs_of_nonpos h]
      ring
  simp_rw [hsup]
  have hdecomp : ∀ θ : ℝ,
      (1 + ε * Real.cos (3 * θ)) *
          ((1 / 2 : ℝ) * inner ℝ (unitCircleVec θ) w +
            (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w|) =
        (1 / 2 : ℝ) * ((1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) w) +
          (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w| +
          (ε / 2) * (Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) w|) := fun _ => by ring
  simp_rw [hdecomp]
  have hc_inn : Continuous (fun θ => inner ℝ (unitCircleVec θ) w) :=
    Continuous.inner continuous_unitCircleVec continuous_const
  have hi1 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * ((1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) w))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (by fun_prop)))).mul hc_inn)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w|)
      volume 0 (2 * Real.pi) := (continuous_const.mul hc_inn.abs).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ => (ε / 2) * (Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) w|))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul
      hc_inn.abs)).intervalIntegrable _ _
  rw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_weight_mul_inner, integral_abs_inner_unitCircleVec,
    integral_cos_three_mul_abs_inner, hw_def, dist_eq_norm u v, norm_sub_rev u v]
  ring

/-- Intersecting submodularity of `planarOddHarmonicWidth ε` for `ε ∈ [-1, 1]`. -/
theorem planarOddHarmonicWidth_submodular_inter [DecidableEq (EuclideanSpace ℝ (Fin 2))] {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAB : (A ∩ B).Nonempty) :
    planarOddHarmonicWidth ε (A ∪ B) + planarOddHarmonicWidth ε (A ∩ B) ≤
      planarOddHarmonicWidth ε A + planarOddHarmonicWidth ε B := by
  have hA : A.Nonempty := hAB.mono inter_subset_left
  have hB : B.Nonempty := hAB.mono inter_subset_right
  have hU : (A ∪ B).Nonempty := hA.mono subset_union_left
  simp only [planarOddHarmonicWidth, hA, hB, hAB, hU, ↓reduceDIte]
  rw [← mul_add, ← mul_add,
    ← integral_add (intervalIntegrable_oddHarmonic_sup ε hU)
      (intervalIntegrable_oddHarmonic_sup ε hAB),
    ← integral_add (intervalIntegrable_oddHarmonic_sup ε hA)
      (intervalIntegrable_oddHarmonic_sup ε hB)]
  refine mul_le_mul_of_nonneg_left (integral_mono_on (by positivity)
    ((intervalIntegrable_oddHarmonic_sup ε hU).add (intervalIntegrable_oddHarmonic_sup ε hAB))
    ((intervalIntegrable_oddHarmonic_sup ε hA).add (intervalIntegrable_oddHarmonic_sup ε hB))
    fun θ _ => ?_) (by positivity)
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (oddHarmonicWeight_nonneg hε θ)
  rw [Finset.sup'_union hA hB]
  have hmin : (A ∩ B).sup' hAB (fun x => inner ℝ (unitCircleVec θ) x) ≤
      min (A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x))
        (B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x)) :=
    le_min (Finset.sup'_le _ _ fun x hx =>
        Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) (mem_inter.mp hx).1)
      (Finset.sup'_le _ _ fun x hx =>
        Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) (mem_inter.mp hx).2)
  linarith [max_add_min (A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x))
    (B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x))]

/-- Concrete 2D `SymmetricSubmodularWidth` instance given by the planar mean width (`ε = 0`),
witnessing non-vacuity of `SymmetricSubmodularWidth` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarMeanWidth [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    SymmetricSubmodularWidth (EuclideanSpace ℝ (Fin 2)) where
  toFun := planarOddHarmonicWidth 0
  map_translate := planarOddHarmonicWidth_translate 0
  map_neg S := by simpa using planarOddHarmonicWidth_neg 0 S
  map_smul_pos := planarOddHarmonicWidth_smul_pos 0
  mono_convexHull _ _ hT hsub :=
    planarOddHarmonicWidth_mono_convexHull ⟨by norm_num, by norm_num⟩ hT hsub
  add_le _ _ hA hB := (planarOddHarmonicWidth_add 0 hA hB).le
  map_pair := planarOddHarmonicWidth_pair 0
  submodular_inter _ _ hAB :=
    planarOddHarmonicWidth_submodular_inter ⟨by norm_num, by norm_num⟩ hAB

/-- Vertices of the standard equilateral triangle inscribed in the unit circle of `ℝ²`. -/
noncomputable def equilateralVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  | 2 => !₂[-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]

/-- The standard equilateral triangle `{w₀, w₁, w₂}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralTriangle [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  {equilateralVertex 0, equilateralVertex 1, equilateralVertex 2}

/-- Half-perimeter of `equilateralTriangle` is `3 √3 / 2`. -/
theorem equilateralTriangle_halfPerimeter :
    (dist (equilateralVertex 0) (equilateralVertex 1) +
      dist (equilateralVertex 1) (equilateralVertex 2) +
      dist (equilateralVertex 2) (equilateralVertex 0)) / 2 = 3 * Real.sqrt 3 / 2 := by
  have hd : ∀ i j : Fin 3, i ≠ j →
      dist (equilateralVertex i) (equilateralVertex j) = Real.sqrt 3 := by
    intro i j hij
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq,
            sq_abs]
         congr 1
         nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  rw [hd 0 1 (by decide), hd 1 2 (by decide), hd 2 0 (by decide)]
  ring

private theorem sup_equilateral_sector0 {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3))
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec θ) x) = Real.cos θ := by
  have hc : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    rcases le_total 0 θ with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hθ.2
    · rw [← Real.cos_neg θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [hθ.1])
  have hs_abs : |Real.sin θ| ≤ Real.sqrt 3 / 2 := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), hc]
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs_abs
  have hv0 : inner ℝ (unitCircleVec θ) (equilateralVertex 0) = Real.cos θ := by
    simp [inner_unitCircleVec, equilateralVertex]
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_)
    (hv0 ▸ Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) (by simp [equilateralTriangle]))
  simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hv0.le
  · rw [inner_unitCircleVec]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3, hc, hs2]
  · rw [inner_unitCircleVec]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3, hc, hs1]

private theorem sup_equilateral_rotate (θ : ℝ) [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) x) =
      equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec θ) x) := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  let prev : Fin 3 → Fin 3
    | 0 => 2
    | 1 => 0
    | 2 => 1
  have hrot : ∀ i : Fin 3,
      inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) (equilateralVertex i) =
        inner ℝ (unitCircleVec θ) (equilateralVertex (prev i)) := fun i => by
    fin_cases i <;>
      rw [inner_unitCircleVec, inner_unitCircleVec, Real.cos_add, Real.sin_add, hc23, hs23]
    all_goals
      simp only [prev, equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
    all_goals
      simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) (Finset.sup'_le _ _ fun x hx => ?_)
  · simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hrot 0).trans_le (Finset.le_sup' _ (by simp [equilateralTriangle, prev]))
    · exact (hrot 1).trans_le (Finset.le_sup' _ (by simp [equilateralTriangle, prev]))
    · exact (hrot 2).trans_le (Finset.le_sup' _ (by simp [equilateralTriangle, prev]))
  · simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hrot 1).symm.trans_le (Finset.le_sup' _ (by simp [equilateralTriangle]))
    · exact (hrot 2).symm.trans_le (Finset.le_sup' _ (by simp [equilateralTriangle]))
    · exact (hrot 0).symm.trans_le (Finset.le_sup' _ (by simp [equilateralTriangle]))

private theorem integral_sector_oddHarmonic (ε : ℝ) :
    ∫ θ in -(Real.pi / 3)..(Real.pi / 3), (1 + ε * Real.cos (3 * θ)) * Real.cos θ =
      Real.sqrt 3 + (Real.sqrt 3 / 8) * ε := by
  let F : ℝ → ℝ := fun θ =>
    Real.sin θ + ε * ((1 / 8 : ℝ) * Real.sin (4 * θ) + (1 / 4 : ℝ) * Real.sin (2 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 3)) (Real.pi / 3),
      HasDerivAt F ((1 + ε * Real.cos (3 * θ)) * Real.cos θ) θ := fun θ _ => by
    have hd := (Real.hasDerivAt_sin θ).add
      ((((Real.hasDerivAt_sin (4 * θ)).comp θ
          (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))).const_mul (1 / 8 : ℝ) |>.add
        (((Real.hasDerivAt_sin (2 * θ)).comp θ
          (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))).const_mul (1 / 4 : ℝ))).const_mul ε)
    refine hd.congr_deriv ?_
    rw [show 4 * θ = 3 * θ + θ by ring, show 2 * θ = 3 * θ - θ by ring,
      Real.cos_add, Real.cos_sub]
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  dsimp only [F]
  rw [show (4 : ℝ) * -(Real.pi / 3) = -(4 * (Real.pi / 3)) by ring,
    show (2 : ℝ) * -(Real.pi / 3) = -(2 * (Real.pi / 3)) by ring,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_pi_div_three, hs2, hs4]
  ring

/-- Exact evaluation of `planarOddHarmonicWidth ε` on `equilateralTriangle`:
`3 √3 / 2 + (3 √3 / 16) ε`. -/
theorem planarOddHarmonicWidth_equilateralTriangle [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (ε : ℝ) :
    planarOddHarmonicWidth ε equilateralTriangle =
      3 * Real.sqrt 3 / 2 + (3 * Real.sqrt 3 / 16) * ε := by
  have hne : equilateralTriangle.Nonempty := ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
  simp only [planarOddHarmonicWidth, hne, ↓reduceDIte]
  set g : ℝ → ℝ := fun θ =>
    (1 + ε * Real.cos (3 * θ)) * equilateralTriangle.sup' hne (fun x => inner ℝ (unitCircleVec θ) x)
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
      (continuous_sup_inner hne)
  have hg_per3 : Function.Periodic g (2 * Real.pi / 3) := fun θ => by
    dsimp only [g]
    rw [show 3 * (θ + 2 * Real.pi / 3) = 3 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi,
      sup_equilateral_rotate]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
    simpa [show (3 : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by ring] using
      hg_per3.nat_mul 3 θ
  have hshift := hg_per.intervalIntegral_add_eq (-(Real.pi / 3)) 0
  simp only [zero_add, show -(Real.pi / 3) + 2 * Real.pi = 5 * Real.pi / 3 by ring] at hshift
  have hi1 := hg_cont.intervalIntegrable (μ := volume) (-(Real.pi / 3)) (Real.pi / 3)
  have hi2 := hg_cont.intervalIntegrable (μ := volume) (Real.pi / 3) Real.pi
  have hi3 := hg_cont.intervalIntegrable (μ := volume) Real.pi (5 * Real.pi / 3)
  have hsec_shift : ∀ a b : ℝ,
      ∫ θ in (a + 2 * Real.pi / 3)..(b + 2 * Real.pi / 3), g θ = ∫ θ in a..b, g θ := fun a b => by
    rw [← integral_comp_add_right g (2 * Real.pi / 3)]
    exact integral_congr fun θ _ => hg_per3 θ
  have hsec2 : ∫ θ in (Real.pi / 3)..Real.pi, g θ = ∫ θ in -(Real.pi / 3)..(Real.pi / 3), g θ := by
    simpa [show -(Real.pi / 3) + 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring] using
      hsec_shift (-(Real.pi / 3)) (Real.pi / 3)
  have hsec3 : ∫ θ in Real.pi..(5 * Real.pi / 3), g θ = ∫ θ in (Real.pi / 3)..Real.pi, g θ := by
    simpa [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring] using
      hsec_shift (Real.pi / 3) Real.pi
  have hsec1 : ∫ θ in -(Real.pi / 3)..(Real.pi / 3), g θ =
      Real.sqrt 3 + (Real.sqrt 3 / 8) * ε := by
    rw [← integral_sector_oddHarmonic ε]
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only [g]
    rw [sup_equilateral_sector0 hθ]
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      3 * (Real.sqrt 3 + (Real.sqrt 3 / 8) * ε) := by
    rw [← hshift, ← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← integral_add_adjacent_intervals hi1 hi2, hsec3, hsec2, hsec1]
    ring
  have hres : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      3 * Real.sqrt 3 / 2 + (3 * Real.sqrt 3 / 16) * ε := by
    rw [hint_eq]
    ring
  exact hres

/-- **Odd-Harmonic Sharpness:** For any `ε ≠ 0`, `planarOddHarmonicWidth ε` violates both
central-inversion symmetry and the triangle half-perimeter law on `equilateralTriangle` (while for
`ε ∈ [-1, 1]` satisfying every other axiom of `SymmetricSubmodularWidth`). -/
theorem planarOddHarmonicWidth_ne_halfPerimeter [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {ε : ℝ} (hε0 : ε ≠ 0) :
    planarOddHarmonicWidth ε (equilateralTriangle.image (- ·)) ≠
        planarOddHarmonicWidth ε equilateralTriangle ∧
      planarOddHarmonicWidth ε equilateralTriangle ≠
        (dist (equilateralVertex 0) (equilateralVertex 1) +
          dist (equilateralVertex 1) (equilateralVertex 2) +
          dist (equilateralVertex 2) (equilateralVertex 0)) / 2 := by
  rw [planarOddHarmonicWidth_neg, planarOddHarmonicWidth_equilateralTriangle,
    planarOddHarmonicWidth_equilateralTriangle, equilateralTriangle_halfPerimeter]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> intro h <;> exact hε0 (by nlinarith)

end PlanarSharpness

end Cslib.Geometry
