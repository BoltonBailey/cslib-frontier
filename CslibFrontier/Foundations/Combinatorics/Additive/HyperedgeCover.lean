/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.LinearAlgebra.SimultaneousCompression
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Covering products by sums along hyperedges

Edges in a uniform hypergraph have labels in `Z`. Edges of one label form a matching.
For each edge prescribe a subspace in its own label's coordinate, with any two prescribed
subspaces at the same label spanning the block. A vertex receives a single linear map,
shared across all its incidences.

## Main results

* `Cslib.exists_hyperedge_cover` realizes all but a bounded fraction of the prescribed
  cylinders exactly. It allows distinct labels' edges to intersect in all but one vertex.

This original construction extends the private-plane idea for pairs in sparse rulers to
uniform hypergraphs. The motivating case assigns the lines through zero of a finite plane
to the edges at a label. Together their cylinders cover the whole product at that label.
-/

open Finset

namespace Cslib

variable {K X Y B I J E Z : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup X] [Module K X]

open scoped Classical in
private noncomputable def blockMap (z : E → Z) (edge : E → J ↪ I)
    (P : E → B →ₗ[K] B) (i : I) (w : Z) : B →ₗ[K] B :=
  if h : ∃ e, z e = w ∧ i ∈ Set.range (edge e) then P h.choose else LinearMap.id

private theorem blockMap_incident (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (e : E) (j : J) : blockMap z edge P (edge e j) (z e) = P e :=
  let h : ∃ f, z f = z e ∧ edge e j ∈ Set.range (edge f) := ⟨e, rfl, j, rfl⟩
  (dite_eq_left h).trans (congrArg P (hmatch _ e h.choose_spec.1 _ h.choose_spec.2 ⟨j, rfl⟩))

variable [Fintype J]

open scoped Classical in
private lemma sum_ite_map (F : J → B →ₗ[K] B) (j : J) (x : B) :
    ∑ k, F k (if k = j then x else 0) = F j x := by
  simp [apply_ite]

open scoped Classical in
private theorem other_block [Nonempty J] (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (e : E) (w : Z) (hw : z e ≠ w) (b : B) :
    ∃ y : J → B, ∑ j, blockMap z edge P (edge e j) w (y j) = b := by
  by_cases hall : ∀ j, ∃ f, z f = w ∧ edge e j ∈ Set.range (edge f)
  · let g j := (hall j).choose
    have hg j := (hall j).choose_spec
    let j := Classical.arbitrary J
    obtain ⟨l, hl⟩ : ∃ l, g j ≠ g l := by
      by_contra! hn
      exact hw ((hsep e (g j) (Set.range_subset_iff.mpr fun l => hn l ▸ (hg l).2)).trans (hg j).1)
    obtain ⟨u, v, huv⟩ := hspan _ _ ((hg j).1.trans (hg l).1.symm) hl b
    exact ⟨fun k => (if k = j then u else 0) + (if k = l then v else 0), by
      simp only [map_add, sum_add_distrib, sum_ite_map, blockMap, dite_eq_left (hall j),
        dite_eq_left (hall l)]
      exact huv⟩
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    exact ⟨fun k => if k = j then b else 0, by
      simp only [sum_ite_map, blockMap, dite_eq_right hj, LinearMap.id_apply]⟩

private noncomputable def vertexMap (z : E → Z) (edge : E → J ↪ I)
    (P : E → B →ₗ[K] B) (i : I) : Y × (Z → B) →ₗ[K] Y × (Z → B) :=
  LinearMap.id.prodMap (LinearMap.piMap (blockMap z edge P i))

open scoped Classical in
private theorem edge_range [Nonempty J] (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (e : E) :
    Set.range (fun x : J → Y × (Z → B) => ∑ j, vertexMap z edge P (edge e j) (x j)) =
      {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    change (∑ j, vertexMap z edge P (edge e j) (x j)).2 (z e) ∈ (P e).range
    rw [Prod.snd_sum, Finset.sum_apply (M := fun _ : Z => B)]
    exact Submodule.sum_mem _ fun j _ =>
      blockMap_incident z edge P hmatch e j ▸ LinearMap.mem_range_self (P e) ((x j).2 (z e))
  · rintro ⟨b, hb⟩
    let j₀ := Classical.arbitrary J
    choose y hy using fun w => if he : z e = w then
        ⟨fun j => if j = j₀ then b else 0, by
          simp only [← he, blockMap_incident z edge P hmatch, sum_ite_map, hb]⟩
      else other_block z edge P hsep hspan e w he (v.2 w)
    refine ⟨fun j => (if j = j₀ then v.1 else 0, fun w => y w j), Prod.ext ?_ (funext fun w => ?_)⟩
    · simp [Prod.fst_sum, vertexMap]
    · simpa [Prod.snd_sum, Finset.sum_apply (M := fun _ : Z => B), vertexMap] using hy w

/-- Let each label's edges be disjoint, with distinct supports across labels. Prescribe at
each edge `e` a cylinder restricting only block `z e` to the range of `P e`. Within a label,
any two block images must span. Each cylinder is at most as large as the input tuple space, and
the free factor `Y` must accommodate the tuples with a zero coordinate.

There is one linear map per vertex such that the sums along all but a `2 / (|K| - 1)`
fraction of edges realize their entire prescribed cylinders. -/
public theorem exists_hyperedge_cover
    [Finite K] [Finite E] [Finite Z] [Finite B] [Finite X] [Finite Y]
    (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (hsize : ∀ e, Nat.card {v : Y × (Z → B) // v.2 (z e) ∈ (P e).range} ≤ Nat.card (J → X))
    (hfree : Nat.card {x : J → X // ∃ j, x j = 0} ≤ Nat.card Y) :
    ∃ A : I → X →ₗ[K] Y × (Z → B), Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, A (edge e j) (x j)) ≠
        {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range}} * (Nat.card K - 1) ≤
          2 * Nat.card E := by
  let M : I → Y × (Z → B) →ₗ[K] Y × (Z → B) := vertexMap z edge P
  have hr (e : E) : Set.range (fun x : J → Y × (Z → B) => ∑ j, M (edge e j) (x j)) =
      {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range} := by
    rcases isEmpty_or_nonempty J with _ | _
    · exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
        (fun _ ⟨_, hx⟩ => ⟨0, by simp [← hx]⟩)
        ((hsize e).trans (Nat.card_unique.le.trans Nat.card_pos))
    · exact edge_range z edge P hmatch hsep hspan e
  obtain ⟨A, hA⟩ := exists_compression_preserving_edge_sums M edge (fun e => hr e ▸ hsize e)
    (fun e j => hfree.trans (Nat.card_le_card_of_injective
      (fun y : Y => ⟨M (edge e j) (y, 0), LinearMap.mem_range_self _ _⟩)
      fun _ _ h => congrArg (fun v => v.val.1) h))
  exact ⟨fun i => (M i).comp (A i), by simpa only [hr, LinearMap.comp_apply] using hA⟩

end Cslib
