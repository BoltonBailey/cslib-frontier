/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceDetourPlacement
import Mathlib.Analysis.Normed.Module.Convex
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembling ordered patches of the actual reference drawing

The actual finite reference crossing set determines disjoint neighborhoods and local
source-oriented detours. On each original indexed route the complete center list is sorted
by its source cut parameters. Free routes use a literal finite append word; frozen routes
are retained as the original single segment, including when they pass through patches.
The resulting drawing retains vertices, endpoints and vertex contacts, has simple routes,
and preserves outgoing germs up to internally proved positive factors.

## Main results

* `ReferencePatchAssembly`: named data and properties tied to one constructed drawing.
* `exists_reference_patch_assembly`: internally selected neighborhoods, complete ordered
  patches and their actual global assembly, with exact all-real local/global parameter maps.
  A free local segment has index `3*q+1+j`; a frozen cut uses the original parameter
  `α+(β-α)*t`. Reversal takes the raw first piece to the last source-oriented local piece.

This is original finite coordinate geometry. The downstream
`exists_reference_crossing_regularization` in `ReferenceRegularization` constructs an
assembly with exact pair-contact correspondence, transverse contacts and no triple supports
away from declared vertices. Parity, frozen placement, Hanani–Tutte and query/source
recognition remain open under
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091).

-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal

private theorem sorted_reference_cuts (I : FixedRotationInput)
    (e : Fin (subdivisionGraph I).edges.length) (C : Set ℂ) (hC : C.Finite)
    (ρ : ℂ → ℝ) (α β : C → ℝ) (hab : ∀ z, α z < β z)
    (hdisj : C.PairwiseDisjoint fun z => Metric.closedBall z (ρ z))
    (ha : ∀ z : C, AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (α z) ∈ Metric.ball z.val (ρ z.val))
    (hb : ∀ z : C, AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (β z) ∈ Metric.ball z.val (ρ z.val)) :
    ∃ L : List C, L.Nodup ∧ (∀ z : C, z ∈ L) ∧ L.Pairwise (fun z w => β z < α w) := by
  classical
  let := hC.fintype
  let f : ℝ →ᵃ[ℝ] ℂ :=
    AffineMap.lineMap ((referenceDrawing I).route e).start ((referenceDrawing I).route e).finish
  have hseg (u : C) {t : ℝ} (ht : t ∈ Set.Icc (α u) (β u)) :
      f t ∈ Metric.closedBall u.val (ρ u.val) :=
    Metric.ball_subset_closedBall ((segment_eq_Icc (hab u).le ▸
      (Convex.affine_preimage (𝕜 := ℝ) f (convex_ball u.val (ρ u.val))).segment_subset
        (ha u) (hb u)) ht)
  have hcuts {z w : C} (hne : z ≠ w) {t : ℝ} (hz : t ∈ Set.Icc (α z) (β z))
      (hw : t ∈ Set.Icc (α w) (β w)) : False :=
    Set.disjoint_left.mp (hdisj z.property w.property fun h => hne (Subtype.ext h))
      (hseg z hz) (hseg w hw)
  have hinj : Function.Injective α := fun z w heq => by_contra fun hne =>
    hcuts hne ⟨le_rfl, (hab z).le⟩ ⟨heq ▸ le_rfl, heq ▸ (hab w).le⟩
  let : LinearOrder C := LinearOrder.lift' α hinj
  exact ⟨Finset.univ.sort, Finset.sort_nodup _ _,
    fun _ => (Finset.mem_sort _).mpr (Finset.mem_univ _),
    (Finset.sortedLT_sort (Finset.univ : Finset C)).pairwise.imp fun {z w} hzw =>
      by_contra fun hn =>
        hcuts (ne_of_lt hzw) ⟨(show α z < α w from hzw).le, le_of_not_gt hn⟩ ⟨le_rfl, (hab w).le⟩⟩

private theorem vertex_contacts_from_support {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length) (C : Set ℂ) (ρ : ℂ → ℝ)
    (havoid : ∀ z ∈ C, ∀ v ∈ (subdivisionGraph I).vertices,
      (referenceDrawing I).vertex v ∉ Metric.ball z (ρ z))
    (q : Route) (hq : q.IsSimple)
    (hstart : q.start = ((referenceDrawing I).route e).start)
    (hfinish : q.finish = ((referenceDrawing I).route e).finish)
    (hsupport : q.support ⊆ ((referenceDrawing I).route e).support ∪ ⋃ z ∈ C, Metric.ball z (ρ z)) :
    ∀ (i : Fin q.segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      ∀ v ∈ (subdivisionGraph I).vertices, q.eval i t = (referenceDrawing I).vertex v →
        ∃ b, q.AtEnd i t b ∧ Dart.vertex (e, b) = v := fun i t ht v hv heq => by
  have hopen : q.start ≠ q.finish :=
    hstart.symm ▸ hfinish.symm ▸ (Route.isSimple_line_iff _ _).mp (referenceDrawing_simple hI e)
  rcases hsupport (heq ▸ q.at_mem_support i ht) with hold | hball
  · obtain ⟨j, u, hu, huval⟩ := (Route.mem_support_iff _ _).mp hold
    obtain ⟨b, hb, hbv⟩ := referenceDrawing_vertex_contacts hI e j hu hv huval
    have hend : q.eval i t = q.endpoint b := heq.trans <| by
      cases b <;> simpa only [Route.endpoint, Bool.false_eq_true, ↓reduceIte, hstart, hfinish] using
        ((Route.at_eq_endpoint _ j hu _ hb).symm.trans huval).symm
    have hp := hq.position_eq_of_eval_eq hopen i (if b then Fin.last q.bends else 0)
      (t := if b then 1 else 0) ht
      (by cases b <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨zero_le_one, le_rfl⟩]) (by
        cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, Route.eval, Route.endpoint,
          Route.start, Route.finish, Route.segments, AffineMap.lineMap_apply_zero,
          AffineMap.lineMap_apply_one, Fin.castSucc_zero, Fin.succ_last] using hend)
    refine ⟨b, ?_, hbv⟩
    cases b <;> simpa only [Route.AtEnd, Route.position, Route.segments, Bool.false_eq_true,
      ↓reduceIte, Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
      zero_add] using hp
  · exact let ⟨z, hz, hw⟩ := Set.mem_iUnion₂.mp hball; (havoid z hz v hv hw).elim

private theorem free_local_pieces (r s d : ℝ) (z : ℂ) (flip : Bool) :
    let P :=
      (if flip then (Route.slopeDetour r s d).reverse else Route.slopeDetour r s d).translate z
    P.segments = 2 ∧
    (∀ t : ℝ, P.eval 0 t = AffineMap.lineMap P.start (z + (⟨0, d⟩ : ℂ)) t) ∧
    (∀ t : ℝ, P.eval 1 t = AffineMap.lineMap (z + (⟨0, d⟩ : ℂ)) P.finish t) ∧
    (∀ t : ℝ, P.eval (if flip then 1 else 0) (if flip then 1 - t else t) =
      z + (Route.slopeDetour r s d).eval 0 t) ∧
    P.start.re = z.re + (if flip then r else -r) ∧
    P.finish.re = z.re + (if flip then -r else r) := by
  cases flip <;> refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun t => ?_, rfl, rfl⟩
  · change AffineMap.lineMap (z + _) (z + _) t = z + AffineMap.lineMap _ _ t
    simp only [Bool.false_eq_true, ↓reduceIte, AffineMap.lineMap_apply_module',
      add_sub_add_left_eq_sub]
    rw [add_left_comm]
    rfl
  · change AffineMap.lineMap (z + _) (z + _) (1 - t) = z + AffineMap.lineMap _ _ t
    rw [AffineMap.lineMap_apply_one_sub]
    simp only [↓reduceIte, AffineMap.lineMap_apply_module', add_sub_add_left_eq_sub]
    rw [add_left_comm]
    rfl

private theorem chain_patch_word {ι : Type*} (L : List ι) (a b : ℂ)
    (left middle right : ι → ℂ) (R : ℂ → ℂ → Prop)
    (hab : R a b) (hfirst : ∀ z ∈ L, R a (left z)) (hfinal : ∀ z ∈ L, R (right z) b)
    (hlocal : ∀ z ∈ L, R (left z) (middle z) ∧ R (middle z) (right z))
    (hbetween : L.Pairwise fun z w => R (right z) (left w)) :
    (a :: L.flatMap (fun z => [left z, middle z, right z]) ++ [b]).IsChain R := by
  induction L generalizing a with
  | nil => exact List.isChain_cons_cons.mpr ⟨hab, List.IsChain.singleton _⟩
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨hfirst z List.mem_cons_self, (hlocal z List.mem_cons_self).1,
      (hlocal z List.mem_cons_self).2, ih (right z) (hfinal z List.mem_cons_self)
        (List.pairwise_cons.mp hbetween).1 (fun w hw => hfinal w (List.mem_cons_of_mem _ hw))
        (fun w hw => hlocal w (List.mem_cons_of_mem _ hw)) (List.pairwise_cons.mp hbetween).2⟩

private abbrev routePatchNodes {ι : Type*} (a b : ℂ) (L : List ι)
    (left middle right : ι → ℂ) : List ℂ :=
  a :: L.flatMap (fun z => [left z, middle z, right z]) ++ [b]

private theorem routePatchNodes_length {ι : Type*} (a b : ℂ) (L : List ι)
    (left middle right : ι → ℂ) :
    (routePatchNodes a b L left middle right).length = 3 * L.length + 2 := by
  simp only [routePatchNodes, List.length_cons, List.length_append, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
  omega

private def free_route {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ) : Route :=
  match L with
  | [] => (referenceDrawing I).route e
  | z :: zs =>
      ([middle z, right z] ++ zs.flatMap (fun w => [left w, middle w, right w]) ++
        [((referenceDrawing I).route e).finish]).foldl Route.append
          (Route.line ((referenceDrawing I).route e).start (left z))

private theorem free_route_segments {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ) :
    (free_route e L left middle right).segments = 3 * L.length + 1 := by
  cases L with
  | nil => rfl
  | cons _ _ =>
    simp only [free_route, Route.segments_foldl_append, List.length_append, List.length_cons,
      List.length_nil, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      show ∀ a b : ℂ, (Route.line a b).segments = 1 from fun _ _ => rfl]
    omega

private theorem free_route_eval {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ)
    (i : Fin (free_route e L left middle right).segments) (t : ℝ) :
    let w := routePatchNodes ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish L left middle right
    (free_route e L left middle right).eval i t =
      AffineMap.lineMap
        (w[i.val]'(by
          have := Nat.lt_of_lt_of_eq i.isLt (free_route_segments e L left middle right)
          rw [routePatchNodes_length]
          omega))
        (w[i.val + 1]'(by
          have := Nat.lt_of_lt_of_eq i.isLt (free_route_segments e L left middle right)
          rw [routePatchNodes_length]
          omega)) t :=
  match L, i with
  | [], i => Fin.eq_zero i ▸ Route.eval_line _ _ 0 t
  | _ :: _, i => by
    simpa only [free_route, routePatchNodes, List.flatMap_cons, List.cons_append,
      List.nil_append] using Route.eval_foldl_append_line _ _ _ i t

private theorem free_route_point {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ)
    (k : Fin ((free_route e L left middle right).segments + 1)) :
    (free_route e L left middle right).point k =
      (routePatchNodes ((referenceDrawing I).route e).start ((referenceDrawing I).route e).finish
        L left middle right)[k.val]'(by
          have := Nat.lt_of_lt_of_eq k.isLt
            (congrArg (· + 1) (free_route_segments e L left middle right))
          rw [routePatchNodes_length]
          omega) :=
  Fin.cases (by
      simpa only [Route.eval, AffineMap.lineMap_apply_zero, Fin.castSucc_zero, Fin.val_zero] using
        free_route_eval e L left middle right 0 0)
    (fun i => by simpa only [Route.eval, AffineMap.lineMap_apply_one, Fin.val_succ] using
      free_route_eval e L left middle right i 1) k

private theorem free_route_ends {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ) :
    (free_route e L left middle right).start = ((referenceDrawing I).route e).start ∧
      (free_route e L left middle right).finish = ((referenceDrawing I).route e).finish :=
  ⟨free_route_point e L left middle right 0, by
    cases L with
    | nil => rfl
    | cons z zs => simpa only [free_route, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Route.endpoint, ↓reduceIte] using
        Route.endpoint_append _ ((referenceDrawing I).route e).finish true⟩

private theorem free_route_patch_eval {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (left middle right : ι → ℂ) (q : Fin L.length) (j : Fin 2) :
    ∃ i : Fin (free_route e L left middle right).segments,
      i.val = 3 * q.val + 1 + j.val ∧ ∀ t : ℝ,
        (free_route e L left middle right).eval i t =
          AffineMap.lineMap ([left L[q], middle L[q], right L[q]][j.castSucc])
            ([left L[q], middle L[q], right L[q]][j.succ]) t := by
  have hp : ((L.take q.val).flatMap fun z => [left z, middle z, right z]).length = 3 * q.val := by
    simp [List.length_flatMap, Nat.mul_comm]
  have hget (k : Fin 3) :
      (routePatchNodes ((referenceDrawing I).route e).start
        ((referenceDrawing I).route e).finish L left middle right)[3 * q.val + 1 + k.val]'(by
          rw [routePatchNodes_length]
          omega) = [left L[q], middle L[q], right L[q]][k] := by
    simpa only [routePatchNodes, List.cons_append,
      show 3 * q.val + 1 + k.val = (3 * q.val + k.val) + 1 by omega, List.getElem_cons_succ,
      List.getElem_append_left (hp ▸ List.flatMap_prefix_add_lt L _ q.isLt k.isLt),
      Fin.getElem_fin, hp] using
      List.getElem_flatMap_prefix_add L (fun z => [left z, middle z, right z]) q.isLt k.isLt
  exact ⟨⟨3 * q.val + 1 + j.val, by simp only [free_route_segments]; omega⟩, rfl, fun t =>
    (free_route_eval e L left middle right _ t).trans <|
      congrArg₂ (AffineMap.lineMap · · t) (hget j.castSucc)
        (by simpa only [Fin.val_succ, Nat.add_assoc] using hget j.succ)⟩

namespace ReferencePatchAssembly

/-- An indexed reference edge whose support contains the given actual crossing. -/
abbrev IncidentEdge (I : FixedRotationInput) (z : referenceCrossingPoints I) :=
  {e : Fin (subdivisionGraph I).edges.length // z.val ∈ ((referenceDrawing I).route e).support}

/-- An actual reference crossing lying on the specified indexed edge. -/
abbrev EdgeCenter (I : FixedRotationInput) (e : Fin (subdivisionGraph I).edges.length) :=
  {z : ℂ // z ∈ referenceCrossingPoints I ∧ z ∈ ((referenceDrawing I).route e).support}

end ReferencePatchAssembly

/-- One internally chosen reference patch assembly, with all data and properties tied to
its drawing. `exists_reference_patch_assembly` constructs it from `Valid I` alone.
Local contact facts do not assert global pair-contact regularization. -/
structure ReferencePatchAssembly (I : FixedRotationInput) where
  /-- Radius at each actual crossing center. -/
  radii : ℂ → ℝ
  /-- Shared horizontal extent of each local family. -/
  extent : referenceCrossingPoints I → ℝ
  /-- Internally chosen local detour heights. -/
  height : ∀ z : referenceCrossingPoints I, ReferencePatchAssembly.IncidentEdge I z → ℝ
  /-- Source parameter at the start of each cut. -/
  startParam : ∀ z : referenceCrossingPoints I, ReferencePatchAssembly.IncidentEdge I z → ℝ
  /-- Source parameter at the finish of each cut. -/
  finishParam : ∀ z : referenceCrossingPoints I, ReferencePatchAssembly.IncidentEdge I z → ℝ
  /-- Complete source-ordered center list for each indexed edge. -/
  centers : ∀ e, List (ReferencePatchAssembly.EdgeCenter I e)
  /-- Actual source-oriented local routes. -/
  patch : ∀ z : referenceCrossingPoints I, ReferencePatchAssembly.IncidentEdge I z → Route
  /-- Actual assembled polygonal drawing. -/
  drawing : PolygonalDrawing (subdivisionGraph I)
  /-- The full actual crossing set is finite. -/
  crossings_finite : (referenceCrossingPoints I).Finite
  /-- Every selected neighborhood radius is positive. -/
  radii_pos : ∀ z ∈ referenceCrossingPoints I, 0 < radii z
  /-- Distinct crossing neighborhoods have disjoint closed balls. -/
  balls_disjoint : (referenceCrossingPoints I).PairwiseDisjoint
    (fun z => Metric.closedBall z (radii z))
  /-- Each closed neighborhood excludes every declared vertex, including isolates. -/
  avoids_vertices : ∀ z ∈ referenceCrossingPoints I,
    ∀ v ∈ (subdivisionGraph I).vertices,
      (referenceDrawing I).vertex v ∉ Metric.closedBall z (radii z)
  /-- Each closed neighborhood excludes every nonincident original support. -/
  avoids_nonincident : ∀ z ∈ referenceCrossingPoints I,
    ∀ e : Fin (subdivisionGraph I).edges.length,
      z ∉ ((referenceDrawing I).route e).support →
      Disjoint (Metric.closedBall z (radii z)) ((referenceDrawing I).route e).support
  /-- Every local extent is positive. -/
  extent_pos : ∀ z, 0 < extent z
  /-- Local routes are precisely the translated, source-oriented existing detours. -/
  patch_eq : ∀ (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z),
    let D := referenceDrawing I
    let s := (D.route e.val).start.re + (D.route e.val).finish.re
    let frozen := ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen
    let raw := if frozen then
      Route.line ⟨-extent z, -extent z * s⟩ ⟨extent z, extent z * s⟩
      else Route.slopeDetour (extent z) s (height z e)
    patch z e = (if decide ((D.route e.val).finish.re < (D.route e.val).start.re)
      then raw.reverse else raw).translate z.val
  /-- Every cut has two strictly interior, source-ordered parameters. -/
  cut_bounds : ∀ z e, 0 < startParam z e ∧ startParam z e < finishParam z e ∧
    finishParam z e < 1
  /-- A local route starts at its original source cut point. -/
  patch_start : ∀ z e, (patch z e).start =
    AffineMap.lineMap (k := ℝ) ((referenceDrawing I).route e.val).start
      ((referenceDrawing I).route e.val).finish (startParam z e)
  /-- A local route finishes at its original source cut point. -/
  patch_finish : ∀ z e, (patch z e).finish =
    AffineMap.lineMap (k := ℝ) ((referenceDrawing I).route e.val).start
      ((referenceDrawing I).route e.val).finish (finishParam z e)
  /-- Every local route is simple as a continuum. -/
  patch_simple : ∀ z e, (patch z e).IsSimple
  /-- Every local support lies in its selected open ball. -/
  patch_support : ∀ z e, (patch z e).support ⊆ Metric.ball z.val (radii z.val)
  /-- Frozen members have zero detour height. -/
  frozen_height : ∀ (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z),
    ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen = true →
      height z e = 0
  /-- A frozen local member is literally its original one-segment cut. -/
  frozen_patch : ∀ (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z),
    ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen = true →
      patch z e = Route.line
        (AffineMap.lineMap (k := ℝ) ((referenceDrawing I).route e.val).start
          ((referenceDrawing I).route e.val).finish
          (startParam z e))
        (AffineMap.lineMap (k := ℝ) ((referenceDrawing I).route e.val).start
          ((referenceDrawing I).route e.val).finish
          (finishParam z e))
  /-- Distinct members of one local family have exactly one support contact. -/
  patch_pair_unique : ∀ z e f, e ≠ f →
    ∃! w : ℂ, w ∈ (patch z e).support ∧ w ∈ (patch z f).support
  /-- Every local pair contact has actual open parameters and nonzero determinant. -/
  patch_transverse : ∀ z e f, e ≠ f → ∀ w : ℂ,
    w ∈ (patch z e).support → w ∈ (patch z f).support →
      ∃ (i : Fin (patch z e).segments) (j : Fin (patch z f).segments) (u v : ℝ),
        u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
        (patch z e).eval i u = w ∧ (patch z f).eval j v = w ∧
        let a := (patch z e).point i.succ - (patch z e).point i.castSucc
        let b := (patch z f).point j.succ - (patch z f).point j.castSucc
        a.re * b.im - a.im * b.re ≠ 0
  /-- No three distinct members of one local family share a support point. -/
  patch_no_triple : ∀ z e f g, e ≠ f → e ≠ g → f ≠ g → ∀ w : ℂ,
    w ∈ (patch z e).support → w ∈ (patch z f).support → w ∉ (patch z g).support
  /-- Each source-ordered center list has no duplicate occurrence. -/
  centers_nodup : ∀ e, (centers e).Nodup
  /-- Every actual crossing on an indexed edge occurs in its selected list. -/
  centers_complete : ∀ e (z : ReferencePatchAssembly.EdgeCenter I e), z ∈ centers e
  /-- Consecutive selected cuts are strictly separated in source order. -/
  centers_ordered : ∀ e, (centers e).Pairwise (fun z w =>
    finishParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩ <
      startParam ⟨w.val, w.property.1⟩ ⟨e, w.property.2⟩)
  /-- All declared vertex positions are unchanged. -/
  vertex_eq : drawing.vertex = (referenceDrawing I).vertex
  /-- The assembled route is the literal free append word or the original frozen route. -/
  route_eq :
    let H := subdivisionGraph I
    let D := referenceDrawing I
    let E := Fin H.edges.length
    let F : E → Bool := fun e => ((subdivide I)[e.val]'(by
      simpa only [H, subdivisionGraph, List.length_map] using e.isLt)).frozen
    let C : Set ℂ := referenceCrossingPoints I
    let X : C → Type := fun z => {e : E // z.val ∈ (D.route e).support}
    let Z : E → Type := fun e => {z : ℂ // z ∈ C ∧ z ∈ (D.route e).support}
    let site : ∀ e : E, Z e → C := fun _ z => ⟨z.val, z.property.1⟩
    let occurrence : ∀ (e : E) (z : Z e), X (site e z) := fun e z => ⟨e, z.property.2⟩
    let cutα : ∀ e : E, Z e → ℝ := fun e z => startParam (site e z) (occurrence e z)
    let cutβ : ∀ e : E, Z e → ℝ := fun e z => finishParam (site e z) (occurrence e z)
    let left : ∀ e : E, Z e → ℂ := fun e z =>
      AffineMap.lineMap (D.route e).start (D.route e).finish (cutα e z)
    let middle : ∀ e : E, Z e → ℂ := fun e z =>
      z.val + (⟨0, height (site e z) (occurrence e z)⟩ : ℂ)
    let right : ∀ e : E, Z e → ℂ := fun e z =>
      AffineMap.lineMap (D.route e).start (D.route e).finish (cutβ e z)
    ∀ e : E, drawing.route e = if F e then D.route e else
      List.casesOn (centers e) (D.route e) (fun z zs =>
        ([middle e z, right e z] ++ zs.flatMap (fun w => [left e w, middle e w, right e w]) ++
          [(D.route e).finish]).foldl Route.append (Route.line (D.route e).start (left e z)))
  /-- A free assembled route has exactly three segments per patch and one outer gap. -/
  segments_eq : ∀ e : Fin (subdivisionGraph I).edges.length,
    ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = false →
      (drawing.route e).segments = 3 * (centers e).length + 1
  /-- Every assembled route is simple as a continuum. -/
  simple : ∀ e, (drawing.route e).IsSimple
  /-- Every continuum contact with a declared vertex is the correct route end. -/
  vertex_contacts : ∀ e (i : Fin (drawing.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
    ∀ v ∈ (subdivisionGraph I).vertices, (drawing.route e).eval i t = drawing.vertex v →
      ∃ b, (drawing.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v
  /-- Outgoing germs retain their directions with positive real factors. -/
  germs : ∀ e b, ∃ c : ℝ, 0 < c ∧
    (drawing.route e).germ b = c • ((referenceDrawing I).route e).germ b
  /-- Every selected local segment has its exact all-real global parameter map. -/
  patch_embedding : ∀ (e : Fin (subdivisionGraph I).edges.length) (q : Fin (centers e).length),
    let z := (centers e)[q]
    let p := patch ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩
    let frozen := ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen
    (frozen = false → ∀ j : Fin p.segments,
      ∃ i : Fin (drawing.route e).segments, i.val = 3 * q.val + 1 + j.val ∧
        ∀ t : ℝ, (drawing.route e).eval i t = p.eval j t) ∧
    (frozen = true → ∀ t : ℝ, (drawing.route e).eval 0
      (startParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩ +
        (finishParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩ -
          startParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩) * t) = p.eval 0 t)
  /-- The raw first detour piece maps to the source-oriented first or last local piece. -/
  raw_first_embedding : ∀ (e : Fin (subdivisionGraph I).edges.length),
    ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = false →
    ∀ q : Fin (centers e).length,
      let z := (centers e)[q]
      let site : referenceCrossingPoints I := ⟨z.val, z.property.1⟩
      let occurrence : ReferencePatchAssembly.IncidentEdge I site := ⟨e, z.property.2⟩
      let s := ((referenceDrawing I).route e).start.re + ((referenceDrawing I).route e).finish.re
      let raw := if ((subdivide I)[e.val]'(by
          simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen then
        Route.line ⟨-extent site, -extent site * s⟩ ⟨extent site, extent site * s⟩
        else Route.slopeDetour (extent site) s (height site occurrence)
      ∃ i : Fin (drawing.route e).segments,
        i.val = 3 * q.val +
          (if ((referenceDrawing I).route e).finish.re <
            ((referenceDrawing I).route e).start.re then 2 else 1) ∧
        ∀ t : ℝ, (drawing.route e).eval i
          (if ((referenceDrawing I).route e).finish.re <
            ((referenceDrawing I).route e).start.re then 1 - t else t) =
          z.val + raw.eval 0 t


private theorem free_route_word_support {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) {C : Set ℂ} {ρ : ℂ → ℝ}
    {ι : Type*} (site : ι → C) (L : List ι) (cutα cutβ : ι → ℝ)
    (left middle right : ι → ℂ)
    (hleft : ∀ z, left z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutα z))
    (hright : ∀ z, right z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutβ z))
    (hmargins : ∀ z, 0 < cutα z ∧ cutα z < cutβ z ∧ cutβ z < 1)
    (hleftBall : ∀ z, left z ∈ Metric.ball (site z).val (ρ (site z).val))
    (hmidBall : ∀ z, middle z ∈ Metric.ball (site z).val (ρ (site z).val))
    (hrightBall : ∀ z, right z ∈ Metric.ball (site z).val (ρ (site z).val))
    (hsorted : L.Pairwise fun z w => cutβ z < cutα w) :
    (free_route e L left middle right).support ⊆
      ((referenceDrawing I).route e).support ∪ ⋃ z ∈ C, Metric.ball z (ρ z) := fun z hz => by
  let D := referenceDrawing I
  let S := (D.route e).support ∪ ⋃ z ∈ C, Metric.ball z (ρ z)
  have hOld := (Route.support_line (D.route e).start (D.route e).finish).symm
  have hold {x y : ℂ} (hx : x ∈ (D.route e).support) (hy : y ∈ (D.route e).support) :
      segment ℝ x y ⊆ S :=
    ((hOld ▸ convex_segment _ _).segment_subset hx hy).trans Set.subset_union_left
  have hL (w : ι) : left w ∈ (D.route e).support :=
    hleft w ▸ hOld ▸ lineMap_mem_segment ℝ _ _
      ⟨(hmargins w).1.le, ((hmargins w).2.1.trans (hmargins w).2.2).le⟩
  have hR (w : ι) : right w ∈ (D.route e).support :=
    hright w ▸ hOld ▸ lineMap_mem_segment ℝ _ _
      ⟨((hmargins w).1.trans (hmargins w).2.1).le, (hmargins w).2.2.le⟩
  have hchain := chain_patch_word L (D.route e).start (D.route e).finish left middle right
    (fun x y => segment ℝ x y ⊆ S)
    (hold (hOld ▸ left_mem_segment ℝ _ _) (hOld ▸ right_mem_segment ℝ _ _))
    (fun w _ => hold (hOld ▸ left_mem_segment ℝ _ _) (hL w))
    (fun w _ => hold (hR w) (hOld ▸ right_mem_segment ℝ _ _))
    (fun w _ => have hB : Metric.ball (site w).val (ρ (site w).val) ⊆ S :=
        fun _ hw => .inr (Set.mem_iUnion₂.mpr ⟨(site w).val, (site w).property, hw⟩)
      ⟨((convex_ball _ _).segment_subset (hleftBall w) (hmidBall w)).trans hB,
       ((convex_ball _ _).segment_subset (hmidBall w) (hrightBall w)).trans hB⟩)
    (hsorted.imp fun _ => hold (hR _) (hL _))
  obtain ⟨i, t, ht, rfl⟩ := (Route.mem_support_iff _ z).mp hz
  exact (free_route_eval e L left middle right i t).symm ▸
    (List.isChain_iff_getElem.mp hchain i.val _) (lineMap_mem_segment ℝ _ _ ht)

private theorem free_route_isSimple_of_cuts {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length) {ι : Type*}
    (L : List ι) (cutα cutβ : ι → ℝ) (left middle right : ι → ℂ)
    (hleft : ∀ z, left z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutα z))
    (hright : ∀ z, right z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutβ z))
    (hmargins : ∀ z, 0 < cutα z ∧ cutα z < cutβ z ∧ cutβ z < 1)
    (hlocal : ∀ z ∈ L,
      let sgn : ℝ :=
        if ((referenceDrawing I).route e).finish.re < ((referenceDrawing I).route e).start.re
        then -1 else 1
      sgn * (left z).re < sgn * (middle z).re ∧ sgn * (middle z).re < sgn * (right z).re)
    (hsorted : L.Pairwise fun z w => cutβ z < cutα w) :
    (free_route e L left middle right).IsSimple := by
  let a := ((referenceDrawing I).route e).start
  let b := ((referenceDrawing I).route e).finish
  have hne : a.re ≠ b.re := (parabolaPoint_injective.eq_iff.not).mp
    ((Route.isSimple_line_iff _ _).mp (referenceDrawing_simple hI e))
  let sgn : ℝ := if b.re < a.re then -1 else 1
  let ξ (w : ℂ) : ℝ := sgn * w.re
  have hab : ξ a < ξ b := by
    simp only [ξ, sgn]
    split_ifs <;> rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have hproj (t : ℝ) : ξ (AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish t) = AffineMap.lineMap (ξ a) (ξ b) t := by
    simp only [ξ, a, b, AffineMap.lineMap_apply_module', Complex.add_re, Complex.smul_re,
      Complex.sub_re, smul_eq_mul]
    ring
  have hchain := chain_patch_word L a b left middle right (fun x y => ξ x < ξ y) hab
    (fun z _ => by
      simpa only [hleft z, hproj] using (left_lt_lineMap_iff_lt (hmargins z).1).mpr hab)
    (fun z _ => by
      simpa only [hright z, hproj] using (lineMap_lt_right_iff_lt (hmargins z).2.2).mpr hab)
    hlocal (hsorted.imp fun {z w} hzw => by
      simpa only [hright z, hleft w, hproj] using (lineMap_lt_lineMap_iff_of_lt' hab).mpr hzw)
  have hmono {i j : Fin ((free_route e L left middle right).segments + 1)} (hij : i < j) :
      ξ ((free_route e L left middle right).point i) <
        ξ ((free_route e L left middle right).point j) := by
    let hlt (k : Fin ((free_route e L left middle right).segments + 1)) :=
      routePatchNodes_length a b L left middle right ▸
        Nat.lt_of_lt_of_eq k.isLt (congrArg (· + 1) (free_route_segments e L left middle right))
    rw [free_route_point, free_route_point]
    exact (List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.isChain_iff_pairwise.mp
      ((List.isChain_map ξ).mpr hchain)))) i.val j.val (hlt i) (hlt j) (Fin.lt_def.mp hij)
  by_cases hd : b.re < a.re
  · exact Route.reverse_reverse (free_route e L left middle right) ▸
      (Route.isSimple_of_strictMono_re fun _ _ hij => by
        have h := hmono (Fin.rev_lt_rev.mpr hij)
        simp only [ξ, sgn, hd, ↓reduceIte, neg_one_mul, neg_lt_neg_iff] at h
        exact h).reverse
  · exact Route.isSimple_of_strictMono_re fun _ _ hij => by
      simpa only [ξ, sgn, hd, ↓reduceIte, one_mul] using hmono hij

private theorem assembled_route_germs {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) (frozen : Bool) {ι : Type*}
    (L : List ι) (cutα cutβ : ι → ℝ) (left middle right : ι → ℂ)
    (hleft : ∀ z, left z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutα z))
    (hright : ∀ z, right z = AffineMap.lineMap ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish (cutβ z))
    (hmargins : ∀ z, 0 < cutα z ∧ cutα z < cutβ z ∧ cutβ z < 1) (tag : Bool) :
    let Q := if frozen then (referenceDrawing I).route e else free_route e L left middle right
    ∃ c : ℝ, 0 < c ∧ Q.germ tag = c • ((referenceDrawing I).route e).germ tag := by
  cases frozen
  · cases L with
    | nil =>
      exact ⟨1, zero_lt_one, by simp only [Bool.false_eq_true, ↓reduceIte, free_route, one_smul]⟩
    | cons z zs =>
      cases tag
      · have hfold (p : Route) (xs : List ℂ) :
            (xs.foldl Route.append p).germ false = p.germ false :=
          List.recOn xs (fun _ => rfl)
            (fun x _ ih p => (ih _).trans (Route.germ_append p x false)) p
        refine ⟨cutα z, (hmargins z).1, ?_⟩
        simpa only [Bool.false_eq_true, ↓reduceIte, free_route, hfold,
          show ∀ a b : ℂ, (Route.line a b).germ false = b - a from fun _ _ => rfl,
          show ((referenceDrawing I).route e).germ false =
            ((referenceDrawing I).route e).finish - ((referenceDrawing I).route e).start from rfl,
          hleft z, vsub_eq_sub] using AffineMap.lineMap_vsub_left (k := ℝ)
            ((referenceDrawing I).route e).start ((referenceDrawing I).route e).finish (cutα z)
      · let last := (z :: zs).getLast (List.cons_ne_nil z zs)
        refine ⟨1 - cutβ last, sub_pos.mpr (hmargins last).2.2, ?_⟩
        have hgerm : (free_route e (z :: zs) left middle right).germ true =
            right last - ((referenceDrawing I).route e).finish := by
          conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil z zs)]
          cases (z :: zs).dropLast <;>
            simp only [free_route, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.nil_append, List.cons_append, List.append_assoc, List.foldl_append,
              List.foldl_cons, List.foldl_nil, Route.germ_append,
              show ∀ (p : Route) (a : ℂ), (p.append a).finish = a from
                fun p a => Route.endpoint_append p a true,
              ↓reduceIte] <;> rfl
        simpa only [Bool.false_eq_true, ↓reduceIte, hgerm,
          show ((referenceDrawing I).route e).germ true =
            ((referenceDrawing I).route e).start - ((referenceDrawing I).route e).finish from rfl,
          hright last, vsub_eq_sub] using AffineMap.lineMap_vsub_right (k := ℝ)
            ((referenceDrawing I).route e).start ((referenceDrawing I).route e).finish (cutβ last)
  · exact ⟨1, zero_lt_one, by simp only [↓reduceIte, one_smul]⟩

private theorem assembled_patch_embedding {I : FixedRotationInput}
    (e : Fin (subdivisionGraph I).edges.length) (frozen : Bool) {ι : Type*}
    (L : List ι) (cutα cutβ : ι → ℝ) (left middle right : ι → ℂ) (P : ι → Route)
    (hseg : frozen = false → ∀ z, (P z).segments = 2)
    (hpieces : frozen = false → ∀ z,
      (∀ t : ℝ, (P z).eval 0 t = AffineMap.lineMap (left z) (middle z) t) ∧
      (∀ t : ℝ, (P z).eval 1 t = AffineMap.lineMap (middle z) (right z) t))
    (hkeep : frozen = true → ∀ z, P z = Route.line
      (AffineMap.lineMap ((referenceDrawing I).route e).start
        ((referenceDrawing I).route e).finish (cutα z))
      (AffineMap.lineMap ((referenceDrawing I).route e).start
        ((referenceDrawing I).route e).finish (cutβ z)))
    (q : Fin L.length) :
    let z := L[q]
    (frozen = false → ∀ j : Fin (P z).segments,
      ∃ i : Fin (if frozen then (referenceDrawing I).route e
          else free_route e L left middle right).segments,
        i.val = 3 * q.val + 1 + j.val ∧
        ∀ t : ℝ, (if frozen then (referenceDrawing I).route e
          else free_route e L left middle right).eval i t = (P z).eval j t) ∧
    (frozen = true → ∀ t : ℝ,
      (if frozen then (referenceDrawing I).route e
        else free_route e L left middle right).eval 0 (cutα z + (cutβ z - cutα z) * t) =
        (P z).eval 0 t) := by
  let z := L[q]
  cases frozen
  · refine ⟨fun _ j => ?_, nofun⟩
    obtain ⟨i, hi, hieval⟩ :=
      free_route_patch_eval e L left middle right q ⟨j.val, hseg rfl z ▸ j.isLt⟩
    refine ⟨i, hi, fun t => (hieval t).trans ?_⟩
    obtain ⟨_ | _ | k, hj⟩ := j
    · exact ((hpieces rfl z).1 t).symm
    · exact ((congrArg (fun k => (P z).eval k t)
        (Fin.ext (by simp only [Fin.val_one', hseg rfl z]))).trans ((hpieces rfl z).2 t)).symm
    · exact absurd (hseg rfl z ▸ hj) (by omega)
  · refine ⟨nofun, fun _ t => ?_⟩
    change ((referenceDrawing I).route e).eval 0 (cutα z + (cutβ z - cutα z) * t) = (P z).eval 0 t
    rw [hkeep rfl z, Route.eval_line,
      show ((referenceDrawing I).route e).eval 0 _ = AffineMap.lineMap _ _ _ from
        Route.eval_line ..,
      ← AffineMap.apply_lineMap]
    exact (congrArg _ (by rw [AffineMap.lineMap_apply_ring']; ring)).symm

/-- Construct one complete named-field reference patch assembly from `Valid I` alone.
All selected data and proofs refer to its single drawing. A global assembly with exact
pair-contact correspondence, transverse contacts and no triples away from declared vertices
is provided by `exists_reference_crossing_regularization` in `ReferenceRegularization`.
Parity, placement, Hanani–Tutte and recognition remain open. -/
theorem exists_reference_patch_assembly {I : FixedRotationInput} (hI : Valid I) :
    Nonempty (ReferencePatchAssembly I) := by
  classical
  let D := referenceDrawing I
  let E := Fin (subdivisionGraph I).edges.length
  let F (e : E) : Bool :=
    ((subdivide I)[e.val]'(by simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen
  let C : Set ℂ := referenceCrossingPoints I
  let X (z : C) := {e : E // z.val ∈ (D.route e).support}
  let Z (e : E) := {z : ℂ // z ∈ C ∧ z ∈ (D.route e).support}
  obtain ⟨hC, ρ, hρ, hballs, hexclude⟩ := exists_reference_crossing_neighborhoods hI
  choose r hr d α β hcuts hkeep hpair htrans hno3 using
    fun z : C => exists_reference_detour_placement hI z.property (hρ z.val z.property)
  let s (z : C) (e : X z) : ℝ := (D.route e.val).start.re + (D.route e.val).finish.re
  let P (z : C) (e : X z) : Route :=
    (let raw := if F e.val then Route.line ⟨-r z, -r z * s z e⟩ ⟨r z, r z * s z e⟩
      else Route.slopeDetour (r z) (s z e) (d z e)
      if decide ((D.route e.val).finish.re < (D.route e.val).start.re)
      then raw.reverse else raw).translate z.val
  let site (e : E) (z : Z e) : C := ⟨z.val, z.property.1⟩
  let occ (e : E) (z : Z e) : X (site e z) := ⟨e, z.property.2⟩
  let cutα (e : E) (z : Z e) : ℝ := α (site e z) (occ e z)
  let cutβ (e : E) (z : Z e) : ℝ := β (site e z) (occ e z)
  let left (e : E) (z : Z e) : ℂ :=
    AffineMap.lineMap (D.route e).start (D.route e).finish (cutα e z)
  let middle (e : E) (z : Z e) : ℂ := z.val + (⟨0, d (site e z) (occ e z)⟩ : ℂ)
  let right (e : E) (z : Z e) : ℂ :=
    AffineMap.lineMap (D.route e).start (D.route e).finish (cutβ e z)
  have hmargins (e : E) (z : Z e) : 0 < cutα e z ∧ cutα e z < cutβ e z ∧ cutβ e z < 1 :=
    ⟨(hcuts _ _).1, (hcuts _ _).2.1, (hcuts _ _).2.2.1⟩
  have hαball (e : E) (z : Z e) : left e z ∈ Metric.ball z.val (ρ z.val) :=
    (show (P (site e z) (occ e z)).start = left e z from (hcuts _ _).2.2.2.1) ▸
      (hcuts _ _).2.2.2.2.2.2 ((P _ _).point_mem_support 0)
  have hβball (e : E) (z : Z e) : right e z ∈ Metric.ball z.val (ρ z.val) :=
    (show (P (site e z) (occ e z)).finish = right e z from (hcuts _ _).2.2.2.2.1) ▸
      (hcuts _ _).2.2.2.2.2.2 ((P _ _).point_mem_support (Fin.last _))
  choose L hnd hmem hsorted using fun e : E =>
    sorted_reference_cuts I e {z : ℂ | z ∈ C ∧ z ∈ (D.route e).support}
      (hC.subset fun _ hz => hz.1) ρ (cutα e) (cutβ e) (fun z => (hmargins e z).2.1)
      (fun _ hz _ hw hzw => hballs hz.1 hw.1 hzw) (hαball e) (hβball e)
  have hloc {e : E} (he : F e = false) (z : Z e) := by
    let raw := Route.slopeDetour (r (site e z)) (s (site e z) (occ e z)) (d (site e z) (occ e z))
    have hfree : P (site e z) (occ e z) =
        (if decide ((D.route e).finish.re < (D.route e).start.re)
          then raw.reverse else raw).translate z.val := by
      simp only [P, raw, site, occ, he, Bool.false_eq_true, ↓reduceIte]
    have hp := free_local_pieces (r (site e z)) (s (site e z) (occ e z))
      (d (site e z) (occ e z)) z.val (decide ((D.route e).finish.re < (D.route e).start.re))
    dsimp only at hp
    rw [← hfree, show (P (site e z) (occ e z)).start = left e z from (hcuts _ _).2.2.2.1,
      show (P (site e z) (occ e z)).finish = right e z from (hcuts _ _).2.2.2.2.1] at hp
    exact hp
  let Q (e : E) : Route :=
    if F e then D.route e else free_route e (L e) (left e) (middle e) (right e)
  have hends (e : E) : (Q e).start = (D.route e).start ∧ (Q e).finish = (D.route e).finish := by
    cases hf : F e <;>
      simp only [Q, D, hf, Bool.false_eq_true, ↓reduceIte, and_self, free_route_ends]
  have hsimple (e : E) : (Q e).IsSimple := by
    cases hf : F e
    · simpa only [Q, hf, Bool.false_eq_true, ↓reduceIte] using
        free_route_isSimple_of_cuts hI e (L e) (cutα e) (cutβ e) (left e) (middle e) (right e)
          (fun _ => rfl) (fun _ => rfl) (hmargins e) (fun z _ => by
            by_cases hd : (D.route e).finish.re < (D.route e).start.re <;>
              simp only [D, hd, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                (hloc hf z).2.2.2.2.1, (hloc hf z).2.2.2.2.2, middle, Complex.add_re] <;>
              constructor <;> linarith [hr (site e z)]) (hsorted e)
    · simpa only [Q, hf, ↓reduceIte] using referenceDrawing_simple hI e
  let D' : PolygonalDrawing (subdivisionGraph I) := ⟨D.vertex, Q, fun e tag => by
    cases tag <;> simp only [Route.endpoint, Bool.false_eq_true, ↓reduceIte, (hends e).1,
      (hends e).2, ← D.endpoint_eq]⟩
  have hembed (e : E) (q : Fin (L e).length) :=
    assembled_patch_embedding e (F e) (L e) (cutα e) (cutβ e) (left e) (middle e) (right e)
      (fun z => P (site e z) (occ e z)) (fun he z => (hloc he z).1)
      (fun he z => ⟨(hloc he z).2.1, (hloc he z).2.2.1⟩)
      (fun he z => (hkeep (site e z) (occ e z) he).2) q
  refine ⟨⟨ρ, r, d, α, β, L, P, D', hC, hρ, hballs, fun _ hz => (hexclude _ hz).1,
    fun _ hz => (hexclude _ hz).2, hr, fun _ _ => rfl,
    fun z e => ⟨(hcuts z e).1, (hcuts z e).2.1, (hcuts z e).2.2.1⟩,
    fun _ _ => (hcuts _ _).2.2.2.1, fun _ _ => (hcuts _ _).2.2.2.2.1,
    fun _ _ => (hcuts _ _).2.2.2.2.2.1, fun _ _ => (hcuts _ _).2.2.2.2.2.2,
    fun _ _ hf => (hkeep _ _ hf).1, fun _ _ hf => (hkeep _ _ hf).2,
    hpair, htrans, hno3, hnd, hmem, hsorted, rfl, fun e => ?_,
    fun e he => by simpa only [D', Q, F, he, Bool.false_eq_true, ↓reduceIte] using
      free_route_segments e (L e) (left e) (middle e) (right e),
    hsimple, fun e => vertex_contacts_from_support hI e C ρ
      (fun _ hz v hv hw => (hexclude _ hz).1 v hv (Metric.ball_subset_closedBall hw))
      (Q e) (hsimple e) (hends e).1 (hends e).2 (by
        cases hf : F e
        · simpa only [Q, hf, Bool.false_eq_true, ↓reduceIte] using
            free_route_word_support e (site e) (L e) (cutα e) (cutβ e) (left e) (middle e) (right e)
              (fun _ => rfl) (fun _ => rfl) (hmargins e) (hαball e)
              (fun z => by
                simpa only [(hloc hf z).2.1 1, AffineMap.lineMap_apply_one] using
                  (hcuts (site e z) (occ e z)).2.2.2.2.2.2
                    ((P _ _).at_mem_support 0 ⟨zero_le_one, le_rfl⟩))
              (hβball e) (hsorted e)
        · exact fun _ hw => .inl (by simpa only [Q, hf, ↓reduceIte] using hw)),
    fun e tag => assembled_route_germs e (F e) (L e) (cutα e) (cutβ e)
      (left e) (middle e) (right e) (fun _ => rfl) (fun _ => rfl) (hmargins e) tag,
    hembed, fun e he q => ?_⟩⟩
  · cases hf : F e <;> cases hL : L e <;>
      simp only [D', Q, free_route, F, D, site, occ, cutα, cutβ, left, middle, right, hf, hL,
        Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨i, hi, hieval⟩ :=
      (hembed e q).1 he (if (D.route e).finish.re < (D.route e).start.re then 1 else 0)
    refine ⟨i, ?_, fun t => (hieval _).trans ?_⟩
    · by_cases hd : (D.route e).finish.re < (D.route e).start.re <;>
        simp only [hd, D, ↓reduceIte, hi, Fin.val_one', Fin.val_zero,
          (hloc he (L e)[q]).1, add_zero]
    · rw [(fun | false => fun _ _ _ _ => rfl | true => nofun :
          ∀ b, b = false → ∀ (r₁ r₂ : Route) t,
            (if b = true then r₁ else r₂).eval 0 t = r₂.eval 0 t) _ he]
      by_cases hd : (D.route e).finish.re < (D.route e).start.re <;>
        simpa only [hd, D, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] using
          (hloc he (L e)[q]).2.2.2.1 t


end Cslib.Complexity.Graph.RotationRecognition
