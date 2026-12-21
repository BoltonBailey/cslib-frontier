/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Foundations.Topology.ClosedBallSeparation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.Arg
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Algebra.Affine

/-!
# Outgoing segments and small intersections of equal planar rays

These elementary geometric lemmas relate actual polygonal segments to their outgoing
germs. Equal nonzero arguments yield common points at arbitrarily small positive segment
parameters; no disk or isotopy provider is assumed.

A sufficiently small ball about any point avoids every segment of a finite arrangement
that does not contain that point. The proof uses compactness of actual real segments and
finite union. When each pair has at most one interior intersection, all crossings admit
pairwise disjoint closed neighborhoods that also avoid a prescribed finite set of points.

## Main results

* `Cslib.Polygonal.exists_small_smul_eq_of_arg_eq`: equal rays meet at small positive parameters.
* `Cslib.Polygonal.Route.eval_near_end`: actual interpolation along an outgoing germ.
* `Cslib.Polygonal.Route.position_near_end_mem`: these parameters are inside the whole route.
-/

public section

namespace Cslib.Polygonal

/-- A point of a straight radial segment away from its base has the segment's direction. -/
theorem arg_sub_eq_of_mem_segment_left {z q w : ℂ}
    (hw : w ∈ segment ℝ z q) (hne : w ≠ z) : (w - z).arg = (q - z).arg := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  have hp : 0 < s := hs.1.lt_of_ne (fun h => hne (by rw [← h, AffineMap.lineMap_apply_zero]))
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
    Complex.arg_ofReal_mul hp]

/-- Two nonzero complex vectors with the same argument have equal positive scalar multiples
with both scalars smaller than any prescribed positive bound. -/
theorem exists_small_smul_eq_of_arg_eq {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (harg : u.arg = v.arg) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Set.Ioo 0 δ, ∃ t ∈ Set.Ioo 0 δ, s • u = t • v := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Complex.sameRay_of_arg_eq harg).exists_pos hu hv
  have hk : 0 < a + b := add_pos ha hb
  have hlt {x : ℝ} (hx : x < a + b) : δ / (a + b) * x < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk]
    nlinarith
  refine ⟨δ / (a + b) * a, ⟨by positivity, hlt (by linarith)⟩,
    δ / (a + b) * b, ⟨by positivity, hlt (by linarith)⟩, ?_⟩
  rw [mul_smul, mul_smul, hab]

namespace Route

variable (p : Route)

/-- First segment at the first end; last segment at the last end. -/
@[expose] def endSegment (b : Bool) : Fin p.segments := if b then Fin.last p.bends else 0

/-- Local outgoing time converted to the orientation of a listed segment. -/
@[expose] def endTime (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

/-- Conversion to listed-segment time preserves the unit parameter interval. -/
theorem endTime_mem (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    endTime b t ∈ Set.Icc 0 1 := by
  cases b
  · exact ht
  · constructor <;> dsimp [endTime] <;> linarith [ht.1, ht.2]

/-- The actual segment at outgoing time `t` is the endpoint plus `t` times its germ. -/
theorem eval_near_end (b : Bool) (t : ℝ) :
    p.eval (p.endSegment b) (endTime b t) = p.endpoint b + t • p.germ b := by
  cases b
  · simp [eval, endSegment, endTime, endpoint, germ, start, AffineMap.lineMap_apply_module',
      add_comm]
  · simp only [eval, endSegment, endTime, ↓reduceIte, AffineMap.lineMap_apply_one_sub,
      endpoint, germ, finish, Fin.succ_last]
    rw [AffineMap.lineMap_apply_module', add_comm]

/-- The global parameter of a point on an outgoing segment, including the final segment's
reversed local orientation. -/
theorem position_near_end (b : Bool) (t : ℝ) :
    p.position (p.endSegment b) (endTime b t) =
      if b then (p.segments : ℝ) - t else t := by
  cases b <;> simp [position, endSegment, endTime, segments, add_sub_assoc]

/-- A strictly internal outgoing time is strictly internal to the entire chain. -/
theorem position_near_end_mem (b : Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    p.position (p.endSegment b) (endTime b t) ∈ Set.Ioo 0 (p.segments : ℝ) := by
  rw [position_near_end]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> cast_linarith [Nat.le_add_left 1 p.bends, ht.1, ht.2]

/-- Outgoing time `0` at either end is that end of the route. -/
theorem atEnd_near_end_zero (b : Bool) :
    p.AtEnd (p.endSegment b) (endTime b 0) b := by
  cases b <;> simp [AtEnd, position_near_end]

/-- Strictly internal outgoing parameters are neither end of the entire route. -/
theorem not_atEnd_near_end (b c : Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ¬p.AtEnd (p.endSegment b) (endTime b t) c := by
  have h := p.position_near_end_mem b ht
  cases c <;> dsimp [AtEnd] <;> linarith [h.1, h.2]

end Route
end Cslib.Polygonal

/-! ### A small neighborhood of a finite straight-segment arrangement -/

namespace Cslib.Polygonal

open Cslib.ForMathlib.Metric (exists_pairwiseDisjoint_closedBall)

/-- A finite family of genuine planar segments has a neighborhood of `z` meeting only
segments that already contain `z`. Degenerate segments are allowed in this general lemma. -/
theorem exists_ball_only_incident_segments {ι : Type*} [Finite ι] (a b : ι → ℂ) (z : ℂ) :
    ∃ ε > 0, ∀ i w, w ∈ Metric.ball z ε → w ∈ segment ℝ (a i) (b i) →
      z ∈ segment ℝ (a i) (b i) := by
  classical
  let K : Set ℂ := ⋃ i, if z ∈ segment ℝ (a i) (b i) then ∅ else segment ℝ (a i) (b i)
  have hc : IsClosed K := isClosed_iUnion_of_finite fun i => by
    split_ifs
    · exact isClosed_empty
    · rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z (by simp [K])
  exact ⟨ε, hε, fun i w hw hseg => by_contra fun hzi =>
    hball hw (Set.mem_iUnion.mpr ⟨i, by simpa only [hzi, ↓reduceIte] using hseg⟩)⟩

/-- Common interior points of two distinct indexed segments of an arrangement. -/
@[expose] def openSegmentCrossings {ι : Type*} (a b : ι → ℂ) : Set ℂ :=
  {z | ∃ i j, i ≠ j ∧ z ∈ openSegment ℝ (a i) (b i) ∧ z ∈ openSegment ℝ (a j) (b j)}

/-- If each distinct pair of segments has at most one interior intersection, the
crossing points are finite. They have pairwise disjoint closed neighborhoods with
positive radii, avoiding the prescribed points and all segments missing their center. -/
theorem exists_openSegment_crossing_neighborhoods {ι : Type*} [Finite ι] (a b : ι → ℂ)
    {S : Set ℂ} (hS : S.Finite) (havoid : Disjoint (openSegmentCrossings a b) S)
    (hpair : ∀ i j, i ≠ j →
      (openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j)).Subsingleton) :
    let C := openSegmentCrossings a b
    C.Finite ∧ ∃ ρ : ℂ → ℝ,
      (∀ z ∈ C, 0 < ρ z) ∧ C.PairwiseDisjoint (fun z => Metric.closedBall z (ρ z)) ∧
      ∀ z ∈ C, Disjoint (Metric.closedBall z (ρ z)) S ∧
        ∀ i, z ∉ segment ℝ (a i) (b i) →
          Disjoint (Metric.closedBall z (ρ z)) (segment ℝ (a i) (b i)) := by
  classical
  let C := openSegmentCrossings a b
  have hC : C = ⋃ p : {p : ι × ι // p.1 ≠ p.2},
      openSegment ℝ (a p.val.1) (b p.val.1) ∩ openSegment ℝ (a p.val.2) (b p.val.2) :=
    Set.ext fun z => ⟨fun ⟨i, j, hij, hi, hj⟩ => Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hi, hj⟩,
      fun hz => let ⟨p, hi, hj⟩ := Set.mem_iUnion.mp hz; ⟨p.val.1, p.val.2, p.property, hi, hj⟩⟩
  have hfinite : C.Finite := hC ▸ Set.finite_iUnion fun p =>
    (hpair p.val.1 p.val.2 p.property).finite
  have : Finite S := hS.to_subtype
  choose η hη hseg using exists_ball_only_incident_segments (Sum.elim a (Subtype.val : S → ℂ))
    (Sum.elim b (Subtype.val : S → ℂ))
  obtain ⟨ρ, hpos, hdisj, hball⟩ := exists_pairwiseDisjoint_closedBall hfinite
    (Set.injOn_id C) (U := fun z => Metric.ball z (η z)) (fun z _ => Metric.ball_mem_nhds _ (hη z))
  refine ⟨hfinite, ρ, hpos, hdisj, fun z hz => ⟨Set.disjoint_left.mpr fun w hw hws => ?_,
    fun i hi => Set.disjoint_left.mpr fun w hw hs => hi (hseg z (.inl i) w (hball z hz hw) hs)⟩⟩
  have hzz := hseg z (.inr ⟨w, hws⟩) w (hball z hz hw) (left_mem_segment ℝ w w)
  simp only [Sum.elim_inr, segment_same, Set.mem_singleton_iff] at hzz
  exact Set.disjoint_left.mp havoid hz (hzz.symm ▸ hws)

end Cslib.Polygonal
