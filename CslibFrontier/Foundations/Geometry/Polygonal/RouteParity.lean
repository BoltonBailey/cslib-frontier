/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.FiniteLineAvoidance
public import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
public import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Connected.PathConnected
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.PuncturedPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Indexed endpoint and observation parity of polygonal routes

`Route.sum_segment_endpoint_incidence` keeps both ends and every internal bend occurrence.
`Route.rayParity_endpoints_add_eq_sum_intersections` applies the straight observation law
on every actual segment, with explicit reciprocal closed endpoint exclusions. Route ray
parity also adds under concatenation and is invariant under reversal, so a closed excursion
retains the loop's parity when the connector is retraced. A sufficiently small triangular
loop isolates any one ray-parity observation from a finite set. In an open path-connected
region a polygonal connector bases this excursion at any unmarked point. Concatenating
such excursions realizes a prescribed subset of odd observations.

A closed route has zero parity outside a convex region containing it. Local replacements
inside such a region preserve parity. The same principle gives a positive radius for
simultaneous perturbations of the interior listed points at any observation off the route.

All interior point occurrences in a finite family can be separated from one another
and from a fixed set of points, including the route endpoints. The perturbed bends
avoid lines through any two other points of the final configuration. Small moves
preserve ray parity at every observation off the original routes. If three distinct
supporting lines meet away from their endpoints, all their defining points are fixed.
-/

public section

namespace Cslib.Polygonal.Route

private theorem sum_adjacent_bool {n : ℕ} (f : Fin (n + 1) → Bool) :
    (∑ i : Fin n, (f i.castSucc + f i.succ)) = f 0 + f (Fin.last n) := by
  induction n with
  | zero => simp [BooleanRing.add_self]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last]
    simp only [Fin.succ_castSucc, ih (fun i => f i.castSucc), Fin.castSucc_zero]
    rw [add_assoc, ← add_assoc (f (Fin.last n).castSucc), BooleanRing.add_self, zero_add]

private theorem sum_segment_endpoints (p : Route) (observe : ℂ → Bool) :
    (∑ i : Fin p.segments, (observe (p.point i.castSucc) + observe (p.point i.succ))) =
      observe p.start + observe p.finish :=
  sum_adjacent_bool (fun i => observe (p.point i))

/-- The weighted endpoint incidence of all actual route segments is the incidence of
its two parameter ends. Internal bends cancel, including repeated geometric points. -/
theorem sum_segment_endpoint_incidence (p : Route) (weight : Bool) (u z : ℂ) :
    (∑ i : Fin p.segments,
      ((if u * p.point i.castSucc = z then weight else 0) +
        (if u * p.point i.succ = z then weight else 0))) =
      (if u * p.start = z then weight else 0) +
        (if u * p.finish = z then weight else 0) := by
  classical
  exact sum_segment_endpoints p (fun w => if u * w = z then weight else 0)

open Classical in
/-- Observation along an actual route counts indexed open segment-pair events. Its nodes
avoid the selected arrangement supports, and selected arrangement ends avoid its whole
support. Even incidence cancels endpoint-height jumps; remote equal heights are allowed.
No simplicity, no-triple or event enumeration is assumed. -/
theorem rayParity_endpoints_add_eq_sum_intersections {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (p : Route)
    (hheight : ∀ i, (a i).im ≠ (b i).im)
    (hpheight : ∀ j : Fin p.segments, (p.point j.castSucc).im ≠ (p.point j.succ).im)
    (hnodes : ∀ j : Fin (p.segments + 1), ∀ i, x i = true →
      p.point j ∉ segment ℝ (a i) (b i))
    (hends : ∀ i, x i = true → a i ∉ p.support ∧ b i ∉ p.support)
    (heven : ∀ z : ℂ, (∑ i, ((if a i = z then x i else 0) +
      (if b i = z then x i else 0))) = false) :
    rayParity a b x p.finish + rayParity a b x p.start =
      ∑ j : Fin p.segments, ∑ i, x i * decide
        ((openSegment ℝ (a i) (b i) ∩
          openSegment ℝ (p.point j.castSucc) (p.point j.succ)).Nonempty) := by
  classical
  have hpiece (j : Fin p.segments) :
      rayParity a b x (p.point j.succ) + rayParity a b x (p.point j.castSucc) =
        ∑ i, x i * decide ((openSegment ℝ (a i) (b i) ∩
          openSegment ℝ (p.point j.castSucc) (p.point j.succ)).Nonempty) := by
    apply rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero
      a b x _ _ hheight (hpheight j) (hnodes j.castSucc) (hnodes j.succ)
    · exact fun i hx hz => (hends i hx).1 (Set.mem_iUnion.mpr ⟨j, hz⟩)
    · exact fun i hx hz => (hends i hx).2 (Set.mem_iUnion.mpr ⟨j, hz⟩)
    · exact fun z _ => sum_rayParity_endpoint_jumps_eq_zero a b x heven z
  calc
    _ = ∑ j : Fin p.segments,
        (rayParity a b x (p.point j.castSucc) + rayParity a b x (p.point j.succ)) := by
      rw [sum_segment_endpoints, add_comm]
    _ = _ := Finset.sum_congr rfl fun j _ => (add_comm _ _).trans (hpiece j)

/-- Ray parity of the actual route segments after multiplication by a common complex
coordinate factor. Every occurrence contributes, including coincident or retraced pieces. -/
@[expose] noncomputable def rayParity (p : Route) (u z : ℂ) : Bool :=
  Cslib.Polygonal.rayParity (fun i : Fin p.segments => u * p.point i.castSucc)
    (fun i => u * p.point i.succ) (fun _ => true) (u * z)

/-- When the ends match, each piece of a concatenation contributes its original bit. -/
theorem rayParity_concat (p q : Route) (h : p.finish = q.start) (u z : ℂ) :
    (p.concat q).rayParity u z = p.rayParity u z + q.rayParity u z := by
  classical
  unfold Route.rayParity Cslib.Polygonal.rayParity
  exact sum_segments_concat p q h (fun a b =>
    if RayCrosses (u * a) (u * b) (u * z) then true else 0)

open Classical in
/-- The sole segment of a straight route contributes its crossing bit. -/
theorem rayParity_line (a b u z : ℂ) :
    (line a b).rayParity u z = decide (RayCrosses (u * a) (u * b) (u * z)) := by
  simp only [Route.rayParity, Cslib.Polygonal.rayParity]
  exact (Fin.sum_univ_one _).trans (by simp [line, Bool.zero_eq_false])

/-- Cutting a straight route into two at an interior point preserves the ray parity of
the concatenation, including at observations on the cut height. -/
theorem rayParity_line_split (a b u z : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    let m := AffineMap.lineMap a b t
    ((line a m).concat (line m b)).rayParity u z = (line a b).rayParity u z := by
  intro m
  have hm : u * m = AffineMap.lineMap (u * a) (u * b) t :=
    ((LinearMap.mulLeft ℂ u).restrictScalars ℝ).toAffineMap.apply_lineMap a b t
  rw [rayParity_concat _ _ rfl, rayParity_line, rayParity_line, rayParity_line, hm]
  exact decide_rayCrosses_split _ _ _ ht

/-- Reversing a route leaves its ray parity unchanged at every point. -/
theorem rayParity_reverse (p : Route) (u z : ℂ) :
    p.reverse.rayParity u z = p.rayParity u z := by
  classical
  unfold Route.rayParity Cslib.Polygonal.rayParity
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin p.segments)) _ _ fun i => ?_
  change (if RayCrosses (u * p.point i.castSucc.rev) (u * p.point i.succ.rev) (u * z) then _
    else _) = _
  rw [Fin.rev_castSucc, Fin.rev_succ, Fin.revPerm_apply, rayCrosses_reverse]

private theorem closed_excursion_return_join (p q : Route)
    (hjoin : p.finish = q.start) (hclosed : q.finish = q.start) :
    (p.concat q).finish = p.reverse.start :=
  (finish_concat hjoin).trans ((hclosed.trans hjoin.symm).trans (p.endpoint_reverse false).symm)

/-- Following a connector to a closed route and retracing the connector contributes
exactly the parity of the closed route. -/
theorem rayParity_closed_excursion (c p : Route) (hjoin : c.finish = p.start)
    (hclosed : p.finish = p.start) (u z : ℂ) :
    ((c.concat p).concat c.reverse).rayParity u z = p.rayParity u z := by
  rw [rayParity_concat (c.concat p) c.reverse (closed_excursion_return_join c p hjoin hclosed),
    rayParity_concat c p hjoin, rayParity_reverse, add_right_comm, BooleanRing.add_self, zero_add]

private theorem right_slice_iff {K : Set ℂ} (hK : Convex ℝ K) {z w : ℂ}
    (hz : z ∉ K) (hw : w ∈ K) (hh : w.im = z.im) :
    z.re < w.re ↔ ∃ y ∈ K, y.im = z.im ∧ z.re < y.re := by
  refine ⟨fun h => ⟨w, hw, hh, h⟩, ?_⟩
  rintro ⟨y, hy, hyim, hyre⟩
  by_contra! hzw
  have hx : z.re ∈ segment ℝ w.re y.re :=
    segment_eq_Icc (hzw.trans hyre.le) ▸ ⟨hzw, hyre.le⟩
  obtain ⟨t, ht, he⟩ := segment_eq_image_lineMap ℝ w.re y.re ▸ hx
  have heq : AffineMap.lineMap w y t = z := Complex.ext
    ((Complex.reLm.toAffineMap.apply_lineMap w y t).trans he)
    (by rw [lineMap_im, hh, hyim, sub_self, mul_zero, add_zero])
  exact hz (heq ▸ hK.segment_subset hw hy (lineMap_mem_segment ℝ w y ht))

private theorem decide_height_between (a b h : ℝ) :
    decide (h ∈ Set.Ico (min a b) (max a b)) =
      decide (a ≤ h) + decide (b ≤ h) := by
  simp only [Set.mem_Ico, min_le_iff, lt_iff_not_ge]
  by_cases ha : a ≤ h <;> by_cases hb : b ≤ h <;>
    simp [ha, hb, Bool.add_eq_xor]

/-- A closed route supported in a convex set has zero ray parity outside the set.
Horizontal segments and repeated nodes are allowed. -/
theorem rayParity_eq_false_of_support_subset_convex (p : Route) {K : Set ℂ}
    (hclosed : p.finish = p.start) (hK : Convex ℝ K) (hp : p.support ⊆ K)
    {z : ℂ} (hz : z ∉ K) {u : ℂ} : p.rayParity u z = false := by
  classical
  by_cases hu : u = 0
  · simp only [Route.rayParity, Cslib.Polygonal.rayParity, hu, zero_mul,
      not_rayCrosses_of_im_eq rfl, ite_false, Finset.sum_const_zero, ← Bool.zero_eq_false]
  let f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ u).restrictScalars ℝ
  let K' := f '' K
  let z' := u * z
  have hK' : Convex ℝ K' := hK.linear_image f
  have hz' : z' ∉ K' := fun ⟨w, hw, heq⟩ => hz (mul_left_cancel₀ hu heq ▸ hw)
  let right := decide (∃ y ∈ K', y.im = z'.im ∧ z'.re < y.re)
  let observe (w : ℂ) := right * decide ((u * w).im ≤ z'.im)
  have hpiece (i : Fin p.segments) :
      (if RayCrosses (u * p.point i.castSucc) (u * p.point i.succ) z' then (true : Bool) else 0) =
        observe (p.point i.castSucc) + observe (p.point i.succ) := by
    let a := u * p.point i.castSucc
    let b := u * p.point i.succ
    change (if RayCrosses a b z' then (true : Bool) else 0) =
      right * decide (a.im ≤ z'.im) + right * decide (b.im ≤ z'.im)
    rw [← mul_add, ← decide_height_between]
    by_cases hh : z'.im ∈ Set.Ico (min a.im b.im) (max a.im b.im)
    · have hseg : segment ℝ a b ⊆ K' :=
        (image_segment ℝ f.toAffineMap (p.point i.castSucc) (p.point i.succ)).symm ▸
          Set.image_mono fun w hw => hp (Set.mem_iUnion.mpr ⟨i, hw⟩)
      have hc : RayCrosses a b z' ↔ ∃ y ∈ K', y.im = z'.im ∧ z'.re < y.re :=
        (and_iff_right hh.1).trans ((and_iff_right hh.2).trans
          (right_slice_iff hK' hz' (hseg (horizontalIntercept_mem_segment hh)) rfl))
      simp only [right, Bool.decide_congr hc.symm]
      by_cases h : RayCrosses a b z' <;> simp [h, hh, Bool.mul_eq_and, Bool.zero_eq_false]
    · simp [hh, show ¬RayCrosses a b z' from fun h => hh ⟨h.1, h.2.1⟩, ← Bool.zero_eq_false]
  rw [Route.rayParity, Cslib.Polygonal.rayParity, Finset.sum_congr rfl fun i _ => hpiece i,
    sum_segment_endpoints, hclosed, BooleanRing.add_self]
  rfl

/-- Either of two routes inside a convex neighborhood may replace the other at their
common endpoints without changing the ray parity at an observation outside the neighborhood. -/
theorem rayParity_eq_of_support_subset_convex (p q : Route) {K : Set ℂ}
    (hs : p.start = q.start) (hf : p.finish = q.finish)
    (hK : Convex ℝ K) (hp : p.support ⊆ K) (hq : q.support ⊆ K)
    {z : ℂ} (hz : z ∉ K) {u : ℂ} : p.rayParity u z = q.rayParity u z := by
  have hjoin : p.finish = q.reverse.start := hf
  have h := (p.concat q.reverse).rayParity_eq_false_of_support_subset_convex (u := u)
    (by rw [finish_concat hjoin, start_concat hjoin]; exact (q.endpoint_reverse true).trans hs.symm)
    hK (by rw [support_concat _ _ hjoin, support_reverse]; exact Set.union_subset hp hq) hz
  rw [rayParity_concat _ _ hjoin, rayParity_reverse, ← Bool.zero_eq_false] at h
  exact (BooleanRing.add_eq_zero' _ _).mp h

private theorem rayParity_sum_lines (p : Route) (u z : ℂ) :
    p.rayParity u z =
      ∑ i : Fin p.segments, (line (p.point i.castSucc) (p.point i.succ)).rayParity u z := by
  simp only [rayParity_line]
  simp [Route.rayParity, Cslib.Polygonal.rayParity, Bool.zero_eq_false]

open Pointwise in
private theorem exists_pos_rayParity_eq_of_fixed_incident_segments (p : Route) (z : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (p.segments + 1) → ℂ,
      q 0 = p.start → q (Fin.last p.segments) = p.finish →
      (∀ i, dist (q i) (p.point i) < ε) →
      (∀ i : Fin p.segments, z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ) →
        q i.castSucc = p.point i.castSucc ∧ q i.succ = p.point i.succ) →
      (∀ i : Fin p.segments,
        z ∈ segment ℝ (q i.castSucc) (q i.succ) ↔
          z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ)) ∧
        ∀ u : ℂ, (⟨p.bends, q⟩ : Route).rayParity u z = p.rayParity u z := by
  classical
  obtain ⟨ε, hε, hball⟩ := exists_ball_only_incident_segments
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ) z
  refine ⟨ε, hε, fun q hs hf hdist hfixed => ?_⟩
  let r : Route := ⟨p.bends, q⟩
  let link (u : ℂ) (i : Fin (p.segments + 1)) := (line (p.point i) (q i)).rayParity u z
  have hpieces (i : Fin p.segments) :
      (z ∈ segment ℝ (q i.castSucc) (q i.succ) ↔
        z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ)) ∧
      ∀ u : ℂ, (line (p.point i.castSucc) (p.point i.succ)).rayParity u z =
        (line (q i.castSucc) (q i.succ)).rayParity u z + (link u i.castSucc + link u i.succ) := by
    by_cases hi : z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ)
    · obtain ⟨hc, hd⟩ := hfixed i hi
      exact ⟨by rw [hc, hd], fun u => by
        simp [link, hc, hd, rayParity_line, not_rayCrosses_of_im_eq rfl, ← Bool.zero_eq_false]⟩
    let a := p.point i.castSucc
    let b := p.point i.succ
    let c := q i.castSucc
    let d := q i.succ
    let K := segment ℝ a b + Metric.ball (0 : ℂ) ε
    have hK : Convex ℝ K := (convex_segment _ _).add (convex_ball _ _)
    have hzK : z ∉ K := fun ⟨x, hx, w, hw, heq⟩ =>
      hi (hball i x (by simpa [← heq, dist_eq_norm, norm_sub_rev] using hw) hx)
    have hmemK {x y : ℂ} (hx : x ∈ segment ℝ a b) (hy : dist y x < ε) : y ∈ K :=
      ⟨x, hx, y - x, by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy,
        add_sub_cancel x y⟩
    have ha := hmemK (y := a) (left_mem_segment ℝ a b) (by simpa only [dist_self] using hε)
    have hb := hmemK (y := b) (right_mem_segment ℝ a b) (by simpa only [dist_self] using hε)
    have hc := hmemK (left_mem_segment ℝ a b) (hdist i.castSucc)
    have hd := hmemK (right_mem_segment ℝ a b) (hdist i.succ)
    have hline {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) : (line x y).support ⊆ K :=
      support_line x y ▸ hK.segment_subset hx hy
    let s := (line a c).concat (line c d)
    have hjoin : s.finish = (line d b).start := finish_concat rfl
    refine ⟨iff_of_false (fun hz => hzK (hK.segment_subset hc hd hz)) hi, fun u => ?_⟩
    have h := rayParity_eq_of_support_subset_convex (line a b) (s.concat (line d b))
      (u := u) ((start_concat hjoin).trans (start_concat rfl)).symm (finish_concat hjoin).symm hK
      (hline ha hb) (by
        rw [support_concat _ _ hjoin, support_concat (line a c) (line c d) rfl]
        exact Set.union_subset (Set.union_subset (hline ha hc) (hline hc hd)) (hline hd hb)) hzK
    rw [rayParity_concat _ _ hjoin, rayParity_concat (line a c) (line c d) rfl,
      ← reverse_line b d, rayParity_reverse] at h
    exact h.trans (by dsimp only [link, a, b, c, d]; ac_rfl)
  refine ⟨fun i => (hpieces i).1, fun u => ?_⟩
  have hlinks : (∑ i : Fin p.segments, (link u i.castSucc + link u i.succ)) = 0 := by
    rw [sum_adjacent_bool]
    change (line p.start (q 0)).rayParity u z +
      (line p.finish (q (Fin.last p.segments))).rayParity u z = 0
    simp [hs, hf, rayParity_line, not_rayCrosses_of_im_eq rfl, ← Bool.zero_eq_false]
  rw [rayParity_sum_lines p u z, Finset.sum_congr rfl (fun i _ => (hpieces i).2 u),
    Finset.sum_add_distrib, hlinks, add_zero, ← rayParity_sum_lines r u z]

/-- If the route endpoints and all segments incident to an observation stay fixed, a single
positive radius preserves each segment's incidence with that observation and the route's ray
parity in every direction. A single radius works for all observations in the given finite set. -/
theorem exists_pos_rayParity_eq_of_fixed_observation_segments (p : Route) (points : Finset ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (p.segments + 1) → ℂ,
      q 0 = p.start → q (Fin.last p.segments) = p.finish →
      (∀ i, dist (q i) (p.point i) < ε) →
      (∀ i : Fin p.segments, (∃ z ∈ points, z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ)) →
        q i.castSucc = p.point i.castSucc ∧ q i.succ = p.point i.succ) →
      ∀ z ∈ points,
        (∀ i : Fin p.segments,
          z ∈ segment ℝ (q i.castSucc) (q i.succ) ↔
            z ∈ segment ℝ (p.point i.castSucc) (p.point i.succ)) ∧
        ∀ u : ℂ, (⟨p.bends, q⟩ : Route).rayParity u z = p.rayParity u z := by
  classical
  induction points using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, fun _ _ _ _ _ _ hz => (Finset.notMem_empty _ hz).elim⟩
  | @insert z points hz ih =>
    obtain ⟨r, hr, hlocal⟩ := exists_pos_rayParity_eq_of_fixed_incident_segments p z
    obtain ⟨s, hs, hrest⟩ := ih
    refine ⟨min r s, lt_min hr hs, fun q hfirst hlast hdist hfixed w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hlocal q hfirst hlast (fun i => (hdist i).trans_le (min_le_left _ _))
        (fun i hi => hfixed i ⟨w, Finset.mem_insert_self _ _, hi⟩)
    · exact hrest q hfirst hlast (fun i => (hdist i).trans_le (min_le_right _ _))
        (fun i ⟨v, hv, hi⟩ => hfixed i ⟨v, Finset.mem_insert_of_mem hv, hi⟩) w hw

/-- An observation off a route's support admits one radius for simultaneous small changes
to all its listed points. If the endpoints stay fixed, the new support avoids the observation
and preserves ray parity there in every direction, even at an old bend height. -/
theorem exists_pos_rayParity_eq_of_point_dist_lt (p : Route) {z : ℂ} (hz : z ∉ p.support) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (p.segments + 1) → ℂ,
      q 0 = p.start → q (Fin.last p.segments) = p.finish →
      (∀ i, dist (q i) (p.point i) < ε) →
      z ∉ (⟨p.bends, q⟩ : Route).support ∧
        ∀ u : ℂ, (⟨p.bends, q⟩ : Route).rayParity u z = p.rayParity u z := by
  obtain ⟨ε, hε, h⟩ := exists_pos_rayParity_eq_of_fixed_incident_segments p z
  refine ⟨ε, hε, fun q hs hf hdist => ?_⟩
  obtain ⟨hseg, hpar⟩ := h q hs hf hdist
    (fun i hi => (hz (Set.mem_iUnion.mpr ⟨i, hi⟩)).elim)
  exact ⟨by simpa only [Route.support, Set.mem_iUnion, hseg] using hz, hpar⟩

/-- One positive perturbation radius works simultaneously at all finitely many
observations disjoint from the original route and for every ray direction. -/
theorem exists_pos_rayParity_eq_of_point_dist_lt_finset (p : Route) (points : Finset ℂ)
    (havoid : ∀ z ∈ points, z ∉ p.support) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (p.segments + 1) → ℂ,
      q 0 = p.start → q (Fin.last p.segments) = p.finish →
      (∀ i, dist (q i) (p.point i) < ε) → ∀ z ∈ points,
        z ∉ (⟨p.bends, q⟩ : Route).support ∧
        ∀ u : ℂ, (⟨p.bends, q⟩ : Route).rayParity u z = p.rayParity u z := by
  obtain ⟨ε, hε, h⟩ := p.exists_pos_rayParity_eq_of_fixed_observation_segments points
  refine ⟨ε, hε, fun q hs hf hdist z hz => ?_⟩
  obtain ⟨hseg, hpar⟩ := h q hs hf hdist
    (fun i ⟨w, hw, hi⟩ => (havoid w hw (Set.mem_iUnion.mpr ⟨i, hi⟩)).elim) z hz
  exact ⟨by simpa only [Route.support, Set.mem_iUnion, hseg] using havoid z hz, hpar⟩

private noncomputable def parityTriangle (c : ℂ) (r : ℝ) : Route where
  bends := 2
  point i :=
    if i.val = 1 then ⟨c.re + r, c.im⟩
    else if i.val = 2 then ⟨c.re - r, c.im + r⟩
    else ⟨c.re - r, c.im - r⟩

private theorem parityTriangle_point (c : ℂ) (r : ℝ) (i : Fin 4) :
    (parityTriangle c r).point i =
      if i.val = 1 then ⟨c.re + r, c.im⟩
      else if i.val = 2 then ⟨c.re - r, c.im + r⟩
      else ⟨c.re - r, c.im - r⟩ := rfl

open Classical in
private theorem parityTriangle_bits (c z : ℂ) {r : ℝ} (hr : 0 < r) :
    (parityTriangle c r).rayParity 1 z =
      (if c.im - r ≤ z.im ∧ z.im < c.im ∧
        z.re < c.re + r + 2 * (z.im - c.im) then true else 0) +
      (if c.im ≤ z.im ∧ z.im < c.im + r ∧
        z.re < c.re + r - 2 * (z.im - c.im) then true else 0) +
      (if c.im - r ≤ z.im ∧ z.im < c.im + r ∧ z.re < c.re - r then true else 0) := by
  let a : ℂ := ⟨c.re - r, c.im - r⟩
  let b : ℂ := ⟨c.re + r, c.im⟩
  let d : ℂ := ⟨c.re - r, c.im + r⟩
  have h12 := And.intro (sub_le_self c.im hr.le) (le_add_of_nonneg_right (a := c.im) hr.le)
  have hab : horizontalIntercept a b z.im = c.re + r + 2 * (z.im - c.im) := by
    simp only [horizontalIntercept, a, b, sub_sub_cancel]
    field_simp [hr.ne']
    ring
  have hbd : horizontalIntercept b d z.im = c.re + r - 2 * (z.im - c.im) := by
    simp only [horizontalIntercept, b, d, add_sub_cancel_left]
    field_simp [hr.ne']
    ring
  rw [show (parityTriangle c r).rayParity 1 z = _ from Fin.sum_univ_three _]
  simp only [one_mul]
  change (if RayCrosses a b z then true else 0) + (if RayCrosses b d z then true else 0) +
    (if RayCrosses d a z then true else 0) = _
  rw [RayCrosses, RayCrosses, RayCrosses, hab, hbd]
  simp only [horizontalIntercept, a, b, d, sub_self, mul_zero, add_zero, min_eq_left h12.1,
    max_eq_right h12.1, min_eq_left h12.2, max_eq_right h12.2,
    min_eq_right (h12.1.trans h12.2), max_eq_left (h12.1.trans h12.2)]

private theorem parityTriangle_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (parityTriangle c r).rayParity 1 c = true := by
  rw [parityTriangle_bits c c hr]
  simp only [Bool.zero_eq_false, Bool.add_eq_xor]
  split_ifs <;> first | decide | grind

private theorem parityTriangle_outside {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hout : r < max |z.re - c.re| |z.im - c.im|) :
    (parityTriangle c r).rayParity 1 z = false := by
  rw [parityTriangle_bits c z hr]
  rcases lt_max_iff.mp hout with h | h <;> rcases lt_abs.mp h with h | h <;>
    split_ifs <;> first | rfl | grind

private theorem parityTriangle_support (c : ℂ) {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z ∈ (parityTriangle c r).support) :
    z ≠ c ∧ max |z.re - c.re| |z.im - c.im| ≤ r := by
  obtain ⟨i, t, ht, rfl⟩ := ((parityTriangle c r).mem_support_iff z).mp hz
  have h₀ : 0 ≤ t * r := mul_nonneg ht.1 hr.le
  have h₁ : t * r ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hr.le
  have hre (a b : ℂ) : (AffineMap.lineMap a b t).re = t * (b.re - a.re) + a.re :=
    (Complex.reLm.toAffineMap.apply_lineMap a b t).trans (AffineMap.lineMap_apply_ring' _ _ _)
  have him (a b : ℂ) : (AffineMap.lineMap a b t).im = t * (b.im - a.im) + a.im :=
    (Complex.imLm.toAffineMap.apply_lineMap a b t).trans (AffineMap.lineMap_apply_ring' _ _ _)
  change Fin 3 at i
  fin_cases i
  all_goals
    refine ⟨fun heq => ?_, max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)⟩
    · rw [Complex.ext_iff] at heq
      norm_num [Route.eval, hre, him, parityTriangle_point] at heq
      grind
    all_goals norm_num [Route.eval, hre, him, parityTriangle_point]
    all_goals nlinarith

/-- An arbitrarily small three-segment closed route can toggle horizontal ray parity
at exactly one point of a finite set. Its support avoids the center and every observation
point, and all three segments are nonhorizontal. -/
theorem exists_rayParity_isolating_loop (points : Finset ℂ) (c : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Route, p.segments = 3 ∧ p.finish = p.start ∧
      (∀ i : Fin p.segments, (p.point i.castSucc).im ≠ (p.point i.succ).im) ∧
      c ∉ p.support ∧ (∀ z ∈ points, z ∉ p.support) ∧
      (∀ z ∈ p.support, max |z.re - c.re| |z.im - c.im| < ε) ∧
      p.rayParity 1 c = true ∧ ∀ z ∈ points, z ≠ c → p.rayParity 1 z = false := by
  classical
  let d (z : ℂ) : ℝ := max |z.re - c.re| |z.im - c.im|
  obtain ⟨r, hr0, hrup⟩ := Finset.exists_between' ({0} : Finset ℝ)
    (insert ε ((points.erase c).image d)) fun x hx y hy => by
      rw [Finset.mem_singleton.mp hx]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hε
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        by_contra! h
        simp only [d, max_le_iff, abs_nonpos_iff, sub_eq_zero] at h
        exact (Finset.mem_erase.mp hz).1 (Complex.ext h.1 h.2)
  have hr : 0 < r := hr0 0 (Finset.mem_singleton_self 0)
  have hpoints (z : ℂ) (hz : z ∈ points) (hzc : z ≠ c) : r < d z :=
    hrup _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_erase.mpr ⟨hzc, hz⟩)))
  refine ⟨parityTriangle c r, rfl, rfl, ?_, fun h => (parityTriangle_support c hr h).1 rfl,
    fun z hz hs => (parityTriangle_support c hr hs).2.not_gt
      (hpoints z hz (parityTriangle_support c hr hs).1),
    fun z hz => (parityTriangle_support c hr hz).2.trans_lt (hrup _ (Finset.mem_insert_self _ _)),
    parityTriangle_center c hr, fun z hz hne => parityTriangle_outside hr (hpoints z hz hne)⟩
  intro i
  change Fin 3 at i
  fin_cases i <;> intro heq <;> norm_num [parityTriangle_point] at heq <;> linarith

/-- In an open path-connected region, start at an unmarked point and make a closed
polygonal excursion around one chosen point of the region. The route stays in the region,
avoids the finite observation set and the chosen point, and has odd ray parity exactly at
the chosen point among these observations. Connector segments may be retraced. -/
theorem exists_rayParity_isolating_excursion {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPathConnected U) (points : Finset ℂ) {a c : ℂ} (ha : a ∈ U)
    (hc : c ∈ U) (haPoints : a ∉ points) (hac : a ≠ c) :
    ∃ p : Route, p.start = a ∧ p.finish = a ∧
      p.support ⊆ U \ (↑(insert c points) : Set ℂ) ∧
      p.rayParity 1 c = true ∧ ∀ z ∈ points, z ≠ c → p.rayParity 1 z = false := by
  classical
  let V := U \ (↑(insert c points) : Set ℂ)
  have hfinite : ((↑(insert c points) : Set ℂ)).Finite := Finset.finite_toSet _
  have hV : IsOpen V := hU.sdiff hfinite.isClosed
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hVconn : IsPathConnected V :=
    isPathConnected_sdiff_finite_of_isOpen hrank hU hconn hfinite
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨q, -, hclosed, -, hcenter, hpoints, hbound, hodd, heven⟩ :=
    exists_rayParity_isolating_loop points c (half_pos hε)
  have hq : q.support ⊆ V := fun z hz => by
    obtain ⟨hx, hy⟩ := max_lt_iff.mp (hbound z hz)
    have hnorm : dist z c ≤ |z.re - c.re| + |z.im - c.im| := by
      simpa only [dist_eq_norm, Complex.sub_re, Complex.sub_im] using
        Complex.norm_le_abs_re_add_abs_im (z - c)
    exact ⟨hball (Metric.mem_ball.mpr (by linarith)), fun hz' =>
      (Finset.mem_insert.mp hz').elim (fun h => hcenter (h ▸ hz)) fun h => hpoints z h hz⟩
  obtain ⟨p, hstart, hjoin, hp⟩ := exists_support_subset_of_joinedIn hV <|
    hVconn.joinedIn _ ⟨ha, by simpa [Finset.mem_insert, not_or] using ⟨hac, haPoints⟩⟩ _
      (hq (q.point_mem_support 0))
  have hreturn := closed_excursion_return_join p q hjoin hclosed
  refine ⟨(p.concat q).concat p.reverse, (start_concat hreturn).trans
    ((start_concat hjoin).trans hstart), (finish_concat hreturn).trans
    ((p.endpoint_reverse true).trans hstart), ?_,
    (rayParity_closed_excursion p q hjoin hclosed _ _).trans hodd,
    fun z hz hne => (rayParity_closed_excursion p q hjoin hclosed _ _).trans (heven z hz hne)⟩
  rw [support_concat _ _ hreturn, support_concat _ _ hjoin, support_reverse]
  exact Set.union_subset (Set.union_subset hp hq) hp

/-- Realize a prescribed subset of odd ray-parity observations by one closed polygonal
route based at an unmarked point. The whole route remains in the open region and avoids
every observation. The route may retrace segments. -/
theorem exists_rayParity_excursion_of_subset {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPathConnected U) (points odd : Finset ℂ) (hodd : odd ⊆ points)
    (hUodd : ∀ c ∈ odd, c ∈ U) {a : ℂ} (ha : a ∈ U) (haPoints : a ∉ points) :
    ∃ p : Route, p.start = a ∧ p.finish = a ∧ p.support ⊆ U \ (↑points : Set ℂ) ∧
      ∀ z ∈ points, p.rayParity 1 z = decide (z ∈ odd) := by
  classical
  induction odd using Finset.induction_on with
  | empty =>
      exact ⟨line a a, start_line _ _, finish_line _ _, by simp [support_line, ha, haPoints],
        fun z _ => by simp [rayParity_line, not_rayCrosses_of_im_eq rfl]⟩
  | @insert c odd hc ih =>
      have hcP : c ∈ points := hodd (Finset.mem_insert_self _ _)
      obtain ⟨p, hps, hpf, hp, hpar⟩ := ih (fun _ hz => hodd (Finset.mem_insert_of_mem hz))
        fun z hz => hUodd z (Finset.mem_insert_of_mem hz)
      obtain ⟨q, hqs, hqf, hq, hqc, hqRest⟩ := exists_rayParity_isolating_excursion hU hconn
        points ha (hUodd c (Finset.mem_insert_self _ _)) haPoints (fun h => haPoints (h.symm ▸ hcP))
      have hjoin : p.finish = q.start := hpf.trans hqs.symm
      refine ⟨p.concat q, (start_concat hjoin).trans hps, (finish_concat hjoin).trans hqf,
        support_concat p q hjoin ▸ Set.union_subset hp (Finset.insert_eq_of_mem hcP ▸ hq),
        fun z hz => by
          rw [rayParity_concat p q hjoin, hpar z hz]
          by_cases heq : z = c
          · subst z
            simp [hc, hqc, Bool.add_eq_xor]
          · simp [Finset.mem_insert, heq, hqRest z hz heq, Bool.add_eq_xor]⟩

/-- Insert a closed excursion at a join to add the prescribed ray-parity bits in a
nonzero complex coordinate factor. The new support stays in the union of the original
support and the punctured region. Both outer endpoints and germs are preserved, and
the route retains at least as many segments as the two routes at the join. -/
theorem exists_concat_add_rayParity {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPathConnected U) (points odd : Finset ℂ) (hodd : odd ⊆ points)
    (hUodd : ∀ z ∈ odd, z ∈ U) (p q : Route) (hjoin : p.finish = q.start)
    (ha : p.finish ∈ U) (haPoints : p.finish ∉ points) {u : ℂ} (hu : u ≠ 0) :
    ∃ r : Route, (∀ b, r.endpoint b = (p.concat q).endpoint b) ∧
      (∀ b, r.germ b = (p.concat q).germ b) ∧
      (p.concat q).support ⊆ r.support ∧
      r.support ⊆ (p.concat q).support ∪ (U \ (↑points : Set ℂ)) ∧
      (∀ z ∈ points, r.rayParity u z = (p.concat q).rayParity u z + decide (z ∈ odd)) ∧
      p.segments + q.segments ≤ r.segments := by
  classical
  let f := Homeomorph.mulLeft₀ u hu
  let emb := f.toEquiv.toEmbedding
  obtain ⟨l, hls, hlf, hl, hpar⟩ := exists_rayParity_excursion_of_subset (f.isOpenMap _ hU)
    (hconn.image f.continuous) (points.map emb) (odd.map emb) (Finset.map_subset_map.mpr hodd)
    (Finset.forall_mem_map.mpr fun w hw => ⟨w, hUodd w hw, rfl⟩) (Set.mem_image_of_mem f ha)
    (fun h => haPoints ((Finset.mem_map' emb).mp h))
  let e := mulComplex u⁻¹ l
  have hend (b : Bool) (hb : l.endpoint b = f p.finish) : e.endpoint b = p.finish := by
    rw [endpoint_mulComplex, hb]
    exact inv_mul_cancel_left₀ hu p.finish
  have hsupport : e.support ⊆ U \ (↑points : Set ℂ) := by
    rw [support_mulComplex]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨⟨v, hv, rfl⟩, hn⟩ := hl hw
    exact ⟨by simpa [f, inv_mul_cancel_left₀ hu] using hv,
      fun h => hn (Finset.mem_map_of_mem emb (by simpa [f, inv_mul_cancel_left₀ hu] using h))⟩
  have hparity (z : ℂ) (hz : z ∈ points) : e.rayParity u z = decide (z ∈ odd) :=
    (show e.rayParity u z = l.rayParity 1 (f z) by
      simp only [Route.rayParity, Cslib.Polygonal.rayParity, e, mulComplex,
        mul_inv_cancel_left₀ hu, one_mul, f]
      rfl).trans ((hpar (f z) (Finset.mem_map_of_mem emb hz)).trans
        (Bool.decide_congr (Finset.mem_map' emb)))
  have he : p.finish = e.start := (hend false hls).symm
  have hq : (p.concat e).finish = q.start := (finish_concat he).trans ((hend true hlf).trans hjoin)
  have hsup : ((p.concat e).concat q).support = (p.support ∪ e.support) ∪ q.support := by
    rw [support_concat _ _ hq, support_concat p e he]
  refine ⟨(p.concat e).concat q,
    fun b => by cases b <;> simp [endpoint_concat _ _ hq, endpoint_concat p q hjoin,
      endpoint_concat p e he],
    fun b => by cases b <;> simp [germ_concat _ _ hq, germ_concat p q hjoin, germ_concat p e he],
    hsup ▸ support_concat p q hjoin ▸ fun _ => Or.imp Or.inl id,
    hsup ▸ support_concat p q hjoin ▸ fun _ h =>
      h.elim (fun h' => h'.elim (.inl ∘ .inl) fun x => .inr (hsupport x)) (.inl ∘ .inr),
    fun z hz => by
      rw [rayParity_concat _ _ hq, rayParity_concat p e he, rayParity_concat p q hjoin,
        hparity z hz]
      ac_rfl,
    by rw [segments_concat, segments_concat]
       omega⟩

/-- Insert a prescribed parity excursion at an interior point of a straight route.
The excursion avoids the marked points, and each outer germ remains a positive
multiple of its original value. -/
theorem exists_line_add_rayParity {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPathConnected U) (points odd : Finset ℂ) (hodd : odd ⊆ points)
    (hUodd : ∀ z ∈ odd, z ∈ U) (a b : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hm : AffineMap.lineMap a b t ∈ U \ (↑points : Set ℂ)) {u : ℂ} (hu : u ≠ 0) :
    ∃ r : Route, (∀ s, r.endpoint s = (line a b).endpoint s) ∧
      (∀ s, r.germ s = (if s then 1 - t else t) • (line a b).germ s) ∧
      segment ℝ a b ⊆ r.support ∧
      r.support ⊆ segment ℝ a b ∪ (U \ (↑points : Set ℂ)) ∧
      ∀ z ∈ points, r.rayParity u z = (line a b).rayParity u z + decide (z ∈ odd) := by
  let m := AffineMap.lineMap a b t
  obtain ⟨r, he, hg, hcontains, hsupport, hpar, -⟩ := exists_concat_add_rayParity hU hconn points
    odd hodd hUodd (line a m) (line m b) rfl hm.1 hm.2 hu
  have hseg : ((line a m).concat (line m b)).support = segment ℝ a b := by
    let L := AffineMap.lineMap (k := ℝ) a b
    have himg {x y : ℝ} (h : x ≤ y) : segment ℝ (L x) (L y) = L '' Set.Icc x y := by
      rw [← segment_eq_Icc h, image_segment ℝ L]
    rw [support_concat _ _ rfl, support_line, support_line,
      show segment ℝ a m = L '' Set.Icc 0 t by simpa [L, m] using himg ht.1.le,
      show segment ℝ m b = L '' Set.Icc t 1 by simpa [L, m] using himg ht.2.le,
      ← Set.image_union, Set.Icc_union_Icc_eq_Icc ht.1.le ht.2.le, segment_eq_image_lineMap]
  refine ⟨r, fun s => (he s).trans (by
      rw [endpoint_concat _ _ rfl]
      cases s <;> rfl), fun s => by
      rw [hg, germ_concat _ _ rfl]
      cases s
      exacts [AffineMap.lineMap_vsub_left a b t, AffineMap.lineMap_vsub_right a b t],
    hseg ▸ hcontains, hseg ▸ hsupport,
    fun z hz => by rw [hpar z hz, rayParity_line_split a b u z ht]⟩

end Cslib.Polygonal.Route

/-! ### Simultaneous perturbation of route bends -/

namespace Cslib.Polygonal.Route

/-- Keep the two endpoints, replacing only the interior listed points. -/
@[expose] def replaceBends (p : Route) (bend : Fin p.bends → ℂ) : Route where
  bends := p.bends
  point := Fin.lastCases p.finish (Fin.cases p.start bend)

@[simp] theorem start_replaceBends (p : Route) (bend : Fin p.bends → ℂ) :
    (p.replaceBends bend).start = p.start := by
  change (Fin.lastCases p.finish (Fin.cases p.start bend) (0 : Fin (p.bends + 1)).castSucc : ℂ) = _
  rw [Fin.lastCases_castSucc, Fin.cases_zero]

@[simp] theorem finish_replaceBends (p : Route) (bend : Fin p.bends → ℂ) :
    (p.replaceBends bend).finish = p.finish := by
  simp only [finish, replaceBends, Fin.lastCases_last]

@[simp] theorem point_replaceBends (p : Route) (bend : Fin p.bends → ℂ) (j : Fin p.bends) :
    (p.replaceBends bend).point j.castSucc.succ = bend j := by
  rw [← Fin.castSucc_succ]
  change (Fin.lastCases p.finish (Fin.cases p.start bend) j.succ.castSucc : ℂ) = _
  rw [Fin.lastCases_castSucc, Fin.cases_succ]

/-- Move all indexed bends by less than `η`, retaining the endpoints and the ray
parity in every direction at the observations. Each moved point is distinct from all
protected points, endpoints, and other moved points. The new bends avoid collinear triples
and exclude triple line contacts away from endpoints on every line they determine.
Each new bend has a distinct imaginary coordinate from every other point in this pool. -/
theorem exists_replaceBends_avoiding_spans {ι : Type*} [Finite ι]
    (p : ι → Route) (protectedPoints observations : Finset ℂ)
    (havoid : ∀ i z, z ∈ observations → z ∉ (p i).support)
    {η : ℝ} (hη : 0 < η) :
    let fixed := (↑protectedPoints : Set ℂ) ∪ Set.range (fun i => (p i).start) ∪
      Set.range (fun i => (p i).finish)
    ∃ bend : (i : ι) → Fin (p i).bends → ℂ,
      let placed := fun d : (i : ι) × Fin (p i).bends => bend d.1 d.2
      (∀ i j, dist (bend i j) ((p i).point j.succ.castSucc) < η) ∧
      (∀ i z, z ∈ observations → z ∉ ((p i).replaceBends (bend i)).support ∧
        ∀ u : ℂ, ((p i).replaceBends (bend i)).rayParity u z = (p i).rayParity u z) ∧
      Function.Injective placed ∧ (∀ d, placed d ∉ fixed) ∧
      (∀ d a b, a ∈ fixed ∪ Set.range placed → b ∈ fixed ∪ Set.range placed →
        a ≠ b → placed d ≠ a → placed d ≠ b → placed d ∉ affineSpan ℝ ({a, b} : Set ℂ)) ∧
      Cslib.NoTripleLineContact (fixed ∪ Set.range placed) (Set.range placed) ∧
      (∀ d z, z ∈ fixed ∪ Set.range placed → placed d ≠ z → (placed d).im ≠ z.im) := by
  classical
  let _ := Fintype.ofFinite ι
  let fixed := protectedPoints ∪ Finset.univ.image (fun i => (p i).start) ∪
    Finset.univ.image (fun i => (p i).finish)
  have hfixed : (↑fixed : Set ℂ) = (↑protectedPoints : Set ℂ) ∪
      Set.range (fun i => (p i).start) ∪ Set.range (fun i => (p i).finish) := by
    simp only [fixed, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  choose tolerance hpositive hstable using fun i =>
    (p i).exists_pos_rayParity_eq_of_point_dist_lt_finset observations (havoid i)
  obtain ⟨δ, hδ, hsmall⟩ := Finset.exists_between' ({0} : Finset ℝ)
    (insert η (Finset.univ.image tolerance)) fun x hx y hy =>
      (Finset.mem_singleton.mp hx).symm ▸ (Finset.mem_insert.mp hy).elim (· ▸ hη) fun hy =>
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
        hi ▸ hpositive i
  obtain ⟨q, hnear, hinj, havoidFixed, hspans, htriple, hheight⟩ :=
    Cslib.exists_injective_perturbation_avoiding_spans_and_crossings
      (fun d : (i : ι) × Fin (p i).bends => (p d.1).point d.2.succ.castSucc) fixed
      (hδ _ (Finset.mem_singleton_self _))
  refine ⟨fun i j => q ⟨i, j⟩,
    fun i j => (hnear ⟨i, j⟩).trans (hsmall _ (Finset.mem_insert_self _ _)),
    fun i z hz => hstable i _ (start_replaceBends _ _) (finish_replaceBends _ _) (Fin.lastCases
      (by
        change dist ((p i).replaceBends _).finish (p i).finish < tolerance i
        simpa [finish_replaceBends] using hpositive i)
      (Fin.cases (by
          change dist ((p i).replaceBends _).start (p i).start < tolerance i
          simpa [start_replaceBends] using hpositive i)
        fun l => by
          simpa only [Fin.castSucc_succ, point_replaceBends] using (hnear ⟨i, l⟩).trans
            (hsmall _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
      z hz,
    by simpa only [Sigma.eta] using hinj, fun d => hfixed ▸ havoidFixed ⟨d.1, d.2⟩,
    fun d a b ha hb => hspans d a b (hfixed ▸ ha) (hfixed ▸ hb),
    hfixed ▸ by simpa only [Sigma.eta] using htriple,
    fun d z hz hne => hheight ⟨d.1, d.2⟩ z (hfixed.symm ▸ hz) hne⟩

/-- An endpoint avoiding lines through every two other points in the pool forces
different endpoint pairs to have different supporting lines. -/
private theorem affineSpan_pair_ne_of_avoids_spans {pool : Set ℂ} {a b c d : ℂ}
    (hb : b ∈ pool) (hc : c ∈ pool) (hd : d ∈ pool)
    (hab : a ≠ b) (hcd : c ≠ d) (hpairs : ({a, b} : Set ℂ) ≠ {c, d})
    (havoid : ∀ x ∈ pool, ∀ y ∈ pool, x ≠ y → a ≠ x → a ≠ y →
      a ∉ affineSpan ℝ ({x, y} : Set ℂ)) :
    affineSpan ℝ ({a, b} : Set ℂ) ≠ affineSpan ℝ ({c, d} : Set ℂ) := by
  intro he
  have hcommon (x : ℂ) (hx : x ∈ pool) (hax : a ≠ x) (hbx : b ≠ x)
      (hline : x ∈ affineSpan ℝ ({a, b} : Set ℂ)) : False := by
    apply havoid b hb x hx hbx hab hax
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b) hline hbx]
    exact left_mem_affineSpan_pair ℝ a b
  by_cases hac : a = c
  · have hbd : b ≠ d := fun h => hpairs (by rw [hac, h])
    exact hcommon d hd (hac.trans_ne hcd) hbd (he.symm ▸ right_mem_affineSpan_pair ℝ c d)
  by_cases had : a = d
  · have hbc : b ≠ c := fun h => hpairs (by rw [had, h, Set.pair_comm])
    exact hcommon c hc hac hbc (he.symm ▸ left_mem_affineSpan_pair ℝ c d)
  · exact havoid c hc d hd hcd hac had (he ▸ left_mem_affineSpan_pair ℝ a b)

/-- A family with distinct ports and general-position bends has distinct listed
points along each route and distinct segment supporting lines. These lines differ
from those through two distinct fixed points. Each segment uses a moved point. -/
theorem family_affineSpan_separation {ι : Type*} (p : ι → Route) (protectedPoints : Set ℂ)
    (hbends : ∀ e, 0 < (p e).bends)
    (hends : Function.Injective (fun d : ι × Bool => (p d.1).endpoint d.2)) :
    let placed := fun d : (e : ι) × Fin (p e).bends => (p d.1).point d.2.castSucc.succ
    let fixed := protectedPoints ∪ Set.range (fun e => (p e).start) ∪
      Set.range (fun e => (p e).finish)
    let line (d : (e : ι) × Fin (p e).segments) :=
      affineSpan ℝ ({(p d.1).point d.2.castSucc, (p d.1).point d.2.succ} : Set ℂ)
    Function.Injective placed → (∀ d, placed d ∉ fixed) →
    (∀ d a b, a ∈ fixed ∪ Set.range placed → b ∈ fixed ∪ Set.range placed →
      a ≠ b → placed d ≠ a → placed d ≠ b → placed d ∉ affineSpan ℝ ({a, b} : Set ℂ)) →
    (∀ e, Function.Injective (p e).point) ∧
    (∀ d : (e : ι) × Fin (p e).segments,
      let a := (p d.1).point d.2.castSucc
      let b := (p d.1).point d.2.succ
      a ∈ fixed ∪ Set.range placed ∧ b ∈ fixed ∪ Set.range placed ∧
        (a ∈ Set.range placed ∨ b ∈ Set.range placed) ∧ a ≠ b) ∧
    Function.Injective line ∧
    ∀ d, ∀ a ∈ fixed, ∀ b ∈ fixed, a ≠ b → line d ≠ affineSpan ℝ ({a, b} : Set ℂ) := by
  dsimp only
  let N := (e : ι) × Fin ((p e).segments + 1)
  let placed (d : (e : ι) × Fin (p e).bends) := (p d.1).point d.2.castSucc.succ
  let fixed := protectedPoints ∪ Set.range (fun e => (p e).start) ∪
    Set.range (fun e => (p e).finish)
  intro hinj hfixed hspans
  let endNode (d : ι × Bool) : N := ⟨d.1, if d.2 then Fin.last (p d.1).segments else 0⟩
  let bendNode (d : (e : ι) × Fin (p e).bends) : N := ⟨d.1, d.2.castSucc.succ⟩
  let point (d : N) := (p d.1).point d.2
  have hnode : Function.Surjective (Sum.elim endNode bendNode) := fun ⟨e, k⟩ =>
    Fin.lastCases ⟨.inl (e, true), rfl⟩ (Fin.cases ⟨.inl (e, false), rfl⟩ fun i =>
      ⟨.inr ⟨e, i⟩, congrArg (Sigma.mk e) (Fin.castSucc_succ i).symm⟩) k
  have hEnd (d : ι × Bool) : point (endNode d) = (p d.1).endpoint d.2 := by
    rcases d with ⟨_, _ | _⟩ <;> rfl
  have hEndFixed : ∀ d : ι × Bool, point (endNode d) ∈ fixed
    | ⟨e, false⟩ => .inl (.inr ⟨e, rfl⟩)
    | ⟨e, true⟩ => .inr ⟨e, rfl⟩
  have hpoint : Function.Injective point := Function.Injective.of_comp_right (by
    rw [Sum.comp_elim]
    exact Sum.elim_injective.mpr ⟨fun x y h => hends ((hEnd x).symm.trans (h.trans (hEnd y))),
      hinj, fun x y h => hfixed y (h ▸ hEndFixed x : (point ∘ bendNode) y ∈ fixed)⟩) hnode
  have hpool (d : N) : point d ∈ fixed ∪ Set.range placed :=
    match hnode d with
    | ⟨.inl x, hx⟩ => hx ▸ .inl (hEndFixed x)
    | ⟨.inr y, hy⟩ => hy ▸ .inr ⟨y, rfl⟩
  let S := (e : ι) × Fin (p e).segments
  let left (d : S) : N := ⟨d.1, d.2.castSucc⟩
  let right (d : S) : N := ⟨d.1, d.2.succ⟩
  have hnondeg (d : S) : point (left d) ≠ point (right d) := fun h =>
    Nat.succ_ne_self d.2.val (congrArg (fun x : N => x.2.val) (hpoint h)).symm
  have hmovable : ∀ d : S, point (left d) ∈ Set.range placed ∨
      point (right d) ∈ Set.range placed := fun ⟨e, i⟩ =>
    Fin.cases (.inr ⟨⟨e, ⟨0, hbends e⟩⟩, rfl⟩) (fun k => .inl ⟨⟨e, k⟩, rfl⟩) i
  have hpair : ∀ d f : S, ({point (left d), point (right d)} : Set ℂ) =
      {point (left f), point (right f)} → d = f := fun ⟨e, i⟩ ⟨e', j⟩ hEq =>
    (hEq ▸ Or.inl rfl : point (left ⟨e, i⟩) ∈
        ({point (left ⟨e', j⟩), point (right ⟨e', j⟩)} : Set ℂ)).elim
      (fun h => by
        obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp (hpoint h)
        exact Sigma.ext rfl (heq_of_eq (Fin.castSucc_inj.mp (eq_of_heq hij))))
      fun h => by
        have hv : i.val = j.val + 1 := congrArg (fun x : N => x.2.val) (hpoint h)
        rcases (hEq ▸ Or.inr rfl : point (right ⟨e, i⟩) ∈
            ({point (left ⟨e', j⟩), point (right ⟨e', j⟩)} : Set ℂ)) with hr | hr <;>
          have ht := congrArg (fun x : N => x.2.val) (hpoint hr)
        all_goals simp only [left, right, Fin.val_castSucc, Fin.val_succ] at ht
        all_goals omega
  have hcompare (d : S) (a b : ℂ) (ha : a ∈ fixed ∪ Set.range placed)
      (hb : b ∈ fixed ∪ Set.range placed) (hab : a ≠ b)
      (hne : ({point (left d), point (right d)} : Set ℂ) ≠ {a, b}) :
      affineSpan ℝ ({point (left d), point (right d)} : Set ℂ) ≠
        affineSpan ℝ ({a, b} : Set ℂ) :=
    (hmovable d).elim
      (fun ⟨k, hk⟩ => hk ▸ affineSpan_pair_ne_of_avoids_spans (hpool (right d)) ha hb
        (hk ▸ hnondeg d) hab (hk ▸ hne) (fun x hx y hy => hspans k x y hx hy))
      fun ⟨k, hk⟩ => Set.pair_comm (point (left d)) (point (right d)) ▸ hk ▸
        affineSpan_pair_ne_of_avoids_spans (hpool (left d)) ha hb (hk ▸ (hnondeg d).symm) hab
          (hk ▸ (Set.pair_comm (point (left d)) (point (right d)) ▸ hne))
          fun x hx y hy => hspans k x y hx hy
  refine ⟨fun e i j he => Fin.ext (congrArg (fun d : N => d.2.val)
      (hpoint (show point ⟨e, i⟩ = point ⟨e, j⟩ from he))),
    fun d => ⟨hpool (left d), hpool (right d), hmovable d, hnondeg d⟩,
    fun d f he => by_contra fun hdf => hcompare d _ _ (hpool (left f)) (hpool (right f))
      (hnondeg f) (mt (hpair d f) hdf) he,
    fun d a ha b hb hab => hcompare d a b (.inl ha) (.inl hb) hab fun hp =>
      have hsub : ({point (left d), point (right d)} : Set ℂ) ⊆ fixed :=
        hp ▸ Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
      (hmovable d).elim (fun ⟨k, hk⟩ => hfixed k (hsub (hk ▸ .inl rfl)))
        fun ⟨k, hk⟩ => hfixed k (hsub (hk ▸ .inr rfl))⟩

end Cslib.Polygonal.Route
