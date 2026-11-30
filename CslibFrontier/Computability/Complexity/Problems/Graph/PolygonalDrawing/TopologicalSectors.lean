/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RayParityColors
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complement components along polygonal routes

Near a route bend, only the two adjacent segments remain. An angular sector avoiding those
directions links the corresponding sides of the two segments in the complement of the drawing.
Consequently each side of a route lies along one complement component through all its bends.

## Main results

* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_component_at_bend`.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_component_along_route_side`.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set

variable {G : Graph} {D : PolygonalDrawing G}

private theorem eval_eq_at_bend {p : Route} (i j : Fin p.segments) (hij : j.val = i.val + 1) :
    p.eval i 1 = p.point j.castSucc := by
  rw [Route.eval, AffineMap.lineMap_apply_one]
  exact congrArg p.point (Fin.ext hij.symm)

/-- A sufficiently small ball about an interior listed bend meets the drawing only
along its two adjacent segments. This also applies to the bends of a loop route. -/
private theorem IsEmbedding.exists_bend_ball_only_adjacent (hD : D.IsEmbedding)
    (e : Fin G.edges.length)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) :
    let z := (D.route e).point i.succ
    ∃ R > 0, ∀ w ∈ Metric.ball z R, w ∈ D.support →
      w ∈ segment ℝ z ((D.route e).point i.castSucc) ∪
        segment ℝ z ((D.route e).point j.succ) := by
  let p := D.route e
  let z := p.point i.succ
  obtain ⟨R, hR, hlocal⟩ := exists_support_ball_only_incident D z
  have hz : p.eval i 1 = z := AffineMap.lineMap_apply_one _ _
  have hpt : z = p.point j.castSucc := hz.symm.trans (eval_eq_at_bend i j hij)
  have htime : p.position i 1 ∈ Ioo 0 (p.segments : ℝ) := by
    have hj : (i.val : ℝ) + 1 = j.val := by exact_mod_cast hij.symm
    rw [Route.position, hj]
    exact ⟨by exact_mod_cast (show 0 < j.val by omega), by exact_mod_cast j.isLt⟩
  have hnot (b : Bool) : ¬p.AtEnd i 1 b := by
    cases b
    · exact htime.1.ne'
    · exact htime.2.ne
  refine ⟨R, hR, fun w hw hs => ?_⟩
  rcases hlocal w hw hs with rfl | ⟨⟨f, k⟩, hwk, hzk⟩
  · exact Or.inl (left_mem_segment ℝ _ _)
  rw [segment_eq_image_lineMap] at hzk
  obtain ⟨t, ht, heq⟩ := hzk
  have he : p.eval i 1 = (D.route f).eval k t := hz.trans heq.symm
  by_cases h : f = e
  · subst f
    rcases hD.simple e i k 1 t ⟨zero_le_one, le_rfl⟩ ht he with hpos | ⟨h, _⟩ | ⟨h, _⟩
    · change (i.val : ℝ) + 1 = (k.val : ℝ) + t at hpos
      have hlo : i.val ≤ k.val := by
        exact_mod_cast (show (i.val : ℝ) ≤ k.val by linarith [ht.2])
      have hhi : k.val ≤ i.val + 1 := by
        exact_mod_cast (show (k.val : ℝ) ≤ (i.val : ℝ) + 1 by linarith [ht.1])
      have hcase : k = i ∨ k = j := by
        rcases (show k.val = i.val ∨ k.val = j.val by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hcase with hki | hkj
      · subst k
        exact Or.inl ((segment_symm ℝ (p.point i.castSucc) z) ▸ hwk)
      · subst k
        have hwj : w ∈ segment ℝ (p.point j.castSucc) (p.point j.succ) := hwk
        rw [← hpt] at hwj
        exact Or.inr hwj
    · exact (hnot false h).elim
    · exact (hnot true h).elim
  · obtain ⟨b, _, hb, _, _⟩ := hD.edge_contacts e f (Ne.symm h) i k 1 t
      ⟨zero_le_one, le_rfl⟩ ht he
    exact (hnot b hb).elim

private theorem exists_component_of_avoiding_circle_points (K : Set ℂ) (z : ℂ)
    {R α β : ℝ} (hR : 0 < R) (hαβ : α < β)
    (havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint z ρ θ ∉ K) :
    ∃ face : Set ℂ, ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint z ρ θ ∉ K ∧ connectedComponentIn Kᶜ (circlePoint z ρ θ) = face := by
  let C := (fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)
  have hC : IsPreconnected C :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by unfold circlePoint; fun_prop)
  have hsub : C ⊆ Kᶜ := by
    rintro _ ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
    exact havoid ρ hρ θ hθ
  obtain ⟨ρ, hρ⟩ := exists_between hR
  obtain ⟨θ, hθ⟩ := exists_between hαβ
  have hc : circlePoint z ρ θ ∈ C := ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
  refine ⟨connectedComponentIn Kᶜ (circlePoint z ρ θ), fun s hs t ht =>
    ⟨havoid s hs t ht, ?_⟩⟩
  exact (connectedComponentIn_eq (hC.subset_connectedComponentIn hc hsub
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩)).symm

private theorem IsEmbedding.exists_component_of_bend_sector (hD : D.IsEmbedding)
    (e : Fin G.edges.length) (left : Bool)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) {α β : ℝ} (hαβ : α < β)
    (hgap : ∀ θ ∈ Ioo α β, (θ : Real.Angle) ≠ (if left then (β : Real.Angle) else α) ∧
      (θ : Real.Angle) ≠ (if left then (α : Real.Angle) else β))
    (ha : (((D.route e).point i.castSucc - (D.route e).point i.succ).arg : Real.Angle) =
      (if left then (β : Real.Angle) else α))
    (hb : (((D.route e).point j.succ - (D.route e).point i.succ).arg : Real.Angle) =
      (if left then (α : Real.Angle) else β)) :
    let z := (D.route e).point i.succ
    ∃ R > 0, ∃ face : Set ℂ, ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint z ρ θ ∉ D.support ∧
        connectedComponentIn D.supportᶜ (circlePoint z ρ θ) = face := by
  obtain ⟨R, hR, hlocal⟩ := hD.exists_bend_ball_only_adjacent e i j hij
  refine ⟨R, hR, exists_component_of_avoiding_circle_points D.support _ hR hαβ ?_⟩
  intro ρ hρ θ hθ hs
  let z := (D.route e).point i.succ
  let w := circlePoint z ρ θ
  have hdist : dist w z = ρ := circlePoint_mem_sphere z hρ.1.le θ
  have hw : w ∈ Metric.ball z R := hdist.trans_lt hρ.2
  have hne : w ≠ z := fun he => hρ.1.ne' (hdist.symm.trans (he ▸ dist_self z))
  have hangle : ((w - z).arg : Real.Angle) = (θ : Real.Angle) := arg_circlePoint_sub z hρ.1 θ
  rcases hlocal w hw hs with hleft | hright
  · have he := (congrArg (fun t : ℝ => (t : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hleft hne)).trans ha
    exact (hgap θ hθ).1 (hangle.symm.trans he)
  · have he := (congrArg (fun t : ℝ => (t : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hright hne)).trans hb
    exact (hgap θ hθ).2 (hangle.symm.trans he)

private theorem segmentOut_ne_zero (hD : D.IsEmbedding) (i : D.SegmentIndex) (finish : Bool) :
    rayEndVector D.segmentStart D.segmentFinish (i, finish) ≠ 0 := by
  have h := (hD.simple i.1).segment_ne i.2
  cases finish
  · exact sub_ne_zero.mpr h.symm
  · exact sub_ne_zero.mpr h

private theorem segmentSide_at_end (hD : D.IsEmbedding) (i : D.SegmentIndex)
    (finish : Bool) (w : ℂ) :
    D.segmentSide i w = (if finish then -1 else 1) *
      ((w - rayEndpoint D.segmentStart D.segmentFinish (i, finish)) /
        rayEndVector D.segmentStart D.segmentFinish (i, finish)).im := by
  cases finish
  · simp [segmentSide, rayEndpoint, rayEndVector]
  · let a := D.segmentStart i
    let z := D.segmentFinish i
    have he : w - a = (w - z) + (z - a) := by abel
    have hza : z - a ≠ 0 := sub_ne_zero.mpr ((hD.simple i.1).segment_ne i.2).symm
    change ((w - a) / (z - a)).im = (if true then -1 else 1) * ((w - z) / (a - z)).im
    rw [he, add_div, div_self hza,
      Complex.add_im, Complex.one_im, add_zero, ← neg_sub a z, div_neg, Complex.neg_im]
    simp

private theorem segmentSideComponent_of_sector (hD : D.IsEmbedding) (k : D.SegmentIndex × Bool)
    (upper : Bool) {R α β : ℝ} (hR : 0 < R) (hab : α < β)
    (harg : ((rayEndVector D.segmentStart D.segmentFinish k).arg : Real.Angle) =
      ((if upper then β else α : ℝ) : Real.Angle)) {face : Set ℂ}
    (hsector : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      let w := circlePoint (rayEndpoint D.segmentStart D.segmentFinish k) ρ θ
      w ∉ D.support ∧ connectedComponentIn D.supportᶜ w = face) :
    D.IsSegmentSideComponent k.1 (if k.2 = upper then 1 else -1) face := by
  rcases k with ⟨i, finish⟩
  let z := rayEndpoint D.segmentStart D.segmentFinish (i, finish)
  let u := rayEndVector D.segmentStart D.segmentFinish (i, finish)
  let φ := if upper then β else α
  let σ : ℝ := if finish = upper then 1 else -1
  have hu := segmentOut_ne_zero hD i finish
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let δ := min R ‖u‖
  have hδ : 0 < δ := lt_min hR hn
  let ρ := δ / 2
  have hρ : ρ ∈ Ioo 0 R := ⟨half_pos hδ, (half_lt_self hδ).trans_le (min_le_left _ _)⟩
  let s := ρ / ‖u‖
  have hs : s ∈ Ioo 0 1 := ⟨div_pos hρ.1 hn, (div_lt_one hn).mpr
    ((half_lt_self hδ).trans_le (min_le_right _ _))⟩
  let t := if finish then 1 - s else s
  have ht : t ∈ Ioo 0 1 := by
    cases finish
    · exact hs
    · exact ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
  have hcenter : circlePoint z ρ φ = (D.route i.1).eval i.2 t := by
    have he := circlePoint_of_arg z s φ harg
    have hr : s * ‖u‖ = ρ := div_mul_cancel₀ _ hn.ne'
    rw [hr] at he
    cases finish
    · change circlePoint z ρ φ = AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) s
      rw [AffineMap.lineMap_apply_module', add_comm]
      exact he
    · change circlePoint z ρ φ = AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) (1 - s)
      rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module', add_comm]
      exact he
  have hσ : σ ≠ 0 := by
    change (if finish = upper then (1 : ℝ) else -1) ≠ 0
    split <;> norm_num
  obtain ⟨F, hF⟩ := hD.exists_component_along_segment_side i σ hσ
  obtain ⟨ε, hε, hnear⟩ := hF.2 t ht
  obtain ⟨θ, hθ, hball, hsign⟩ :=
    exists_circlePoint_near_sector_end_on_side hu z hρ.1 hab upper harg hε
  let w := circlePoint z ρ θ
  have hpoint : 0 < D.segmentSide i w * σ := by
    rw [segmentSide_at_end hD i finish w]
    change 0 < ((if finish then -1 else 1) * ((w - z) / u).im) * σ
    cases finish <;> cases upper <;> simpa [σ] using hsign
  obtain ⟨havoid, heq⟩ := hsector ρ hρ θ hθ
  have hlabel : F = face := (hnear w ⟨hcenter ▸ hball, havoid⟩ hpoint).symm.trans heq
  exact hlabel ▸ hF

private theorem IsEmbedding.exists_component_at_bend_of_angles (hD : D.IsEmbedding)
    (e : Fin G.edges.length) (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1)
    (left : Bool) {α β : ℝ} (hαβ : α < β) (hspan : β - α < 2 * Real.pi)
    (ha : (((D.route e).point i.castSucc - (D.route e).point i.succ).arg : Real.Angle) =
      (if left then (β : Real.Angle) else α))
    (hb : (((D.route e).point j.succ - (D.route e).point i.succ).arg : Real.Angle) =
      (if left then (α : Real.Angle) else β)) :
    ∃ face : Set ℂ, D.IsSegmentSideComponent ⟨e, i⟩ (if left then 1 else -1) face ∧
      D.IsSegmentSideComponent ⟨e, j⟩ (if left then 1 else -1) face := by
  have hgap (θ : ℝ) (hθ : θ ∈ Ioo α β) :
      (θ : Real.Angle) ≠ (if left then (β : Real.Angle) else α) ∧
        (θ : Real.Angle) ≠ (if left then (α : Real.Angle) else β) := by
    have h := sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 hspan
    have hα : (θ : Real.Angle) ≠ α := fun he => sbtw_irrefl_left (he ▸ h)
    have hβ : (θ : Real.Angle) ≠ β := fun he => sbtw_irrefl_right (he ▸ h)
    cases left
    · exact ⟨hα, hβ⟩
    · exact ⟨hβ, hα⟩
  obtain ⟨R, hR, face, hsector⟩ := hD.exists_component_of_bend_sector e left i j hij hαβ hgap ha hb
  have hz : (D.route e).point i.succ = (D.route e).point j.castSucc :=
    (AffineMap.lineMap_apply_one _ _).symm.trans (eval_eq_at_bend i j hij)
  have hc : ((rayEndVector D.segmentStart D.segmentFinish (⟨e, j⟩, false)).arg : Real.Angle) =
      ((if !left then β else α : ℝ) : Real.Angle) := by
    change (((D.route e).point j.succ - (D.route e).point j.castSucc).arg : Real.Angle) = _
    rw [← hz]
    cases left <;> exact hb
  have he : ((rayEndVector D.segmentStart D.segmentFinish (⟨e, i⟩, true)).arg : Real.Angle) =
      ((if left then β else α : ℝ) : Real.Angle) := by
    cases left <;> exact ha
  have hleft := segmentSideComponent_of_sector hD (⟨e, i⟩, true) left hR hαβ he hsector
  have hEnd : rayEndpoint D.segmentStart D.segmentFinish (⟨e, j⟩, false) =
      (D.route e).point i.succ := hz.symm
  have hright := segmentSideComponent_of_sector hD (⟨e, j⟩, false) (!left) hR hαβ hc
    (hEnd.symm ▸ hsector)
  exact ⟨face, by cases left <;> exact hleft, by cases left <;> exact hright⟩

private theorem exists_angle_lifts (x y : ℂ) (hxy : x.arg ≠ y.arg) :
    ∃ α β : ℝ, α < β ∧ β - α < 2 * Real.pi ∧
      (x.arg : Real.Angle) = α ∧ (y.arg : Real.Angle) = β := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨_, _, hlt, by linarith [Complex.arg_le_pi y, Complex.neg_pi_lt_arg x], rfl, rfl⟩
  · refine ⟨x.arg, y.arg + 2 * Real.pi,
      by linarith [Complex.arg_le_pi x, Complex.neg_pi_lt_arg y], by linarith, rfl, ?_⟩
    rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- Both consecutive segments of a route have the same plane-complement component
on the selected side at a bend. -/
theorem IsEmbedding.exists_component_at_bend (hD : D.IsEmbedding) (e : Fin G.edges.length)
    (i j : Fin (D.route e).segments) (hij : j.val = i.val + 1) (left : Bool) :
    ∃ face : Set ℂ, D.IsSegmentSideComponent ⟨e, i⟩ (if left then 1 else -1) face ∧
      D.IsSegmentSideComponent ⟨e, j⟩ (if left then 1 else -1) face := by
  let p := D.route e
  let z := p.point i.succ
  let u := p.point i.castSucc - z
  let v := p.point j.succ - z
  have hz : z = p.point j.castSucc := (AffineMap.lineMap_apply_one _ _).symm.trans
    (eval_eq_at_bend i j hij)
  have hu : u ≠ 0 := sub_ne_zero.mpr ((hD.simple e).segment_ne i)
  have hv : v ≠ 0 := sub_ne_zero.mpr (by
    rw [hz]
    exact ((hD.simple e).segment_ne j).symm)
  have hne : u.arg ≠ v.arg := by
    intro he
    obtain ⟨s, hs, t, ht, hst⟩ := exists_small_smul_eq_of_arg_eq hu hv he zero_lt_one
    have heq : p.eval i (1 - s) = p.eval j t := by
      rw [Route.eval, AffineMap.lineMap_apply_one_sub, Route.eval, ← hz,
        AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      exact congrArg (· + z) hst
    have hmem : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
    have heq' := ((hD.simple e).index_time_eq_of_eval_eq_of_mem_Ioo i j hmem
      ⟨ht.1.le, ht.2.le⟩ heq).1
    omega
  cases left
  · obtain ⟨α, β, hlt, hspan, ha, hb⟩ := exists_angle_lifts u v hne
    exact hD.exists_component_at_bend_of_angles e i j hij false hlt hspan ha hb
  · obtain ⟨α, β, hlt, hspan, ha, hb⟩ := exists_angle_lifts v u hne.symm
    exact hD.exists_component_at_bend_of_angles e i j hij true hlt hspan hb ha

/-- One component of the plane complement runs along the selected side of an entire
listed route, including across all its interior bends. -/
theorem IsEmbedding.exists_component_along_route_side (hD : D.IsEmbedding)
    (e : Fin G.edges.length) (left : Bool) :
    ∃ face : Set ℂ, ∀ i : Fin (D.route e).segments,
      D.IsSegmentSideComponent ⟨e, i⟩ (if left then 1 else -1) face := by
  have hsign : (if left then (1 : ℝ) else -1) ≠ 0 := by cases left <;> norm_num
  obtain ⟨face, hface⟩ := hD.exists_component_along_segment_side ⟨e, 0⟩ _ hsign
  refine ⟨face, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact hface
  | succ i hi =>
    obtain ⟨next, hprev, hnext⟩ := hD.exists_component_at_bend e i.castSucc i.succ rfl left
    exact hD.segment_side_component_unique _ hprev hi ▸ hnext

end Cslib.Complexity.Graph.PolygonalDrawing
