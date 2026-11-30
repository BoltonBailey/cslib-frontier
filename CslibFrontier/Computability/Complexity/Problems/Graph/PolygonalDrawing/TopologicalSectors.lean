/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
public import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Neighborhood
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Sectors
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RayParityColors
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complement components at polygonal bends and vertices

Near a route bend, only the two adjacent segments remain. An angular sector avoiding those
directions links the corresponding sides of the two segments in the complement of the drawing.
Consequently each side of a route lies along one complement component through all its bends.
At a vertex, a sector of the realized rotation connects the sides selected by the face successor.

## Main results

* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_component_at_bend`.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_component_along_route_side`.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_dart_components`.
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

private theorem direction_of_local_vertex_support (hD : D.IsEmbedding) (v : ℕ)
    (hv : v ∈ G.vertices) : ∃ R > 0, ∀ w ∈ Metric.ball (D.vertex v) R, w ∈ D.support →
      w ≠ D.vertex v → ∃ a : G.Dart, a.vertex = v ∧
        ((w - D.vertex v).arg : Real.Angle) = D.direction a := by
  obtain ⟨r, hr, hloc⟩ := D.exists_support_ball_only_incident (D.vertex v)
  obtain ⟨s, hs, hvertex⟩ := hD.exists_vertex_ball v hv
  refine ⟨min r s, lt_min hr hs, fun w hw hsupport hne => ?_⟩
  rcases hloc w (Metric.ball_subset_ball (min_le_left _ _) hw) hsupport with
    he | ⟨⟨e, i⟩, hseg, _⟩
  · exact (hne he).elim
  have hi := hvertex e i w (Metric.ball_subset_ball (min_le_right _ _) hw) hseg
  have hdir (d : G.Dart) (hd : d.vertex = v)
      (hseg' : w ∈ segment ℝ (rayEndpoint D.segmentStart D.segmentFinish (D.segmentEnd d))
        (rayEndpoint D.segmentStart D.segmentFinish ((D.segmentEnd d).1, !d.2))) :
      ((w - D.vertex v).arg : Real.Angle) = D.direction d := by
    have hz : rayEndpoint D.segmentStart D.segmentFinish (D.segmentEnd d) = D.vertex v :=
      (D.segmentEnd_endpoint d).trans (congrArg D.vertex hd)
    have hu : ((rayEndVector D.segmentStart D.segmentFinish (D.segmentEnd d)).arg : Real.Angle) =
        D.direction d := by rw [D.segmentEnd_vector, direction]
    rw [← hu, ← hz]
    rcases d with ⟨e, b⟩
    cases b <;> exact congrArg (fun x : ℝ => (x : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hseg' (hz.symm ▸ hne))
  rcases hi with ⟨hi, hd⟩ | ⟨hi, hd⟩
  · have hei : i = (D.route e).endSegment false := Fin.ext hi
    subst i
    exact ⟨(e, false), hd, hdir (e, false) hd hseg⟩
  · have hei : i = (D.route e).endSegment true := Fin.ext (by
      change i.val = (D.route e).bends
      change i.val + 1 = (D.route e).bends + 1 at hi
      omega)
    subst i
    refine ⟨(e, true), hd, hdir (e, true) hd ?_⟩
    change w ∈ segment ℝ (segmentFinish D ⟨e, (D.route e).endSegment true⟩)
      (segmentStart D ⟨e, (D.route e).endSegment true⟩)
    rw [segment_symm]
    exact hseg

open RotationSystem in
/-- The rotation gives an open angular gap between a dart and its inverse rotation
successor. For a leaf the gap makes a full turn between two lifts of its ray. -/
theorem Realizes.exists_empty_sector_of_inverse_rotate {r : RotationSystem G}
    (hR : D.Realizes r) (d : G.Dart) :
    ∃ α β : ℝ, α < β ∧
      (if r.rotate.symm d = d then β = α + 2 * Real.pi else β < α + 2 * Real.pi) ∧
      D.direction d = α ∧ D.direction (r.rotate.symm d) = β ∧
      ∀ θ ∈ Ioo α β, ∀ e : G.Dart, e.vertex = d.vertex → (θ : Real.Angle) ≠ D.direction e := by
  let next := r.rotate.symm d
  have hrot : r.rotate next = d := r.rotate.apply_symm_apply d
  have hv : next.vertex = d.vertex := r.vertex_rotate_symm d
  by_cases hn : next = d
  · let α := (D.germ d).arg
    have hβ : (α : Real.Angle) = ((α + 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    refine ⟨α, α + 2 * Real.pi, lt_add_of_pos_right _ Real.two_pi_pos, ?_, rfl, ?_, ?_⟩
    · change (if next = d then _ else _)
      rw [ite_eq_left hn]
    · exact (congrArg D.direction hn).trans hβ
    intro θ hθ e heq hh
    have hfixed : r.rotate d = d := hn ▸ hrot
    have he : d = e := ((r.sameCycle_iff d e).mpr heq.symm).eq_of_left hfixed
    have he' : (θ : Real.Angle) = α := hh.trans (congrArg D.direction he.symm)
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp he'
    have hp : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := hn ▸ sub_pos.mpr hθ.1
    have hnpos : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right hp Real.two_pi_pos.le
    have hni : (0 : ℤ) < n := by exact_mod_cast hnpos
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hle := mul_le_mul_of_nonneg_left hnr Real.two_pi_pos.le
    rw [mul_one, ← hn] at hle
    linarith [hθ.2]
  · have hne : (D.germ d).arg ≠ (D.germ next).arg := fun h =>
      hn (hR.directions_injective d next hv.symm
        (congrArg (fun x : ℝ => (x : Real.Angle)) h)).symm
    obtain ⟨α, β, hab, hspan, ha, hb⟩ := exists_angle_lifts (D.germ d) (D.germ next) hne
    refine ⟨α, β, hab, ?_, ha, hb, fun θ hθ e heq hh => ?_⟩
    · change (if next = d then _ else _)
      rw [ite_eq_right hn]
      linarith
    have hgap := sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 hspan
    have hbetween : sbtw (D.direction d) (D.direction e) (D.direction next) := by
      change sbtw (↑(D.germ d).arg) (D.direction e) (↑(D.germ next).arg)
      rw [ha, hb, ← hh]
      exact hgap
    have hed : e ≠ d := fun he => sbtw_irrefl_left (he ▸ hbetween)
    have hen : e ≠ next := fun he => sbtw_irrefl_right (he ▸ hbetween)
    exact hR.not_sbtw_inverse_rotate d e heq hed hen hbetween

/-- A realized rotation bounds a small open sector in the complement at each dart.
A leaf uses the full turn with its outgoing ray removed. -/
private theorem IsEmbedding.exists_open_vertex_sector (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r) (d : G.Dart) (hv : d.vertex ∈ G.vertices) :
    ∃ R > 0, ∃ α β : ℝ, α < β ∧ D.direction d = α ∧ D.direction (r.rotate.symm d) = β ∧
      ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint (D.vertex d.vertex) ρ θ ∉ D.support := by
  obtain ⟨α, β, hab, _, ha, hb, hgap⟩ := hR.exists_empty_sector_of_inverse_rotate d
  obtain ⟨R, hRpos, hlocal⟩ := direction_of_local_vertex_support hD d.vertex hv
  let z := D.vertex d.vertex
  refine ⟨R, hRpos, α, β, hab, ha, hb, fun ρ hρ θ hθ => ?_⟩
  intro hs
  have hdist : dist (circlePoint z ρ θ) z = ρ := circlePoint_mem_sphere z hρ.1.le θ
  have hne : circlePoint z ρ θ ≠ z := by
    intro he
    rw [he, dist_self] at hdist
    exact hρ.1.ne hdist
  obtain ⟨e, he, hangle⟩ := hlocal _ (hdist.trans_lt hρ.2) hs hne
  exact hgap θ hθ e he ((arg_circlePoint_sub z hρ.1 θ).symm.trans hangle)

/-- A sample in an empty open sector at a vertex gives the component immediately to
the left of its lower boundary dart and to the right of its upper boundary dart. -/
theorem IsEmbedding.vertex_sector_side_components (hD : D.IsEmbedding)
    (a b : G.Dart) (hv : b.vertex = a.vertex) {R α β : ℝ}
    (hR : 0 < R) (hab : α < β) (ha : D.direction a = α) (hb : D.direction b = β)
    (havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint (D.vertex a.vertex) ρ θ ∉ D.support)
    {ρ θ : ℝ} (hρ : ρ ∈ Ioo 0 R) (hθ : θ ∈ Ioo α β) :
    let face := connectedComponentIn D.supportᶜ (circlePoint (D.vertex a.vertex) ρ θ)
    D.IsSegmentSideComponent (D.segmentEnd a).1 (if a.2 then -1 else 1) face ∧
      D.IsSegmentSideComponent (D.segmentEnd b).1 (if b.2 then 1 else -1) face := by
  obtain ⟨face, hface⟩ :=
    exists_component_of_avoiding_circle_points D.support (D.vertex a.vertex) hR hab havoid
  dsimp only
  rw [(hface ρ hρ θ hθ).2]
  have ha' : ((rayEndVector D.segmentStart D.segmentFinish (D.segmentEnd a)).arg : Real.Angle) =
      (α : Real.Angle) := by simpa only [D.segmentEnd_vector, direction] using ha
  have hb' : ((rayEndVector D.segmentStart D.segmentFinish (D.segmentEnd b)).arg : Real.Angle) =
      (β : Real.Angle) := by simpa only [D.segmentEnd_vector, direction] using hb
  have hs := segmentSideComponent_of_sector hD (D.segmentEnd a) false hR hab ha'
    (by simpa only [D.segmentEnd_endpoint] using hface)
  have ht := segmentSideComponent_of_sector hD (D.segmentEnd b) true hR hab hb'
    (by simpa only [D.segmentEnd_endpoint, hv] using hface)
  refine ⟨?_, ht⟩
  change D.IsSegmentSideComponent (D.segmentEnd a).1 (if a.2 = false then 1 else -1) face at hs
  cases h : a.2 <;> simpa only [h, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] using hs

/-- A straight access path from a vertex into the corner clockwise of `r.rotate.symm d`
lies in the complement after its start. Its target component meets both directed
boundary sides of this corner, including the full turn around a leaf. -/
theorem IsEmbedding.exists_vertex_sector_access (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r) (d : G.Dart) (hv : d.vertex ∈ G.vertices) :
    ∃ x : ℂ, (∀ t : unitInterval, t ≠ 0 → Path.segment (D.vertex d.vertex) x t ∉ D.support) ∧
      let face := connectedComponentIn D.supportᶜ x
      D.IsSegmentSideComponent (D.segmentEnd d).1 (if d.2 then -1 else 1) face ∧
      D.IsSegmentSideComponent (D.segmentEnd (r.rotate.symm d)).1
        (if (r.rotate.symm d).2 then 1 else -1) face := by
  obtain ⟨R, hr, α, β, hab, ha, hb, havoid⟩ := hD.exists_open_vertex_sector hR d hv
  obtain ⟨ρ, hρ⟩ := exists_between hr
  obtain ⟨θ, hθ⟩ := exists_between hab
  have hnext := r.vertex_rotate_symm d
  refine ⟨circlePoint (D.vertex d.vertex) ρ θ, ?_,
    hD.vertex_sector_side_components d (r.rotate.symm d) hnext hr hab ha hb havoid hρ hθ⟩
  intro t ht
  have htpos : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun he => ht (Subtype.ext he.symm))
  have hrad : (t : ℝ) * ρ ∈ Ioo 0 R :=
    ⟨mul_pos htpos hρ.1, (mul_le_of_le_one_left hρ.1.le t.property.2).trans_lt hρ.2⟩
  let z := D.vertex d.vertex
  change AffineMap.lineMap z (circlePoint z ρ θ) (t : ℝ) ∉ D.support
  have hline : AffineMap.lineMap z (circlePoint z ρ θ) (t : ℝ) =
      circlePoint z ((t : ℝ) * ρ) θ := by
    rw [AffineMap.lineMap_apply_module', circlePoint, add_sub_cancel_left, Complex.real_smul,
      add_comm, circlePoint, Complex.ofReal_mul, mul_assoc]
  rw [hline]
  exact havoid _ hrad _ hθ

/-- The component immediately to the right of a directed edge follows its entire route
and is unchanged by the face successor of a realized rotation. -/
theorem IsEmbedding.exists_dart_components (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ comp : G.Dart → Set ℂ,
      (∀ d (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (comp d)) ∧
      ∀ d, comp (r.faceNext d) = comp d := by
  choose comp hcomp using fun d : G.Dart => hD.exists_component_along_route_side d.1 d.2
  refine ⟨comp, hcomp, fun d => ?_⟩
  obtain ⟨_, _, hprev, hnext⟩ := hD.exists_vertex_sector_access hR d.reverse
    (RotationSystem.vertex_mem hG d.reverse)
  have hsign : (if d.reverse.2 then (-1 : ℝ) else 1) = (if d.2 then 1 else -1) := by
    rcases d with ⟨e, b⟩
    cases b <;> rfl
  rw [hsign] at hprev
  have hp := hD.segment_side_component_unique (D.segmentEnd d.reverse).1 (hcomp d _) hprev
  have hn := hD.segment_side_component_unique (D.segmentEnd (r.faceNext d)).1
    (hcomp (r.faceNext d) _) hnext
  exact hn.trans hp.symm

end Cslib.Complexity.Graph.PolygonalDrawing
