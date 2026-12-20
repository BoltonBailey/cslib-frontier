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
public import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
public import Mathlib.Analysis.Convex.PathConnected
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Neighborhood
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Sectors
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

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
  have hpt : z = p.point j.castSucc := congrArg p.point (Fin.ext hij.symm)
  have hnot (b : Bool) : ¬p.AtEnd i 1 b := by
    cases b <;> simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] <;>
      first | positivity
            | exact ne_of_lt (by exact_mod_cast (show i.val + 1 < (D.route e).segments by omega))
  refine ⟨R, hR, fun w hw hs => ?_⟩
  rcases hlocal w hw hs with rfl | ⟨⟨f, k⟩, hwk, hzk⟩
  · exact Or.inl (left_mem_segment ℝ _ _)
  obtain ⟨t, ht, heq⟩ :=
    segment_eq_image_lineMap ℝ (D.segmentStart ⟨f, k⟩) (D.segmentFinish ⟨f, k⟩) ▸ hzk
  have he : p.eval i 1 = (D.route f).eval k t := (AffineMap.lineMap_apply_one _ _).trans heq.symm
  rcases eq_or_ne f e with rfl | h
  · rcases hD.simple f i k 1 t ⟨zero_le_one, le_rfl⟩ ht he with hpos | hbad
    · change (i.val : ℝ) + 1 = (k.val : ℝ) + t at hpos
      have hlo : i.val ≤ k.val := Nat.cast_le (α := ℝ).mp (by linarith [ht.2])
      have hhi : k.val ≤ i.val + 1 := by
        exact_mod_cast (by linarith [ht.1] : (k.val : ℝ) ≤ (i.val : ℝ) + 1)
      rcases (by omega : k.val = i.val ∨ k.val = j.val) with hk | hk
      · obtain rfl : k = i := Fin.ext hk
        exact Or.inl (segment_symm ℝ _ z ▸ hwk)
      · exact Or.inr (by simpa only [segmentStart, segmentFinish, p, z, ← hpt,
          (Fin.ext hk : k = j)] using hwk)
    · exact hbad.elim (fun ⟨h, _⟩ => (hnot false h).elim) (fun ⟨h, _⟩ => (hnot true h).elim)
  · exact let ⟨b, _, hb, _, _⟩ :=
      hD.edge_contacts e f (Ne.symm h) i k 1 t ⟨zero_le_one, le_rfl⟩ ht he
      (hnot b hb).elim

private theorem exists_component_of_avoiding_circle_points (K : Set ℂ) (z : ℂ)
    {R α β : ℝ} (hR : 0 < R) (hαβ : α < β)
    (havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β, circlePoint z ρ θ ∉ K) :
    ∃ face : Set ℂ, ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint z ρ θ ∉ K ∧ connectedComponentIn Kᶜ (circlePoint z ρ θ) = face := by
  have hC : IsPreconnected ((fun p : ℝ × ℝ => circlePoint z p.1 p.2) '' (Ioo 0 R ×ˢ Ioo α β)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by
      unfold circlePoint
      fun_prop)
  obtain ⟨ρ, hρ⟩ := exists_between hR
  obtain ⟨θ, hθ⟩ := exists_between hαβ
  exact ⟨connectedComponentIn Kᶜ (circlePoint z ρ θ), fun s hs t ht => ⟨havoid s hs t ht,
    (connectedComponentIn_eq (hC.subset_connectedComponentIn ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
      (fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, heq⟩ => heq ▸ havoid u hu v hv)
      ⟨(s, t), ⟨hs, ht⟩, rfl⟩)).symm⟩⟩

private theorem segmentSide_at_end (hD : D.IsEmbedding) (i : D.SegmentIndex)
    (finish : Bool) (w : ℂ) :
    D.segmentSide i w = (if finish then -1 else 1) *
      ((w - rayEndpoint D.segmentStart D.segmentFinish (i, finish)) /
        rayEndVector D.segmentStart D.segmentFinish (i, finish)).im := by
  cases finish
  · simp [segmentSide, rayEndpoint, rayEndVector]
  · have hza : D.segmentFinish i - D.segmentStart i ≠ 0 :=
      sub_ne_zero.mpr ((hD.simple i.edge).segment_ne i.segment).symm
    rw [segmentSide, rayEndpoint, rayEndVector,
      show w - D.segmentStart i =
        (w - D.segmentFinish i) + (D.segmentFinish i - D.segmentStart i) by ring,
      add_div, div_self hza, ← neg_sub (D.segmentStart i), div_neg]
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
  have hu : u ≠ 0 := by
    cases finish
    · exact sub_ne_zero.mpr ((hD.simple i.edge).segment_ne i.segment).symm
    · exact sub_ne_zero.mpr ((hD.simple i.edge).segment_ne i.segment)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hδ : 0 < min R ‖u‖ := lt_min hR hn
  let ρ := min R ‖u‖ / 2
  have hρ : ρ ∈ Ioo 0 R := ⟨half_pos hδ, (half_lt_self hδ).trans_le (min_le_left _ _)⟩
  have hs : ρ / ‖u‖ ∈ Ioo 0 1 :=
    ⟨div_pos hρ.1 hn, (div_lt_one hn).mpr ((half_lt_self hδ).trans_le (min_le_right _ _))⟩
  let t := if finish then 1 - ρ / ‖u‖ else ρ / ‖u‖
  have hcenter : circlePoint z ρ (if upper then β else α) = (D.route i.edge).eval i.segment t := by
    rw [← div_mul_cancel₀ ρ hn.ne', circlePoint_of_arg z (ρ / ‖u‖) (if upper then β else α) harg]
    cases finish <;>
      simp [Route.eval, t, z, rayEndpoint, rayEndVector, segmentStart, segmentFinish,
        AffineMap.lineMap_apply_module', Complex.real_smul] <;> ring
  obtain ⟨F, hF⟩ := hD.exists_component_along_segment_side i
    (if finish = upper then 1 else -1) (by split <;> norm_num)
  obtain ⟨ε, hε, hnear⟩ := hF.2 t (by
    cases finish <;> simp only [t, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩)
  obtain ⟨θ, hθ, hball, hsign⟩ :=
    exists_circlePoint_near_sector_end_on_side hu z hρ.1 hab upper harg hε
  exact ((hnear _ ⟨hcenter ▸ hball, (hsector ρ hρ θ hθ).1⟩ (by
    rw [segmentSide_at_end hD i finish]
    cases finish <;> cases upper <;> simpa using hsign)).symm.trans (hsector ρ hρ θ hθ).2) ▸ hF

private theorem exists_angle_lifts (x y : ℂ) (hxy : x.arg ≠ y.arg) :
    ∃ α β : ℝ, α < β ∧ β - α < 2 * Real.pi ∧
      (x.arg : Real.Angle) = α ∧ (y.arg : Real.Angle) = β := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨_, _, hlt, by linarith [Complex.arg_le_pi y, Complex.neg_pi_lt_arg x], rfl, rfl⟩
  · exact ⟨x.arg, y.arg + 2 * Real.pi,
      by linarith [Complex.arg_le_pi x, Complex.neg_pi_lt_arg y], by linarith, rfl, by simp⟩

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
  have hz : z = (D.route e).point j.castSucc := congrArg (D.route e).point (Fin.ext hij.symm)
  have hne : u.arg ≠ v.arg := fun he => by
    obtain ⟨s, hs, t, ht, hst⟩ := exists_small_smul_eq_of_arg_eq
      (sub_ne_zero.mpr ((hD.simple e).segment_ne i))
      (sub_ne_zero.mpr (hz ▸ ((hD.simple e).segment_ne j).symm)) he zero_lt_one
    have := ((hD.simple e).index_time_eq_of_eval_eq_of_mem_Ioo i j
      ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩ ⟨ht.1.le, ht.2.le⟩ (by
        rw [Route.eval, AffineMap.lineMap_apply_one_sub, Route.eval, ← hz,
          AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
        exact congrArg (· + z) hst)).1
    omega
  obtain ⟨α, β, hαβ, hspan, h1, h2⟩ := exists_angle_lifts (if left then v else u)
    (if left then u else v) (by cases left <;> simp [hne, hne.symm])
  obtain ⟨R, hR, hlocal⟩ := hD.exists_bend_ball_only_adjacent e i j hij
  obtain ⟨face, hsector⟩ := exists_component_of_avoiding_circle_points D.support z hR hαβ
    fun ρ hρ θ hθ hs => by
      have hdist : dist (circlePoint z ρ θ) z = ρ := circlePoint_mem_sphere _ hρ.1.le θ
      have hbt := sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 hspan
      rcases hlocal _ (hdist.trans_lt hρ.2) hs with hseg | hseg <;>
        have he := (arg_circlePoint_sub _ hρ.1 θ).symm.trans
          (congrArg (fun t : ℝ => (t : Real.Angle))
            (arg_sub_eq_of_mem_segment_left hseg fun h =>
              hρ.1.ne' (hdist.symm.trans (dist_eq_zero.mpr h)))) <;>
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        first | exact sbtw_irrefl_left ((he.trans h1) ▸ hbt)
              | exact sbtw_irrefl_right ((he.trans h2) ▸ hbt)
  have hleft := segmentSideComponent_of_sector hD (⟨e, i⟩, true) left hR hαβ
    (by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
        first | exact h1 | exact h2) hsector
  have hright := segmentSideComponent_of_sector hD (⟨e, j⟩, false) (!left) hR hαβ
    (by change ((p.point j.succ - (D.route e).point j.castSucc).arg : Real.Angle) = _
        rw [← hz]
        cases left <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] at h1 h2 ⊢ <;>
          first | exact h1 | exact h2)
    (by simpa only [rayEndpoint, segmentStart, Bool.false_eq_true, ↓reduceIte, ← hz] using hsector)
  exact ⟨face, by cases left <;> exact hleft, by cases left <;> exact hright⟩

/-- One component of the plane complement runs along the selected side of an entire
listed route, including across all its interior bends. -/
theorem IsEmbedding.exists_component_along_route_side (hD : D.IsEmbedding)
    (e : Fin G.edges.length) (left : Bool) :
    ∃ face : Set ℂ, ∀ i : Fin (D.route e).segments,
      D.IsSegmentSideComponent ⟨e, i⟩ (if left then 1 else -1) face := by
  obtain ⟨face, hface⟩ := hD.exists_component_along_segment_side ⟨e, 0⟩
    (if left then 1 else -1) (by cases left <;> norm_num)
  exact ⟨face, Fin.induction hface fun i hi =>
    let ⟨_, hprev, hnext⟩ := hD.exists_component_at_bend e i.castSucc i.succ rfl left
    hD.segment_side_component_unique _ hprev hi ▸ hnext⟩

private theorem direction_of_local_vertex_support (hD : D.IsEmbedding) (v : ℕ)
    (hv : v ∈ G.vertices) : ∃ R > 0, ∀ w ∈ Metric.ball (D.vertex v) R, w ∈ D.support →
      w ≠ D.vertex v → ∃ a : G.Dart, a.vertex = v ∧
        ((w - D.vertex v).arg : Real.Angle) = D.direction a := by
  obtain ⟨r, hr, hloc⟩ := D.exists_support_ball_only_incident (D.vertex v)
  obtain ⟨s, hs, hvertex⟩ := hD.exists_vertex_ball v hv
  refine ⟨min r s, lt_min hr hs, fun w hw hsupport hne => ?_⟩
  rcases hloc w (Metric.ball_subset_ball (min_le_left _ _) hw) hsupport with
    rfl | ⟨⟨e, i⟩, hseg, _⟩
  · exact (hne rfl).elim
  have hdir (d : G.Dart) (hd : d.vertex = v)
      (hseg' : w ∈ segment ℝ (rayEndpoint D.segmentStart D.segmentFinish (D.segmentEnd d))
        (rayEndpoint D.segmentStart D.segmentFinish ((D.segmentEnd d).1, !d.2))) :
      ((w - D.vertex v).arg : Real.Angle) = D.direction d := by
    rw [direction, ← D.segmentEnd_vector, ← congrArg D.vertex hd, ← D.segmentEnd_endpoint d]
    rcases d with ⟨e, _ | _⟩ <;> exact congrArg (fun x : ℝ => (x : Real.Angle))
      (arg_sub_eq_of_mem_segment_left hseg' (by rwa [D.segmentEnd_endpoint, hd]))
  rcases hvertex e i w (Metric.ball_subset_ball (min_le_right _ _) hw) hseg with ⟨hi, hd⟩ | ⟨hi, hd⟩
  · obtain rfl : i = (D.route e).endSegment false := Fin.ext hi
    exact ⟨(e, false), hd, hdir (e, false) hd hseg⟩
  · obtain rfl : i = (D.route e).endSegment true :=
      Fin.ext (by simpa [Route.endSegment, Route.segments] using hi)
    exact ⟨(e, true), hd, hdir (e, true) hd
      (by simpa [rayEndpoint, segmentEnd, segment_symm ℝ] using hseg)⟩

open RotationSystem in
/-- The rotation gives an open angular gap between a dart and its inverse rotation
successor. For a leaf the gap makes a full turn between two lifts of its ray. -/
theorem Realizes.exists_empty_sector_of_inverse_rotate {r : RotationSystem G}
    (hR : D.Realizes r) (d : G.Dart) :
    ∃ α β : ℝ, α < β ∧
      (if r.rotate.symm d = d then β = α + 2 * Real.pi else β < α + 2 * Real.pi) ∧
      D.direction d = α ∧ D.direction (r.rotate.symm d) = β ∧
      ∀ θ ∈ Ioo α β, ∀ e : G.Dart, e.vertex = d.vertex → (θ : Real.Angle) ≠ D.direction e := by
  by_cases hn : r.rotate.symm d = d
  · refine ⟨(D.germ d).arg, (D.germ d).arg + 2 * Real.pi, by linarith [Real.two_pi_pos],
      by simp [hn], rfl, by simp [hn, direction], fun θ hθ e heq hh => ?_⟩
    have he : d = e := ((r.sameCycle_iff d e).mpr heq.symm).eq_of_left
      (show r.rotate d = d by simpa only [hn] using r.rotate.apply_symm_apply d)
    obtain ⟨n, hdiv⟩ :=
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (hh.trans (congrArg D.direction he.symm))
    have hnr : (1 : ℝ) ≤ n := by
      exact_mod_cast Int.add_one_le_of_lt (show (0 : ℤ) < n by
        exact_mod_cast pos_of_mul_pos_right (hdiv ▸ sub_pos.mpr hθ.1) Real.two_pi_pos.le)
    nlinarith [Real.two_pi_pos, hθ.2, hdiv]
  · obtain ⟨α, β, hab, hspan, ha, hb⟩ := exists_angle_lifts (D.germ d) (D.germ (r.rotate.symm d))
      fun h => hn (hR.directions_injective d (r.rotate.symm d) (r.vertex_rotate_symm d).symm
        (congrArg (fun x : ℝ => (x : Real.Angle)) h)).symm
    refine ⟨α, β, hab, (ite_eq_right hn).symm ▸ (by linarith : β < α + 2 * Real.pi),
      ha, hb, fun θ hθ e heq hh => ?_⟩
    have hbetween : sbtw (D.direction d) (D.direction e) (D.direction (r.rotate.symm d)) := by
      rw [← hh]
      simpa only [direction, ha, hb] using sbtw_angle_of_lt_of_span_lt hθ.1 hθ.2 hspan
    exact hR.not_sbtw_inverse_rotate d e heq
      (fun he => sbtw_irrefl_left (he ▸ hbetween))
      (fun he => sbtw_irrefl_right (he ▸ hbetween)) hbetween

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
  have hs := segmentSideComponent_of_sector hD (D.segmentEnd a) false hR hab
    (by simpa only [D.segmentEnd_vector, direction, Bool.false_eq_true, ↓reduceIte] using ha)
    (by simpa only [D.segmentEnd_endpoint] using hface)
  have ht := segmentSideComponent_of_sector hD (D.segmentEnd b) true hR hab
    (by simpa only [D.segmentEnd_vector, direction, ↓reduceIte] using hb)
    (by simpa only [D.segmentEnd_endpoint, hv] using hface)
  exact ⟨by cases h : a.2 <;> simpa [segmentEnd, h] using hs, ht⟩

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
  obtain ⟨α, β, hab, _, ha, hb, hgap⟩ := hR.exists_empty_sector_of_inverse_rotate d
  obtain ⟨R, hr, hlocal⟩ := direction_of_local_vertex_support hD d.vertex hv
  have havoid : ∀ ρ ∈ Ioo 0 R, ∀ θ ∈ Ioo α β,
      circlePoint (D.vertex d.vertex) ρ θ ∉ D.support := fun ρ hρ θ hθ hs =>
    let hdist : dist (circlePoint (D.vertex d.vertex) ρ θ) (D.vertex d.vertex) = ρ :=
      circlePoint_mem_sphere _ hρ.1.le θ
    let ⟨e, he, hangle⟩ := hlocal _ (hdist.trans_lt hρ.2) hs
      (fun h => hρ.1.ne (by simpa [h] using hdist))
    hgap θ hθ e he ((arg_circlePoint_sub _ hρ.1 θ).symm.trans hangle)
  obtain ⟨ρ, hρ⟩ := exists_between hr
  obtain ⟨θ, hθ⟩ := exists_between hab
  refine ⟨circlePoint (D.vertex d.vertex) ρ θ, fun t ht => ?_,
    hD.vertex_sector_side_components d (r.rotate.symm d) (r.vertex_rotate_symm d)
      hr hab ha hb havoid hρ hθ⟩
  rw [show Path.segment (D.vertex d.vertex) (circlePoint (D.vertex d.vertex) ρ θ) t =
      circlePoint (D.vertex d.vertex) ((t : ℝ) * ρ) θ by
    change AffineMap.lineMap _ _ (t : ℝ) = _
    simp [AffineMap.lineMap_apply_module', circlePoint, Complex.real_smul, add_comm, mul_assoc]]
  exact havoid _ ⟨mul_pos (t.property.1.lt_of_ne (fun he => ht (Subtype.ext he.symm))) hρ.1,
    by nlinarith [hρ.1, hρ.2, t.property.2]⟩ _ hθ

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
  exact (hD.segment_side_component_unique _ (hcomp (r.faceNext d) _) hnext).trans
    (hD.segment_side_component_unique _ (hcomp d _)
      ((by rcases d with ⟨_, _ | _⟩ <;> rfl : (if d.reverse.2 then (-1 : ℝ) else 1) =
        if d.2 then 1 else -1) ▸ hprev)).symm

end Cslib.Complexity.Graph.PolygonalDrawing
