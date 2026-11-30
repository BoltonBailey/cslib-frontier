/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Neighborhood
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Points
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.Loop
import Mathlib.Tactic.FinCases

/-!
Ordinary-import regression clients for genuine finite polygonal geometry. These test actual
real segment contacts, high degree, declared point separation and loop closure. They do not
assert the unproved numerical-genus / geometric-realization equivalence.
-/

namespace CslibFrontierTests.PolygonalDrawing

open Cslib Cslib.Complexity Cslib.Complexity.Graph
open Polygonal RotationSystem

-- The generic construction is valid beyond the orthogonal point-drawing degree bound.
example : (PolygonalDrawing.star 5).IsEmbedding := PolygonalDrawing.star_isEmbedding 5

example : (PolygonalDrawing.star 20).IsEmbedding := PolygonalDrawing.star_isEmbedding 20

-- The nullary star is its sole declared center point.
example : (PolygonalDrawing.star 0).IsEmbedding := PolygonalDrawing.star_isEmbedding 0

-- Repeated declarations are the same point; distinct sparse isolates stay separated.
example : (PolygonalDrawing.points [7, 7, 100, 3, 100]).IsEmbedding :=
  PolygonalDrawing.points_isEmbedding _

example : (PolygonalDrawing.points [7, 7, 100]).vertex 7 ≠
    (PolygonalDrawing.points [7, 7, 100]).vertex 100 :=
  (PolygonalDrawing.points_isEmbedding _).vertex_ne (by decide) (by decide) (by decide)

example (r : RotationSystem ⟨[7, 7, 100], []⟩) :
    (PolygonalDrawing.points [7, 7, 100]).Realizes r := PolygonalDrawing.points_realizes _ r

-- Checking listed endpoints alone would accept this degenerate loop; simplicity rejects it.
example (z : ℂ) : ¬(Route.line z z).IsSimple := by
  rw [Route.isSimple_line_iff]
  exact not_not.mpr rfl

-- A nondegenerate oblique segment uses every real parameter, including irrational ones.
example : (Route.line 0 (1 + Complex.I)).IsSimple :=
  Route.isSimple_line (by intro h; have := congrArg Complex.im h; norm_num at this)

example : Complex.I / 2 ∈ (Route.line 0 Complex.I).support := by
  apply ((Route.line 0 Complex.I).mem_support_iff _).mpr
  refine ⟨(0 : Fin 1), (1 / 2 : ℝ), by constructor <;> norm_num, ?_⟩
  change AffineMap.lineMap (0 : ℂ) Complex.I (1 / 2 : ℝ) = Complex.I / 2
  rw [AffineMap.lineMap_apply_module']
  apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im]

-- The reversed argument order used in Realizes is literally clockwise: from -1 through I
-- to 1. The opposite order fails in the same fixed complex-plane orientation.
private theorem clockwise_axes :
    sbtw ((1 : ℂ).arg : Real.Angle) ((Complex.I).arg : Real.Angle)
      ((-1 : ℂ).arg : Real.Angle) := by
  rw [Complex.arg_one, Complex.arg_I, Complex.arg_neg_one]
  have hp : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  rw [sbtw_iff_not_btw]
  change ¬btw (Real.pi : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((Real.pi / 2 : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((0 : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
  rw [QuotientAddGroup.btw_coe_iff]
  have hmid : toIcoMod hp Real.pi (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi := by
    apply (toIcoMod_eq_iff hp).mpr
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, -1, ?_⟩
    simp only [neg_one_zsmul]
    ring
  have hend : toIocMod hp Real.pi 0 = 2 * Real.pi := by
    apply (toIocMod_eq_iff hp).mpr
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, -1, ?_⟩
    simp
  rw [hmid, hend]
  linarith [Real.pi_pos]

example : ¬sbtw ((-1 : ℂ).arg : Real.Angle) ((Complex.I).arg : Real.Angle)
    ((1 : ℂ).arg : Real.Angle) := clockwise_axes.not_sbtw

private def triangle : Route where
  bends := 2
  point := fun i => if i.val = 0 then 0 else if i.val = 1 then 1
    else if i.val = 2 then Complex.I else 0

-- Closing a loop at its intended end is permitted; all other contacts are excluded.
private theorem triangle_simple : triangle.IsSimple := by
  intro i j s t hs ht h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;>
    dsimp [Route.eval, triangle] at hr hi <;>
    norm_num [AffineMap.lineMap_apply_module, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] at hr hi <;>
    simp only [Route.position, Route.AtEnd, triangle, Route.segments,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, Bool.false_eq_true, ↓reduceIte] <;>
    norm_num only [Nat.cast_add, Nat.cast_ofNat] <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith⟩)

private abbrev loopGraph : Graph := ⟨[7, 7], [(7, 7)]⟩

private def loopDrawing : PolygonalDrawing loopGraph where
  vertex := fun _ => 0
  route := fun _ => triangle
  endpoint_eq := by intro e b; cases b <;> rfl

private theorem loop_embedding : loopDrawing.IsEmbedding where
  vertices_injective := by
    intro u hu v hv _
    have hu' : u = 7 := by simpa using hu
    have hv' : v = 7 := by simpa using hv
    exact hu'.trans hv'.symm
  simple := fun _ => triangle_simple
  vertex_contacts := by
    intro e i t ht v hv h
    have hv' : v = 7 := by simpa using hv
    subst v
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    fin_cases i <;>
      dsimp [loopDrawing, Route.eval, triangle] at hr hi <;>
      norm_num [AffineMap.lineMap_apply_module,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] at hr hi
    · refine ⟨false, ?_, ?_⟩
      · simpa [loopDrawing, Route.AtEnd, Route.position] using hr
      · fin_cases e; rfl
    · linarith
    · refine ⟨true, ?_, ?_⟩
      · simp only [loopDrawing, Route.AtEnd, Route.position, triangle, Route.segments,
          Nat.cast_ofNat, ↓reduceIte]
        norm_num only [Nat.cast_add, Nat.cast_ofNat]
        linarith
      · fin_cases e; rfl
  edge_contacts := by
    intro e f hef
    exact False.elim (hef (Subsingleton.elim (α := Fin 1) _ _))

example : loopDrawing.IsEmbedding := loop_embedding

-- The triangle's first backward ray points west. Its right-hand sector crosses
-- the principal argument cut before reaching the next segment.
example : ∃ face : Set ℂ, loopDrawing.IsSegmentSideComponent ⟨0, 0⟩ (-1) face ∧
    loopDrawing.IsSegmentSideComponent ⟨0, 1⟩ (-1) face :=
  loop_embedding.exists_component_at_bend 0 0 1 (by decide) false

example : ∃ face : Set ℂ, ∀ i : Fin (loopDrawing.route 0).segments,
    loopDrawing.IsSegmentSideComponent ⟨0, i⟩ 1 face :=
  loop_embedding.exists_component_along_route_side 0 true

private def loopRotation : RotationSystem loopGraph where
  rotate := Dart.reversal loopGraph
  sameCycle_iff := by decide

-- The loop has two indexed germs and realizes the actual two-dart rotation.
private theorem loop_realizes : loopDrawing.Realizes loopRotation where
  nonzero := loop_embedding.germ_ne_zero
  directions_injective := loop_embedding.directions_injective
  clockwise := by
    intro a b c _ _ hab hbc hac
    have h : ∀ a b c : Dart loopGraph, a = b ∨ b = c ∨ a = c := by decide
    rcases h a b c with h | h | h
    · exact False.elim (hab h)
    · exact False.elim (hbc h)
    · exact False.elim (hac h)

-- Both darts are at the same vertex, but their singleton face orbits stay distinct.
example : ∃ comp : loopGraph.Dart → Set ℂ,
    (∀ d (i : Fin (loopDrawing.route d.1).segments),
      loopDrawing.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (comp d)) ∧
    comp (0, false) ≠ comp (0, true) := by
  obtain ⟨comp, hside, horbit⟩ := loop_embedding.exists_dart_components_sameFace_iff
    loop_realizes (by decide)
  refine ⟨comp, hside, fun he => ?_⟩
  have hc : RotationCertificate.SameComponent loopGraph
      (Dart.vertex (G := loopGraph) (0, false)) (Dart.vertex (G := loopGraph) (0, true)) :=
    .refl (by decide)
  have hn := (horbit _ _ hc).mp he
  exact Bool.false_ne_true (congrArg Prod.snd (hn.eq_of_left rfl))

-- The two face orbits exhaust the actual complement components of the triangle.
example : Nat.card {C : Set ℂ | ∃ z ∉ loopDrawing.support,
    connectedComponentIn loopDrawing.supportᶜ z = C} = 2 := by
  have hconn : loopGraph.induced.Preconnected := by
    intro a b
    have ha : a.val = 7 := by simpa using a.property
    have hb : b.val = 7 := by simpa using b.property
    have h : a = b := Subtype.ext (ha.trans hb.symm)
    subst b
    exact .refl a
  obtain ⟨f, _⟩ := loop_embedding.exists_face_equiv_complement loop_realizes (by decide) hconn
    (by decide)
  let orbit : loopGraph.Dart → loopRotation.Face := Quotient.mk _
  have hfix : ∀ d, loopRotation.faceNext d = d := by decide
  have hinj : Function.Injective orbit := by
    intro a b h
    have hs : loopRotation.faceNext.SameCycle a b := Quotient.exact h
    exact hs.eq_of_left (hfix a)
  have hsurj : Function.Surjective orbit := fun q =>
    Quotient.inductionOn q (fun d => ⟨d, rfl⟩)
  rw [Nat.card_congr ((Equiv.ofBijective orbit ⟨hinj, hsurj⟩).trans f).symm,
    Nat.card_eq_fintype_card]
  decide

-- Isolated declared points, including repeats, leave one region.
example : IsPathConnected (PolygonalDrawing.points [7, 7, 100]).supportᶜ :=
  PolygonalDrawing.isPathConnected_compl_support_of_edges_eq_nil rfl

-- A bridge's one incident germ at each endpoint realizes its singleton rotations.
private theorem bridge_realizes : (PolygonalDrawing.star 1).Realizes (starRotation 1) where
  nonzero := (PolygonalDrawing.star_isEmbedding 1).germ_ne_zero
  directions_injective := (PolygonalDrawing.star_isEmbedding 1).directions_injective
  clockwise := by
    intro a b _ hv _ hab _ _
    have h : ∀ a b : Dart (starGraph 1), a.vertex = b.vertex → a = b := by decide
    exact False.elim (hab (h a b hv))

-- Both sides of a bridge border the same component, which exhausts the complement.
example : ∃ face : Set ℂ,
    (∀ d : (starGraph 1).Dart, (PolygonalDrawing.star 1).IsSegmentSideComponent ⟨d.1, 0⟩
      (if d.2 then 1 else -1) face) ∧
    ∀ z ∉ (PolygonalDrawing.star 1).support,
      connectedComponentIn (PolygonalDrawing.star 1).supportᶜ z = face := by
  obtain ⟨f, hsurj, hside, _⟩ :=
    (PolygonalDrawing.star_isEmbedding 1).exists_face_map_complement
      bridge_realizes (starGraph_endpoints_declared 1) (by decide)
  let start : (starGraph 1).Dart := (⟨0, by decide⟩, false)
  have h : ∀ d : (starGraph 1).Dart, d = start ∨ d = (starRotation 1).faceNext start := by
    decide
  have horbit (d : (starGraph 1).Dart) :
      (Quotient.mk _ d : (starRotation 1).Face) = Quotient.mk _ start := by
    rcases h d with rfl | rfl
    · rfl
    · exact (starRotation 1).face_eq_next start
  refine ⟨(f (Quotient.mk _ start)).val, fun d => ?_, fun z hz => ?_⟩
  · rw [← horbit d]
    exact hside d 0
  · obtain ⟨F, hF⟩ := hsurj ⟨_, z, hz, rfl⟩
    obtain ⟨d, rfl⟩ := Quotient.exists_rep F
    exact (congrArg Subtype.val hF).symm.trans (congrArg (fun F => (f F).val) (horbit d))

private def bowed (upper : Bool) : Route where
  bends := 1
  point := fun i => if i.val = 0 then 0 else if i.val = 1
    then ⟨1, if upper then 1 else -1⟩ else 2

private theorem bowed_re (upper : Bool) (i : Fin (bowed upper).segments) (t : ℝ) :
    ((bowed upper).eval i t).re = (bowed upper).position i t := by
  fin_cases i <;> dsimp [Route.eval, Route.position, bowed] <;>
    norm_num [AffineMap.lineMap_apply_module, Complex.smul_re, smul_eq_mul]; ring

private theorem bowed_simple (upper : Bool) : (bowed upper).IsSimple := by
  intro i j s t _ _ h
  left
  rw [← bowed_re, ← bowed_re]
  exact congrArg Complex.re h

private abbrev digonGraph : Graph := ⟨[7, 100, 7], [(7, 100), (7, 100)]⟩

private def digonDrawing : PolygonalDrawing digonGraph where
  vertex := fun v => if v = 7 then 0 else 2
  route := fun e => bowed (decide (e.val = 0))
  endpoint_eq := by
    intro e b
    fin_cases e <;> cases b <;> rfl

private theorem digon_embedding : digonDrawing.IsEmbedding where
  vertices_injective := by
    intro u hu v hv h
    have hu' : u = 7 ∨ u = 100 := by simpa [or_assoc, or_left_comm, or_comm] using hu
    have hv' : v = 7 ∨ v = 100 := by simpa [or_assoc, or_left_comm, or_comm] using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · rfl
    · norm_num [digonDrawing] at h
    · norm_num [digonDrawing] at h
    · rfl
  simple := fun e => bowed_simple (decide (e.val = 0))
  vertex_contacts := by
    intro e i t _ v hv h
    have hr : (digonDrawing.route e).position i t = (digonDrawing.vertex v).re :=
      (bowed_re (decide (e.val = 0)) i t).symm.trans (congrArg Complex.re h)
    have hv' : v = 7 ∨ v = 100 := by simpa [or_assoc, or_left_comm, or_comm] using hv
    rcases hv' with rfl | rfl
    · refine ⟨false, ?_, ?_⟩
      · simpa [digonDrawing, Route.AtEnd] using hr
      · fin_cases e <;> rfl
    · refine ⟨true, ?_, ?_⟩
      · simpa [digonDrawing, Route.AtEnd, bowed, Route.segments] using hr
      · fin_cases e <;> rfl
  edge_contacts := by
    intro e f hef i j s t hs ht h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    fin_cases e <;> fin_cases f <;> try exact False.elim (hef rfl)
    all_goals
      fin_cases i <;> fin_cases j <;>
        dsimp [digonDrawing, Route.eval, bowed] at hr hi <;>
        norm_num [AffineMap.lineMap_apply_module, Complex.smul_re,
          Complex.smul_im, smul_eq_mul] at hr hi <;>
        first
        | (refine ⟨false, false, ?_, ?_, rfl⟩ <;>
            norm_num [Route.AtEnd, Route.position, digonDrawing, bowed] <;>
            linarith [hs.1, hs.2, ht.1, ht.2])
        | (refine ⟨true, true, ?_, ?_, rfl⟩ <;>
            norm_num [Route.AtEnd, Route.position, digonDrawing, bowed, Route.segments] <;>
            linarith [hs.1, hs.2, ht.1, ht.2])

private def digonRotation : RotationSystem digonGraph where
  rotate := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool)
  sameCycle_iff := by decide

-- Equal listed endpoint pairs remain two different edge routes and four different germs.
private theorem digon_realizes : digonDrawing.Realizes digonRotation := by
  refine ⟨digon_embedding.germ_ne_zero, digon_embedding.directions_injective, ?_⟩
  intro a b c hv hw hab hbc hac
  have h : ∀ a b c : Dart digonGraph, a.vertex = b.vertex → b.vertex = c.vertex →
      a = b ∨ b = c ∨ a = c := by decide
  rcases h a b c hv hw with h | h | h
  · exact False.elim (hab h)
  · exact False.elim (hbc h)
  · exact False.elim (hac h)

-- The upper and lower routes meet at a corner with distinct rays.
example : ∃ face : Set ℂ, digonDrawing.IsSegmentSideComponent ⟨0, 1⟩ (-1) face ∧
    digonDrawing.IsSegmentSideComponent ⟨1, 1⟩ 1 face := by
  obtain ⟨comp, hside, hnext⟩ :=
    digon_embedding.exists_dart_components digon_realizes (by decide)
  let incoming : Dart digonGraph := (0, false)
  let outgoing : Dart digonGraph := (1, true)
  have hstep : digonRotation.faceNext incoming = outgoing := by decide
  have hsame : comp outgoing = comp incoming := hstep ▸ hnext incoming
  exact ⟨comp incoming, hside incoming 1, hsame ▸ hside outgoing 1⟩

-- Loop germs are separated by the proved geometric contact argument.
example : loopDrawing.direction ((0 : Fin 1), false) ≠
    loopDrawing.direction ((0 : Fin 1), true) := by
  intro h
  have := loop_embedding.directions_injective ((0 : Fin 1), false) ((0 : Fin 1), true)
    (by rfl) h
  exact Bool.false_ne_true (congrArg Prod.snd this)

-- A local neighborhood is constructed internally, even at a repeated declared name.
example : ∃ ε > 0, ∀ e (i : Fin (loopDrawing.route e).segments) w,
    w ∈ Metric.ball (loopDrawing.vertex 7) ε →
    w ∈ segment ℝ ((loopDrawing.route e).point i.castSucc)
      ((loopDrawing.route e).point i.succ) →
      (i.val = 0 ∧ Dart.vertex (e, false) = 7) ∨
      (i.val + 1 = (loopDrawing.route e).segments ∧ Dart.vertex (e, true) = 7) :=
  loop_embedding.exists_vertex_ball 7 (by decide)

end CslibFrontierTests.PolygonalDrawing
