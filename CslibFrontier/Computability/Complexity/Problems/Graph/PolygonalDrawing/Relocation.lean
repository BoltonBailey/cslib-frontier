/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationGerms
public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Local relocation of an actual embedded vertex

`relocateVertex` keeps the graph and indexed edge occurrences. Its nonincident routes are
literal originals; incident routes retain their exterior and receive one spoke per incident
end. `IsEmbedding.exists_vertex_relocation_radius` chooses the restriction radius internally
and preserves embedding and literal clockwise order for every new center in its open ball.

This is original finite PL geometry. It supplies neither global frozen placement nor an
ambient transport, edge-vertex parity move, HT or query sufficiency. These remain open in
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091).
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Polygonal RotationSystem

private theorem relocatedRoute_endpoint {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) (e : Fin G.edges.length) (b : Bool) :
    (if Dart.vertex (e, false) ≠ v ∧ Dart.vertex (e, true) ≠ v then D.route e else
    restoreLast v v (Dart.vertex (e, true)) a a
      (restoreFirst v v (Dart.vertex (e, false)) a a (D.outsideRoute v ρ e))).endpoint b =
      Function.update D.vertex v a (Dart.vertex (e, b)) := by
  by_cases h : Dart.vertex (e, false) ≠ v ∧ Dart.vertex (e, true) ≠ v
  · cases b <;> simp [h, D.endpoint_eq, Function.update_of_ne]
  · rw [ite_eq_right h, endpoint_restoreLast]
    have hp := D.endpoint_outsideRoute v ρ e b
    have hf := endpoint_restoreFirst v v (Dart.vertex (e, false)) a a (D.outsideRoute v ρ e) b
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Route.endpoint,
      Function.update_apply] at hp hf ⊢ <;> grind

/-- Move one named vertex, keeping every nonincident route literally unchanged. Incident
routes keep the actual cut exterior and get a spoke at EACH incident end, including loops.
The constructor has no geometric validity premise; its preservation theorem chooses the radius. -/
@[expose] noncomputable def relocateVertex {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) : PolygonalDrawing G where
  vertex := Function.update D.vertex v a
  route := fun e => if Dart.vertex (e, false) ≠ v ∧ Dart.vertex (e, true) ≠ v then D.route e else
    restoreLast v v (Dart.vertex (e, true)) a a
      (restoreFirst v v (Dart.vertex (e, false)) a a (D.outsideRoute v ρ e))
  endpoint_eq := by exact relocatedRoute_endpoint D v ρ a

private noncomputable abbrev relocatedRoute {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) (e : Fin G.edges.length) : Route :=
  (D.relocateVertex v ρ a).route e

private theorem relocatedRoute_attachments {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) (e : Fin G.edges.length) :
    relocatedRoute D v ρ a e =
      restoreLast v v (Dart.vertex (e, true)) a a
        (restoreFirst v v (Dart.vertex (e, false)) a a (D.outsideRoute v ρ e)) := by
  simp only [relocatedRoute, relocateVertex]
  split_ifs with h
  · simp only [restoreFirst, restoreLast, ite_eq_right h.1, ite_eq_right h.2,
      outsideRoute, restrictionTime, Route.cutEnds]
    cases D.route e
    congr 1
    funext i
    split_ifs <;> simp [Route.eval, Route.segments] <;> grind
  · rfl

-- This actual-constructor classification records only the endpoint bridges needed below.
-- The ALL-real segment split itself is the existing attachment API.
private theorem relocated_cases {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) (e : Fin G.edges.length)
    (i : Fin (relocatedRoute D v ρ a e).segments) (t : ℝ) :
    (∃ j : Fin (D.outsideRoute v ρ e).segments,
      (relocatedRoute D v ρ a e).eval i t = (D.outsideRoute v ρ e).eval j t ∧
      ∀ b, (D.outsideRoute v ρ e).AtEnd j t b → Dart.vertex (e, b) ≠ v →
        (relocatedRoute D v ρ a e).AtEnd i t b) ∨
    (∃ b : Bool, Dart.vertex (e, b) = v ∧
      (relocatedRoute D v ρ a e).eval i t =
        AffineMap.lineMap a (D.cutPort ρ (e, b)) (Route.endTime b t) ∧
      (Route.endTime b t = 0 → (relocatedRoute D v ρ a e).AtEnd i t b)) := by
  let p := D.outsideRoute v ρ e
  let p₁ := restoreFirst v v (Dart.vertex (e, false)) a a p
  let p₂ := restoreLast v v (Dart.vertex (e, true)) a a p₁
  revert i
  rw [show relocatedRoute D v ρ a e = p₂ from relocatedRoute_attachments D v ρ a e]
  have hlast : ∀ i : Fin p₂.segments,
      (∃ j : Fin p₁.segments, p₂.eval i t = p₁.eval j t ∧ p₂.position i t = p₁.position j t) ∨
      (Dart.vertex (e, true) = v ∧ p₂.eval i t = AffineMap.lineMap p₁.finish a t ∧
        p₂.position i t = (p₁.segments : ℝ) + t) := by
    by_cases h₁ : Dart.vertex (e, true) = v
    · rw [show p₂ = p₁.append a by simp [p₂, restoreLast, h₁]]
      exact fun i => (Route.append_eval_cases p₁ a i t).imp_right (⟨h₁, ·⟩)
    · rw [show p₂ = p₁ by simp [p₂, restoreLast, h₁]]
      exact fun i => .inl ⟨i, rfl, rfl⟩
  have hfirst : ∀ j : Fin p₁.segments,
      (∃ k : Fin p.segments, p₁.eval j t = p.eval k t ∧
        p₁.position j t = (if Dart.vertex (e, false) = v then 1 else 0) + p.position k t) ∨
      (Dart.vertex (e, false) = v ∧ p₁.eval j t = AffineMap.lineMap a p.start t ∧
        p₁.position j t = t) := by
    by_cases h₀ : Dart.vertex (e, false) = v
    · rw [show p₁ = Route.prepend a p by simp [p₁, restoreFirst, h₀]]
      exact fun j => (Route.prepend_eval_cases a p j t).imp
        (fun ⟨k, he, hp⟩ => ⟨k, he, by simpa [h₀] using hp⟩) (⟨h₀, ·⟩)
    · rw [show p₁ = p by simp [p₁, restoreFirst, h₀]]
      exact fun j => .inl ⟨j, rfl, by simp [h₀]⟩
  intro i
  rcases hlast i with ⟨j, he₁, hp₁⟩ | ⟨h₁, he₁, hp₁⟩
  · rcases hfirst j with ⟨k, he₂, hp₂⟩ | ⟨h₀, he₂, hp₂⟩
    · refine Or.inl ⟨k, he₁.trans he₂, fun b hat hb => ?_⟩
      cases b <;>
        simp [Route.AtEnd, hp₁, hp₂, p₂, p₁, segments_restoreLast, segments_restoreFirst,
          attachmentCount, hb] at hat ⊢ <;> linarith
    · exact Or.inr ⟨false, h₀,
        (by
          simpa only [Route.endpoint, Route.endTime, Bool.false_eq_true, h₀, ↓reduceIte] using
            (he₁.trans he₂).trans
              (congrArg (AffineMap.lineMap a · t) (D.endpoint_outsideRoute v ρ e false))),
        fun ht => by simpa [Route.AtEnd, Route.endTime, hp₁, hp₂] using ht⟩
  · have hf := endpoint_restoreFirst v v (Dart.vertex (e, false)) a a p true
    have hp := D.endpoint_outsideRoute v ρ e true
    refine Or.inr ⟨true, h₁, ?_, fun ht => ?_⟩
    · simp only [Route.endpoint, h₁, ↓reduceIte] at hf hp
      rw [Route.endTime, ite_eq_left rfl, AffineMap.lineMap_apply_one_sub, ← hp, ← hf, he₁]
    · simp [Route.AtEnd, Route.endTime, hp₁, p₂, segments_restoreLast, attachmentCount, h₁] at ht ⊢
      linarith

private theorem relocated_simple {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (v : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcut : ∀ e (i : Fin (D.outsideRoute v ρ e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      (D.outsideRoute v ρ e).eval i t ∈ Metric.closedBall (D.vertex v) ρ →
        ∃ b, (D.outsideRoute v ρ e).AtEnd i t b ∧ Dart.vertex (e, b) = v ∧
          (D.outsideRoute v ρ e).eval i t = D.cutPort ρ (e, b))
    (hsimple : ∀ e, (D.outsideRoute v ρ e).IsSimple)
    {a : ℂ} (ha : a ∈ Metric.ball (D.vertex v) ρ) (e : Fin G.edges.length) :
    (relocatedRoute D v ρ a e).IsSimple := by
  rw [relocatedRoute_attachments]
  by_cases h₀ : Dart.vertex (e, false) = v <;> by_cases h₁ : Dart.vertex (e, true) = v <;>
    simp only [restoreLast, restoreFirst, h₀, h₁, ↓reduceIte]
  · exact hD.attach_outsideRoute_simple v hρ hcut ha ha e h₀ h₁ (hsimple e) fun s t hs ht heq =>
      fan_contact ha (Metric.mem_sphere.mpr (h₀ ▸ hD.dist_cutPort hρ.le (e, false)))
        (Metric.mem_sphere.mpr (h₁ ▸ hD.dist_cutPort hρ.le (e, true)))
        (fun h => Bool.false_ne_true (congrArg Prod.snd
          (hD.cutPort_injective hρ (e, false) (e, true) (h₀.trans h₁.symm) h))) hs ht heq
  · exact hD.prepend_outsideRoute_simple v hρ hcut ha e h₀ (hsimple e)
  · exact hD.append_outsideRoute_simple v hρ hcut ha e h₁ (hsimple e)
  · exact hsimple e

private theorem relocated_active_germ {G : Graph} (D : PolygonalDrawing G)
    (v : ℕ) (ρ : ℝ) (a : ℂ) (d : Dart G) (hd : d.vertex = v) :
    (D.relocateVertex v ρ a).germ d = D.cutPort ρ d - a := by
  rcases d with ⟨e, _ | _⟩
  · simpa only [germ, relocatedRoute_attachments, germ_restoreLast_false, restoreFirst, hd,
      Route.germ_prepend, Route.endpoint, Bool.false_eq_true, ↓reduceIte] using
      congrArg (· - a) (D.endpoint_outsideRoute v ρ e false)
  · have hp := D.endpoint_outsideRoute v ρ e true
    have hf := endpoint_restoreFirst v v (Dart.vertex (e, false)) a a (D.outsideRoute v ρ e) true
    simp only [germ, relocatedRoute_attachments, restoreLast, hd, Route.germ_append,
      Route.endpoint, ↓reduceIte] at hp hf ⊢
    rw [hf, hp]

private theorem relocated_inactive_germ {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (v : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hlen : ∀ d : Dart G, d.vertex = v → 3 * ρ < ‖D.germ d‖)
    (a : ℂ) (d : Dart G) (hd : d.vertex ≠ v) :
    ∃ c : ℝ, 0 < c ∧ (D.relocateVertex v ρ a).germ d = c • D.germ d := by
  rcases d with ⟨e, b⟩
  obtain ⟨h₀, h₁, hsum⟩ := hD.restrictionTime_bounds v hρ hlen e
  refine ⟨_, sub_pos.mpr ((D.route e).cut_bounds h₀ h₁ hsum ((D.route e).endSegment b)).2.1, ?_⟩
  cases b
  · simpa only [germ, relocatedRoute_attachments, germ_restoreLast_false, restoreFirst, hd,
      ↓reduceIte, outsideRoute] using (D.route e).germ_cutEnds _ _ false
  · simpa only [germ, relocatedRoute_attachments, restoreLast, hd, ↓reduceIte,
      germ_restoreFirst_true, outsideRoute] using (D.route e).germ_cutEnds _ _ true

private theorem relocated_edge_contacts {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (v : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hlen : ∀ d : Dart G, d.vertex = v → 3 * ρ < ‖D.germ d‖)
    (hcut : ∀ e (i : Fin (D.outsideRoute v ρ e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      (D.outsideRoute v ρ e).eval i t ∈ Metric.closedBall (D.vertex v) ρ →
        ∃ b, (D.outsideRoute v ρ e).AtEnd i t b ∧ Dart.vertex (e, b) = v ∧
          (D.outsideRoute v ρ e).eval i t = D.cutPort ρ (e, b))
    {a : ℂ} (ha : a ∈ Metric.ball (D.vertex v) ρ)
    (e f : Fin G.edges.length) (hef : e ≠ f)
    (i : Fin (relocatedRoute D v ρ a e).segments)
    (j : Fin (relocatedRoute D v ρ a f).segments) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : (relocatedRoute D v ρ a e).eval i s = (relocatedRoute D v ρ a f).eval j t) :
    ∃ b c, (relocatedRoute D v ρ a e).AtEnd i s b ∧
      (relocatedRoute D v ρ a f).AtEnd j t c ∧ Dart.vertex (e, b) = Dart.vertex (f, c) := by
  rcases relocated_cases D v ρ a e i s with ⟨k, hek, hat⟩ | ⟨b, hb, heb, hat⟩ <;>
    rcases relocated_cases D v ρ a f j t with ⟨l, hfl, hat'⟩ | ⟨c, hc, hfc, hat'⟩
  · obtain ⟨b, c, hb, hc, hv⟩ := hD.outsideRoute_edge_contacts v hρ hlen
      e f hef k l hs ht (by grind)
    have hne : Dart.vertex (e, b) ≠ v := fun hactive => by
      have he := (D.outsideRoute v ρ e).at_eq_endpoint k hs b hb
      have hf := (D.outsideRoute v ρ f).at_eq_endpoint l ht c hc
      simp only [D.endpoint_outsideRoute, hactive, hv.symm.trans hactive, ↓reduceIte] at he hf
      exact hef (congrArg Prod.fst (hD.cutPort_injective hρ (e, b) (f, c) hv (by grind)))
    exact ⟨b, c, hat b hb hne, hat' c hc (by grind), hv⟩
  · let ⟨_, _, hmatch, _⟩ := hD.spoke_outsideRoute_contact v hρ hcut ha
      (f, c) hc e k (Route.endTime_mem c ht) hs (by grind)
    exact (hef (congrArg Prod.fst hmatch).symm).elim
  · let ⟨_, _, hmatch, _⟩ := hD.spoke_outsideRoute_contact v hρ hcut ha
      (e, b) hb f l (Route.endTime_mem b hs) ht (by grind)
    exact (hef (congrArg Prod.fst hmatch)).elim
  · obtain ⟨hs0, ht0⟩ := fan_contact ha
      (Metric.mem_sphere.mpr (hb ▸ hD.dist_cutPort hρ.le (e, b)))
      (Metric.mem_sphere.mpr (hc ▸ hD.dist_cutPort hρ.le (f, c)))
      (fun h => hef (congrArg Prod.fst
        (hD.cutPort_injective hρ (e, b) (f, c) (hb.trans hc.symm) h)))
      (Route.endTime_mem b hs) (Route.endTime_mem c ht) (by grind)
    exact ⟨b, c, hat hs0, hat' ht0, hb.trans hc.symm⟩

private theorem relocated_vertex_contacts {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (v : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hlen : ∀ d : Dart G, d.vertex = v → 3 * ρ < ‖D.germ d‖)
    (hpoints : ∀ w ∈ G.vertices, D.vertex w ∈ Metric.closedBall (D.vertex v) ρ → w = v)
    (hcut : ∀ e (i : Fin (D.outsideRoute v ρ e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      (D.outsideRoute v ρ e).eval i t ∈ Metric.closedBall (D.vertex v) ρ →
        ∃ b, (D.outsideRoute v ρ e).AtEnd i t b ∧ Dart.vertex (e, b) = v ∧
          (D.outsideRoute v ρ e).eval i t = D.cutPort ρ (e, b))
    {a : ℂ} (ha : a ∈ Metric.ball (D.vertex v) ρ)
    (e : Fin G.edges.length) (i : Fin (relocatedRoute D v ρ a e).segments)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (w : ℕ) (hw : w ∈ G.vertices)
    (heq : (relocatedRoute D v ρ a e).eval i t = Function.update D.vertex v a w) :
    ∃ b, (relocatedRoute D v ρ a e).AtEnd i t b ∧ Dart.vertex (e, b) = w := by
  rcases relocated_cases D v ρ a e i t with ⟨j, hej, hat⟩ | ⟨b, hb, heb, hat⟩
  · have hwv : w ≠ v := fun h => hD.outsideRoute_not_mem_ball v hρ hcut e j ht
      (by simpa [h, ← hej, heq] using ha)
    obtain ⟨b, hb, hv⟩ := hD.outsideRoute_vertex_contacts v hρ hlen e j ht w hw
      (by simpa [Function.update_of_ne hwv, ← hej] using heq)
    exact ⟨b, hat b hb (by grind), hv⟩
  · have hsphere := Metric.mem_sphere.mpr (hb ▸ hD.dist_cutPort hρ.le (e, b))
    obtain rfl : w = v := by_contra fun hne => hne (hpoints w hw (by
      simpa only [← heb, heq, Function.update_of_ne hne] using
        (convex_closedBall (D.vertex v) ρ).lineMap_mem (Metric.ball_subset_closedBall ha)
          (Metric.sphere_subset_closedBall hsphere) (Route.endTime_mem b ht)))
    exact ⟨b, hat (AffineMap.lineMap_injective ℝ
      (fun h : a = D.cutPort ρ (e, b) =>
        Set.disjoint_left.mp Metric.sphere_disjoint_ball hsphere (h ▸ ha))
      (by simpa [← heb] using heq)), hb⟩

/-- Every interior relocation in an internally chosen ball is an embedding on the SAME
indexed graph. Moved germs are the actual new spokes, inactive germs change only by a positive
real factor, and the literal clockwise order of every distinct same-vertex triple is preserved.
This is local relocation, not global frozen placement, an ambient extension or a parity move. -/
theorem IsEmbedding.exists_vertex_relocation_radius {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (v : ℕ) (hv : v ∈ G.vertices) :
    ∃ ρ > 0, ∀ a ∈ Metric.ball (D.vertex v) ρ,
      (D.relocateVertex v ρ a).IsEmbedding ∧
      (∀ d : Dart G, d.vertex = v →
        (D.relocateVertex v ρ a).germ d = D.cutPort ρ d - a) ∧
      (∀ d : Dart G, d.vertex ≠ v → ∃ c : ℝ, 0 < c ∧
        (D.relocateVertex v ρ a).germ d = c • D.germ d) ∧
      (∀ x y z : Dart G, x.vertex = y.vertex → y.vertex = z.vertex →
        x ≠ y → y ≠ z → x ≠ z →
        (sbtw ((D.relocateVertex v ρ a).direction z)
          ((D.relocateVertex v ρ a).direction y) ((D.relocateVertex v ρ a).direction x) ↔
          sbtw (D.direction z) (D.direction y) (D.direction x))) := by
  obtain ⟨ρ, hρ, hpoints, hlocal, hlen⟩ := hD.exists_restriction_radius v hv
  let hcut e i t := hD.outsideRoute_ball_contact v hρ hlen hlocal e i (u := t)
  refine ⟨ρ, hρ, fun a ha => ⟨⟨?_,
      relocated_simple hD v hρ hcut (fun e => hD.outsideRoute_simple v hρ hlen e) ha,
      relocated_vertex_contacts hD v hρ hlen hpoints hcut ha,
      relocated_edge_contacts hD v hρ hlen hcut ha⟩,
    relocated_active_germ D v ρ a, relocated_inactive_germ hD v hρ hlen a, ?_⟩⟩
  · intro x hx y hy heq
    by_cases hxv : x = v <;> by_cases hyv : y = v <;>
      simp only [relocateVertex, Function.update_apply, hxv, hyv, ↓reduceIte] at heq
    · exact hxv.trans hyv.symm
    · exact (hyv (hpoints y hy (heq ▸ Metric.ball_subset_closedBall ha))).elim
    · exact (hxv (hpoints x hx (heq.symm ▸ Metric.ball_subset_closedBall ha))).elim
    · exact hD.vertices_injective hx hy heq
  · intro x y z hxy hyz hnxy hnyz hnxz
    by_cases hx : x.vertex = v
    · have hdir {d : Dart G} (hd : d.vertex = v) :
          (D.relocateVertex v ρ a).direction d = ((D.cutPort ρ d - a).arg : Real.Angle) ∧
          ((D.cutPort ρ d - D.vertex v).arg : Real.Angle) = D.direction d :=
        ⟨by rw [direction, relocated_active_germ D v ρ a d hd],
         by simp only [← hd, D.arg_cutPort_sub hρ d (hD.germ_ne_zero d), direction]⟩
      have hmem {d : Dart G} (hd : d.vertex = v) :=
        Metric.mem_sphere.mpr (hd ▸ hD.dist_cutPort hρ.le d)
      have hports {d e : Dart G} (hde : d.vertex = e.vertex) (hne : d ≠ e) :=
        fun h => hne (hD.cutPort_injective hρ d e hde h)
      simpa only [hdir hx, hdir (hxy.symm.trans hx), hdir ((hxy.trans hyz).symm.trans hx)] using
        sbtw_arg_sub_iff_of_mem_ball ha (Metric.mem_ball_self hρ)
          (hmem ((hxy.trans hyz).symm.trans hx)) (hmem (hxy.symm.trans hx)) (hmem hx)
          (hports hyz.symm hnyz.symm) (hports hxy.symm hnxy.symm)
          (hports (hxy.trans hyz).symm hnxz.symm)
    · have hdir {d : Dart G} (hd : d.vertex ≠ v) :
          (D.relocateVertex v ρ a).direction d = D.direction d :=
        let ⟨c, hc, hg⟩ := relocated_inactive_germ hD v hρ hlen a d hd
        by simp only [direction, hg, Complex.real_smul, Complex.arg_ofReal_mul hc _]
      rw [hdir hx, hdir (by grind), hdir (by grind)]

end Cslib.Complexity.Graph.PolygonalDrawing
