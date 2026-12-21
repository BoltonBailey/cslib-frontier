/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Foundations.Geometry.ArcStar
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Topology.ClosedBallSeparation
import CslibFrontier.Foundations.Topology.FirstContact
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Subpath

/-!
# Complement components under radial cuts

In each drawing, a contractible star of incident end arcs covers the support
near each vertex. The stars of the original drawing and those of its radial
replacement let complement components reach the shared exterior. Joining the
same pairs of exterior points then identifies the original and cut components,
including their frontiers near a protected set. For sufficiently small disk cuts,
the incident edge prefixes also give the same clockwise rotation.

## Main results

* `IsEmbedding.exists_cut_complement_escape_radius` gives one positive bound on
  the cut radii and vertex disk radii. For any cuts and vertex disk within that
  bound, every point of the cut complement in the closed disk can reach its
  bounding circle while staying in the cut complement inside the disk.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Bornology Metric RotationSystem Set
open Cslib.ForMathlib.IsOpen (exists_componentEquiv_of_shared_points)
open Cslib.ForMathlib.Metric (radius_lt_of_closedBall_subset_ball)

variable {G : Graph} {D : ContinuousDrawing G}

private noncomputable def endTime (side : Bool) (t : ℝ) : ℝ :=
  if side then 1 - t / 3 else t / 3

private theorem endTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool) :
    endTime side t ∈ Icc 0 1 := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem endTime_mem_interior (t : unitInterval) (ht : t ≠ 0) (side : Bool) :
    endTime side t ∈ Ioo 0 1 := by
  have hpos : 0 < (t : ℝ) := t.property.1.lt_of_ne fun hz => ht (Subtype.ext hz.symm)
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [t.property.2]

private noncomputable def endArc {v : ℕ} (d : {d : G.Dart // d.vertex = v}) :
    Path (D.vertex v) ((D.route d.val.1).extend (endTime d.val.2 1)) :=
  Path.ofLine (f := fun t => (D.route d.val.1).extend (endTime d.val.2 t))
    ((D.route d.val.1).continuous_extend.comp
      (by unfold endTime; split <;> fun_prop)).continuousOn
    (by
      have he := congrArg D.vertex d.property
      obtain ⟨⟨e, side⟩, hd⟩ := d
      cases side
      · change (D.route e).extend (0 / 3) = D.vertex v
        rw [zero_div, Path.extend_zero]
        exact he
      · change (D.route e).extend (1 - 0 / 3) = D.vertex v
        rw [zero_div, sub_zero, Path.extend_one]
        exact he)
    rfl

private theorem endArc_injective (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) : Function.Injective (endArc (D := D) d) := by
  intro t u he
  by_cases ht : t = 0
  · exact ht.trans (by_contra fun hu =>
      h.vertex_contacts d.val.1 _ (endTime_mem_interior u hu _) v hv
        (he.symm.trans (ht ▸ (endArc (D := D) d).source))).symm
  by_cases hu : u = 0
  · exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior t ht _) v hv
      (he.trans (hu ▸ (endArc (D := D) d).source))).elim
  have htime := h.simple d.val.1 (endTime_mem_interior t ht d.val.2)
    (endTime_mem_interior u hu d.val.2) he
  exact Subtype.ext (by
    cases hs : d.val.2 <;> simp only [endTime, hs, Bool.false_eq_true, ↓reduceIte] at htime <;>
      linarith)

private theorem endArc_avoids_center (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) {t : unitInterval} (ht : t ≠ 0) :
    endArc (D := D) d t ≠ D.vertex v :=
  fun he => ht (endArc_injective h hv d (he.trans (endArc d).source.symm))

private theorem endArc_meet (h : D.IsEmbedding) {v : ℕ}
    (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
    (he : endArc (D := D) d t = endArc (D := D) e u) :
    endArc (D := D) d t = D.vertex v := by
  by_cases ht : t = 0
  · exact ht ▸ (endArc d).source
  by_cases hu : u = 0
  · exact he.trans (hu ▸ (endArc e).source)
  have hsame : d.val.1 = e.val.1 := by_contra fun hne' =>
    h.edge_contacts _ _ hne' _ _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) he
  have hp : (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route d.val.1).extend (endTime e.val.2 u) := by
    change (D.route d.val.1).extend _ = (D.route e.val.1).extend _ at he
    rwa [← hsame] at he
  have htime := h.simple _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) hp
  exact (hne (Subtype.ext (Prod.ext hsame (by
    cases hs : d.val.2 <;> cases hr : e.val.2 <;>
      simp only [endTime, hs, hr, Bool.false_eq_true, ↓reduceIte] at htime <;>
      first | rfl | linarith [t.property.2, u.property.2])))).elim

private theorem endArc_mem_support {v : ℕ} (d : {d : G.Dart // d.vertex = v}) (t : unitInterval) :
    endArc (D := D) d t ∈ D.support :=
  Or.inr (mem_iUnion.mpr ⟨d.val.1, endTime d.val.2 t, endTime_mem t.property _, rfl⟩)

private theorem IsEmbedding.endArcs_disjoint_with_access (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {a b : {d : G.Dart // d.vertex = v}} (hab : a ≠ b)
    {x : ℂ} (p : Path (D.vertex v) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    let ends : Fin 3 → ℂ := fun
      | 0 => (D.route a.val.1).extend (endTime a.val.2 1)
      | 1 => x
      | 2 => (D.route b.val.1).extend (endTime b.val.2 1)
    let paths : ∀ i, Path (D.vertex v) (ends i) := fun
      | 0 => endArc (D := D) a
      | 1 => p
      | 2 => endArc (D := D) b
    ∀ i j : Fin 3, i ≠ j → ∀ t u : unitInterval, t ≠ 0 → u ≠ 0 → paths i t ≠ paths j u := by
  intro ends paths i j hij t u ht hu he
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij
  · exact hp u hu (he ▸ endArc_mem_support a t)
  · exact endArc_avoids_center h hv a ht (endArc_meet h a b hab t u he)
  · exact hp t ht (he.symm ▸ endArc_mem_support a u)
  · exact hp t ht (he.symm ▸ endArc_mem_support b u)
  · exact endArc_avoids_center h hv b ht (endArc_meet h b a hab.symm t u he)
  · exact hp u hu (he ▸ endArc_mem_support b t)

private theorem exists_stable_path_contact_order {z : ℂ} {x : Fin 3 → ℂ}
    (p : ∀ i, Path z (x i))
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ δ > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → r < δ → 0 < R → R < δ →
      ∀ (s t : Fin 3 → unitInterval),
        (∀ i, dist (p i (s i)) z = r) →
        (∀ i (u : unitInterval), s i < u → r < dist (p i u) z) →
        (∀ i, dist (p i (t i)) z = R) →
        (∀ i (u : unitInterval), t i < u → R < dist (p i u) z) →
        (sbtw ((p 0 (s 0) - z).arg : Real.Angle) ((p 1 (s 1) - z).arg : Real.Angle)
          ((p 2 (s 2) - z).arg : Real.Angle) ↔
        sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
          ((p 2 (t 2) - z).arg : Real.Angle)) := by
  let A (i : Fin 3) := ((p i).map (continuous_id.sub continuous_const)).cast (sub_self z).symm rfl
  have hne (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : A i t ≠ 0 := sub_ne_zero.mpr (hnz i t ht)
  obtain ⟨R, hR, hfar⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ))
    (fun i => norm_pos_iff.mpr (hne i 1 one_ne_zero))
  obtain ⟨δ, _, hδ, _, hstable⟩ := Cslib.Polygonal.exists_stable_sbtw_last_contacts A hR
    (fun i => by simpa only [zero_add, Path.target] using hfar i) hne
    (fun i j hij s t hs ht he => hdisj i j hij s t hs ht (sub_left_injective he))
  refine ⟨δ, hδ, fun hr hsmall hR hsmall' s t hs hpostS ht hpostT => ?_⟩
  exact (hstable hr hsmall s (fun i => (dist_eq_norm _ _).symm.trans (hs i))
    (fun i u hu => (hpostS i u hu).trans_eq (dist_eq_norm _ _))).trans
    (hstable hR hsmall' t (fun i => (dist_eq_norm _ _).symm.trans (ht i))
      (fun i u hu => (hpostT i u hu).trans_eq (dist_eq_norm _ _))).symm

private theorem DiskCuts.exists_endArc_last_contact (cuts : D.DiskCuts) {v : ℕ}
    (hv : v ∈ G.vertices) (d : {d : G.Dart // d.vertex = v}) :
    ∃ t : unitInterval, endArc (D := D) d t = cuts.contact d.val ∧
      dist (endArc (D := D) d t) (D.vertex v) = cuts.radius v ∧
      (∀ u : unitInterval, t < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v)) ∧
      (∀ u : unitInterval, t ≤ u →
        endArc (D := cuts.toContinuousDrawing) d u = endArc (D := D) d u) ∧
      ∀ u : unitInterval, u ≤ t →
        endArc (D := cuts.toContinuousDrawing) d u ∈ cuts.radialSegment d.val := by
  let t : unitInterval :=
    ⟨if d.val.2 then 3 * (1 - cuts.finish d.val.1) else 3 * cuts.start d.val.1,
      by split <;> linarith [(cuts.finish_mem d.val.1).2, (cuts.start_mem d.val.1).1],
      by split <;> linarith [(cuts.finish_mem d.val.1).1, (cuts.start_mem d.val.1).2]⟩
  have he : endArc (D := D) d t = cuts.contact d.val := congrArg (D.route d.val.1).extend (by
    cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] <;> ring)
  refine ⟨t, he, by
      rw [he]
      simpa only [d.property] using Metric.mem_sphere.mp (cuts.contact_mem_sphere d.val),
    fun u hu => lt_of_not_ge fun hle => cuts.outside d.val.1 _ (by
      have h : (t : ℝ) < u := hu
      cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        constructor <;>
        linarith [u.property.2, (cuts.start_mem d.val.1).2, (cuts.finish_mem d.val.1).1])
      v hv (mem_closedBall.mpr hle),
    fun u hu => cuts.toContinuousDrawing_extend_eq_of_mem_trimmed d.val.1 (by
      have h : (t : ℝ) ≤ u := hu
      cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        constructor <;>
        linarith [u.property.2, (cuts.start_mem d.val.1).2, (cuts.finish_mem d.val.1).1]),
    fun u hu => cuts.toContinuousDrawing_extend_mem_radialSegment d.val (by
      have h : (u : ℝ) ≤ t := hu
      cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        constructor <;> linarith [u.property.1])⟩

/-- A path from an embedded vertex into the complement has a stable angular
position relative to any two distinct outgoing darts at sufficiently small
last-contact circles. -/
theorem IsEmbedding.exists_stable_access_contact_order (h : D.IsEmbedding)
    {a b : G.Dart} (ha : a.vertex ∈ G.vertices) (hab : a.vertex = b.vertex) (hne : a ≠ b)
    {x : ℂ} (p : Path (D.vertex a.vertex) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      ∀ s t : unitInterval,
        p s ∈ sphere (D.vertex a.vertex) (P.radius a.vertex) →
        (∀ u : unitInterval, s < u → P.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        p t ∈ sphere (D.vertex a.vertex) (Q.radius a.vertex) →
        (∀ u : unitInterval, t < u → Q.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        (sbtw (P.direction a) ((p s - D.vertex a.vertex).arg : Real.Angle) (P.direction b) ↔
          sbtw (Q.direction a) ((p t - D.vertex a.vertex).arg : Real.Angle) (Q.direction b)) := by
  let v := a.vertex
  let da : {d : G.Dart // d.vertex = v} := ⟨a, rfl⟩
  let db : {d : G.Dart // d.vertex = v} := ⟨b, hab.symm⟩
  let q : ∀ i : Fin 3, Path (D.vertex v) (match i with
      | 0 => (D.route a.1).extend (endTime a.2 1) | 1 => x
      | 2 => (D.route b.1).extend (endTime b.2 1)) := fun
    | 0 => endArc (D := D) da | 1 => p | 2 => endArc (D := D) db
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order q
    (fun | 0 => fun _ ht => endArc_avoids_center h ha da ht
         | 1 => fun t ht he => hp t ht (he.symm ▸ Or.inl ⟨v, ha, rfl⟩)
         | 2 => fun _ ht => endArc_avoids_center h ha db ht)
    (h.endArcs_disjoint_with_access ha (a := da) (b := db)
      (fun he => hne (congrArg Subtype.val he)) p hp)
  refine ⟨δ, hδ, fun P Q hP hQ s t hs hpostS ht hpostT => ?_⟩
  obtain ⟨sa, hsa, hdA, hA, _, _⟩ := P.exists_endArc_last_contact ha da
  obtain ⟨sb, hsb, hdB, hB, _, _⟩ := P.exists_endArc_last_contact ha db
  obtain ⟨ta, hta, hdA', hA', _, _⟩ := Q.exists_endArc_last_contact ha da
  obtain ⟨tb, htb, hdB', hB', _, _⟩ := Q.exists_endArc_last_contact ha db
  simpa only [q, hsa, hsb, hta, htb, DiskCuts.direction, ← hab, v] using
    hstable (P.radius_pos _ ha) hP (Q.radius_pos _ ha) hQ
      (fun | 0 => sa | 1 => s | 2 => sb) (fun | 0 => ta | 1 => t | 2 => tb)
      (fun | 0 => hdA | 1 => mem_sphere.mp hs | 2 => hdB)
      (fun | 0 => hA | 1 => hpostS | 2 => hB)
      (fun | 0 => hdA' | 1 => mem_sphere.mp ht | 2 => hdB')
      (fun | 0 => hA' | 1 => hpostT | 2 => hB')

/-- The rotation read from the last contacts of an embedded drawing is fixed for
all sufficiently small choices of vertex disks. Such cuts exist, and their
common rotation has numerical genus zero. -/
theorem IsEmbedding.exists_stable_diskCuts_rotation (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (ε : ℝ) (r : RotationSystem G), 0 < ε ∧ r.NumericalGenusZero ∧
      (∃ P : D.DiskCuts, ∀ v ∈ G.vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r := by
  let T := {p : G.Dart × G.Dart × G.Dart //
    p.1.vertex = p.2.1.vertex ∧ p.1.vertex = p.2.2.vertex ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  have htriple (t : T) : ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts),
      P.radius t.val.1.vertex < δ → Q.radius t.val.1.vertex < δ →
      (sbtw (P.direction t.val.1) (P.direction t.val.2.1) (P.direction t.val.2.2) ↔
        sbtw (Q.direction t.val.1) (Q.direction t.val.2.1) (Q.direction t.val.2.2)) := by
    obtain ⟨⟨a, b, c⟩, hab, hac, hnab, hnac, hnbc⟩ := t
    have ha := vertex_mem hG a
    let d : Fin 3 → {x : G.Dart // x.vertex = a.vertex} := fun
      | 0 => ⟨a, rfl⟩ | 1 => ⟨b, hab.symm⟩ | 2 => ⟨c, hac.symm⟩
    have hd : Function.Injective d := fun i j he => by
      fin_cases i <;> fin_cases j <;> simp only [d, Subtype.mk.injEq] at he <;> grind
    obtain ⟨δ, hδ, hst⟩ := exists_stable_path_contact_order (fun i => endArc (D := D) (d i))
      (fun i _ ht => endArc_avoids_center h ha (d i) ht)
      (fun i j hij s _ hs _ he =>
        endArc_avoids_center h ha (d i) hs (endArc_meet h (d i) (d j) (hd.ne hij) s _ he))
    choose time hpoint hnorm hpost _ _ using fun (P : D.DiskCuts) (i : Fin 3) =>
      P.exists_endArc_last_contact ha (d i)
    refine ⟨δ, hδ, fun P Q hp hq => ?_⟩
    have he := hst (P.radius_pos _ ha) hp (Q.radius_pos _ ha) hq (time P) (time Q)
      (hnorm P) (hpost P) (hnorm Q) (hpost Q)
    simp only [hpoint] at he
    simpa only [d, DiskCuts.direction, ← hab, ← hac] using he
  choose radius hpos hstable using htriple
  obtain ⟨ε, hε₀, hbound⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  obtain ⟨P, hP, _, _⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG
    (fun v => ball (D.vertex v) ε) (fun _ => isOpen_ball) (fun v _ => mem_ball_self hε₀)
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : P.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε₀.le (hP v hv)
  obtain ⟨r, hr, hPr⟩ := P.exists_rotation h hG
  refine ⟨ε, r, hε₀, hr, ⟨P, hsmall⟩, fun Q hQ a b c hab hbc hneab hnebc hneac => ?_⟩
  let t : T := ⟨(c, b, a), hbc.symm, (hab.trans hbc).symm, hnebc.symm, hneac.symm, hneab.symm⟩
  have hδ : ε < radius t := by simpa only [zero_add] using hbound t
  exact (hstable t P Q ((hsmall _ (vertex_mem hG c)).trans hδ)
    ((hQ _ (vertex_mem hG c)).trans hδ)).symm.trans (hPr a b c hab hbc hneab hnebc hneac)

private theorem extend_mem_endArc_image {v : ℕ} {e : Fin G.edges.length} {t : ℝ}
    (ht : t ∈ Icc 0 1) (side : Bool) (he : G.edgeEndpoint e side = v) (s : unitInterval)
    (hnear : if side then endTime side s ≤ t else t ≤ endTime side s) :
    (D.route e).extend t ∈ endArc (D := D) (⟨(e, side), he⟩ : {d : G.Dart // d.vertex = v}) ''
      Iic s := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] at hnear
  · exact ⟨⟨3 * t, by linarith [ht.1], by linarith [s.property.2]⟩,
      show 3 * t ≤ s by linarith, congrArg (D.route e).extend
        (by simp only [endTime, Bool.false_eq_true, ↓reduceIte]; ring)⟩
  · exact ⟨⟨3 * (1 - t), by linarith [ht.2], by linarith [s.property.2]⟩,
      show 3 * (1 - t) ≤ s by linarith, congrArg (D.route e).extend
        (by simp only [endTime, ↓reduceIte]; ring)⟩

private theorem IsEmbedding.isCompact_contractible_endArc_star (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) :
    let A := insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d))
    IsCompact A ∧ ContractibleSpace ↥A ∧ A ⊆ D.support := by
  let p := fun d : {d : G.Dart // d.vertex = v} => endArc (D := D) d
  refine ⟨(isCompact_iUnion fun d => isCompact_range (p d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths p (endArc_injective h hv) (endArc_meet h), ?_⟩
  rintro z (rfl | hz)
  · exact Or.inl ⟨v, hv, rfl⟩
  · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
    exact endArc_mem_support d t

private theorem local_support_subset_endArcStar {v : ℕ} {R : ℝ}
    (hcenter : ∀ w ∈ G.vertices, D.vertex w ∈ closedBall (D.vertex v) R → w = v)
    (hlocal : ∀ e (t : ℝ), t ∈ Icc 0 1 →
      (D.route e).extend t ∈ closedBall (D.vertex v) R →
      (G.edgeEndpoint e false = v ∧ t ≤ 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 ≤ t)) :
    D.support ∩ closedBall (D.vertex v) R ⊆
      insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d)) := by
  rintro z ⟨⟨w, hw, rfl⟩ | he, hball⟩
  · exact hcenter w hw hball ▸ mem_insert _ _
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
    refine mem_insert_of_mem _ ?_
    rcases hlocal e t ht hball with ⟨he, htime⟩ | ⟨he, htime⟩
    · exact mem_iUnion.mpr ⟨⟨(e, false), he⟩, image_subset_range _ _
        (extend_mem_endArc_image ht false he 1 htime)⟩
    · exact mem_iUnion.mpr ⟨⟨(e, true), he⟩, image_subset_range _ _
        (extend_mem_endArc_image ht true he 1 (show 1 - (1 : ℝ) / 3 ≤ t by linarith))⟩

private theorem vertex_eq_of_mem_closedBall {R : ℕ → ℝ}
    (hpos : ∀ w ∈ G.vertices, 0 < R w)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (closedBall (D.vertex v) (R v)) (closedBall (D.vertex w) (R w)))
    {v w : ℕ} (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
    (hball : D.vertex w ∈ closedBall (D.vertex v) (R v)) : w = v :=
  by_contra fun hne => Set.disjoint_left.mp (hdisj w hw v hv hne)
    (mem_closedBall_self (hpos w hw).le) hball

private theorem DiskCuts.exists_local_endArcStar_cover (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {R : ℕ → ℝ}
    (hpos : ∀ w ∈ G.vertices, 0 < R w)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (closedBall (D.vertex v) (R v)) (closedBall (D.vertex w) (R w)))
    (hsmall : ∀ w ∈ G.vertices, cuts.radius w ≤ R w) {v : ℕ} (hv : v ∈ G.vertices) {r : ℝ}
    (hr : r ≤ R v)
    (hlocal : ∀ e (t : ℝ), t ∈ Icc 0 1 →
      (D.route e).extend t ∈ closedBall (D.vertex v) (R v) →
      (G.edgeEndpoint e false = v ∧ t < 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 < t)) :
    ∃ B : Set ℂ, IsBounded B ∧ IsPathConnected Bᶜ ∧ B ⊆ cuts.support ∧
      cuts.support ∩ closedBall (D.vertex v) r ⊆ B := by
  obtain ⟨hcompact, _, hsub⟩ :=
    (cuts.toContinuousDrawing_isEmbedding h hG).isCompact_contractible_endArc_star hv
  refine ⟨_, hcompact.isBounded, isPathConnected_compl_of_compact_contractible hcompact,
    cuts.toContinuousDrawing_support ▸ hsub, fun _ hx => ?_⟩
  refine local_support_subset_endArcStar (D := cuts.toContinuousDrawing)
    (fun w hw => vertex_eq_of_mem_closedBall hpos hdisj hv hw) (fun e t ht hball => ?_)
    ⟨cuts.toContinuousDrawing_support.symm ▸ hx.1, closedBall_subset_closedBall hr hx.2⟩
  have hvertex (d : G.Dart) (hradial : (cuts.toContinuousDrawing.route e).extend t ∈
      cuts.radialSegment d) : d.vertex = v := by_contra fun hne =>
    Set.disjoint_left.mp (hdisj d.vertex (vertex_mem hG d) v hv hne)
      (closedBall_subset_closedBall (hsmall _ (vertex_mem hG d))
        (cuts.radialSegment_subset_disk d (vertex_mem hG d) hradial)) hball
  by_cases hstart : t ≤ cuts.start e
  · exact Or.inl ⟨hvertex (e, false)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, false) ⟨ht.1, hstart⟩),
      hstart.trans (cuts.start_mem e).2.le⟩
  by_cases hfinish : cuts.finish e ≤ t
  · exact Or.inr ⟨hvertex (e, true)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, true) ⟨hfinish, ht.2⟩),
      (cuts.finish_mem e).1.le.trans hfinish⟩
  exact (hlocal e t ht (cuts.toContinuousDrawing_extend_eq_of_mem_trimmed e
    ⟨le_of_not_ge hstart, le_of_not_ge hfinish⟩ ▸ hball)).imp
    (fun hh => ⟨hh.1, hh.2.le⟩) (fun hh => ⟨hh.1, hh.2.le⟩)

private theorem IsEmbedding.exists_first_endArc_contacts (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ τ : {d : G.Dart // d.vertex = v} → unitInterval,
        (∀ d, τ d ≠ 0) ∧ (∀ d, endArc (D := D) d (τ d) ∈ sphere (D.vertex v) r) ∧
        ∀ d u, u < τ d → endArc (D := D) d u ∈ ball (D.vertex v) r := by
  obtain ⟨R, hR, _, _, hlocal⟩ := h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty
    (fun _ _ => notMem_empty _)
  refine ⟨R v, hR v hv, fun r hr => ?_⟩
  have hfirst (d : {d : G.Dart // d.vertex = v}) : ∃ t : unitInterval, t ≠ 0 ∧
      endArc (D := D) d t ∈ sphere (D.vertex v) r ∧
      ∀ u : unitInterval, u < t → endArc (D := D) d u ∈ ball (D.vertex v) r := by
    have hout : R v < dist (endArc (D := D) d 1) (D.vertex v) := lt_of_not_ge fun hd => by
      rcases hlocal v hv d.val.1 _ (endTime_mem (1 : unitInterval).property d.val.2)
        (mem_closedBall.mpr hd) with ⟨_, hnear⟩ | ⟨_, hnear⟩ <;>
        cases hs : d.val.2 <;> norm_num [endTime, hs] at hnear
    obtain ⟨t, ht, he, hpre⟩ := (endArc (D := D) d).exists_first_sphere_contact (c := D.vertex v)
      (by simpa only [dist_self] using hr.1) (hr.2.trans hout.le)
    exact ⟨t, ht, mem_sphere.mpr he, fun s hs => mem_ball.mpr (hpre s hs)⟩
  choose τ hτ hcircle hbefore using hfirst
  exact ⟨τ, hτ, hcircle, hbefore⟩

private theorem IsEmbedding.sbtw_access_iff_contacts (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {r : ℝ} {cuts : D.DiskCuts} (hr : cuts.radius v < r)
    {a b : {d : G.Dart // d.vertex = v}} (hab : a ≠ b)
    {x : ℂ} (p : Path (D.vertex v) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    {ta tb sa sb s : unitInterval} (ha : sa < ta) (hb : sb < tb) (hs : s < 1)
    (hca : endArc (D := D) a sa = cuts.contact a.val)
    (hcb : endArc (D := D) b sb = cuts.contact b.val)
    (hsa : dist (endArc (D := D) a sa) (D.vertex v) = cuts.radius v)
    (hsb : dist (endArc (D := D) b sb) (D.vertex v) = cuts.radius v)
    (hss : dist (p s) (D.vertex v) = cuts.radius v)
    (hta : endArc (D := D) a ta ∈ sphere (D.vertex v) r)
    (htb : endArc (D := D) b tb ∈ sphere (D.vertex v) r) (hx : x ∈ sphere (D.vertex v) r)
    (hpostA : ∀ u : unitInterval, sa < u → cuts.radius v < dist (endArc (D := D) a u) (D.vertex v))
    (hpostB : ∀ u : unitInterval, sb < u → cuts.radius v < dist (endArc (D := D) b u) (D.vertex v))
    (hpostP : ∀ u : unitInterval, s < u → cuts.radius v < dist (p u) (D.vertex v))
    (hpreA : ∀ u : unitInterval, u < ta → endArc (D := D) a u ∈ ball (D.vertex v) r)
    (hpreB : ∀ u : unitInterval, u < tb → endArc (D := D) b u ∈ ball (D.vertex v) r)
    (hpreP : ∀ u : unitInterval, u ≠ 1 → p u ∈ ball (D.vertex v) r) :
    sbtw (cuts.direction a.val) ((p s - D.vertex v).arg : Real.Angle) (cuts.direction b.val) ↔
      sbtw ((endArc (D := D) a ta - D.vertex v).arg : Real.Angle)
        ((x - D.vertex v).arg : Real.Angle)
        ((endArc (D := D) b tb - D.vertex v).arg : Real.Angle) := by
  let paths : ∀ i : Fin 3, Path (D.vertex v) (match i with
      | 0 => (D.route a.val.1).extend (endTime a.val.2 1) | 1 => x
      | 2 => (D.route b.val.1).extend (endTime b.val.2 1)) := fun
    | 0 => endArc (D := D) a | 1 => p | 2 => endArc (D := D) b
  simpa only [paths, hca, hcb, p.target, DiskCuts.direction, a.property, b.property] using
    Cslib.Polygonal.sbtw_arg_last_contacts_iff_first_contacts paths
      (cuts.radius_pos v hv) hr
      (fun | 0 => sa | 1 => s | 2 => sb) (fun | 0 => ta | 1 => 1 | 2 => tb)
      (fun | 0 => ha | 1 => hs | 2 => hb) (fun | 0 => hsa | 1 => hss | 2 => hsb)
      (fun | 0 => mem_sphere.mp hta | 1 => p.target.symm ▸ mem_sphere.mp hx
           | 2 => mem_sphere.mp htb)
      (fun | 0 => hpostA | 1 => hpostP | 2 => hpostB)
      (fun | 0 => fun u hu => mem_ball.mp (hpreA u hu)
           | 1 => fun u hu => mem_ball.mp (hpreP u hu.ne)
           | 2 => fun u hu => mem_ball.mp (hpreB u hu))
      (h.endArcs_disjoint_with_access hv hab p hp)

/-- Small circles around an embedded vertex have a family of incident edge
contacts. Every sufficiently small cut preserves those contacts and supplies
disjoint initial paths whose portions in the cut disk lie on the radial segments.
An access ending at its first contact with the outer circle has the same angular
order relative to the incident arms there and at its last contact with the cut. -/
theorem IsEmbedding.exists_cut_paths_to_sphere (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ x : {d : G.Dart // d.vertex = v} → ℂ,
        (∀ d, x d ∈ sphere (D.vertex v) r ∩ D.support) ∧
        (∀ d, ∃ t : unitInterval, x d = D.route d.val.1 t ∧
          if d.val.2 then (2 : ℝ) / 3 ≤ t.val else t.val ≤ (1 : ℝ) / 3) ∧
        Function.Injective x ∧
        ∃ δ > (0 : ℝ), δ < r ∧ ∀ cuts : D.DiskCuts, cuts.radius v < δ →
          (∃ q : ∀ d, Path (D.vertex v) (x d),
            (∀ d, Function.Injective (q d)) ∧
            (∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v) ∧
            (∀ d, range (q d) ⊆ cuts.support) ∧
            (∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r) ∧
            ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆
              cuts.radialSegment d.val) ∧
          ∀ {y : ℂ}, y ∈ sphere (D.vertex v) r → ∀ p : Path (D.vertex v) y,
            (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) →
            (∀ t : unitInterval, t ≠ 1 → p t ∈ ball (D.vertex v) r) →
            ∃ s : unitInterval, p s ∈ sphere (D.vertex v) (cuts.radius v) ∧
              (∀ u : unitInterval, s < u → cuts.radius v < dist (p u) (D.vertex v)) ∧
              (∀ a : {d : G.Dart // d.vertex = v}, p s ≠ cuts.contact a.val) ∧
              ∀ a b : {d : G.Dart // d.vertex = v}, a ≠ b →
                (sbtw (cuts.direction a.val) ((p s - D.vertex v).arg : Real.Angle)
                  (cuts.direction b.val) ↔
                sbtw ((x a - D.vertex v).arg : Real.Angle) ((y - D.vertex v).arg : Real.Angle)
                  ((x b - D.vertex v).arg : Real.Angle)) := by
  obtain ⟨R, hR, hcontact⟩ := h.exists_first_endArc_contacts hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨τ, hτ, hcircle, hbefore⟩ := hcontact r hr
  let DartAt := {d : G.Dart // d.vertex = v}
  have hpos (d : DartAt) : ∃ m > (0 : ℝ),
      ∀ u : unitInterval, τ d ≤ u → m ≤ dist (endArc (D := D) d u) (D.vertex v) := by
    obtain ⟨w, hw, hmin⟩ := (isCompact_Icc (a := τ d) (b := (1 : unitInterval))).exists_isMinOn
      ⟨τ d, le_rfl, (τ d).property.2⟩
      ((endArc (D := D) d).continuous.dist continuous_const).continuousOn
    exact ⟨dist (endArc (D := D) d w) (D.vertex v), dist_pos.mpr (endArc_avoids_center h hv d
      fun h0 => hτ d (le_antisymm (h0 ▸ hw.1) (τ d).property.1)),
      fun u hu => hmin ⟨hu, u.property.2⟩⟩
  choose m hm hbound using hpos
  obtain ⟨δ, hδ, hδm⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hm
  let ε := min δ (r / 2)
  have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr.1)
  refine ⟨fun d => endArc (D := D) d (τ d), fun d => ⟨hcircle d, endArc_mem_support d (τ d)⟩,
    fun d => ⟨⟨endTime d.val.2 (τ d), endTime_mem (τ d).property _⟩,
      Path.extend_apply _ (endTime_mem (τ d).property _), by
        cases d.val.2 <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
          linarith [(τ d).property.2]⟩,
    fun d e he => by_contra fun hne => hr.1.ne (by
      simpa only [endArc_meet h d e hne _ _ he, dist_self] using mem_sphere.mp (hcircle d)),
    ε, lt_min hδ (half_pos hr.1), hεr, fun cuts hsmall => ?_⟩
  choose t hct hdist hafter hkeep hradial using fun d => cuts.exists_endArc_last_contact hv d
  have hlt (d : DartAt) : t d < τ d := by_contra fun hle =>
    ((hsmall.trans_le (min_le_left _ _)).trans
      ((zero_add δ ▸ hδm d).trans_le (hbound d _ (not_lt.mp hle)))).ne' (hdist d)
  have hcut := hsmall.trans hεr
  let a (d : DartAt) := endArc (D := cuts.toContinuousDrawing) d
  let q (d : DartAt) : Path (D.vertex v) (endArc (D := D) d (τ d)) :=
    ((a d).subpath 0 (τ d)).cast (a d).source.symm (hkeep d _ (hlt d).le).symm
  have htime (d : DartAt) : StrictMono (Icc.convexComb (0 : unitInterval) (τ d)) :=
    Icc.strictMono_convexComb ((t d).property.1.trans_lt (hlt d))
  have hD := cuts.toContinuousDrawing_isEmbedding h hG
  refine ⟨⟨q, fun d => (endArc_injective hD hv d).comp (htime d).injective,
    fun d e hde _ _ he => endArc_meet hD d e hde _ _ he,
    fun d _ ⟨u, hu⟩ => hu ▸ cuts.toContinuousDrawing_support ▸ endArc_mem_support d _,
    fun d u hu₁ => ?_, fun d _ ⟨⟨u, hu⟩, hball⟩ => hu ▸ hradial d _ (by_contra fun hgt =>
      (hafter d _ (not_le.mp hgt)).not_ge
        (hkeep d _ (not_le.mp hgt).le ▸ hu.symm ▸ mem_closedBall.mp hball))⟩, ?_⟩
  · change a d _ ∈ ball (D.vertex v) r
    by_cases hle : Icc.convexComb (0 : unitInterval) (τ d) u ≤ t d
    · exact mem_ball.mpr ((mem_closedBall.mp (by
        simpa only [d.property] using cuts.radialSegment_subset_disk d.val
          (d.property.symm ▸ hv) (hradial d _ hle))).trans_lt hcut)
    · rw [show a d _ = endArc (D := D) d _ from hkeep d _ (le_of_not_ge hle)]
      exact hbefore d _ ((htime d (lt_top_iff_ne_top.mpr hu₁)).trans_eq (Icc.convexComb_one ..))
  · intro y hy access hfree hinside
    obtain ⟨s, hs, hsdist, hspost⟩ := access.exists_last_sphere_contact
      (by simpa only [dist_self] using (cuts.radius_pos v hv).le)
      (hcut.trans_eq (mem_sphere.mp hy).symm)
    have hs₀ : s ≠ 0 := fun he => (cuts.radius_pos v hv).ne'
      (by simpa only [he, access.source, dist_self] using hsdist.symm)
    exact ⟨s, mem_sphere.mpr hsdist, hspost,
      fun d he => hfree s hs₀ ((hct d).trans he.symm ▸ endArc_mem_support d (t d)),
      fun d₁ d₂ hne => h.sbtw_access_iff_contacts hv hcut hne access hfree (hlt d₁) (hlt d₂) hs
        (hct d₁) (hct d₂) (hdist d₁) (hdist d₂) hsdist (hcircle d₁) (hcircle d₂) hy
        (hafter d₁) (hafter d₂) hspost (hbefore d₁) (hbefore d₂) hinside⟩

private theorem IsEmbedding.exists_cropped_star_tails (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {τ : {d : G.Dart // d.vertex = v} → unitInterval} (hτ : ∀ d, τ d ≠ 0)
    {r : ℝ} (hcircle : ∀ d, endArc (D := D) d (τ d) ∈ sphere (D.vertex v) r) :
    let P := insert (D.vertex v)
      (⋃ d : {d : G.Dart // d.vertex = v}, endArc (D := D) d '' Iic (τ d))
    ∃ T : Set ℂ, IsCompact T ∧ D.support = P ∪ T ∧ D.vertex v ∉ T ∧
      P ∩ T ⊆ sphere (D.vertex v) r := by
  intro P
  let E := Fin G.edges.length
  let cut (e : E) (side : Bool) : unitInterval :=
    if he : G.edgeEndpoint e side = v then τ ⟨(e, side), he⟩ else 0
  have hcut (e : E) (side : Bool) (he : G.edgeEndpoint e side = v) :
      cut e side = τ ⟨(e, side), he⟩ := dite_eq_left he
  let a (e : E) := endTime false (cut e false)
  let b (e : E) := endTime true (cut e true)
  have hmiddle (e : E) : Icc (a e) (b e) ⊆ Icc 0 1 :=
    Icc_subset_Icc (endTime_mem (cut e false).property false).1
      (endTime_mem (cut e true).property true).2
  let T := D.vertex '' {w | w ∈ G.vertices ∧ w ≠ v} ∪
    ⋃ e : E, (D.route e).extend '' Icc (a e) (b e)
  have hcenter : D.vertex v ∉ T := by
    rintro (⟨w, ⟨hw, hne⟩, he⟩ | hm)
    · exact hne (h.vertices_injective hw hv he)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp hm
      obtain ⟨side, rfl, hend⟩ := h.exists_end_of_extend_eq_vertex hG hv (hmiddle e ht) he
      have hi := endTime_mem_interior (cut e side) (hcut e side hend ▸ hτ _) side
      cases side <;> simp only [a, b, Bool.false_eq_true, ↓reduceIte] at ht <;>
        linarith [hi.1, hi.2, ht.1, ht.2]
  have hcrop {e : E} {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool)
      (hnear : if side then endTime side (cut e side) < t else t < endTime side (cut e side)) :
      (D.route e).extend t ∈ P := by
    by_cases he : G.edgeEndpoint e side = v
    · rw [hcut e side he] at hnear
      exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨(e, side), he⟩,
        extend_mem_endArc_image ht side he (τ ⟨(e, side), he⟩) (by cases side <;> exact hnear.le)⟩)
    · rw [show cut e side = 0 from dite_eq_right he] at hnear
      cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte,
        Set.Icc.coe_zero, zero_div, sub_zero] at hnear <;> linarith [ht.1, ht.2]
  refine ⟨T,
    ((G.vertices.finite_toSet.subset (t := {w | w ∈ G.vertices ∧ w ≠ v}) fun _ hw => hw.1).image
      D.vertex).isCompact.union
      (isCompact_iUnion fun e => isCompact_Icc.image (D.route e).continuous_extend),
    subset_antisymm ?_ ?_, hcenter, ?_⟩
  · rintro z (⟨w, hw, rfl⟩ | hm)
    · exact if he : w = v then Or.inl (he ▸ mem_insert _ _) else Or.inr (Or.inl ⟨w, ⟨hw, he⟩, rfl⟩)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hm
      exact if h1 : t < a e then Or.inl (hcrop ht false h1)
        else if h2 : b e < t then Or.inl (hcrop ht true h2)
        else Or.inr (Or.inr (mem_iUnion.mpr ⟨e, t, ⟨le_of_not_gt h1, le_of_not_gt h2⟩, rfl⟩))
  · rintro z ((rfl | hp) | ⟨w, hw, rfl⟩ | hm)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact match mem_iUnion.mp hp with | ⟨d, u, _, h⟩ => h ▸ endArc_mem_support d u
    · exact Or.inl ⟨w, hw.1, rfl⟩
    · exact match mem_iUnion.mp hm with
        | ⟨e, t, ht, h⟩ => h ▸ Or.inr (mem_iUnion.mpr ⟨e, t, hmiddle e ht, rfl⟩)
  · rintro z ⟨rfl | hp, ht⟩
    · exact (hcenter ht).elim
    obtain ⟨d, u, hu, rfl⟩ := mem_iUnion.mp hp
    have hs := endTime_mem_interior u
      (fun he => hcenter (by simpa only [he, Path.source] using ht)) d.val.2
    rcases ht with ⟨w, hw, he⟩ | ht
    · exact (h.vertex_contacts d.val.1 _ hs w hw.1 he.symm).elim
    obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp ht
    have hti : t ∈ Ioo 0 1 := ⟨(hmiddle e ht).1.lt_of_ne fun h0 =>
      h.vertex_contacts d.val.1 _ hs _ (vertex_mem hG (e, false))
        ((h0 ▸ Path.extend_zero (D.route e)) ▸ he.symm),
      (hmiddle e ht).2.lt_of_ne fun h1 =>
        h.vertex_contacts d.val.1 _ hs _ (vertex_mem hG (e, true))
          ((h1 ▸ Path.extend_one (D.route e)) ▸ he.symm)⟩
    obtain rfl : e = d.val.1 := by_contra fun hne => h.edge_contacts e d.val.1 hne t _ hti hs he
    rw [h.simple d.val.1 hti hs he] at ht
    obtain ⟨⟨e, side⟩, hd⟩ := d
    change G.edgeEndpoint e side = v at hd
    refine (le_antisymm (show u ≤ τ ⟨(e, side), hd⟩ from hu) (Subtype.coe_le_coe.mp ?_)) ▸
      hcircle ⟨(e, side), hd⟩
    cases side <;> simp only [a, b, hcut e _ hd, endTime, Bool.false_eq_true, ↓reduceIte] at ht <;>
      linarith [ht.1, ht.2]

/-- At each sufficiently small sphere about an embedded vertex, the first
incident paths give a star of proper arcs to the sphere. For two points in a
smaller concentric ball, removing the tails of the drawing beyond that star
preserves joins in the complement inside the outer ball. -/
theorem IsEmbedding.exists_cropped_vertex_star (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ (δ : ℝ) (x : {d : G.Dart // d.vertex = v} → ℂ) (p : ∀ d, Path (D.vertex v) (x d)),
        δ ∈ Ioc 0 r ∧
        (∀ d, x d ∈ sphere (D.vertex v) r) ∧
        (∀ d, Function.Injective (p d)) ∧
        (∀ d t, t ≠ 1 → p d t ∈ ball (D.vertex v) r) ∧
        (∀ d e, d ≠ e → ∀ t u, p d t = p e u → p d t = D.vertex v) ∧
        let star := insert (D.vertex v) (⋃ d, range (p d))
        ∀ a ∈ ball (D.vertex v) δ, ∀ b ∈ ball (D.vertex v) δ,
          (JoinedIn (ball (D.vertex v) r \ D.support) a b ↔
            JoinedIn (ball (D.vertex v) r \ star) a b) := by
  obtain ⟨R, hR, hfirst⟩ := h.exists_first_endArc_contacts hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨τ, hτ, hcircle, hbefore⟩ := hfirst r hr
  obtain ⟨T, hT, hsupport, hc, hmeet⟩ := h.exists_cropped_star_tails hG hv hτ hcircle
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT.isClosed.isOpen_compl _ hc
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr.1
  have hδr : δ ≤ r := min_le_right _ _
  let DartAt := {d : G.Dart // d.vertex = v}
  let p (d : DartAt) : Path (D.vertex v) (endArc (D := D) d (τ d)) :=
    ((endArc (D := D) d).subpath 0 (τ d)).cast (endArc d).source.symm rfl
  have htime (d : DartAt) : StrictMono (Icc.convexComb (0 : unitInterval) (τ d)) :=
    Icc.strictMono_convexComb (bot_lt_iff_ne_bot.mpr (hτ d))
  have hrange (d : DartAt) : range (p d) = endArc (D := D) d '' Iic (τ d) := by
    rw [show range (p d) = range ((endArc (D := D) d).subpath 0 (τ d)) from by simp [p],
      Path.range_subpath_of_le _ _ _ (τ d).property.1]
    exact congrArg _ (Set.ext fun t => ⟨fun h => h.2, fun h => ⟨t.property.1, h⟩⟩)
  refine ⟨δ, fun d => endArc (D := D) d (τ d), p, ⟨hδ, hδr⟩, hcircle,
    fun d => (endArc_injective h hv d).comp (htime d).injective,
    fun d t ht => hbefore d _ (by
      simpa only [Icc.convexComb_one] using htime d (show t < 1 from lt_top_iff_ne_top.mpr ht)),
    fun d e hde _ _ he => endArc_meet h d e hde _ _ he,
    fun a ha b hb => ?_⟩
  simpa only [hrange, hsupport] using joinedIn_ball_sdiff_union_iff_of_radial_collapse
    ((isCompact_iUnion fun d => hrange d ▸ isCompact_range (p d).continuous).insert _) hT hδ hδr
    (Set.disjoint_left.mpr fun _ hmem hnear =>
      (hball (ball_subset_ball (min_le_left _ _) hnear)) hmem)
    hmeet ha hb

/-- With sufficiently small cuts, a cut-complement point in any sufficiently small
concentric disk can reach its boundary without leaving that disk. The incident
end arcs cover the cut support inside the disk, including any returns of an edge
after its first boundary contact. -/
theorem IsEmbedding.exists_cut_complement_escape_radius (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ (cuts : D.DiskCuts), (∀ w ∈ G.vertices, cuts.radius w ≤ R) →
      ∀ v ∈ G.vertices, ∀ r ≤ R, ∀ z ∈ closedBall (D.vertex v) r, z ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) r,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) r) z y := by
  obtain ⟨radius, hpos, hdisj, _, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty (fun _ _ => notMem_empty _)
  have : Finite {v // v ∈ G.vertices} := G.vertices.finite_toSet
  obtain ⟨R, hR, hle⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : {v // v ∈ G.vertices} => (0 : ℝ))
    (y := fun v => radius v) (fun v => hpos v v.property)
  simp only [zero_add] at hle
  refine ⟨R, hR, fun cuts hsmall v hv r hr z hz hfree => ?_⟩
  obtain ⟨_, hbd, hconn, hsub, hcover⟩ := cuts.exists_local_endArcStar_cover h hG hpos hdisj
    (fun w hw => (hsmall w hw).trans (hle ⟨w, hw⟩).le) hv (hr.trans (hle ⟨v, hv⟩).le) (hlocal v hv)
  exact exists_joinedIn_sphere_of_local_cover hbd hconn hsub hcover hfree (mem_closedBall.mp hz)

/-- Radial cuts of radius below any positive bound can be chosen so that the
original and cut supports and the frontiers of matched complementary components
agree near a prescribed closed set missing the vertices. A cut-complement point
in a deformation disk can reach its boundary within that closed disk. The boundary
point lies in the corresponding original component. The same cuts preserve joins
inside balls whose spheres are protected, for complementary points in the common
neighborhood. -/
theorem IsEmbedding.exists_diskCuts_preserving_frontiers (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε : ℝ} (hε : 0 < ε)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C})
      (W : Set ℂ) (ρ : ℕ → ℝ),
      (∀ v ∈ G.vertices, cuts.radius v < ρ v ∧ ρ v ≤ ε) ∧
      IsOpen W ∧ K ⊆ W ∧ D.support ∩ W = cuts.support ∩ W ∧
      (∀ C, C.val ∩ W = (e C).val ∩ W) ∧
      (∀ C, frontier C.val ∩ W = frontier (e C).val ∩ W) ∧
      (∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val) ∧
      (∀ (c : ℂ) (R : ℝ), sphere c R ⊆ K →
        ∀ x ∈ W ∩ ball c R, x ∉ D.support → ∀ y ∈ W ∩ ball c R, y ∉ D.support →
          (JoinedIn (ball c R \ D.support) x y ↔ JoinedIn (ball c R \ cuts.support) x y)) ∧
      ∀ v ∈ G.vertices, ∀ x ∈ closedBall (D.vertex v) (ρ v), x ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) (ρ v), ∃ hy : y ∉ D.support,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (ρ v)) x y ∧
          (e ⟨_, y, hy, rfl⟩).val = connectedComponentIn cuts.supportᶜ x := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG hK hKvertex
  let ρ (v : ℕ) := min (radius v) ε
  have hsub (v : ℕ) : closedBall (D.vertex v) (ρ v) ⊆ closedBall (D.vertex v) (radius v) :=
    closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨cuts, F, E, hcuts, h0, h1, hloc⟩ := h.exists_diskCuts_with_local_supportHomotopy hG
    (fun v => ball (D.vertex v) (ρ v)) (fun _ => isOpen_ball) (fun _ => convex_ball _ _)
    (fun v hv => mem_ball_self (lt_min (hpos v hv) hε))
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < ρ v ∧ ρ v ≤ ε :=
    ⟨radius_lt_of_closedBall_subset_ball (lt_min (hpos v hv) hε).le (hcuts v hv), min_le_right _ _⟩
  let V := {v // v ∈ G.vertices}
  have : Finite V := G.vertices.finite_toSet
  have hpair : Pairwise fun v w : V =>
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    fun v w hne =>
      (hdisj v v.property w w.property (Subtype.coe_ne_coe.mpr hne)).mono (hsub v) (hsub w)
  let exterior (z : ℂ) := ∀ v ∈ G.vertices, z ∉ ball (D.vertex v) (ρ v)
  have houtside {z : ℂ} (hz : exterior z) {s : unitInterval} {w : ↥D.support} (he : F (s, w) = z) :
      w.val = z := (hloc s w).elim (fun hf => hf.symm.trans he)
    (fun ⟨v, hv, _, hw⟩ => (hz v hv (he ▸ hw)).elim)
  have hshared {z : ℂ} (hz : exterior z) : z ∈ D.support ↔ z ∈ cuts.support :=
    ⟨fun hm => ((h1 ⟨z, hm⟩).symm.trans ((hloc 1 ⟨z, hm⟩).resolve_right
        (fun ⟨v, hv, hw, _⟩ => hz v hv hw)) : (E ⟨z, hm⟩).val = z) ▸ (E ⟨z, hm⟩).property,
     fun hm => (houtside hz ((h1 (E.symm ⟨z, hm⟩)).trans
        (congrArg Subtype.val (E.apply_symm_apply ⟨z, hm⟩)))) ▸ (E.symm ⟨z, hm⟩).property⟩
  have hcutStar (v : ℕ) (hv : v ∈ G.vertices) := cuts.exists_local_endArcStar_cover h hG hpos hdisj
    (fun w hw => (hsmall w hw).1.le.trans (min_le_left _ _)) hv (r := ρ v) (min_le_left _ _)
    (hlocal v hv)
  let S := {z | z ∉ D.support ∧ exterior z}
  have hsC : S ⊆ cuts.supportᶜ := fun _ hz hm => hz.1 ((hshared hz.2).mpr hm)
  have hav {z : ℂ} (hz : z ∈ S) (p : unitInterval × ↥D.support) : F p ≠ z :=
    fun he => hz.1 ((houtside hz.2 he) ▸ p.2.property)
  obtain ⟨e, he, hmatch⟩ := exists_componentEquiv_of_shared_points
    D.isCompact_support.isClosed.isOpen_compl cuts.isCompact_support.isClosed.isOpen_compl
    (fun _ (hz : _ ∈ S) => hz.1) hsC
    (fun x hx => by
      obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
        (fun v : V => D.vertex v) (fun v => ρ v) hpair (fun v =>
          match h.isCompact_contractible_endArc_star v.property with
          | ⟨hA, _, hs⟩ => ⟨_, hA.isBounded, isPathConnected_compl_of_compact_contractible hA, hs,
              fun _ hz => local_support_subset_endArcStar
                (fun w hw => vertex_eq_of_mem_closedBall hpos hdisj v.property hw)
                (fun e t ht hb => (hlocal v v.property e t ht hb).imp (fun h => ⟨h.1, h.2.le⟩)
                  (fun h => ⟨h.1, h.2.le⟩)) ⟨hz.1, hsub v hz.2⟩⟩) hx
      exact ⟨y, ⟨hj.target_mem, fun v hv => hy ⟨v, hv⟩⟩, hj⟩)
    (fun x hx => by
      obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
        (fun v : V => D.vertex v) (fun v => ρ v) hpair (fun v => hcutStar v v.property) hx
      exact ⟨y, ⟨fun hm => hj.target_mem ((hshared fun v hv => hy ⟨v, hv⟩).mp hm),
        fun v hv => hy ⟨v, hv⟩⟩, hj⟩)
    (fun x hx y hy =>
      joinedIn_compl_iff_of_homotopy_homeomorph D.isCompact_support E F h0 h1 (hav hx) (hav hy))
  let W := (⋃ v : V, closedBall (D.vertex v) (ρ v))ᶜ
  have hopenW : IsOpen W := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hWext {z : ℂ} (hz : z ∈ W) : exterior z :=
    fun v hv hball => hz (mem_iUnion.mpr ⟨⟨v, hv⟩, ball_subset_closedBall hball⟩)
  have hcomponents (C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
      C.val ∩ W = (e C).val ∩ W := Set.ext fun z =>
    ⟨fun ⟨hzC, hzW⟩ => ⟨(hmatch C z ⟨C.property.elim fun _ ⟨_, hC⟩ =>
        connectedComponentIn_subset _ _ (hC ▸ hzC), hWext hzW⟩).mp hzC, hzW⟩,
     fun ⟨hzC, hzW⟩ => ⟨(hmatch C z ⟨fun hm => (e C).property.elim fun _ ⟨_, hC⟩ =>
        connectedComponentIn_subset cuts.supportᶜ _ (hC ▸ hzC) ((hshared (hWext hzW)).mp hm),
        hWext hzW⟩).mpr hzC, hzW⟩⟩
  refine ⟨cuts, e, W, ρ, hsmall, hopenW, fun z hz hm =>
      match mem_iUnion.mp hm with
      | ⟨v, hv⟩ => Set.disjoint_left.mp (hclear v v.property) (hsub v hv) hz,
    Set.ext fun z => ⟨fun hz => ⟨(hshared (hWext hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hshared (hWext hz.2)).mpr hz.1, hz.2⟩⟩,
    hcomponents,
    fun C => by rw [← frontier_inter_open_inter (s := C.val) hopenW,
      ← frontier_inter_open_inter (s := (e C).val) hopenW, hcomponents C],
    fun C => match he C with | ⟨z, hz, hD, hC⟩ => ⟨z, hz.1, hsC hz, hD, hC⟩,
    fun c R hsphere x hx hxD y hy hyD => joinedIn_ball_sdiff_iff_of_homotopy_homeomorph
      D.isCompact_support E F h0 h1
      (fun t z => (hloc t z).imp_right fun ⟨v, hv, hz, hto⟩ =>
        ⟨fun hm => Set.disjoint_left.mp (hclear v hv)
            (hsub v (ball_subset_closedBall hz)) (hsphere hm),
         fun hm => Set.disjoint_left.mp (hclear v hv)
            (hsub v (ball_subset_closedBall hto)) (hsphere hm)⟩)
      hx.2 hy.2 (hav ⟨hxD, hWext hx.1⟩) (hav ⟨hyD, hWext hy.1⟩),
    fun v hv x hx hxcut => ?_⟩
  obtain ⟨B, hB, hBconn, hBsub, hcover⟩ := hcutStar v hv
  obtain ⟨y, hy, hpath⟩ := exists_joinedIn_sphere_of_local_cover
    hB hBconn hBsub hcover hxcut (mem_closedBall.mp hx)
  have hyext : exterior y := fun w hw hyw =>
    if heq : v = w then (heq ▸ mem_ball.mp hyw).ne (mem_sphere.mp hy)
    else Set.disjoint_left.mp
      (hpair (show (⟨v, hv⟩ : V) ≠ ⟨w, hw⟩ from fun h => heq (congrArg Subtype.val h)))
      (sphere_subset_closedBall hy) (ball_subset_closedBall hyw)
  have hyD : y ∉ D.support := fun hm =>
    (hpath.mono inter_subset_left).target_mem ((hshared hyext).mp hm)
  obtain ⟨z, _, hz⟩ := (e ⟨_, y, hyD, rfl⟩).property
  exact ⟨y, hy, hyD, hpath, (hz.symm.trans (connectedComponentIn_eq
    (hz.symm ▸ (hmatch ⟨_, y, hyD, rfl⟩ y ⟨hyD, hyext⟩).mp (mem_connectedComponentIn hyD)))).trans
    (Cslib.ForMathlib.JoinedIn.connectedComponentIn_eq (hpath.mono inter_subset_left)).symm⟩

end Cslib.Complexity.Graph.ContinuousDrawing
