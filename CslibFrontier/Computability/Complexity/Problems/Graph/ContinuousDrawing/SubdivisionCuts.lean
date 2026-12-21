/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Topology.FirstContact
import CslibFrontier.Foundations.Topology.ClosedBallSeparation

/-!
# Compatible cuts before and after edge subdivision

Disjoint vertex neighborhoods contain both the cut disks and the replaced end
arcs. Forgetting a marked vertex keeps the removed arcs near that vertex away
from all the original disks.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set
open Cslib.ForMathlib.Metric
  (exists_pairwiseDisjoint_closedBall radius_lt_of_closedBall_subset_ball)

variable {G H : Graph} {D : ContinuousDrawing G} {P : ContinuousDrawing H}

/-- Disk cuts of an embedded subdivision give compatible cuts of the original drawing.
At each original vertex the disks agree, and each original dart has the same
contact point as the corresponding outer dart. Both families can be arbitrarily small. -/
theorem IsEmbedding.exists_compatible_subdivision_cuts (h : P.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (m : Fin G.edges.length → unitInterval) (hm : ∀ e, m e ∈ Ioo 0 1)
    (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
    (hverts : range vertex = {v | v ∈ H.vertices})
    (hends : ∀ (e : Fin G.edges.length) (b c : Bool),
      H.edgeEndpoint (edge (e, b)) c =
        vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
          RotationSystem.vertex_mem hG (e, c)⟩ else .inr e))
    (hpoint : ∀ v : {v // v ∈ G.vertices}, P.vertex (vertex (.inl v)) = D.vertex v.val)
    (hroute : ∀ e (b : Bool) (t : unitInterval), P.route (edge (e, b)) t =
      D.route e (Icc.convexComb (if b then m e else 0) (if b then 1 else m e) t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : D.DiskCuts) (R : P.DiskCuts),
      (∀ v : {v // v ∈ G.vertices}, Q.radius v.val = R.radius (vertex (.inl v))) ∧
      (∀ v ∈ H.vertices, R.radius v < ε) ∧
      ∀ d : G.Dart, Q.contact d = R.contact (edge (d.1, d.2), d.2) := by
  obtain ⟨r, hr, hsep, hsub⟩ := exists_pairwiseDisjoint_closedBall
    H.vertices.finite_toSet h.vertices_injective
    (U := fun v => ball (P.vertex v) ε) (fun _ _ => isOpen_ball.mem_nhds (mem_ball_self hε))
  let U (v : ℕ) := ball (P.vertex v) (r v)
  obtain ⟨R, hR, hbegin, hend⟩ := h.exists_diskCuts_within_vertex_neighborhoods hH U
    (fun _ => isOpen_ball) (fun v hv => mem_ball_self (hr v hv))
  have hsmall (v : ℕ) (hv : v ∈ H.vertices) : R.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε.le
      ((hR v hv).trans (ball_subset_closedBall.trans (hsub v hv)))
  have hdecl (a : {v // v ∈ G.vertices} ⊕ Fin G.edges.length) : vertex a ∈ H.vertices := by
    simpa only [hverts, mem_ofPred_eq] using mem_range_self (f := vertex) a
  let old (v : {v // v ∈ G.vertices}) := vertex (.inl v)
  let middle (e : Fin G.edges.length) := vertex (.inr e)
  let radius (v : ℕ) := if hv : v ∈ G.vertices then R.radius (old ⟨v, hv⟩) else 0
  have hrad (v : {v // v ∈ G.vertices}) : radius v.val = R.radius (old v) :=
    dite_eq_left v.property
  let param (e : Fin G.edges.length) (b : Bool) :=
    Icc.convexComb (if b then m e else 0) (if b then 1 else m e)
  have hpiece (e b) (u : unitInterval) :
      (D.route e).extend (param e b u : ℝ) = (P.route (edge (e, b))).extend (u : ℝ) := by
    rw [Path.extend_apply _ (param e b u).property, Path.extend_apply _ u.property, hroute]
  let s (e : Fin G.edges.length) : unitInterval := ⟨R.start (edge (e, false)),
    (R.start_mem _).1.le, (R.start_mem _).2.le.trans (by norm_num)⟩
  let f (e : Fin G.edges.length) : unitInterval := ⟨R.finish (edge (e, true)),
    (by norm_num : (0 : ℝ) ≤ 2 / 3).trans (R.finish_mem _).1.le, (R.finish_mem _).2.le⟩
  let start (e : Fin G.edges.length) : ℝ := param e false (s e)
  let finish (e : Fin G.edges.length) : ℝ := param e true (f e)
  have hsMem (e : Fin G.edges.length) : start e ∈ Ioo 0 (1 / 3) := by
    change (Icc.convexComb 0 (m e) (s e) : ℝ) ∈ _
    rw [Icc.coe_convexComb, show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add]
    exact ⟨mul_pos (R.start_mem _).1 (hm e).1,
      (mul_le_of_le_one_right (s e).property.1 (m e).property.2).trans_lt (R.start_mem _).2⟩
  have hfMem (e : Fin G.edges.length) : finish e ∈ Ioo (2 / 3) 1 := by
    change (Icc.convexComb (m e) 1 (f e) : ℝ) ∈ _
    rw [Icc.coe_convexComb, show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]
    exact ⟨(R.finish_mem _).1.trans_le (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr (f e).property.2) (m e).property.1)), by
        have hf : (f e : ℝ) < 1 := (R.finish_mem (edge (e, true))).2
        nlinarith only [mul_pos (sub_pos.mpr hf) (sub_pos.mpr (show (m e : ℝ) < 1 from (hm e).2))]⟩
  have hcontact (e : Fin G.edges.length) (b : Bool) :
      (D.route e).extend (if b then finish e else start e) = R.contact (edge (e, b), b) := by
    cases b <;> first | exact hpiece e false (s e) | exact hpiece e true (f e)
  have hcontact_sphere (e : Fin G.edges.length) (b : Bool) :
      (D.route e).extend (if b then finish e else start e) ∈
        sphere (D.vertex (G.edgeEndpoint e b)) (radius (G.edgeEndpoint e b)) := by
    let v : {v // v ∈ G.vertices} := ⟨G.edgeEndpoint e b, RotationSystem.vertex_mem hG (e, b)⟩
    rw [hcontact, hrad v, ← hpoint v]
    simpa [Dart.vertex, hends, old, v] using R.contact_mem_sphere (edge (e, b), b)
  have havoid (e : Fin G.edges.length) (v : {v // v ∈ G.vertices}) {z : ℂ}
      (hz : z ∈ U (middle e)) : z ∉ closedBall (P.vertex (old v)) (R.radius (old v)) :=
    fun hv => Set.disjoint_left.mp
      (hsep (hdecl (.inr e)) (hdecl (.inl v)) (fun he => Sum.inr_ne_inl (vertex.injective he)))
      (ball_subset_closedBall hz) (ball_subset_closedBall (hR _ (hdecl (.inl v)) hv))
  have htrim (e : Fin G.edges.length) (t : ℝ) (ht : t ∈ Ioo (start e) (finish e))
      (v : {v // v ∈ G.vertices}) :
      (D.route e).extend t ∉ closedBall (P.vertex (old v)) (R.radius (old v)) := by
    let t' : unitInterval := ⟨t, ((hsMem e).1.trans ht.1).le, (ht.2.trans (hfMem e).2).le⟩
    change (D.route e).extend (t' : ℝ) ∉ _
    by_cases htm : t' ≤ m e
    · obtain ⟨u, hu⟩ : ∃ u : unitInterval, t' = param e false u :=
        ⟨_, Icc.eq_convexComb bot_le htm⟩
      have hsu : s e < u := (Icc.strictMono_convexComb (hm e).1).lt_iff_lt.mp
        (show param e false (s e) < param e false u from
          hu ▸ (show param e false (s e) < t' from ht.1))
      rw [hu, hpiece]
      rcases lt_or_ge (u : ℝ) (R.finish (edge (e, false))) with huf | huf
      · exact R.outside _ _ ⟨hsu, huf⟩ _ (hdecl (.inl v))
      · apply havoid e v
        simpa [hends, middle] using hend (edge (e, false)) _ ⟨huf, u.property.2⟩
    · obtain ⟨u, hu⟩ : ∃ u : unitInterval, t' = param e true u :=
        ⟨_, Icc.eq_convexComb (le_of_not_ge htm) le_top⟩
      have huf : u < f e := (Icc.strictMono_convexComb (hm e).2).lt_iff_lt.mp
        (show param e true u < param e true (f e) from
          hu ▸ (show t' < param e true (f e) from ht.2))
      rw [hu, hpiece]
      rcases lt_or_ge (R.start (edge (e, true))) (u : ℝ) with hsu | hsu
      · exact R.outside _ _ ⟨hsu, huf⟩ _ (hdecl (.inl v))
      · apply havoid e v
        simpa [hends, middle] using hbegin (edge (e, true)) _ ⟨u.property.1, hsu⟩
  let Q : D.DiskCuts :=
    { radius := radius
      start := start
      finish := finish
      radius_pos := fun v hv => hrad ⟨v, hv⟩ ▸ R.radius_pos _ (hdecl (.inl ⟨v, hv⟩))
      disks_disjoint := fun v hv w hw hne => by
        have he : old ⟨v, hv⟩ ≠ old ⟨w, hw⟩ := fun he =>
          hne (congrArg Subtype.val (Sum.inl.inj (vertex.injective he)))
        rw [hrad ⟨v, hv⟩, hrad ⟨w, hw⟩, ← hpoint ⟨v, hv⟩, ← hpoint ⟨w, hw⟩]
        exact R.disks_disjoint _ (hdecl (.inl ⟨v, hv⟩)) _ (hdecl (.inl ⟨w, hw⟩)) he
      start_mem := hsMem
      finish_mem := hfMem
      start_sphere := fun e => hcontact_sphere e false
      finish_sphere := fun e => hcontact_sphere e true
      outside := fun e t ht v hv => by
        rw [hrad ⟨v, hv⟩, ← hpoint ⟨v, hv⟩]
        exact htrim e t ht ⟨v, hv⟩ }
  exact ⟨Q, R, hrad, hsmall, fun ⟨e, b⟩ => hcontact e b⟩

end Cslib.Complexity.Graph.ContinuousDrawing
