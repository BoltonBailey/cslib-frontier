/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Dart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Topology.FirstContact

/-!
# Simultaneous vertex-disk cuts for continuous graph embeddings

A continuous edge path can leave a vertex disk more than once. Cut the first end at its last
contact in the first third of the path and the second end at its first contact in the last
third. The disks are chosen to miss every edge portion outside the relevant endpoint thirds.
Thus all trimmed interiors avoid all closed vertex disks at once, including for loops.
-/

public section

namespace Cslib.Complexity.Graph

open Set

/-- A vertex placement and a continuous path for each indexed edge with its given endpoints. -/
structure ContinuousDrawing (G : Graph) where
  /-- Coordinate of each declared vertex. -/
  vertex : ℕ → ℂ
  /-- The path for the listed edge, oriented from its first endpoint to its second endpoint. -/
  route (e : Fin G.edges.length) :
    Path (vertex (G.edgeEndpoint e false)) (vertex (G.edgeEndpoint e true))

namespace ContinuousDrawing

variable {G : Graph} (D : ContinuousDrawing G)

/-- Embedded continuous paths meet only at common endpoints. A loop can identify its two
endpoints, and its open parameter interval is still injectively embedded. -/
structure IsEmbedding : Prop where
  /-- Distinct declared vertices occupy different points. -/
  vertices_injective : InjOn D.vertex {v | v ∈ G.vertices}
  /-- Each open edge is simple. -/
  simple : ∀ e, InjOn (D.route e).extend (Ioo 0 1)
  /-- Open edges avoid every declared vertex. -/
  vertex_contacts : ∀ e t, t ∈ Ioo 0 1 → ∀ v ∈ G.vertices,
    (D.route e).extend t ≠ D.vertex v
  /-- Distinct open edges are disjoint. -/
  edge_contacts : ∀ e f, e ≠ f → ∀ a b, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
    (D.route e).extend a ≠ (D.route f).extend b

/-- Simultaneous cuts through the endpoint circles. The open trimmed path avoids every
closed vertex disk, and the two cuts occur in disjoint thirds even when the edge is a loop. -/
structure DiskCuts where
  /-- Radius at each declared vertex. -/
  radius : ℕ → ℝ
  /-- Start cut time for each indexed edge. -/
  start : Fin G.edges.length → ℝ
  /-- Finish cut time for each indexed edge. -/
  finish : Fin G.edges.length → ℝ
  /-- Every declared radius is positive. -/
  radius_pos : ∀ v ∈ G.vertices, 0 < radius v
  /-- Closed disks at distinct declared vertices are disjoint. -/
  disks_disjoint : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
    Disjoint (Metric.closedBall (D.vertex v) (radius v)) (Metric.closedBall (D.vertex w) (radius w))
  /-- The start cut is interior to the first third of the edge. -/
  start_mem : ∀ e, start e ∈ Ioo 0 (1 / 3)
  /-- The finish cut is interior to the last third of the edge. -/
  finish_mem : ∀ e, finish e ∈ Ioo (2 / 3) 1
  /-- The start contact lies on its endpoint circle. -/
  start_sphere : ∀ e : Fin G.edges.length, let v := G.edgeEndpoint e false
    (D.route e).extend (start e) ∈ Metric.sphere (D.vertex v) (radius v)
  /-- The finish contact lies on its endpoint circle. -/
  finish_sphere : ∀ e : Fin G.edges.length, let v := G.edgeEndpoint e true
    (D.route e).extend (finish e) ∈ Metric.sphere (D.vertex v) (radius v)
  /-- The open trimmed path misses all closed vertex disks. -/
  outside : ∀ e t, t ∈ Ioo (start e) (finish e) → ∀ v ∈ G.vertices,
    (D.route e).extend t ∉ Metric.closedBall (D.vertex v) (radius v)

private theorem exists_first_level_after {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : r < f a) (hb : f b ≤ r) :
    ∃ t ∈ Ioc a b, f t = r ∧ ∀ u ∈ Ico a t, r < f u := by
  obtain ⟨t, ht, he, hafter⟩ := (hf.comp continuous_neg).exists_last_level_before
    (neg_le_neg hab) (by simpa using hb) (by simpa using ha)
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using he, fun u hu => by
    simpa using hafter (-u) ⟨by linarith [hu.2], neg_le_neg hu.1⟩⟩

private noncomputable def cutWindow (v : ℕ) (e : Fin G.edges.length) : Set ℝ :=
  Icc (if G.edgeEndpoint e false = v then 1 / 3 else 0)
    (if G.edgeEndpoint e true = v then 2 / 3 else 1)

open RotationSystem in
private theorem exists_disjoint_vertex_disks (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ radius : ℕ → ℝ, (∀ v ∈ G.vertices, 0 < radius v) ∧
      (∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
        Disjoint (Metric.closedBall (D.vertex v) (radius v))
          (Metric.closedBall (D.vertex w) (radius w))) ∧
      ∀ v ∈ G.vertices, ∀ e t, t ∈ cutWindow v e →
        radius v < dist ((D.route e).extend t) (D.vertex v) := by
  let obstacles (v : ℕ) := D.vertex '' {w | w ∈ G.vertices ∧ w ≠ v} ∪
    ⋃ e : Fin G.edges.length, (D.route e).extend '' cutWindow v e
  have hclosed (v : ℕ) : IsClosed (obstacles v) := by
    have hfinite : {w | w ∈ G.vertices ∧ w ≠ v}.Finite :=
      G.vertices.toFinset.finite_toSet.subset (fun _ hw => List.mem_toFinset.mpr hw.1)
    exact (hfinite.image _).isClosed.union
      (isClosed_iUnion_of_finite fun e =>
        (isCompact_Icc.image (D.route e).continuous_extend).isClosed)
  have hcenter (v : ℕ) (hv : v ∈ G.vertices) : D.vertex v ∉ obstacles v := by
    rintro (⟨w, ⟨hw, hne⟩, he⟩ | he)
    · exact hne (h.vertices_injective hw hv he)
    obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp he
    have ht0 : 0 ≤ t := le_trans (by split <;> norm_num) ht.1
    have ht1 : t ≤ 1 := le_trans ht.2 (by split <;> norm_num)
    rcases ht0.eq_or_lt with hzero | hpos
    · subst t
      have hne : G.edgeEndpoint e false ≠ v := by
        intro he
        have hl := ht.1
        simp only [he, ite_true] at hl
        norm_num at hl
      exact hne (h.vertices_injective (vertex_mem hG (e, false)) hv
        ((D.route e).extend_zero.symm.trans he))
    rcases ht1.eq_or_lt with hone | hlt
    · subst t
      have hne : G.edgeEndpoint e true ≠ v := by
        intro he
        have hl := ht.2
        simp only [he, ite_true] at hl
        norm_num at hl
      exact hne (h.vertices_injective (vertex_mem hG (e, true)) hv
        ((D.route e).extend_one.symm.trans he))
    exact h.vertex_contacts e t ⟨hpos, hlt⟩ v hv he
  have hball (v : ℕ) : ∃ r > 0, v ∈ G.vertices →
      Metric.ball (D.vertex v) r ⊆ (obstacles v)ᶜ := by
    by_cases hv : v ∈ G.vertices
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hclosed v).isOpen_compl _ (hcenter v hv)
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, by norm_num, fun he => (hv he).elim⟩
  choose raw hraw havoid using hball
  have hdist (v : ℕ) (hv : v ∈ G.vertices) (z : ℂ) (hz : z ∈ obstacles v) :
      raw v ≤ dist z (D.vertex v) :=
    le_of_not_gt (fun he => havoid v hv (Metric.mem_ball.mpr he) hz)
  refine ⟨fun v => raw v / 3, fun v _ => by linarith [hraw v], ?_, ?_⟩
  · intro v hv w hw hne
    apply Metric.closedBall_disjoint_closedBall
    have h₁ := hdist v hv (D.vertex w) (Or.inl ⟨w, ⟨hw, hne.symm⟩, rfl⟩)
    have h₂ := hdist w hw (D.vertex v) (Or.inl ⟨v, ⟨hv, hne⟩, rfl⟩)
    rw [dist_comm (D.vertex w) (D.vertex v)] at h₁
    linarith [hraw v]
  · intro v hv e t ht
    have hd := hdist v hv _ (Or.inr (mem_iUnion.mpr ⟨e, t, ht, rfl⟩))
    linarith [hraw v]

/-- All edges of a continuous embedding can be trimmed simultaneously at disjoint round
vertex disks. In particular, the interior of each trimmed edge stays outside every disk. -/
theorem IsEmbedding.exists_diskCuts {D : ContinuousDrawing G} (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) : Nonempty D.DiskCuts := by
  obtain ⟨radius, hpos, hdisj, hwindow⟩ := D.exists_disjoint_vertex_disks h hG
  let first (e : Fin G.edges.length) := G.edgeEndpoint e false
  let last (e : Fin G.edges.length) := G.edgeEndpoint e true
  have hfirst e : first e ∈ G.vertices := RotationSystem.vertex_mem hG (e, false)
  have hlast e : last e ∈ G.vertices := RotationSystem.vertex_mem hG (e, true)
  have hmiddle (e : Fin G.edges.length) (t : ℝ) (ht : t ∈ Icc (1 / 3) (2 / 3))
      (v : ℕ) (hv : v ∈ G.vertices) : radius v < dist ((D.route e).extend t) (D.vertex v) := by
    apply hwindow v hv e t
    exact ⟨le_trans (by split <;> norm_num) ht.1, le_trans ht.2 (by split <;> norm_num)⟩
  have hstart (e : Fin G.edges.length) : ∃ s ∈ Ioo 0 (1 / 3),
      dist ((D.route e).extend s) (D.vertex (first e)) = radius (first e) ∧
      ∀ t ∈ Ioc s (1 / 3), radius (first e) < dist ((D.route e).extend t) (D.vertex (first e)) := by
    have hdist := (D.route e).continuous_extend.dist (continuous_const (y := D.vertex (first e)))
    obtain ⟨s, hs, he, hout⟩ := hdist.exists_last_level_before (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by simpa only [Path.extend_zero, first, dist_self] using (hpos _ (hfirst e)).le)
      (hmiddle e _ ⟨le_rfl, by norm_num⟩ _ (hfirst e))
    refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2⟩, he, hout⟩
    intro hz
    simp only [← hz, Path.extend_zero, first, dist_self] at he
    exact (hpos _ (hfirst e)).ne' he.symm
  have hfinish (e : Fin G.edges.length) : ∃ s ∈ Ioo (2 / 3) 1,
      dist ((D.route e).extend s) (D.vertex (last e)) = radius (last e) ∧
      ∀ t ∈ Ico (2 / 3) s, radius (last e) < dist ((D.route e).extend t) (D.vertex (last e)) := by
    obtain ⟨s, hs, he, hout⟩ := exists_first_level_after
      ((D.route e).continuous_extend.dist continuous_const) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      (hmiddle e _ ⟨by norm_num, le_rfl⟩ _ (hlast e))
      (by simpa only [Path.extend_one, last, dist_self] using (hpos _ (hlast e)).le)
    refine ⟨s, ⟨hs.1, hs.2.lt_of_ne ?_⟩, he, hout⟩
    intro hz
    simp only [hz, Path.extend_one, last, dist_self] at he
    exact (hpos _ (hlast e)).ne' he.symm
  choose start hs using hstart
  choose finish hf using hfinish
  refine ⟨⟨radius, start, finish, hpos, hdisj, fun e => (hs e).1, fun e => (hf e).1,
    fun e => (hs e).2.1, fun e => (hf e).2.1, ?_⟩⟩
  intro e t ht v hv hz
  have ht0 : 0 ≤ t := (lt_trans (hs e).1.1 ht.1).le
  have ht1 : t ≤ 1 := (lt_trans ht.2 (hf e).1.2).le
  have hout : radius v < dist ((D.route e).extend t) (D.vertex v) := by
    by_cases h0 : first e = v ∧ t < 1 / 3
    · rw [← h0.1]
      exact (hs e).2.2 t ⟨ht.1, h0.2.le⟩
    by_cases h1 : last e = v ∧ 2 / 3 < t
    · rw [← h1.1]
      exact (hf e).2.2 t ⟨h1.2.le, ht.2⟩
    apply hwindow v hv e t
    change (if first e = v then 1 / 3 else 0) ≤ t ∧
      t ≤ (if last e = v then 2 / 3 else 1)
    constructor
    · split
      next he => exact le_of_not_gt fun ht => h0 ⟨he, ht⟩
      next => exact ht0
    · split
      next he => exact le_of_not_gt fun ht => h1 ⟨he, ht⟩
      next => exact ht1
  exact hout.not_ge (Metric.mem_closedBall.mp hz)

/-- The boundary contact of a dart is the cut at that end of its edge. -/
noncomputable def DiskCuts.contact {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (d : G.Dart) : ℂ :=
  (D.route d.1).extend (if d.2 then cuts.finish d.1 else cuts.start d.1)

/-- The contacts distinguish all indexed edge ends, including the two ends of a loop. -/
theorem DiskCuts.contact_injective {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) : Function.Injective cuts.contact := by
  let time (e : Fin G.edges.length) (side : Bool) := if side then cuts.finish e else cuts.start e
  have htime (e : Fin G.edges.length) (side : Bool) : time e side ∈ Ioo 0 1 := by
    cases side
    · exact ⟨(cuts.start_mem e).1, lt_trans (cuts.start_mem e).2 (by norm_num)⟩
    · exact ⟨lt_trans (by norm_num) (cuts.finish_mem e).1, (cuts.finish_mem e).2⟩
  rintro ⟨e, a⟩ ⟨f, b⟩ heq
  change (D.route e).extend (time e a) = (D.route f).extend (time f b) at heq
  have hef : e = f := by
    by_contra hn
    exact h.edge_contacts e f hn _ _ (htime e a) (htime f b) heq
  subst f
  have ht := h.simple e (htime e a) (htime e b) heq
  cases a <;> cases b
  · rfl
  · change cuts.start e = cuts.finish e at ht
    linarith [(cuts.start_mem e).2, (cuts.finish_mem e).1]
  · change cuts.finish e = cuts.start e at ht
    linarith [(cuts.start_mem e).2, (cuts.finish_mem e).1]
  · rfl

/-- The closed trimmed arc includes both boundary contacts. -/
@[expose] noncomputable def DiskCuts.trimmed {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : Set ℂ :=
  (D.route e).extend '' Icc (cuts.start e) (cuts.finish e)

/-- A trimmed arc remains compact. -/
theorem DiskCuts.isCompact_trimmed {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : IsCompact (cuts.trimmed e) :=
  isCompact_Icc.image (D.route e).continuous_extend

/-- The trimmed arcs of distinct edges are disjoint even for edges sharing their original
endpoints. This includes their contacts on the disk boundaries. -/
theorem DiskCuts.trimmed_disjoint {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) : Pairwise fun e f => Disjoint (cuts.trimmed e) (cuts.trimmed f) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
  have interior (i : Fin G.edges.length) :
      Icc (cuts.start i) (cuts.finish i) ⊆ Ioo 0 1 :=
    fun _ ht => ⟨(cuts.start_mem i).1.trans_le ht.1, ht.2.trans_lt (cuts.finish_mem i).2⟩
  exact h.edge_contacts e f hef a b (interior e ha) (interior f hb) heq.symm

end ContinuousDrawing
end Cslib.Complexity.Graph
