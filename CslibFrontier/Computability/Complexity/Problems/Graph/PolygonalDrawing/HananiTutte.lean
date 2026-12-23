/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.CrossingParityColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.CutVertex
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SeparatorSide
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceDartColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Forward
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexParityWords
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport

/-!
# Connectivity cases for polygonal Hanani–Tutte

A regular independently even polygonal drawing of a simple graph yields a numerical
genus-zero rotation preserving the clockwise orders at marked vertices incident only
to evenly crossing pairs. This is the numerical rotation step for the plane version
of [FulekKynclPalvolgyi2017], Theorem 1 and §3 (arXiv:1612.00688v3). The input has
simple polygonal routes and regular contacts. Induction uses the numbers of indexed edges
and distinct declared vertices in lexicographic order, with the connectivity cases from the
source. Componentwise Euler equations give a finite polygonal embedding realizing the
resulting rotation.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

private theorem reach_declared {G : Graph} (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {V : Set ℕ} {K : SimpleGraph V} (hK : ∀ {x y}, K.Adj x y → G.toSimpleGraph.Adj x.val y.val)
    (T : Finset ({w | w ∈ G.vertices} : Set ℕ))
    (hT : ∀ (x : V) (hx : x.val ∈ G.vertices), (⟨x.val, hx⟩ :
      ({w | w ∈ G.vertices} : Set ℕ)) ∉ T)
    {x y : V} (hx : x.val ∈ G.vertices) (hy : y.val ∈ G.vertices) (h : K.Reachable x y) :
    (G.induced.induce
      (T : Set ({w | w ∈ G.vertices} : Set ℕ))ᶜ).Reachable
      ⟨⟨x.val, hx⟩, hT x hx⟩
      ⟨⟨y.val, hy⟩, hT y hy⟩ := by
  let P (z : V) : Prop := ∃ hz : z.val ∈ G.vertices,
    (G.induced.induce (T : Set ({w | w ∈ G.vertices} : Set ℕ))ᶜ).Reachable
      ⟨⟨x.val, hx⟩, hT x hx⟩ ⟨⟨z.val, hz⟩, hT z hz⟩
  suffices P y from this.2
  refine imp_of_adj h (P := P) (fun a b hab ⟨_, hra⟩ => ?_) ⟨hx, .rfl⟩
  obtain ⟨d, _, hd⟩ := Dart.exists_of_adj (hK hab)
  have hb : b.val ∈ G.vertices := hd ▸ RotationSystem.vertex_mem hG d.reverse
  exact ⟨hb, hra.trans (SimpleGraph.Adj.reachable (G := G.induced.induce _) (hK hab))⟩

private theorem exists_small_separator {V : Type*} {K : SimpleGraph V} {k : ℕ}
    (hsize : (k : ℕ∞) < ENat.card V) (h : ¬ IsVertexConnected K k) :
    ∃ (x y : V) (T : Finset V), K.IsVertexSeparator x y T ∧ T.card < k := by
  rw [SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator] at h
  push Not at h
  obtain ⟨x, y, _, T, hT, hsmall⟩ := h hsize
  exact ⟨x, y, T, hT, hsmall⟩

/-- Induction step for a connected regular independently even drawing with at least four
declared vertices. A small separator lets the smaller-drawing premise preserve the marked
successors, and the three-connected case uses crossing parity directly. -/
private theorem HasRegularContacts.exists_numericalGenusZero_of_connected_of_three_lt {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {r : RotationSystem G}
    (hR : D.Realizes r) (hsimple : ∀ i, (D.route i).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hconn : G.induced.Connected)
    (hsize : 3 < ENat.card ({w | w ∈ G.vertices} : Set ℕ))
    (ih : ∀ {H : Graph}, H.edges.length < G.edges.length →
      ∀ {A : PolygonalDrawing H} {s : RotationSystem H} {m : ℕ → Prop},
        A.HasRegularContacts → A.Realizes s → (∀ i, (A.route i).IsSimple) →
        Set.InjOn A.vertex {w | w ∈ H.vertices} →
        (∀ w ∈ H.incidenceVertices, w ∈ H.vertices) →
        (∀ w, Function.Injective fun d : {d : Dart H // d.vertex = w} => d.val.reverse.vertex) →
        A.EvenCrossings m → ∃ t : RotationSystem H, t.NumericalGenusZero ∧
          ∀ d, m d.vertex → t.rotate d = s.rotate d) :
    ∃ t : RotationSystem G, t.NumericalGenusZero ∧
      ∀ d, marked d.vertex → t.rotate d = r.rotate d := by
  classical
  let V : Set ℕ := {w | w ∈ G.vertices}
  let K := G.induced
  by_cases hthree : IsVertexConnected K 3
  · exact hD.exists_numericalGenusZero_of_isVertexConnected hR hsimple hvertices hG heven
      hthree hopposite
  have htwoCard : (2 : ℕ∞) < ENat.card V := (by decide : (2 : ℕ∞) < 3).trans hsize
  by_cases htwo : IsVertexConnected K 2
  · obtain ⟨x, y, T, hT, hcard⟩ := exists_small_separator (k := 3) hsize hthree
    have hne : x ≠ y := by
      intro he
      subst y
      obtain ⟨_, _, hn⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.mp hT
      exact hn .rfl
    have hcard₂ : 2 ≤ T.card :=
      (SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator.mp htwo).2 hne T hT
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
    obtain ⟨hx, hy, hxy⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.mp hT
    let v' : {w : ℕ // w ≠ u.val} := ⟨v.val, fun h => huv (Subtype.ext h.symm)⟩
    let L := G.toSimpleGraph.induce {w | w ≠ u.val ∧ w ≠ v.val}
    have survives (z : V) (hz : z ∉ ({u, v} : Finset V)) : z.val ≠ u.val ∧ z.val ≠ v.val := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or, ← Subtype.val_inj] using hz
    let x' : {w : ℕ // w ≠ u.val ∧ w ≠ v.val} := ⟨x.val, survives x hx⟩
    let y' : {w : ℕ // w ≠ u.val ∧ w ≠ v.val} := ⟨y.val, survives y hy⟩
    apply hD.exists_numericalGenusZero_of_separatingPair hR hsimple hvertices hG hopposite heven
      htwo v' u.property v.property
      (L.connectedComponentMk x') (L.connectedComponentMk y') ?_
      ⟨x', rfl, x.property⟩
      ⟨y', rfl, y.property⟩ ih
    intro he
    have h := SimpleGraph.ConnectedComponent.eq.mp he
    exact hxy (reach_declared hG (V := {w | w ≠ u.val ∧ w ≠ v.val}) (fun h => h) {u, v}
      (fun z _ hz => by
        rcases Finset.mem_insert.mp hz with h | h
        · exact z.property.1 (congrArg Subtype.val h)
        · exact z.property.2 (congrArg Subtype.val (Finset.mem_singleton.mp h)))
      x.property y.property h)
  · obtain ⟨x, y, T, hT, hcard⟩ := exists_small_separator (k := 2) htwoCard htwo
    have hpos : 0 < T.card := by
      obtain ⟨p⟩ := hconn.preconnected x y
      obtain ⟨z, _, hz⟩ := (SimpleGraph.isVertexSeparator_iff_forall_walk.mp hT).2.2 p
      exact Finset.card_pos.mpr ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    obtain ⟨hx, hy, hxy⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.mp hT
    let x' : {w : ℕ // w ≠ v.val} := ⟨x.val, fun h => hx (Finset.mem_singleton.mpr (Subtype.ext h))⟩
    let y' : {w : ℕ // w ≠ v.val} := ⟨y.val, fun h => hy (Finset.mem_singleton.mpr (Subtype.ext h))⟩
    let f : K →g G.toSimpleGraph := ⟨Subtype.val, id⟩
    apply hD.exists_numericalGenusZero_of_cutVertex hR hsimple hvertices hG hopposite heven
      ⟨x', y', (hconn.preconnected v x).map f, (hconn.preconnected v y).map f, ?_⟩ ih
    intro h
    exact hxy (reach_declared hG (V := {w | w ≠ v.val}) (fun h => h) {v}
      (fun z _ hz => z.property (congrArg Subtype.val (Finset.mem_singleton.mp hz)))
      x.property y.property h)

private theorem numericalGenusZero_of_card_le_three {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hnonloop : ∀ d : Dart G, d.reverse.vertex ≠ d.vertex)
    (hopposite : ∀ v, Function.Injective fun d : {d : Dart G // d.vertex = v} =>
      d.val.reverse.vertex)
    (hsize : ENat.card ({w | w ∈ G.vertices} : Set ℕ) ≤ 3) : r.NumericalGenusZero := by
  classical
  let V := {w // w ∈ G.vertices}
  let : Fintype V := inferInstanceAs (Fintype {w // w ∈ G.vertices})
  change ENat.card V ≤ 3 at hsize
  have hcard : Fintype.card V ≤ 3 := by
    rw [ENat.card_eq_coe_fintype_card] at hsize
    exact_mod_cast hsize
  let number (d : Dart G) : ℕ :=
    (Fintype.equivFin V ⟨d.vertex, RotationSystem.vertex_mem hG d⟩).val
  have bound (d : Dart G) : number d < 3 :=
    (Fin.isLt (Fintype.equivFin V _)).trans_le hcard
  have number_eq (a b : Dart G) : number a = number b ↔ a.vertex = b.vertex :=
    ⟨fun h => congrArg Subtype.val ((Fintype.equivFin V).injective (Fin.ext h)),
      fun h => congrArg (fun v : V => (Fintype.equivFin V v).val) (Subtype.ext h)⟩
  have apart (d : Dart G) : number d.reverse ≠ number d :=
    fun h => hnonloop d ((number_eq _ _).mp h)
  have outside (d e : Dart G) (h : e.vertex = d.vertex) (hne : e ≠ d) :
      number e.reverse ≠ number d.reverse := by
    intro hnum
    exact hne (congrArg Subtype.val (hopposite d.vertex
      (a₁ := ⟨e, h⟩) (a₂ := ⟨d, rfl⟩) ((number_eq _ _).mp hnum)))
  apply r.numericalGenusZero_of_vertexEven_dartColors hG
  intro x hx
  let P (d : Dart G) := x d.1 && decide ((number d + 1) % 3 = number d.reverse)
  refine ⟨P, ?_, ?_⟩
  · intro d
    let e := r.rotate d
    have hvertex : e.vertex = d.vertex := r.vertex_rotate d
    by_cases he : e = d
    · have one (a : Dart G) : a ∈ [d] ↔ a.vertex = d.vertex := by
        rw [List.mem_singleton]
        refine ⟨fun h => congrArg Dart.vertex h, fun h => ?_⟩
        obtain ⟨i, hi⟩ := (r.sameCycle_iff d a).mpr h.symm
        rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self he] at hi
        exact hi.symm
      have hx0 := hx d.vertex
      rw [vertexParity_eq_sum_word x d.vertex [d] (by simp) one] at hx0
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hx0
      change P e = P d.reverse
      simp only [he, P, Dart.reverse, hx0, Bool.false_and]
    · have heNum := (number_eq e d).mpr hvertex
      have ha := apart d
      have hb := apart e
      have hab := outside d e hvertex he
      have cover (a : Dart G) : a ∈ [d, e] ↔ a.vertex = d.vertex := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨fun h => h.elim (congrArg Dart.vertex) (fun h => h ▸ hvertex),
          fun h => ?_⟩
        by_contra! hn
        have hnum := (number_eq a d).mpr h
        have hau := apart a
        have had := outside d a h hn.1
        have hae := outside e a (h.trans hvertex.symm) hn.2
        have h₁ := bound d
        have h₂ := bound d.reverse
        have h₃ := bound e.reverse
        have h₄ := bound a.reverse
        omega
      have heq := hx d.vertex
      rw [vertexParity_eq_sum_word x d.vertex [d, e] (by simp [Ne.symm he]) cover] at heq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
      have hlabel : x e.1 = x d.1 := by
        cases hd : x d.1 <;> cases he' : x e.1 <;>
          simp [hd, he', ← Bool.zero_eq_false] at heq ⊢
      have horient : ((number e + 1) % 3 = number e.reverse) ↔
          ((number d.reverse + 1) % 3 = number d.reverse.reverse) := by
        rw [Dart.reverse_reverse]
        have h₁ := bound d
        have h₂ := bound d.reverse
        have h₃ := bound e.reverse
        omega
      change P e = P d.reverse
      simp only [P, hlabel, show d.reverse.1 = d.1 from rfl, horient]
  · intro d
    have h₁ := bound d
    have h₂ := bound d.reverse
    have hn := apart d
    change (P d ^^ P d.reverse) = x d.1
    simp only [P, Dart.reverse_reverse, show d.reverse.1 = d.1 from rfl]
    cases hx' : x d.1
    · rfl
    · by_cases h : (number d + 1) % 3 = number d.reverse
      · have h' : (number d.reverse + 1) % 3 ≠ number d := by omega
        simp [h, h']
      · have h' : (number d.reverse + 1) % 3 = number d := by omega
        simp [h, h']

/-- The numerical rotation step of the unified Hanani–Tutte theorem for simple graphs
([FulekKynclPalvolgyi2017], Theorem 1, arXiv:1612.00688v3). A regular polygonal
drawing with simple routes and even crossings of independent edge pairs admits a
genus-zero rotation on the same indexed graph. It agrees with the drawing at every
marked vertex whose incident edge pairs cross evenly. -/
private theorem HasRegularContacts.exists_numericalGenusZero_of_evenCrossings {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {r : RotationSystem G}
    (hR : D.Realizes r) (hsimple : ∀ i, (D.route i).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked) :
    ∃ t : RotationSystem G, t.NumericalGenusZero ∧
      ∀ d, marked d.vertex → t.rotate d = r.rotate d := by
  classical
  let V : Set ℕ := {w | w ∈ G.vertices}
  let K := G.induced
  by_cases hsize : ENat.card V ≤ 3
  · exact ⟨r, numericalGenusZero_of_card_le_three r hG hD.reverse_vertex_ne hopposite hsize,
      fun _ _ => rfl⟩
  by_cases hc : K.Connected
  · apply hD.exists_numericalGenusZero_of_connected_of_three_lt hR hsimple hvertices hG
      hopposite heven hc (lt_of_not_ge hsize)
    intro H hsmall A s m hreg hreal hs hv hd ho hm
    exact hreg.exists_numericalGenusZero_of_evenCrossings hreal hs hv hd ho hm
  apply r.exists_numericalGenusZero_agreeing_on_of_components hG marked
  intro root hroot
  let H := G.componentGraph root
  let keep : Fin H.edges.length ↪ Fin G.edges.length :=
    (G.componentEdgeEquiv root).toEmbedding.trans (Function.Embedding.subtype _)
  have edge_le : H.edges.length ≤ G.edges.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective keep keep.injective
  have v_subset : G.componentVertexSet root ⊆ G.vertices.toFinset := Finset.filter_subset _ _
  have v_lt : H.vertices.toFinset.card < G.vertices.toFinset.card := by
    have eq : H.vertices.toFinset = G.componentVertexSet root :=
      Finset.ext fun v => List.mem_toFinset.trans (G.mem_componentGraph_vertices root v)
    rw [eq]
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨v_subset, ?_⟩)
    intro he
    have hroot' (w : V) : RotationCertificate.SameComponent G root w.val := by
      have hw := List.mem_toFinset.mpr w.property
      rw [← he] at hw
      exact (Finset.mem_filter.mp hw).2
    exact hc {
      preconnected := fun x y => (hroot' x).2.2.symm.trans (hroot' y).2.2
      nonempty := ⟨⟨root, hroot⟩⟩ }
  have hdecl := G.componentGraph_endpoints_declared root hG
  have hlabels : Set.MapsTo id {w | w ∈ H.vertices} {w | w ∈ G.vertices} :=
    fun w hw => List.mem_toFinset.mp (v_subset ((G.mem_componentGraph_vertices root w).mp hw))
  have hEnds (i : Fin H.edges.length) (b : Bool) :
      Dart.vertex (G := G) (keep i, b) = Dart.vertex (G := H) (i, b) :=
    (G.vertex_componentEdgeEquiv root i b).symm
  let A := D.subdrawing keep id hEnds
  have hregular : A.HasRegularContacts :=
    hD.subdrawing keep id hEnds hdecl hlabels (Set.injOn_id _)
  have hop (w : ℕ) : Function.Injective fun d : {d : Dart H // d.vertex = w} =>
      d.val.reverse.vertex := by
    let j := G.componentDartEquiv root hG
    intro d f he
    have sources (a : {d : Dart H // d.vertex = w}) : (j a.val).val.vertex = w :=
      (G.vertex_componentDartEquiv root hG a.val).trans a.property
    have targets (a : Dart H) : (j a).val.reverse.vertex = a.reverse.vertex :=
      (congrArg Dart.vertex (G.componentDartEquiv_reverse root hG a)).symm.trans
        (G.vertex_componentDartEquiv root hG a.reverse)
    have hj := hopposite w (a₁ := ⟨(j d.val).val, sources d⟩)
      (a₂ := ⟨(j f.val).val, sources f⟩) ((targets d.val).trans (he.trans (targets f.val).symm))
    have hd : (j d.val).val = (j f.val).val :=
      congrArg (fun z : {a : Dart G // a.vertex = w} => z.val) hj
    exact Subtype.ext (j.injective (Subtype.ext hd))
  exact hregular.exists_numericalGenusZero_of_evenCrossings
    (hR.of_component_subdrawing root hG (fun _ => rfl)) (fun i => hsimple (keep i))
    (hvertices.comp (Set.injOn_id _) hlabels) hdecl hop
    (heven.of_route_restriction keep id hEnds hdecl (Set.injOn_id _) (fun _ => rfl))
termination_by (G.edges.length, G.vertices.toFinset.card)
decreasing_by
  · exact Prod.Lex.left _ _ hsmall
  · rcases lt_or_eq_of_le edge_le with hl | he
    · exact Prod.Lex.left _ _ hl
    · exact Prod.lex_iff.mpr (.inr ⟨he, v_lt⟩)

/-- The polygonal version of the unified Hanani–Tutte theorem for simple graphs
([FulekKynclPalvolgyi2017], Theorem 1, arXiv:1612.00688v3). A regular independently
even drawing with simple polygonal routes has a polygonal embedding preserving the
clockwise rotation at each marked vertex. The parity premise includes all pairs of
distinct edges with a common marked endpoint. -/
theorem HasRegularContacts.exists_embedding_of_evenCrossings {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {r : RotationSystem G}
    (hR : D.Realizes r) (hsimple : ∀ i, (D.route i).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked) :
    ∃ (E : PolygonalDrawing G) (t : RotationSystem G), E.IsEmbedding ∧ E.Realizes t ∧
      ∀ d, marked d.vertex → t.rotate d = r.rotate d := by
  obtain ⟨t, ht, hagree⟩ :=
    hD.exists_numericalGenusZero_of_evenCrossings hR hsimple hvertices hG hopposite heven
  obtain ⟨E, hE, hreal⟩ := t.exists_polygonalDrawing hG ht
  exact ⟨E, t, hE, hreal, hagree⟩

end Cslib.Complexity.Graph.PolygonalDrawing
