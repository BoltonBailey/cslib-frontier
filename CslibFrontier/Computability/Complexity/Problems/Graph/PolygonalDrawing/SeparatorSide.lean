/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.PathMarker
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity

/-!
# Smaller polygonal drawings at a separating pair

A path through a different interior supplies a marker edge to one side. Both of its
terminal edge occurrences are omitted from the side, so the augmented drawing is smaller.
This is the smaller-drawing construction in [FulekKynclPalvolgyi2017], §3, Case 2.
The marker represents the added terminal edge in their proof. The indexed polygonal
model records its endpoint directions and the correspondence of retained darts.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

/-- A regular drawing of one augmented side, with its rotation and its dart map into the source. -/
structure SeparatorSideDrawing {G : Graph} (D : PolygonalDrawing G) (marked : ℕ → Prop)
    (a b : Dart G) (S : Finset ℕ) where
  /-- The augmented side has strictly fewer edge occurrences than the source. -/
  fewerEdges : (G.separatorSideWithMarker a.vertex b.vertex S).edges.length < G.edges.length
  /-- The augmented side declares every edge endpoint. -/
  endpointsDeclared : ∀ w ∈ (G.separatorSideWithMarker a.vertex b.vertex S).incidenceVertices,
    w ∈ (G.separatorSideWithMarker a.vertex b.vertex S).vertices
  /-- The marker and the retained original routes. -/
  drawing : PolygonalDrawing (G.separatorSideWithMarker a.vertex b.vertex S)
  /-- The clockwise rotation realized by the drawing. -/
  rotation : RotationSystem (G.separatorSideWithMarker a.vertex b.vertex S)
  /-- The original darts, with the marker darts mapped to the chosen outgoing darts. -/
  liftDart : Dart (G.separatorSideWithMarker a.vertex b.vertex S) ↪ Dart G
  /-- The sides use the original vertex positions. -/
  vertex_eq : drawing.vertex = D.vertex
  /-- Each side edge after the marker keeps its original route. -/
  retained_route (e : Fin (G.separatorSide a.vertex b.vertex S).edges.length) :
    drawing.route e.succ = D.route (G.separatorSideEdgeEquiv a.vertex b.vertex S e).val
  /-- The marker and all retained routes are simple. -/
  simple (e : Fin (G.separatorSideWithMarker a.vertex b.vertex S).edges.length) :
    (drawing.route e).IsSimple
  /-- Contacts in the augmented drawing are regular. -/
  regular : drawing.HasRegularContacts
  /-- Independence and the marks impose the same even-crossing conditions. -/
  even : drawing.EvenCrossings marked
  /-- Declared vertices have distinct positions. -/
  verticesInjective : Set.InjOn drawing.vertex
    {w | w ∈ (G.separatorSideWithMarker a.vertex b.vertex S).vertices}
  /-- Every vertex has distinct opposite endpoints. -/
  oppositeInjective (w : ℕ) : Function.Injective fun d :
    {d : Dart (G.separatorSideWithMarker a.vertex b.vertex S) // d.vertex = w} =>
    d.val.reverse.vertex
  /-- The drawing realizes the supplied rotation. -/
  realizes : drawing.Realizes rotation
  /-- The marker uses the chosen original dart at each end. -/
  lift_marker (tag : Bool) : liftDart (0, tag) = if tag then b else a
  /-- A retained dart has its original edge index and end tag. -/
  lift_retained (e : Fin (G.separatorSide a.vertex b.vertex S).edges.length) (tag : Bool) :
    liftDart (e.succ, tag) = ((G.separatorSideEdgeEquiv a.vertex b.vertex S e).val, tag)
  /-- The dart map preserves the source vertex and outgoing direction. -/
  lift_vertex_direction (d : Dart (G.separatorSideWithMarker a.vertex b.vertex S)) :
    (liftDart d).vertex = d.vertex ∧ drawing.direction d = D.direction (liftDart d)

/-- Draw one separator side with a simple marker whose rays come from two darts into
a disjoint interior. An induced path connects their inner ends. The marker consumes
one edge, and the two distinct terminal edges of the path lie outside the retained side,
giving a strict edge-count decrease. The smaller drawing satisfies the same regularity,
incidence, and parity conditions. Its realized rotation reads the original outgoing
directions of the retained darts and the two chosen marker darts. -/
theorem HasRegularContacts.exists_smaller_separatorSide {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    (a b : Dart G) (hab : a.vertex ≠ b.vertex) (S : Finset ℕ) {T : Set ℕ}
    (hS : a.vertex ∉ S ∧ b.vertex ∉ S) (hT : a.vertex ∉ T ∧ b.vertex ∉ T)
    (hdisj : Disjoint (S : Set ℕ) T)
    (ha : a.reverse.vertex ∈ T) (hb : b.reverse.vertex ∈ T)
    (hreach : (G.toSimpleGraph.induce T).Reachable ⟨a.reverse.vertex, ha⟩ ⟨b.reverse.vertex, hb⟩) :
    Nonempty (SeparatorSideDrawing D marked a b S) := by
  let H := G.separatorSide a.vertex b.vertex S
  let J := G.separatorSideWithMarker a.vertex b.vertex S
  let u := a.vertex
  let v := b.vertex
  let keep := G.separatorSideEdges u v S
  let index := G.separatorSideEdgeEquiv u v S
  let edges : Fin H.edges.length ↪ Fin G.edges.length :=
    index.toEmbedding.trans (Function.Embedding.subtype _)
  have hEnd (e : Fin H.edges.length) (tag : Bool) :
      Dart.vertex (G := G) (edges e, tag) = Dart.vertex (G := H) (e, tag) :=
    G.vertex_separatorSideEdgeEquiv u v S e tag
  have hnot (w : ℕ) (hw : w ∈ T) : ¬(w ∈ S ∨ w = u ∨ w = v) := by
    rintro (h | rfl | rfl)
    · exact Set.disjoint_left.mp hdisj h hw
    · exact hT.1 hw
    · exact hT.2 hw
  have heOut (d : Dart G) (hd : d.vertex ∈ T) : d.1 ∉ keep :=
    fun h => hnot _ hd (((G.mem_separatorSideEdges u v S d.1).mp h).2 d.2)
  have hne : a.1 ≠ b.1 := by
    intro h
    rcases Dart.eq_or_eq_reverse_of_edge_eq (d := b) (e := a) h.symm with hb' | hb'
    · exact hab (congrArg Dart.vertex hb'.symm)
    · exact hT.2 (hb'.symm ▸ ha)
  have hca : a.1 ∉ keep := heOut a.reverse ha
  have hcb : b.1 ∉ keep := heOut b.reverse hb
  have hcab : a.1 ∉ insert b.1 keep := fun h =>
    (Finset.mem_insert.mp h).elim hne hca
  have hcount := (insert a.1 (insert b.1 keep)).card_le_univ
  rw [Finset.card_insert_of_notMem hcab, Finset.card_insert_of_notMem hcb,
    Fintype.card_fin] at hcount
  have hsmall : J.edges.length < G.edges.length := by
    change (List.ofFn (fun i : Fin keep.card => G.edges[keep.orderEmbOfFin rfl i])).length + 1 < _
    rw [List.length_ofFn]
    omega
  obtain ⟨n, path, inner, hstart, hfinish, hfrom, hto, heInj, hiInj, hin⟩ :=
    Dart.exists_path_of_induced_reachable a b hT.1 hT.2
      (fun h => hab (congrArg Dart.vertex h)) ha hb hreach
  have hinT (i : Fin n) : inner i ∈ T := (hin i).choose
  let site : Fin (n + 1 + 1) → ℕ := Fin.cons u (Fin.snoc inner v)
  have hu : site 0 = u := rfl
  have hv : site (Fin.last (n + 1)) = v := by simp [site]
  have hfull_inj : Function.Injective site := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, he⟩
      revert he
      refine Fin.lastCases ?_ (fun k he => ?_) i
      · rw [Fin.snoc_last]
        exact hab.symm
      · rw [Fin.snoc_castSucc] at he
        apply hT.1
        change u ∈ T
        rw [← he]
        exact hinT k
    · apply Fin.snoc_injective_of_injective hiInj
      rintro ⟨i, he⟩
      apply hT.2
      change v ∈ T
      rw [← he]
      exact hinT i
  have fromSite (i : Fin (n + 1)) : (path i).vertex = site i.castSucc := by
    rw [hfrom i]
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp only [site, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.cases_succ]
  have toSite (i : Fin (n + 1)) : (path i).reverse.vertex = site i.succ := by
    rw [hto i]
    change Fin.lastCases (motive := fun _ => ℕ) v inner i =
      Fin.snoc (α := fun _ => ℕ) inner v i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.lastCases_last, Fin.snoc_last]
    · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have hAway (i : Fin (n + 1 + 1)) (hi : site i ∈ H.vertices) :
      i = 0 ∨ i = Fin.last (n + 1) := by
    have hw := ((G.mem_separatorSide_vertices u v S _).mp hi).2
    revert hw
    refine Fin.cases (fun _ => .inl rfl) (fun j => ?_) i
    refine Fin.lastCases (fun _ => .inr (Fin.succ_last _)) (fun k hk => ?_) j
    exact (hnot _ (hinT k) (by simpa only [site, Fin.cons_succ, Fin.snoc_castSucc] using hk)).elim
  have hpathOut (i : Fin (n + 1)) : (path i).1 ∉ keep := by
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [hstart]
      exact hca
    · apply heOut (path k.succ)
      rw [hfrom]
      exact hinT k
  have hNo (e : Fin H.edges.length) (h : ∃ tag, Dart.vertex (G := H) (e, tag) = site 0)
      (tag : Bool) : Dart.vertex (G := H) (e, tag) ≠ site (Fin.last (n + 1)) := by
    obtain ⟨t, he⟩ := h
    intro hd
    rw [← hEnd, hu] at he
    rw [← hEnd, hv] at hd
    have heS := ((G.mem_separatorSideEdges u v S (edges e)).mp (index e).property).1
    have hNu (z : ℕ) (hz : z = u) : z ∉ S := hz.symm ▸ hS.1
    have hNv (z : ℕ) (hz : z = v) : z ∉ S := hz.symm ▸ hS.2
    cases t <;> cases tag
    · exact hab (he.symm.trans hd)
    · exact heS.elim (hNu _ he) (hNv _ hd)
    · exact heS.elim (hNv _ hd) (hNu _ he)
    · exact hab (he.symm.trans hd)
  have hU : site 0 ∈ H.vertices := (G.mem_separatorSide_vertices u v S _).mpr
    ⟨RotationSystem.vertex_mem hG a, .inr (.inl rfl)⟩
  have hV : site (Fin.last (n + 1)) ∈ H.vertices := by
    rw [hv, G.mem_separatorSide_vertices]
    exact ⟨RotationSystem.vertex_mem hG b, .inr (.inr rfl)⟩
  have hdraw := hD.exists_even_path_marker heven edges hEnd
    (G.separatorSide_endpoints_declared u v S hG)
    (fun w hw => ((G.mem_separatorSide_vertices u v S w).mp hw).1)
    path heInj site hfull_inj fromSite toSite hU hV hAway (fun i e he => hpathOut i (by
      rw [he]
      exact (index e).property)) hNo
  rw [hu, hv] at hdraw
  obtain ⟨A, hdecl, hvertex, hroute, hsim, hreg, hgerm, hEven⟩ := hdraw
  have hsimpleA : ∀ e, (A.route e).IsSimple :=
    Fin.cases hsim (fun e => hroute e ▸ hsimple (edges e))
  have hret (e : Fin H.edges.length) (tag : Bool) :
      Dart.vertex (G := J) (e.succ, tag) = Dart.vertex (G := G) (edges e, tag) := (hEnd e tag).symm
  have hmark (tag : Bool) :
      Dart.vertex (G := J) (0, tag) = (if tag then b else a).vertex := by
    cases tag <;> rfl
  let liftDart (d : Dart J) : Dart G :=
    Fin.cases (fun tag => if tag then b else a) (fun e tag => (edges e, tag)) d.1 d.2
  have hOut (tag : Bool) (e : Fin H.edges.length) : (liftDart (0, tag)).1 ≠ edges e := by
    cases tag
    · intro he
      apply hca
      rw [show a.1 = edges e from he]
      exact (index e).property
    · intro he
      apply hcb
      rw [show b.1 = edges e from he]
      exact (index e).property
  have hLift : Function.Injective liftDart := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨f, rfl⟩
    · cases x <;> cases y
      · rfl
      · exact (hne (congrArg Prod.fst h)).elim
      · exact (hne (congrArg Prod.fst h.symm)).elim
      · rfl
    · exact (hOut x f (congrArg Prod.fst h)).elim
    · exact (hOut y e (congrArg Prod.fst h.symm)).elim
    · change ((edges e, x) : Dart G) = (edges f, y) at h
      have htag : x = y := congrArg Prod.snd h
      exact Prod.ext (congrArg Fin.succ (edges.injective (congrArg Prod.fst h))) htag
  rw [hu, hv] at hNo
  have hMixed (e : Fin H.edges.length) (x y : Bool)
      (h : Dart.vertex (G := J) (0, x) = Dart.vertex (G := J) (e.succ, y))
      (hr : Dart.vertex (G := J) (0, !x) = Dart.vertex (G := J) (e.succ, !y)) : False := by
    cases x
    · exact hNo e ⟨y, h.symm⟩ (!y) hr.symm
    · exact hNo e ⟨!y, hr.symm⟩ y h.symm
  have hOpp (d f : Dart J) (h : d.vertex = f.vertex)
      (hr : d.reverse.vertex = f.reverse.vertex) : d = f := by
    rcases d with ⟨i, x⟩
    rcases f with ⟨j, y⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨f, rfl⟩
    · cases x <;> cases y
      · rfl
      · exact (hab h).elim
      · exact (hab h.symm).elim
      · rfl
    · exact (hMixed f x y h hr).elim
    · exact (hMixed e y x h.symm hr.symm).elim
    · have h' := (hret e x).symm.trans (h.trans (hret f y))
      have hr' := (hret e (!x)).symm.trans (hr.trans (hret f (!y)))
      exact hLift (congrArg Subtype.val (hopposite _ (a₁ := ⟨(edges e, x), rfl⟩)
        (a₂ := ⟨(edges f, y), h'.symm⟩) hr'))
  let r := A.rotationOfDirections (hreg.directions_injective hsimpleA)
  have hReal : A.Realizes r := A.realizes_rotationOfDirections
    (fun d => (hsimpleA d.1).germ_ne_zero d.2) (hreg.directions_injective hsimpleA)
  refine ⟨{
    fewerEdges := hsmall
    endpointsDeclared := hdecl
    drawing := A
    rotation := r
    liftDart := ⟨liftDart, hLift⟩
    vertex_eq := hvertex
    retained_route := hroute
    simple := hsimpleA
    regular := hreg
    even := hEven
    verticesInjective := ?_
    oppositeInjective := fun _ d f he =>
      Subtype.ext (hOpp d.val f.val (d.property.trans f.property.symm) he)
    realizes := hReal
    lift_marker := fun _ => rfl
    lift_retained := fun _ _ => rfl
    lift_vertex_direction := ?_ }⟩
  · intro w hw z hz he
    rw [hvertex] at he
    exact hvertices ((G.mem_separatorSide_vertices u v S w).mp hw).1
      ((G.mem_separatorSide_vertices u v S z).mp hz).1 he
  · rintro ⟨i, tag⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩
    · refine ⟨(hmark tag).symm, ?_⟩
      obtain ⟨c, hc, he⟩ := hgerm tag
      change (↑((A.route 0).germ tag).arg : Real.Angle) =
        ↑(D.germ (if tag then b else a)).arg
      simp only [he, hstart, hfinish, apply_ite D.germ, Complex.real_smul,
        Complex.arg_ofReal_mul hc]
    · refine ⟨(hret e tag).symm, ?_⟩
      change (↑((A.route e.succ).germ tag).arg : Real.Angle) =
        ↑((D.route (edges e)).germ tag).arg
      rw [hroute]

end Cslib.Complexity.Graph.PolygonalDrawing
