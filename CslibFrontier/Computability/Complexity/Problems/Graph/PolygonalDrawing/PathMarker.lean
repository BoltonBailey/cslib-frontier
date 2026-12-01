/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.DartSequenceReplacement
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Algebra.BigOperators.Fin

/-!
# Adding a separator edge from an alternate path

An alternate path contributes a simple marker route to a retained subgraph. Its first and
last rays give the marker directions, and its crossing parity against each retained edge
is the sum of the parities along the path.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

private def prependRoute {G H : Graph} (D : PolygonalDrawing G)
    (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (hEnds : ∀ e b, Dart.vertex (G := G) (edges e, b) = Dart.vertex (G := H) (e, b))
    (u v : ℕ) (q : Route) (hfirst : q.start = D.vertex u) (hlast : q.finish = D.vertex v) :
    PolygonalDrawing ⟨H.vertices, (u, v) :: H.edges⟩ :=
  ⟨D.vertex, Fin.cases q (fun e => D.route (edges e)), by
    intro i b
    refine Fin.cases ?_ (fun e => ?_) i
    · cases b
      · exact hfirst
      · exact hlast
    · exact (D.endpoint_eq (edges e) b).trans (congrArg D.vertex (hEnds e b))⟩

private noncomputable abbrev interior {G : Graph} {A : PolygonalDrawing G} (i : A.SegmentIndex) :=
  openSegment ℝ (A.segmentStart i) (A.segmentFinish i)

private noncomputable abbrev line {G : Graph} {A : PolygonalDrawing G} (i : A.SegmentIndex) :=
  affineSpan ℝ ({A.segmentStart i, A.segmentFinish i} : Set ℂ)

private theorem prependRoute_hasRegularContacts {G H : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (hEnds : ∀ e b, Dart.vertex (G := G) (edges e, b) = Dart.vertex (G := H) (e, b))
    (hdecl : ∀ w ∈ H.incidenceVertices, w ∈ H.vertices)
    (hV : ∀ w ∈ H.vertices, w ∈ G.vertices)
    {u v : ℕ} {q p : Route} (hfirst : q.start = D.vertex u) (hlast : q.finish = D.vertex v)
    (hsimple : q.IsSimple) (hq : q.HasRegularSelfContacts)
    {K : Set ℂ} (hcontacts : Route.PreservesContactsOn p q K)
    (hKvertex : ∀ w ∈ H.vertices, D.vertex w ∈ K)
    (hKroute : ∀ e, (D.route (edges e)).support ⊆ K)
    (hpath_vertex : ∀ w ∈ H.vertices, D.vertex w ∈ p.support → w = u ∨ w = v)
    (label : Fin p.segments ↪ D.SegmentIndex)
    (hlabel : ∀ k e, (label k).1 ≠ edges e)
    (hends : ∀ k, (p.point k.castSucc = D.segmentStart (label k) ∧
        p.point k.succ = D.segmentFinish (label k)) ∨
      (p.point k.castSucc = D.segmentFinish (label k) ∧
        p.point k.succ = D.segmentStart (label k))) :
    (prependRoute D edges hEnds u v q hfirst hlast).HasRegularContacts := by
  let A := prependRoute D edges hEnds u v q hfirst hlast
  let old : ((e : Fin H.edges.length) × Fin (D.route (edges e)).segments) ↪ D.SegmentIndex :=
    edges.sigmaMap (fun _ => Function.Embedding.refl _)
  let marker (k : Fin q.segments) : A.SegmentIndex := ⟨0, k⟩
  have hold {z : ℂ} (e : Fin H.edges.length) (i : Fin (D.route (edges e)).segments)
      (hi : z ∈ interior (A := A) ⟨e.succ, i⟩) : z ∈ K :=
    hKroute e (Set.mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ _ _ hi⟩)
  have hseg (k : Fin q.segments) {s : ℝ} (hs : s ∈ Set.Icc 0 1) (hk : q.eval k s ∈ K) :
      ∃ j : Fin p.segments, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (D.route (label j).1).eval (label j).2 t = q.eval k s ∧
          (s ∈ Set.Ioo 0 1 ↔ t ∈ Set.Ioo 0 1) := by
    obtain ⟨j, r, hr, he, ho⟩ := hcontacts.visits k hs hk
    rcases hends j with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨j, r, hr, ?_, ho⟩
      change AffineMap.lineMap (D.segmentStart (label j)) (D.segmentFinish (label j)) r = _
      rwa [← ha, ← hb]
    · refine ⟨j, 1 - r, Route.endTime_mem true hr, ?_, ho.trans ?_⟩
      · change AffineMap.lineMap (D.segmentStart (label j)) (D.segmentFinish (label j)) (1 - r) = _
        rwa [AffineMap.lineMap_apply_one_sub, ← ha, ← hb]
      · constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hopen (z : ℂ) (hz : z ∈ K) :
      ∃ lift : {i : A.SegmentIndex // z ∈ interior i} → D.SegmentIndex,
        Function.Injective lift ∧ ∀ i, z ∈ interior (lift i) ∧ line i.val = line (lift i) := by
    obtain ⟨f, hf⟩ := hcontacts.open_segments z hz
    let lift (e : Fin (H.edges.length + 1)) :
        (k : Fin (A.route e).segments) → z ∈ interior (A := A) ⟨e, k⟩ → D.SegmentIndex :=
      Fin.cases (fun k hk => label (f ⟨k, hk⟩).val) (fun e k _ => old ⟨e, k⟩) e
    refine ⟨fun i => lift i.val.1 i.val.2 i.property, ?_, ?_⟩
    · rintro ⟨⟨e, i⟩, hi⟩ ⟨⟨g, j⟩, hj⟩ he
      apply Subtype.ext
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ g with rfl | ⟨g, rfl⟩
      · have he' : (f ⟨i, hi⟩).val = (f ⟨j, hj⟩).val := label.injective he
        exact congrArg marker (congrArg Subtype.val (f.injective (Subtype.ext he')))
      · exact (hlabel (f ⟨i, hi⟩).val g (congrArg Sigma.fst he)).elim
      · exact (hlabel (f ⟨j, hj⟩).val e (congrArg Sigma.fst he.symm)).elim
      · exact congrArg (fun k : (e : Fin H.edges.length) ×
            Fin (D.route (edges e)).segments => (⟨k.1.succ, k.2⟩ : A.SegmentIndex))
          (old.injective he)
    · rintro ⟨⟨e, k⟩, hk⟩
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩
      · let j := (f ⟨k, hk⟩).val
        have hj := (f ⟨k, hk⟩).property
        have hs := hf ⟨k, hk⟩
        change z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) at hj
        change line (marker k) = affineSpan ℝ ({p.point j.castSucc, p.point j.succ} : Set ℂ) at hs
        change z ∈ interior (label j) ∧ line (marker k) = line (label j)
        rw [hs]
        rcases hends j with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hj ⊢
        · exact ⟨hj, rfl⟩
        · rw [openSegment_symm] at hj
          exact ⟨hj, congrArg (affineSpan ℝ) (Set.pair_comm _ _)⟩
      · exact ⟨hk, rfl⟩
  have hmarker {z : ℂ} (hz : z ∉ K) (i : A.SegmentIndex) (hi : z ∈ interior i) :
      ∃ k, marker k = i := by
    rcases i with ⟨e, k⟩
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩
    · exact ⟨k, rfl⟩
    · exact (hz (hold e k hi)).elim
  have hpair (i j : A.SegmentIndex) (hij : i.1 ≠ j.1) {s t : ℝ}
      (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
      (he : (A.route i.1).eval i.2 s = (A.route j.1).eval j.2 t) :
      (s ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1) ∨
        (s ∉ Set.Ioo 0 1 ∧ t ∉ Set.Ioo 0 1 ∧
          (A.route i.1).eval i.2 s ∈ D.vertex '' {w | w ∈ H.vertices}) := by
    have mixed (e : Fin H.edges.length) (k : Fin q.segments)
        (l : Fin (D.route (edges e)).segments) {a b : ℝ}
        (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
        (heq : q.eval k a = (D.route (edges e)).eval l b) :
        (a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1) ∨
          (a ∉ Set.Ioo 0 1 ∧ b ∉ Set.Ioo 0 1 ∧
            q.eval k a ∈ D.vertex '' {w | w ∈ H.vertices}) := by
      obtain ⟨j, r, hr, hrEq, hopen⟩ :=
        hseg k ha (heq.symm ▸ hKroute e ((D.route (edges e)).at_mem_support l hb))
      rcases hD.edge_contact_cases (label j) ⟨edges e, l⟩ (hlabel j e) hr hb (hrEq.trans heq)
        with ⟨hr', hb'⟩ | ⟨_, tag, hp, heEnd, _⟩
      · exact .inl ⟨hopen.mpr hr', hb'⟩
      · refine .inr ⟨fun h => ?_, fun h => ?_, ?_⟩
        · exact (D.route (label j).1).not_atEnd_of_mem_Ioo _ (hopen.mp h) _ hp
        · exact (D.route (edges e)).not_atEnd_of_mem_Ioo _ h _ heEnd
        · refine ⟨Dart.vertex (e, tag), RotationSystem.vertex_mem hdecl (e, tag), ?_⟩
          rw [← hEnds e tag, ← D.endpoint_eq, ← (D.route (edges e)).at_eq_endpoint l hb tag heEnd]
          exact heq.symm
    rcases i with ⟨i, k⟩
    rcases j with ⟨j, l⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
    · exact (hij rfl).elim
    · exact mixed b k l hs ht he
    · rcases mixed a l k ht hs he.symm with ⟨ht', hs'⟩ | ⟨ht', hs', hv'⟩
      · exact .inl ⟨hs', ht'⟩
      · exact .inr ⟨hs', ht', he.symm ▸ hv'⟩
    · change (D.route (edges a)).eval k s = (D.route (edges b)).eval l t at he
      have hne := edges.injective.ne (fun h => hij (congrArg Fin.succ h))
      rcases hD.edge_contact_cases ⟨edges a, k⟩ ⟨edges b, l⟩ hne hs ht he
        with h | ⟨ba, bb, ha, hb, _⟩
      · exact .inl h
      · refine .inr ⟨fun h => ?_, fun h => ?_,
          ⟨Dart.vertex (a, ba), RotationSystem.vertex_mem hdecl (a, ba), ?_⟩⟩
        · exact (D.route (edges a)).not_atEnd_of_mem_Ioo _ h _ ha
        · exact (D.route (edges b)).not_atEnd_of_mem_Ioo _ h _ hb
        · rw [← hEnds a ba, ← D.endpoint_eq]
          exact ((D.route (edges a)).at_eq_endpoint k hs ba ha).symm
  have hclosed (i j : A.SegmentIndex) (hij : i.1 ≠ j.1) (b : Bool) :
      (if b then A.segmentFinish i else A.segmentStart i) ∉ interior j := by
    intro h
    change _ ∈ openSegment ℝ (A.segmentStart j) (A.segmentFinish j) at h
    rw [openSegment_eq_image_lineMap] at h
    obtain ⟨t, ht, he⟩ := h
    let s := Route.endTime b 0
    have hs : s ∈ Set.Icc 0 1 := Route.endTime_mem b (Set.left_mem_Icc.mpr zero_le_one)
    have hso : s ∉ Set.Ioo 0 1 := by cases b <;> simp [s, Route.endTime]
    have ht' : t ∈ Set.Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
    have he' : (A.route i.1).eval i.2 s = if b then A.segmentFinish i else A.segmentStart i := by
      cases b <;> simp [s, Route.endTime, Route.eval, segmentStart, segmentFinish]
    rcases hpair i j hij hs ht' (he'.trans he.symm) with ⟨hs', _⟩ | ⟨_, ht'', _⟩
    · exact hso hs'
    · exact ht'' ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases hq.points_injective (fun e => hD.points_injective (edges e))
  · intro e
    refine Fin.cases ?_ (fun e k t ht w hw he => ?_) e
    · intro k t ht w hw he
      change q.eval k t = D.vertex w at he
      have hm : D.vertex w ∈ q.support ∩ K := ⟨he ▸ q.at_mem_support k ht, hKvertex w hw⟩
      rw [hcontacts.support_eq] at hm
      have hne : q.start ≠ q.finish := fun h =>
        Fin.succ_ne_zero (Fin.last q.bends) (hq.points_injective h).symm
      rcases hpath_vertex w hw hm.1 with rfl | rfl
      · exact ⟨false, hsimple.atEnd_of_eval_eq_endpoint hne k ht false (he.trans hfirst.symm),
          rfl⟩
      · exact ⟨true, hsimple.atEnd_of_eval_eq_endpoint hne k ht true (he.trans hlast.symm),
          rfl⟩
    · obtain ⟨b, hb, heq⟩ := hD.vertex_contacts (edges e) k t ht w (hV w hw) he
      exact ⟨b, hb, (hEnds e b).symm.trans heq⟩
  · intro i j
    by_cases h : i.1 = j.1
    · obtain ⟨e, k⟩ := i
      obtain ⟨f, l⟩ := j
      change e = f at h
      subst f
      revert k l
      refine Fin.cases (fun k l => ⟨hq.points_avoid_open _ _, hq.points_avoid_open _ _⟩)
        (fun e k l => hD.endpoints_avoid_interiors ⟨edges e, k⟩ ⟨edges e, l⟩) e
    · exact ⟨hclosed i j h false, hclosed i j h true⟩
  · intro i j hij z hi hj
    by_cases h : z ∈ K
    · obtain ⟨f, hf, hline⟩ := hopen z h
      have hi' := hline ⟨i, hi⟩
      have hj' := hline ⟨j, hj⟩
      intro he
      exact hD.lines_ne_at_intersections _ _
        (hf.ne (fun heq => hij (congrArg Subtype.val heq))) z hi'.1 hj'.1
        (hi'.2.symm.trans (he.trans hj'.2))
    · obtain ⟨k, rfl⟩ := hmarker h i hi
      obtain ⟨l, rfl⟩ := hmarker h j hj
      exact hq.lines_ne k l (fun he => hij (congrArg marker he)) z hi hj
  · intro f z hf
    by_cases h : z ∈ K
    · obtain ⟨lift, hinj, hline⟩ := hopen z h
      let g : Fin 3 ↪ D.SegmentIndex := ⟨fun k => lift ⟨f k, hf k⟩,
        fun _ _ he => f.injective (congrArg Subtype.val (hinj he))⟩
      exact hD.no_open_triple g z (fun k => (hline ⟨f k, hf k⟩).1)
    · choose k hk using fun i => hmarker h (f i) (hf i)
      have kinj : Function.Injective k := fun i j he =>
        f.injective ((hk i).symm.trans ((congrArg marker he).trans (hk j)))
      have hmem (i : Fin 3) : z ∈ interior (marker (k i)) := (hk i).symm ▸ hf i
      exact hq.no_open_triple (k 0) (k 1) (k 2) (kinj.ne (by decide))
        (kinj.ne (by decide)) (kinj.ne (by decide)) z (hmem 0) (hmem 1) (hmem 2)
  · intro i j hij s t hs ht he
    rw [← Set.Icc_sdiff_Ioo_same zero_le_one] at hs ht
    rcases hpair i j hij hs.1 ht.1 he with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact (hs.2 h).elim
    · exact h

/-- Add a marker edge in place of an alternate path. The path meets the retained declarations
only at its ends, and the retained subgraph has no direct edge between the ends. The resulting
drawing retains regular contacts, marked even crossings, and the literal retained routes.
The marker is simple and has the same outgoing rays as the original first and last path darts. -/
theorem HasRegularContacts.exists_even_path_marker {G H : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (edges : Fin H.edges.length ↪ Fin G.edges.length)
    (hEnds : ∀ e b, Dart.vertex (G := G) (edges e, b) = Dart.vertex (G := H) (e, b))
    (hdecl : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hV : ∀ w ∈ H.vertices, w ∈ G.vertices) {n : ℕ}
    (path : Fin (n + 1) → Dart G) (hedges : Function.Injective fun i => (path i).1)
    (site : Fin (n + 1 + 1) → ℕ) (hsite : Function.Injective site)
    (hfrom : ∀ i, (path i).vertex = site i.castSucc)
    (hto : ∀ i, (path i).reverse.vertex = site i.succ)
    (hu : site 0 ∈ H.vertices) (hv : site (Fin.last (n + 1)) ∈ H.vertices)
    (haway : ∀ i, site i ∈ H.vertices → i = 0 ∨ i = Fin.last (n + 1))
    (hkeep : ∀ i e, (path i).1 ≠ edges e)
    (hno : ∀ e, (∃ b, Dart.vertex (G := H) (e, b) = site 0) →
      ∀ b, Dart.vertex (G := H) (e, b) ≠ site (Fin.last (n + 1))) :
    let J : Graph := ⟨H.vertices, (site 0, site (Fin.last (n + 1))) :: H.edges⟩
    ∃ A : PolygonalDrawing J, (∀ w ∈ J.incidenceVertices, w ∈ J.vertices) ∧
      A.vertex = D.vertex ∧
      (∀ e : Fin H.edges.length, A.route e.succ = D.route (edges e)) ∧
      (A.route 0).IsSimple ∧ A.HasRegularContacts ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ (A.route 0).germ b =
        c • (if b then D.germ (path (Fin.last n)).reverse else D.germ (path 0))) ∧
      A.EvenCrossings marked := by
  intro J
  let keep := (Finset.univ : Finset (Fin H.edges.length)).map edges
  have hk (i : Fin (n + 1)) : (path i).1 ∉ keep := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
    exact hkeep i e he.symm
  obtain ⟨q, hsimple, hq, hstart, hfinish, hgerm, hcontacts⟩ :=
    hD.exists_dartSequenceRoute_replacement path hedges site hsite hfrom hto keep hk
  have hstep (i : Fin n) : (path i.castSucc).reverse.vertex = (path i.succ).vertex :=
    (hto i.castSucc).trans ((congrArg site (Fin.ext rfl)).trans (hfrom i.succ).symm)
  obtain ⟨hpstart, hpfinish, hpfirst, hplast, hsupport, hsum⟩ :=
    D.dartSequenceRoute_spec path hstep
  let u := site 0
  let v := site (Fin.last (n + 1))
  have hfirst : q.start = D.vertex u := by
    rw [hstart, hpstart, hfrom 0, Fin.castSucc_zero]
  have hlast : q.finish = D.vertex v := by
    rw [hfinish, hpfinish, hto, Fin.succ_last]
  have hzero (b : Bool) : Dart.vertex (G := J) (0, b) = if b then v else u := by
    cases b <;> rfl
  have hsucc (e : Fin H.edges.length) (b : Bool) :
      Dart.vertex (G := J) (e.succ, b) = Dart.vertex (G := H) (e, b) := by
    rfl
  let A : PolygonalDrawing J := prependRoute D edges hEnds u v q hfirst hlast
  let K := D.vertex '' {w | w ∈ G.vertices} ∪ ⋃ f : keep, (D.route f.val).support
  have hobs (e : Fin H.edges.length) : (D.route (edges e)).support ⊆ K := by
    intro z hz
    exact .inr (Set.mem_iUnion.mpr
      ⟨⟨edges e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩, hz⟩)
  have hsides (i : Fin (n + 1)) (b : Bool) (hmem : Dart.vertex ((path i).1, b) ∈ H.vertices) :
      Dart.vertex ((path i).1, b) = u ∨ Dart.vertex ((path i).1, b) = v := by
    have hport {k : Fin (n + 1 + 1)} (h : Dart.vertex ((path i).1, b) = site k) :
        Dart.vertex ((path i).1, b) = u ∨ Dart.vertex ((path i).1, b) = v := by
      rcases haway k (h ▸ hmem) with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    rcases Dart.eq_or_eq_reverse_of_edge_eq (d := ((path i).1, b)) (e := path i) rfl
      with hd | hd
    · exact hport ((congrArg Dart.vertex hd).trans (hfrom i))
    · exact hport ((congrArg Dart.vertex hd).trans (hto i))
  refine ⟨A, ?_, rfl, fun _ => rfl, hsimple, ?_, ?_, ?_⟩
  · intro w hw
    change w ∈ u :: v :: H.incidenceVertices at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · exact hdecl w hw
  · obtain ⟨label, hlabel, hends⟩ := D.exists_dartSequenceRoute_segment_embedding path hstep hedges
    apply prependRoute_hasRegularContacts hD edges hEnds hdecl hV
      hfirst hlast hsimple hq hcontacts (fun w hw => .inl ⟨w, hV w hw, rfl⟩) hobs
      ?_ label ?_ hends
    · intro w hw hp
      rw [hsupport] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨j, t, ht, he⟩ := ((D.route (path i).1).mem_support_iff _).mp hi
      obtain ⟨b, _, heq⟩ := hD.vertex_contacts _ j t ht w (hV w hw) he
      simpa only [heq] using hsides i b (heq.symm ▸ hw)
    · intro k e
      obtain ⟨i, hi⟩ := hlabel k
      rw [hi]
      exact hkeep i e
  · intro b
    obtain ⟨c, hc, he⟩ := hgerm b
    cases b
    · exact ⟨c, hc, he.trans (congrArg (c • ·) hpfirst)⟩
    · exact ⟨c, hc, he.trans (congrArg (c • ·) hplast)⟩
  have hmarker (e : Fin H.edges.length)
      (hc : (∀ b c, Dart.vertex (G := J) (0, b) ≠ Dart.vertex (G := J) (e.succ, c)) ∨
        ∃ b c, Dart.vertex (G := J) (0, b) = Dart.vertex (G := J) (e.succ, c) ∧
          marked (Dart.vertex (G := J) (0, b))) :
      q.intersectionParity (D.route (edges e)) = false := by
    rw [hcontacts.parity_eq _ (hobs e), hsum]
    suffices hterms : ∀ i, (D.route (path i).1).intersectionParity (D.route (edges e)) = false by
      simp only [hterms, ← Bool.zero_eq_false, Finset.sum_const_zero]
    intro i
    apply heven _ _ (hkeep i e)
    by_cases hall : ∀ t c, Dart.vertex ((path i).1, t) ≠ Dart.vertex (edges e, c)
    · exact Or.inl hall
    push Not at hall
    obtain ⟨t, c, he⟩ := hall
    have hw := he.trans (hEnds e c)
    have hboundary := hsides i t (hw.symm ▸ RotationSystem.vertex_mem hdecl (e, c))
    rcases hc with hind | ⟨b, d, hbd, hm⟩
    · rcases hboundary with hau | hav
      · exact (hind false c (hau.symm.trans (hw.trans (hsucc e c).symm))).elim
      · exact (hind true c (hav.symm.trans (hw.trans (hsucc e c).symm))).elim
    · right
      refine ⟨t, c, he, ?_⟩
      have hside := hbd.trans (hsucc e d)
      rcases hboundary with hau | hav <;> cases b
      · exact hau.symm ▸ hm
      · exact (hno e ⟨c, hw.symm.trans hau⟩ d hside.symm).elim
      · exact (hno e ⟨d, hside.symm⟩ c (hw.symm.trans hav)).elim
      · exact hav.symm ▸ hm
  intro e f hef hpair
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ f with rfl | ⟨j, rfl⟩
  · exact (hef rfl).elim
  · exact hmarker j hpair
  · change (D.route (edges i)).intersectionParity q = false
    rw [Route.intersectionParity_symm]
    apply hmarker
    rcases hpair with hi | ⟨b, c, he, hm⟩
    · exact Or.inl fun c b he => hi b c he.symm
    · exact Or.inr ⟨c, b, he.symm, he ▸ hm⟩
  · apply heven _ _ (edges.injective.ne (fun h => hef (congrArg Fin.succ h)))
    simpa only [hsucc, ← hEnds] using hpair

end Cslib.Complexity.Graph.PolygonalDrawing
