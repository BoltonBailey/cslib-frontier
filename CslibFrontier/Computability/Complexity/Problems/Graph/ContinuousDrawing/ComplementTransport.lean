/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ComplementLogarithm

/-!
# Complement connections under continuous disk cuts

Edge homotopies assemble into a homotopy of the support because the original
embedding identifies route parameters only at common endpoints. The
endpoint map is a homeomorphism to the cut support. Transporting continuous
logarithms along the homotopy compares the complementary components at any
two points that the homotopy avoids.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set

variable {G : Graph}

-- Assemble the route homotopies over the actual original support. The quotient
-- identifies only declared vertices with endpoint parameters at those vertices.
private theorem IsEmbedding.exists_supportHomotopy {D : ContinuousDrawing G} (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {q : ∀ e : Fin G.edges.length,
      Path (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true))}
    (H : ∀ e, (D.route e).Homotopy (q e)) :
    ∃ F : C(unitInterval × ↥D.support, ℂ),
      (∀ z : ↥D.support, F (0, z) = z) ∧
      (∀ s, range (F.curry s) = D.vertex '' {v | v ∈ G.vertices} ∪
        ⋃ e, range ((H e).eval s)) ∧
      (∀ s v (hv : v ∈ G.vertices), F (s, ⟨D.vertex v, Or.inl ⟨v, hv, rfl⟩⟩) = D.vertex v) ∧
      ∀ s e (t : unitInterval) (ht : D.route e t ∈ D.support),
        F (s, ⟨D.route e t, ht⟩) = H e (s, t) := by
  classical
  let V := {v // v ∈ G.vertices}
  have : Finite V := G.vertices.finite_toSet
  let T := (unitInterval × V) ⊕ (Fin G.edges.length × (unitInterval × unitInterval))
  let vertexPoint (v : V) : ↥D.support := ⟨D.vertex v, Or.inl ⟨v, v.property, rfl⟩⟩
  let edgePoint (e : Fin G.edges.length) (t : unitInterval) : ↥D.support :=
    ⟨D.route e t, D.support_eq_union_ranges.symm ▸ Or.inr (mem_iUnion.mpr ⟨e, mem_range_self t⟩)⟩
  let p : T → unitInterval × ↥D.support :=
    Sum.elim (fun sv => (sv.1, vertexPoint sv.2)) (fun est => (est.2.1, edgePoint est.1 est.2.2))
  let f : T → ℂ := Sum.elim (fun sv => D.vertex sv.2) (fun est => H est.1 est.2)
  have hp : Continuous p := by
    apply continuous_sumElim.mpr
    refine ⟨continuous_fst.prodMk ?_, continuous_prod_of_discrete_left.mpr ?_⟩
    · exact (continuous_of_discreteTopology (f := vertexPoint)).comp continuous_snd
    · intro e
      exact continuous_fst.prodMk
        (((D.route e).continuous.comp continuous_snd).subtype_mk _)
  have hf : Continuous f := by
    apply continuous_sumElim.mpr
    exact ⟨(continuous_of_discreteTopology (f := fun v : V => D.vertex v)).comp continuous_snd,
      continuous_prod_of_discrete_left.mpr fun e => (H e).continuous⟩
  have hsurj : Function.Surjective p := by
    rintro ⟨s, z, hz⟩
    have hz' := hz
    rw [D.support_eq_union_ranges] at hz'
    rcases hz' with hz' | hz'
    · obtain ⟨v, hv, rfl⟩ := hz'
      exact ⟨Sum.inl (s, ⟨v, hv⟩), rfl⟩
    · obtain ⟨e, u, rfl⟩ := mem_iUnion.mp hz'
      exact ⟨Sum.inr (e, s, u), rfl⟩
  have happly_at_vertex (e : Fin G.edges.length) (s t : unitInterval)
      {v : ℕ} (hv : v ∈ G.vertices) (he : D.route e t = D.vertex v) :
      H e (s, t) = D.vertex v := by
    rcases t.property.1.eq_or_lt with ht | hpos
    · have ht' : t = 0 := Subtype.ext ht.symm
      subst t
      rw [(H e).source, ← (D.route e).source, he]
    rcases t.property.2.eq_or_lt with ht | hlt
    · have ht' : t = 1 := Subtype.ext ht
      subst t
      rw [(H e).target, ← (D.route e).target, he]
    exact (h.vertex_contacts e t ⟨hpos, hlt⟩ v hv
      (((D.route e).extend_apply t.property).trans he)).elim
  have hfactor : f.FactorsThrough p := by
    rintro (⟨s, v⟩ | ⟨e, s, t⟩) (⟨r, w⟩ | ⟨k, r, u⟩) he
    · exact congrArg (fun z => (z.2 : ℂ)) he
    · have hr : D.route k u = D.vertex v := (congrArg (fun z => (z.2 : ℂ)) he).symm
      exact (happly_at_vertex k r u v.property hr).symm
    · have hr : D.route e t = D.vertex w := congrArg (fun z => (z.2 : ℂ)) he
      exact happly_at_vertex e s t w.property hr
    · have hs : s = r := congrArg Prod.fst he
      subst r
      have hpnt : D.route e t = D.route k u := congrArg (fun z => (z.2 : ℂ)) he
      have hend (j : Fin G.edges.length) (v : unitInterval)
          (hv : ¬ (v : ℝ) ∈ Ioo 0 1) : ∃ b, D.route j v = D.vertex (G.edgeEndpoint j b) := by
        rcases v.property.1.eq_or_lt with heq | hpos
        · rw [show v = 0 from Subtype.ext heq.symm]
          exact ⟨false, (D.route j).source⟩
        have heq := v.property.2.eq_of_not_lt fun hlt => hv ⟨hpos, hlt⟩
        rw [show v = 1 from Subtype.ext heq]
        exact ⟨true, (D.route j).target⟩
      by_cases ht : (t : ℝ) ∈ Ioo 0 1
      · by_cases hu : (u : ℝ) ∈ Ioo 0 1
        · have hh : (D.route e).extend t = (D.route k).extend u :=
            ((D.route e).extend_apply t.property).trans
              (hpnt.trans ((D.route k).extend_apply u.property).symm)
          have hek : e = k := by
            by_contra hn
            exact h.edge_contacts e k hn t u ht hu hh
          subst k
          have htu : t = u := Subtype.ext (h.simple e ht hu hh)
          subst u
          rfl
        · obtain ⟨b, heq⟩ := hend k u hu
          have hv := RotationSystem.vertex_mem hG (k, b)
          exact (happly_at_vertex e s t hv (hpnt.trans heq)).trans
            (happly_at_vertex k s u hv heq).symm
      · obtain ⟨b, heq⟩ := hend e t ht
        have hv := RotationSystem.vertex_mem hG (e, b)
        exact (happly_at_vertex e s t hv heq).trans
          (happly_at_vertex k s u hv (hpnt.symm.trans heq)).symm
  obtain ⟨F, hF⟩ := (Function.factorsThrough_iff f).mp hfactor
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj hp
  have hcont : Continuous F := hquot.continuous_iff.mpr (hF ▸ hf)
  have hval (u : T) : f u = F (p u) := congrFun hF u
  refine ⟨⟨F, hcont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨u, hu⟩ := hsurj (0, z)
    change F (0, z) = z.val
    calc
      F (0, z) = F (p u) := congrArg F hu.symm
      _ = f u := (hval u).symm
      _ = (p u).2.val := by
        rcases u with ⟨s, v⟩ | ⟨e, s, t⟩
        · rfl
        · have hs : s = 0 := congrArg Prod.fst hu
          subst s
          exact (H e).toHomotopy.apply_zero t
      _ = z.val := congrArg (fun w => w.2.val) hu
  · intro s
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, hu⟩ := hsurj (s, w)
      change F (s, w) ∈ _
      rw [← hu, ← hval u]
      rcases u with ⟨r, v⟩ | ⟨e, r, t⟩
      · exact Or.inl ⟨v, v.property, rfl⟩
      · have hr : r = s := congrArg Prod.fst hu
        subst r
        exact Or.inr (mem_iUnion.mpr ⟨e, ⟨t, rfl⟩⟩)
    · rintro (⟨v, hv, rfl⟩ | hroute)
      · exact ⟨vertexPoint ⟨v, hv⟩, (congrFun hF (Sum.inl (s, ⟨v, hv⟩))).symm⟩
      · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hroute
        exact ⟨edgePoint e t, (congrFun hF (Sum.inr (e, s, t))).symm⟩
  · intro s v hv
    exact (hval (Sum.inl (s, ⟨v, hv⟩))).symm
  · intro s e t ht
    exact (hval (Sum.inr (e, s, t))).symm

/-- The homotopy assembled from endpoint-fixed edge homotopies starts at inclusion
and ends at a homeomorphism onto the target embedding’s support. Its evaluation agrees with the
given edge homotopies and fixes all declared vertices throughout. -/
theorem IsEmbedding.exists_supportHomotopy_homeomorph {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {q : ∀ e : Fin G.edges.length,
      Path (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true))}
    (hq : (⟨D.vertex, q⟩ : ContinuousDrawing G).IsEmbedding)
    (H : ∀ e, (D.route e).Homotopy (q e)) :
    let Q : ContinuousDrawing G := ⟨D.vertex, q⟩
    ∃ (F : C(unitInterval × ↥D.support, ℂ)) (E : ↥D.support ≃ₜ ↥Q.support),
      (∀ z : ↥D.support, F (0, z) = z) ∧ (∀ z : ↥D.support, F (1, z) = (E z).val) ∧
      (∀ s, range (F.curry s) = D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e, range ((H e).eval s)) ∧
      (∀ s v (hv : v ∈ G.vertices), F (s, ⟨D.vertex v, Or.inl ⟨v, hv, rfl⟩⟩) = D.vertex v) ∧
      ∀ s e (t : unitInterval) (ht : D.route e t ∈ D.support),
        F (s, ⟨D.route e t, ht⟩) = H e (s, t) := by
  obtain ⟨F, h0, hF, hv, he⟩ := h.exists_supportHomotopy hG H
  let Q : ContinuousDrawing G := ⟨D.vertex, q⟩
  have hQ : range (F.curry 1) = Q.support := by
    rw [hF 1, Q.support_eq_union_ranges]
    simp only [Path.Homotopy.eval_one]
    rfl
  let f (z : ↥D.support) : ↥Q.support := ⟨F (1, z), hQ ▸ mem_range_self z⟩
  have hf : Continuous f := (F.curry 1).continuous.subtype_mk _
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z.val ∈ range (F.curry 1) := hQ.symm ▸ z.property
    obtain ⟨w, hw⟩ := hz
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨R, _, _, hv', he'⟩ :=
    hq.exists_supportHomotopy hG (fun e => (H e).symm)
  have hleft (z : ↥D.support) : R (1, f z) = z.val := by
    obtain ⟨z, hz⟩ := z
    have hz' := hz
    rw [D.support_eq_union_ranges] at hz'
    rcases hz' with hvertex | hroute
    · obtain ⟨v, hmem, rfl⟩ := hvertex
      have hf' : f ⟨D.vertex v, Or.inl ⟨v, hmem, rfl⟩⟩ =
          ⟨Q.vertex v, Or.inl ⟨v, hmem, rfl⟩⟩ := Subtype.ext (hv 1 v hmem)
      rw [hf']
      exact hv' 1 v hmem
    · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hroute
      have hQmem : Q.route e t ∈ Q.support :=
        Q.support_eq_union_ranges.symm ▸ Or.inr (mem_iUnion.mpr ⟨e, mem_range_self t⟩)
      have hf' : f ⟨D.route e t, hz⟩ = ⟨Q.route e t, hQmem⟩ :=
        Subtype.ext ((he 1 e t hz).trans ((H e).toHomotopy.apply_one t))
      rw [hf']
      exact (he' 1 e t hQmem).trans ((H e).symm.toHomotopy.apply_one t)
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext ((hleft a).symm.trans ((congrArg (fun z => R (1, z)) hab).trans (hleft b)))
  have : CompactSpace ↥D.support := isCompact_iff_compactSpace.mp D.isCompact_support
  have hhome : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hinj, hsurj⟩
  exact ⟨F, hhome.homeomorph f, h0, fun _ => rfl, hF, hv, he⟩

/-- Choose radial cuts and a support homotopy that moves points only within
one of the prescribed convex vertex neighborhoods. -/
theorem IsEmbedding.exists_diskCuts_with_local_supportHomotopy {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (U : ℕ → Set ℂ) (hopen : ∀ v, IsOpen (U v)) (hconv : ∀ v, Convex ℝ (U v))
    (hv : ∀ v ∈ G.vertices, D.vertex v ∈ U v) :
    ∃ (cuts : D.DiskCuts) (F : C(unitInterval × ↥D.support, ℂ)) (E : ↥D.support ≃ₜ ↥cuts.support),
      (∀ v ∈ G.vertices, Metric.closedBall (D.vertex v) (cuts.radius v) ⊆ U v) ∧
      (∀ z : ↥D.support, F (0, z) = z) ∧ (∀ z : ↥D.support, F (1, z) = (E z).val) ∧
      ∀ s (z : ↥D.support), F (s, z) = z ∨
        ∃ v ∈ G.vertices, z.val ∈ U v ∧ F (s, z) ∈ U v := by
  obtain ⟨cuts, hdisks, hstart, hfinish⟩ :=
    h.exists_diskCuts_within_vertex_neighborhoods hG U hopen hv
  choose H hmid hleft hright using
    fun e => cuts.exists_routeHomotopy hG U hconv hdisks e (hstart e) (hfinish e)
  obtain ⟨F, E, h0, h1, _, hvertex, hedge⟩ :=
    h.exists_supportHomotopy_homeomorph hG (cuts.toContinuousDrawing_isEmbedding h hG) H
  refine ⟨cuts, F, E.trans (Homeomorph.setCongr cuts.toContinuousDrawing_support),
    hdisks, h0, h1, fun s z => ?_⟩
  obtain ⟨z, hz⟩ := z
  rcases D.support_eq_union_ranges ▸ hz with hpoint | hroute
  · obtain ⟨v, hmem, rfl⟩ := hpoint
    exact Or.inl (hvertex s v hmem)
  · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hroute
    rw [hedge s e t hz]
    by_cases hl : (t : ℝ) < cuts.start e
    · exact Or.inr ⟨G.edgeEndpoint e false, RotationSystem.vertex_mem hG (e, false),
        by simpa only [(D.route e).extend_apply t.property] using
          hstart e t ⟨t.property.1, hl.le⟩,
        hleft e s t hl.le⟩
    by_cases hr : cuts.finish e < (t : ℝ)
    · exact Or.inr ⟨G.edgeEndpoint e true, RotationSystem.vertex_mem hG (e, true),
        by simpa only [(D.route e).extend_apply t.property] using
          hfinish e t ⟨hr.le, t.property.2⟩,
        hright e s t hr.le⟩
    exact Or.inl (hmid e s t ⟨le_of_not_gt hl, le_of_not_gt hr⟩)

/-- When edge homotopies and the declared vertices avoid a set, all joins and
separations between points of that set are preserved by the target embedding. -/
theorem IsEmbedding.preserves_joins_of_routeHomotopy {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {q : ∀ e : Fin G.edges.length,
      Path (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true))}
    (hq : (⟨D.vertex, q⟩ : ContinuousDrawing G).IsEmbedding)
    (H : ∀ e, (D.route e).Homotopy (q e)) {K : Set ℂ}
    (hvertices : ∀ v ∈ G.vertices, D.vertex v ∉ K) (havoid : ∀ e st, H e st ∉ K) :
    let Q : ContinuousDrawing G := ⟨D.vertex, q⟩
    Disjoint Q.support K ∧
      ∀ x ∈ K, ∀ y ∈ K, JoinedIn Q.supportᶜ x y ↔ JoinedIn D.supportᶜ x y := by
  intro Q
  obtain ⟨F, E, h0, h1, hF, _, _⟩ := h.exists_supportHomotopy_homeomorph hG hq H
  have havoids {x : ℂ} (hx : x ∈ K) (p : unitInterval × ↥D.support) : F p ≠ x := by
    intro he
    rcases p with ⟨s, z⟩
    have hmem : F (s, z) ∈ range (F.curry s) := mem_range_self z
    rw [hF s] at hmem
    rcases hmem with ⟨v, hv, hval⟩ | hmem
    · exact hvertices v hv ((hval.trans he).symm ▸ hx)
    · obtain ⟨e, t, ht⟩ := mem_iUnion.mp hmem
      exact havoid e (s, t) ((ht.trans he).symm ▸ hx)
  refine ⟨Set.disjoint_left.mpr ?_, fun x hx y hy => ?_⟩
  · intro z hz hzK
    exact havoids hzK (1, E.symm ⟨z, hz⟩)
      ((h1 _).trans (congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)))
  · exact (Cslib.joinedIn_compl_iff_of_homotopy_homeomorph D.isCompact_support
      E F h0 h1 (havoids hx) (havoids hy)).symm

/-- For a closed set disjoint from the original support, one choice of cuts
preserves all complement connections between points of the closed set. -/
theorem IsEmbedding.exists_diskCuts_preserving_joins_on_closed {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint D.support K) :
    ∃ cuts : D.DiskCuts, Disjoint cuts.support K ∧
      ∀ x ∈ K, ∀ y ∈ K, JoinedIn cuts.supportᶜ x y ↔ JoinedIn D.supportᶜ x y := by
  obtain ⟨cuts, hs⟩ := h.exists_diskCuts_homotopic_avoiding hG hK havoid
  choose H hH using hs
  refine ⟨cuts, ?_⟩
  have hh := h.preserves_joins_of_routeHomotopy hG (cuts.toContinuousDrawing_isEmbedding h hG) H
    (fun v hv => Set.disjoint_left.mp havoid (Or.inl ⟨v, hv, rfl⟩)) hH
  change Disjoint cuts.toContinuousDrawing.support K ∧
    ∀ x ∈ K, ∀ y ∈ K,
      JoinedIn cuts.toContinuousDrawing.supportᶜ x y ↔ JoinedIn D.supportᶜ x y at hh
  rwa [cuts.toContinuousDrawing_support] at hh

end Cslib.Complexity.Graph.ContinuousDrawing
