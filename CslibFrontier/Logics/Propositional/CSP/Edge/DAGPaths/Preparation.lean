/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Subpath

/-!
# Preparing a later f-DAG by an earlier directed path

The earlier-copy surgery in Lemma 35 of [KazdaKolmogorovRolinek2018], arXiv v6,
printed pp. 16–17, transfers validity, feasibility, and no shortcuts to a supported
subgraph whose copied constraints all have later timestamps. This form permits unused
earlier branches to be discarded while preparing a blossom root path.
-/

public section

namespace Cslib.Logic.PL.CSP.DAG

variable {Rel V : Type*} {F : CSP Rel V}

/-- An incidence already used at an earlier timestamp cannot occur on a later directed
path, by the ambient DAG's original-incidence uniqueness condition. -/
theorem DirectedPath.occurrence_not_mem_of_earlier {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f) {a : Arc F} (ha : a ∈ T.arcs)
    (ht : ∀ s ∈ w.steps, a.time < time s.1) : a.occurrence ∉ w.edges := by
  intro ho
  obtain ⟨s, hs, ho⟩ := List.mem_flatMap.mp ho
  exact ((List.mem_cons.mp ho).imp_right List.mem_singleton.mp).elim
    (h.occurrence_ne_of_time_ne ha (hp.incoming s hs) (Nat.ne_of_lt (ht s hs)))
    (h.occurrence_ne_of_time_ne ha (hp.outgoing s hs) (Nat.ne_of_lt (ht s hs)))

/-- Along a directed path, every output variable lies strictly after the starting root
in any topological ranking of the ambient graph. -/
theorem DirectedPath.rank_lt_output {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (hsup : T.Supported) {rank : Node F → ℕ}
    (hr : ∀ x y, T.edge x y → rank x < rank y)
    {s : Occurrence F × Occurrence F} (hs : s ∈ w.steps) :
    rank (.inl w.start) < rank (.inl s.2.var) := by
  rcases w with ⟨v, ss⟩
  induction ss generalizing v with
  | nil => cases hs
  | cons t ss ih =>
    have hfirst : rank (.inl v) < rank (.inl t.2.var) :=
      (hr (.inl v) (.inr (outArc time t).copy) ⟨inArc time t, hp.incoming t List.mem_cons_self,
          congrArg Sum.inl hp.walk.1.1, congrArg Sum.inr (Copy.ext hp.walk.1.2.1 rfl)⟩).trans
        (hr _ _ ⟨outArc time t, hp.outgoing t List.mem_cons_self, rfl, rfl⟩)
    exact (List.mem_cons.mp hs).elim (· ▸ hfirst) fun hs =>
      hfirst.trans (ih t.2.var (hp.drop hsup 1) hs)

private theorem DirectedPath.output_ne_start {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    {s : Occurrence F × Occurrence F} (hs : s ∈ w.steps) : s.2.var ≠ w.start := by
  obtain ⟨_, hr⟩ := h.ordered.2
  exact fun hv => Nat.lt_irrefl _
    (hv ▸ hp.rank_lt_output h.supported (fun _ _ e => hr _ _ (.inl e)) hs)

/-- A nonempty directed path in an f-DAG cannot return to its starting variable. -/
theorem DirectedPath.finish_ne_start {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f) (hne : w.steps ≠ []) :
    w.finish ≠ w.start :=
  let ⟨_, hs, hfin⟩ := w.finish_step hne
  hfin ▸ hp.output_ne_start h hs

/-- In the arc graph of a nonempty directed path, the first incoming incidence is the only
arc incident with its starting variable. This is the leaf condition used in root surgery. -/
theorem DirectedPath.start_arc_eq {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    {first : Occurrence F × Occurrence F} {tail : List (Occurrence F × Occurrence F)}
    (he : w.steps = first :: tail) {a : Arc F} (ha : a ∈ pathArcs w time)
    (hv : a.occurrence.var = w.start) : a = inArc time first := by
  simp only [pathArcs, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with ⟨s, hs, rfl | rfl⟩
  · rcases List.mem_cons.mp (he ▸ hs) with rfl | hst
    · rfl
    · obtain ⟨pre, post, htail⟩ := List.mem_iff_append.mp hst
      have hw : w.steps = (first :: pre) ++ s :: post := by simp [he, htail]
      have hl := (Walk.linked_append_iff w.start (first :: pre) (s :: post)).mp (hw ▸ hp.walk.1)
      obtain ⟨_, hu, hfin⟩ :=
        (⟨w.start, first :: pre⟩ : Walk F).finish_step (List.cons_ne_nil first pre)
      exact (hp.output_ne_start h (hw ▸ List.mem_append_left _ hu)
        (hfin.trans (hl.2.1.symm.trans hv))).elim
  · exact (hp.output_ne_start h hs hv).elim

/-- Flipping an earlier pair preserves all six f-DAG conditions on any supported later
subgraph. This is a deletion form of Lemma 35, retaining isolated supported nodes. -/
theorem IsFDAG.flip_later_subgraph {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {S T : DAG F} (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hai : a.incoming = true)
    (hbo : b.incoming = false) (hc : a.copy = b.copy)
    (hst : S.Subgraph T) (hs : S.Supported)
    (hl : ∀ c ∈ S.copies, a.time < c.time) :
    S.IsFDAG sem (pairFlip f a.occurrence b.occurrence) := by
  have hh := h.subgraph hst hs
  have hne := h.occurrence_ne_of_orientation_ne ha hb (by simp [hai, hbo])
  exact ⟨h.feasible a ha b hb hai hc, hs, hh.unique, hh.indegree, hh.ordered,
    fun x hx y hy hxi hxy => h.feasible_after_earlier hM ha hb (hst.2.2 hx) (hst.2.2 hy)
      hai hne hc hxi hxy (hl x.copy (hs x hx).2),
    fun x hx y hy hxi hxy ht => h.noShortcut_after_earlier hM ha hb (hst.2.2 hx) (hst.2.2 hy)
      hai hne hc hxi hxy (hl x.copy (hs x hx).2) ht⟩

/-- Flipping a chronological directed path preserves the full f-DAG invariant on any
supported subgraph strictly later than every step of the path. Original constraints may
repeat; strict chronology concerns copied constraints. -/
theorem DirectedPath.flip_later_subgraph {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {S T : DAG F} {w : Walk F}
    {time : Occurrence F → ℕ} (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F)
    (ho : w.steps.Pairwise (fun s t => time s.1 < time t.1))
    (hst : S.Subgraph T) (hs : S.Supported)
    (hl : ∀ c ∈ S.copies, ∀ s ∈ w.steps, time s.1 < c.time) :
    S.IsFDAG sem (w.flip f) := by
  classical
  rcases w with ⟨v, ss⟩
  induction ss using List.reverseRecOn generalizing S with
  | nil => simpa [Walk.flip, Walk.edges, Walk.edgesOf] using h.subgraph hst hs
  | append_singleton ss s ih =>
    have hm : s ∈ ss ++ [s] := List.mem_append_right _ (List.mem_singleton_self _)
    have hc : (inArc time s).copy = (outArc time s).copy :=
      Copy.ext (linked_constraint hp.walk.1 hm) rfl
    have ho' := List.pairwise_append.mp ho
    have hu : (S.union (terminalPair (inArc time s) (outArc time s))).IsFDAG sem
        ((⟨v, ss⟩ : Walk F).flip f) :=
      ih (hst.union (terminalPair_subgraph h.supported (hp.incoming s hm) (hp.outgoing s hm)))
        (hs.union (supported_terminalPair hc))
        (by simpa only [Walk.take, List.take_append_length] using hp.take ss.length) ho'.1
        fun c hc' t ht => (Finset.mem_union.mp hc').elim
          (fun h => hl c h t (List.mem_append_left _ ht))
          fun h => Finset.mem_singleton.mp h ▸ ho'.2.2 t ht s (List.mem_singleton_self _)
    have hfl : (⟨v, ss ++ [s]⟩ : Walk F).flip f =
        pairFlip ((⟨v, ss⟩ : Walk F).flip f) s.1 s.2 := by
      simpa [Walk.take, List.take_append, List.take_of_length_le (Nat.le_succ ss.length)] using
        hp.walk.flip_take_succ f (k := ss.length) (by simp)
    exact hfl ▸ hu.flip_later_subgraph hM (a := inArc time s) (b := outArc time s)
      (Finset.mem_union_right _ (Finset.mem_insert_self ..))
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rfl rfl hc ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩
      hs fun c hc' => hl c hc' s hm

end Cslib.Logic.PL.CSP.DAG
