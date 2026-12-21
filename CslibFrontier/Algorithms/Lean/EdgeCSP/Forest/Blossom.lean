/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Events
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths.Preparation
import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Visits

/-!
# Blossoms returned by chronological forest search

The two LCA cases of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, Section 5.3,
printed pp. 11–12, and Definition 39/Lemma 41, printed pp. 19–20. The cycle, preparation,
pivot, timestamps and child ports are those computed by `Meeting.blossomData`.

## Main results

* `Meeting.Trace.blossom_correct`: both raw extractor branches satisfy Definition 39.
* `Meeting.Trace.variable_prepare_empty`: a variable LCA is an inconsistent root.
* `search_blossom_correct`: an actual fresh-run blossom result supplies valid preparation,
  a source-strength blossom, and unchanged defect count, from instance hypotheses alone.

The proof uses chronological prefix transfer as an alternative to the source's repeated
graph surgery, followed by its Lemma 37 rerooting at a constraint LCA. No contraction or
lifting algorithm, encoded runtime bound, or planar dichotomy is claimed here.
-/

public section

namespace Cslib.Logic.PL.CSP.Forest.Meeting

open DAG

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]
  {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool} {m : Meeting F}

/-- The two actual ancestral suffixes and their incoming terminal meeting ports. Shared
root-side copies before step `k` are omitted. This is the graph used in Lemma 41's preparation. -/
@[expose] def forkDAG (m : Meeting F) (k : ℕ) : DAG F :=
  ((pathDAG (m.left.walk.drop k) m.older.stamp).union
    (pathDAG (m.right.walk.drop k) m.older.stamp)).union
      (terminalPair ⟨m.current.input, m.older.length, true⟩ ⟨m.output, m.older.length, true⟩)

/-- Every fork arc is an actual ancestral arc or one of the two incoming meeting ports. -/
@[simp] theorem mem_forkDAG_arcs (m : Meeting F) (k : ℕ) (a : Arc F) :
    a ∈ (m.forkDAG k).arcs ↔
      a ∈ pathArcs (m.left.walk.drop k) m.older.stamp ∨
      a ∈ pathArcs (m.right.walk.drop k) m.older.stamp ∨
      a = ⟨m.current.input, m.older.length, true⟩ ∨ a = ⟨m.output, m.older.length, true⟩ := by
  simp only [forkDAG, DAG.union, terminalPair, pathDAG, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, or_assoc]

omit [DecidableEq V] in
private theorem mem_pathArcs {p : Walk F} {u : Occurrence F × Occurrence F}
    (hu : u ∈ p.steps) {a : Arc F}
    (ha : a = inArc m.older.stamp u ∨ a = outArc m.older.stamp u) :
    a ∈ pathArcs p m.older.stamp :=
  Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, by simpa using ha⟩

private theorem Trace.stamp_lt_length (h : Trace sem f m) {u : V}
    {s : Occurrence F × Occurrence F} (hs : s ∈ (m.older.ancestry u).walk.steps) :
    m.older.stamp s.1 < m.older.length :=
  (m.older.mem_arcs (h.expansion.grown.ancestry_arcs u hs).1).2

private theorem Trace.inArc_eq_of_time (h : Trace sem f m) {u v : V}
    {s t : Occurrence F × Occurrence F}
    (hs : s ∈ (m.older.ancestry u).walk.steps) (ht : t ∈ (m.older.ancestry v).walk.steps)
    (he : m.older.stamp s.1 = m.older.stamp t.1) :
    inArc m.older.stamp s = inArc m.older.stamp t :=
  Log.incoming_time_unique (h.expansion.grown.ancestry_arcs u hs).1
    (h.expansion.grown.ancestry_arcs v ht).1 rfl rfl he

/-- The suffix fork is a supported subgraph of the actual terminal pruned forest. -/
theorem Trace.fork_subgraph (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (k : ℕ) :
    (m.forkDAG k).Subgraph m.prunedDAG ∧ (m.forkDAG k).Supported := by
  have hT := h.pruned_isFDAG hF hf
  have ha : (⟨m.current.input, m.older.length, true⟩ : Arc F) ∈ m.prunedDAG.arcs := by
    simp [h.pruned_arcs]
  have hb : (⟨m.output, m.older.length, true⟩ : Arc F) ∈ m.prunedDAG.arcs := by simp [h.pruned_arcs]
  have hc : (⟨m.current.input, m.older.length, true⟩ : Arc F).copy =
      (⟨m.output, m.older.length, true⟩ : Arc F).copy :=
    Copy.ext ((mem_partners sem f _ _).mp h.partner).1 rfl
  refine ⟨(((h.left_directed.drop hT.supported k).subgraph hT.supported).union
      ((h.right_directed.drop hT.supported k).subgraph hT.supported)).union ?_,
    ((pathDAG_supported _ _).union (pathDAG_supported _ _)).union ?_⟩
  · simp [DAG.Subgraph, terminalPair, Finset.insert_subset_iff, ha, hb, (hT.supported _ ha).1,
      (hT.supported _ ha).2, (hT.supported _ hb).1]
  · simp [DAG.Supported, terminalPair, hc.symm]

/-- Flipping the shared root prefix preserves the full f-DAG invariant on the actual
remaining suffix fork. Unused earlier branches are discarded, and original constraints
may recur later at different timestamps. -/
theorem Trace.prepare_fork_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    (k : ℕ) (hk : 2 * k + 1 ≤ m.commonNodes.length) :
    (m.forkDAG k).IsFDAG sem ((m.left.walk.take k).flip f) := by
  have hT := h.pruned_isFDAG hF hf
  obtain ⟨hsub, hsup⟩ := h.fork_subgraph hF hf k
  refine (h.left_directed.take k).flip_later_subgraph hT hM
    ((h.expansion.grown.ancestry_chronological _).sublist (List.take_sublist k _)) hsub hsup
    fun c hc s hs => ?_
  simp only [forkDAG, DAG.union, terminalPair, Finset.mem_union, Finset.mem_singleton] at hc
  rcases hc with (hc | hc) | rfl
  · obtain ⟨_, ht, he⟩ := (h.left_directed.drop hT.supported k).mem_copies.mp hc
    exact (congrArg Copy.time he) ▸
      (h.expansion.grown.ancestry_chronological _).rel_of_mem_take_of_mem_drop hs ht
  · obtain ⟨_, ht, he⟩ := (h.right_directed.drop hT.supported k).mem_copies.mp hc
    exact (congrArg Copy.time he) ▸ h.prefix_time_lt_right_drop k hk hs ht
  · exact h.stamp_lt_length (List.mem_of_mem_take hs)

/-- A constraint LCA ends the shared node prefix immediately before its two children. -/
theorem ancestor_constraint_length (m : Meeting F) {c : Copy F}
    (hc : m.ancestor? = some (.inr c)) :
    m.commonNodes.length = 2 * ((m.commonNodes.length - 1) / 2) + 2 := by
  have : 0 < m.commonNodes.length := List.length_pos_iff.mpr fun h => by simp [ancestor?, h] at hc
  by_contra hne
  have hh := (m.ancestor_at_common_index hc).1
  rw [show m.commonNodes.length - 1 = 2 * ((m.commonNodes.length - 1) / 2) by omega,
    m.left.nodes_getElem?_even (m.older.ancestry_length _) _
      (m.ancestor_constraint_index_lt hc).1.le] at hh
  cases hh

/-- The two steps selected by the raw constraint-LCA branch use that actual copied node. -/
theorem Trace.constraint_first_copies (h : Trace sem f m) {c : Copy F}
    (hc : m.ancestor? = some (.inr c)) {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    (inArc m.older.stamp s).copy = c ∧ (inArc m.older.stamp t).copy = c := by
  have hlen := m.ancestor_constraint_length hc
  have hside {u : V} {s : Occurrence F × Occurrence F}
      (hk : (m.commonNodes.length - 1) / 2 < (m.older.ancestry u).walk.steps.length)
      (hn : (m.older.ancestry u).nodes[m.commonNodes.length - 1]? = some (.inr c))
      (hs : (m.older.ancestry u).walk.steps[(m.commonNodes.length - 1) / 2]? = some s) :
      (inArc m.older.stamp s).copy = c := by
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hs)
    rw [show m.commonNodes.length - 1 = 2 * ((m.commonNodes.length - 1) / 2) + 1 by omega,
      (m.older.ancestry u).nodes_getElem?_odd (m.older.ancestry_length u) _ hk] at hn
    simpa only [h.expansion.grown.ancestry_times_eq_stamp u, List.getElem_map, inArc,
      Arc.copy, Function.uncurry] using Sum.inr.inj (Option.some.inj hn)
  exact ⟨hside (m.ancestor_constraint_index_lt hc).1 (m.ancestor_at_common_index hc).1 hs,
    hside (m.ancestor_constraint_index_lt hc).2 (m.ancestor_at_common_index hc).2 ht⟩

private theorem Trace.ancestry_times_drop (h : Trace sem f m) (u : V) (n : ℕ) :
    (m.older.ancestry u).times.drop n =
      ((m.older.ancestry u).walk.drop n).steps.map fun s => m.older.stamp s.1 := by
  simpa only [Walk.drop, List.map_drop] using
    congrArg (List.drop n) (h.expansion.grown.ancestry_times_eq_stamp u)

private theorem Trace.stamp_gt_of_drop_succ (h : Trace sem f m) {u : V} {k : ℕ}
    {s t : Occurrence F × Occurrence F}
    (hs : (m.older.ancestry u).walk.steps[k]? = some s)
    (ht : t ∈ ((m.older.ancestry u).walk.drop (k + 1)).steps) :
    m.older.stamp s.1 < m.older.stamp t.1 := by
  have hp : ((m.older.ancestry u).walk.drop k).steps.Pairwise _ :=
    (h.expansion.grown.ancestry_chronological u).sublist (List.drop_sublist k _)
  exact (List.pairwise_cons.mp (Walk.steps_drop_of_getElem? hs ▸ hp)).1 t ht

/-- The child ports at a constraint LCA name distinct variables. Otherwise their common
child would extend the computed common-node prefix, contradicting maximality. -/
theorem Trace.constraint_children_ne (h : Trace sem f m) {c : Copy F}
    (hc : m.ancestor? = some (.inr c)) {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    s.2.var ≠ t.2.var := fun hv => by
  have hsl := List.mem_of_getElem? hs
  have htr := List.mem_of_getElem? ht
  have hcs := h.constraint_first_copies hc hs ht
  cases Prod.ext
    (congrArg Arc.occurrence
      (h.inArc_eq_of_time hsl htr (congrArg Copy.time (hcs.1.trans hcs.2.symm))))
    (congrArg Arc.occurrence (h.expansion.grown.indegree (h.expansion.grown.ancestry_arcs _ hsl).2
      (h.expansion.grown.ancestry_arcs _ htr).2 rfl rfl hv))
  have hb := m.commonNodes_maximal _ (h.expansion.grown.ancestry_step_full_nodes_prefix hsl)
    (h.expansion.grown.ancestry_step_full_nodes_prefix htr)
  simp only [List.length_append, List.length_cons, List.length_nil,
    (m.older.ancestry s.1.var).nodes_length (m.older.ancestry_length _)] at hb
  have := h.expansion.grown.ancestry_step_prefix_length
    (Walk.steps_drop_of_getElem? hs ▸ List.mem_cons_self)
  have := m.ancestor_constraint_length hc
  omega

/-- The copied constraint selected as the LCA is the earliest copy of the remaining fork. -/
theorem Trace.constraint_fork_earliest (h : Trace sem f m) {c : Copy F}
    (hc : m.ancestor? = some (.inr c)) {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    (m.forkDAG ((m.commonNodes.length - 1) / 2)).Earliest c := by
  let k := (m.commonNodes.length - 1) / 2
  have hw := (h.expansion.grown.ancestry_directed h.expansion.visited).drop
    (m.older.toDAG_supported m.roots) k
  have hcs := h.constraint_first_copies hc hs ht
  have hmin {u : V} {x}
      (hp : DirectedPath (m.older.toDAG m.roots) ((m.older.ancestry u).walk.drop k) m.older.stamp)
      (hx : (m.older.ancestry u).walk.steps[k]? = some x) (hxc : (inArc m.older.stamp x).copy = c)
      {d} (hd : d ∈ (pathDAG ((m.older.ancestry u).walk.drop k) m.older.stamp).copies) :
      c.time ≤ d.time := by
    obtain ⟨_, hy, heq⟩ := hp.mem_copies.mp hd
    rw [← congrArg Copy.time hxc, ← congrArg Copy.time heq]
    exact (List.mem_cons.mp (Walk.steps_drop_of_getElem? hx ▸ hy)).elim
      (fun e => by rw [e]) fun hy => (h.stamp_gt_of_drop_succ hx hy).le
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (hw.mem_copies.mpr ⟨s, Walk.steps_drop_of_getElem? hs ▸ List.mem_cons_self, hcs.1⟩)),
    fun _ hd => ?_⟩
  simp only [forkDAG, DAG.union, terminalPair, Finset.mem_union, Finset.mem_singleton] at hd
  rcases hd with (hd | hd) | rfl
  · exact hmin hw hs hcs.1 hd
  · exact hmin ((h.expansion.grown.ancestry_directed h.old_visited).drop
      (m.older.toDAG_supported m.roots) k) ht hcs.2 hd
  · exact (congrArg Copy.time hcs.1).symm.trans_le (h.stamp_lt_length (List.mem_of_getElem? hs)).le

/-- The root-side input at a constraint LCA is a leaf of the selected suffix fork. -/
theorem Trace.constraint_fork_leaf (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) {c : Copy F} (hc : m.ancestor? = some (.inr c))
    {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    ∀ a ∈ (m.forkDAG ((m.commonNodes.length - 1) / 2)).arcs,
      a.occurrence.var = s.1.var → a = inArc m.older.stamp s := by
  let k := (m.commonNodes.length - 1) / 2
  have hT := h.pruned_isFDAG hF hf
  have hdl := Walk.steps_drop_of_getElem? hs
  have hdr := Walk.steps_drop_of_getElem? ht
  have hw := h.left_directed.drop hT.supported k
  have hz := h.right_directed.drop hT.supported k
  have hcs := h.constraint_first_copies hc hs ht
  have haeq := h.inArc_eq_of_time (List.mem_of_getElem? hs) (List.mem_of_getElem? ht)
    (congrArg Copy.time (hcs.1.trans hcs.2.symm))
  have hls : s.1.var = (m.left.walk.drop k).start := (hdl ▸ hw.walk.1).1
  have hrs : s.1.var = (m.right.walk.drop k).start :=
    (congrArg (fun a : Arc F => a.occurrence.var) haeq).trans (hdr ▸ hz.walk.1).1
  intro a ha hv
  rcases (mem_forkDAG_arcs _ _ _).mp ha with ha | ha | rfl | rfl
  exacts [hw.start_arc_eq hT hdl ha (hv.trans hls),
    (hz.start_arc_eq hT hdr ha (hv.trans hrs)).trans haeq.symm,
    (hw.finish_ne_start hT (by simp [k, hdl])
      (by simpa only [Walk.finish_drop, Meeting.left, Log.ancestry_finish] using
        hv.trans hls)).elim,
    (hz.finish_ne_start hT (by simp [k, hdr])
      (by simpa only [Walk.finish_drop, Meeting.right, Log.ancestry_finish] using
        hv.trans hrs)).elim]

/-- At the step selected at `(m.commonNodes.length - 1) / 2`, the suffix fork has precisely
its original single incoming port. The second incoming meeting port is at the strictly later
terminal copy. -/
theorem Trace.constraint_fork_incoming_eq (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) {s : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s) :
    ∀ a ∈ (m.forkDAG ((m.commonNodes.length - 1) / 2)).arcs,
      a.incoming = true → a.copy = (inArc m.older.stamp s).copy →
      a = inArc m.older.stamp s := by
  have hbound := h.stamp_lt_length (List.mem_of_getElem? hs)
  intro a ha hi hac
  have haT := (h.fork_subgraph hF hf _).1.2.2 ha
  simp only [h.pruned_arcs, Finset.mem_insert, List.mem_toFinset] at haT
  rcases haT with rfl | rfl | haT
  · exact absurd (congrArg Copy.time hac) hbound.ne'
  · exact absurd (congrArg Copy.time hac) hbound.ne'
  · exact Log.incoming_time_unique haT
      (h.expansion.grown.ancestry_arcs _ (List.mem_of_getElem? hs)).1 hi rfl
      (congrArg Copy.time hac)

/-- Source Lemma 41's constraint-LCA surgery: flip the actual root-to-left-child path,
remove its root-side input, and reverse that child's LCA incidence. The full remaining
fork is an f-DAG for the prepared labeling. -/
theorem Trace.reroot_constraint_fork (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {c : Copy F} (hc : m.ancestor? = some (.inr c))
    {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    ((m.forkDAG ((m.commonNodes.length - 1) / 2)).reroot
      (inArc m.older.stamp s) (outArc m.older.stamp s)).IsFDAG sem
      ((m.left.walk.take ((m.commonNodes.length - 1) / 2 + 1)).flip f) := by
  let k := (m.commonNodes.length - 1) / 2
  obtain ⟨hkl, hsval⟩ := List.getElem?_eq_some_iff.mp hs
  have hstep {a} (ha : a = inArc m.older.stamp s ∨ a = outArc m.older.stamp s) :
      a ∈ (m.forkDAG k).arcs :=
    (mem_forkDAG_arcs _ _ _).mpr
      (.inl (mem_pathArcs (Walk.steps_drop_of_getElem? hs ▸ List.mem_cons_self) ha))
  have hflip : (m.left.walk.take (k + 1)).flip f =
      pairFlip ((m.left.walk.take k).flip f) s.1 s.2 := by
    simpa only [hsval] using h.left_directed.walk.flip_take_succ f hkl
  exact hflip.symm ▸ (h.prepare_fork_isFDAG hF hf hM k
      (by have := m.ancestor_constraint_length hc; omega)).reroot_earliest hM
    (hstep (.inl rfl)) (hstep (.inr rfl)) rfl rfl
    (Copy.ext (Walk.steps_drop_of_getElem? hs ▸ (h.left_directed.walk.drop k).1).2.1 rfl)
    ((h.constraint_first_copies hc hs ht).1.symm ▸ h.constraint_fork_earliest hc hs ht)
    (h.constraint_fork_leaf hF hf hc hs ht) (h.constraint_fork_incoming_eq hF hf hs)

/-- The constraint-LCA cycle, with its actual terminal and LCA timestamps, embeds into
the prepared rerooted fork. This proves the complete Definition 39 graph condition. -/
theorem Trace.constraint_cycle_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {c : Copy F} (hc : m.ancestor? = some (.inr c))
    {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    let k := (m.commonNodes.length - 1) / 2
    let w := m.left.walk.drop (k + 1)
    let z := m.right.walk.drop (k + 1)
    (blossomDAG (((w.snoc m.current.input m.output).append z.reverse).snoc t.2 s.2)
      (w.steps.map (fun u => m.older.stamp u.1) ++ [m.older.length] ++
        (z.steps.map fun u => m.older.stamp u.1).reverse ++ [c.time]) (w.steps.length + 1)).IsFDAG
      sem ((m.left.walk.take (k + 1)).flip f) := by
  let k := (m.commonNodes.length - 1) / 2
  let w := m.left.walk.drop (k + 1)
  let z := m.right.walk.drop (k + 1)
  let R := (m.forkDAG k).reroot (inArc m.older.stamp s) (outArc m.older.stamp s)
  have hR : R.IsFDAG sem ((m.left.walk.take (k + 1)).flip f) :=
    h.reroot_constraint_fork hF hf hM hc hs ht
  have hcs := h.constraint_first_copies hc hs ht
  have hst : m.older.stamp s.1 = c.time := congrArg Copy.time hcs.1
  have htt : m.older.stamp t.1 = c.time := congrArg Copy.time hcs.2
  have hnew : (outArc m.older.stamp s).reverse ∈ R.arcs := mem_reroot_arcs.mpr (.inl rfl)
  have hsurvive {a} (ha : a ∈ (m.forkDAG k).arcs) (hl : c.time < a.time) : a ∈ R.arcs :=
    mem_reroot_arcs.mpr (.inr ⟨ha, fun he => hl.ne' ((congrArg Arc.time he).trans hst),
      fun he => hl.ne' ((congrArg Arc.time he).trans hst)⟩)
  refine hR.subgraph (blossomDAG_subgraph_of_arcs _ _ _
    (show (m.left.walk.take (k + 1)).finish ∈ R.vars from
      (Walk.finish_take_succ_of_getElem? hs).symm ▸ (hR.supported _ hnew).1)
    hR.supported fun a ham => ?_) (blossomDAG_supported _ _ _)
  simp only [Walk.append, Walk.snoc, Walk.reverse] at ham
  rw [blossomArcs_append_after _ _ _ (by simp) (by simp)] at ham
  rcases List.mem_append.mp ham with ham | ham
  · rcases blossomArcs_meeting_mem m.older.stamp m.older.stamp w.steps z.steps
        m.current.input m.output m.older.length (by
          simpa only [List.append_assoc, List.singleton_append] using ham) with
        ⟨u, hu, ha⟩ | rfl | rfl | ⟨u, hu, ha⟩
    · exact hsurvive ((mem_forkDAG_arcs _ _ _).mpr (.inl (mem_pathArcs (p := m.left.walk.drop k)
          (Walk.steps_drop_of_getElem? hs ▸ List.mem_cons_of_mem s hu) ha)))
        (by rcases ha with rfl | rfl <;> exact hst ▸ h.stamp_gt_of_drop_succ hs hu)
    · exact hsurvive (by simp) (hst ▸ h.stamp_lt_length (List.mem_of_getElem? hs))
    · exact hsurvive (by simp) (hst ▸ h.stamp_lt_length (List.mem_of_getElem? hs))
    · exact hsurvive ((mem_forkDAG_arcs _ _ _).mpr (.inr (.inl
          (mem_pathArcs (p := m.right.walk.drop k)
            (Walk.steps_drop_of_getElem? ht ▸ List.mem_cons_of_mem t hu) ha))))
        (by rcases ha with rfl | rfl <;> exact htt ▸ h.stamp_gt_of_drop_succ ht hu)
  · rcases (by simpa using ham : a = ⟨t.2, c.time, false⟩ ∨ a = ⟨s.2, c.time, true⟩) with rfl | rfl
    · exact mem_reroot_arcs.mpr (.inr ⟨(mem_forkDAG_arcs _ _ _).mpr (.inr (.inl
          (mem_pathArcs (Walk.steps_drop_of_getElem? ht ▸ List.mem_cons_self)
            (.inr (by simp [outArc, htt]))))),
        (fun he => by cases congrArg Arc.incoming he),
        fun he => h.constraint_children_ne hc hs ht
          (congrArg (fun a : Arc F => a.occurrence.var) he).symm⟩)
    · simpa only [Arc.reverse, outArc, hst, Bool.not_false] using hnew

/-- Past the common prefix, joining the two actual ancestral suffixes at the terminal
pair gives an incidence trail. This applies to both LCA branches. -/
theorem Trace.drop_join_isWalk (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (k : ℕ) (hk : m.commonNodes.length < 2 * k + 2) :
    (((m.left.walk.drop k).snoc m.current.input m.output).append
      (m.right.walk.drop k).reverse).IsWalk := by
  have hT := h.pruned_isFDAG hF hf
  have hw := h.left_directed.drop hT.supported k
  have hz := h.right_directed.drop hT.supported k
  have hpair := (mem_partners sem f _ _).mp h.partner
  have hused {v n o} (ho : o ∈ ((m.older.ancestry v).walk.drop n).edges) : o ∈ m.older.used :=
    let ⟨s, hs, hso⟩ := List.mem_flatMap.mp ho
    m.older.ancestry_edges_subset v (List.mem_flatMap.mpr ⟨s, List.mem_of_mem_drop hs, hso⟩)
  exact hw.walk.join_meeting hz.walk
    (by simp only [Walk.finish_drop, Meeting.left, Log.ancestry_finish])
    (by simp only [Walk.finish_drop, Meeting.right, Log.ancestry_finish]) hpair.1
    (fun he => hpair.2.1 (congrArg Occurrence.var he))
    (hw.disjoint_edges hz hT ((h.left_drop_disjoint_right k hk).mono_right
      (h.right_directed.drop_copies_subset hT.supported k)))
    (fun ho => h.expansion.unused (hused ho)) (fun ho => h.output_unused (hused ho))
    (fun ho => h.expansion.unused (hused ho)) (fun ho => h.output_unused (hused ho))

/-- The constraint-LCA branch closes its joined suffixes through the two distinct,
fresh LCA child incidences. No incidence is repeated by the resulting closed trail. -/
theorem Trace.constraint_cycle_isWalk (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) {c : Copy F} (hc : m.ancestor? = some (.inr c))
    {s t : Occurrence F × Occurrence F}
    (hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]? = some s)
    (ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? = some t) :
    let k := (m.commonNodes.length - 1) / 2
    ((((m.left.walk.drop (k + 1)).snoc m.current.input m.output).append
      (m.right.walk.drop (k + 1)).reverse).snoc t.2 s.2).IsWalk := by
  let k := (m.commonNodes.length - 1) / 2
  let w := m.left.walk.drop (k + 1)
  let z := m.right.walk.drop (k + 1)
  have hcs := h.constraint_first_copies hc hs ht
  have hT := h.pruned_isFDAG hF hf
  have hw := h.left_directed.drop hT.supported (k + 1)
  have hz := h.right_directed.drop hT.supported (k + 1)
  have hnot {a} (ha : a ∈ m.prunedDAG.arcs) (hat : a.time = c.time)
      (hau : a.occurrence ∈ m.older.used)
      (ho : a.occurrence ∈ ((w.snoc m.current.input m.output).append z.reverse).edges) : False := by
    rw [Walk.edges_append, Walk.edges_reverse] at ho
    rcases List.mem_append.mp ho with ho | ho
    · change a.occurrence ∈ Walk.edgesOf (w.steps ++ [(m.current.input, m.output)]) at ho
      rcases List.mem_append.mp
          (Walk.edgesOf_append w.steps [(m.current.input, m.output)] ▸ ho) with ho | ho
      · exact hw.occurrence_not_mem_of_earlier hT ha
          (fun _ hu => hat ▸ congrArg Copy.time hcs.1 ▸ h.stamp_gt_of_drop_succ hs hu) ho
      · exact (by simpa [Walk.edgesOf] using ho :
            a.occurrence = m.current.input ∨ a.occurrence = m.output).elim
          (fun he => h.expansion.unused (he ▸ hau)) fun he => h.output_unused (he ▸ hau)
    · exact hz.occurrence_not_mem_of_earlier hT ha
        (fun _ hu => hat ▸ congrArg Copy.time hcs.2 ▸ h.stamp_gt_of_drop_succ ht hu)
        (List.mem_reverse.mp ho)
  refine (h.drop_join_isWalk hF hf (k + 1)
      (by have := m.ancestor_constraint_length hc; omega)).snoc ?_
    ((Walk.steps_drop_of_getElem? ht ▸ (h.right_directed.walk.drop k).1).2.1.symm.trans
      ((congrArg Copy.constraint hcs.2).trans ((congrArg Copy.constraint hcs.1).symm.trans
        (Walk.steps_drop_of_getElem? hs ▸ (h.left_directed.walk.drop k).1).2.1)))
    (fun he => h.constraint_children_ne hc hs ht (congrArg Occurrence.var he).symm)
    (hnot (h.right_directed.outgoing t (List.mem_of_getElem? ht)) (congrArg Copy.time hcs.2)
      (m.older.ancestry_edges_subset _
        (List.mem_flatMap.mpr ⟨t, List.mem_of_getElem? ht, by simp [outArc]⟩)))
    (hnot (h.left_directed.outgoing s (List.mem_of_getElem? hs)) (congrArg Copy.time hcs.1)
      (m.older.ancestry_edges_subset _
        (List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hs, by simp [outArc]⟩)))
  rw [Walk.finish_join_meeting _ _ _ _ hz.walk.1
    (by simp only [Walk.finish_drop, Meeting.right, Log.ancestry_finish])]
  exact (Walk.finish_take_succ_of_getElem? ht).symm

/-- The raw constraint-LCA extractor supplies precisely the rerooted cycle just proved
to be an f-DAG, with its actual timestamps and child incidences. -/
theorem Trace.constraint_blossom_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {c : Copy F} (hc : m.ancestor? = some (.inr c)) {b : BlossomData F}
    (hb : m.blossomData = some b) :
    (blossomDAG b.cycle b.times b.pivot).IsFDAG sem (b.prepare.flip f) := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, ha, _⟩ | ⟨_, _, _, ha, hs, ht, rfl⟩
  · simp [hc] at ha
  · cases Sum.inr.inj (Option.some.inj (hc.symm.trans ha))
    simpa only [Meeting.left, Meeting.right, h.ancestry_times_drop] using
      h.constraint_cycle_isFDAG hF hf hM hc hs ht

/-- Both LCA branches return the full timestamped f-DAG required in Definition 39,
under the labeling obtained by their actual preparatory root-path flip. -/
theorem Trace.blossom_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {b : BlossomData F} (hb : m.blossomData = some b) :
    (blossomDAG b.cycle b.times b.pivot).IsFDAG sem (b.prepare.flip f) := by
  match ha : m.ancestor? with
  | none => simp [blossomData, ha] at hb
  | some (.inl v) => exact h.variable_blossom_isFDAG hF hf hM ha hb
  | some (.inr c) => exact h.constraint_blossom_isFDAG hF hf hM ha hb

/-- Joining suffixes of actual ancestries preserves original internal consistency.
Reversal is used here only for internal consistency, not for f-walk prefix validity. -/
theorem Trace.drop_join_consistent (h : Trace sem f m) (k : ℕ) :
    Walk.InternallyConsistent f
      (((m.left.walk.drop k).snoc m.current.input m.output).append
        (m.right.walk.drop k).reverse).steps := by
  have hg : Grown sem f (Forest.roots f) m.older := h.roots_eq ▸ h.expansion.grown
  have htail : Walk.InternallyConsistent f
      ((m.current.input, m.output) :: (m.right.walk.drop k).reverse.steps) :=
    ⟨match hz : (m.right.walk.drop k).steps with
      | [] => .inl (by simp [Walk.reverse, hz])
      | _ :: _ => .inr (hg.ancestry_finish_consistent fun he => by
          simp [Walk.drop, Meeting.right, he] at hz),
      (by simpa only [List.append_nil, Walk.drop, Meeting.right] using
          Walk.InternallyConsistent.append_of_outputs (ts := [])
            (fun s hs => hg.ancestry_output_consistent _ (List.mem_of_mem_drop hs)) trivial
        : Walk.InternallyConsistent f (m.right.walk.drop k).steps).reverse
        (h.right_directed.walk.drop k).1⟩
  simpa only [Meeting.left, Walk.drop, Walk.append, Walk.snoc, List.append_assoc,
    List.singleton_append] using Walk.InternallyConsistent.append_of_outputs
      (fun s hs => hg.ancestry_output_consistent _ (List.mem_of_mem_drop hs)) htail

/-- The actual cycle in either branch is internally consistent under the original
labeling. Only its base can be inconsistent after preparation. -/
theorem Trace.blossom_original_consistent (h : Trace sem f m) {b : BlossomData F}
    (hb : m.blossomData = some b) : Walk.InternallyConsistent f b.cycle.steps := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, s, t, _, _, ht, rfl⟩
  · exact h.drop_join_consistent _
  · let k := (m.commonNodes.length - 1) / 2
    refine (h.drop_join_consistent (k + 1)).snoc (m.left.walk.drop (k + 1)).start t.2 s.2 (.inr ?_)
    change ¬ Inconsistent f
      (((m.left.walk.drop (k + 1)).snoc m.current.input m.output).append
        (m.right.walk.drop (k + 1)).reverse).finish
    rw [Walk.finish_join_meeting _ _ _ _ (h.right_directed.walk.drop (k + 1)).1
      (by simp only [Walk.finish_drop, Meeting.right, Log.ancestry_finish]),
      Walk.drop, Walk.finish_take_succ_of_getElem? ht]
    exact (h.roots_eq ▸ h.expansion.grown).ancestry_output_consistent _ (List.mem_of_getElem? ht)

/-- Both actual LCA cycles are closed incidence trails, including the final pair of
fresh LCA child ports in the copied-constraint branch. -/
theorem Trace.blossom_cycle_isWalk (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) {b : BlossomData F} (hb : m.blossomData = some b) :
    b.cycle.IsWalk := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, ha, rfl⟩ | ⟨_, _, _, ha, hs, ht, rfl⟩
  · exact h.drop_join_isWalk hF hf _ (by have := m.ancestor_variable_length ha; omega)
  · exact h.constraint_cycle_isWalk hF hf ha hs ht

/-- Every returned preparatory walk is an actual prefix of the left root ancestry. -/
theorem blossom_prepare_prefix {b : BlossomData F} (hb : m.blossomData = some b) :
    ∃ n, b.prepare = m.left.walk.take n := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
    exact ⟨_, rfl⟩

/-- The preparatory root path ends at the base of the actual returned cycle. -/
theorem blossom_prepare_finish {b : BlossomData F} (hb : m.blossomData = some b) :
    b.prepare.finish = b.cycle.start := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

/-- Timestamp and pivot metadata from either extractor branch have exactly the lengths
needed for its two-arm cycle, and the terminal meeting step is present. -/
theorem blossom_metadata {b : BlossomData F} (hb : m.blossomData = some b) :
    b.times.length = b.cycle.steps.length ∧ 0 < b.pivot ∧ b.pivot ≤ b.cycle.steps.length := by
  have : m.left.times.length = m.left.walk.steps.length := m.older.ancestry_length _
  have : m.right.times.length = m.right.walk.steps.length := m.older.ancestry_length _
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
    simp [Walk.append, Walk.snoc, Walk.reverse, Walk.drop] <;> omega

private theorem Trace.join_times_nodup (h : Trace sem f m) (k : ℕ)
    (hk : m.commonNodes.length < 2 * k + 2) :
    (m.left.times.drop k ++ [m.older.length] ++ (m.right.times.drop k).reverse).Nodup := by
  have hnodup (u : V) : ((m.older.ancestry u).times.drop k).Nodup :=
    ((m.older.ancestry_times_pairwise u).imp ne_of_lt).sublist (List.drop_sublist _ _)
  simp only [Meeting.left, Meeting.right, List.nodup_append, List.nodup_singleton,
    List.nodup_reverse, List.mem_singleton, List.mem_reverse, List.mem_append, forall_eq,
    true_and, hnodup]
  refine ⟨fun _ ht he => (m.older.ancestry_time_lt _ (List.mem_of_mem_drop ht)).ne he,
    fun t ht u hu he => ?_⟩
  rcases ht with ht | rfl
  · rw [h.ancestry_times_drop] at ht hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    exact Finset.disjoint_left.mp (h.left_drop_disjoint_right k hk)
      (((h.expansion.grown.ancestry_directed h.expansion.visited).drop
        (m.older.toDAG_supported m.roots) k).mem_copies.mpr ⟨s, hs, rfl⟩)
      (h.right_directed.mem_copies.mpr ⟨z, List.mem_of_mem_drop hz,
        (congrArg Arc.copy
          (h.inArc_eq_of_time (List.mem_of_mem_drop hs) (List.mem_of_mem_drop hz) he)).symm⟩)
  · exact (m.older.ancestry_time_lt _ (List.mem_of_mem_drop hu)).ne he.symm

/-- Actual extractor timestamps distinguish every copied cycle step in both LCA branches.
The cross-arm distinction follows from the ancestry common-prefix theorem. Original
constraints may still occur repeatedly, at different timestamps. -/
theorem Trace.blossom_times_nodup (h : Trace sem f m) {b : BlossomData F}
    (hb : m.blossomData = some b) : b.times.Nodup := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, ha, rfl⟩ | ⟨c, s, t, ha, hs, ht, rfl⟩
  · exact h.join_times_nodup _ (by have := m.ancestor_variable_length ha; omega)
  · have hcs := h.constraint_first_copies ha hs ht
    have hlate {v : V} {x}
        (hx : (m.older.ancestry v).walk.steps[(m.commonNodes.length - 1) / 2]? = some x)
        (hxc : (inArc m.older.stamp x).copy = c) {t'}
        (ht' : t' ∈ (m.older.ancestry v).times.drop ((m.commonNodes.length - 1) / 2 + 1)) :
        c.time < t' := by
      obtain ⟨_, hw, rfl⟩ := List.mem_map.mp (h.ancestry_times_drop v _ ▸ ht')
      exact congrArg Copy.time hxc ▸ h.stamp_gt_of_drop_succ hx hw
    refine List.nodup_append.mpr
      ⟨h.join_times_nodup _ (by have := m.ancestor_constraint_length ha; omega),
        List.nodup_singleton _, fun _ ht' _ hu => ?_⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at ht' hu
    subst hu
    rcases ht' with (ht' | rfl) | ht'
    exacts [(hlate hs hcs.1 ht').ne',
      ((congrArg Copy.time hcs.1).symm.trans_lt (h.stamp_lt_length (List.mem_of_getElem? hs))).ne',
      (hlate ht hcs.2 ht').ne']

/-- The returned preparatory path is a trail from an originally inconsistent root. -/
theorem Trace.blossom_prepare_isWalk (h : Trace sem f m) {b : BlossomData F}
    (hb : m.blossomData = some b) : b.prepare.IsWalk ∧ Inconsistent f b.prepare.start :=
  let ⟨n, hp⟩ := blossom_prepare_prefix hb
  hp ▸ ⟨h.left_directed.walk.take n,
    (mem_roots f _).mp (h.roots_eq ▸ h.expansion.grown.ancestry_start_root h.expansion.visited)⟩

/-- A variable LCA of an actual terminal event is a root. Its returned preparatory
path is therefore empty, as specified in source Section 5.3. -/
theorem Trace.variable_prepare_empty (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) {v : V} (ha : m.ancestor? = some (.inl v)) :
    (m.left.walk.take ((m.commonNodes.length - 1) / 2)).steps = [] := by
  let k := (m.commonNodes.length - 1) / 2
  have hT := h.pruned_isFDAG hF hf
  have hbase := m.ancestor_variable_prefix ha
  have hd := (h.left_drop_disjoint_right k
      (by have := m.ancestor_variable_length ha; omega)).mono_right
    (h.right_directed.drop_copies_subset hT.supported k)
  have hab := (mem_partners sem f _ _).mp h.partner
  have hfirst {o : Occurrence F}
      (hq : DirectedPath m.prunedDAG ((m.older.ancestry o.var).walk.drop k) m.older.stamp)
      (hdm : (⟨o, m.older.length, true⟩ : Arc F) ∈ m.prunedDAG.arcs) :
      ∃ e ∈ m.prunedDAG.arcs, e.incoming = true ∧
        e.occurrence.var = ((m.older.ancestry o.var).walk.drop k).start ∧
        (e.copy ∈ (pathDAG ((m.older.ancestry o.var).walk.drop k) m.older.stamp).copies ∨
          e = ⟨o, m.older.length, true⟩) := by
    cases he : ((m.older.ancestry o.var).walk.drop k).steps with
    | nil => exact ⟨_, hdm, rfl, by simpa only [Walk.finish, he, Walk.finishFrom] using
        ((Walk.finish_drop _ k).trans (m.older.ancestry_finish o.var)).symm, .inr rfl⟩
    | cons s _ => exact ⟨inArc m.older.stamp s, hq.incoming s (he ▸ List.mem_cons_self), rfl,
        (he ▸ hq.walk.1).1, .inl (hq.mem_copies.mpr ⟨s, he ▸ List.mem_cons_self, rfl⟩)⟩
  obtain ⟨x, hxm, hxi, hxv, hxc⟩ :=
    hfirst (h.left_directed.drop hT.supported k) (by simp [h.pruned_arcs])
  obtain ⟨y, hym, hyi, hyv, hyc⟩ :=
    hfirst (h.right_directed.drop hT.supported k) (by simp [h.pruned_arcs])
  by_contra hn
  obtain ⟨s, hs, hsf⟩ := Walk.finish_step (m.left.walk.take k) hn
  have hxy := hT.incoming_eq_of_parent hF (h.left_directed.outgoing s (List.mem_of_mem_take hs))
    hxm hym rfl hxi hyi ((hxv.trans hbase.1).trans (hsf.trans hbase.1).symm)
    ((hyv.trans hbase.2).trans (hsf.trans hbase.1).symm)
  rcases hxc with hxc | rfl <;> rcases hyc with hyc | rfl
  exacts [Finset.disjoint_left.mp hd hxc (hxy.symm ▸ hyc),
    h.copy_fresh h.expansion.visited (((congrArg Arc.copy hxy).trans
      (Copy.ext hab.1.symm rfl : (⟨m.output, m.older.length, true⟩ : Arc F).copy = m.copy)) ▸
      h.left_directed.drop_copies_subset hT.supported k hxc),
    h.copy_fresh h.old_visited ((show y.copy = m.copy from (congrArg Arc.copy hxy).symm) ▸
      h.right_directed.drop_copies_subset hT.supported k hyc),
    hab.2.1 (congrArg (fun e : Arc F => e.occurrence.var) hxy)]

/-- A nonempty preparatory path ends at an originally consistent discovered variable. -/
theorem Trace.blossom_prepare_finish_consistent (h : Trace sem f m) {b : BlossomData F}
    (hb : m.blossomData = some b) (hn : b.prepare.steps ≠ []) :
    ¬ Inconsistent f b.prepare.finish :=
  let ⟨_, hs, he⟩ := Walk.finish_step b.prepare hn
  let ⟨_, hp⟩ := blossom_prepare_prefix hb
  he ▸ (h.roots_eq ▸ h.expansion.grown).ancestry_output_consistent _
    (List.mem_of_mem_take (hp ▸ hs))

open scoped symmDiff in
/-- Preparation moves the original root defect to the actual cycle base. -/
theorem Trace.blossom_base_inconsistent (h : Trace sem f m) (hF : EdgeInstance F)
    {b : BlossomData F} (hb : m.blossomData = some b) :
    Inconsistent (b.prepare.flip f) b.cycle.start := by
  obtain ⟨hw, hr⟩ := h.blossom_prepare_isWalk hb
  rw [← blossom_prepare_finish hb, ← mem_defects, hw.defects_flip hF]
  by_cases hn : b.prepare.steps = []
  · simp [Walk.finish, hn, Walk.finishFrom, mem_defects, hr]
  · have hc := h.blossom_prepare_finish_consistent hb hn
    simp [Finset.mem_symmDiff, mem_defects, hc,
      show b.prepare.finish ≠ b.prepare.start from fun he => hc (he.symm ▸ hr)]

open scoped symmDiff in
/-- Preparatory root-path flipping preserves the number of defects. This is the
counting interface needed before contracting the returned blossom. -/
theorem Trace.blossom_prepare_card_defects (h : Trace sem f m) (hF : EdgeInstance F)
    {b : BlossomData F} (hb : m.blossomData = some b) :
    (defects (b.prepare.flip f)).card = (defects f).card := by
  obtain ⟨hw, hr⟩ := h.blossom_prepare_isWalk hb
  rw [hw.defects_flip hF]
  by_cases hn : b.prepare.steps = []
  · simp [Walk.finish, hn, Walk.finishFrom]
  · have hrm := mem_defects.mpr hr
    have he : b.prepare.finish ∉ (defects f).erase b.prepare.start := fun hm =>
      h.blossom_prepare_finish_consistent hb hn (mem_defects.mp (Finset.mem_of_mem_erase hm))
    have := Finset.card_pos.mpr ⟨_, hrm⟩
    simp [Finset.symmDiff_singleton_eq, hrm, he]; omega

/-- Source Lemma 41, arXiv:1602.03124v6, printed pp. 19–20: the actual returned cycle
is a Definition 39 blossom after the actual preparatory path is flipped. The alternative
proof transfers the later fork through chronological prefix flips, then uses Lemma 37
rerooting at a constraint LCA. No correctness premise is added to the raw extractor. -/
theorem Trace.blossom_correct (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {b : BlossomData F} (hb : m.blossomData = some b) :
    b.cycle.IsBlossom sem (b.prepare.flip f) := by
  have hw := h.blossom_cycle_isWalk hF hf hb
  have ⟨hlen, hpos, hle⟩ := blossom_metadata hb
  have ⟨hpw, hpr⟩ := h.blossom_prepare_isWalk hb
  exact ⟨hw, h.blossom_cycle_closed hb, List.ne_nil_of_length_pos (hpos.trans_le hle),
    h.blossom_base_inconsistent hF hb,
    hw.internallyConsistent_flip hF hpw f (blossom_prepare_finish hb) hpr
      (h.blossom_original_consistent hb),
    b.times, b.pivot, b.cycle.distinctCopies_of_nodup_times hlen (h.blossom_times_nodup hb),
    hpos, hle,
    Subsingleton.elim (inferInstance : DecidableEq V) (Classical.decEq V) ▸
      h.blossom_isFDAG hF hf hM hb⟩

end Cslib.Logic.PL.CSP.Forest.Meeting

namespace Cslib.Logic.PL.CSP.Forest

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]

/-- Fresh-run blossom correctness, including source-strength cycle validity, validity of
the preparatory labeling, and preservation of its defect count. The only search premise
is the actual result equation; all forest and event invariants are derived from the run. -/
theorem search_blossom_correct (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) (hF : EdgeInstance F) (hf : ValidLabeling sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {m : Meeting F}
    (hr : search sem f = .blossom m) :
    ∃ b, m.blossomData = some b ∧ b.cycle.IsBlossom sem (b.prepare.flip f) ∧
      ValidLabeling sem (b.prepare.flip f) ∧
      (defects (b.prepare.flip f)).card = (defects f).card := by
  have ht := search_trace sem f hF
  have he : (search sem f).Classified :=
    run_event_roots sem f (Forest.roots f) [] (incidenceList F)
  rw [hr] at ht he
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (m.blossomData_isSome he)
  exact ⟨b, hb, ht.blossom_correct hF hf hM hb, ht.blossom_prepare_valid hF hf hM hb,
    ht.blossom_prepare_card_defects hF hb⟩

end Cslib.Logic.PL.CSP.Forest
