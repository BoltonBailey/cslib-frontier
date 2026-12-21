/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths
public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Operations
import Mathlib.Data.List.Flatten

/-!
# Variable-ended subpaths of directed incidence trails

Dropping whole steps starts at the actual endpoint of the removed prefix. Directed paths
inherit their ambient DAG certificate on suffixes, so Corollary 36 applies to suffixes without
assuming that reversal preserves arbitrary f-walk validity.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V : Type*} {F : CSP Rel V}

namespace Walk

/-- Append one linked step at two distinct unused incidences. -/
theorem IsWalk.snoc {w : Walk F} (hw : w.IsWalk) {o p : Occurrence F}
    (ho : o.var = w.finish) (hc : o.constraint = p.constraint) (hne : o ≠ p)
    (hno : o ∉ w.edges) (hnp : p ∉ w.edges) : (w.snoc o p).IsWalk :=
  ⟨hw.1.snoc ho hc, nodup_edges_snoc w o p hw.2 hno hnp hne⟩

/-- Reversing a linked walk preserves consistency of its internal variables. This says
nothing about prefix validity, which need not survive reversal. -/
theorem InternallyConsistent.reverse {v : V} {ss : List (Occurrence F × Occurrence F)}
    {f : OccurrenceLabeling F Bool} (hl : Linked v ss) (hc : InternallyConsistent f ss) :
    InternallyConsistent f (ss.reverse.map Prod.swap) := by
  fun_induction Linked v ss with
  | case1 => trivial
  | case2 v o p ss ih =>
    rw [List.reverse_cons, List.map_append]
    exact (ih hl.2.2 hc.2).snoc _ p o (hc.1.imp (by simp) (hl.2.2.finishFrom_reverse.symm ▸ ·))

/-- Remove the first `n` steps, starting at the endpoint of that prefix. -/
@[expose] def drop (w : Walk F) (n : ℕ) : Walk F :=
  ⟨(w.take n).finish, w.steps.drop n⟩

/-- A suffix of a linked incidence trail remains a linked incidence trail. -/
theorem IsWalk.drop {w : Walk F} (hw : w.IsWalk) (n : ℕ) : (w.drop n).IsWalk :=
  ⟨((linked_append_iff w.start (w.steps.take n) (w.steps.drop n)).mp
      (by simpa only [List.take_append_drop] using hw.1)).2,
    ((List.drop_sublist n w.steps).flatMap _).nodup hw.2⟩

/-- The prefix and suffix recover the exact candidate steps and starting variable. -/
@[simp] theorem take_append_drop (w : Walk F) (n : ℕ) :
    (w.take n).append (w.drop n) = w :=
  congrArg (Walk.mk w.start) (List.take_append_drop n w.steps)

/-- Removing a prefix does not change the final variable. -/
@[simp] theorem finish_drop (w : Walk F) (n : ℕ) : (w.drop n).finish = w.finish := by
  simp only [drop, take, finish, ← finishFrom_append, List.take_append_drop]

/-- A nonempty candidate ends at the output variable of one of its actual steps. -/
theorem finish_step (w : Walk F) (hne : w.steps ≠ []) :
    ∃ s ∈ w.steps, s.2.var = w.finish :=
  ⟨w.steps.getLast hne, List.getLast_mem hne, by
    simpa only [finish, finishFrom_append, finishFrom] using
      congrArg (finishFrom w.start) (List.dropLast_append_getLast hne)⟩

/-- The prefix through a selected step ends at that step's output variable. -/
theorem finish_take_succ (w : Walk F) {k : ℕ} (hk : k < w.steps.length) :
    (w.take (k + 1)).finish = w.steps[k].2.var := by
  simp only [take, finish, List.take_succ_eq_append_getElem hk, finishFrom_append, finishFrom]

/-- The prefix through a step selected by `getElem?` ends at that step's output variable. -/
theorem finish_take_succ_of_getElem? {w : Walk F} {k : ℕ}
    {s : Occurrence F × Occurrence F} (hs : w.steps[k]? = some s) :
    (w.take (k + 1)).finish = s.2.var :=
  (List.getElem?_eq_some_iff.mp hs).elim fun hk h => h ▸ finish_take_succ w hk

/-- Dropping up to a step selected by `getElem?` begins with that step. -/
theorem steps_drop_of_getElem? {w : Walk F} {k : ℕ}
    {s : Occurrence F × Occurrence F} (hs : w.steps[k]? = some s) :
    (w.drop k).steps = s :: (w.drop (k + 1)).steps :=
  (List.getElem?_eq_some_iff.mp hs).elim fun hk h => h ▸ List.drop_eq_getElem_cons hk

/-- Extending a trail prefix by its next actual step performs exactly the corresponding
two-port move, with cancellation handled by `DAG.pairFlip`. -/
theorem IsWalk.flip_take_succ {w : Walk F} (hw : w.IsWalk)
    (f : OccurrenceLabeling F Bool) {k : ℕ} (hk : k < w.steps.length) :
    (w.take (k + 1)).flip f =
      DAG.pairFlip ((w.take k).flip f) w.steps[k].1 w.steps[k].2 := by
  have htake : w.take (k + 1) = (w.take k).snoc w.steps[k].1 w.steps[k].2 :=
    congrArg (Walk.mk w.start) (List.take_succ_eq_append_getElem hk)
  have hp := (hw.take (k + 1)).2
  rw [htake, edges, Walk.snoc, edgesOf_append, List.nodup_append] at hp
  have hne : w.steps[k].1 ≠ w.steps[k].2 := by simpa [edgesOf] using hp.2.1
  rw [htake, flip_snoc _ f _ _ (hw.take k) (fun hm => hp.2.2 _ hm _ (by simp [edgesOf]) rfl)
    (fun hm => hp.2.2 _ hm _ (by simp [edgesOf]) rfl) hne, DAG.pairFlip_eq _ hne]

/-- Join two disjoint trails at a fresh constraint step, traversing the second trail in
reverse. Prefix validity is a separate theorem about directed DAG paths. -/
theorem IsWalk.join_meeting {w z : Walk F} (hw : w.IsWalk) (hz : z.IsWalk)
    {a b : Occurrence F} (ha : a.var = w.finish) (hb : b.var = z.finish)
    (hc : a.constraint = b.constraint) (hne : a ≠ b) (hd : List.Disjoint w.edges z.edges)
    (haw : a ∉ w.edges) (hbw : b ∉ w.edges) (haz : a ∉ z.edges) (hbz : b ∉ z.edges) :
    ((w.snoc a b).append z.reverse).IsWalk := by
  refine (hw.snoc ha hc hne haw hbw).append hz.reverse (finish_snoc w a b ▸ hb) fun o ho hz' => ?_
  have := @hd o
  grind [edges_reverse, Walk.snoc, edges, edgesOf_append, edgesOf_cons, edgesOf]

/-- Joining at the second trail's endpoint and reading it backward ends at its start. -/
theorem finish_join_meeting (w z : Walk F) (a b : Occurrence F)
    (hz : Linked z.start z.steps) (hb : b.var = z.finish) :
    ((w.snoc a b).append z.reverse).finish = z.start := by
  simp only [append, snoc, reverse, finish, finishFrom_append, finishFrom, hb,
    hz.finishFrom_reverse]

end Walk

namespace DAG

/-- A directed path remains directed in a larger incidence graph. -/
theorem DirectedPath.mono {S T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath S w time) (hst : S.Subgraph T) : DirectedPath T w time :=
  ⟨hp.walk, hst.1 hp.start_mem, fun s hs => hst.2.2 (hp.incoming s hs),
    fun s hs => hst.2.2 (hp.outgoing s hs), hp.copies_injective⟩

/-- Copied constraints of a directed path are exactly the copied nodes of its steps. -/
theorem DirectedPath.mem_copies [DecidableEq V] {T : DAG F} {w : Walk F}
    {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) {c : Copy F} :
    c ∈ (pathDAG w time).copies ↔ ∃ s ∈ w.steps, (inArc time s).copy = c := by
  simp only [pathDAG, pathArcs, Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨s, hs, hc⟩ => ⟨inArc time s, ⟨s, hs, .inl rfl⟩, hc⟩⟩
  rintro ⟨_, ⟨s, hs, rfl | rfl⟩, rfl⟩
  · exact ⟨s, hs, rfl⟩
  · exact ⟨s, hs, Copy.ext (linked_constraint hp.walk.1 hs) rfl⟩

/-- Both endpoints of a directed path belong to its ambient graph's variable support. -/
theorem DirectedPath.finish_mem {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (hs : T.Supported) : w.finish ∈ T.vars := by
  rcases eq_or_ne w.steps [] with h0 | hne
  · simpa only [Walk.finish, h0, Walk.finishFrom] using hp.start_mem
  · obtain ⟨s, hsm, hsf⟩ := w.finish_step hne
    exact hsf ▸ (hs _ (hp.outgoing s hsm)).1

/-- A suffix is a directed path in the same ambient graph, at the original timestamps. -/
theorem DirectedPath.drop {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (hs : T.Supported) (n : ℕ) :
    DirectedPath T (w.drop n) time :=
  ⟨hp.walk.drop n, (hp.take n).finish_mem hs, fun s hm => hp.incoming s (List.mem_of_mem_drop hm),
    fun s hm => hp.outgoing s (List.mem_of_mem_drop hm),
    fun s hm t hn => hp.copies_injective s (List.mem_of_mem_drop hm) t (List.mem_of_mem_drop hn)⟩

/-- Dropping a prefix shrinks the set of copied constraints of a directed path. -/
theorem DirectedPath.drop_copies_subset [DecidableEq V] {T : DAG F} {w : Walk F}
    {time : Occurrence F → ℕ} (hp : DirectedPath T w time) (hs : T.Supported) (k : ℕ) :
    (pathDAG (w.drop k) time).copies ⊆ (pathDAG w time).copies := fun _ hc =>
  let ⟨s, hsm, he⟩ := (hp.drop hs k).mem_copies.mp hc
  hp.mem_copies.mpr ⟨s, List.mem_of_mem_drop hsm, he⟩

private theorem image_pathArcs (q : Walk F) (time : Occurrence F → ℕ) :
    (pathArcs q time).image Arc.occurrence = q.edges.toFinset := by
  classical
  ext o
  simpa [DAG.flip, Walk.flip, pathDAG] using congrFun (pathDAG_flip q time fun _ => false) o

/-- Copied-node disjointness of paths in an f-DAG implies disjointness of their actual
incidence lists, by the original-incidence uniqueness condition. -/
theorem DirectedPath.disjoint_edges [DecidableEq V] {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w z : Walk F}
    {timeW timeZ : Occurrence F → ℕ} (hw : DirectedPath T w timeW)
    (hz : DirectedPath T z timeZ) (h : T.IsFDAG sem f)
    (hd : Disjoint (pathDAG w timeW).copies (pathDAG z timeZ).copies) :
    List.Disjoint w.edges z.edges := by
  intro o ho hp
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (image_pathArcs w timeW ▸ List.mem_toFinset.mpr ho)
  obtain ⟨b, hb, hf⟩ := Finset.mem_image.mp (image_pathArcs z timeZ ▸ List.mem_toFinset.mpr hp)
  exact Finset.disjoint_left.mp hd ((pathDAG_supported w timeW) a ha).2
    (h.unique a ((hw.subgraph h.supported).2.2 ha) b ((hz.subgraph h.supported).2.2 hb)
      (he.trans hf.symm) ▸ ((pathDAG_supported z timeZ) b hb).2)

/-- The graph flip at two meeting paths equals the flip of their joined positional walk.
This identity alone does not assert validity of any prefix. -/
theorem meeting_flip_eq [DecidableEq V] (w z : Walk F)
    (timeW timeZ : Occurrence F → ℕ) (a b : Arc F) (f : OccurrenceLabeling F Bool) :
    ((((pathDAG w timeW).union (pathDAG z timeZ)).union (terminalPair a b)).flip f) =
      ((w.snoc a.occurrence b.occurrence).append z.reverse).flip f := by
  refine congrArg (BitString.flipOn · f) (Finset.ext fun o => ?_)
  rw [Walk.edges_append, Walk.edges_reverse]
  simp [DAG.union, terminalPair, pathDAG, Finset.image_union, image_pathArcs,
    Walk.snoc, Walk.edges, Walk.edgesOf]

/-- Every variable-ended prefix of the walk formed by two meeting directed paths has a
valid flip. Prefixes after the meeting use suffixes of the second directed path in Corollary
36; this does not assume reversal closure of f-walks. -/
theorem DirectedPath.valid_take_meeting [DecidableEq V] {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w z : Walk F}
    {timeW timeZ : Occurrence F → ℕ} {a b : Arc F}
    (hw : DirectedPath T w timeW) (hz : DirectedPath T z timeZ)
    (h : T.IsFDAG sem f) (hM : EdgeInstance.EvenConstraints sem F)
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hai : a.incoming = true)
    (hcopy : a.copy = b.copy) (hne : a ≠ b)
    (hd : Disjoint (pathDAG w timeW).copies (pathDAG z timeZ).copies)
    (hwfresh : a.copy ∉ (pathDAG w timeW).copies)
    (hzfresh : a.copy ∉ (pathDAG z timeZ).copies) (n : ℕ) :
    ValidLabeling sem ((((w.snoc a.occurrence b.occurrence).append z.reverse).take n).flip f) := by
  by_cases hn : n ≤ w.steps.length
  · convert hw.valid_take h hM n using 2
    exact congrArg (Walk.mk w.start)
      (by simp [Walk.append, Walk.snoc, List.take_append_of_le_length hn])
  · let k := z.steps.length - (n - (w.steps.length + 1))
    have hsub := hz.drop_copies_subset h.supported k
    convert meeting_flip_eq w (z.drop k) timeW timeZ a b f ▸
        hw.valid_flip_meeting (hz.drop h.supported k) h hM ha hb hai hcopy hne
          (hd.mono_right hsub) hwfresh fun hc => hzfresh (hsub hc) using 2
    refine congrArg (Walk.mk w.start) ?_
    dsimp only [Walk.take, Walk.append, Walk.snoc, Walk.reverse, Walk.drop]
    rw [List.take_append, List.take_of_length_le (by grind [List.length_append]),
      ← List.map_take, List.take_reverse, List.length_append, List.length_singleton]

end DAG

end Cslib.Logic.PL.CSP
