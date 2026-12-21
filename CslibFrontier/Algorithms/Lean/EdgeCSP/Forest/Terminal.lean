/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Ancestry

/-!
# Partial scans and terminal forest graphs

Lemma 34 of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, printed pp. 15–16,
including a scan before saturation and the graph obtained by pruning every outgoing arc
of the terminal copy. Certificates below are derived from the executable scan and run.
They impose no even-delta-matroid assumption: incidence uniqueness, the old scans' saturation,
and validity of the reference labeling suffice.

## Main results

* `scan_isFDAG`: any partial feasible-partner scan preserves all six f-DAG conditions.
* `search_terminal_isFDAG`: both the actual partial forest and its terminal pruned graph
  are f-DAGs, including the isolated children retained in the variable support.
-/

public section

namespace Cslib.Logic.PL.CSP.Forest

open DAG

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]

namespace Log

/-- With unique discovery variables, every outgoing port identifies its actual parent.
The original constraint position, rather than the timestamp, is tested in step 4b. -/
theorem sameParent_of_mem_outgoing {es : Log F} (hn : es.children.Nodup)
    {o : Occurrence F} (ho : o ∈ es.outgoing) : es.SameParent o.var o.constraint := by
  induction es with
  | nil => simp [outgoing] at ho
  | cons e es ih =>
    obtain ⟨hn₁, hn₂, hdisj⟩ := List.nodup_append.mp hn
    cases hfind : e.outputs.find? (fun p => p.var == o.var)
    · simpa [SameParent, parent?, hfind] using ih hn₂ (by grind [List.find?_eq_none, outgoing])
    · grind [SameParent, parent?, List.mem_of_find?_eq_some hfind,
        List.inj_on_of_nodup_map hn₁, children_eq_map_outgoing, outgoing]


end Log

namespace Grown

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool}
  {rs : List V} {es : Log F}

/-- A fresh port cannot be a feasible partner of an older incoming port. Saturation of the
older scan, including step-4b skips, is the essential reason. -/
theorem not_partner_of_unused (hg : Grown sem f rs es) (hF : EdgeInstance F)
    {a : Arc F} (ha : a ∈ es.arcs) (hi : a.incoming = true)
    {b : Occurrence F} (hu : b ∉ es.used) (hc : a.occurrence.constraint = b.constraint) :
    ¬ ValidLabeling sem (pairFlip f a.occurrence b) := fun hv =>
  if he : a.occurrence.var = b.var then hu (hF.eq_of_constraint_eq he hc ▸ (es.mem_arcs ha).1)
  else (hg.saturated ha hi ((mem_partners sem f _ _).mpr ⟨hc, he, hv⟩)).elim fun _ h =>
    hu (h.2.1 ▸ (es.mem_arcs h.1).1)

end Grown

/-- Local facts about the current expansion before its scan is complete. In contrast to
`Grown`, no saturation condition on the current copy is asserted. -/
structure Partial (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (rs : List V) (es : Log F) (e : Expansion F) : Prop where
  /-- Older scans really completed. -/
  grown : Grown sem f rs es
  /-- Step 2 chose a visited variable. -/
  visited : es.Visited rs e.input.var
  /-- Step 2 chose an unused incidence. -/
  unused : e.input ∉ es.used
  /-- Every inserted child is a new variable. -/
  fresh : ∀ o ∈ e.outputs, ¬ es.Visited rs o.var
  /-- No child was inserted twice. -/
  distinct : (e.outputs.map Occurrence.var).Nodup
  /-- Every inserted child passed the actual partner test. -/
  feasible : ∀ o ∈ e.outputs, o ∈ partners sem f e.input

namespace Partial

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool}
  {rs : List V} {es : Log F} {e : Expansion F}

/-- The new ports of a partial expansion are all unused in the older log. -/
theorem port_unused (h : Partial sem f rs es e) {o : Occurrence F}
    (ho : o = e.input ∨ o ∈ e.outputs) : o ∉ es.used :=
  ho.elim (fun he => he ▸ h.unused) (Log.Grown.output_not_used h.grown h.fresh)

omit [DecidableEq V] in
private theorem arc_cases {a : Arc F} (ha : a ∈ Log.arcs (e :: es)) :
    a ∈ es.arcs ∨ a = ⟨e.input, es.length, true⟩ ∨
      ∃ o ∈ e.outputs, a = ⟨o, es.length, false⟩ := by
  simpa only [Log.arcs, List.mem_cons, List.mem_append, List.mem_map, eq_comm,
    or_comm, or_left_comm, or_assoc] using ha

private theorem new_copy (h : Partial sem f rs es e) {a : Arc F}
    (ha : a = ⟨e.input, es.length, true⟩ ∨
      ∃ o ∈ e.outputs, a = ⟨o, es.length, false⟩) :
    a.copy = ⟨e.input.constraint, es.length⟩ :=
  ha.elim (· ▸ rfl) fun ⟨o, ho, he⟩ =>
    he ▸ Copy.ext ((mem_partners sem f _ _).mp (h.feasible o ho)).1.symm rfl

/-- Partial scans preserve uniqueness of used positional incidences. -/
theorem used_nodup (h : Partial sem f rs es e) : (Log.used (e :: es)).Nodup :=
  List.nodup_cons.mpr ⟨fun ho => (List.mem_append.mp ho).elim (fun ho => h.fresh _ ho h.visited)
    h.unused, List.nodup_append.mpr ⟨h.distinct.of_map _, h.grown.used_nodup,
      fun _ ho _ hp he => h.port_unused (.inr ho) (he.symm ▸ hp)⟩⟩

/-- Partial scans preserve unique discovery variables. -/
theorem children_nodup (h : Partial sem f rs es e) :
    (Log.children (e :: es)).Nodup :=
  List.nodup_append.mpr ⟨h.distinct, h.grown.children_nodup, fun _ hv _ hw he =>
    (List.mem_map.mp hv).elim fun o ⟨ho, hvo⟩ => h.fresh o ho (.inr (hvo ▸ he.symm ▸ hw))⟩

private theorem isFDAG_extend {T : DAG F} (hp : Partial sem f rs es e) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hsup : T.Supported)
    (hcop : T.copies = (Log.toDAG rs (e :: es)).copies) {New : Arc F → Prop}
    (harcs : ∀ a ∈ T.arcs, a ∈ es.arcs ∨ New a)
    (hcopy : ∀ {a}, New a → a.copy = ⟨e.input.constraint, es.length⟩)
    (hunused : ∀ {a}, New a → a.occurrence ∉ es.used)
    (huniq : ∀ {a b}, New a → New b → a.occurrence = b.occurrence → a = b)
    (hind : ∀ {a b}, New a → New b → a.incoming = false → b.incoming = false →
      a.occurrence.var = b.occurrence.var → a = b)
    (hfeas : ∀ {a b}, New a → New b → a.incoming = true →
      ValidLabeling sem (pairFlip f a.occurrence b.occurrence))
    (hvis : ∀ {a}, New a → if a.incoming then es.Visited rs a.occurrence.var
      else a.occurrence.var ∈ e.outputs.map Occurrence.var) :
    T.IsFDAG sem f := by
  have htime {a} (ha : New a) : a.time = es.length := congrArg Copy.time (hcopy ha)
  have hbirth {v} (hv : es.Visited rs v) : Log.birth (e :: es) v = es.birth v := by
    grind [Log.birth, hp.fresh]
  have hfresh {a} (ha : New a) (hi : a.incoming = false) : ¬ es.Visited rs a.occurrence.var := by
    grind [hvis ha, hp.fresh]
  refine ⟨hf, hsup, fun a ha b hb he => ?_, fun a ha b hb hai hbi he => ?_, ⟨fun c hc d hd ht => ?_,
    ⟨Sum.elim (Log.birth (e :: es)) (fun c => 2 * c.time + 1), ?_⟩⟩,
    fun a ha b hb hai hc => ?_, fun a ha b hb hai hc ht => ?_⟩
  · rcases harcs a ha with ha | ha <;> rcases harcs b hb with hb | hb <;>
      grind [hp.grown.unique, es.mem_arcs]
  · rcases harcs a ha with ha | ha <;> rcases harcs b hb with hb | hb <;>
      grind [hp.grown.indegree, Log.Grown.used_visited hp.grown, es.mem_arcs]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcop ▸ hc))
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcop ▸ hd))
    rcases arc_cases ha with ha | ha <;> rcases arc_cases hb with hb | hb <;>
      grind [hp.grown.copy_unique, hp.new_copy, es.mem_arcs, Arc.copy]
  · rintro _ _ (⟨a, ha, rfl, rfl⟩ | ⟨_, -, _, -, ht, rfl, rfl⟩) <;> try grind
    rcases harcs a ha with ha | ha
    · cases hi : a.incoming <;> grind [Arc.source, Arc.target, Arc.copy,
        hbirth (Log.Grown.used_visited hp.grown (es.mem_arcs ha).1), hp.grown.rank_arc ha]
    · cases hi : a.incoming <;> grind [Arc.source, Arc.target, Arc.copy, Log.birth,
        htime ha, hvis ha, es.birth_le a.occurrence.var]
  · rcases harcs a ha with ha | ha <;> rcases harcs b hb with hb | hb <;>
      grind [hp.grown.feasible hf, es.mem_arcs, Arc.copy]
  · rcases harcs a ha with ha | ha <;> rcases harcs b hb with hb | hb <;>
      grind [hp.grown.noShortcut hF, hp.grown.not_partner_of_unused hF, es.mem_arcs]

/-- Every partial scan satisfies all six f-DAG conditions. The current copy need not yet
be saturated, and the local relations need not be even delta-matroids. -/
theorem isFDAG (h : Partial sem f rs es e) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) : (Log.toDAG rs (e :: es)).IsFDAG sem f :=
  isFDAG_extend h hF hf (Log.toDAG_supported _ _) rfl
    (fun _ ha => arc_cases (List.mem_toFinset.mp ha)) h.new_copy
    (by grind [h.unused, Log.Grown.output_not_used h.grown h.fresh]) (by grind [h.fresh, h.visited])
    (by grind [List.inj_on_of_nodup_map h.distinct])
    (by grind [pairFlip_self, fun o ho => ((mem_partners sem f _ _).mp (h.feasible o ho)).2.2])
    (by grind [h.visited])

end Partial

/-- Lemma 34 during an actual scan, including every scanned prefix of the candidate list.
The scan may have continued or stopped at its first meeting. -/
theorem scan_isFDAG {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool}
    (hF : EdgeInstance F) (hf : ValidLabeling sem f) {rs : List V} {es : Log F}
    (hg : Grown sem f rs es) {input : Occurrence F}
    (hv : es.Visited rs input.var) (hu : input ∉ es.used)
    (bs : List (Occurrence F)) (hb : bs ⊆ partners sem f input) :
    (Log.toDAG rs (⟨input, (scan rs es input [] bs).outputs⟩ :: es)).IsFDAG sem f := by
  obtain ⟨hfr, hn, hs⟩ := scan_outputs rs es input bs [] (by simp) (by simp)
  exact Partial.isFDAG ⟨hg, hv, hu, hfr, hn, fun o ho => hb (hs ho)⟩ hF hf

/-- Exact stopping conditions at the first meeting of an actual scan. -/
theorem scan_meeting_spec (rs : List V) (es : Log F) (input : Occurrence F)
    (bs os : List (Occurrence F)) {out : List (Occurrence F)} {b : Occurrence F}
    (hs : scan rs es input os bs = .meeting out b) :
    b ∈ bs ∧ Log.Visited rs (⟨input, out⟩ :: es) b.var ∧
      ¬ Log.SameParent (⟨input, out⟩ :: es) b.var input.constraint :=
  match bs with
  | [] => by cases hs
  | c :: bs => by
    simp only [scan] at hs
    split_ifs at hs with hv hp <;> try exact (scan_meeting_spec _ _ _ bs _ hs).imp_left (.tail c)
    grind

namespace Meeting

/-- Local execution evidence for a terminal record. No graph invariant or event-correctness
conclusion is a field; these facts follow from the actual partner scan. -/
structure Trace (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (m : Meeting F) : Prop where
  /-- The initial nodes are exactly the inconsistent roots. -/
  roots_eq : m.roots = Forest.roots f
  /-- Local insertion and frontier conditions of the partial expansion. -/
  expansion : Partial sem f m.roots m.older m.current
  /-- The meeting port passed the feasible-pair test. -/
  partner : m.output ∈ partners sem f m.current.input
  /-- The meeting variable is visited at scan termination. -/
  visited : Log.Visited m.roots (m.current :: m.older) m.output.var
  /-- Source step 4b did not apply. -/
  not_parent : ¬ Log.SameParent (m.current :: m.older) m.output.var m.current.input.constraint

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool} {m : Meeting F}

/-- A terminal partner cannot be a child just inserted at the current copy: its predecessor
would have this original constraint position, triggering source step 4b. -/
theorem Trace.old_visited (h : Trace sem f m) : m.older.Visited m.roots m.output.var :=
  h.visited.imp_right fun hv => (List.mem_append.mp hv).resolve_left fun hv =>
    (List.mem_map.mp hv).elim fun o ⟨ho, he⟩ => h.not_parent (by
      simpa only [he, ← ((mem_partners sem f _ _).mp (h.expansion.feasible o ho)).1] using
        Log.sameParent_of_mem_outgoing h.expansion.children_nodup (List.mem_append_left _ ho))

/-- The second incoming port is fresh even if its variable was visited long ago. Old outgoing
ports trigger step 4b; old incoming ports contradict saturation and current-input freshness. -/
theorem Trace.output_unused (h : Trace sem f m) : m.output ∉ m.older.used := fun hu => by
  obtain ⟨a, ha, he⟩ := (Log.exists_arc_iff _ _).mpr hu
  obtain ⟨hc1, hne, hv⟩ := (mem_partners sem f _ _).mp h.partner
  cases hi : a.incoming
  · exact h.not_parent (hc1.symm ▸ Log.sameParent_of_mem_outgoing h.expansion.children_nodup
      (List.mem_append_right _ (he ▸ Log.mem_outgoing_of_arc ha hi)))
  · grind [h.expansion.grown.saturated ha hi ((mem_partners sem f _ _).mpr ⟨he ▸ hc1.symm,
      he ▸ hne.symm, he ▸ pairFlip_comm f _ _ ▸ hv⟩), m.older.mem_arcs, h.expansion.unused]

/-- After pruning, exactly the two incoming arcs remain at the terminal copy. All older
arcs survive, and the supported variables include the pruned, now isolated children. -/
theorem Trace.pruned_arcs (h : Trace sem f m) :
    m.prunedDAG.arcs = insert ⟨m.output, m.older.length, true⟩
      (insert ⟨m.current.input, m.older.length, true⟩ m.older.arcs.toFinset) := by
  ext a
  simp only [Meeting.prunedDAG, Meeting.toDAG, Log.toDAG, Log.arcs, Finset.mem_insert,
    Finset.mem_filter, List.mem_toFinset]
  have := m.older.mem_arcs (a := a)
  grind [fun o ho => ((mem_partners sem f _ _).mp (h.expansion.feasible o ho)).1,
    Arc.copy, Meeting.copy]

/-- The terminal graph of Lemma 34's moreover clause is an f-DAG. This proves the
claim for the executable pruning operation, including its retained isolated child support. -/
theorem Trace.pruned_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) : m.prunedDAG.IsFDAG sem f := by
  have hp := (mem_partners sem f _ _).mp h.partner
  have hsup := Log.toDAG_supported m.roots (m.current :: m.older)
  refine Partial.isFDAG_extend h.expansion hF hf (fun a ha => ?_) rfl
    (New := fun a => a = ⟨m.output, m.older.length, true⟩ ∨
      a = ⟨m.current.input, m.older.length, true⟩)
    (by grind [h.pruned_arcs, List.mem_toFinset]) (by grind [Arc.copy])
    (by grind [h.output_unused, h.expansion.unused]) (by grind) (by grind)
    (by grind [pairFlip_self, pairFlip_comm]) (by grind [h.old_visited, h.expansion.visited])
  rcases Finset.mem_insert.mp (h.pruned_arcs ▸ ha) with rfl | ha
  · exact ⟨Log.Visited.mem_vars (h.old_visited.imp_right (List.mem_append_right _)),
      by simpa [Meeting.prunedDAG, Meeting.toDAG, Arc.copy, ← hp.1] using
        (hsup _ (List.mem_toFinset.mpr (.head _))).2⟩
  · exact hsup a (by grind [List.mem_toFinset, Log.toDAG, Log.arcs])

end Meeting

/-- A property of every terminal event, vacuous for exhaustion. -/
@[expose] def Result.Events (P : Meeting F → Prop) : Result F → Prop
  | .exhausted _ => True
  | .augment m => P m
  | .blossom m => P m

/-- Execution derives terminal scan evidence, independently of graph and event correctness. -/
theorem run_trace (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (hF : EdgeInstance F) (es : Log F) (remaining : List (Occurrence F))
    (hg : Grown sem f (roots f) es) (hu : ∀ o ∈ remaining, o ∉ es.used) :
    (run sem f (roots f) es remaining).Events (Meeting.Trace sem f) := by
  unfold run
  split <;> try trivial
  next input hi =>
    have hv : es.Visited (roots f) input.var := by simpa using List.find?_some hi
    have hui := hu input (List.mem_of_find?_eq_some hi)
    split
    · next os o hs =>
      have h₁ := hs ▸ scan_outputs (roots f) es input (partners sem f input) [] (by simp) (by simp)
      have h₂ := scan_meeting_spec (roots f) es input _ [] hs
      dsimp only
      split <;> exact ⟨rfl, ⟨hg, hv, hui, h₁.1, h₁.2.1, h₁.2.2⟩, h₂.1, h₂.2.1, h₂.2.2⟩
    · exact run_trace sem f hF _ _ (hg.of_scan hF hv hui ‹_›)
        fun _ ho => of_decide_eq_true (List.mem_filter.mp ho).2
termination_by remaining.length
decreasing_by exact length_filter_erase_lt (List.mem_of_find?_eq_some ‹_›)

/-- Every terminal event in a fresh run has evidence obtained from its real scans. -/
theorem search_trace (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (hF : EdgeInstance F) : (search sem f).Events (Meeting.Trace sem f) :=
  run_trace sem f hF _ _ .nil (by simp [Log.used])

/-- Lemma 34 for both terminal graphs actually returned by a fresh search. No event or
forest-correctness premise and no even-delta-matroid hypothesis is required. -/
theorem search_terminal_isFDAG (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) (hF : EdgeInstance F) (hf : ValidLabeling sem f) :
    (search sem f).Events (fun m => m.toDAG.IsFDAG sem f ∧ m.prunedDAG.IsFDAG sem f) := by
  have hs := search_trace sem f hF
  cases hr : search sem f <;> simp only [hr, Result.Events] at hs ⊢ <;>
    exact ⟨hs.expansion.isFDAG hF hf, hs.pruned_isFDAG hF hf⟩

end Cslib.Logic.PL.CSP.Forest
