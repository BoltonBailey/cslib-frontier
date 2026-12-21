/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.Terminal
public import CslibFrontier.Algorithms.Lean.EdgeCSP.Forest.BlossomData
public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Subpath
public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths.Blossom
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths.Preparation
import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Visits

/-!
# Correctness of chronological forest events

Terminal events of Algorithm 1 of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6.
Paths and copied constraints are the actual parent reconstructions of the executable search.

## Main results

* `search_augment_correct`: a returned augmentation is an augmenting f-walk; its flip is
  valid and removes exactly two defects (Proposition 38, printed p. 18).
* `Meeting.Trace.variable_blossom_isFDAG`: the variable-LCA cycle's full graph certificate.

The constraint-LCA case and complete fresh-run blossom endpoint are proved in
`CslibFrontier/Algorithms/Lean/EdgeCSP/Forest/Blossom.lean`.
-/

public section

namespace Cslib.Logic.PL.CSP.Forest

open DAG

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]

namespace Log

omit [DecidableEq V] in
/-- A timestamp in a chronological log has only its single recorded incoming port. -/
theorem incoming_time_unique {es : Log F} {a b : Arc F} (ha : a ∈ es.arcs)
    (hb : b ∈ es.arcs) (hai : a.incoming = true) (hbi : b.incoming = true)
    (ht : a.time = b.time) : a = b := by
  induction es with
  | nil => simp [arcs] at ha
  | cons e es ih =>
    simp only [arcs, List.mem_cons, List.mem_append, List.mem_map] at ha hb
    rcases ha with rfl | ⟨_, _, rfl⟩ | ha <;> rcases hb with rfl | ⟨_, _, rfl⟩ | hb
    all_goals first
      | rfl | exact absurd hai Bool.false_ne_true | exact absurd hbi Bool.false_ne_true
      | exact ih ha hb | exact absurd ht (mem_arcs es ha).2.ne
      | exact absurd ht.symm (mem_arcs es hb).2.ne

/-- Appending fresh children leaves every older visited variable's ancestry unchanged. -/
theorem ancestry_cons_old {es : Log F} {e : Expansion F} {rs : List V} {v : V}
    (hf : ∀ o ∈ e.outputs, ¬ es.Visited rs o.var) (hv : es.Visited rs v) :
    Log.ancestry (e :: es) v = es.ancestry v := by
  simp [ancestry, (List.find?_eq_none (p := fun o => o.var == v)).mpr
    fun o ho he => hf o ho (beq_iff_eq.mp he ▸ hv)]

/-- Actual ancestry timestamps strictly increase, without any condition on variable names. -/
theorem ancestry_times_pairwise (es : Log F) (v : V) :
    ((es.ancestry v).times).Pairwise (· < ·) := by
  induction es generalizing v with
  | nil => exact .nil
  | cons e es ih =>
    simp only [ancestry]
    split
    · exact List.pairwise_append.mpr ⟨ih _, by simp, fun _ ha _ hb =>
        List.mem_singleton.mp hb ▸ ancestry_time_lt es _ ha⟩
    · exact ih v

end Log

namespace Grown

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool}
  {rs : List V} {es : Log F}

/-- Recorded ancestry timestamps agree with the executable incoming-port lookup. -/
theorem ancestry_times_eq_stamp (hg : Grown sem f rs es) (v : V) :
    (es.ancestry v).times = (es.ancestry v).walk.steps.map (fun s => es.stamp s.1) := by
  induction hg generalizing v with
  | nil => rfl
  | @cons es e hp _ hu _ _ _ _ ih =>
    have hmap (u : V) : (es.ancestry u).walk.steps.map (fun s => Log.stamp (e :: es) s.1) =
        (es.ancestry u).times :=
      (List.map_congr_left fun s hs => (hp.stamp_cons_of_mem_ancestry hu hs).1).trans (ih u).symm
    simp only [Log.ancestry]
    split
    · simp only [Walk.snoc, List.map_append, List.map_singleton, hmap]
      simp [Log.stamp]
    · exact (hmap v).symm

/-- Ancestral steps are chronological with respect to their actual incoming timestamps. -/
theorem ancestry_chronological (hg : Grown sem f rs es) (v : V) :
    ((es.ancestry v).walk.steps).Pairwise (fun s t => es.stamp s.1 < es.stamp t.1) := by
  simpa only [hg.ancestry_times_eq_stamp v, List.pairwise_map] using es.ancestry_times_pairwise v

/-- Ancestor nodes carry precisely the copied constraints certified by the incoming arcs. -/
theorem ancestry_nodes (hg : Grown sem f rs es) (v : V) :
    (es.ancestry v).nodes = .inl (es.ancestry v).walk.start ::
      (es.ancestry v).walk.steps.flatMap
        (fun s => [.inr (inArc es.stamp s).copy, .inl s.2.var]) := by
  rw [Ancestry.nodes, hg.ancestry_times_eq_stamp]
  congr 1
  induction (es.ancestry v).walk.steps <;> simp [inArc, Arc.copy, *]

/-- The path to a step's input is the exact ancestral prefix before that step. This uses
actual parent reconstruction, including across copies of the same original constraint. -/
theorem ancestry_step_prefix (hg : Grown sem f rs es) {v : V}
    {s : Occurrence F × Occurrence F} (hs : s ∈ (es.ancestry v).walk.steps) :
    (es.ancestry s.1.var).walk.start = (es.ancestry v).walk.start ∧
      ((es.ancestry s.1.var).walk.steps ++ [s]).IsPrefix (es.ancestry v).walk.steps := by
  induction hg generalizing v with
  | nil => simp [Log.ancestry] at hs
  | @cons es e hp hv _ hf _ _ _ ih =>
    have hold {u : V} (hs' : s ∈ (es.ancestry u).walk.steps) :
        Log.ancestry (e :: es) s.1.var = es.ancestry s.1.var :=
      Log.ancestry_cons_old hf
        (Log.Grown.used_visited hp (es.mem_arcs (hp.ancestry_arcs _ hs').1).1)
    cases hfind : e.outputs.find? (fun o => o.var == v) with
    | none =>
      simp only [Log.ancestry, hfind] at hs
      rw [hold hs]
      simpa only [Log.ancestry, hfind] using ih hs
    | some o =>
      simp only [Log.ancestry, hfind, Walk.snoc, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · rw [hold hs]
        simpa only [Log.ancestry, hfind, Walk.snoc] using
          ⟨(ih hs).1, (ih hs).2.trans (List.prefix_append _ _)⟩
      · rw [Log.ancestry_cons_old hf hv]
        simp [Log.ancestry, hfind, Walk.snoc]

/-- The full node prefix through any ancestral step is determined by its input's ancestry. -/
theorem ancestry_step_full_nodes_prefix (hg : Grown sem f rs es) {v : V}
    {s : Occurrence F × Occurrence F} (hs : s ∈ (es.ancestry v).walk.steps) :
    ((es.ancestry s.1.var).nodes ++
      ([.inr (inArc es.stamp s).copy, .inl s.2.var] : List (Node F))).IsPrefix
      (es.ancestry v).nodes := by
  obtain ⟨hstart, tail, htail⟩ := hg.ancestry_step_prefix hs
  refine ⟨tail.flatMap (fun t => [.inr (inArc es.stamp t).copy, .inl t.2.var]), ?_⟩
  simp [hg.ancestry_nodes, ← htail, ← hstart]

/-- Before any ancestral copied constraint, its input's entire root path is shared. -/
theorem ancestry_step_nodes_prefix (hg : Grown sem f rs es) {v : V}
    {s : Occurrence F × Occurrence F} (hs : s ∈ (es.ancestry v).walk.steps) :
    ((es.ancestry s.1.var).nodes ++ [(Sum.inr (inArc es.stamp s).copy : Node F)]).IsPrefix
      (es.ancestry v).nodes :=
  List.IsPrefix.trans ⟨[.inl s.2.var], by simp⟩ (hg.ancestry_step_full_nodes_prefix hs)

/-- A step remaining after dropping `k` steps cannot have a shorter root-side parent path. -/
theorem ancestry_step_prefix_length (hg : Grown sem f rs es) {v : V} {k : ℕ}
    {s : Occurrence F × Occurrence F} (hs : s ∈ (es.ancestry v).walk.steps.drop k) :
    k ≤ (es.ancestry s.1.var).walk.steps.length := by
  obtain ⟨_, tail, he⟩ := hg.ancestry_step_prefix (List.mem_of_mem_drop hs)
  have hn : ((es.ancestry s.1.var).walk.steps ++ s :: tail).Nodup := by
    rw [List.Nodup, ← List.singleton_append, ← List.append_assoc, he]
    exact (hg.ancestry_chronological v).imp fun {a b} h =>
      show a ≠ b from fun e => Nat.lt_irrefl _ (e ▸ h)
  by_contra hk
  rw [← he, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append] at hs
  exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (List.mem_of_mem_drop hs)

/-- Paths sharing a copied constraint share its whole root-side node prefix. -/
theorem ancestry_shared_copy_prefix (hg : Grown sem f rs es) {u v : V}
    {s t : Occurrence F × Occurrence F}
    (hs : s ∈ (es.ancestry u).walk.steps) (ht : t ∈ (es.ancestry v).walk.steps)
    (hc : (inArc es.stamp s).copy = (inArc es.stamp t).copy) :
    ((es.ancestry s.1.var).nodes ++ [(Sum.inr (inArc es.stamp s).copy : Node F)]).IsPrefix
      (es.ancestry u).nodes ∧
    ((es.ancestry s.1.var).nodes ++ [(Sum.inr (inArc es.stamp s).copy : Node F)]).IsPrefix
      (es.ancestry v).nodes := by
  have hinput : s.1 = t.1 := congrArg Arc.occurrence <|
    Log.incoming_time_unique (hg.ancestry_arcs u hs).1 (hg.ancestry_arcs v ht).1
      rfl rfl (congrArg Copy.time hc)
  exact ⟨hg.ancestry_step_nodes_prefix hs,
    by simpa only [hinput, hc] using hg.ancestry_step_nodes_prefix ht⟩

/-- An ancestral copied constraint belongs to just one rooted tree. Repeated original
constraints at different timestamps are not identified. -/
theorem ancestry_root_eq_of_copy (hg : Grown sem f rs es) {u v : V}
    {s t : Occurrence F × Occurrence F}
    (hs : s ∈ (es.ancestry u).walk.steps) (ht : t ∈ (es.ancestry v).walk.steps)
    (hc : (inArc es.stamp s).copy = (inArc es.stamp t).copy) :
    (es.ancestry u).walk.start = (es.ancestry v).walk.start := by
  have hvar : s.1.var = t.1.var := congrArg (fun a : Arc F => a.occurrence.var) <|
    Log.incoming_time_unique (hg.ancestry_arcs u hs).1 (hg.ancestry_arcs v ht).1
      rfl rfl (congrArg Copy.time hc)
  exact (hg.ancestry_step_prefix hs).1.symm.trans (hvar ▸ (hg.ancestry_step_prefix ht).1)

/-- Ancestries from different rooted trees have disjoint copied-constraint supports. -/
theorem ancestry_disjoint_copies (hg : Grown sem f rs es) {u v : V}
    (hu : es.Visited rs u) (hv : es.Visited rs v)
    (hne : (es.ancestry u).walk.start ≠ (es.ancestry v).walk.start) :
    Disjoint (pathDAG (es.ancestry u).walk es.stamp).copies
      (pathDAG (es.ancestry v).walk es.stamp).copies :=
  Finset.disjoint_left.mpr fun _ hc hd =>
    let ⟨_, hs, hsc⟩ := (hg.ancestry_directed hu).mem_copies.mp hc
    let ⟨_, ht, htc⟩ := (hg.ancestry_directed hv).mem_copies.mp hd
    hne (hg.ancestry_root_eq_of_copy hs ht (hsc.trans htc.symm))

/-- Every output variable of a reconstructed ancestry is consistent in the reference
labeling. Inconsistent variables are roots, never discovered children. -/
theorem ancestry_output_consistent (hg : Grown sem f (roots f) es) (v : V)
    {s : Occurrence F × Occurrence F} (hs : s ∈ (es.ancestry v).walk.steps) :
    ¬ Inconsistent f s.2.var := fun hi =>
  hg.outgoing_not_root (Log.mem_outgoing_of_arc (hg.ancestry_arcs v hs).2 rfl)
    ((mem_roots f _).mpr hi)

/-- A nonempty ancestry ends at a discovered, hence consistent, variable. -/
theorem ancestry_finish_consistent (hg : Grown sem f (roots f) es) {v : V}
    (hne : (es.ancestry v).walk.steps ≠ []) : ¬ Inconsistent f v := by
  have hh := hg.ancestry_output_consistent v (List.getLast_mem hne)
  rwa [← es.ancestry_finish v, Walk.finish, ← List.dropLast_append_getLast hne,
    Walk.finishFrom_append, Walk.finishFrom]

/-- All ancestral prefixes have the source's internal-consistency and validity properties,
including the empty path at an inconsistent root. -/
theorem ancestry_isFPrefix (hg : Grown sem f (roots f) es) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F) {v : V}
    (hv : es.Visited (roots f) v) : (es.ancestry v).walk.IsFPrefix sem f := by
  refine ⟨hg.ancestry_isWalk v, ?_, Walk.prefixValid_iff_forall_take.mpr fun n _ => ?_⟩
  · simpa only [List.append_nil] using Walk.InternallyConsistent.append_of_outputs (ts := [])
      (fun _ hs => hg.ancestry_output_consistent v hs) trivial
  · rw [Walk.flipSteps_eq_flipOn f ((es.ancestry v).walk.steps.take n)
      ((hg.ancestry_isWalk v).take n).2]
    exact hg.ancestry_valid_take hF hf hM hv n

end Grown

namespace Ancestry

omit [DecidableEq V] in
/-- Every reconstructed node list ends at a variable, including the length-zero ancestry. -/
theorem nodes_last_variable (p : Ancestry F) :
    ∃ v : V, p.nodes.getLast? = some (.inl v) := by
  rcases List.eq_nil_or_concat (p.walk.steps.zip p.times) with h | ⟨_, ⟨⟨_, b⟩, _⟩, h⟩
  · exact ⟨p.walk.start, by simp [nodes, h]⟩
  · refine ⟨b.var, ?_⟩
    simp only [nodes, h, List.concat_eq_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

omit [DecidableEq V] in
/-- A correctly stamped ancestry has one variable node and two nodes per step. -/
theorem nodes_length (p : Ancestry F) (hl : p.times.length = p.walk.steps.length) :
    p.nodes.length = 2 * p.walk.steps.length + 1 := by
  rw [nodes, List.length_cons,
    List.length_flatMap_of_forall_length_eq (k := 2) (fun ⟨⟨_, _⟩, _⟩ _ => rfl),
    List.length_zip, hl, Nat.min_self, Nat.mul_comm]

omit [DecidableEq V] in
/-- Even node indices are exactly the endpoints of the corresponding walk prefixes. -/
theorem nodes_getElem?_even (p : Ancestry F) (hl : p.times.length = p.walk.steps.length)
    (k : ℕ) (hk : k ≤ p.walk.steps.length) :
    p.nodes[2 * k]? = some (.inl (p.walk.take k).finish) := by
  rcases p with ⟨⟨v, ss⟩, ts⟩
  induction k generalizing v ss ts with
  | zero => rfl
  | succ k ih =>
    match ss, ts with
    | [], _ | _ :: _, [] => simp at hk hl
    | ⟨_, b⟩ :: ss, _ :: ts =>
      simpa [nodes, Walk.take, Walk.finish, Walk.finishFrom, Nat.mul_succ] using
        ih (v := b.var) (ss := ss) (ts := ts) (by simpa using hl) (by simpa using hk)

omit [DecidableEq V] in
/-- Odd node indices are exactly the timestamped constraints of the corresponding steps. -/
theorem nodes_getElem?_odd (p : Ancestry F) (hl : p.times.length = p.walk.steps.length)
    (k : ℕ) (hk : k < p.walk.steps.length) :
    p.nodes[2 * k + 1]? =
      some (.inr
        ⟨Function.uncurry (fun (input _ : Occurrence F) => input.constraint) p.walk.steps[k],
        p.times[k]'(by omega)⟩) := by
  rcases p with ⟨⟨v, ss⟩, ts⟩
  induction k generalizing v ss ts with
  | zero =>
    match ss, ts with
    | [], _ | _ :: _, [] => simp at hk hl
    | _ :: _, _ :: _ => rfl
  | succ k ih =>
    match ss, ts with
    | [], _ | _ :: _, [] => simp at hk hl
    | ⟨_, b⟩ :: ss, _ :: ts =>
      simpa [nodes, Nat.mul_succ, Nat.add_assoc] using
        ih (v := b.var) (ss := ss) (ts := ts) (by simpa using hl) (by simpa using hk)

end Ancestry

namespace Meeting

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool} {m : Meeting F}

/-- The executable common-node list is a prefix of both actual ancestral node lists. -/
theorem commonNodes_prefix (m : Meeting F) :
    m.commonNodes.IsPrefix m.left.nodes ∧ m.commonNodes.IsPrefix m.right.nodes := by
  unfold commonNodes
  generalize m.left.nodes = ls, m.right.nodes = rs
  induction ls generalizing rs with
  | nil => simp
  | cons a ls ih =>
    cases rs with
    | nil => simp
    | cons b rs => by_cases h : a = b <;> simp [h, ih]

/-- Every common node prefix is contained in the prefix selected by the extractor. -/
theorem commonNodes_maximal (m : Meeting F) (ps : List (Node F))
    (hl : ps.IsPrefix m.left.nodes) (hr : ps.IsPrefix m.right.nodes) :
    ps.length ≤ m.commonNodes.length := by
  unfold commonNodes
  generalize m.left.nodes = ls, m.right.nodes = rs at hl hr ⊢
  induction ps generalizing ls rs with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rcases hl with ⟨xs, rfl⟩
    rcases hr with ⟨ys, rfl⟩
    simpa using Nat.add_le_add_right (ih _ _ (List.prefix_append _ _) (List.prefix_append _ _)) 1

/-- A copied constraint shared by the two ancestries lies inside their computed common
prefix, with its complete root path. -/
theorem Trace.shared_copy_common_length (h : Trace sem f m)
    {s t : Occurrence F × Occurrence F}
    (hs : s ∈ m.left.walk.steps) (ht : t ∈ m.right.walk.steps)
    (hc : (inArc m.older.stamp s).copy = (inArc m.older.stamp t).copy) :
    2 * (m.older.ancestry s.1.var).walk.steps.length + 2 ≤ m.commonNodes.length := by
  obtain ⟨hl, hr⟩ := h.expansion.grown.ancestry_shared_copy_prefix hs ht hc
  have hlen := (m.older.ancestry s.1.var).nodes_length (m.older.ancestry_length _)
  simpa only [List.length_append, List.length_singleton, hlen, Nat.add_assoc] using
    m.commonNodes_maximal _ hl hr

/-- A common root always supplies at least one common node. -/
theorem commonNodes_ne_nil (m : Meeting F) (he : m.left.walk.start = m.right.walk.start) :
    m.commonNodes ≠ [] := by
  simp [commonNodes, Ancestry.nodes, he]

/-- Every index inside the common prefix names the same actual node on both paths. -/
theorem commonNodes_getElem? (m : Meeting F) {i : ℕ} (hi : i < m.commonNodes.length) :
    m.left.nodes[i]? = m.right.nodes[i]? := by
  obtain ⟨_, hx⟩ := m.commonNodes_prefix.1
  obtain ⟨_, hy⟩ := m.commonNodes_prefix.2
  rw [← hx, ← hy, List.getElem?_append_left hi, List.getElem?_append_left hi]

/-- Whole shared steps carry the same timestamp prefix on both ancestries. -/
theorem common_times_take (m : Meeting F) (k : ℕ) (hk : 2 * k + 1 ≤ m.commonNodes.length) :
    m.left.times.take k = m.right.times.take k := by
  have hl : m.left.times.length = m.left.walk.steps.length := m.older.ancestry_length _
  have hr : m.right.times.length = m.right.walk.steps.length := m.older.ancestry_length _
  have := m.commonNodes_prefix.1.length_le.trans_eq (m.left.nodes_length hl)
  have := m.commonNodes_prefix.2.length_le.trans_eq (m.right.nodes_length hr)
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  have hnodes := m.commonNodes_getElem? (i := 2 * i + 1) (by simp at hi; omega)
  rw [m.left.nodes_getElem?_odd hl i (by simp at hi; omega),
    m.right.nodes_getElem?_odd hr i (by simp at hi; omega)] at hnodes
  simpa only [List.getElem_take] using congrArg Copy.time (Sum.inr.inj (Option.some.inj hnodes))

/-- A shared root prefix predates every step on the remaining right arm. -/
theorem Trace.prefix_time_lt_right_drop (h : Trace sem f m) (k : ℕ)
    (hk : 2 * k + 1 ≤ m.commonNodes.length) {s t : Occurrence F × Occurrence F}
    (hs : s ∈ m.left.walk.steps.take k) (ht : t ∈ m.right.walk.steps.drop k) :
    m.older.stamp s.1 < m.older.stamp t.1 := by
  have hp : (m.right.times.take k ++ m.right.times.drop k).Pairwise (· < ·) := by
    simpa only [List.take_append_drop, Meeting.right] using m.older.ancestry_times_pairwise _
  refine (List.pairwise_append.mp hp).2.2 _ ?_ _ ?_
  · rw [← m.common_times_take k hk, Meeting.left, h.expansion.grown.ancestry_times_eq_stamp,
      ← List.map_take]
    exact List.mem_map_of_mem hs
  · rw [Meeting.right, h.expansion.grown.ancestry_times_eq_stamp, ← List.map_drop]
    exact List.mem_map_of_mem ht

private theorem commonNodes_length_pos (m : Meeting F) {a : Node F}
    (ha : m.ancestor? = some a) : 0 < m.commonNodes.length :=
  List.length_pos_iff.mpr fun h => by simp [ancestor?, h] at ha

/-- The selected ancestor occurs at the final shared index on each ancestral node list. -/
theorem ancestor_at_common_index (m : Meeting F) {a : Node F}
    (ha : m.ancestor? = some a) :
    m.left.nodes[m.commonNodes.length - 1]? = some a ∧
      m.right.nodes[m.commonNodes.length - 1]? = some a := by
  have hidx := Nat.sub_lt (m.commonNodes_length_pos ha) Nat.zero_lt_one
  have hside (ls : List (Node F)) : m.commonNodes.IsPrefix ls →
      ls[m.commonNodes.length - 1]? = some a := fun ⟨_, he⟩ =>
    he ▸ (List.getElem?_append_left hidx).trans (List.getLast?_eq_getElem?.symm.trans ha)
  exact ⟨hside _ m.commonNodes_prefix.1, hside _ m.commonNodes_prefix.2⟩

/-- The common-node computation finds an ancestor whenever the two roots agree. -/
theorem ancestor?_isSome (m : Meeting F) (he : m.left.walk.start = m.right.walk.start) :
    m.ancestor?.isSome :=
  Option.isSome_iff_ne_none.mpr fun ha =>
    m.commonNodes_ne_nil he (List.getLast?_eq_none_iff.mp ha)

/-- A copied-constraint ancestor occurs before a step on each path. The `Option` branches
in the raw extractor cannot fail on that case, even for timestamp zero. -/
theorem ancestor_constraint_index_lt (m : Meeting F) {c : Copy F}
    (hc : m.ancestor? = some (.inr c)) :
    (m.commonNodes.length - 1) / 2 < m.left.walk.steps.length ∧
      (m.commonNodes.length - 1) / 2 < m.right.walk.steps.length := by
  have := m.commonNodes_length_pos hc
  have hside (p : Ancestry F) (hl : p.times.length = p.walk.steps.length)
      (hp : m.commonNodes.IsPrefix p.nodes) :
      (m.commonNodes.length - 1) / 2 < p.walk.steps.length := by
    have := hp.length_le
    have := p.nodes_length hl
    by_contra hn
    obtain ⟨v, hv⟩ := p.nodes_last_variable
    cases hc.symm.trans (by simpa only [ancestor?, hp.eq_of_length_le (by omega)] using hv)
  exact ⟨hside _ (m.older.ancestry_length _) m.commonNodes_prefix.1,
    hside _ (m.older.ancestry_length _) m.commonNodes_prefix.2⟩

/-- A variable LCA is the last node of a whole-step common prefix. -/
theorem ancestor_variable_length (m : Meeting F) {v : V}
    (hv : m.ancestor? = some (.inl v)) :
    m.commonNodes.length = 2 * ((m.commonNodes.length - 1) / 2) + 1 := by
  have := m.commonNodes_length_pos hv
  have := m.commonNodes_prefix.1.length_le.trans_eq
    (m.left.nodes_length (m.older.ancestry_length _))
  by_cases hm : (m.commonNodes.length - 1) % 2 = 0
  · omega
  · have hh := (m.ancestor_at_common_index hv).1
    rw [show m.commonNodes.length - 1 = 2 * ((m.commonNodes.length - 1) / 2) + 1 by omega,
      m.left.nodes_getElem?_odd (m.older.ancestry_length _) _ (by omega)] at hh
    cases hh

/-- A variable ancestor is the actual endpoint of both shared walk prefixes. -/
theorem ancestor_variable_prefix (m : Meeting F) {v : V}
    (hv : m.ancestor? = some (.inl v)) :
    (m.left.walk.take ((m.commonNodes.length - 1) / 2)).finish = v ∧
      (m.right.walk.take ((m.commonNodes.length - 1) / 2)).finish = v := by
  have := m.commonNodes_length_pos hv
  have := m.ancestor_variable_length hv
  have hside (p : Ancestry F) (hl : p.times.length = p.walk.steps.length)
      (hp : m.commonNodes.IsPrefix p.nodes)
      (he : p.nodes[m.commonNodes.length - 1]? = some (.inl v)) :
      (p.walk.take ((m.commonNodes.length - 1) / 2)).finish = v := by
    have := hp.length_le.trans_eq (p.nodes_length hl)
    rw [show m.commonNodes.length - 1 = 2 * ((m.commonNodes.length - 1) / 2) by omega,
      p.nodes_getElem?_even hl _ (by omega)] at he
    exact Sum.inl.inj (Option.some.inj he)
  exact ⟨hside _ (m.older.ancestry_length _) m.commonNodes_prefix.1
      (m.ancestor_at_common_index hv).1,
    hside _ (m.older.ancestry_length _) m.commonNodes_prefix.2
      (m.ancestor_at_common_index hv).2⟩

/-- Past the last common copied node, the left ancestry shares no copied constraint
with the right ancestry. This is derived from exact parent prefixes, not assumed as an
event-correctness premise. -/
theorem Trace.left_drop_disjoint_right (h : Trace sem f m) (k : ℕ)
    (hk : m.commonNodes.length < 2 * k + 2) :
    Disjoint (pathDAG (m.left.walk.drop k) m.older.stamp).copies
      (pathDAG m.right.walk m.older.stamp).copies := by
  refine Finset.disjoint_left.mpr fun c hc hd => ?_
  obtain ⟨s, hs, hsc⟩ := ((h.expansion.grown.ancestry_directed h.expansion.visited).drop
    (m.older.toDAG_supported m.roots) k).mem_copies.mp hc
  obtain ⟨t, ht, htc⟩ := (h.expansion.grown.ancestry_directed h.old_visited).mem_copies.mp hd
  have := h.shared_copy_common_length (List.mem_of_mem_drop hs) ht (hsc.trans htc.symm)
  have := h.expansion.grown.ancestry_step_prefix_length hs
  omega

/-- For `k = (m.commonNodes.length - 1) / 2`, `Meeting.blossomData` returns `b` iff `m.ancestor?`
selects either a variable LCA (joining the two `k`-dropped ancestries) or a constraint LCA with
valid `k`-th steps `s` and `t` (joining the `(k + 1)`-dropped ancestries and closing through
`(t.2, s.2)`). -/
theorem blossomData_eq_some_iff (m : Meeting F) (b : BlossomData F) :
    m.blossomData = some b ↔
      let k := (m.commonNodes.length - 1) / 2
      (∃ v, m.ancestor? = some (.inl v) ∧
        b = ⟨.inl v, m.left.walk.take k,
          ((m.left.walk.drop k).snoc m.current.input m.output).append
            (m.right.walk.drop k).reverse,
          m.left.times.drop k ++ [m.older.length] ++ (m.right.times.drop k).reverse,
          (m.left.walk.drop k).steps.length + 1, none, none⟩) ∨
      (∃ c s t, m.ancestor? = some (.inr c) ∧
        m.left.walk.steps[k]? = some s ∧ m.right.walk.steps[k]? = some t ∧
        b = ⟨.inr c, m.left.walk.take (k + 1),
          (((m.left.walk.drop (k + 1)).snoc m.current.input m.output).append
            (m.right.walk.drop (k + 1)).reverse).snoc t.2 s.2,
          m.left.times.drop (k + 1) ++ [m.older.length] ++
            (m.right.times.drop (k + 1)).reverse ++ [c.time],
          (m.left.walk.drop (k + 1)).steps.length + 1, some s.2, some t.2⟩) := by
  match ha : m.ancestor? with
  | none => simp [blossomData, ha]
  | some (.inl v) =>
    obtain ⟨hl, hr⟩ := m.ancestor_variable_prefix ha
    simp [blossomData, ha, Walk.drop, hl, hr, eq_comm]
  | some (.inr c) =>
    simp only [blossomData, ha]
    match hs : m.left.walk.steps[(m.commonNodes.length - 1) / 2]?,
        ht : m.right.walk.steps[(m.commonNodes.length - 1) / 2]? with
    | some s, some t =>
      simp [Walk.drop, Walk.finish_take_succ_of_getElem? hs,
        Walk.finish_take_succ_of_getElem? ht, eq_comm]
    | none, _ | some _, none => simp

/-- At a same-root event the actual raw extractor returns cycle data; neither LCA case
is lost through an absent ancestor or an out-of-bounds child port. -/
theorem blossomData_isSome (m : Meeting F) (he : m.left.walk.start = m.right.walk.start) :
    m.blossomData.isSome := by
  obtain ⟨a, hc⟩ := Option.isSome_iff_exists.mp (m.ancestor?_isSome he)
  cases a with
  | inl _ => simp [blossomData, hc]
  | inr _ =>
    obtain ⟨hl, hr⟩ := m.ancestor_constraint_index_lt hc
    simp [blossomData, hc, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]

/-- The older forest survives terminal pruning as a supported subgraph. -/
theorem Trace.older_subgraph_pruned (h : Trace sem f m) :
    (m.older.toDAG m.roots).Subgraph m.prunedDAG := by
  refine ⟨fun v hv => List.mem_toFinset.mpr ?_, fun c hc => ?_,
    fun _ ha => by simp [h.pruned_arcs, List.mem_toFinset.mp ha]⟩
  · rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hv | hv
    · exact List.mem_append_left _ hv
    · obtain ⟨_, ho, rfl⟩ := List.mem_map.mp hv
      exact List.mem_append_right _
        (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ ho)))
  · obtain ⟨_, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact List.mem_toFinset.mpr
      (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))

/-- The actual left ancestral path remains directed after terminal pruning. -/
theorem Trace.left_directed (h : Trace sem f m) :
    DirectedPath m.prunedDAG m.left.walk m.older.stamp :=
  (h.expansion.grown.ancestry_directed h.expansion.visited).mono h.older_subgraph_pruned

/-- The actual right ancestral path remains directed after terminal pruning. -/
theorem Trace.right_directed (h : Trace sem f m) :
    DirectedPath m.prunedDAG m.right.walk m.older.stamp :=
  (h.expansion.grown.ancestry_directed h.old_visited).mono h.older_subgraph_pruned

/-- The new terminal copy is absent from every older ancestry, including timestamp zero. -/
theorem Trace.copy_fresh (h : Trace sem f m) {v : V}
    (hv : m.older.Visited m.roots v) :
    m.copy ∉ (pathDAG (m.older.ancestry v).walk m.older.stamp).copies := fun hm =>
  let ⟨_, hs, he⟩ := (h.expansion.grown.ancestry_directed hv).mem_copies.mp hm
  (m.older.mem_arcs (h.expansion.grown.ancestry_arcs v hs).1).2.ne (congrArg Copy.time he)

/-- Both ancestral paths and the terminal pair give valid flips at every prefix of the
actual returned augmentation walk. Reversed prefixes are justified by directed suffixes. -/
theorem Trace.augment_valid_take (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    (hne : m.left.walk.start ≠ m.right.walk.start) (n : ℕ) :
    ValidLabeling sem ((m.walk.take n).flip f) := by
  have hpair := (mem_partners sem f _ _).mp h.partner
  exact h.left_directed.valid_take_meeting h.right_directed (h.pruned_isFDAG hF hf) hM
    (a := ⟨m.current.input, m.older.length, true⟩) (b := ⟨m.output, m.older.length, true⟩)
    (by simp [h.pruned_arcs]) (by simp [h.pruned_arcs]) rfl (Copy.ext hpair.1 rfl)
    (fun he => hpair.2.1 (congrArg (fun a : Arc F => a.occurrence.var) he))
    (h.expansion.grown.ancestry_disjoint_copies h.expansion.visited h.old_visited hne)
    (h.copy_fresh h.expansion.visited) (h.copy_fresh h.old_visited) n

/-- The candidate from two different rooted trees is an actual incidence trail. -/
theorem Trace.augment_isWalk (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hne : m.left.walk.start ≠ m.right.walk.start) :
    m.walk.IsWalk := by
  have hpair := (mem_partners sem f _ _).mp h.partner
  exact h.left_directed.walk.join_meeting h.right_directed.walk
    (m.older.ancestry_finish _).symm (m.older.ancestry_finish _).symm hpair.1
    (fun he => hpair.2.1 (congrArg Occurrence.var he))
    (h.left_directed.disjoint_edges h.right_directed (h.pruned_isFDAG hF hf)
      (h.expansion.grown.ancestry_disjoint_copies h.expansion.visited h.old_visited hne))
    (fun hm => h.expansion.unused (m.older.ancestry_edges_subset _ hm))
    (fun hm => h.output_unused (m.older.ancestry_edges_subset _ hm))
    (fun hm => h.expansion.unused (m.older.ancestry_edges_subset _ hm))
    (fun hm => h.output_unused (m.older.ancestry_edges_subset _ hm))

/-- Source Proposition 38 at the walk level: the returned candidate is an augmenting
f-walk, including internal consistency and validity after every prefix. -/
theorem Trace.augment_isAugmenting (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    (hne : m.left.walk.start ≠ m.right.walk.start) : m.walk.IsAugmenting sem f := by
  have hg' : Grown sem f (Forest.roots f) m.older := h.roots_eq ▸ h.expansion.grown
  have hfinish : m.walk.finish = m.right.walk.start :=
    Walk.finish_join_meeting _ _ _ _ h.right_directed.walk.1 (m.older.ancestry_finish _).symm
  refine ⟨⟨⟨h.augment_isWalk hF hf hne, ?_, Walk.prefixValid_iff_forall_take.mpr fun n _ => ?_⟩,
      by change m.left.walk.start ≠ m.walk.finish; rwa [hfinish]⟩,
    (mem_roots f _).mp (h.roots_eq ▸ h.expansion.grown.ancestry_start_root h.expansion.visited),
    hfinish ▸ (mem_roots f _).mp (h.roots_eq ▸ h.expansion.grown.ancestry_start_root h.old_visited)⟩
  · rw [show m.walk.steps = m.left.walk.steps ++ (m.current.input, m.output) ::
        m.right.walk.reverse.steps by simp [Meeting.walk, Walk.append, Walk.snoc]]
    refine Walk.InternallyConsistent.append_of_outputs
      (fun _ hs => hg'.ancestry_output_consistent _ hs)
      ⟨?_, (hg'.ancestry_isFPrefix hF hf hM (h.roots_eq ▸ h.old_visited)).2.1.reverse
        h.right_directed.walk.1⟩
    by_cases hz : m.right.walk.steps = []
    · exact .inl (by simp [Walk.reverse, hz])
    · exact .inr (hg'.ancestry_finish_consistent hz)
  · rw [Walk.flipSteps_eq_flipOn f (m.walk.steps.take n) ((h.augment_isWalk hF hf hne).take n).2]
    exact h.augment_valid_take hF hf hM hne n

/-- Every preparatory root-path flip actually returned by the cycle extractor is valid.
This is the preparatory-labeling assertion of source Lemma 41; the remaining blossom
assertion additionally requires the closed cycle's complete f-DAG certificate. -/
theorem Trace.blossom_prepare_valid (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {b : BlossomData F} (hb : m.blossomData = some b) :
    ValidLabeling sem (b.prepare.flip f) := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
    exact h.expansion.grown.ancestry_valid_take hF hf hM h.expansion.visited _

/-- The cycle returned by either actual LCA branch is closed at its recorded base. -/
theorem Trace.blossom_cycle_closed (h : Trace sem f m) {b : BlossomData F}
    (hb : m.blossomData = some b) : b.cycle.finish = b.cycle.start := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨v, ha, rfl⟩ | ⟨_, s, t, _, hs, _, rfl⟩
  · obtain ⟨hl, hr⟩ := m.ancestor_variable_prefix ha
    exact (Walk.finish_join_meeting _ _ _ _ (h.right_directed.walk.drop _).1
      (by simp only [Walk.finish_drop, Meeting.right, Log.ancestry_finish])).trans
      (hr.trans hl.symm)
  · exact (Walk.finish_snoc _ _ _).trans (Walk.finish_take_succ_of_getElem? hs).symm

/-- In the variable-LCA branch, the cycle's actual timestamped graph is an f-DAG after
the returned preparatory flip. Both feasibility and no shortcuts are preserved. -/
theorem Trace.variable_blossom_isFDAG (h : Trace sem f m) (hF : EdgeInstance F)
    (hf : ValidLabeling sem f) (hM : EdgeInstance.EvenConstraints sem F)
    {base : V} (ha : m.ancestor? = some (.inl base)) {b : BlossomData F}
    (hb : m.blossomData = some b) :
    (blossomDAG b.cycle b.times b.pivot).IsFDAG sem (b.prepare.flip f) := by
  rcases (m.blossomData_eq_some_iff b).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, _, hc, _, _, _⟩
  · let k := (m.commonNodes.length - 1) / 2
    have hlen : m.commonNodes.length = 2 * k + 1 := m.ancestor_variable_length ha
    simp only [Meeting.left, Meeting.right, h.expansion.grown.ancestry_times_eq_stamp,
      ← List.map_drop]
    have ht := h.pruned_isFDAG hF hf
    refine (h.left_directed.take k).flip_later_subgraph ht hM
      ((h.expansion.grown.ancestry_chronological _).sublist (List.take_sublist k _))
      (blossomDAG_subgraph_meeting (h.left_directed.drop ht.supported k)
        (h.right_directed.drop ht.supported k) ht.supported
        (by simp [h.pruned_arcs]) (by simp [h.pruned_arcs]))
      (blossomDAG_supported _ _ _) fun c hc s hs => ?_
    have hctime := blossomDAG_copy_time_mem _ _ _ hc
    simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse] at hctime
    rcases hctime with (⟨t, ht', he⟩ | he) | ⟨t, ht', he⟩
    · exact he ▸ (h.expansion.grown.ancestry_chronological _).rel_of_mem_take_of_mem_drop hs ht'
    · exact he.symm ▸ (m.older.mem_arcs
        (h.expansion.grown.ancestry_arcs _ (List.mem_of_mem_take hs)).1).2
    · exact he ▸ h.prefix_time_lt_right_drop k (by omega) hs ht'
  · simp [ha] at hc

end Meeting

/-- Agreement of a terminal tag with the two reconstructed roots. -/
@[expose] def Result.Classified : Result F → Prop
  | .exhausted _ => True
  | .augment m => m.left.walk.start ≠ m.right.walk.start
  | .blossom m => m.left.walk.start = m.right.walk.start

/-- The executable event tag records exactly whether the two ancestries have the same root. -/
theorem run_event_roots (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (rs : List V) (es : Log F) (remaining : List (Occurrence F)) :
    (run sem f rs es remaining).Classified := by
  unfold run
  split
  · trivial
  · split
    · dsimp only
      split <;> assumption
    · exact run_event_roots sem f rs _ _
termination_by remaining.length
decreasing_by exact length_filter_erase_lt (List.mem_of_find?_eq_some ‹_›)

/-- Source Proposition 38 for a fresh executable run: an actual returned augmentation is
an augmenting f-walk and its flip is valid and removes exactly two defects. -/
theorem search_augment_correct (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) (hF : EdgeInstance F) (hf : ValidLabeling sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {m : Meeting F}
    (hr : search sem f = .augment m) :
    m.walk.IsAugmenting sem f ∧ ValidLabeling sem (m.walk.flip f) ∧
      (defects (m.walk.flip f)).card + 2 = (defects f).card := by
  have hs := search_trace sem f hF
  have he : Result.Classified (search sem f) := run_event_roots sem f (roots f) [] (incidenceList F)
  rw [hr] at hs he
  have ha := hs.augment_isAugmenting hF hf hM he
  exact ⟨ha, by simpa only [Walk.take, List.take_length] using
    hs.augment_valid_take hF hf hM he m.walk.steps.length, ha.card_defects_flip_add_two hF⟩

end Cslib.Logic.PL.CSP.Forest
