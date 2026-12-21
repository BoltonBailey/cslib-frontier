/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths
public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Operations

/-!
# Blossoms with their full timestamped DAG certificate

Definition 39 of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, printed p. 19.
The closed incidence trail has one inconsistent base and consistent internal variables.
Its timestamped graph consists of the forward initial arm and the reversed final arm,
meeting at the copied constraint of step `pivot`. That constraint has two incoming ports.
Every step retains a distinct copied constraint, including between the two arms. This makes
explicit the two-arm geometry used by Lemma 40 when it invokes Corollary 36: the graph union
alone can hide a shared four-port copy. Original constraints may recur at different times.
The graph must satisfy every condition of `DAG.IsFDAG`, including no shortcuts; validity
of the final or proper-prefix flip alone is not a blossom certificate.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V : Type*} {F : CSP Rel V}

namespace DAG

/-- A variable that already has a parent cannot branch toward two different copies in an
edge-instance DAG: its two original incidences are the parent port and one outgoing port. -/
theorem IsFDAG.incoming_eq_of_parent {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} (h : T.IsFDAG sem f)
    (hF : EdgeInstance F) {p a b : Arc F}
    (hp : p ∈ T.arcs) (ha : a ∈ T.arcs) (hb : b ∈ T.arcs)
    (hpo : p.incoming = false) (hai : a.incoming = true) (hbi : b.incoming = true)
    (hap : a.occurrence.var = p.occurrence.var) (hbp : b.occurrence.var = p.occurrence.var) :
    a = b := by
  have hport {c : Arc F} (hc : c ∈ T.arcs) (hci : c.incoming = true)
      (hcv : c.occurrence.var = p.occurrence.var) :=
    (hF.eq_or_eq_partner hcv).resolve_left
      (h.occurrence_ne_of_orientation_ne hc hp (by simp [hci, hpo]))
  exact h.unique a ha b hb ((hport ha hai hap).trans (hport hb hbi hbp).symm)

/-- The source's two arms of a cycle. The one-based pivot is the common terminal copied
constraint; before it, steps run forward, and after it, steps run backward. -/
@[expose] def blossomArcs :
    List (Occurrence F × Occurrence F) → List ℕ → ℕ → List (Arc F)
  | [], _, _ => []
  | _, [], _ => []
  | (a, b) :: ss, t :: ts, pivot =>
    ⟨a, t, decide (0 < pivot)⟩ :: ⟨b, t, decide (pivot ≤ 1)⟩ ::
      blossomArcs ss ts (pivot - 1)

/-- The full incidence DAG in Definition 39, retaining the cycle's base as a supported
variable. Timestamps are attached to steps, so repeated original constraints remain distinct. -/
@[expose] def blossomDAG [DecidableEq V] (w : Walk F) (times : List ℕ) (pivot : ℕ) : DAG F where
  vars := insert w.start ((blossomArcs w.steps times pivot).map fun a => a.occurrence.var).toFinset
  copies := ((blossomArcs w.steps times pivot).map Arc.copy).toFinset
  arcs := (blossomArcs w.steps times pivot).toFinset

/-- The cycle graph supports every generated incidence and its actual endpoints. -/
theorem blossomDAG_supported [DecidableEq V] (w : Walk F) (times : List ℕ) (pivot : ℕ) :
    (blossomDAG w times pivot).Supported := by
  simp only [Supported, blossomDAG, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  exact fun _ ha => ⟨.inr ⟨_, ha, rfl⟩, _, ha, rfl⟩

/-- Every generated arc uses one of the supplied step timestamps. -/
theorem blossomArcs_time_mem {ss : List (Occurrence F × Occurrence F)} {ts : List ℕ}
    {pivot : ℕ} {a : Arc F} (ha : a ∈ blossomArcs ss ts pivot) : a.time ∈ ts := by
  fun_induction blossomArcs ss ts pivot <;> grind

/-- Every copied constraint in the cycle graph retains its supplied timestamp. -/
theorem blossomDAG_copy_time_mem [DecidableEq V] (w : Walk F) (times : List ℕ) (pivot : ℕ)
    {c : Copy F} (hc : c ∈ (blossomDAG w times pivot).copies) : c.time ∈ times :=
  (List.mem_map.mp (List.mem_toFinset.mp hc)).elim fun _ ⟨ha, h⟩ => h ▸ blossomArcs_time_mem ha

/-- Once the pivot has been passed, appending a cycle step adds a backward-oriented pair. -/
theorem blossomArcs_append_after (ss : List (Occurrence F × Occurrence F)) (ts : List ℕ)
    (pivot : ℕ) (hl : ts.length = ss.length) (hp : pivot ≤ ss.length)
    (s : Occurrence F × Occurrence F) (t : ℕ) :
    blossomArcs (ss ++ [s]) (ts ++ [t]) pivot =
      blossomArcs ss ts pivot ++ [⟨s.1, t, false⟩, ⟨s.2, t, true⟩] := by
  fun_induction blossomArcs ss ts pivot with
  | case1 => simp [List.eq_nil_of_length_eq_zero hl, Nat.eq_zero_of_le_zero hp, blossomArcs]
  | case2 => grind
  | case3 _ _ _ _ _ _ ih => simp [blossomArcs, ih (by grind) (by grind)]

/-- A computed cycle graph is a subgraph whenever its base and all its actual arcs are
supported by the ambient graph. Copied-node support is inherited from those arcs. -/
theorem blossomDAG_subgraph_of_arcs [DecidableEq V] (w : Walk F) (times : List ℕ) (pivot : ℕ)
    {T : DAG F} (hbase : w.start ∈ T.vars) (hs : T.Supported)
    (ha : ∀ a ∈ blossomArcs w.steps times pivot, a ∈ T.arcs) :
    (blossomDAG w times pivot).Subgraph T := by
  simp only [Subgraph, blossomDAG, Finset.subset_iff, Finset.mem_insert, List.mem_toFinset,
    List.mem_map]
  exact ⟨fun _ hv => hv.elim (· ▸ hbase) fun ⟨a, ham, h⟩ => h ▸ (hs a (ha a ham)).1,
    fun _ ⟨a, ham, h⟩ => h ▸ (hs a (ha a ham)).2, fun a ham => ha a ham⟩

/-- Every cycle arc comes from one of its two directed arms or the terminal incoming pair. -/
theorem blossomArcs_meeting_mem (timeW timeZ : Occurrence F → ℕ)
    (ss zs : List (Occurrence F × Occurrence F)) (a b : Occurrence F) (t : ℕ) {e : Arc F}
    (he : e ∈ blossomArcs (ss ++ (a, b) :: (zs.reverse.map Prod.swap))
      ((ss.map fun s => timeW s.1) ++ t :: (zs.map fun s => timeZ s.1).reverse)
      (ss.length + 1)) :
    (∃ s ∈ ss, e = inArc timeW s ∨ e = outArc timeW s) ∨
      e = ⟨a, t, true⟩ ∨ e = ⟨b, t, true⟩ ∨
      ∃ s ∈ zs, e = inArc timeZ s ∨ e = outArc timeZ s := by
  induction ss with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.length_nil, Nat.zero_add, blossomArcs,
      Nat.sub_self, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · refine .inr (.inr (.inr (Exists.imp (fun _ => And.imp_left List.mem_reverse.mp) ?_)))
      rw [← List.map_reverse] at he
      generalize zs.reverse = rs at he ⊢
      induction rs with
      | nil => cases he
      | cons s rs ih =>
        rcases s with ⟨o, p⟩
        simp only [List.map_cons, Prod.swap_prod_mk, blossomArcs, Nat.zero_sub, List.mem_cons] at he
        rcases he with rfl | rfl | he
        exacts [⟨_, List.mem_cons_self, .inr rfl⟩, ⟨_, List.mem_cons_self, .inl rfl⟩,
          (ih he).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩]
  | cons s ss ih =>
    rcases s with ⟨o, p⟩
    simp only [List.cons_append, List.map_cons, List.length_cons, blossomArcs,
      Nat.add_sub_cancel, List.mem_cons] at he
    rcases he with rfl | rfl | he
    exacts [.inl ⟨_, List.mem_cons_self, .inl rfl⟩, .inl ⟨_, List.mem_cons_self, .inr rfl⟩,
      (ih he).imp_left fun ⟨s, hs, h⟩ => ⟨s, List.mem_cons_of_mem _ hs, h⟩]

/-- Two directed arms and their incoming meeting ports embed the computed cycle graph in
the ambient DAG. The closed-trail and consistency requirements of a blossom are separate. -/
theorem blossomDAG_subgraph_meeting [DecidableEq V] {T : DAG F} {w z : Walk F}
    {timeW timeZ : Occurrence F → ℕ} {a b : Occurrence F} {t : ℕ}
    (hw : DirectedPath T w timeW) (hz : DirectedPath T z timeZ) (hs : T.Supported)
    (ha : (⟨a, t, true⟩ : Arc F) ∈ T.arcs) (hb : (⟨b, t, true⟩ : Arc F) ∈ T.arcs) :
    (blossomDAG ((w.snoc a b).append z.reverse)
      (w.steps.map (fun s => timeW s.1) ++ [t] ++ (z.steps.map fun s => timeZ s.1).reverse)
      (w.steps.length + 1)).Subgraph T := by
  refine blossomDAG_subgraph_of_arcs _ _ _ hw.start_mem hs fun e he => ?_
  simp only [Walk.append, Walk.snoc, Walk.reverse, List.append_assoc, List.singleton_append] at he
  rcases blossomArcs_meeting_mem timeW timeZ w.steps z.steps a b t he with
    ⟨s, hs, rfl | rfl⟩ | rfl | rfl | ⟨s, hs, rfl | rfl⟩
  exacts [hw.incoming s hs, hw.outgoing s hs, ha, hb, hz.incoming s hs, hz.outgoing s hs]

end DAG

namespace Walk

/-- Original constraint positions paired with the supplied timestamps, one per cycle step.
The two incidences of the meeting step refer to the same copy and are counted only once. -/
@[expose] def copies (w : Walk F) (times : List ℕ) : List (DAG.Copy F) :=
  (w.steps.zip times).map fun ((input, _), time) => ⟨input.constraint, time⟩

/-- Every cycle step has a timestamp and uses its own copied constraint node. Repeated
original constraints are allowed at different times. This excludes a four-port shared copy
hidden by taking the union of the two arms in `DAG.blossomDAG`. -/
@[expose] def DistinctCopies (w : Walk F) (times : List ℕ) : Prop :=
  times.length = w.steps.length ∧ (w.copies times).Nodup

/-- Distinct timestamps give distinct copied steps, independently of original constraint
repetitions. Length equality prevents the zip from discarding steps. -/
theorem distinctCopies_of_nodup_times (w : Walk F) {times : List ℕ}
    (hl : times.length = w.steps.length) (hn : times.Nodup) : w.DistinctCopies times := by
  refine ⟨hl, List.Nodup.of_map (f := DAG.Copy.time) ?_⟩
  simp only [copies, List.map_map]
  change ((w.steps.zip times).map Prod.snd).Nodup
  rwa [List.map_snd_zip (Nat.le_of_eq hl)]

/-- An f-blossom following source Definition 39, retaining distinct copied steps.
Witnesses specify the copied constraints and terminal meeting, rather than assuming
an event-correctness oracle. -/
@[expose] def IsBlossom (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (w : Walk F) : Prop :=
  w.IsWalk ∧ w.finish = w.start ∧ w.steps ≠ [] ∧ Inconsistent f w.start ∧
    InternallyConsistent f w.steps ∧
    ∃ (times : List ℕ) (pivot : ℕ), w.DistinctCopies times ∧
      0 < pivot ∧ pivot ≤ w.steps.length ∧
      letI : DecidableEq V := Classical.decEq V
      (DAG.blossomDAG w times pivot).IsFDAG sem f

end Walk

end Cslib.Logic.PL.CSP
