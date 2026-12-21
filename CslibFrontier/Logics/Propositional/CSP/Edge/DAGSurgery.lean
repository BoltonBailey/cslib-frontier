/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.DAG
import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Operations
import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Operations

/-!
# Surgery on timestamped edge-CSP DAGs

This formalizes Lemmas 35 and 37, Corollary 36's graph argument, and Lemma 43 of
[KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, printed pp. 16–20. The four-coordinate
exchange consequences are applied to actual positional tuples to prove preservation of both
local feasibility and the full no-shortcut invariant. Common local parity may be odd.

`delete_earliest_pair` has the source's exact leaf and degree hypotheses and identifies the
removed arcs. `removeRootCopy` and `removeCopy` prove stronger deletion variants that retain
isolated supported nodes as appropriate. `reroot_earliest` retains every unselected outgoing
child and proves the changed topological order, moving the selected variable before all others.

`valid_flip_of_pairedCopies` proves a stronger form of Corollary 36 by induction on constraint
copies: every copy has precisely two incident arcs, at least one incoming. The path-to-`Walk`
bridges are in `DAGPaths`. Nothing excludes revisits of an original constraint at different times.

`flip_walk_of_no_prefix_extension` is Lemma 43 with actual `Walk.take`/`snoc` hypotheses.
Its proof is an alternative to the paper's temporary earlier timestamp: direct exchange gives
`external_pair`, which is iterated over all variable-ended prefixes. Thus no assumption that a
smaller natural timestamp exists is needed, including when a current timestamp is zero.

The local surgery arguments in fact hold for arbitrary occurrence-indexed CSP lists; an
`EdgeInstance` identifies this positional extension with the source's no-repeat edge model.
No surgery conclusion, path validity, comparison labeling, forest construction or solver is
included among the six invariant assumptions. Algorithm 1 and its Lemma 34 are separate work.

## Main results

* `IsFDAG.delete_earliest_pair`: Lemma 35, including exact removal of the two displayed arcs.
* `IsFDAG.reroot_earliest`: Lemma 37, retaining other children.
* `IsFDAG.valid_flip_of_pairedCopies`: the graph form of Corollary 36.
* `IsFDAG.flip_walk_of_no_prefix_extension`: Lemma 43 on actual positional walks.
-/

public section

namespace Cslib.Logic.PL.CSP.DAG

open BitString Finset

variable {Rel V : Type*} {F : CSP Rel V}

/-- Cancelling pairs are symmetric, including equal occurrences. -/
theorem pairFlip_comm (f : OccurrenceLabeling F Bool) (a b : Occurrence F) :
    pairFlip f a b = pairFlip f b a :=
  flipOn_comm {b} {a} f

/-- Two pair moves sharing their middle occurrence cancel that occurrence. -/
theorem pairFlip_cancel (f : OccurrenceLabeling F Bool) (a b c : Occurrence F) :
    pairFlip (pairFlip f a b) b c = pairFlip f a c := by
  simp only [pairFlip, flipOn_flipOn]

/-- Feasibility of a two-port move is exactly local feasibility at its positional constraint. -/
theorem validLabeling_pairFlip_iff {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} (hf : ValidLabeling sem f)
    (i : Fin F.length) (a b : Fin F[i].scope.length) (hab : a ≠ b) :
    ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, b⟩) ↔
      sem F[i].rel (List.ofFn (flipOn {a, b} (fun j => f ⟨i, j⟩))) = true := by
  rw [pairFlip_eq f (by grind)]
  refine ⟨fun hv => ?_, EdgeInstance.validLabeling_flipOn_pair hf i a b⟩
  have h := hv i
  rwa [localTuple, show (fun j => flipOn {⟨i, a⟩, ⟨i, b⟩} f ⟨i, j⟩) =
    flipOn {a, b} (fun j => f ⟨i, j⟩) from funext fun j => by simp [flipOn_apply]] at h

private theorem four_eq (f : OccurrenceLabeling F Bool) (i : Fin F.length)
    {a b c d : Fin F[i].scope.length}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    flipOn {c, d} (fun j => pairFlip f ⟨i, a⟩ ⟨i, b⟩ ⟨i, j⟩) =
      flipOn {a, b, c, d} (fun j => f ⟨i, j⟩) := by
  funext j
  simp only [pairFlip, flipOn_apply, mem_insert, mem_singleton, Occurrence.mk.injEq, true_and,
    heq_eq_eq]
  grind

/-- The substantive property-(5) transfer in KKR Lemmas 35 and 37.
The two forbidden old-incoming cross-pairs force the four-coordinate move. -/
theorem valid_pairFlip_pairFlip_of_no_cross {sem : Rel → List Bool → Bool}
    (hM : EdgeInstance.EvenConstraints sem F) {f : OccurrenceLabeling F Bool}
    (hf : ValidLabeling sem f) (i : Fin F.length) {a b c d : Fin F[i].scope.length}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habf : ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, b⟩))
    (hcdf : ValidLabeling sem (pairFlip f ⟨i, c⟩ ⟨i, d⟩))
    (hacf : ¬ ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, c⟩))
    (hadf : ¬ ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, d⟩)) :
    ValidLabeling sem (pairFlip (pairFlip f ⟨i, a⟩ ⟨i, b⟩) ⟨i, c⟩ ⟨i, d⟩) := by
  have := (hM i).mem_flipOn_four_of_not_mem_cross (x := fun j => f ⟨i, j⟩) hab hac had hbc hbd hcd
  have := four_eq f i hab hac had hbc hbd
  grind [validLabeling_pairFlip_iff]

/-- The substantive no-shortcut transfer in KKR Lemmas 35 and 37.
Exchange toward the feasible base would produce one of three forbidden pairs. -/
theorem not_valid_pairFlip_pairFlip_of_no_cross {sem : Rel → List Bool → Bool}
    (hM : EdgeInstance.EvenConstraints sem F) {f : OccurrenceLabeling F Bool}
    (hf : ValidLabeling sem f) (i : Fin F.length) {a b c d : Fin F[i].scope.length}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habf : ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, b⟩))
    (hcdf : ¬ ValidLabeling sem (pairFlip f ⟨i, c⟩ ⟨i, d⟩))
    (hacf : ¬ ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, c⟩))
    (hadf : ¬ ValidLabeling sem (pairFlip f ⟨i, a⟩ ⟨i, d⟩)) :
    ¬ ValidLabeling sem (pairFlip (pairFlip f ⟨i, a⟩ ⟨i, b⟩) ⟨i, c⟩ ⟨i, d⟩) := fun h => by
  have := (hM i).mem_pair_or_mem_cross_of_mem_flipOn_four hab hac had hbc hbd hcd (hf i)
    (four_eq f i hab hac had hbc hbd ▸ (validLabeling_pairFlip_iff habf i c d hcd).mp h)
  grind [validLabeling_pairFlip_iff]

private theorem valid_pairFlip_pairFlip_iff {sem : Rel → List Bool → Bool}
    (hM : EdgeInstance.EvenConstraints sem F) {f : OccurrenceLabeling F Bool}
    (hf : ValidLabeling sem f) {a b c d : Occurrence F}
    (hiab : a.constraint = b.constraint) (hicd : c.constraint = d.constraint)
    (hab : a ≠ b) (hv : ValidLabeling sem (pairFlip f a b))
    (hdis : a.constraint = c.constraint → c ≠ d →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        ¬ ValidLabeling sem (pairFlip f a c) ∧ ¬ ValidLabeling sem (pairFlip f a d)) :
    ValidLabeling sem (pairFlip (pairFlip f a b) c d) ↔
      ValidLabeling sem (pairFlip f c d) := by
  obtain rfl | hcd := eq_or_ne c d
  · simp [hv, hf]
  by_cases hc : a.constraint = c.constraint
  · obtain ⟨hac, had, hbc, hbd, hacf, hadf⟩ := hdis hc hcd
    rcases a, b, c, d with ⟨⟨i, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, d⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ : _ = _ ∧ _ = _ ∧ _ = _ := ⟨hiab, hc, hicd⟩
    exact ⟨fun h => by_contra fun hcdf => not_valid_pairFlip_pairFlip_of_no_cross hM hf i
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hv hcdf hacf hadf h,
      fun hcdf => valid_pairFlip_pairFlip_of_no_cross hM hf i
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hv hcdf hacf hadf⟩
  · rcases c, d with ⟨⟨i, c⟩, ⟨_, d⟩⟩
    cases hicd
    rw [validLabeling_pairFlip_iff hv i c d (by grind),
      validLabeling_pairFlip_iff hf i c d (by grind)]
    simp only [show ∀ j : Fin F[i].scope.length, pairFlip f a b ⟨i, j⟩ = f ⟨i, j⟩ from
      fun j => by simp [pairFlip, flipOn_apply, show (⟨i, j⟩ : Occurrence F) ≠ a from by grind,
        show (⟨i, j⟩ : Occurrence F) ≠ b from by grind]]

variable {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool} {T : DAG F}

/-- Different timestamps cannot reuse an original incidence. -/
theorem IsFDAG.occurrence_ne_of_time_ne (h : T.IsFDAG sem f) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (ht : a.time ≠ b.time) :
    a.occurrence ≠ b.occurrence :=
  fun he => ht (congrArg Arc.time (h.unique a ha b hb he))

/-- Opposite orientations cannot reuse an original incidence. -/
theorem IsFDAG.occurrence_ne_of_orientation_ne (h : T.IsFDAG sem f) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (ht : a.incoming ≠ b.incoming) :
    a.occurrence ≠ b.occurrence :=
  fun he => ht (congrArg Arc.incoming (h.unique a ha b hb he))

private theorem IsFDAG.valid_pairFlip_after_earlier_iff (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b x y : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hx : x ∈ T.arcs) (hy : y ∈ T.arcs)
    (hai : a.incoming = true) (hne : a.occurrence ≠ b.occurrence) (hab : a.copy = b.copy)
    (hxy : x.occurrence.constraint = y.occurrence.constraint)
    (ht : a.time < x.time) (htxy : x.time ≤ y.time) :
    ValidLabeling sem (pairFlip (pairFlip f a.occurrence b.occurrence)
      x.occurrence y.occurrence) ↔
      ValidLabeling sem (pairFlip f x.occurrence y.occurrence) :=
  valid_pairFlip_pairFlip_iff hM h.valid (congrArg Copy.constraint hab) hxy hne
    (h.feasible a ha b hb hai hab) fun hc _ => by
      have : a.time = b.time := congrArg Copy.time hab
      refine ⟨?_, ?_, ?_, ?_, h.noShortcut a ha x hx hai hc ht,
        h.noShortcut a ha y hy hai (hc.trans hxy) (by omega)⟩ <;>
        exact h.occurrence_ne_of_time_ne ‹_› ‹_› (by omega)

/-- Local feasibility at a later copy survives the earliest two-port move.
All original-constraint revisits are retained; the four-coordinate exchange handles them. -/
theorem IsFDAG.feasible_after_earlier (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b x y : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hx : x ∈ T.arcs) (hy : y ∈ T.arcs)
    (hai : a.incoming = true) (hne : a.occurrence ≠ b.occurrence) (hab : a.copy = b.copy)
    (hxi : x.incoming = true) (hxy : x.copy = y.copy) (ht : a.time < x.time) :
    ValidLabeling sem (pairFlip (pairFlip f a.occurrence b.occurrence)
      x.occurrence y.occurrence) :=
  (h.valid_pairFlip_after_earlier_iff hM ha hb hx hy hai hne hab (congrArg Copy.constraint hxy)
    ht (congrArg Copy.time hxy).le).mpr (h.feasible x hx y hy hxi hxy)

/-- The no-shortcut prohibition between later copies survives the earliest two-port move. -/
theorem IsFDAG.noShortcut_after_earlier (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b x y : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hx : x ∈ T.arcs) (hy : y ∈ T.arcs)
    (hai : a.incoming = true) (hne : a.occurrence ≠ b.occurrence) (hab : a.copy = b.copy)
    (hxi : x.incoming = true) (hxy : x.occurrence.constraint = y.occurrence.constraint)
    (ht : a.time < x.time) (hxytime : x.time < y.time) :
    ¬ ValidLabeling sem (pairFlip (pairFlip f a.occurrence b.occurrence)
      x.occurrence y.occurrence) :=
  mt (h.valid_pairFlip_after_earlier_iff hM ha hb hx hy hai hne hab hxy ht hxytime.le).mp
    (h.noShortcut x hx y hy hxi hxy hxytime)

/-- A supported copy has minimum timestamp, including among isolated constraint copies. -/
@[expose] def Earliest (T : DAG F) (c : Copy F) : Prop :=
  c ∈ T.copies ∧ ∀ d ∈ T.copies, c.time ≤ d.time

/-- A different copy is strictly later than a minimum copy: timestamps are globally unique. -/
theorem IsFDAG.time_lt_of_earliest (h : T.IsFDAG sem f) {c : Copy F}
    (hc : T.Earliest c) {a : Arc F} (ha : a ∈ T.arcs) (hne : a.copy ≠ c) :
    c.time < a.time :=
  (hc.2 a.copy (h.supported a ha).2).lt_of_ne fun he =>
    hne (h.ordered.1 a.copy (h.supported a ha).2 c hc.1 he.symm)

section Surgery

variable [DecidableEq V]

/-- Reverse one indexed incidence without changing its original port or timestamp. -/
@[expose] def Arc.reverse (a : Arc F) : Arc F :=
  ⟨a.occurrence, a.time, !a.incoming⟩

/-- Delete the old root arc and reverse one selected child arc, retaining all other children. -/
@[expose] def reroot (T : DAG F) (a b : Arc F) : DAG F where
  vars := T.vars.erase a.occurrence.var
  copies := T.copies
  arcs := insert b.reverse (T.arcs.filter fun e => e ≠ a ∧ e ≠ b)

/-- The new root arc is distinguished from the unchanged, retained old arcs. -/
theorem mem_reroot_arcs {a b e : Arc F} :
    e ∈ (T.reroot a b).arcs ↔ e = b.reverse ∨ e ∈ T.arcs ∧ e ≠ a ∧ e ≠ b := by
  simp only [reroot, mem_insert, mem_filter]

/-- Delete a variable root and a constraint copy, retaining all other supported nodes. -/
@[expose] def removeRootCopy (T : DAG F) (u : V) (c : Copy F) : DAG F :=
  T.restrict (T.vars.erase u) (T.copies.erase c)

private theorem IsFDAG.restrict_erase_copy (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) (V' : Finset V) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hai : a.incoming = true)
    (hne : a.occurrence ≠ b.occurrence) (hab : a.copy = b.copy) (he : T.Earliest a.copy) :
    (T.restrict V' (T.copies.erase a.copy)).IsFDAG sem (pairFlip f a.occurrence b.occurrence) :=
  let hs := h.restrict V' (T.copies.erase a.copy)
  have ht {x} (hx : x ∈ (T.restrict V' (T.copies.erase a.copy)).arcs) :=
    h.time_lt_of_earliest he (mem_filter.mp hx).1 (mem_erase.mp (mem_filter.mp hx).2.2).1
  ⟨h.feasible a ha b hb hai hab, hs.supported, hs.unique, hs.indegree, hs.ordered,
    fun _ hx _ hy hxi hxy => h.feasible_after_earlier hM ha hb (mem_filter.mp hx).1
      (mem_filter.mp hy).1 hai hne hab hxi hxy (ht hx),
    fun _ hx _ hy hxi hxy hlt => h.noShortcut_after_earlier hM ha hb (mem_filter.mp hx).1
      (mem_filter.mp hy).1 hai hne hab hxi hxy (ht hx) hlt⟩

/-- Earliest-copy deletion preserves the full f-DAG invariant after its two-port move.
This stronger form deletes every incident arc at the selected root and copy; the degree
hypotheses in Lemma 35 identify these with precisely its two displayed arcs. -/
theorem IsFDAG.removeRootCopy (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs)
    (hai : a.incoming = true) (hbo : b.incoming = false) (hab : a.copy = b.copy)
    (he : T.Earliest a.copy) :
    (T.removeRootCopy a.occurrence.var a.copy).IsFDAG sem
      (pairFlip f a.occurrence b.occurrence) :=
  h.restrict_erase_copy hM _ ha hb hai
    (h.occurrence_ne_of_orientation_ne ha hb (by simp [hai, hbo])) hab he

/-- Lemma 35, KKR v6, printed pp. 16–17: flip `u C v`, remove `u,C^s` and exactly
the two displayed arcs. Both local feasibility and no shortcuts are proved by even exchange. -/
theorem IsFDAG.delete_earliest_pair (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs)
    (hai : a.incoming = true) (hbo : b.incoming = false) (hab : a.copy = b.copy)
    (he : T.Earliest a.copy)
    (hleaf : ∀ e ∈ T.arcs, e.occurrence.var = a.occurrence.var → e = a)
    (hdegree : ∀ e ∈ T.arcs, e.copy = a.copy → e = a ∨ e = b) :
    ValidLabeling sem (pairFlip f a.occurrence b.occurrence) ∧
      (T.removeRootCopy a.occurrence.var a.copy).IsFDAG sem
        (pairFlip f a.occurrence b.occurrence) ∧
      (T.removeRootCopy a.occurrence.var a.copy).arcs = (T.arcs.erase a).erase b := by
  refine ⟨h.feasible a ha b hb hai hab, h.removeRootCopy hM ha hb hai hbo hab he, ext fun e => ?_⟩
  simp only [DAG.removeRootCopy, DAG.restrict, mem_filter, mem_erase]
  grind [Supported, h.supported]

/-- Lemma 37, KKR v6, printed pp. 18–19: an earliest copy with a single incoming root
arc can be rerooted at any outgoing child. Other outgoing children are retained. -/
theorem IsFDAG.reroot_earliest (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs)
    (hai : a.incoming = true) (hbo : b.incoming = false) (hab : a.copy = b.copy)
    (he : T.Earliest a.copy)
    (hleaf : ∀ e ∈ T.arcs, e.occurrence.var = a.occurrence.var → e = a)
    (hin : ∀ e ∈ T.arcs, e.incoming = true → e.copy = a.copy → e = a) :
    (T.reroot a b).IsFDAG sem (pairFlip f a.occurrence b.occurrence) := by
  have hv := h.feasible a ha b hb hai hab
  have hne := h.occurrence_ne_of_orientation_ne ha hb (by simp [hai, hbo])
  have hbt : a.time = b.time := congrArg Copy.time hab
  have hlt {x} (hxt : x ∈ T.arcs) (hxa : x ≠ a) (hxi : x.incoming = true) :=
    h.time_lt_of_earliest he hxt fun hc => hxa (hin x hxt hxi hc)
  refine ⟨hv,
    fun e hem => by grind [reroot, mem_reroot_arcs, Arc.reverse, Arc.copy, Supported, h.supported],
    fun x hx y hy hxy => by grind [mem_reroot_arcs, Arc.reverse, h.unique],
    fun x hx y hy hxo hyo hxy => by grind [mem_reroot_arcs, Arc.reverse, h.indegree],
    ?_, fun x hx y hy hxi hxy => by
      rcases mem_reroot_arcs.mp hx with rfl | ⟨hxt, hxa, _⟩ <;>
        rcases mem_reroot_arcs.mp hy with rfl | ⟨hyt, _, _⟩
      exacts [by simpa only [pairFlip_self] using hv,
        by simpa only [Arc.reverse, pairFlip_cancel] using
          h.feasible a ha y hyt hai (hab.trans hxy),
        absurd (hin x hxt hxi (hxy.trans hab.symm)) hxa,
        h.feasible_after_earlier hM ha hb hxt hyt hai hne hab hxi hxy (hlt hxt hxa hxi)],
    fun x hx y hy hxi hxy htime => by
      rcases mem_reroot_arcs.mp hx with rfl | ⟨hxt, hxa, _⟩ <;>
        rcases mem_reroot_arcs.mp hy with rfl | ⟨hyt, _, _⟩
      exacts [(Nat.lt_irrefl _ htime).elim,
        by simpa only [Arc.reverse, pairFlip_cancel] using
          h.noShortcut a ha y hyt hai ((congrArg Copy.constraint hab).trans hxy) (hbt.symm ▸ htime),
        absurd (lt_trans (hlt hxt hxa hxi) htime) (hbt ▸ lt_irrefl _),
        h.noShortcut_after_earlier hM ha hb hxt hyt hai hne hab hxi hxy (hlt hxt hxa hxi) htime]⟩
  obtain ⟨rank, hr⟩ := h.ordered.2
  refine ⟨h.ordered.1, Sum.elim (fun v => if v = b.occurrence.var then 0 else rank (.inl v) + 1)
    (fun c => rank (.inr c) + 1), ?_⟩
  rintro _ _ (⟨e, hem, rfl, rfl⟩ | ⟨c, hc, d, hd, hcd, rfl, rfl⟩)
  · rcases mem_reroot_arcs.mp hem with rfl | ⟨het, _, heb⟩
    · simp [Arc.source, Arc.target, Arc.reverse, hbo]
    · have := hr e.source e.target (.inl ⟨e, het, rfl, rfl⟩)
      have := @h.indegree e het b hb
      cases hei : e.incoming <;> grind [Arc.source, Arc.target]
  · exact Nat.add_lt_add_right (hr _ _ (.inr ⟨c, hc, d, hd, hcd, rfl, rfl⟩)) 1

/-- Delete a constraint copy, retaining its variable endpoints as isolated nodes if necessary. -/
@[expose] def removeCopy (T : DAG F) (c : Copy F) : DAG F :=
  T.restrict T.vars (T.copies.erase c)

/-- The earliest-copy exchange argument also applies to two incoming ports.
This covers the terminal meeting copy in Corollary 36(1). -/
theorem IsFDAG.removeCopy (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hai : a.incoming = true)
    (hne : a.occurrence ≠ b.occurrence) (hab : a.copy = b.copy)
    (he : T.Earliest a.copy) :
    (T.removeCopy a.copy).IsFDAG sem (pairFlip f a.occurrence b.occurrence) :=
  h.restrict_erase_copy hM _ ha hb hai hne hab he

/-- Each supported constraint copy has precisely two incident arcs, at least one incoming.
This purely graph-theoretic condition includes directed paths and two paths meeting at a copy.
It places no restriction on revisits of an original constraint at different timestamps. -/
@[expose] def PairedCopies (T : DAG F) : Prop :=
  ∀ c ∈ T.copies, ∃ a ∈ T.arcs, ∃ b ∈ T.arcs,
    a.incoming = true ∧ a.copy = c ∧ b.copy = c ∧ a ≠ b ∧
      ∀ e ∈ T.arcs, e.copy = c → e = a ∨ e = b

/-- Removing one copy preserves the two-arc condition at every remaining copy. -/
theorem PairedCopies.removeCopy (hp : T.PairedCopies) (hs : T.Supported) (c : Copy F) :
    (T.removeCopy c).PairedCopies := fun d hd => by
  obtain ⟨hdt, hderase⟩ := mem_inter.mp hd
  obtain ⟨a, ha, b, hb, hai, hac, hbc, hab, hpair⟩ := hp d hdt
  refine ⟨a, ?_, b, ?_, hai, hac, hbc, hab, fun e hem hed => hpair e (mem_filter.mp hem).1 hed⟩ <;>
    grind [DAG.removeCopy, DAG.restrict, Supported]

/-- Flip every used original incidence of a DAG, independently of isolated node support. -/
@[expose] def flip (T : DAG F) (f : OccurrenceLabeling F Bool) : OccurrenceLabeling F Bool :=
  flipOn (T.arcs.image Arc.occurrence) f

/-- Removing a two-arc constraint copy factors the full DAG flip into its first pair move
and the remaining incidence flip. Original incidences are not counted twice. -/
theorem IsFDAG.flip_removeCopy (h : T.IsFDAG sem f) {a b : Arc F}
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hab : a.copy = b.copy)
    (hne : a.occurrence ≠ b.occurrence)
    (hp : ∀ e ∈ T.arcs, e.copy = a.copy → e = a ∨ e = b) :
    (T.removeCopy a.copy).flip (pairFlip f a.occurrence b.occurrence) = T.flip f := by
  funext o
  have hmem : o ∈ (T.removeCopy a.copy).arcs.image Arc.occurrence ↔
      o ∈ T.arcs.image Arc.occurrence ∧ o ≠ a.occurrence ∧ o ≠ b.occurrence := by
    simp only [DAG.removeCopy, DAG.restrict, mem_image, mem_filter, mem_erase]
    refine ⟨?_, fun ⟨⟨e, het, he⟩, hea, heb⟩ =>
      ⟨e, ⟨het, (h.supported e het).1, by grind, (h.supported e het).2⟩, he⟩⟩
    rintro ⟨e, ⟨het, _, hc, _⟩, rfl⟩
    exact ⟨⟨e, het, rfl⟩, by grind [h.unique], by grind [h.unique]⟩
  have := mem_image_of_mem Arc.occurrence ha
  have := mem_image_of_mem Arc.occurrence hb
  simp only [flip, pairFlip, flipOn_apply, mem_singleton, hmem]
  grind

omit [DecidableEq V] in
/-- Corollary 36 in a stronger graph form: if every copy has two incident arcs with at least
one incoming, flipping the entire f-DAG is valid. Directed variable-to-variable paths and
two otherwise-disjoint directed paths meeting at a constraint copy are special cases.
The induction removes copies, and therefore permits repeated original constraints. -/
theorem IsFDAG.valid_flip_of_pairedCopies (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) (hp : T.PairedCopies) :
    ValidLabeling sem (T.flip f) := by
  classical
  induction T using (_root_.measure fun T : DAG F => T.copies.card).wf.induction
      generalizing f with
  | h T ih =>
    by_cases ht : T.copies.Nonempty
    · obtain ⟨c, hc, hmin⟩ := T.copies.exists_min_image Copy.time ht
      obtain ⟨a, ha, b, hb, hai, hac, hbc, hab, hpair⟩ := hp c hc
      have hcopies : a.copy = b.copy := hac.trans hbc.symm
      have hne : a.occurrence ≠ b.occurrence := fun hh => hab (h.unique a ha b hb hh)
      have hsmall : (T.removeCopy a.copy).copies.card < T.copies.card := by
        simpa [DAG.removeCopy, DAG.restrict, inter_eq_right.mpr (erase_subset _ _)] using
          card_erase_lt_of_mem (hac ▸ hc)
      simpa only [h.flip_removeCopy ha hb hcopies hne
          fun e hem hec => hpair e hem (hec.trans hac)] using
        ih (T.removeCopy a.copy) hsmall (h.removeCopy hM ha hb hai hne hcopies (hac ▸ ⟨hc, hmin⟩))
          (hp.removeCopy h.supported a.copy)
    · simpa only [flip, eq_empty_iff_forall_notMem.mpr fun a ham =>
        ht ⟨a.copy, (h.supported a ham).2⟩, image_empty, flipOn_empty] using h.valid

end Surgery

/-- A feasible external step preserves the same DAG when its first port cannot exchange with
any used port. This is the direct local-exchange argument for Lemma 43: unlike the source's
proof, it needs no new minimum timestamp, and therefore also handles existing timestamp zero. -/
theorem IsFDAG.external_pair (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {a b : Occurrence F}
    (hab : a.constraint = b.constraint) (hne : a ≠ b) (hv : ValidLabeling sem (pairFlip f a b))
    (hdis : ∀ e ∈ T.arcs, a ≠ e.occurrence ∧ b ≠ e.occurrence)
    (hcross : ∀ e ∈ T.arcs, a.constraint = e.occurrence.constraint →
      ¬ ValidLabeling sem (pairFlip f a e.occurrence)) :
    T.IsFDAG sem (pairFlip f a b) := by
  have hiff {x y : Arc F} (hx : x ∈ T.arcs) (hy : y ∈ T.arcs)
      (hxy : x.occurrence.constraint = y.occurrence.constraint) :=
    valid_pairFlip_pairFlip_iff hM h.valid hab hxy hne hv fun hc _ =>
      ⟨(hdis x hx).1, (hdis y hy).1, (hdis x hx).2, (hdis y hy).2,
        hcross x hx hc, hcross y hy (hc.trans hxy)⟩
  exact ⟨hv, h.supported, h.unique, h.indegree, h.ordered,
    fun x hx y hy hxi hxy => (hiff hx hy (congrArg Copy.constraint hxy)).mpr
      (h.feasible x hx y hy hxi hxy),
    fun x hx y hy hxi hxy ht => mt (hiff hx hy hxy).mp (h.noShortcut x hx y hy hxi hxy ht)⟩

section ExternalWalk

/-- Lemma 43, KKR v6, printed p. 20, with explicit occurrence-level avoidance and
`Walk.take`/`Walk.snoc` extension conditions. Every used DAG arc is tested regardless of
orientation. Direct four-coordinate exchange replaces the source proof's temporary earlier
copy, so timestamp zero needs neither a nonexistent smaller natural nor a reindexing premise. -/
theorem IsFDAG.flip_walk_of_no_prefix_extension (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) {w : Walk F} (hw : w.IsFWalk sem f)
    (hstart : w.start ∉ T.vars)
    (hvars : ∀ o ∈ w.edges, o.var ∉ T.vars)
    (hno : ∀ n < w.steps.length, ∀ e ∈ T.arcs, ∀ o : Occurrence F,
      o.var = (w.take n).finish → o.constraint = e.occurrence.constraint →
        ¬ ((w.take n).snoc o e.occurrence).IsFWalk sem f) :
    T.IsFDAG sem (w.flip f) := by
  classical
  suffices ∀ n ≤ w.steps.length, T.IsFDAG sem ((w.take n).flip f) by
    simpa only [Walk.take, List.take_length] using this w.steps.length le_rfl
  intro n hn
  induction n with
  | zero => simpa [Walk.take, Walk.flip, Walk.edges, Walk.edgesOf] using h
  | succ n ih =>
    have hlt : n < w.steps.length := Nat.lt_of_succ_le hn
    rcases hstep : w.steps[n] with ⟨o, p⟩
    have hs : (w.take (n + 1)).steps = (w.take n).steps ++ [(o, p)] :=
      hstep ▸ List.take_succ_eq_append_getElem hlt
    obtain ⟨_, ho, hc, _⟩ :=
      (Walk.linked_append_iff w.start (w.take n).steps [(o, p)]).mp (hs ▸ (hw.1.1.take (n + 1)).1)
    have hnd : ((w.take n).edges ++ [o, p]).Nodup := by
      simpa [Walk.edges, hs, Walk.edgesOf] using (hw.1.1.take (n + 1)).2
    rw [List.nodup_append] at hnd
    have hnotT {q} (hq : q ∈ [o, p]) {e} (he : e ∈ T.arcs) : q ≠ e.occurrence := fun hh =>
      hvars q (List.mem_flatMap.mpr ⟨(o, p), hstep ▸ List.getElem_mem hlt, hq⟩)
        (hh ▸ (h.supported e he).1)
    have hfl : (w.take (n + 1)).flip f = pairFlip ((w.take n).flip f) o p := by
      rw [show w.take (n + 1) = (w.take n).snoc o p from congrArg (Walk.mk w.start) hs,
        Walk.flip_snoc _ _ _ _ (hw.1.1.take n) (by grind) (by grind) (by grind),
        pairFlip_eq _ (by grind)]
    refine hfl.symm ▸ (ih hlt.le).external_pair hM hc (by grind) (hfl ▸ hw.1.valid_take (n + 1) hn)
      (fun e he => ⟨hnotT (by simp) he, hnotT (by simp) he⟩) fun e he hce hv => ?_
    have hne := hnotT (q := o) (by simp) he
    have hnew : e.occurrence ∉ (w.take n).edges := fun hm =>
      let ⟨s, hsm, hq⟩ := List.mem_flatMap.mp hm
      hvars e.occurrence (List.mem_flatMap.mpr ⟨s, List.mem_of_mem_take hsm, hq⟩)
        (h.supported e he).1
    exact hno n hlt e he o ho hce ⟨(hw.1.take n).snoc ho hce hne (by grind) hnew
        ((Nat.eq_zero_or_pos n).imp (fun hn0 : n = 0 => hn0 ▸ rfl)
          (hw.1.not_inconsistent_finish_take · hlt))
        (by rwa [pairFlip_eq _ hne] at hv),
      Walk.finish_snoc _ _ _ ▸ fun hh => hstart (hh ▸ (h.supported e he).1)⟩

end ExternalWalk

end Cslib.Logic.PL.CSP.DAG
