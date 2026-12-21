/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGSurgery

/-!
# Directed f-DAG paths and positional walks

Corollary 36 of [KazdaKolmogorovRolinek2018], arXiv v6, printed p. 17, is connected
to the existing `Walk` representation. A directed path certificate supplies actual indexed
arcs and excludes repeated *copied* constraint nodes. Original constraint positions may recur
at different timestamps. Its proper prefixes inherit the same graph certificate, so all
variable-ended prefix flips are proved valid. Endpoint inequality and internal consistency
are explicit additional hypotheses for `Walk.IsFWalk`; neither is part of Definition 32.

For the two meeting paths in part (1), take their variable-ended portions as `w,z` and their
final incoming arcs as `a,b`. `valid_flip_meeting` proves validity of the union incidence flip.
Its graph argument is stronger: only disjointness of copied constraint supports and freshness
of the terminal copy are needed, with at least one incoming terminal arc. No claim about
prefix validity under arbitrary path reversal is made.

## Main results

* `DirectedPath.valid_flip`, `DirectedPath.valid_take`: path and prefix flip validity.
* `DirectedPath.isFWalk`: the bridge with endpoint and internal-consistency hypotheses explicit.
* `DirectedPath.valid_flip_meeting`: the two-path incidence flip of Corollary 36(1).
-/

public section

namespace Cslib.Logic.PL.CSP.DAG

open BitString Finset

variable {Rel V : Type*} {F : CSP Rel V}

/-- Stamp the incoming incidence of one positional walk step. -/
@[expose] def inArc (time : Occurrence F → ℕ) (s : Occurrence F × Occurrence F) : Arc F :=
  ⟨s.1, time s.1, true⟩

/-- Stamp the outgoing incidence at the same copied constraint as the step's incoming port. -/
@[expose] def outArc (time : Occurrence F → ℕ) (s : Occurrence F × Occurrence F) : Arc F :=
  ⟨s.2, time s.1, false⟩

/-- The directed arcs traversed by a stamped positional walk. -/
@[expose] def pathArcs (w : Walk F) (time : Occurrence F → ℕ) : Finset (Arc F) :=
  w.steps.toFinset.biUnion fun s => {inArc time s, outArc time s}

private theorem mem_pathArcs {w : Walk F} {time : Occurrence F → ℕ} {e : Arc F} :
    e ∈ pathArcs w time ↔ ∃ s ∈ w.steps, e = inArc time s ∨ e = outArc time s := by
  simp [pathArcs]

section

variable [DecidableEq V]

/-- The finite incidence graph of a stamped path, retaining its length-zero starting root. -/
@[expose] def pathDAG (w : Walk F) (time : Occurrence F → ℕ) : DAG F where
  vars := insert w.start ((pathArcs w time).image fun e => e.occurrence.var)
  copies := (pathArcs w time).image Arc.copy
  arcs := pathArcs w time

/-- A directed incidence path certificate. Copied nodes do not recur; original constraints can.
No validity or surgery conclusion is assumed. The path's existing `IsWalk` records positional
adjacency and nonreuse of original incidences. -/
structure DirectedPath (T : DAG F) (w : Walk F) (time : Occurrence F → ℕ) : Prop where
  /-- The underlying sequence is a linked incidence trail. -/
  walk : w.IsWalk
  /-- The initial variable belongs to the graph, also when the path has length zero. -/
  start_mem : w.start ∈ T.vars
  /-- Each step's first port is an incoming graph arc. -/
  incoming : ∀ s ∈ w.steps, inArc time s ∈ T.arcs
  /-- Each step's second port is an outgoing graph arc at the same timestamp. -/
  outgoing : ∀ s ∈ w.steps, outArc time s ∈ T.arcs
  /-- A copied constraint node occurs in only one step. -/
  copies_injective : ∀ s ∈ w.steps, ∀ t ∈ w.steps,
    (inArc time s).copy = (inArc time t).copy → s = t

omit [DecidableEq V] in
/-- Every step of a linked incidence trail uses one original constraint position. -/
theorem linked_constraint {v : V} {ss : List (Occurrence F × Occurrence F)}
    (h : Walk.Linked v ss) {s : Occurrence F × Occurrence F} (hs : s ∈ ss) :
    let (input, output) := s
    input.constraint = output.constraint :=
  match hs with
  | .head _ => h.2.1
  | .tail _ hs => linked_constraint h.2.2 hs

/-- A path graph retains exactly its actual supported incidences and copied nodes. -/
theorem pathDAG_supported (w : Walk F) (time : Occurrence F → ℕ) :
    (pathDAG w time).Supported :=
  fun _ he => ⟨mem_insert_of_mem (mem_image_of_mem _ he), mem_image_of_mem _ he⟩

/-- A stamped directed path determines a supported subgraph of its ambient DAG. -/
theorem DirectedPath.subgraph {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (hs : T.Supported) : (pathDAG w time).Subgraph T := by
  have harcs : pathArcs w time ⊆ T.arcs := fun e he => by
    rcases mem_pathArcs.mp he with ⟨s, hsm, rfl | rfl⟩
    exacts [hp.incoming s hsm, hp.outgoing s hsm]
  exact ⟨insert_subset hp.start_mem (image_subset_iff.mpr fun e he => (hs e (harcs he)).1),
    image_subset_iff.mpr fun e he => (hs e (harcs he)).2, harcs⟩

/-- Every copied constraint of a directed path has precisely its incoming and outgoing arc. -/
theorem DirectedPath.pairedCopies {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) : (pathDAG w time).PairedCopies := by
  have hcopy {d s} (hs : s ∈ w.steps) (hd : d = inArc time s ∨ d = outArc time s) :
      d.copy = (inArc time s).copy :=
    hd.elim (· ▸ rfl) (· ▸ Copy.ext (linked_constraint hp.walk.1 hs).symm rfl)
  intro c hc
  obtain ⟨_, he, rfl⟩ := mem_image.mp hc
  obtain ⟨s, hs, he⟩ := mem_pathArcs.mp he
  rw [hcopy hs he]
  refine ⟨inArc time s, mem_pathArcs.mpr ⟨s, hs, .inl rfl⟩, outArc time s,
    mem_pathArcs.mpr ⟨s, hs, .inr rfl⟩, rfl, rfl, hcopy hs (.inr rfl), by simp [inArc, outArc],
    fun d hd hdc => ?_⟩
  obtain ⟨t, ht, hd⟩ := mem_pathArcs.mp hd
  exact hp.copies_injective t ht s hs ((hcopy ht hd).symm.trans hdc) ▸ hd

omit [DecidableEq V] in
/-- Every variable-ended prefix remains a directed path certificate. -/
theorem DirectedPath.take {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (n : ℕ) : DirectedPath T (w.take n) time :=
  ⟨hp.walk.take n, hp.start_mem, fun s hs => hp.incoming s (List.mem_of_mem_take hs),
    fun s hs => hp.outgoing s (List.mem_of_mem_take hs),
    fun s hs t ht => hp.copies_injective s (List.mem_of_mem_take hs) t (List.mem_of_mem_take ht)⟩

/-- A path graph flips exactly the incidences of the existing positional walk. -/
theorem pathDAG_flip (w : Walk F) (time : Occurrence F → ℕ) (f : OccurrenceLabeling F Bool) :
    (pathDAG w time).flip f = w.flip f := by
  refine congrArg (flipOn · f) (Finset.ext fun o => ?_)
  simp only [pathDAG, mem_image, mem_pathArcs, List.mem_toFinset, Walk.edges, Walk.edgesOf,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  grind [inArc, outArc]

omit [DecidableEq V] in
/-- Corollary 36(2), on actual positional walk paths. -/
theorem DirectedPath.valid_flip {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) : ValidLabeling sem (w.flip f) := by
  classical
  exact pathDAG_flip w time f ▸ (h.subgraph (hp.subgraph h.supported)
    (pathDAG_supported w time)).valid_flip_of_pairedCopies hM hp.pairedCopies

omit [DecidableEq V] in
/-- Directed paths have valid flips at every variable-ended prefix, including the empty prefix. -/
theorem DirectedPath.valid_take {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F) (n : ℕ) :
    ValidLabeling sem ((w.take n).flip f) := (hp.take n).valid_flip h hM

omit [DecidableEq V] in
/-- Endpoint inequality and internal consistency turn a directed DAG path into an f-walk.
All prefix validity is a conclusion of Corollary 36, rather than part of the certificate. -/
theorem DirectedPath.isFWalk {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w : Walk F} {time : Occurrence F → ℕ}
    (hp : DirectedPath T w time) (h : T.IsFDAG sem f)
    (hM : EdgeInstance.EvenConstraints sem F)
    (hi : Walk.InternallyConsistent f w.steps) (he : w.start ≠ w.finish) :
    w.IsFWalk sem f :=
  ⟨⟨hp.walk, hi, Walk.prefixValid_iff_forall_take.mpr fun n _ =>
    Walk.flipSteps_eq_flipOn f _ (hp.walk.take n).2 ▸ hp.valid_take h hM n⟩, he⟩

/-- Union of finite incidence subgraphs, retaining every isolated supported node. -/
@[expose] def union (S U : DAG F) : DAG F :=
  ⟨S.vars ∪ U.vars, S.copies ∪ U.copies, S.arcs ∪ U.arcs⟩

/-- The two terminal incidences of paths meeting at one copied constraint. -/
@[expose] def terminalPair (a b : Arc F) : DAG F :=
  ⟨{a.occurrence.var, b.occurrence.var}, {a.copy}, {a, b}⟩

/-- The terminal pair supports both incidences when they meet at the same copy. -/
theorem supported_terminalPair {a b : Arc F} (hc : a.copy = b.copy) :
    (terminalPair a b).Supported := by
  intro e he
  rcases mem_insert.mp he with rfl | he <;> simp_all [terminalPair]

/-- Two arcs of a supported graph give a terminal-pair subgraph. -/
theorem terminalPair_subgraph {T : DAG F} {a b : Arc F} (hT : T.Supported)
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) : (terminalPair a b).Subgraph T :=
  ⟨insert_subset (hT a ha).1 (singleton_subset_iff.2 (hT b hb).1),
    singleton_subset_iff.2 (hT a ha).2, insert_subset ha (singleton_subset_iff.2 hb)⟩

/-- Uniting supported graphs preserves endpoint support. -/
theorem Supported.union {S U : DAG F} (hs : S.Supported) (hu : U.Supported) :
    (S.union U).Supported := by
  simp only [Supported, DAG.union, mem_union] at hs hu ⊢
  grind

/-- Uniting two subgraphs of the same graph remains a subgraph. -/
theorem Subgraph.union {S U T : DAG F} (hs : S.Subgraph T) (hu : U.Subgraph T) :
    (S.union U).Subgraph T :=
  ⟨union_subset hs.1 hu.1, union_subset hs.2.1 hu.2.1, union_subset hs.2.2 hu.2.2⟩

/-- The two-arc property combines across disjoint sets of copied constraints. -/
theorem PairedCopies.union {S U : DAG F} (hs : S.PairedCopies) (hu : U.PairedCopies)
    (hss : S.Supported) (hus : U.Supported) (hd : Disjoint S.copies U.copies) :
    (S.union U).PairedCopies := by
  intro c hc
  wlog hcs : c ∈ S.copies generalizing S U
  · have hcu := (mem_union.mp hc).resolve_left hcs
    simpa only [DAG.union, union_comm U.arcs S.arcs] using
      this hu hs hus hss hd.symm (mem_union_left _ hcu) hcu
  obtain ⟨a, ha, b, hb, hi, hac, hbc, hab, hpair⟩ := hs c hcs
  exact ⟨a, mem_union_left _ ha, b, mem_union_left _ hb, hi, hac, hbc, hab, fun e hem hec =>
    (mem_union.mp hem).elim (fun h => hpair e h hec)
      fun h => (disjoint_left.mp hd hcs (hec ▸ (hus e h).2)).elim⟩

/-- Two distinct arcs at one terminal copy, at least one incoming, satisfy the two-arc
property. -/
theorem pairedCopies_terminalPair {a b : Arc F} (hi : a.incoming = true)
    (hc : a.copy = b.copy) (hne : a ≠ b) : (terminalPair a b).PairedCopies := fun _ hcm =>
  mem_singleton.mp hcm ▸ ⟨a, mem_insert_self .., b, mem_insert_of_mem (mem_singleton_self _),
    hi, rfl, hc.symm, hne, fun _ hem _ => (mem_insert.mp hem).imp_right mem_singleton.mp⟩

/-- Corollary 36(1): flip two directed paths together with their incoming terminal ports.
Only disjointness of their copied constraint nodes is needed by the stronger two-arc theorem;
the source's paths, disjoint except at the terminal copy, satisfy these hypotheses. -/
theorem DirectedPath.valid_flip_meeting {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {T : DAG F} {w z : Walk F}
    {timeW timeZ : Occurrence F → ℕ} {a b : Arc F}
    (hw : DirectedPath T w timeW) (hz : DirectedPath T z timeZ)
    (h : T.IsFDAG sem f) (hM : EdgeInstance.EvenConstraints sem F)
    (ha : a ∈ T.arcs) (hb : b ∈ T.arcs) (hai : a.incoming = true)
    (hcopy : a.copy = b.copy) (hne : a ≠ b)
    (hd : Disjoint (pathDAG w timeW).copies (pathDAG z timeZ).copies)
    (hwfresh : a.copy ∉ (pathDAG w timeW).copies)
    (hzfresh : a.copy ∉ (pathDAG z timeZ).copies) :
    ValidLabeling sem
      ((((pathDAG w timeW).union (pathDAG z timeZ)).union (terminalPair a b)).flip f) := by
  have hsu := (pathDAG_supported w timeW).union (pathDAG_supported z timeZ)
  have hterm := supported_terminalPair hcopy
  exact (h.subgraph (((hw.subgraph h.supported).union (hz.subgraph h.supported)).union
      (terminalPair_subgraph h.supported ha hb)) (hsu.union hterm)).valid_flip_of_pairedCopies hM
    ((hw.pairedCopies.union hz.pairedCopies (pathDAG_supported w timeW)
        (pathDAG_supported z timeZ) hd).union
      (pairedCopies_terminalPair hai hcopy hne) hsu hterm
      (disjoint_singleton_right.mpr (by simp [DAG.union, hwfresh, hzfresh])))

end

end Cslib.Logic.PL.CSP.DAG
