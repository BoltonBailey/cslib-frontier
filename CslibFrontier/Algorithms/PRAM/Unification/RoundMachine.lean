/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.PackedRequests
public import CslibFrontier.Algorithms.PRAM.Unification.PublishedAnchors
import CslibFrontier.Computability.PRAM.Control
import CslibFrontier.Computability.PRAM.BlockOr

/-!
# A synchronous Huet round

Publish one constructor per class and reject on a clash. Otherwise emit
corresponding child pairs, stopping if none crosses a class boundary.
The remaining case labels the components of the new pairs and the incoming
representative links. Each phase specifies its own write set, including the
scratch available to the two shared kernels.

## Main results

`RoundLayout.program_spec` establishes the clash, fixed point and strict update cases
of one round. In addition to publication and component labeling, `RoundLayout.limit`
bounds the cost by `85 + 16 * e` steps and `O(n + s + 2 ^ e)` work for `n` vertices,
`s` argument slots and a reduction buffer of `2 ^ e` words.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM FirstOrder Relation

/-- Packed input, reusable reduction workspace, and controller status words. -/
structure RoundLayout (n s M : ℕ) where
  /-- Original graph, anchor and request columns. -/
  graph : ChildRequests.Layout n s M
  /-- The power-of-two exponent of the reduction block. -/
  exponent : ℕ
  /-- Space for one flag per vertex or child slot. -/
  flags : Block (2 ^ exponent) M
  /-- The packed graph and reduction workspaces are disjoint. -/
  flagsAfter : graph.base + 4 * n + 6 * s ≤ flags.base
  /-- Either kind of flag fits the reusable reduction block. -/
  flagsFit : max n s ≤ 2 ^ exponent
  /-- Zero when the round detects a clash or the partition is stationary. -/
  running : Fin M
  /-- One when saturation terminates with a constructor clash. -/
  clash : Fin M
  /-- Controller words lie outside all preceding workspaces. -/
  runningAfter : flags.base + 2 ^ exponent ≤ running.val
  /-- The status words are distinct. -/
  clashAfter : running.val < clash.val

variable {n s P M w : ℕ}

/-- One saturated step can reject, stop at a fixed point, or make strict progress. -/
inductive RoundOutcome {L : Language} (G : RankedTermGraph L (Fin n))
    (current next : Setoid (Fin n)) :
    ℕ → ℕ → Prop where
  /-- The input partition has a constructor clash. -/
  | clash (bad : ¬ G.ClashFree current) (same : next = current) : RoundOutcome G current next 0 1
  /-- All child requests are internal to their classes. -/
  | fixed (free : G.ClashFree current) (same : next = current)
      (fixedPoint : G.round current = current) : RoundOutcome G current next 0 0
  /-- The labeler replaces the input partition by its strict Huet successor. -/
  | progress (free : G.ClashFree current) (step : next = G.round current)
      (strict : current ≠ next) : RoundOutcome G current next 1 0

/-- Publication, emission and flag reductions must preserve these inputs of the
next phase. The labeler may update labels, and the controller may update status. -/
@[expose] def RoundLayout.live (layout : RoundLayout n s M) : Set (Fin M) :=
  Set.range layout.graph.components.labels.cell ∪ Set.range layout.graph.static.cell ∪
    {layout.running, layout.clash}

/-- A common safe scratch region and the operations implementing a Huet iteration.
The component columns can also be initialized from an ordinary edge list. -/
structure RoundLayout.Kernels (layout : RoundLayout n s M) (rule : WriteRule) (P w : ℕ) where
  /-- Temporary storage that both operations may reuse. -/
  scratch : Set (Fin M)
  /-- Temporary storage does not overlap any persistent field. -/
  safe : Disjoint scratch layout.live
  /-- Publish one anchor for each class with a constructor. -/
  publisher : Publisher layout.graph scratch rule P w
  /-- Extend the partition with the enabled edges. -/
  labeling : ComponentLabeling.Backend layout.graph.components scratch rule P w

namespace RoundLayout

variable {layout : RoundLayout n s M} {rule : WriteRule} {L : Language}
  {G : RankedTermGraph L (Fin n)} {input : ChildRequests.Inputs n s} {tag : Fin n → ℕ}

private theorem live_cases {a : Fin M} (h : a ∈ layout.live) :
    (layout.graph.base + n ≤ a.val ∧ a.val < layout.graph.base + 4 * n + 3 * s) ∨
      a = layout.running ∨ a = layout.clash := by
  simp only [live, Set.mem_union, Block.mem_range_cell, ChildRequests.Layout.components,
    ChildRequests.Layout.static, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  exact h.imp_left (by rintro (h | h) <;> omega)

/-- All live words lie after the anchors and end at the last status word. -/
theorem live_bounds {a : Fin M} (h : a ∈ layout.live) :
    layout.graph.base + n ≤ a.val ∧ a.val ≤ layout.clash.val := by
  have := layout.flagsAfter
  have := (Nat.le_add_right _ _).trans layout.runningAfter
  have := layout.clashAfter
  rcases live_cases h with h | rfl | rfl <;> omega

/-- The anchors and temporary storage do not touch live round inputs. -/
theorem Kernels.publication_safe (kernels : layout.Kernels rule P w) :
    Disjoint (Set.range layout.graph.anchors.cell ∪ kernels.scratch) layout.live := by
  refine Disjoint.union_left (Set.disjoint_left.mpr ?_) kernels.safe
  exact fun _ ha hl => (live_bounds hl).1.not_gt ((layout.graph.anchors.mem_range_cell _).mp ha).2

private theorem flags_bounds {a : Fin M} (hit : a ∈ Set.range layout.flags.cell) :
    layout.graph.base + 4 * n + 6 * s ≤ a.val ∧ a.val < layout.running.val := by
  obtain ⟨lo, hi⟩ := (layout.flags.mem_range_cell _).mp hit
  exact ⟨layout.flagsAfter.trans lo, hi.trans_le layout.runningAfter⟩

-- The reduction can overwrite its input bits, but never the published anchors
-- or the requests consumed by the next component update.
private theorem before_flags {mem mem' : Memory M w}
    (frame : Modifies (Set.range layout.flags.cell) mem mem') {a : Fin M}
    (early : a.val < layout.graph.base + 4 * n + 6 * s) : mem' a = mem a :=
  frame fun hit => early.not_ge (flags_bounds hit).1

-- Request outputs and reduction scratch share the gap between the graph
-- and the controller words.
private theorem away_from_live {a : Fin M} (lo : layout.graph.base + 4 * n + 3 * s ≤ a.val)
    (hi : a.val < layout.running.val) : a ∉ layout.live := by
  have := layout.clashAfter
  intro h
  rcases live_cases h with h | rfl | rfl <;> omega

private theorem flags_safe (layout : RoundLayout n s M) :
    Disjoint (Set.range layout.flags.cell) layout.live := by
  refine Set.disjoint_left.mpr fun _ hit => ?_
  obtain ⟨lo, hi⟩ := flags_bounds hit
  exact away_from_live (by omega) hi

/-- Initial labeling and every later labeling step preserve the immutable columns. -/
theorem Kernels.labeling_safe (kernels : layout.Kernels rule P w) :
    Disjoint (Set.range layout.graph.components.labels.cell ∪ kernels.scratch)
      (Set.range layout.graph.static.cell ∪ {layout.running, layout.clash}) := by
  have sub : Set.range layout.graph.static.cell ∪ {layout.running, layout.clash} ⊆ layout.live :=
    fun _ h => h.elim (fun hs => .inl (.inr hs)) Or.inr
  refine Disjoint.union_left (Set.disjoint_left.mpr ?_) (kernels.safe.mono_right sub)
  rintro a ha (hs | hc)
  · exact Set.disjoint_left.mp
      (Block.cells_disjoint_of_before (by
        change layout.graph.base + n + n ≤ layout.graph.base + 2 * n
        omega)) ha hs
  · have bound : a.val < layout.graph.base + n + n :=
      ((layout.graph.components.labels.mem_range_cell _).mp ha).2
    have := layout.flagsAfter
    have := (Nat.le_add_right _ _).trans layout.runningAfter
    have := layout.clashAfter
    rcases (show a = layout.running ∨ a = layout.clash from hc) with rfl | rfl <;> omega

private theorem requests_safe (layout : RoundLayout n s M) :
    Disjoint (layout.graph.outputs ∪ Set.range layout.flags.cell) layout.live := by
  refine Disjoint.union_left (Set.disjoint_left.mpr fun _ hit => ?_) layout.flags_safe
  obtain ⟨lo, hi⟩ := (layout.graph.mem_outputs _).mp hit
  exact away_from_live lo (hi.trans_le (layout.flagsAfter.trans
    ((Nat.le_add_right _ _).trans layout.runningAfter)))

/-- Immutable graph data in the original label-independent columns. -/
@[expose] def StaticReads (layout : RoundLayout n s M)
    (input : ChildRequests.Inputs n s) (tag : Fin n → ℕ) (mem : Memory M w) : Prop :=
  (∀ i, (mem (layout.graph.tag i)).val = tag i) ∧
  (∀ i, (mem (layout.graph.start i)).val = input.start i) ∧
  (∀ j, (mem (layout.graph.owner j)).val = (input.owner j).val) ∧
  (∀ j, (mem (layout.graph.ordinal j)).val = input.ordinal j) ∧
  (∀ j, (mem (layout.graph.child j)).val = (input.child j).val)

/-- Stability of the packed graph follows from agreement on one block. -/
theorem StaticReads.preserved {mem mem' : Memory M w} (h : layout.StaticReads input tag mem)
    (same : Set.EqOn mem' mem (Set.range layout.graph.static.cell)) :
    layout.StaticReads input tag mem' := by
  obtain ⟨tags, starts, owners, ordinals, children⟩ := h
  refine ⟨fun i => Eq.trans ?_ (tags i), fun i => Eq.trans ?_ (starts i),
    fun j => Eq.trans ?_ (owners j), fun j => Eq.trans ?_ (ordinals j),
    fun j => Eq.trans ?_ (children j)⟩
  all_goals
    apply congrArg Subtype.val
    apply same
    simp only [Block.mem_range_cell, ChildRequests.Layout.static, ChildRequests.Layout.tag,
      ChildRequests.Layout.start, ChildRequests.Layout.owner, ChildRequests.Layout.ordinal,
      ChildRequests.Layout.child]
    omega

private structure Ready (layout : RoundLayout n s M) (input : ChildRequests.Inputs n s)
    (tag : Fin n → ℕ) (mem : Memory M w) : Prop where
  labels : layout.graph.components.ReadsFlatLabels mem input.label
  data : layout.StaticReads input tag mem
  running : (mem layout.running).val = 1
  noClash : (mem layout.clash).val = 0

private theorem Ready.preserved {mem mem' : Memory M w} {writes : Set (Fin M)}
    (h : layout.Ready input tag mem) (frame : Modifies writes mem mem')
    (safe : Disjoint writes layout.live) : layout.Ready input tag mem' := by
  have same := frame.eqOn safe
  exact ⟨⟨fun i => (congrArg Subtype.val (same (.inl (.inl ⟨i, rfl⟩)))).trans
    (h.labels.1 i), h.labels.2⟩,
    h.data.preserved (fun _ ha => same (.inl (.inr ha))),
    (congrArg Subtype.val (same (.inr (.inl rfl)))).trans h.running,
    (congrArg Subtype.val (same (.inr (.inr rfl)))).trans h.noClash⟩

private def flagRoot (layout : RoundLayout n s M) : Fin M :=
  layout.flags.cell ⟨0, Nat.two_pow_pos _⟩

private def clashBits (layout : RoundLayout n s M) : Block n M :=
  ⟨layout.flags.base, (Nat.add_le_add_left ((le_max_left n s).trans layout.flagsFit) _).trans
    layout.flags.bounds⟩

private def checkClashes (layout : RoundLayout n s M) : Program P :=
  (Program.stage (ClashFlags.stage P layout.graph layout.clashBits)).seq
    (blockOr layout.clashBits layout.flags)

private def checkRequests (layout : RoundLayout n s M) : Program P :=
  (ChildRequests.emit layout.graph).seq
    (blockOr layout.graph.components.flags layout.flags)

private def reduceLimit (layout : RoundLayout n s M) : Usage :=
  ⟨5 + 8 * layout.exponent, 12 * 2 ^ layout.exponent, M + 2 * 2 ^ layout.exponent⟩

private def clashLimit (layout : RoundLayout n s M) : Usage :=
  Usage.thenDo ⟨19, 1 + n * 18, M + 4 * n⟩ layout.reduceLimit

private def requestLimit (layout : RoundLayout n s M) : Usage :=
  Usage.thenDo ⟨46, 3 + 43 * s, M + 4 * s⟩ layout.reduceLimit

-- Both tests read the first word of the same reduction buffer. The source
-- may overlap this buffer, so the right side refers to the earlier snapshot.
private theorem reduce_spec {k : ℕ} (source : Block k M) (hP : 2 ^ layout.exponent ≤ P)
    (size : k ≤ 2 ^ layout.exponent) {mem : Memory M w} (width : M ≤ 2 ^ w)
    (bits : ∀ i, (mem (source.cell i)).val ≤ 1) (rule : WriteRule) :
    (blockOr source layout.flags : Program P).FramedSpec rule mem (Set.range layout.flags.cell)
      layout.reduceLimit (fun m => (m layout.flagRoot).val = 0 ↔
        ∀ i, (mem (source.cell i)).val = 0) :=
  (blockOr_spec source layout.flags hP size mem (fun _ => Fin.val_lt_of_le _ width)
    (layout.flags.bounds.trans width) bits rule).map fun {_} h => h.2.2

private theorem checkClashes_spec (hP : 2 ^ layout.exponent ≤ P)
    {mem : Memory M w} (width : M ≤ 2 ^ w) (encoding : TagEncoding G tag)
    (ready : layout.Ready input tag mem)
    (published : ClashFlags.Inputs.Published
      ⟨input.label, tag, fun c => (mem (layout.graph.anchors.cell c)).val⟩)
    (rule : WriteRule) :
    (layout.checkClashes : Program P).FramedSpec rule mem (Set.range layout.flags.cell)
      layout.clashLimit
      (fun m => (m layout.flagRoot).val = 0 ↔ G.ClashFree (Setoid.ker input.label)) := by
  let data : ClashFlags.Inputs n :=
    ⟨input.label, tag, fun c => (mem (layout.graph.anchors.cell c)).val⟩
  obtain ⟨bounds, anchors⟩ := published_bounds (input := data) published
  have size := (le_max_left n s).trans layout.flagsFit
  have bits := ClashFlags.stage_spec (size.trans hP) layout.graph data bounds mem width
    ⟨ready.labels.1, ready.data.1, fun _ => rfl⟩ layout.clashBits rule
  have sub : Set.range layout.clashBits.cell ⊆ Set.range layout.flags.cell :=
    Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left size _)
  refine bits.seqWithin sub ?_
  intro m stored
  have bound i := (stored i).trans_le (ClashFlags.bit_le_one _ _ _)
  refine (reduce_spec layout.clashBits hP size width bound rule).map ?_
  intro after result
  rw [result, ← homogeneous_iff_clashFree (input := data) encoding,
    ← ClashFlags.all_zero_iff_homogeneous _ _ anchors]
  simp only [stored]

private structure Requests (layout : RoundLayout n s M) (G : RankedTermGraph L (Fin n))
    (label : Fin n → Fin n) (m : Memory M w) : Prop where
  edges : layout.graph.components.ValidEdges m
  fixed : (m layout.flagRoot).val = 0 ↔ G.round (Setoid.ker label) = Setoid.ker label
  update : EqvGen.setoid (fun a b => label a = b ∨ layout.graph.components.EnabledEdge m a b) =
    G.round (Setoid.ker label)

private theorem checkRequests_spec (hP : 2 ^ layout.exponent ≤ P)
    {mem : Memory M w} (width : M ≤ 2 ^ w) (packed : Packed G input)
    {anchor : G.Anchors (Setoid.ker input.label)} (published : Publishes input anchor)
    (reads : layout.graph.Reads input mem) (flat : ∀ i, input.label (input.label i) = input.label i)
    (rule : WriteRule) :
    (layout.checkRequests : Program P).FramedSpec rule mem
      (layout.graph.outputs ∪ Set.range layout.flags.cell) layout.requestLimit
      (layout.Requests G input.label) := by
  have size := (le_max_right n s).trans layout.flagsFit
  let bounds := packed.bounds published
  refine (ChildRequests.emit_spec (size.trans hP) _ _ bounds mem width reads rule).seq ?_
  intro mid issued
  have test := reduce_spec layout.graph.components.flags hP size width
    (fun i => (issued.validEdges i).2.2) rule
  refine test.withFrame.map ?_
  rintro m ⟨frame, result⟩
  have batch := issued.preserved fun _ h => before_flags frame ((layout.graph.mem_outputs _).mp h).2
  refine ⟨batch.validEdges, result.trans ?_,
    packed.round_eq_flagged_components published flat batch⟩
  rw [packed.round_eq_self_iff published]
  simp [issued.flag]

/-- Only the two control words, the label and anchor columns, the request
outputs, the reduction block and the shared kernel scratch can change. -/
@[expose] def Kernels.writes (kernels : layout.Kernels rule P w) : Set (Fin M) :=
  {layout.running, layout.clash} ∪ (Set.range layout.graph.components.labels.cell ∪
    kernels.scratch) ∪ (layout.graph.outputs ∪ Set.range layout.flags.cell) ∪
    Set.range layout.graph.anchors.cell

-- All three stages preserve the same live data for the next stage.
private theorem Ready.seq {mem : Memory M w} {region target : Set (Fin M)} {p q : Program P}
    {cp cq : Usage} {middle post : Memory M w → Prop} (ready : layout.Ready input tag mem)
    (safe : Disjoint region layout.live) (stage : p.FramedSpec rule mem region cp middle)
    (sub : region ⊆ target)
    (next : ∀ ⦃m⦄, layout.Ready input tag m → middle m → Modifies region mem m →
      q.FramedSpec rule m target cq post) :
    (p.seq q).FramedSpec rule mem target (cp.thenDo cq) post := by
  refine stage.withFrame.seqWithin sub ?_
  rintro m ⟨frame, result⟩
  exact next (ready.preserved frame safe) result frame

/-- Neither controller word aliases the labels or static columns. -/
theorem status_away {a : Fin M} (hg : a ∈ Set.range layout.graph.components.labels.cell ∪
    Set.range layout.graph.static.cell) : a ∉ ({layout.running, layout.clash} : Set (Fin M)) := by
  have := layout.flagsAfter
  have := (Nat.le_add_right _ _).trans layout.runningAfter
  have := layout.clashAfter
  simp only [Set.mem_union, Block.mem_range_cell, ChildRequests.Layout.components,
    ChildRequests.Layout.static] at hg
  rintro (rfl | h)
  · omega
  · change a = layout.clash at h
    subst a
    omega

/-- Saturation leaves the packed tags and child table intact. -/
theorem Kernels.static_safe (kernels : layout.Kernels rule P w) :
    Disjoint kernels.writes (Set.range layout.graph.static.cell) := by
  have static : Set.range layout.graph.static.cell ⊆ layout.live :=
    fun _ h => .inl (.inr h)
  exact (((Set.disjoint_left.mpr fun _ h hs => status_away (.inr hs) h).union_left
    (kernels.labeling_safe.mono_right Set.subset_union_left)).union_left
    (layout.requests_safe.mono_right static)).union_left
    (kernels.publication_safe.mono Set.subset_union_left static)

/-- The observable result of the three controller paths. -/
@[expose] def Completed (layout : RoundLayout n s M) (G : RankedTermGraph L (Fin n))
    (label : Fin n → Fin n) (mem : Memory M w) : Prop :=
  ∃ next, layout.graph.components.ReadsFlatLabels mem next ∧
    RoundOutcome G (Setoid.ker label) (Setoid.ker next)
      (mem layout.running).val (mem layout.clash).val

private def storeLimit (M : ℕ) : Usage := ⟨4, 4, M + 2⟩

private def guardLimit (M : ℕ) : Usage := ⟨3, 3, M + 1⟩

-- Both control stores preserve the current partition and the static data.
private theorem status_spec {mem : Memory M w} {label : Fin n → Fin n}
    (labels : layout.graph.components.ReadsFlatLabels mem label) (one : 1 ≤ P)
    (width : M ≤ 2 ^ w) (cell : Fin M) (hc : cell ∈ ({layout.running, layout.clash} : Set _))
    (value : ℕ) (fits : WordRAM.Fits w value) (rule : WriteRule) :
    (storeWord cell value : Program P).FramedSpec rule mem {layout.running, layout.clash}
      (storeLimit M)
      (fun m => Modifies {cell} mem m ∧ layout.graph.components.ReadsFlatLabels m label ∧
        (m cell).val = value) := by
  refine (storeWord_spec one cell value mem (Fin.val_lt_of_le _ width) fits rule).withFrame.mono
    ?_ le_rfl ?_
  · exact Set.singleton_subset_iff.mpr hc
  rintro m ⟨frame, set⟩
  refine ⟨frame, ⟨fun i => ?_, labels.2⟩, set⟩
  have away := status_away (layout := layout) (.inl ⟨i, rfl⟩)
  have keep := frame (x := layout.graph.components.labels.cell i) fun h =>
    away (Set.singleton_subset_iff.mpr hc h)
  exact (congrArg Subtype.val keep).trans (labels.1 i)

private theorem stop_spec (one : 1 ≤ P) {mem : Memory M w} (width : M ≤ 2 ^ w)
    {label : Fin n → Fin n} (labels : layout.graph.components.ReadsFlatLabels mem label)
    (outcome : RoundOutcome G (Setoid.ker label) (Setoid.ker label) 0 (mem layout.clash).val)
    (rule : WriteRule) :
    (storeWord layout.running 0 : Program P).FramedSpec rule mem {layout.running, layout.clash}
      (storeLimit M)
      (layout.Completed G label) := by
  refine (status_spec labels one width layout.running (.inl rfl) 0
    (WordRAM.fits_zero w) rule).map ?_
  rintro m ⟨frame, kept, stopped⟩
  refine ⟨label, kept, ?_⟩
  have same : m layout.clash = mem layout.clash := frame (ne_of_gt layout.clashAfter)
  rwa [stopped, same]

private theorem reject_spec (one : 1 ≤ P) {mem : Memory M w} (width : M ≤ 2 ^ w)
    {label : Fin n → Fin n} (labels : layout.graph.components.ReadsFlatLabels mem label)
    (bad : ¬ G.ClashFree (Setoid.ker label)) (rule : WriteRule) :
    ((storeWord layout.clash 1).seq (storeWord layout.running 0) : Program P).FramedSpec rule mem
      {layout.running, layout.clash} ((storeLimit M).thenDo (storeLimit M))
      (layout.Completed G label) := by
  have mark := status_spec labels one width layout.clash (.inr rfl) 1
    (lt_of_le_of_lt (Nat.zero_lt_of_lt layout.clashAfter) (Fin.val_lt_of_le _ width)) rule
  refine mark.seqWithin Set.Subset.rfl ?_
  rintro m ⟨_, kept, marked⟩
  exact stop_spec one width kept (by rw [marked]; exact .clash bad rfl) rule

private theorem test_spec {mem : Memory M w} (width : M ≤ 2 ^ w)
    {region : Set (Fin M)} {yes no : Program P} {cost : Usage} {post : Memory M w → Prop}
    (zero : (mem layout.flagRoot).val = 0 →
      no.FramedSpec rule mem region cost post)
    (nonzero : (mem layout.flagRoot).val ≠ 0 →
      yes.FramedSpec rule mem region cost post) :
    (Program.branch (Expr.readAt layout.flagRoot) yes no).FramedSpec rule mem
      region ((guardLimit M).thenDo cost) post := by
  have test := Expr.eval_readAt mem layout.flagRoot (Fin.val_lt_of_le _ width)
  refine Program.FramedSpec.branch test le_rfl ?_
  split
  · exact zero ‹_›
  · exact nonzero ‹_›

private theorem label_spec (kernels : layout.Kernels rule P w)
    {mem : Memory M w} (width : M ≤ 2 ^ w) (ready : layout.Ready input tag mem)
    (requests : layout.Requests G input.label mem) (free : G.ClashFree (Setoid.ker input.label))
    (progress : (mem layout.flagRoot).val ≠ 0) :
    kernels.labeling.code.FramedSpec rule mem kernels.writes kernels.labeling.limit
      (layout.Completed G input.label) := by
  have run := kernels.labeling.correct width ready.labels requests.edges
  refine run.withFrame.mono (fun _ h => .inl (.inl (.inr h))) le_rfl ?_
  rintro m ⟨frame, next, labels, components⟩
  have same := frame.eqOn kernels.labeling_safe
  have step := components.trans requests.update
  refine ⟨next, labels, ?_⟩
  rw [same (.inr (.inl rfl)), same (.inr (.inr rfl)), ready.running, ready.noClash]
  exact .progress free step (fun e => progress (requests.fixed.mpr (step.symm.trans e.symm)))

private def forward (layout : RoundLayout n s M) (label : Program P) : Program P :=
  layout.checkRequests.seq
    (Program.branch (Expr.readAt layout.flagRoot) label (storeWord layout.running 0))

private def forwardLimit (layout : RoundLayout n s M) (label : Usage) : Usage :=
  layout.requestLimit.thenDo ((guardLimit M).thenDo ((storeLimit M).thenDo label))

private theorem forward_spec (kernels : layout.Kernels rule P w)
    (hP : 2 ^ layout.exponent ≤ P) {mem : Memory M w} (width : M ≤ 2 ^ w)
    (ready : layout.Ready input tag mem) (packed : Packed G input)
    (encoding : TagEncoding G tag) (free : G.ClashFree (Setoid.ker input.label))
    {before : Memory M w}
    (published : ClashFlags.Inputs.Published
      ⟨input.label, tag, fun c => (before (layout.graph.anchors.cell c)).val⟩)
    (checked : Modifies (Set.range layout.flags.cell) before mem) :
    (layout.forward kernels.labeling.code).FramedSpec rule mem kernels.writes
      (layout.forwardLimit kernels.labeling.limit) (layout.Completed G input.label) := by
  let anchored := { input with anchor := fun c => (mem (layout.graph.anchors.cell c)).val }
  let flags : ClashFlags.Inputs n := ⟨input.label, tag, anchored.anchor⟩
  have kept : flags.Published := by
    have same : flags.anchor = fun c => (before (layout.graph.anchors.cell c)).val := by
      funext c
      exact congrArg Subtype.val (before_flags checked (by
        change layout.graph.base + c.val < layout.graph.base + 4 * n + 6 * s
        omega))
    change ClashFlags.Inputs.Published ⟨input.label, tag, flags.anchor⟩
    rwa [same]
  obtain ⟨anchor, ids, _⟩ := exists_published_anchors (input := flags) encoding ready.labels.2
    kept free
  have anchors : Publishes anchored anchor := fun {_ _ _ _} hi =>
    ids _ (encoding.nonzero hi)
  have packed' : Packed G anchored := ⟨packed.slot, packed.argument⟩
  obtain ⟨_, starts, owners, ordinals, children⟩ := ready.data
  have reads : layout.graph.Reads anchored mem :=
    ⟨ready.labels.1, fun _ => rfl, starts, owners, ordinals, children⟩
  have issued := checkRequests_spec hP width packed' anchors reads ready.labels.2 rule
  refine ready.seq layout.requests_safe issued (fun _ h => .inl (.inr h)) ?_
  intro m state requests _
  refine test_spec width ?_ ?_
  · intro done
    refine (stop_spec ((Nat.two_pow_pos _).trans_le hP) width state.labels ?_ rule).mono
      (fun _ h => .inl (.inl (.inl h)))
      ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, le_max_left _ _⟩ (fun {_} h => h)
    rw [state.noClash]
    exact .fixed free rfl (requests.fixed.mp done)
  · intro more
    exact (label_spec kernels width state requests free more).mono Set.Subset.rfl
      ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, le_max_right _ _⟩ (fun {_} h => h)

/-- Execute one iteration. A nonzero clash bit rejects immediately. Otherwise
a nonzero request bit runs the labeler and a zero request bit stops the loop. -/
def program (layout : RoundLayout n s M) (kernels : layout.Kernels rule P w) : Program P :=
  let reject : Program P := (storeWord layout.clash 1).seq (storeWord layout.running 0)
  kernels.publisher.code.seq (layout.checkClashes.seq
    (Program.branch (Expr.readAt layout.flagRoot) reject (layout.forward kernels.labeling.code)))

/-- Cost of the most expensive branch, including both guards. -/
@[expose] def limit (layout : RoundLayout n s M) (publish label : Usage) : Usage :=
  let q := 2 ^ layout.exponent
  ⟨85 + 16 * layout.exponent + publish.time + label.time,
   14 + 18 * n + 43 * s + 24 * q + publish.work + label.work,
   max (max (M + 4 * q) publish.liveWords) label.liveWords⟩

private theorem reject_le (layout : RoundLayout n s M) (label : Usage) :
    ((storeLimit M).thenDo (storeLimit M)) ≤ (layout.forwardLimit label) := by
  simp only [Usage.le_iff, Usage.thenDo, forwardLimit, requestLimit, guardLimit,
    storeLimit, reduceLimit]
  omega

private theorem controls_le (layout : RoundLayout n s M) (publish label : Usage) :
    (publish.thenDo (layout.clashLimit.thenDo ((guardLimit M).thenDo
      (layout.forwardLimit label)))) ≤ (layout.limit publish label) := by
  have := Nat.two_pow_pos layout.exponent
  have := layout.flagsFit
  simp only [Usage.le_iff, Usage.thenDo, limit, clashLimit, forwardLimit, requestLimit,
    guardLimit, storeLimit, reduceLimit, max_le_iff]
  omega

/-- Each executed iteration either rejects a constructor clash, stops at a fixed
point, or advances by exactly one Huet round. All three paths preserve the graph. -/
theorem program_spec (layout : RoundLayout n s M) (kernels : layout.Kernels rule P w)
    (hP : 2 ^ layout.exponent ≤ P) (mem : Memory M w) (width : M ≤ 2 ^ w)
    (packed : Packed G input) (labels : layout.graph.components.ReadsFlatLabels mem input.label)
    (encoding : TagEncoding G tag) (data : layout.StaticReads input tag mem)
    (running : (mem layout.running).val = 1) (noClash : (mem layout.clash).val = 0) :
    (layout.program kernels).FramedSpec rule mem kernels.writes
      (layout.limit kernels.publisher.limit kernels.labeling.limit)
      (layout.Completed G input.label) := by
  have ready : layout.Ready input tag mem := ⟨labels, data, running, noClash⟩
  have pub := kernels.publisher.correct width labels.1 data.1
  apply Program.FramedSpec.mono (frame := Set.Subset.rfl)
    (cost := layout.controls_le kernels.publisher.limit kernels.labeling.limit)
    (hp := fun {_} h => h)
  refine ready.seq kernels.publication_safe pub
    (Set.union_subset Set.subset_union_right (fun _ h => .inl (.inl (.inr (.inr h))))) ?_
  intro mid state anchors _
  have check := checkClashes_spec hP width encoding state anchors rule
  refine state.seq layout.flags_safe check (fun _ h => .inl (.inr (.inr h))) ?_
  intro m tested free frame
  refine test_spec width ?_ ?_
  · intro noHit
    exact forward_spec kernels hP width tested packed encoding (free.mp noHit) anchors frame
  · intro hit
    exact (reject_spec ((Nat.two_pow_pos _).trans_le hP) width tested.labels
      (mt free.mpr hit) rule).mono (fun _ h => .inl (.inl (.inl h))) (layout.reject_le _)
        (fun {_} h => h)

end RoundLayout

end Cslib.TermRewriting.RankedTermGraph.Parallel
