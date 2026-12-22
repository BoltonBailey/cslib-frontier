/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Synchronous child request emission

One lane per child slot emits the slot's child and the corresponding child
of its owner's class anchor. A third stage flags those pairs whose current
class labels differ. Slots retain their input indexing, so their output writes
are exclusive. A padding slot emits a disabled self-pair.
Processors beyond the number of slots are idle.

## Main results

* `emit_spec` writes two endpoint columns and an enable bit for each slot
  under either write rule. A padding slot never indexes an anchor.
* For *s* slots the theorem bounds the span by 46, the work by `3 + 43 * s`
  and the local words by `4 * s`. Thus work and auxiliary space are linear.
-/

public section

namespace Cslib.PRAM.ChildRequests

open Cslib.WordRAM (Fits)

variable {n s P M w : ℕ}

/-- Four vertex blocks (anchors, labels, tags and segment starts) followed by
six slot blocks (owners, ordinals, children and the three request columns). -/
structure Layout (n s M : ℕ) where
  /-- First address of the packed graph. -/
  base : ℕ
  /-- All ten blocks fit in shared memory. -/
  capacity : base + 4 * n + 6 * s ≤ M

/-- One anchor word per potential class label. -/
@[expose] def Layout.anchors (layout : Layout n s M) : Block n M :=
  ⟨layout.base, by have := layout.capacity; omega⟩

/-- The same component columns serve as the output of emission and the
input of the next labeling step. -/
@[expose] def Layout.components (layout : Layout n s M) : ComponentLabeling.Layout n s M where
  labels := ⟨layout.base + n, by have := layout.capacity; omega⟩
  left := ⟨layout.base + 4 * n + 3 * s, by have := layout.capacity; omega⟩
  right := ⟨layout.base + 4 * n + 4 * s, by have := layout.capacity; omega⟩
  flags := ⟨layout.base + 4 * n + 5 * s, by have := layout.capacity; omega⟩

/-- The packed block of immutable vertex and argument columns. -/
@[expose] def Layout.static (layout : Layout n s M) : Block (2 * n + 3 * s) M :=
  ⟨layout.base + 2 * n, by have := layout.capacity; omega⟩

/-- The cells written by request emission. -/
@[expose] def Layout.outputs (layout : Layout n s M) : Set (Fin M) :=
  Set.range layout.components.left.cell ∪ Set.range layout.components.right.cell ∪
    Set.range layout.components.flags.cell

theorem Layout.mem_outputs (layout : Layout n s M) (a : Fin M) :
    a ∈ layout.outputs ↔
      layout.base + 4 * n + 3 * s ≤ a.val ∧ a.val < layout.base + 4 * n + 6 * s := by
  simp only [outputs, Set.mem_union, Block.mem_range_cell, components]
  omega

/-- Constructor tag of an original vertex. -/
@[expose] def Layout.tag (layout : Layout n s M) (i : Fin n) : Fin M :=
  ⟨layout.base + 2 * n + i.val, by have := i.isLt; have := layout.capacity; omega⟩

/-- First slot of the original vertex's child segment. -/
@[expose] def Layout.start (layout : Layout n s M) (i : Fin n) : Fin M :=
  ⟨layout.base + 3 * n + i.val, by have := i.isLt; have := layout.capacity; omega⟩

/-- Owner of a child slot. -/
@[expose] def Layout.owner (layout : Layout n s M) (j : Fin s) : Fin M :=
  ⟨layout.base + 4 * n + j.val, by have := j.isLt; have := layout.capacity; omega⟩

/-- Ordinal of a child slot in its owner's segment. -/
@[expose] def Layout.ordinal (layout : Layout n s M) (j : Fin s) : Fin M :=
  ⟨layout.base + 4 * n + s + j.val, by have := j.isLt; have := layout.capacity; omega⟩

/-- Vertex ID stored in a child slot. -/
@[expose] def Layout.child (layout : Layout n s M) (j : Fin s) : Fin M :=
  ⟨layout.base + 4 * n + 2 * s + j.val, by have := j.isLt; have := layout.capacity; omega⟩

/-- Logical original-vertex and slot data read by a round. An anchor may be the
sentinel for a class that has no constructor. -/
structure Inputs (n s : ℕ) where
  /-- The current class label of each original vertex. -/
  label : Fin n → Fin n
  /-- The published anchor word of each class. -/
  anchor : Fin n → ℕ
  /-- The first slot offset of each vertex's child segment. -/
  start : Fin n → ℕ
  /-- The vertex that owns each slot. -/
  owner : Fin s → Fin n
  /-- Each slot's ordinal in its owner's segment. -/
  ordinal : Fin s → ℕ
  /-- The vertex ID at each slot. -/
  child : Fin s → Fin n

/-- Slots with an ordinal outside the table are padding. They never read an anchor. -/
abbrev Inputs.Active (input : Inputs n s) (j : Fin s) := input.ordinal j < s

/-- The raw anchor and child-slot accesses used by emission are in bounds. -/
structure Bounds (input : Inputs n s) : Prop where
  /-- Each active slot's owner class has a vertex as its anchor. -/
  anchor : ∀ j, input.Active j → input.anchor (input.label (input.owner j)) < n
  /-- An active ordinal selects an argument of its owner's anchor. -/
  slot : ∀ j (h : input.Active j),
    input.start ⟨input.anchor (input.label (input.owner j)), anchor j h⟩ + input.ordinal j < s

/-- Anchor vertex of the owner class of an active child slot. -/
@[expose] def Bounds.anchorOf {input : Inputs n s} (bounds : Bounds input) (j : Fin s)
    (h : input.Active j) : Fin n :=
  ⟨input.anchor (input.label (input.owner j)), bounds.anchor j h⟩

/-- An active slot has its counterpart in the anchor segment. A padding slot
is paired with itself, so it always emits a disabled edge. -/
@[expose] def Bounds.targetSlot {input : Inputs n s} (bounds : Bounds input) (j : Fin s) : Fin s :=
  if h : input.Active j then
    ⟨input.start (bounds.anchorOf j h) + input.ordinal j, bounds.slot j h⟩
  else j

/-- The input blocks agree with the logical vertex and slot data. Emission does
not read the tag block. -/
structure Layout.Reads (layout : Layout n s M) (input : Inputs n s) (memory : Memory M w) :
    Prop where
  /-- Representation of the original class labels. -/
  labels : ∀ i, (memory (layout.components.labels.cell i)).val = (input.label i).val
  /-- Representation of the class anchors published by the preceding kernel. -/
  anchors : ∀ c, (memory (layout.anchors.cell c)).val = input.anchor c
  /-- Representation of the child segment starts. -/
  starts : ∀ i, (memory (layout.start i)).val = input.start i
  /-- Representation of the slot owners. -/
  owners : ∀ j, (memory (layout.owner j)).val = (input.owner j).val
  /-- Representation of the slot ordinals. -/
  ordinals : ∀ j, (memory (layout.ordinal j)).val = input.ordinal j
  /-- Representation of the child vertex IDs. -/
  children : ∀ j, (memory (layout.child j)).val = (input.child j).val

/-- Emission writes one pair and one cross-class flag per slot in the three
output blocks. -/
structure Emitted (layout : Layout n s M) (input : Inputs n s) (bounds : Bounds input)
    (after : Memory M w) : Prop where
  /-- The left endpoint is the original child. -/
  left : ∀ j, (after (layout.components.left.cell j)).val = (input.child j).val
  /-- The right endpoint is the child at that ordinal in the anchor segment. -/
  right : ∀ j, (after (layout.components.right.cell j)).val =
      (input.child (bounds.targetSlot j)).val
  /-- The flag is zero precisely when the endpoints already have the same label. -/
  flag : ∀ j, (after (layout.components.flags.cell j)).val =
    (if input.label (input.child j) = input.label (input.child (bounds.targetSlot j)) then 0 else 1)

/-- Every slot is a valid input to component labeling, including the
disabled self-pairs contributed by padding. -/
theorem Emitted.validEdges {layout : Layout n s M} {input : Inputs n s} {bounds : Bounds input}
    {memory : Memory M w} (done : Emitted layout input bounds memory) :
    layout.components.ValidEdges memory := by
  intro j
  refine ⟨(done.left j).trans_lt (input.child j).isLt,
    (done.right j).trans_lt (input.child (bounds.targetSlot j)).isLt, ?_⟩
  rw [done.flag]
  split <;> decide

/-- Reduction in another block leaves every emitted edge unchanged. -/
theorem Emitted.preserved {layout : Layout n s M} {input : Inputs n s} {bounds : Bounds input}
    {before after : Memory M w} (done : Emitted layout input bounds before)
    (same : Set.EqOn after before layout.outputs) :
    Emitted layout input bounds after where
  left j := (congrArg Subtype.val (same (.inl (.inl ⟨j, rfl⟩)))).trans (done.left j)
  right j := (congrArg Subtype.val (same (.inl (.inr ⟨j, rfl⟩)))).trans (done.right j)
  flag j := (congrArg Subtype.val (same (.inr ⟨j, rfl⟩))).trans (done.flag j)

private def rightCode (layout : Layout n s M) (j : Fin s) : Expr :=
  let cls := Expr.readIndexed layout.components.labels.base (Expr.readAt (layout.owner j))
  let anchor := Expr.readIndexed layout.base cls
  let start := Expr.readIndexed (layout.base + 3 * n) anchor
  let ordinal := Expr.readAt (layout.ordinal j)
  let slot := .bin .add start ordinal
  .select (.less ordinal (.literal s)) (Expr.readIndexed (layout.base + 4 * n + 2 * s) slot)
    (Expr.readAt (layout.child j))

private def flagCode (layout : Layout n s M) (j : Fin s) : Expr :=
  let cols := layout.components
  let l := Expr.readIndexed cols.labels.base (Expr.readAt (cols.left.cell j))
  let r := Expr.readIndexed cols.labels.base (Expr.readAt (cols.right.cell j))
  .select (.equal l r) (.literal 0) (.literal 1)

/-- Three exclusive stages write the two endpoints and their cross-class flag. -/
def emit (layout : Layout n s M) : Program P :=
  let cols := layout.components
  ((Program.stage (cols.left.write fun j => .readAt (layout.child j))).seq
    (.stage (cols.right.write (rightCode layout)))).seq
    (.stage (cols.flags.write (flagCode layout)))

-- With six slot columns, even the padding threshold fits in a word.
private theorem Layout.slots_fit (layout : Layout n s M) (width : M ≤ 2 ^ w) : Fits w s := by
  have := layout.capacity
  have := Nat.two_pow_pos w
  unfold Fits
  omega

-- The owner and both emitted endpoints use the same indirect label lookup.
private theorem readLabel {layout : Layout n s M} {input : Inputs n s} {memory : Memory M w}
    (width : M ≤ 2 ^ w)
    (labels : ∀ i, (memory (layout.components.labels.cell i)).val = (input.label i).val)
    {cell : Fin M} {i : Fin n} (stored : (memory cell).val = i.val) :
    Evaluates memory (.readIndexed (layout.base + n) (.readAt cell)) (input.label i).val 5 2 := by
  have index := Evaluates.readAt memory cell (Fin.val_lt_of_le _ width)
  rw [stored] at index
  rw [← labels]
  exact index.readIndexed rfl (Fin.val_lt_of_le _ width)

private theorem right_eval {layout : Layout n s M} {input : Inputs n s} (bounds : Bounds input)
    {memory : Memory M w} (width : M ≤ 2 ^ w) (reads : layout.Reads input memory) (j : Fin s) :
    Evaluates memory (rightCode layout j) (input.child (bounds.targetSlot j)).val 22 2 := by
  have limit := layout.slots_fit width
  have ordinal := Evaluates.readAt memory (layout.ordinal j) (Fin.val_lt_of_le _ width)
  rw [reads.ordinals] at ordinal
  have test := ordinal.less (Evaluates.literal memory limit)
  refine Evaluates.select (t₂ := 17) (r₂ := 2) test ?_
  by_cases active : input.Active j
  · rw [ite_eq_left (show input.ordinal j < s from active), ite_eq_right (by decide : ¬ 1 = 0)]
    have label := readLabel width reads.labels (reads.owners j)
    have anchor := label.readIndexed (base := layout.base)
      (addr := layout.anchors.cell (input.label (input.owner j))) rfl
      (Fin.val_lt_of_le _ width)
    rw [reads.anchors] at anchor
    have start := anchor.readIndexed (base := layout.base + 3 * n)
      (addr := layout.start (bounds.anchorOf j active)) rfl (Fin.val_lt_of_le _ width)
    rw [reads.starts] at start
    have slot := start.bin (op := .add) ordinal (limit.of_le (bounds.slot j active).le)
    have target := slot.readIndexed (base := layout.base + 4 * n + 2 * s)
      (addr := layout.child (bounds.targetSlot j))
      (by rw [Bounds.targetSlot, dite_eq_left active]; rfl) (Fin.val_lt_of_le _ width)
    rw [reads.children] at target
    exact target
  · rw [ite_eq_right active, ite_eq_left rfl, Bounds.targetSlot, dite_eq_right active,
      ← reads.children]
    exact (Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)).mono (by decide) (by decide)

private theorem flag_eval {layout : Layout n s M} {input : Inputs n s} (bounds : Bounds input)
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    (labels : ∀ i, (memory (layout.components.labels.cell i)).val = (input.label i).val)
    (left : ∀ j, (memory (layout.components.left.cell j)).val = (input.child j).val)
    (right : ∀ j, (memory (layout.components.right.cell j)).val =
      (input.child (bounds.targetSlot j)).val)
    (j : Fin s) :
    Evaluates memory (flagCode layout j)
      (if input.label (input.child j) = input.label (input.child (bounds.targetSlot j))
        then 0 else 1)
      13 3 := by
  have one : Fits w 1 := (layout.slots_fit width).of_le j.pos
  have eq := (readLabel width labels (left j)).equal (readLabel width labels (right j)) one
  simp only [Fin.val_inj] at eq
  refine Evaluates.select (t₂ := 1) (r₂ := 1) eq ?_
  split <;> simp only [↓reduceIte, Nat.one_ne_zero] <;>
    exact Evaluates.literal memory (one.of_le (by decide))

/-- Preserving the input prefix preserves the packed child-request data. -/
theorem Layout.Reads.of_prefix {layout : Layout n s M} {input : Inputs n s}
    {old new : Memory M w} (hread : layout.Reads input old)
    (hframe : ∀ a, a.val < layout.base + 4 * n + 3 * s → new a = old a) :
    layout.Reads input new := by
  have keep {a : Fin M} {word : ℕ} (read : (old a).val = word)
      (inside : a.val < layout.base + 4 * n + 3 * s) : (new a).val = word :=
    (congrArg Subtype.val (hframe a inside)).trans read
  refine ⟨fun i => keep (hread.labels i) ?_, fun i => keep (hread.anchors i) ?_,
    fun i => keep (hread.starts i) ?_, fun j => keep (hread.owners j) ?_,
    fun j => keep (hread.ordinals j) ?_, fun j => keep (hread.children j) ?_⟩
  all_goals
    dsimp only [components, Block.cell, Layout.anchors, start,
      owner, ordinal, child]
    omega

/-- The cost includes the active-slot test and all three barriers.
A padding slot becomes a self-pair without any anchor dereference. The layout
leaves room for the padding threshold even when every word is addressable. -/
theorem emit_spec (hP : s ≤ P) (layout : Layout n s M) (input : Inputs n s)
    (bounds : Bounds input) (memory : Memory M w) (width : M ≤ 2 ^ w)
    (reads : layout.Reads input memory) (rule : WriteRule) :
    (emit layout : Program P).FramedSpec rule memory layout.outputs
      ⟨46, 3 + 43 * s, M + 4 * s⟩ (Emitted layout input bounds) := by
  let cols := layout.components
  have first (j : Fin s) : Evaluates memory (.readAt (layout.child j)) (input.child j).val 2 1 := by
    rw [← reads.children]
    exact Evaluates.readAt _ _ (Fin.val_lt_of_le _ width)
  have left := cols.left.write_spec hP (fun _ => Fin.val_lt_of_le _ width) first rule
  have lr : Disjoint (Set.range cols.left.cell) (Set.range cols.right.cell) :=
    Block.cells_disjoint_of_before (by dsimp [cols, Layout.components]; omega)
  have endpoints := left.withFrame.seq
    (post := fun m => (∀ j, (m (layout.components.left.cell j)).val = (input.child j).val) ∧
      ∀ j, (m (layout.components.right.cell j)).val =
      (input.child (bounds.targetSlot j)).val)
    fun {_} h =>
      let data := reads.of_prefix fun a ha => h.1 fun hit =>
        ha.not_ge ((layout.mem_outputs a).mp (.inl (.inl hit))).1
      (cols.right.write_spec hP (fun _ => Fin.val_lt_of_le _ width)
        (right_eval bounds width data) rule).withFrame.map fun {_} result =>
          ⟨fun j => (congrArg Subtype.val (result.1.eqOn lr.symm ⟨j, rfl⟩)).trans (h.2 j), result.2⟩
  have lf : Disjoint (Set.range cols.left.cell) (Set.range cols.flags.cell) :=
    Block.cells_disjoint_of_before (by dsimp [cols, Layout.components]; omega)
  have rf : Disjoint (Set.range cols.right.cell) (Set.range cols.flags.cell) :=
    Block.cells_disjoint_of_before (by dsimp [cols, Layout.components]; omega)
  refine (endpoints.withFrame.seq (right := Set.range cols.flags.cell)
    (lq := ⟨16, 1 + s * 15, M + s * 4⟩) (post := Emitted layout input bounds)
    ?_).mono Set.Subset.rfl ?_ (fun {_} h => h)
  · rintro m ⟨frame, l, r⟩
    have current := reads.of_prefix fun a ha => frame fun hit =>
      ha.not_ge ((layout.mem_outputs a).mp (.inl hit)).1
    refine (cols.flags.write_spec hP (fun _ => Fin.val_lt_of_le _ width)
      (flag_eval bounds width current.labels l r) rule).withFrame.map ?_
    rintro after ⟨kept, flags⟩
    exact ⟨fun j => (congrArg Subtype.val (kept.eqOn lf.symm ⟨j, rfl⟩)).trans (l j),
      fun j => (congrArg Subtype.val (kept.eqOn rf.symm ⟨j, rfl⟩)).trans (r j), flags⟩
  · simp only [Usage.le_iff, Usage.thenDo]
    omega

end Cslib.PRAM.ChildRequests
