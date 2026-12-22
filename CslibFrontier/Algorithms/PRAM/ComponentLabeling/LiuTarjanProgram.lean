/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProposals
import CslibFrontier.Computability.PRAM.Loop
import CslibFrontier.Computability.PRAM.BlockWrite
import CslibFrontier.Computability.PRAM.PointerJump
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Shared-memory implementation of Liu–Tarjan S

The implementation of Algorithm S [LiuTarjan2022] saves the old links, resets
parents to identity, and evaluates successive hook-and-flatten rounds. Each round
scatters proposal minima and makes a fixed number of shortcuts, the
ceiling of the binary logarithm of the vertex count.
The outer loop tests whether any edge still crosses between labels, initially
and after each round. This lets the program stop as soon as every component
has one label, without running a final round to detect unchanged parents.

The scatter operation determines the write rule. Minimum arbitration
publishes directly from the proposal array. `Program.run` charges execution
of supplied code, excluding code generation and instruction storage.

## Main results

* `Workspace.program_spec` gives flat component labels. For `n > 0` vertices,
  *e* extra edge slots and largest component diameter *d* including the old
  links, the cost uses at most `min (2 * Nat.clog 2 n) d` rounds.
  With `MinimumScatter.Backend.crcw` and `r` this round bound, the cost is
  `O((1 + r) (1 + log(n + e)))` steps, `O(n + e + r (n + e + n log n))` work
  and `O(n + e)` local words. The crossing test reduces over all edge slots.
  Its logarithm reduces to `O(1 + log n)` when `e` is polynomial in `n`.
  The initial test is included even for diameter zero.
  The exact bounds are `labelingLimitWithin_time`, `labelingLimitWithin_work`
  and `labelingLimitWithin_space`.
* `Workspace.crcwBackend` includes the empty graph. Its worst-case bound is
  `crcwLimit`, with `2 * n + e` lanes sufficient.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.LiuTarjan

open Algorithms.LiuTarjan Function Relation MinimumScatter

variable {n e M P w extra : ℕ} {graph : ComponentLabeling.Layout n e M}

/-- The old labels and the two proposal columns require linear shared storage. -/
@[expose] def workspaceSize (n e : ℕ) : ℕ := n + 2 * (n + (n + e))

/-- A contiguous workspace following the four input blocks. A scatter backend can
reserve additional words above the proposal columns. Direct scatter needs none. -/
structure Workspace (graph : ComponentLabeling.Layout n e M) (extra : ℕ) where
  /-- Start of the private region. -/
  base : ℕ
  /-- The region fits in shared memory. -/
  fits : base + workspaceSize n e + extra ≤ M
  /-- The parent column is outside scratch. -/
  labelsBefore : graph.labels.base + n ≤ base
  /-- The left edge endpoints are outside scratch. -/
  leftBefore : graph.left.base + e ≤ base
  /-- The right edge endpoints are outside scratch. -/
  rightBefore : graph.right.base + e ≤ base
  /-- The edge flags are outside scratch. -/
  flagsBefore : graph.flags.base + e ≤ base

/-- The saved links and the two proposal columns in the workspace. -/
@[expose] def Workspace.proposalLayout (work : Workspace graph extra) : ProposalLayout n e M where
  graph := graph
  previous := ⟨work.base, by have := work.fits; simp only [workspaceSize] at this; omega⟩
  output :=
    ⟨⟨work.base + n, by have := work.fits; simp only [workspaceSize] at this; omega⟩,
     ⟨work.base + n + (n + (n + e)), by
        have := work.fits
        simp only [workspaceSize] at this
        omega⟩⟩

/-- The allocated region, including any extra storage reserved for scatter. -/
@[expose] def Workspace.scratch (work : Workspace graph extra) : Set (Fin M) :=
  {a | work.base ≤ a.val ∧ a.val < work.base + workspaceSize n e + extra}

/-- A round may change labels and scratch, except for the saved representative links. -/
@[expose] def Workspace.roundCells (work : Workspace graph extra) : Set (Fin M) :=
  Set.range graph.labels.cell ∪ {a | work.base + n ≤ a.val ∧ a ∈ work.scratch}

private theorem Workspace.roundCells_subset (work : Workspace graph extra) :
    work.roundCells ⊆ Set.range graph.labels.cell ∪ work.scratch :=
  Set.union_subset_union_right _ (fun _ h => h.2)

private theorem Workspace.source_lt (work : Workspace graph extra) {a : Fin M}
    (ha : a ∈ work.proposalLayout.sourceCells) : a.val < work.base + n := by
  have lt {k} (b : Block k M) (h : b.base + k ≤ work.base) (i : Fin k) :=
    (b.cell_bounds i).2.trans_le (h.trans (Nat.le_add_right _ n))
  rcases ha with ((((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact lt graph.labels work.labelsBefore v
  · exact (work.proposalLayout.previous.cell_bounds v).2
  · exact lt graph.left work.leftBefore i
  · exact lt graph.right work.rightBefore i
  · exact lt graph.flags work.flagsBefore i

private theorem Workspace.targetsSeparate (work : Workspace graph extra) :
    Disjoint (Set.range work.proposalLayout.output.target.cell)
      work.proposalLayout.sourceCells := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v, rfl⟩ source
  exact (work.source_lt source).not_ge (work.proposalLayout.output.target.cell_bounds v).1

private theorem Workspace.columnsSeparate (work : Workspace graph extra) :
    Disjoint (Set.range work.proposalLayout.output.candidate.cell)
      (Set.range work.proposalLayout.output.target.cell) :=
  (Block.cells_disjoint_of_before le_rfl).symm

/-- Both proposal columns lie in the region available to a hook round. -/
theorem Workspace.outputSubset (work : Workspace graph extra) :
    Set.range work.proposalLayout.output.target.cell ∪
      Set.range work.proposalLayout.output.candidate.cell
      ⊆ work.roundCells := by
  rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> right <;>
    simp only [proposalLayout, Block.cell, scratch, Set.mem_ofPred_eq, workspaceSize] <;> omega

private theorem Workspace.edgeCells_unchanged (work : Workspace graph extra)
    {before after : Memory M w}
    (frame : Modifies (Set.range graph.labels.cell ∪ work.scratch) before after)
    {b : Block e M}
    (beforeWork : b.base + e ≤ work.base)
    (separate : Disjoint (Set.range graph.labels.cell) (Set.range b.cell)) (i : Fin e) :
    after (b.cell i) = before (b.cell i) := by
  apply frame
  rintro (labels | scratch)
  · exact Set.disjoint_left.mp separate labels ⟨i, rfl⟩
  · exact ((b.cell_bounds i).2.trans_le beforeWork).not_ge scratch.1

private theorem Workspace.previous_unchanged (work : Workspace graph extra)
    {before after : Memory M w}
    (frame : Modifies work.roundCells before after) (v : Fin n) :
    after (work.proposalLayout.previous.cell v) = before (work.proposalLayout.previous.cell v) := by
  apply frame
  rintro (⟨i, eq⟩ | scratch)
  · have lt := (graph.labels.cell_bounds i).2.trans_le work.labelsBefore
    exact (eq ▸ lt).not_ge (work.proposalLayout.previous.cell_bounds v).1
  · exact (work.proposalLayout.previous.cell_bounds v).2.not_ge scratch.1

/-- The input blocks must survive writes to the parent column. -/
structure ParentSeparate (graph : ComponentLabeling.Layout n e M) : Prop where
  /-- The left endpoints are read-only. -/
  left : Disjoint (Set.range graph.labels.cell) (Set.range graph.left.cell)
  /-- The right endpoints are read-only. -/
  right : Disjoint (Set.range graph.labels.cell) (Set.range graph.right.cell)
  /-- Edge flags are read-only. -/
  flags : Disjoint (Set.range graph.labels.cell) (Set.range graph.flags.cell)

/-- A parent column before the edge columns is disjoint from each of them. -/
theorem ParentSeparate.ofBefore (graph : ComponentLabeling.Layout n e M)
    (left : graph.labels.base + n ≤ graph.left.base)
    (right : graph.labels.base + n ≤ graph.right.base)
    (flags : graph.labels.base + n ≤ graph.flags.base) : ParentSeparate graph :=
  ⟨Block.cells_disjoint_of_before left, Block.cells_disjoint_of_before right,
    Block.cells_disjoint_of_before flags⟩

private theorem Workspace.readsWithParents (work : Workspace graph extra)
    (separate : ParentSeparate graph) {input : Input n e} {parent next : Fin n → Fin n}
    {before after : Memory M w} (reads : work.proposalLayout.Reads input parent before)
    (frame : Modifies work.roundCells before after)
    (parents : ∀ v, (after (graph.labels.cell v)).val = (next v).val) :
    work.proposalLayout.Reads input next after where
  parent := parents
  previous v := (congrArg Subtype.val (work.previous_unchanged frame v)).trans (reads.previous v)
  left i := (congrArg Subtype.val (work.edgeCells_unchanged (frame.mono work.roundCells_subset)
    work.leftBefore separate.left i)).trans (reads.left i)
  right i := (congrArg Subtype.val (work.edgeCells_unchanged (frame.mono work.roundCells_subset)
    work.rightBefore separate.right i)).trans (reads.right i)
  enabled i := (congrArg Subtype.val (work.edgeCells_unchanged (frame.mono work.roundCells_subset)
    work.flagsBefore separate.flags i)).trans (reads.enabled i)

private def Input.decode (graph : ComponentLabeling.Layout n e M) (memory : Memory M w)
    (old : Fin n → Fin n) (valid : graph.ValidEdges memory) : Input n e where
  previous := old
  left i := ⟨(memory (graph.left.cell i)).val, (valid i).1⟩
  right i := ⟨(memory (graph.right.cell i)).val, (valid i).2.1⟩
  enabled i := decide ((memory (graph.flags.cell i)).val = 1)

private def Workspace.initialize (work : Workspace graph extra) : Program P :=
  (Program.stage (work.proposalLayout.previous.write fun v => .readAt (graph.labels.cell v))).seq
    (Program.stage (graph.labels.write fun v => .literal v.val))

private def setupLimit (n M : ℕ) : Usage :=
  (⟨5, 1 + n * 4, M + n * 2⟩ : Usage).thenDo ⟨4, 1 + n * 3, M + n * 2⟩

private theorem Workspace.initialize_spec (work : Workspace graph extra) (lanes : n ≤ P)
    (separate : ParentSeparate graph) {memory : Memory M w} (width : M ≤ 2 ^ w)
    {old : Fin n → Fin n} (labels : ∀ v, (memory (graph.labels.cell v)).val = (old v).val)
    (valid : graph.ValidEdges memory) (rule : WriteRule) :
    (work.initialize : Program P).FramedSpec rule memory
      (Set.range graph.labels.cell ∪ work.scratch) (setupLimit n M)
      (work.proposalLayout.Reads (Input.decode graph memory old valid) id) := by
  have save := work.proposalLayout.previous.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (fun v => Evaluates.readAt memory (graph.labels.cell v) (Fin.val_lt_of_le _ width)) rule
  have reset (m : Memory M w) := graph.labels.write_spec lanes
    (fun _ => Fin.val_lt_of_le _ width) (fun v =>
      Evaluates.literal m (Fin.val_lt_of_le v (graph.labels.length_le.trans width))) rule
  have saved : Set.range work.proposalLayout.previous.cell ⊆ work.scratch := by
    rintro _ ⟨i, rfl⟩
    simp only [proposalLayout, Block.cell, scratch, Set.mem_ofPred_eq, workspaceSize]
    omega
  have both := save.seq (post := fun m => (∀ v, (m (graph.labels.cell v)).val = v.val) ∧
      ∀ v, (m (work.proposalLayout.previous.cell v)).val = (old v).val)
    fun {m} links => (reset m).withFrame.map fun {_} h => ⟨h.2, fun v =>
      (congrArg Subtype.val (work.previous_unchanged (h.1.mono Set.subset_union_left) v)).trans
        ((links v).trans (labels v))⟩
  refine (both.mono (Set.union_subset (saved.trans Set.subset_union_right)
    Set.subset_union_left) le_rfl (fun {_} h => h)).withFrame.map ?_
  rintro after ⟨frame, parents, previous⟩
  refine ⟨parents, previous,
    fun i => congrArg Subtype.val (work.edgeCells_unchanged frame work.leftBefore separate.left i),
    fun i => congrArg Subtype.val
      (work.edgeCells_unchanged frame work.rightBefore separate.right i),
    ?_⟩
  intro i
  refine (congrArg Subtype.val
    (work.edgeCells_unchanged frame work.flagsBefore separate.flags i)).trans ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (valid i).2.2 with h | h <;> simp [Input.decode, h]

private def Workspace.roundCode (work : Workspace graph extra) (scatter : Program P) : Program P :=
  (work.proposalLayout.emit.seq scatter).seq
    (graph.labels.pointerJump (Nat.clog 2 n))

private def roundLimit (n e M : ℕ) (scatter : Usage) : Usage :=
  ((emitLimit n e M).thenDo scatter).thenDo (pointerJumpLimit n M (Nat.clog 2 n))

private theorem Workspace.roundCode_spec (work : Workspace graph extra)
    (lanes : n + (n + e) ≤ P) (separate : ParentSeparate graph) {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : work.proposalLayout.Reads input parent memory)
    (h : ParentInvariant input.Edge parent) {rule : WriteRule}
    (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells
      rule P w) :
    (work.roundCode scatter.code).FramedSpec rule memory work.roundCells
      (roundLimit n e M scatter.limit)
      (work.proposalLayout.Reads input (round input.Edge parent)) := by
  have emit := work.proposalLayout.emit_spec lanes width reads
    work.targetsSeparate work.columnsSeparate rule
  have hooked := emit.seqWithin work.outputSubset fun {_} proposals =>
    scatter.correct width (work.proposalLayout.sentinel_fits width) proposals
      (fun v => ⟨_, input.covered parent v⟩)
  have vertices : n ≤ P := (Nat.le_add_right _ _).trans lanes
  have result := hooked.seq fun {m} minima =>
    graph.labels.pointerJump_spec vertices m width (hook input.Edge parent) (fun v => by
      obtain ⟨_, read, least⟩ := minima.minimum v
      exact read.trans (congrArg Fin.val (input.minimum_eq_hook h.decreases least)))
      rule (Nat.clog 2 n)
  rw [round, shortcut_iterate]
  exact result.withFrame.mono (Set.union_subset Set.Subset.rfl Set.subset_union_left) le_rfl
    fun {_} post => work.readsWithParents separate reads
      (post.1.mono (Set.union_subset Set.Subset.rfl Set.subset_union_left)) post.2

private def Workspace.crossingScratch (work : Workspace graph extra) (positive : 0 < n) :
    Block (2 ^ (n + e).log2) M :=
  ⟨work.base + n, by
    have capacity := work.fits
    have pad := Nat.log2_self_le (show n + e ≠ 0 by omega)
    unfold workspaceSize at capacity
    omega⟩

private def Workspace.crossingRoot (work : Workspace graph extra) (positive : 0 < n) : Fin M :=
  (work.crossingScratch positive).cell ⟨0, Nat.two_pow_pos _⟩

private def Workspace.checkCrossing (work : Workspace graph extra) (positive : 0 < n) : Program P :=
  work.proposalLayout.crossingTest (by omega) (work.crossingScratch positive)

private theorem Workspace.checkCrossing_spec (work : Workspace graph extra) (positive : 0 < n)
    (lanes : n + (n + e) ≤ P) (rule : WriteRule)
    {input : Input n e} {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : work.proposalLayout.Reads input parent memory)
    (h : ParentInvariant input.Edge parent) :
    (work.checkCrossing positive : Program P).FramedSpec rule memory work.roundCells
      (crossingLimit n e M) (fun after => work.proposalLayout.Reads input parent after ∧
        ((after (work.crossingRoot positive)).val = 0 ↔
          Setoid.ker parent = EqvGen.setoid input.Edge)) := by
  have slots := Nat.log2_self_le (show n + e ≠ 0 by omega)
  have check := work.proposalLayout.crossingTest_spec (by omega) (work.crossingScratch positive)
    (slots.trans ((Nat.le_add_left _ _).trans lanes)) rule width reads
  refine check.withFrame.mono ?_ le_rfl ?_
  · rintro _ ⟨i, rfl⟩
    right
    simp only [crossingScratch, Block.cell, scratch, Set.mem_ofPred_eq, workspaceSize]
    omega
  · rintro out ⟨frame, bit, crossing⟩
    refine ⟨reads.congr ?_, ?_⟩
    · intro a source
      apply frame
      rintro ⟨i, rfl⟩
      exact (work.source_lt source).not_ge ((work.crossingScratch positive).cell_bounds i).1
    · constructor
      · intro zero
        apply ker_eq_of_edges h.connected
        intro a b edge
        by_contra ne
        exact Nat.zero_ne_one (zero.symm.trans (crossing.mpr ⟨a, b, edge, ne⟩))
      · intro same
        have stop := mt crossing.mp fun ⟨a, b, edge, ne⟩ => ne
          (show (Setoid.ker parent).r a b from same.symm ▸ EqvGen.rel a b edge)
        exact (Nat.le_one_iff_eq_zero_or_eq_one.mp bit).resolve_right stop

private def checkGuard (M : ℕ) : Usage := ⟨3, 3, M + 1⟩

/-- The cost includes initialization, the initial crossing test and a crossing
test after each hook-and-flatten round. -/
def labelingLimitWithin (n e M : ℕ) (scatter : Usage) (rounds : ℕ) : Usage :=
  ((setupLimit n M).thenDo (crossingLimit n e M)).thenDo
    ((checkGuard M).loopLimit ((roundLimit n e M scatter).thenDo (crossingLimit n e M)) rounds)

/-- The bound is monotone in the number of rounds. -/
private theorem labelingLimitWithin_mono {scatter : Usage} {rounds more : ℕ} (le : rounds ≤ more) :
    labelingLimitWithin n e M scatter rounds ≤ labelingLimitWithin n e M scatter more := by
  unfold labelingLimitWithin
  gcongr

/-- Worst-case bound for the checked hook-and-flatten loop. -/
@[expose] def labelingLimit (n e M : ℕ) (scatter : Usage) : Usage :=
  labelingLimitWithin n e M scatter (2 * Nat.clog 2 n)

/-- Resource bound for the minimum-combining implementation. -/
@[expose] def crcwLimit (n e M : ℕ) : Usage :=
  labelingLimit n e M (MinimumScatter.limit (n + (n + e)) M)

/-- The loop saves the representative edges and checks for crossings initially and
after each round. Its fuel suffices for the worst case. -/
def Workspace.program (work : Workspace graph extra) (positive : 0 < n)
    (scatter : Program P) : Program P :=
  let check : Program P := work.checkCrossing positive
  let guard := Expr.readAt (work.crossingRoot positive)
  (work.initialize.seq check).seq
    (.whileWithin (2 * Nat.clog 2 n) guard ((work.roundCode scatter).seq check))

/-- The program returns flat labels with a resource bound for the smaller
of the maximum component diameter and the logarithmic round bound. The
diameter includes both the incoming links and enabled explicit edges.
The incoming links can be any map on the vertices. -/
theorem Workspace.program_spec (work : Workspace graph extra) (positive : 0 < n)
    (lanes : n + (n + e) ≤ P) (separate : ParentSeparate graph) {memory : Memory M w}
    (width : M ≤ 2 ^ w) {old : Fin n → Fin n}
    (labels : ∀ v, (memory (graph.labels.cell v)).val = (old v).val)
    (valid : graph.ValidEdges memory)
    {rule : WriteRule} (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels
      work.roundCells rule P w) :
    let edge := fun a b => old a = b ∨ graph.EnabledEdge memory a b
    let rounds := min (2 * Nat.clog 2 n) (maxComponentDiameter edge)
    (work.program positive scatter.code).FramedSpec rule memory
      (Set.range graph.labels.cell ∪ work.scratch) (labelingLimitWithin n e M scatter.limit rounds)
      (fun out => ∃ next, graph.ReadsFlatLabels out next ∧
        Setoid.ker next = EqvGen.setoid edge) := by
  let input := Input.decode graph memory old valid
  have edge : input.Edge = (fun a b => old a = b ∨ graph.EnabledEdge memory a b) :=
    input.edge_eq graph memory (fun _ => rfl) (fun _ => rfl) (fun _ => decide_eq_true_iff)
  let rounds := min (2 * Nat.clog 2 n) (maxComponentDiameter input.Edge)
  let parents (i : ℕ) := (round input.Edge)^[i] id
  let test := work.crossingRoot positive
  let state (k : ℕ) (mem : Memory M w) := k ≤ rounds ∧
    work.proposalLayout.Reads input (parents (rounds - k)) mem ∧
    ((mem test).val = 0 ↔ Setoid.ker (parents (rounds - k)) = EqvGen.setoid input.Edge)
  have initial : ParentInvariant input.Edge id := ⟨fun _ => le_rfl, EqvGen.refl⟩
  have stop ⦃mem⦄ (inv : state 0 mem) : (mem test).val = 0 := by
    apply inv.2.2.mpr
    rw [Nat.sub_zero]
    unfold rounds
    rcases min_choice (2 * Nat.clog 2 n) (maxComponentDiameter input.Edge) with h | h <;> rw [h]
    · exact round_iterate_ker initial
    · exact round_iterate_ker_of_diameter input.Edge _ le_rfl
  have step ⦃k mem⦄ (inv : state (k + 1) mem) (_ : (mem test).val ≠ 0) :
      ((work.roundCode scatter.code).seq (work.checkCrossing positive)).FramedSpec
        rule mem work.roundCells ((roundLimit n e M scatter.limit).thenDo (crossingLimit n e M))
        (state k) := by
    have current := round_iterate_invariant initial (rounds - (k + 1))
    have le := inv.1
    have later : rounds - k = rounds - (k + 1) + 1 := by omega
    refine ((work.roundCode_spec lanes separate width inv.2.1 current scatter).seqWithin
      Set.Subset.rfl (fun {_} h => work.checkCrossing_spec positive lanes rule width h
        current.round)).map ?_
    intro out post
    refine ⟨Nat.le_of_succ_le le, ?_⟩
    simpa only [parents, later, iterate_succ_apply'] using post
  have started := (work.initialize_spec ((Nat.le_add_right _ _).trans lanes) separate
    width labels valid rule).seq (fun {_} h =>
      work.checkCrossing_spec positive lanes rule width h initial)
  have composed := started.seq fun {mem} post =>
    Program.FramedSpec.whileRead (Invariant := state) test (test.val_lt_of_le width)
      stop step (k := rounds) (min_le_left _ _) (by
        refine ⟨le_rfl, ?_⟩
        simpa only [parents, Nat.sub_self, iterate_zero, id_eq] using post)
  refine composed.mono (Set.union_subset (Set.union_subset Set.Subset.rfl work.roundCells_subset)
    work.roundCells_subset) ?_ ?_
  · rw [← edge]
    exact le_rfl
  · rintro out ⟨k, ⟨_, reads, criterion⟩, stopped⟩
    exact ⟨_, ⟨reads.parent, round_iterate_flat (edge := input.Edge) (parent := id)
      (fun _ => rfl) (rounds - k)⟩, (criterion.mp stopped).trans (congrArg EqvGen.setoid edge)⟩

/-- Each round includes one scatter, a sequence of shortcuts and a crossing test.
The fixed cost includes initialization, the initial crossing test and the last guard. -/
theorem labelingLimitWithin_time (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).time =
      48 + 8 * (n + e).log2 + rounds *
        (85 + scatter.time + Nat.clog 2 n * 8 + 8 * (n + e).log2) := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, pointerJumpLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  ring

/-- Work charges only active lanes, even when a larger processor pool is available. -/
theorem labelingLimitWithin_work (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).work =
      6 + 7 * n + 44 * (n + e) + rounds *
        (6 + 44 * (n + (n + e)) + scatter.work + Nat.clog 2 n * (1 + 7 * n) + 44 * (n + e)) := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, pointerJumpLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  ring

/-- Shared memory and the largest set of simultaneously live lane words. -/
theorem labelingLimitWithin_space (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).liveWords =
      max (M + max 1 (max (4 * (n + (n + e))) (5 * (n + e)))) scatter.liveWords := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, pointerJumpLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  omega

/-- A minimum-scatter program suffices for component labeling. Empty graphs
use the empty program. The other cases run the bounded crossing-test loop. -/
def Workspace.backend (work : Workspace graph extra) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) {rule : WriteRule}
    (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells
      rule P w) : ComponentLabeling.Backend graph work.scratch rule P w where
  code := if empty : n = 0 then .skip
    else work.program (Nat.pos_of_ne_zero empty) scatter.code
  limit := labelingLimit n e M scatter.limit
  correct := by
    intro memory old width labels valid
    by_cases empty : n = 0
    · rw [dite_eq_left empty]
      subst n
      refine ⟨_, Program.run_skip _ _, Modifies.refl _ _, ?_, old, labels, ?_⟩
      · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
        rw [labelingLimit, labelingLimitWithin_space]
        exact (Nat.le_add_right _ _).trans (le_max_left _ _)
      · apply Setoid.ext
        intro a
        exact Fin.elim0 a
    · rw [dite_eq_right empty]
      exact (work.program_spec (Nat.pos_of_ne_zero empty) lanes separate width
        labels.1 valid scatter).mono Set.Subset.rfl
          (labelingLimitWithin_mono (min_le_left _ _)) (fun {_} h => h)

/-- The worst-case resource bound uses the cost of the supplied scatter. -/
theorem Workspace.backend_limit (work : Workspace graph extra) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) {rule : WriteRule}
    (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells
      rule P w) :
    (work.backend lanes separate scatter).limit = labelingLimit n e M scatter.limit := by
  simp only [Workspace.backend]

/-- Minimum-combining component labeling for an arbitrary initial partition.
Even disabled slots must hold vertex IDs, so the empty graph requires `e = 0`. -/
def Workspace.crcwBackend (work : Workspace graph 0) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) : ComponentLabeling.Backend graph work.scratch .minCrcw P w :=
  work.backend lanes separate
    (.crcw work.proposalLayout.output graph.labels lanes Set.subset_union_left)

/-- The bound includes initialization and the worst-case number of rounds. -/
theorem Workspace.crcwBackend_limit (work : Workspace graph 0) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) :
    (work.crcwBackend (w := w) lanes separate).limit = crcwLimit n e M := by
  rw [Workspace.crcwBackend, Workspace.backend_limit, crcwLimit]
  exact congrArg (labelingLimit n e M) (MinimumScatter.Backend.crcw_limit _ _ _ _)

-- Two enabled copies of 0 → 1 and a disabled edge 1 → 2 leave vertex 2 isolated.
private def flagged : ComponentLabeling.Layout 3 3 33 :=
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩⟩

private def flaggedMemory : Memory 33 6 :=
  let words := #[0, 1, 2, 0, 0, 1, 1, 1, 2, 1, 1, 0]
  fun i => ⟨(words[i.val]?.getD 0) % 64, Nat.mod_lt _ (by decide)⟩

private def flaggedWork : Workspace flagged 0 :=
  ⟨12, by decide, by decide, by decide, by decide, by decide⟩

private example :
    let backend := flaggedWork.crcwBackend (P := 9) (w := 6) (by decide)
      (.ofBefore flagged (by decide) (by decide) (by decide))
    backend.code.FramedSpec .minCrcw flaggedMemory
      (Set.range flagged.labels.cell ∪ flaggedWork.scratch) backend.limit
      (fun m => ∃ next, flagged.ReadsFlatLabels m next ∧ next 0 = next 1 ∧ next 0 ≠ next 2) := by
  intro backend
  have initial : flagged.ReadsFlatLabels flaggedMemory id := by
    unfold Layout.ReadsFlatLabels
    decide
  have valid : flagged.ValidEdges flaggedMemory := by unfold Layout.ValidEdges; decide
  refine (backend.correct (by decide) initial valid).map ?_
  rintro m ⟨next, reads, same⟩
  have isolated : Setoid.ker next ≤ Setoid.ker (fun i : Fin 3 => decide (i = 2)) := by
    rw [same]
    apply Setoid.eqvGen_le
    change ∀ i j : Fin 3, i = j ∨ flagged.EnabledEdge flaggedMemory i j →
      decide (i = 2) = decide (j = 2)
    unfold Layout.EnabledEdge
    decide
  refine ⟨next, reads, ?_, fun eq => Bool.false_ne_true (isolated eq)⟩
  change (Setoid.ker next).r 0 1
  rw [same]
  exact EqvGen.rel _ _ (.inr ⟨0, rfl, rfl, rfl⟩)

end Cslib.PRAM.ComponentLabeling.LiuTarjan
