/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling
public import CslibFrontier.Algorithms.Lean.LiuTarjan
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.MinimumScatter
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.OrReduction
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# From flagged edges to Liu–Tarjan hook proposals

The old representatives are retained as extra edges, while S starts with
identity parents. Every vertex submits its current parent as a default.
One additional lane per enabled edge offers the smaller endpoint parent to
the larger. The opposite proposal cannot decrease its target's parent and
can be omitted without changing the result of parent-connect.

## Main results

* `Input.minimum_eq_hook` identifies the minimum at each vertex with its new parent.
  `ProposalLayout.emit_spec` produces the two proposal columns in at most 46 steps.
* `ProposalLayout.crossingTest_spec` detects a crossing in `O(log(n + e + 1))` steps.
  Both programs take `O(n + e + 1)` work for *n* vertices and *e* extra edge slots.
  The exact bounds are `emitLimit` and `crossingLimit`.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.LiuTarjan

open Algorithms.LiuTarjan MinimumScatter Relation

variable {n e M w : ℕ}

/-- The old partition and the flagged edges passed to one labeling call. -/
structure Input (n e : ℕ) where
  /-- Saved old representative at each vertex. -/
  previous : Fin n → Fin n
  /-- First endpoint of an edge record. -/
  left : Fin e → Fin n
  /-- Second endpoint of an edge record. -/
  right : Fin e → Fin n
  /-- Whether to include the edge record. -/
  enabled : Fin e → Bool

/-- The first endpoint of a representative link or an explicit edge. -/
private def Input.source (input : Input n e) : Fin (n + e) → Fin n :=
  Fin.addCases id input.left

/-- The second endpoint of a representative link or an explicit edge. -/
private def Input.target (input : Input n e) : Fin (n + e) → Fin n :=
  Fin.addCases input.previous input.right

/-- Representative links are always active. -/
private def Input.active (input : Input n e) : Fin (n + e) → Bool :=
  Fin.addCases (fun _ => true) input.enabled

/-- Directed edge occurrences before taking the undirected equivalence closure. -/
def Input.Edge (input : Input n e) (a b : Fin n) : Prop :=
  ∃ i, input.active i = true ∧ input.source i = a ∧ input.target i = b

/-- The input enumerates every previous representative link and every enabled edge. -/
private theorem Input.edge_iff (input : Input n e) (a b : Fin n) :
    input.Edge a b ↔ input.previous a = b ∨
      ∃ i, input.enabled i = true ∧ input.left i = a ∧ input.right i = b := by
  constructor
  · rintro ⟨i, h⟩
    revert h
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Input.active, Input.source, Input.target, Fin.addCases_left, id_eq, true_and]
      rintro ⟨rfl, h⟩
      exact .inl h
    · simp only [Input.active, Input.source, Input.target, Fin.addCases_right]
      exact fun h => .inr ⟨j, h⟩
  · rintro (h | ⟨i, active, left, right⟩)
    · exact ⟨a.castAdd e, by simp [Input.active, Input.source, Input.target, h]⟩
    · exact ⟨i.natAdd n, by simp [Input.active, Input.source, Input.target, active, left, right]⟩

/-- Emit the downward proposal on each enabled edge. -/
private def Input.edgeProposal (input : Input n e) (parent : Fin n → Fin n)
    (i : Fin (n + e)) : Option (Proposal n) :=
  if input.active i then
    let a := parent (input.source i)
    let b := parent (input.target i)
    some ⟨max a b, min a b⟩
  else none

/-- One default per vertex followed by one proposal per edge slot. -/
def Input.proposals (input : Input n e) (parent : Fin n → Fin n) :
    Fin (n + (n + e)) → Option (Proposal n) :=
  Fin.addCases (fun v => some ⟨v, parent v⟩) (input.edgeProposal parent)

/-- There is a default proposal for every vertex, even when it has no edges. -/
theorem Input.covered (input : Input n e) (parent : Fin n → Fin n) (v : Fin n) :
    parent v ∈ values (input.proposals parent) v :=
  ⟨v.castAdd (n + e), by simp [Input.proposals]⟩

private theorem Input.validProposal (input : Input n e) (parent : Fin n → Fin n)
    {v c : Fin n} (h : c ∈ values (input.proposals parent) v) :
    c = parent v ∨ Proposes input.Edge parent v c := by
  obtain ⟨i, h⟩ := h
  revert h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro h
    simp only [Input.proposals, Fin.addCases_left, Option.some.injEq, Proposal.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl rfl
  · intro h
    simp only [Input.proposals, Fin.addCases_right, Input.edgeProposal] at h
    split at h
    next active =>
      have edge : input.Edge (input.source j) (input.target j) := ⟨j, active, rfl, rfl⟩
      simp only [Option.some.injEq, Proposal.mk.injEq] at h
      by_cases le : parent (input.source j) ≤ parent (input.target j)
      · rw [max_eq_right le, min_eq_left le] at h
        exact .inr ⟨_, _, .inr edge, h.1, h.2⟩
      · have reverse := le_of_not_ge le
        rw [max_eq_left reverse, min_eq_right reverse] at h
        exact .inr ⟨_, _, .inl edge, h.1, h.2⟩
    next => cases h

private theorem Input.proposal_of_lower (input : Input n e) {parent : Fin n → Fin n}
    {v c : Fin n} (proposes : Proposes input.Edge parent v c) (le : c ≤ v) :
    c ∈ values (input.proposals parent) v := by
  obtain ⟨a, b, ab, ha, hb⟩ := proposes
  rcases ab with ⟨i, active, left, right⟩ | ⟨i, active, left, right⟩
  · exact ⟨i.natAdd n, by
      simp [Input.proposals, Input.edgeProposal, active, left, right, ha, hb,
        max_eq_left le, min_eq_right le]⟩
  · exact ⟨i.natAdd n, by
      simp [Input.proposals, Input.edgeProposal, active, left, right, ha, hb,
        max_eq_right le, min_eq_left le]⟩

/-- The default and downward edge proposals implement the full Liu–Tarjan
hook under minimum arbitration. This identity applies to either scatter backend. -/
theorem Input.minimum_eq_hook (input : Input n e) {parent : Fin n → Fin n}
    (decreases : ∀ v, parent v ≤ v) {v c : Fin n}
    (least : IsLeast (values (input.proposals parent) v) c) : c = hook input.Edge parent v := by
  have full := hook_isLeast input.Edge parent v
  refine le_antisymm ?_ (full.2 (input.validProposal parent least.1))
  rcases full.1 with eq | proposes
  · exact eq ▸ least.2 (input.covered parent v)
  · exact least.2 (input.proposal_of_lower proposes
      ((hook_le_parent _ _ _).trans (decreases v)))

/-- The edge fields of the admitted backend input, including links from the
old labeling, are the edge relation used by the algorithm. -/
theorem Input.edge_eq (input : Input n e) (layout : ComponentLabeling.Layout n e M)
    (memory : Memory M w)
    (left : ∀ i, (memory (layout.left.cell i)).val = (input.left i).val)
    (right : ∀ i, (memory (layout.right.cell i)).val = (input.right i).val)
    (enabled : ∀ i, input.enabled i = true ↔ (memory (layout.flags.cell i)).val = 1) :
    input.Edge = fun a b => input.previous a = b ∨ layout.EnabledEdge memory a b := by
  funext a b
  apply propext
  rw [input.edge_iff]
  unfold ComponentLabeling.Layout.EnabledEdge
  simp only [left, right, ← enabled, Fin.val_inj]

/-- Blocks read by proposal generation and the two destination columns it fills. -/
structure ProposalLayout (n e M : ℕ) where
  /-- The current parents and original edge records. -/
  graph : ComponentLabeling.Layout n e M
  /-- Snapshot of the representative links at entry to the labeling call. -/
  previous : Block n M
  /-- Slots for the default proposals and all edge proposals. -/
  output : Columns (n + (n + e)) M

/-- The words that proposal generation needs to read. -/
@[expose] def ProposalLayout.sourceCells (layout : ProposalLayout n e M) : Set (Fin M) :=
  Set.range layout.graph.labels.cell ∪ Set.range layout.previous.cell ∪
    Set.range layout.graph.left.cell ∪ Set.range layout.graph.right.cell ∪
    Set.range layout.graph.flags.cell

/-- Interpretation of the read-only blocks of proposal generation. -/
structure ProposalLayout.Reads (layout : ProposalLayout n e M) (input : Input n e)
    (parent : Fin n → Fin n) (memory : Memory M w) : Prop where
  /-- Current parent links. -/
  parent (v : Fin n) : (memory (layout.graph.labels.cell v)).val = (parent v).val
  /-- Links of the original representative map. -/
  previous (v : Fin n) : (memory (layout.previous.cell v)).val = (input.previous v).val
  /-- Left endpoints of edge records. -/
  left (i : Fin e) : (memory (layout.graph.left.cell i)).val = (input.left i).val
  /-- Right endpoints of edge records. -/
  right (i : Fin e) : (memory (layout.graph.right.cell i)).val = (input.right i).val
  /-- Active edge flags. -/
  enabled (i : Fin e) : (memory (layout.graph.flags.cell i)).val = (input.enabled i).toNat

/-- Input decoding is unchanged when all the source cells are preserved. -/
theorem ProposalLayout.Reads.congr {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {before after : Memory M w}
    (reads : layout.Reads input parent before)
    (preserved : ∀ a ∈ layout.sourceCells, after a = before a) :
    layout.Reads input parent after where
  parent v := by rw [preserved _ (.inl (.inl (.inl (.inl ⟨v, rfl⟩))))]; exact reads.parent v
  previous v := by rw [preserved _ (.inl (.inl (.inl (.inr ⟨v, rfl⟩))))]; exact reads.previous v
  left i := by rw [preserved _ (.inl (.inl (.inr ⟨i, rfl⟩)))]; exact reads.left i
  right i := by rw [preserved _ (.inl (.inr ⟨i, rfl⟩))]; exact reads.right i
  enabled i := by rw [preserved _ (.inr ⟨i, rfl⟩)]; exact reads.enabled i

private def ProposalLayout.sourceParent (layout : ProposalLayout n e M) : Fin (n + e) → Expr :=
  Fin.addCases (fun v => .readAt (layout.graph.labels.cell v))
    (fun i => .readIndexed layout.graph.labels.base (.readAt (layout.graph.left.cell i)))

private def ProposalLayout.targetParent (layout : ProposalLayout n e M) : Fin (n + e) → Expr :=
  Fin.addCases
    (fun v => .readIndexed layout.graph.labels.base (.readAt (layout.previous.cell v)))
    (fun i => .readIndexed layout.graph.labels.base (.readAt (layout.graph.right.cell i)))

private def ProposalLayout.activeFlag (layout : ProposalLayout n e M) : Fin (n + e) → Expr :=
  Fin.addCases (fun _ => .literal 1) (fun i => .readAt (layout.graph.flags.cell i))

private theorem eval_parentAt {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory) {address : Fin M} {v : Fin n}
    (index : (memory address).val = v.val) :
    Evaluates memory (.readIndexed layout.graph.labels.base (.readAt address))
      (parent v).val 5 2 := by
  rw [← reads.parent v]
  exact (Evaluates.readAt memory address (address.val_lt_of_le width)).readIndexed
    (congrArg (layout.graph.labels.base + ·) index.symm) (Fin.val_lt_of_le _ width)

private theorem sourceParent_eval {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory) (i : Fin (n + e)) :
    Evaluates memory (layout.sourceParent i) (parent (input.source i)).val 5 2 := by
  refine Fin.addCases (fun v => ?_) (fun j => ?_) i
  · simp only [ProposalLayout.sourceParent, Input.source, Fin.addCases_left, id_eq]
    rw [← reads.parent v]
    exact (Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)).mono (by decide) (by decide)
  · simpa only [ProposalLayout.sourceParent, Input.source, Fin.addCases_right] using
      eval_parentAt width reads (reads.left j)

private theorem targetParent_eval {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory) (i : Fin (n + e)) :
    Evaluates memory (layout.targetParent i) (parent (input.target i)).val 5 2 := by
  refine Fin.addCases (fun v => ?_) (fun j => ?_) i
  · simpa only [ProposalLayout.targetParent, Input.target, Fin.addCases_left] using
      eval_parentAt width reads (reads.previous v)
  · simpa only [ProposalLayout.targetParent, Input.target, Fin.addCases_right] using
      eval_parentAt width reads (reads.right j)

private theorem activeFlag_eval {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w}
    (width : M ≤ 2 ^ w) (one : WordRAM.Fits w 1)
    (reads : layout.Reads input parent memory) (i : Fin (n + e)) :
    Evaluates memory (layout.activeFlag i) (input.active i).toNat 2 1 := by
  refine Fin.addCases (fun v => ?_) (fun j => ?_) i
  · simp only [ProposalLayout.activeFlag, Input.active, Fin.addCases_left]
    exact (Evaluates.literal memory one).mono (by decide) le_rfl
  · simp only [ProposalLayout.activeFlag, Input.active, Fin.addCases_right]
    rw [← reads.enabled j]
    exact Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)

private inductive Field where
  | target
  | candidate

private def Field.word (field : Field) (p : Proposal n) : ℕ :=
  match field with
  | .target => p.target.val
  | .candidate => p.candidate.val

private def Field.block (field : Field) (columns : Columns (n + (n + e)) M) :
    Block (n + (n + e)) M :=
  match field with
  | .target => columns.target
  | .candidate => columns.candidate

private def Field.choose (field : Field) (a b : Expr) : Expr :=
  match field with
  | .target => .select (.less a b) b a
  | .candidate => .select (.less a b) a b

private theorem Field.choose_eval (field : Field) {memory : Memory M w}
    {a b : Expr} {v u : Fin n}
    (ha : Evaluates memory a v.val 5 2) (hb : Evaluates memory b u.val 5 2) :
    Evaluates memory (field.choose a b) (field.word ⟨max v u, min v u⟩) 17 3 := by
  have test := Evaluates.less ha hb
  cases field <;> apply Evaluates.select (t₂ := 5) (r₂ := 2) test <;> by_cases h : v < u
  · simpa [h, Field.word, max_eq_right h.le] using hb
  · simpa [h, Field.word, max_eq_left (le_of_not_gt h)] using ha
  · simpa [h, Field.word, min_eq_left h.le] using ha
  · simpa [h, Field.word, min_eq_right (le_of_not_gt h)] using hb

private def ProposalLayout.emitWord (layout : ProposalLayout n e M) (field : Field) :
    Fin (n + (n + e)) → Expr :=
  Fin.addCases (fun v => match field with
    | .target => .literal v.val
    | .candidate => .readAt (layout.graph.labels.cell v))
    (fun i => .select (layout.activeFlag i)
      (field.choose (layout.sourceParent i) (layout.targetParent i)) (.literal n))

/-- The enlarged target column leaves room for the disabled-slot index `n`,
even when every addressable word belongs to the shared memory. -/
theorem ProposalLayout.sentinel_fits (layout : ProposalLayout n e M) (width : M ≤ 2 ^ w) :
    WordRAM.Fits w n := by
  change n < 2 ^ w
  have := layout.output.target.length_le.trans width
  have := Nat.two_pow_pos w
  omega

private theorem emitWord_eval (layout : ProposalLayout n e M) (field : Field)
    {input : Input n e} {parent : Fin n → Fin n} {memory : Memory M w}
    (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory) (i : Fin (n + (n + e))) :
    Evaluates memory (layout.emitWord field i)
      (((input.proposals parent i).map field.word).getD n) 20 3 := by
  have positive : 0 < n := Fin.pos (Fin.addCases id input.source i)
  have nFits := layout.sentinel_fits width
  have one := nFits.of_le positive
  refine Fin.addCases (fun v => ?_) (fun j => ?_) i
  · simp only [ProposalLayout.emitWord, Input.proposals, Fin.addCases_left,
      Option.map_some, Option.getD_some]
    cases field with
    | target =>
      exact (Evaluates.literal memory (nFits.of_le v.isLt.le)).mono (by decide) (by decide)
    | candidate =>
      simp only [Field.word, ← reads.parent v]
      exact (Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)).mono (by decide) (by decide)
  · simp only [ProposalLayout.emitWord, Input.proposals, Fin.addCases_right]
    have test := activeFlag_eval width one reads j
    apply Evaluates.select (t₂ := 17) (r₂ := 3) test
    cases active : input.active j with
    | false =>
      simpa [Input.edgeProposal, active] using
        (Evaluates.literal memory nFits).mono (show 1 ≤ 17 by decide) (show 1 ≤ 3 by decide)
    | true =>
      simpa [Input.edgeProposal, active] using
        field.choose_eval (sourceParent_eval width reads j) (targetParent_eval width reads j)

private def ProposalLayout.emitField (layout : ProposalLayout n e M) (field : Field)
    {P : ℕ} : Program P :=
  .stage ((field.block layout.output).write (layout.emitWord field))

private def emitFieldLimit (slots M : ℕ) : Usage :=
  ⟨23, 1 + slots * 22, M + slots * 4⟩

private theorem emitField_spec (layout : ProposalLayout n e M) (field : Field)
    {P : ℕ} (lanes : n + (n + e) ≤ P) {input : Input n e} {parent : Fin n → Fin n}
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory) (rule : WriteRule) :
    (layout.emitField field : Program P).FramedSpec rule memory
      (Set.range (field.block layout.output).cell) (emitFieldLimit (n + (n + e)) M)
      (fun m => ∀ i, (m ((field.block layout.output).cell i)).val =
        (((input.proposals parent i).map field.word).getD n)) := by
  exact (field.block layout.output).write_spec lanes
    (fun _ => Fin.val_lt_of_le _ width)
    (emitWord_eval layout field width reads) rule

/-- One snapshot stage writes the targets and the next writes the candidates. -/
def ProposalLayout.emit (layout : ProposalLayout n e M) {P : ℕ} : Program P :=
  (layout.emitField .target).seq (layout.emitField .candidate)

/-- The two proposal emission stages use constant time and linear words and work. -/
@[expose] def emitLimit (n e M : ℕ) : Usage :=
  let slots := n + (n + e)
  ⟨46, 2 + slots * 44, M + slots * 4⟩

/-- Proposal emission reads the original parent and edge columns and leaves
the corresponding target/candidate pairs in disjoint output columns. -/
theorem ProposalLayout.emit_spec (layout : ProposalLayout n e M) {P : ℕ}
    (lanes : n + (n + e) ≤ P) {input : Input n e} {parent : Fin n → Fin n}
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    (reads : layout.Reads input parent memory)
    (targetsSeparate : Disjoint (Set.range layout.output.target.cell) layout.sourceCells)
    (columnsSeparate : Disjoint (Set.range layout.output.candidate.cell)
      (Set.range layout.output.target.cell)) (rule : WriteRule) :
    (layout.emit : Program P).FramedSpec rule memory
      (Set.range layout.output.target.cell ∪ Set.range layout.output.candidate.cell)
      (emitLimit n e M) (fun after => layout.output.Reads after (input.proposals parent)) := by
  have first := emitField_spec layout .target lanes width reads rule
  unfold emit
  refine (first.withFrame.seq (right := Set.range layout.output.candidate.cell)
    (lq := emitFieldLimit (n + (n + e)) M) ?_).mono Set.Subset.rfl ?_ (fun {_} h => h)
  · rintro mid ⟨frame, targetWords⟩
    have midReads := reads.congr fun _ ha => frame.eqOn targetsSeparate ha
    refine (emitField_spec layout .candidate lanes width midReads rule).withFrame.map ?_
    rintro m ⟨saved, candidateWords⟩
    constructor
    · intro i
      rw [saved.eqOn columnsSeparate ⟨i, rfl⟩]
      exact targetWords i
    · intro i p hp
      simpa only [hp, Option.map_some, Option.getD_some, Field.word, Field.block] using
        candidateWords i
  · simp only [Usage.le_iff, Usage.thenDo, emitFieldLimit, emitLimit]
    omega

open WordRAM (Fits)

variable {P : ℕ}

private def Input.crosses (input : Input n e) (parent : Fin n → Fin n) (i : Fin (n + e)) : Bool :=
  input.active i && decide (parent (input.source i) ≠ parent (input.target i))

private def ProposalLayout.crossesCode (layout : ProposalLayout n e M) (i : Fin (n + e)) : Expr :=
  .select (layout.activeFlag i)
    (.select (.equal (layout.sourceParent i) (layout.targetParent i)) (.literal 0) (.literal 1))
    (.literal 0)

private theorem crossesCode_eval {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w) (one : Fits w 1)
    (reads : layout.Reads input parent memory) (i : Fin (n + e)) :
    Evaluates memory (layout.crossesCode i) (input.crosses parent i).toNat 16 3 := by
  have flag := activeFlag_eval width one reads i
  have zero := Evaluates.literal memory (one.of_le (Nat.zero_le 1))
  apply Evaluates.select (t₂ := 13) (r₂ := 3) flag
  cases enabled : input.active i with
  | false =>
    simpa [Input.crosses, enabled] using
      zero.mono (show 1 ≤ 13 by decide) (show 1 ≤ 3 by decide)
  | true =>
    simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte]
    have test := Evaluates.equal (sourceParent_eval width reads i)
      (targetParent_eval width reads i) one
    apply Evaluates.select (t₂ := 1) (r₂ := 1) test
    by_cases same : parent (input.source i) = parent (input.target i)
    · simpa [Input.crosses, enabled, same] using zero
    · simpa [Input.crosses, enabled, Fin.val_inj, same] using Evaluates.literal memory one

private def secondEdge (edges offset : ℕ) : ℕ := 2 ^ edges.log2 + offset

private def ProposalLayout.crossingLane (layout : ProposalLayout n e M) (positive : 0 < n + e)
    (i : Fin (2 ^ (n + e).log2)) : Expr :=
  let first := layout.crossesCode (i.castLE (Nat.log2_self_le positive.ne'))
  if h : secondEdge (n + e) i.val < n + e then
    .bin .or first (layout.crossesCode ⟨_, h⟩)
  else first

private def Input.crossingPair (input : Input n e) (parent : Fin n → Fin n) (positive : 0 < n + e)
    (i : Fin (2 ^ (n + e).log2)) : Bool :=
  input.crosses parent (i.castLE (Nat.log2_self_le positive.ne')) ||
    if h : secondEdge (n + e) i.val < n + e then input.crosses parent ⟨_, h⟩ else false

private theorem crossingLane_eval {layout : ProposalLayout n e M} {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : M ≤ 2 ^ w) (one : Fits w 1)
    (reads : layout.Reads input parent memory) (positive : 0 < n + e)
    (i : Fin (2 ^ (n + e).log2)) :
    Evaluates memory (layout.crossingLane positive i) (input.crossingPair parent positive i).toNat
      33 4 := by
  have left := crossesCode_eval width one reads (i.castLE (Nat.log2_self_le positive.ne'))
  unfold ProposalLayout.crossingLane Input.crossingPair
  dsimp only
  split
  next h =>
    have right := crossesCode_eval width one reads ⟨_, h⟩
    have word (a b : Bool) : WordRAM.BinOp.or.eval a.toNat b.toNat = (a || b).toNat :=
      Bool.toNat_or_toNat a b
    rw [← word]
    exact Evaluates.bin left right (by rw [word]; exact one.of_le (Bool.toNat_le _))
  next _ =>
    rw [Bool.or_false]
    exact left.mono (by decide) (by decide)

private theorem Input.exists_crossingPair (input : Input n e) (parent : Fin n → Fin n)
    (positive : 0 < n + e) :
    (∃ i, input.crossingPair parent positive i = true) ↔
      ∃ a b, input.Edge a b ∧ parent a ≠ parent b := by
  let q := 2 ^ (n + e).log2
  have twice : n + e < 2 * q := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact (Nat.log2_lt (Nat.ne_of_gt positive)).mp (Nat.lt_succ_self _)
  have edges : (∃ j, input.crosses parent j = true) ↔
      ∃ a b, input.Edge a b ∧ parent a ≠ parent b := by
    constructor
    · rintro ⟨j, mismatch⟩
      have h := (Bool.and_eq_true_iff.mp mismatch)
      exact ⟨_, _, ⟨j, h.1, rfl, rfl⟩, of_decide_eq_true h.2⟩
    · rintro ⟨_, _, ⟨j, enabled, rfl, rfl⟩, diff⟩
      exact ⟨j, Bool.and_eq_true_iff.mpr ⟨enabled, decide_eq_true diff⟩⟩
  rw [← edges]
  constructor
  · rintro ⟨i, found⟩
    unfold Input.crossingPair at found
    rcases Bool.or_eq_true_iff.mp found with first | second
    · exact ⟨_, first⟩
    · split at second
      next => exact ⟨_, second⟩
      next => cases second
  · rintro ⟨j, diff⟩
    by_cases first : j.val < q
    · refine ⟨⟨j.val, first⟩, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
      exact diff
    · let i : Fin q := ⟨j.val - q, by have := j.isLt; omega⟩
      have src : secondEdge (n + e) i.val = j.val := by
        change q + (j.val - q) = j.val
        omega
      refine ⟨i, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
      rw [dite_eq_left (show secondEdge (n + e) i.val < n + e by rw [src]; exact j.isLt)]
      rwa [show (⟨secondEdge (n + e) i.val, _⟩ : Fin (n + e)) = j from Fin.ext src]

/-- Test the current labels on all saved representative links and enabled
edges. One lane covers up to two edges, allowing the reduction to reuse the
proposal workspace and the existing lane pool. -/
def ProposalLayout.crossingTest (layout : ProposalLayout n e M) (positive : 0 < n + e)
    (scratch : Block (2 ^ (n + e).log2) M) : Program P :=
  (Program.stage (scratch.write (layout.crossingLane positive))).seq
    (orReduce (n + e).log2 scratch)

/-- The cost of testing all edge slots includes reduction of the crossing flags. -/
@[expose] def crossingLimit (n e M : ℕ) : Usage :=
  ⟨36 + 8 * (n + e).log2, 1 + 44 * (n + e), M + 5 * (n + e)⟩

/-- The first scratch word is one exactly when some input edge crosses
between different current parent labels. Outside scratch, the final memory
agrees with the initial snapshot. -/
theorem ProposalLayout.crossingTest_spec (layout : ProposalLayout n e M) (positive : 0 < n + e)
    (scratch : Block (2 ^ (n + e).log2) M) (lanes : 2 ^ (n + e).log2 ≤ P)
    (rule : WriteRule) {input : Input n e} {parent : Fin n → Fin n} {memory : Memory M w}
    (width : M ≤ 2 ^ w) (reads : layout.Reads input parent memory) :
    let root := scratch.cell ⟨0, Nat.two_pow_pos _⟩
    (layout.crossingTest positive scratch : Program P).FramedSpec rule memory
      (Set.range scratch.cell) (crossingLimit n e M) (fun after => (after root).val ≤ 1 ∧
        ((after root).val = 1 ↔ ∃ a b, input.Edge a b ∧ parent a ≠ parent b)) := by
  dsimp only
  let q := 2 ^ (n + e).log2
  have qBound : q ≤ n + e := Nat.log2_self_le positive.ne'
  have logBound : (n + e).log2 ≤ q := Nat.lt_two_pow_self.le
  have one := (layout.sentinel_fits width).of_le (Fin.pos (input.source ⟨0, positive⟩))
  have fits := scratch.bounds.trans width
  have start := scratch.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (crossingLane_eval width one reads positive) rule
  unfold crossingTest
  refine (start.seqWithin Set.Subset.rfl
    (lq := ⟨8 * (n + e).log2, 7 * (q - 1) + (n + e).log2, M + 3 * (q / 2)⟩) ?_).mono
    Set.Subset.rfl ?_ (fun {_} h => h)
  · intro mid words
    have bits (i : Fin q) : (mid (scratch.cell i)).val ≤ 1 := by
      rw [words]
      exact Bool.toNat_le _
    have enough := (Nat.div_le_self _ 2).trans lanes
    refine (orReduce_spec scratch mid enough (fun _ => fits) bits rule).map ?_
    rintro m ⟨bit, hit⟩
    refine ⟨bit, hit.trans ?_⟩
    simp only [words, Bool.toNat_eq_one]
    exact input.exists_crossingPair parent positive
  · simp only [Usage.le_iff, Usage.thenDo_time, Usage.thenDo_work, Usage.thenDo_liveWords,
      crossingLimit, q]
    dsimp only [q] at qBound logBound
    omega

end Cslib.PRAM.ComponentLabeling.LiuTarjan
