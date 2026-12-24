/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.BinaryFinish
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.PinnedLeaves
public import CslibFrontier.Computability.PRAM.BlockOr
import CslibFrontier.Computability.PRAM.BlockWrite
import CslibFrontier.Computability.PRAM.IndexedRead

/-!
# Pinned leaves after binary unification

Publish the least marked vertex of each class. Each marked vertex checks
that it won and that its descriptor is a leaf. An OR reduction includes
the old cycle bit. The labels and quotient table remain available for
readback. The pin addresses and mask are parameters of the program.

## Main results

* `PinCheck.program_spec` gives a charged pass preserving the binary result.
* `PinCheck.Result.criterion` identifies acceptance with acyclicity of the
  least quotient and membership of the pins in distinct variable classes.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM FirstOrder
open WordRAM (Fits)

/-- Two views of the same static set. Publication has a lane per vertex,
while the final checks need only one lane per pin. -/
structure Pins (n k : ℕ) where
  /-- The vertex checked by each active lane. -/
  vertex : Fin k ↪ Fin n
  /-- The mask used to initialize the publication. -/
  mark : Fin n → ℕ
  /-- Each mask entry fits in one bit. -/
  bit (v) : mark v ≤ 1
  /-- The mask marks exactly the indicated vertices. -/
  marked (v) : mark v ≠ 0 ↔ ∃ i, vertex i = v

namespace PinCheck

section

variable {n s k M P w : ℕ} {rule : WriteRule}
  (layout : FinishLayout n s M) (pins : Pins n k)

/-- A class may contain at most one pin, and that class must be a leaf. -/
@[expose] def Passes (memory : Memory M w) (labels : Fin n → Fin n) : Prop :=
  ∀ a : Fin k, let v := pins.vertex a
    (memory (layout.round.graph.anchors.cell (labels v))).val = v.val ∧
    (memory (layout.peel.binary.tag.cell (labels v))).val = 0

private def check (v : Fin n) : Expr :=
  let graph := layout.round.graph
  let label := Expr.readAt (graph.components.labels.cell v)
  let winner := Expr.readIndexed graph.anchors.base label
  let tag := Expr.readIndexed layout.peel.binary.tag.base label
  .select (.equal winner (.literal v.val)) tag (.literal 1)

private def bit (memory : Memory M w) (labels : Fin n → Fin n)
    (v : Fin n) : ℕ :=
  if (memory (layout.round.graph.anchors.cell (labels v))).val = v.val then
    (memory (layout.peel.binary.tag.cell (labels v))).val else 1

private theorem check_eval (memory : Memory M w) (width : M ≤ 2 ^ w)
    {labels : Fin n → Fin n}
    (reads : layout.round.graph.components.ReadsFlatLabels memory labels)
    (v : Fin n) :
    Evaluates memory (check layout v) (bit layout memory labels v) 13 2 := by
  let graph := layout.round.graph
  have one := layout.peel.one_fits width
  have label := Evaluates.readAt memory (graph.components.labels.cell v)
    (Fin.val_lt_of_le _ width)
  rw [reads.1] at label
  have winner := label.readIndexed (addr := graph.anchors.cell (labels v))
    (base := graph.anchors.base) rfl (Fin.val_lt_of_le _ width)
  have tag := label.readIndexed (addr := layout.peel.binary.tag.cell (labels v))
    (base := layout.peel.binary.tag.base) rfl (Fin.val_lt_of_le _ width)
  have idFit : Fits w v.val := v.val_lt_of_le (graph.anchors.length_le.trans width)
  refine Evaluates.select (t₂ := 5) (r₂ := 2) (winner.equal (.literal _ idFit) one) ?_
  by_cases h : (memory (graph.anchors.cell (labels v))).val = v.val
  · simpa [bit, graph, h] using tag
  · simpa [bit, graph, h] using
      (Evaluates.literal memory one).mono (by decide : 1 ≤ 5) (by decide : 1 ≤ 2)

variable {e : ℕ} (buffer : Block (2 ^ e) M)

/-- One expression per pin and a final lane for the cycle bit. -/
private def report : Program P :=
  reduceFlags buffer (Fin.lastCases (motive := fun _ : Fin (k + 1) => Expr)
    (.readAt layout.peel.flagRoot) (fun i => check layout (pins.vertex i)))

/-- The combined decision is readable at the reduction root. -/
@[expose] def Accepts (memory : Memory M w) : Prop :=
  (memory (buffer.cell ⟨0, Nat.two_pow_pos _⟩)).val = 0

/-- The pin test costs at most thirteen steps and two registers per lane,
including both indirect reads. The cycle lane fits the same budget. -/
@[expose] def reportLimit (M e : ℕ) : Usage := reduceFlagsLimit M e 13 2

private theorem report_spec (memory : Memory M w) (width : M ≤ 2 ^ w) (lanes : 2 ^ e ≤ P)
    (size : k < 2 ^ e) {labels : Fin n → Fin n}
    (reads : layout.round.graph.components.ReadsFlatLabels memory labels)
    (cycle : (memory layout.peel.flagRoot).val ≤ 1)
    (tags : ∀ i, (memory (layout.peel.binary.tag.cell i)).val ≤ 1)
    (rule : WriteRule) :
    (report layout pins buffer : Program P).FramedSpec rule memory (Set.range buffer.cell)
      (reportLimit M e)
      (fun m => Accepts buffer m ↔
        (memory layout.peel.flagRoot).val = 0 ∧ Passes layout pins memory labels) := by
  let flags : Fin (k + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ)
    (memory layout.peel.flagRoot).val (fun i => bit layout memory labels (pins.vertex i))
  unfold report
  refine (reduceFlags_spec buffer lanes (Nat.succ_le_of_lt size) memory
    (buffer.bounds.trans width) (value := flags) (steps := 13) (registers := 2) ?_ ?_ rule).map ?_
  · rw [Fin.forall_fin_succ']
    simp only [flags, Fin.lastCases_castSucc, Fin.lastCases_last]
    exact ⟨fun _ => check_eval layout memory width reads _,
      (Evaluates.readAt memory _ (Fin.val_lt_of_le _ width)).mono (by decide) (by decide)⟩
  · rw [Fin.forall_fin_succ']
    simp only [flags, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine ⟨fun i => ?_, cycle⟩
    unfold bit
    split
    · exact tags _
    · exact le_rfl
  · rintro m ⟨_, _, zero⟩
    refine zero.trans ?_
    rw [Fin.forall_fin_succ', and_comm]
    simp only [flags, Fin.lastCases_castSucc, Fin.lastCases_last, Passes, bit, ite_eq_iff,
      one_ne_zero, and_false, or_false]

end

/-- The original graph's tag column can be reused when saturation ends. -/
private def tags {n s M : ℕ} (l : FinishLayout n s M) : Block n M :=
  ⟨l.round.graph.base + 2 * n, by have := l.round.graph.capacity; omega⟩

variable {n s k M w P e : ℕ} {rule : WriteRule} {L : Language}
  {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
  {requests : List (Fin n × Fin n)} {waves : ℕ}
  {before after : Memory M w} {labels : Fin n → Fin n}
  (layout : FinishLayout n s M) (pins : Pins n k) (buffer : Block (2 ^ e) M)

/-- Each class receives its least pin or the sentinel `n`. -/
@[expose] def Published (memory : Memory M w) (label : Fin n → Fin n) : Prop :=
  ClashFlags.Inputs.Published
    ⟨label, pins.mark, fun i => (memory (layout.round.graph.anchors.cell i)).val⟩

/-- One memory contains the binary solution, the winning pins and the decision bit. -/
structure Result (G : RankedTermGraph L (Fin n)) (arrow : L.Functions 2)
    (requests : List (Fin n × Fin n)) (memory : Memory M w) (waves : ℕ) : Prop where
  /-- The binary solution is preserved. -/
  binary : BinarySolveResult layout G arrow requests memory waves
  /-- Publication uses the same labels as the solver. -/
  published : ∀ {label}, layout.round.graph.components.ReadsFlatLabels memory label →
    Published layout pins memory label
  /-- Both the cycle test and the pin checks must pass. -/
  accepts_iff : ∀ {label}, layout.round.graph.components.ReadsFlatLabels memory label →
    (Accepts buffer memory ↔
      (memory layout.peel.flagRoot).val = 0 ∧ Passes layout pins memory label)

variable {layout pins buffer}

private def Kept (layout : FinishLayout n s M) : Set (Fin M) :=
  {a | a ∈ Set.range layout.round.graph.components.labels.cell ∨
    layout.round.flags.base ≤ a.val ∧ a.val < layout.base + 4 * n}

-- The label column lies between the anchors and the tags. The status
-- and descriptor columns follow the graph and precede publisher scratch.
private theorem kept_bounds {x : Fin M} (hx : x ∈ Kept layout) :
    layout.round.graph.base + n ≤ x.val ∧
      x.val < layout.base + 4 * n ∧
      (x.val < layout.round.graph.base + 2 * n ∨
        layout.round.graph.base + 3 * n ≤ x.val) := by
  have := layout.round.flagsAfter
  have := (Nat.le_add_right _ _).trans layout.round.runningAfter
  have := layout.round.clashAfter
  have := layout.fresh
  rcases hx with h | h
  · rw [Block.mem_range_cell] at h
    dsimp only [ChildRequests.Layout.components] at h
    omega
  · omega

private theorem kept_root (same : Set.EqOn after before (Kept layout)) :
    after layout.peel.flagRoot = before layout.peel.flagRoot := by
  apply same
  right
  change layout.round.flags.base ≤ layout.round.flags.base + 0 ∧
    layout.round.flags.base + 0 < _
  have := layout.round.runningAfter
  have := layout.round.clashAfter
  have := layout.fresh
  have := Nat.two_pow_pos layout.round.exponent
  omega

private theorem kept_table (same : Set.EqOn after before (Kept layout)) (i : Fin n) :
    let b := layout.peel.binary
    after (b.tag.cell i) = before (b.tag.cell i) ∧
      after (b.left.cell i) = before (b.left.cell i) ∧
      after (b.right.cell i) = before (b.right.cell i) ∧
      after (b.done.cell i) = before (b.done.cell i) := by
  have := (Nat.le_add_right _ _).trans layout.round.runningAfter
  have := layout.round.clashAfter
  have := layout.fresh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply same <;> right <;>
    simp only [Block.cell, PeelControllerLayout.binary,
      BinaryPeelingLayout.contiguous, FinishLayout.peel] <;> omega

private theorem kept_labels (same : Set.EqOn after before (Kept layout))
    (flat : layout.round.graph.components.ReadsFlatLabels before labels) :
    layout.round.graph.components.ReadsFlatLabels after labels :=
  ⟨fun i => (congrArg Subtype.val (same (.inl ⟨i, rfl⟩))).trans (flat.1 i), flat.2⟩

private theorem keep_result (same : Set.EqOn after before (Kept layout))
    (result : BinarySolveResult layout G arrow requests before waves) :
    BinarySolveResult layout G arrow requests after waves := by
  let b := layout.peel.binary
  obtain ⟨label, flat, least, desc, first⟩ := result.shared
  have words : BinaryGraphReads b after (paddedQuotient G label)
      arrow := by
    intro i
    obtain ⟨tag, left, right, _⟩ := kept_table same i
    rw [tag, left, right]
    exact desc i
  refine ⟨⟨label, kept_labels same flat, least, words, first⟩, ?_, ?_, ?_,
    result.clashFree, result.waveBound⟩
  · intro i
    have marks := result.marks i
    rw [desc.decode_eq] at marks
    rw [(kept_table same i).2.2.2, words.decode_eq]
    exact marks
  · simpa only [kept_root same] using result.bit
  · simpa only [kept_root same] using result.accepts

variable (layout pins buffer) {scratch : Set (Fin M)}

/-- Mark the pins, publish their representatives, and test for violations. -/
def program (publish : Publisher layout.round.graph scratch rule P w) : Program P :=
  let init : Program P := .stage ((tags layout).write fun i => .literal (pins.mark i))
  (init.seq publish.code).seq (report layout pins buffer)

/-- Each vertex writes a literal mask entry into the dead constructor tag column. -/
@[expose] def markLimit (n M : ℕ) : Usage := ⟨4, 1 + n * 3, M + n * 2⟩

/-- One publication between parallel marking and the final reduction. -/
@[expose] def limit (n M e : ℕ) (publish : Usage) : Usage :=
  ((markLimit n M).thenDo publish).thenDo (reportLimit M e)

/-- Mark the pins, publish one representative per class, and test
the resulting table. The reduction buffer precedes the original graph.
Publication scratch starts after the last peeling mark. -/
theorem program_spec (publish : Publisher layout.round.graph scratch rule P w)
    (room : ∀ a ∈ scratch, layout.base + 4 * n ≤ a.val)
    (early : buffer.base + 2 ^ e ≤ layout.round.graph.base) (size : k < 2 ^ e)
    (lanes : max n (2 ^ e) ≤ P) (width : M ≤ 2 ^ w)
    (binary : BinarySolveResult layout G arrow requests before waves) :
    (program layout pins buffer publish).FramedSpec rule before Set.univ
      (limit n M e publish.limit)
      (fun m => Result layout pins buffer G arrow requests m waves) := by
  obtain ⟨label, flat, _⟩ := binary.shared
  have one := layout.peel.one_fits width
  have ok (i) : WordRAM.Fits w (pins.mark i) := one.of_le (pins.bit i)
  obtain ⟨a, init, frame, cost, stored⟩ := (tags layout).write_spec
    ((le_max_left _ _).trans lanes) (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.literal before (ok i)) rule
  have marked : Set.EqOn a.memory before (Kept layout) := by
    intro x hx
    apply frame
    rw [Set.mem_compl_iff, Block.mem_range_cell]
    dsimp only [tags]
    have := (kept_bounds hx).2.2
    omega
  obtain ⟨b, pub, frame', cost', published⟩ :=
    publish.correct (tag := pins.mark) width (kept_labels marked flat).1 stored
  have same : Set.EqOn b.memory before (Kept layout) := by
    intro x hx
    obtain ⟨lo, hi, _⟩ := kept_bounds hx
    refine (frame' ?_).trans (marked hx)
    rintro (h | h)
    · exact lo.not_gt ((Block.mem_range_cell ..).mp h).2
    · exact hi.not_ge (room x h)
  have current := keep_result same binary
  have reads := kept_labels same flat
  have tagsBit (i) : (b.memory (layout.peel.binary.tag.cell i)).val ≤ 1 := by
    obtain ⟨_, _, _, desc, _⟩ := current.shared
    rcases desc i with ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> omega
  obtain ⟨out, run, final, bound, accepts⟩ :=
    report_spec layout pins buffer b.memory width ((le_max_right _ _).trans lanes)
      size reads current.bit tagsBit rule
  have kept : Set.EqOn out.memory b.memory (Kept layout) := by
    intro x hx
    apply final
    rw [Set.mem_compl_iff, Block.mem_range_cell]
    have := (kept_bounds hx).1
    omega
  have anchors (i) : out.memory (layout.round.graph.anchors.cell i) =
      b.memory (layout.round.graph.anchors.cell i) := by
    apply final
    rw [Set.mem_compl_iff, Block.mem_range_cell]
    dsimp only [Block.cell, ChildRequests.Layout.anchors]
    omega
  have eq {l} (h : layout.round.graph.components.ReadsFlatLabels out.memory l) :
      l = label := by
    funext i
    exact Fin.ext ((h.1 i).symm.trans ((kept_labels kept reads).1 i))
  refine ⟨_, Program.run_seq (Program.run_seq init pub) run, fun x h => (h (Set.mem_univ x)).elim,
    Usage.thenDo_mono (Usage.thenDo_mono cost cost') bound, keep_result kept current, ?_, ?_⟩
  · intro l h
    simp only [Published, eq h, anchors]
    exact published
  · intro l h
    have tag (i) := (kept_table kept i).1
    rw [eq h, accepts]
    simp only [Passes, tag, anchors, kept_root kept]

variable {layout pins buffer}

/-- A zero decision bit recognizes acyclicity and distinct pinned leaves
in the exact least quotient, independently of the label order. -/
theorem Result.criterion (result : Result layout pins buffer G arrow requests after waves) :
    Accepts buffer after ↔ Relation.Acyclic (G.quotientGraph (G.closure requests)).Child ∧
      G.DistinctLeaves requests pins.vertex := by
  obtain ⟨l, flat, least, desc, _⟩ := result.binary.shared
  rw [result.accepts_iff flat, result.binary.accepts]
  apply and_congr_right
  intro _
  unfold DistinctLeaves
  rw [← least]
  have leaf := desc.leaf_iff flat.2
  constructor
  · intro passes
    refine ⟨fun a b eq => ?_, fun a => (leaf _).mp (passes a).2⟩
    have same : l (pins.vertex a) = l (pins.vertex b) := Quotient.exact eq
    have win := (passes a).1
    rw [same, (passes b).1] at win
    exact pins.vertex.injective (Fin.ext win.symm)
  · rintro ⟨inj, good⟩ a
    refine ⟨?_, (leaf _).mpr (good a)⟩
    have marked := (pins.marked (pins.vertex a)).mpr ⟨a, rfl⟩
    obtain ⟨i, win, ⟨eq, mark⟩, _⟩ := (result.published flat).minimum
      (c := l (pins.vertex a)) ⟨pins.vertex a, rfl, marked⟩
    obtain ⟨b, rfl⟩ := (pins.marked i).mp mark
    obtain rfl : b = a := inj (Quotient.sound eq)
    exact win

end PinCheck

end Cslib.TermRewriting.RankedTermGraph.Parallel
