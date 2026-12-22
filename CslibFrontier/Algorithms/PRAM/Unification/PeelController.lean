/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.PeelIteration
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Synchronous
import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.PeelingControl
import CslibFrontier.Computability.PRAM.Control
import CslibFrontier.Computability.PRAM.Loop

/-!
# Correctness of the terminal peeling controller

The descriptors present the child relation of a term graph on the class
indices. The controller preserves the descriptors, executes one peeling
wave per iteration, and distinguishes completion from a cyclic fixed point.

## Main results

* `PeelExit.exists_first` gives a least stopping wave `W ≤ n` for *n* vertices.
  `PeelExit.complete_iff_acyclic` characterizes completion at a stopping wave.
* `peelLoop_spec` gives the final marks and acceptance bit. For a buffer of
  `2 ^ e` words it bounds the span by `11 + W * (54 + 16 * e)`, work by
  `O(1 + W * 2 ^ e)` and storage by `M + 4 * 2 ^ e`.
-/

public section

namespace Cslib.PRAM

open Cslib.TermRewriting

variable {L : FirstOrder.Language} {n exponent M P w : ℕ}

private def initializePeeling (layout : PeelControllerLayout n exponent M) : Program P :=
  let initial := if n = 0 then 0 else 1
  (storeWord layout.flagRoot initial).seq (storeWord (layout.running.cell 0) initial)

/-- With every row initially unmarked, permit one wave per row including padding.
The empty quotient completes without a wave. -/
def peelLoop (layout : PeelControllerLayout n exponent M) : Program P :=
  (initializePeeling layout).seq <|
    .whileWithin n (.readAt (layout.running.cell 0)) (peelIteration layout)

/-- For each non-leaf row, the two child fields present exactly its edges.
The child fields at leaf rows are ignored. -/
@[expose] def BinaryPeelingTable (layout : BinaryPeelingLayout n M) (memory : Memory M w)
    (G : RankedTermGraph L (Fin n)) : Prop :=
  ∀ parent child, G.Child child parent ↔ (memory (layout.tag.cell parent)).val = 1 ∧
    (child.val = (memory (layout.left.cell parent)).val ∨
      child.val = (memory (layout.right.cell parent)).val)

private theorem frame_input {layout : PeelControllerLayout n exponent M}
    {before after : Memory M w} {G : RankedTermGraph L (Fin n)}
    (frame : Modifies layout.writes before after)
    (input : BinaryPeelingInput layout.binary before)
    (table : BinaryPeelingTable layout.binary before G)
    (done : ∀ i, (after (layout.binary.done.cell i)).val ≤ 1) :
    BinaryPeelingInput layout.binary after ∧ BinaryPeelingTable layout.binary after G := by
  obtain ⟨tag, l, r⟩ := layout.descriptors frame
  refine ⟨⟨?_, done, ?_, ?_⟩, ?_⟩ <;> simp only [BinaryPeelingTable, tag, l, r]
  · exact input.tagBit
  · exact input.leftBound
  · exact input.rightBound
  · exact table

private theorem marks_succ {layout : PeelControllerLayout n exponent M}
    {before after : Memory M w} {G : RankedTermGraph L (Fin n)} {k : ℕ}
    (spec : PeelIterationSpec layout before after) (input : BinaryPeelingInput layout.binary before)
    (table : BinaryPeelingTable layout.binary before G)
    (old : ∀ i, (before (layout.binary.done.cell i)).val = 1 ↔ G.peeled k i) :
    ∀ i, (after (layout.binary.done.cell i)).val = 1 ↔ G.peeled (k + 1) i := by
  intro i
  rw [(spec.marks i).2, RankedTermGraph.peeled]
  constructor
  · rintro (hleaf | ⟨l, r, hleft, hright, hl, hr⟩) j hj
    · have := ((table i j).mp hj).1
      omega
    · rcases ((table i j).mp hj).2 with hj | hj
      · have he : j = l := Fin.ext (hj.trans hleft.symm)
        simpa only [he] using (old l).mp hl
      · have he : j = r := Fin.ext (hj.trans hright.symm)
        simpa only [he] using (old r).mp hr
  · intro h
    by_cases hleaf : (before (layout.binary.tag.cell i)).val = 0
    · exact Or.inl hleaf
    · have harrow : (before (layout.binary.tag.cell i)).val = 1 := by
        have := input.tagBit i
        omega
      let l : Fin n := ⟨_, input.leftBound i harrow⟩
      let r : Fin n := ⟨_, input.rightBound i harrow⟩
      exact Or.inr ⟨l, r, rfl, rfl,
        (old l).mpr (h l ((table i l).mpr ⟨harrow, Or.inl rfl⟩)),
        (old r).mpr (h r ((table i r).mpr ⟨harrow, Or.inr rfl⟩))⟩

/-- The controller stops when the table is complete or a positive wave adds no marks. -/
@[expose] def PeelExit (G : RankedTermGraph L (Fin n)) (k : ℕ) : Prop :=
  (∀ v, G.peeled k v) ∨ (0 < k ∧ G.peeled k = G.peeled (k - 1))

/-- At a stopping wave the marks cover the graph exactly when it is acyclic. -/
theorem PeelExit.complete_iff_acyclic {G : RankedTermGraph L (Fin n)} {k : ℕ}
    (exit : PeelExit G k) : (∀ v, G.peeled k v) ↔ Relation.Acyclic G.Child := by
  refine ⟨fun done => G.exists_peeled_all_iff_acyclic.mp ⟨k, done⟩, ?_⟩
  intro ac
  rcases exit with done | ⟨pos, stable⟩
  · exact done
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change G.peeled (j + 1) = G.peeled j at stable
  rw [stable]
  by_contra missing
  exact RankedTermGraph.not_acyclic_of_peeled_stationary stable missing ac

/-- A table of `n` rows is complete or stationary after at most `n` waves. -/
theorem PeelExit.exists_first (G : RankedTermGraph L (Fin n)) :
    ∃ waves ≤ n, IsLeast {k | PeelExit G k} waves := by
  classical
  have exit : PeelExit G n := by
    by_cases h : n = 0
    · subst n
      exact .inl (fun i => Fin.elim0 i)
    rcases G.peeled_card_complete_or_previous with all | fixed
    · exact .inl (by simpa only [Nat.card_fin] using all)
    · exact .inr ⟨Nat.pos_of_ne_zero h, by simpa only [Nat.card_fin] using fixed⟩
  have found : ∃ k, PeelExit G k := ⟨n, exit⟩
  exact ⟨Nat.find found, Nat.find_min' found exit, Nat.find_spec found,
    fun _ h => Nat.find_min' found h⟩

private structure State (layout : PeelControllerLayout n exponent M) (G : RankedTermGraph L (Fin n))
    (k : ℕ) (memory : Memory M w) : Prop where
  input : BinaryPeelingInput layout.binary memory
  table : BinaryPeelingTable layout.binary memory G
  marks : ∀ i, (memory (layout.binary.done.cell i)).val = 1 ↔ G.peeled k i
  bit : (memory layout.flagRoot).val ≤ 1
  done : (memory layout.flagRoot).val = 0 ↔ ∀ v, G.peeled k v
  stopped : (memory (layout.running.cell 0)).val = 0 ↔ PeelExit G k

private theorem advance {layout : PeelControllerLayout n exponent M}
    {before after : Memory M w} {G : RankedTermGraph L (Fin n)} {k : ℕ}
    (state : State layout G k before)
    (frame : Modifies layout.writes before after)
    (spec : PeelIterationSpec layout before after) :
    State layout G (k + 1) after := by
  have next := marks_succ spec state.input state.table state.marks
  obtain ⟨input, table⟩ := frame_input frame state.input state.table
    (fun i => (spec.marks i).1)
  let old : Fin n → Bool := fun i => (before (layout.binary.done.cell i)).val == 1
  let new : Fin n → Bool := fun i => (after (layout.binary.done.cell i)).val == 1
  let missing := (after layout.flagRoot).val == 1
  let changed := decide (∃ i, old i = false ∧ new i = true)
  have bitFalse {v : ℕ} (hv : v ≤ 1) : (v == 1) = false ↔ v = 0 := by
    rw [beq_eq_false_iff_ne]
    omega
  have missingSpec : missing = true ↔ ∃ v, new v = false :=
    beq_iff_eq.trans (spec.missing.2.trans
      (exists_congr fun i => (bitFalse (input.doneBit i)).symm))
  have changedSpec : changed = true ↔ ∃ v, old v = false ∧ new v = true :=
    decide_eq_true_iff
  obtain ⟨complete, fixed, _⟩ := RankedTermGraph.peeled_flags_spec
    (before := old) (after := new) (G := G) (k := k)
    (fun v => by simpa [old] using state.marks v)
    (fun v => by simpa [new] using next v) missingSpec changedSpec
  have runs : (after (layout.running.cell 0)).val ≠ 0 ↔ missing = true ∧ changed = true := by
    rw [spec.running, changedSpec]
    exact and_congr beq_iff_eq.symm (exists_congr fun i =>
      and_congr (bitFalse (state.input.doneBit i)).symm beq_iff_eq.symm)
  refine ⟨input, table, next, spec.missing.1, (bitFalse spec.missing.1).symm.trans complete, ?_⟩
  rw [← not_ne_iff, runs]
  simp only [PeelExit, Nat.succ_pos, Nat.add_sub_cancel, true_and, ← complete, ← fixed]
  cases missing <;> cases changed <;> decide

private theorem start {layout : PeelControllerLayout n exponent M} {G : RankedTermGraph L (Fin n)}
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    (input : BinaryPeelingInput layout.binary memory)
    (table : BinaryPeelingTable layout.binary memory G)
    (unmarked : ∀ i, (memory (layout.binary.done.cell i)).val = 0)
    (control : 1 ≤ P) (rule : WriteRule) :
    (initializePeeling layout : Program P).FramedSpec rule memory layout.writes
      ⟨8, 8, M + 2⟩ (State layout G 0) := by
  have fit := (layout.one_fits width).of_le
    (show (if n = 0 then 0 else 1) ≤ 1 by split <;> decide)
  obtain ⟨mid, init, fa, ca, missing⟩ :=
    storeWord_spec control layout.flagRoot _ memory (Fin.val_lt_of_le _ width) fit rule
  obtain ⟨out, run, fb, cb, running⟩ :=
    storeWord_spec control (layout.running.cell 0) _ mid.memory (Fin.val_lt_of_le _ width) fit rule
  have a : layout.flagRoot ∈ Set.range layout.scratch.cell := Set.mem_range_self _
  have b : layout.running.cell 0 ∈ Set.range layout.running.cell := Set.mem_range_self _
  have guardFrame := fb.mono (Set.singleton_subset_iff.mpr b)
  have separate := Block.cells_disjoint_of_before layout.afterScratch
  have bit := (congrArg Subtype.val (guardFrame.eqOn separate.symm a)).trans missing
  have frame := (fa.mono (Set.singleton_subset_iff.mpr a)).union guardFrame
  have zero (i : Fin n) : (out.memory (layout.binary.done.cell i)).val = 0 := by
    rw [frame.eqOn layout.marks_disjoint (Set.mem_range_self i), unmarked]
  have kept := frame.mono (right := layout.writes) Set.subset_union_left
  obtain ⟨valid, reads⟩ := frame_input kept input table (fun i => by rw [zero]; decide)
  refine ⟨_, Program.run_seq init run, kept,
    (Usage.thenDo_mono ca cb).trans (by simp [Usage.le_iff]), valid, reads, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [zero, RankedTermGraph.peeled]
  · rw [bit]
    split <;> decide
  · cases n <;> simp [bit, RankedTermGraph.peeled]
  · cases n <;> simp [running, PeelExit, RankedTermGraph.peeled]

/-- The first stopping wave fixes the marks. A zero missing bit recognizes
acyclicity. The time and work bounds include initialization and the final test. -/
theorem peelLoop_spec (layout : PeelControllerLayout n exponent M)
    (lanes : 2 ^ exponent ≤ P) (width : M ≤ 2 ^ w)
    (G : RankedTermGraph L (Fin n)) (memory : Memory M w)
    (input : BinaryPeelingInput layout.binary memory)
    (table : BinaryPeelingTable layout.binary memory G)
    (unmarked : ∀ i, (memory (layout.binary.done.cell i)).val = 0)
    {waves : ℕ} (first : IsLeast {k | PeelExit G k} waves) (rule : WriteRule) :
    (peelLoop layout : Program P).FramedSpec rule memory layout.writes
      ⟨11 + waves * (54 + 16 * exponent), 11 + waves * (20 + 20 * n + 30 * 2 ^ exponent),
        M + 4 * 2 ^ exponent⟩ (fun m =>
      (m layout.flagRoot).val ≤ 1 ∧
      ((m layout.flagRoot).val = 0 ↔ Relation.Acyclic G.Child) ∧
      (∀ i, (m (layout.binary.done.cell i)).val = 1 ↔ G.peeled waves i)) := by
  let inv (k : ℕ) (m : Memory M w) := k ≤ waves ∧ State layout G (waves - k) m
  have stop ⦃m⦄ (h : inv 0 m) : (m (layout.running.cell 0)).val = 0 :=
    h.2.stopped.mpr (by simpa using (show PeelExit G waves from first.1))
  have step ⦃k m⦄ (h : inv (k + 1) m) (_ : (m (layout.running.cell 0)).val ≠ 0) :
      (peelIteration layout : Program P).FramedSpec rule m layout.writes
        ⟨51 + 16 * exponent, 17 + 20 * n + 30 * 2 ^ exponent, M + 4 * 2 ^ exponent⟩
        (inv k) := by
    refine (peelIteration_spec layout lanes m width h.2.input rule).withFrame.map ?_
    rintro after ⟨frame, post⟩
    have hk := h.1
    refine ⟨by omega, ?_⟩
    rw [show waves - k = waves - (k + 1) + 1 by omega]
    exact advance h.2 frame post
  obtain ⟨_, bound, least⟩ := PeelExit.exists_first G
  have fuel := (first.2 least.1).trans bound
  have init := start (layout := layout) width input table unmarked
    ((Nat.two_pow_pos _).trans_le lanes) rule
  refine (init.seqWithin Set.Subset.rfl
    (q := Program.whileWithin n (.readAt (layout.running.cell 0))
      (peelIteration layout)) (fun {m} state =>
      Program.FramedSpec.whileRead (Invariant := inv) (layout.running.cell 0)
        (Fin.val_lt_of_le _ width) stop step fuel
        (show inv waves m from ⟨le_rfl, by rwa [Nat.sub_self]⟩))).mono Set.Subset.rfl ?_ ?_
  · have := Nat.two_pow_pos exponent
    simp only [Usage.le_iff, Usage.thenDo, Usage.loopLimit, max_le_iff, ← add_assoc,
      Nat.reduceAdd]
    omega
  · rintro m ⟨k, ⟨_, state⟩, stopped⟩
    have exit := state.stopped.mp stopped
    have eq := le_antisymm (Nat.sub_le waves k) (first.2 exit)
    rw [eq] at state exit
    exact ⟨state.bit, state.done.trans exit.complete_iff_acyclic, state.marks⟩

end Cslib.PRAM
