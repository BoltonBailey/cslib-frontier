/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.ColePermutation
public import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sorting aligned record columns

A packed permutation drives one exclusive gather directly into the record
columns. All lanes read the preceding snapshot, so gather sources can also
be destinations. Each field may contain an arbitrary machine word.

## Main results

* `RecordLayout.program_spec` applies one stable permutation to every field.
* `recordLimit_time` adds at most `29 + 3 * Nat.clog 2 n * 4338` steps to key
  evaluation. For constant-cost keys and a fixed number of fields, `recordLimit`
  gives `O(log(n + 2))` span, `O((n + 1) log(n + 2))` work and `O(n + 1)` local words.
-/

public section

namespace Cslib.PRAM.Cole

open WordRAM (Fits BinOp)

variable {n f M P w : ℕ}

/-- Record columns and a shared workspace for sorting. -/
structure RecordLayout (n f M : ℕ) where
  /-- One contiguous block per field. -/
  column : Fin f → Block n M
  /-- Column cells are disjoint. -/
  separate : Pairwise fun a b => Disjoint (Set.range (column a).cell) (Set.range (column b).cell)
  /-- Workspace for the tagged keys and merge tree. -/
  scratch : Block (permutationWords n) M
  /-- Sorting the packed keys leaves every source column intact. -/
  scratchDisjoint : ∀ c, Disjoint (Set.range scratch.cell) (Set.range (column c).cell)

private def RecordLayout.destination (layout : RecordLayout n f M) (lane : Fin (f * n)) : Fin M :=
  let (column, slot) := finProdFinEquiv.symm lane
  (layout.column column).cell slot

/-- Record cells, excluding the shared workspace. -/
@[expose] def RecordLayout.columns (layout : RecordLayout n f M) : Set (Fin M) :=
  ⋃ j, Set.range (layout.column j).cell

private def RecordLayout.gatherCode (layout : RecordLayout n f M) (lane : Fin (f * n)) : Expr :=
  let (column, slot) := finProdFinEquiv.symm lane
  let pos := slot.castLE (Nat.le_pow_clog Nat.one_lt_two n)
  .readIndexed (layout.column column).base
    (.bin .mod (.readAt ((permutationOutput layout.scratch).cell pos))
      (.literal (padded n)))

private def RecordLayout.gatherLane (layout : RecordLayout n f M) (i : Fin (f * n)) : Lane :=
  .store (.literal (layout.destination i).val) (layout.gatherCode i)

/-- Sort the row permutation, then gather all fields into their final columns. -/
def RecordLayout.program (layout : RecordLayout n f M) (keyCode : Fin n → Expr)
    (maxKey : ℕ) : Program P :=
  (permutationProgram layout.scratch keyCode maxKey).seq
    (.stage (Stage.prefix P layout.gatherLane))

/-- The resource bound for permutation sorting and the exclusive gather. -/
@[expose] def recordLimit (n f M keyTime keySpace : ℕ) : Usage :=
  (permutationLimit n M keyTime keySpace).thenDo ⟨10, 1 + f * n * 9, M + f * n * 3⟩

private theorem RecordLayout.dest_injective (layout : RecordLayout n f M) :
    Function.Injective layout.destination := by
  intro i j equal
  let a := (finProdFinEquiv : Fin f × Fin n ≃ Fin (f * n)).symm i
  let b := (finProdFinEquiv : Fin f × Fin n ≃ Fin (f * n)).symm j
  change (layout.column a.1).cell a.2 = (layout.column b.1).cell b.2 at equal
  have matching : a.1 = b.1 := by
    by_contra ne
    exact Set.disjoint_left.mp (layout.separate ne) ⟨a.2, rfl⟩ ⟨b.2, equal.symm⟩
  have slot := (layout.column b.1).cell_injective
    ((congrArg (fun c => (layout.column c).cell a.2) matching).symm.trans equal)
  exact finProdFinEquiv.symm.injective (Prod.ext matching slot)

private theorem RecordLayout.gather_eval (layout : RecordLayout n f M)
    {memory : Memory M w} (width : M ≤ 2 ^ w) (p : Equiv.Perm (Fin n)) {key : Fin n → ℕ}
    (sorted : ∀ i : Fin n,
      (memory ((permutationOutput layout.scratch).cell
        (i.castLE (Nat.le_pow_clog Nat.one_lt_two n)))).val =
          packedKey (padded n) (key (p i)) (p i).val)
    (lane : Fin (f * n)) :
    (layout.gatherCode lane).eval memory =
      some ⟨memory (layout.destination (finProdFinEquiv
        ((finProdFinEquiv.symm lane).1, p (finProdFinEquiv.symm lane).2))), 7, 2⟩ := by
  let col := (finProdFinEquiv.symm lane).1
  let i := (finProdFinEquiv.symm lane).2
  have fits : n ≤ padded n := Nat.le_pow_clog Nat.one_lt_two n
  let a := (permutationOutput layout.scratch).cell (i.castLE fits)
  let dest := (layout.column col).cell (p i)
  have sizeFits := padded_fits layout.scratch width
  have residue : (memory a).val % padded n = (p i).val := by
    dsimp only [a]
    rw [sorted]
    exact Nat.mul_add_mod_of_lt ((p i).isLt.trans_le fits)
  have fits : Fits w ((memory a).val % padded n) :=
    sizeFits.of_le (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  have address := Expr.eval_bin_of_eval (op := .mod)
    (Expr.eval_readAt memory a (Fin.val_lt_of_le a width))
    (Expr.eval_literal memory sizeFits) fits
  have here : dest.val = (layout.column col).base + (memory a).val % padded n := by
    rw [residue]
    rfl
  have evaluated := Expr.eval_readIndexed_at address here (Fin.val_lt_of_le dest width)
  simpa only [RecordLayout.gatherCode, RecordLayout.destination, col, i, a, dest,
    Equiv.symm_apply_apply, Prod.eta,
    (show 2 + 1 + 1 + 3 = (7 : ℕ) by decide),
    (show max (max 1 (1 + 1)) 2 = (2 : ℕ) by decide)] using evaluated

/-- A record sort applies the stable sorting permutation to every field
and preserves every word outside the columns and scratch. -/
theorem RecordLayout.program_spec (layout : RecordLayout n f M) (memory : Memory M w)
    (workers : 7 * bankSize (Nat.clog 2 n) ≤ P) (lanes : f * n ≤ P) (width : M ≤ 2 ^ w)
    {maxKey : ℕ} (packWidth : maxKey * padded n + padded n ≤ 2 ^ w)
    {keyCode : Fin n → Expr} {key : Fin n → ℕ} (bounded : ∀ i, key i ≤ maxKey)
    (keyTime keySpace : ℕ)
    (read : ∀ j, Evaluates memory (keyCode j) (key j) keyTime keySpace) :
    (layout.program keyCode maxKey : Program P).FramedSpec .crew memory
      (layout.columns ∪ Set.range layout.scratch.cell) (recordLimit n f M keyTime keySpace)
      (fun mem => let p := Tuple.sort key
        ∀ c i, mem ((layout.column c).cell i) = memory ((layout.column c).cell (p i))) := by
  let p := Tuple.sort key
  obtain ⟨sorted, ran, frame, cost, readOrder⟩ :=
    permutationProgram_spec layout.scratch memory workers width packWidth
      bounded keyTime keySpace read
  let writes (i : Fin (f * n)) : Write M w :=
    ⟨layout.destination i, sorted.memory (layout.destination
      (finProdFinEquiv ((finProdFinEquiv.symm i).1, p (finProdFinEquiv.symm i).2)))⟩
  let outputs (i : Fin (f * n)) : LocalResult (Option (Write M w)) := ⟨some (writes i), 9, 3⟩
  have evaluated (i : Fin (f * n)) :
      (layout.gatherLane i).eval sorted.memory = some (outputs i) :=
    Lane.eval_store_of_eval
      (Expr.eval_literal sorted.memory (Fin.val_lt_of_le (layout.destination i) width))
      (layout.gather_eval width p readOrder i) (layout.destination i).isLt
  have exclusive : Stage.Exclusive outputs := by
    intro i j a b left right eq
    cases left
    cases right
    exact layout.dest_injective eq
  have gather : (Program.stage (Stage.prefix P layout.gatherLane)).FramedSpec .crew
      sorted.memory layout.columns ⟨10, 1 + f * n * 9, M + f * n * 3⟩
      (fun m => ∀ i, m (layout.destination i) = (writes i).word) := by
    refine Stage.prefix_framedSpec lanes outputs evaluated (fun _ => exclusive) ?_
      (fun _ => le_rfl) (fun _ => le_rfl) ?_
    · intro lane wr sent
      cases sent
      let slot := finProdFinEquiv.symm lane
      exact Set.mem_iUnion.mpr ⟨slot.1, slot.2, rfl⟩
    · intro m commit i
      exact commit.written exclusive (p := i) (wr := writes i) rfl
  obtain ⟨out, final, kept, charged, installed⟩ := gather
  refine ⟨_, Program.run_seq ran final, (frame.mono Set.subset_union_right).trans
    (kept.mono Set.subset_union_left), Usage.thenDo_mono cost charged, ?_⟩
  intro c i
  have copy := installed (finProdFinEquiv (c, i))
  simp only [writes, RecordLayout.destination, Equiv.symm_apply_apply] at copy
  rw [copy]
  exact frame.eqOn (layout.scratchDisjoint c) ⟨p i, rfl⟩

/-- The span bound includes packing, sorting and copying the payload. -/
theorem recordLimit_time (n f M keyTime keySpace : ℕ) :
    (recordLimit n f M keyTime keySpace).time =
      keyTime + 29 + 3 * Nat.clog 2 n * 4338 := by
  change (permutationLimit n M keyTime keySpace).time + 10 = _
  rw [permutationLimit_time]
  omega

/-- Local storage is bounded by the largest of the register requirements for
key packing, merging and copying the fields. -/
theorem recordLimit_space (n f M keyTime keySpace : ℕ) {extra : ℕ}
    (tags : padded n * (keySpace + 3) ≤ extra)
    (banks : 56 * bankSize (Nat.clog 2 n) ≤ extra)
    (fields : f * n * 3 ≤ extra) :
    (recordLimit n f M keyTime keySpace).liveWords ≤ M + extra := by
  simp [recordLimit, max_le_iff, fields, permutationLimit_space n M keyTime keySpace tags banks]

-- Three payloads with keys [31, 0, 31] sort to slots [1, 0, 2]. The fourth
-- slot is padding. The two equal keys come from different merge subtrees.
-- Both the last shared address and the padded key (31, 3) are 127.
private def tiedKey (i : Fin 3) : ℕ := if i = 1 then 0 else 31

private def tiedLayout : RecordLayout 3 1 128 where
  column _ := ⟨0, by decide⟩
  separate := fun i j ne => (ne (Subsingleton.elim i j)).elim
  scratch := ⟨3, by decide⟩
  scratchDisjoint _ := (Block.cells_disjoint_of_before (by decide)).symm

private example (memory : Memory 128 7) :
    (tiedLayout.program (fun i => .literal (tiedKey i)) 31 : Program 56).FramedSpec .crew memory
      (tiedLayout.columns ∪ Set.range tiedLayout.scratch.cell) (recordLimit 3 1 128 1 1)
      (fun m => m 0 = memory 1 ∧ m 1 = memory 0 ∧ m 2 = memory 2) := by
  have stable : Equiv.swap 0 1 = Tuple.sort tiedKey := by
    apply Tuple.eq_sort_iff.mpr
    constructor
    · exact show ∀ i j : Fin 3, i ≤ j →
        tiedKey (Equiv.swap 0 1 i) ≤ tiedKey (Equiv.swap 0 1 j) from by decide
    · exact show ∀ i j : Fin 3, i ≤ j → tiedKey (Equiv.swap 0 1 i) = tiedKey (Equiv.swap 0 1 j) →
        Equiv.swap 0 1 i ≤ Equiv.swap 0 1 j from by decide
  have bounded : ∀ i, tiedKey i ≤ 31 := by decide
  refine (tiedLayout.program_spec (P := 56) memory
    (by decide) (fieldLanes (by decide) (by decide)) (by decide) (by decide)
    (keyCode := fun i => .literal (tiedKey i)) bounded 1 1
    (fun i => Evaluates.literal memory ((bounded i).trans_lt (by decide)))).map ?_
  intro m sorted
  rw [← stable] at sorted
  exact ⟨sorted 0 0, sorted 0 1, sorted 0 2⟩

end Cslib.PRAM.Cole
