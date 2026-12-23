/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.IndexedRead
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Ranks
import CslibFrontier.Algorithms.Lean.Sort.Cole.RankWindow
import CslibFrontier.Tactic.Fits

/-!
# Rank refinement with a constant-size PRAM search window

The sorted entries are held in a strided read-only view. The lane scans a
fixed number of candidate positions, guarded by a supplied upper rank.
Every load checks its address and each comparison contributes to the cost.

## Main results

`rankSearch_eval` computes the strict rank from a window of width at most
`budget`. For constant-cost endpoints and query the number of steps is
`O(budget + 1)`. The register bound adds five to the largest operand bound.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank)
open WordRAM (Fits BinOp)
open Cslib.Algorithms.Cole

variable {n M w : ℕ}

/-- A regularly spaced view into a snapshot. -/
structure StridedBlock (n M : ℕ) where
  /-- Address of the first entry. -/
  base : ℕ
  /-- Distance between successive entries. -/
  stride : ℕ
  /-- Successive entries occupy distinct cells. -/
  positive : 0 < stride
  /-- All entries are inside this block of shared memory. -/
  fits : ∀ i : Fin n, base + i.val * stride < M

/-- Address of a slot of the strided view. -/
@[expose] def StridedBlock.cell (block : StridedBlock n M) (i : Fin n) : Fin M :=
  ⟨block.base + i.val * block.stride, block.fits i⟩

/-- Read the slot designated by a computed index. -/
@[expose] def StridedBlock.load (block : StridedBlock n M) (index : Expr) : Expr :=
  .readIndexed block.base (.bin .mul index (.literal block.stride))

/-- Exact evaluation of a strided read at an in-bounds index. -/
theorem StridedBlock.load_eval (block : StridedBlock n M) {memory : Memory M w}
    {index : Expr} {result : LocalResult (Word w)}
    (run : index.eval memory = some result) (i : Fin n) (value : result.value.val = i.val)
    (cellFits : Fits w (block.cell i).val) (step : Fits w block.stride) :
    (block.load index).eval memory =
      some ⟨memory (block.cell i), result.steps + 5, max result.registers 2⟩ := by
  have offset : result.value.val * block.stride ≤ (block.cell i).val := by
    rw [value]
    exact Nat.le_add_left _ _
  have mul := Expr.eval_bin_of_eval (op := .mul) run (Expr.eval_literal memory step)
    (cellFits.of_le offset)
  have address : (block.cell i).val = block.base + BinOp.mul.eval result.value.val block.stride :=
    congrArg (fun k => block.base + k * block.stride) value.symm
  simpa only [StridedBlock.load, Nat.add_assoc, max_assoc, max_self] using
    Expr.eval_readIndexed_at mul address cellFits

private def probe (read : Expr → Expr) (lower upper query : Expr) (i : ℕ) : Expr :=
  let index := Expr.bin .add lower (.literal i)
  .select (.less index upper) (.less (read index) query) (.literal 0)

private def probes (read : Expr → Expr) (lower upper query : Expr) : ℕ → Expr
  | 0 => .literal 0
  | j + 1 => .bin .add (probes read lower upper query j) (probe read lower upper query j)

/-- Start with the lower rank and count smaller entries in the window. -/
def rankSearch (read : Expr → Expr) (lower upper query : Expr) (budget : ℕ) : Expr :=
  .bin .add lower (probes read lower upper query budget)

private def smaller (entries : Finset ℕ) (lower upper query i : ℕ)
    (size : entries.card = n) (upperFits : upper ≤ n) : Bool :=
  if hi : lower + i < upper then
    decide (entries.orderEmbOfFin size ⟨lower + i, hi.trans_le upperFits⟩ < query)
  else false

private theorem probe_eval (block : StridedBlock n M) {memory : Memory M w}
    {lower upper query : Expr} {lo hi x : LocalResult (Word w)}
    (loRun : lower.eval memory = some lo) (hiRun : upper.eval memory = some hi)
    (xRun : query.eval memory = some x) (i : ℕ)
    (width : M ≤ 2 ^ w) (step : Fits w block.stride)
    (offsetFits : Fits w (lo.value.val + i))
    {entries : Finset ℕ} (size : entries.card = n) (upperFits : hi.value.val ≤ n)
    (stored : ∀ j, (memory (block.cell j)).val = entries.orderEmbOfFin size j) :
    ∃ result, (probe block.load lower upper query i).eval memory = some result ∧
      result.value.val =
        (smaller entries lo.value.val hi.value.val x.value.val i size upperFits).toNat ∧
      result.steps ≤ 2 * lo.steps + hi.steps + x.steps + 12 ∧
      result.registers ≤ max (max lo.registers hi.registers) x.registers + 3 := by
  have one := step.of_le (show 1 ≤ block.stride from block.positive)
  have add := Expr.eval_bin_of_eval (op := .add) loRun
    (Expr.eval_literal memory (show Fits w i by fits)) offsetFits
  have test := Expr.eval_less_of_eval add hiRun (one.of_le (by split <;> decide))
  by_cases active : lo.value.val + i < hi.value.val
  · let j : Fin n := ⟨lo.value.val + i, active.trans_le upperFits⟩
    have tested : (Expr.less (.bin .add lower (.literal i)) upper).eval memory =
        some ⟨⟨1, one⟩, lo.steps + 1 + 1 + hi.steps + 1,
          max (max lo.registers 2) (hi.registers + 1)⟩ := by
      simpa [BinOp.eval, active] using test
    have read := block.load_eval add j rfl (Fin.val_lt_of_le _ width) step
    have comparison := Expr.eval_less_of_eval read xRun (one.of_le (by split <;> decide))
    have chosen := Expr.eval_select_of_eval (no := .literal 0) tested comparison
    refine ⟨_, chosen, ?_, ?_, ?_⟩
    · change (if (memory (block.cell j)).val < x.value.val then 1 else 0) = _
      rw [stored]
      by_cases h : entries.orderEmbOfFin size j < x.value.val <;> simp [h, smaller, active, j]
    · change (lo.steps + 1 + 1 + hi.steps + 1) + 1 +
        (lo.steps + 1 + 1 + 5 + x.steps + 1) ≤ _
      omega
    · change max (max (max lo.registers 2) (hi.registers + 1))
          (max (max (max lo.registers 2) 2) (x.registers + 1)) ≤ _
      omega
  · have tested : (Expr.less (.bin .add lower (.literal i)) upper).eval memory =
        some ⟨⟨0, Nat.two_pow_pos w⟩, lo.steps + 1 + 1 + hi.steps + 1,
          max (max lo.registers 2) (hi.registers + 1)⟩ := by
      simpa [BinOp.eval, active] using test
    have chosen := Expr.eval_select_of_eval
      (yes := .less (block.load (.bin .add lower (.literal i))) query) tested
      (Expr.eval_literal memory (show Fits w 0 from Nat.two_pow_pos _))
    refine ⟨_, chosen, ?_, ?_, ?_⟩
    · simp [smaller, active]
    · change lo.steps + 1 + 1 + hi.steps + 1 + 1 + 1 ≤ _
      omega
    · change max (max (max lo.registers 2) (hi.registers + 1)) 1 ≤ _
      omega

private def countSmaller (entries : Finset ℕ) (lower upper query budget : ℕ)
    (size : entries.card = n) (upperFits : upper ≤ n) : ℕ :=
  ((Finset.range budget).filter fun i =>
    smaller entries lower upper query i size upperFits = true).card

private theorem countSmaller_succ (entries : Finset ℕ) (lower upper query b : ℕ)
    (size : entries.card = n) (upperFits : upper ≤ n) :
    countSmaller entries lower upper query (b + 1) size upperFits =
      countSmaller entries lower upper query b size upperFits +
        (smaller entries lower upper query b size upperFits).toNat := by
  unfold countSmaller
  rw [Finset.range_add_one]
  cases active : smaller entries lower upper query b size upperFits with
  | false => simp [Finset.filter_insert, active]
  | true => simp [Finset.filter_insert, active]

private theorem probes_eval (block : StridedBlock n M) {memory : Memory M w}
    {lower upper query : Expr} {lo hi x : LocalResult (Word w)}
    (loRun : lower.eval memory = some lo) (hiRun : upper.eval memory = some hi)
    (xRun : query.eval memory = some x) {budget : ℕ}
    (width : M ≤ 2 ^ w) (step : Fits w block.stride)
    (offsetFits : lo.value.val + budget ≤ 2 ^ w)
    {entries : Finset ℕ} (size : entries.card = n) (upperFits : hi.value.val ≤ n)
    (stored : ∀ j, (memory (block.cell j)).val = entries.orderEmbOfFin size j) :
    ∃ result, (probes block.load lower upper query budget).eval memory = some result ∧
      result.value.val = countSmaller entries lo.value.val hi.value.val x.value.val budget
        size upperFits ∧
      result.steps ≤ 1 + budget * (2 * lo.steps + hi.steps + x.steps + 13) ∧
      result.registers ≤ max (max lo.registers hi.registers) x.registers + 4 := by
  induction budget with
  | zero =>
    exact ⟨_, Expr.eval_literal _ (Nat.two_pow_pos w), rfl, Nat.le_add_right _ _,
      (show 1 ≤ max (max lo.registers hi.registers) x.registers + 4 by omega)⟩
  | succ j ih =>
    have position : Fits w (lo.value.val + j) := Nat.lt_of_succ_le offsetFits
    obtain ⟨prior, priorRun, priorValue, priorTime, priorSpace⟩ := ih position.le
    obtain ⟨next, nextRun, nextValue, nextTime, nextSpace⟩ :=
      probe_eval block loRun hiRun xRun j width step position size upperFits stored
    have sum : prior.value.val + next.value.val =
        countSmaller entries lo.value.val hi.value.val x.value.val (j + 1) size upperFits := by
      rw [countSmaller_succ, priorValue, nextValue]
    have fits : Fits w (prior.value.val + next.value.val) := by
      rw [sum]
      refine hi.value.property.of_le ((Finset.card_le_card ?_).trans_eq (Finset.card_range _))
      intro i mem
      have hit := (Finset.mem_filter.mp mem).2
      rw [Finset.mem_range]
      unfold smaller at hit
      split at hit
      · omega
      · contradiction
    refine ⟨_, Expr.eval_bin_of_eval (op := .add) priorRun nextRun fits, sum, ?_, ?_⟩
    · change prior.steps + next.steps + 1 ≤ _
      rw [Nat.succ_mul]
      omega
    · exact max_le priorSpace (by omega)

/-- A bounded scan refines a bracket into the exact strict rank. Its lane cost
is bounded in terms of the window width and the three local operands.
Only offsets strictly below `budget` are formed, so the end can be `2 ^ w`. -/
theorem rankSearch_eval (block : StridedBlock n M) {memory : Memory M w}
    {lower upper query : Expr} {lo hi x : LocalResult (Word w)}
    (loRun : lower.eval memory = some lo) (hiRun : upper.eval memory = some hi)
    (xRun : query.eval memory = some x) (budget : ℕ)
    (width : M ≤ 2 ^ w) (step : Fits w block.stride)
    (offsetFits : lo.value.val + budget ≤ 2 ^ w)
    {entries : Finset ℕ} (size : entries.card = n) (upperFits : hi.value.val ≤ n)
    (stored : ∀ j, (memory (block.cell j)).val = entries.orderEmbOfFin size j)
    (lowerRank : lo.value.val ≤ orderedRank entries x.value.val)
    (upperRank : orderedRank entries x.value.val ≤ hi.value.val)
    (window : hi.value.val - lo.value.val ≤ budget) :
    ∃ result, (rankSearch block.load lower upper query budget).eval memory = some result ∧
      result.value.val = orderedRank entries x.value.val ∧
      result.steps ≤ lo.steps + 2 + budget * (2 * lo.steps + hi.steps + x.steps + 13) ∧
      result.registers ≤ max (max lo.registers hi.registers) x.registers + 5 := by
  obtain ⟨count, evaluated, value, time, space⟩ :=
    probes_eval block loRun hiRun xRun width step offsetFits size upperFits stored
  subst n
  have eq : orderedRank entries x.value.val = lo.value.val + count.value.val := by
    rw [value]
    have rankEq := rank_of_window entries x.value.val lowerRank upperRank upperFits window
    rw [rankEq]
    unfold countSmaller
    apply congrArg (fun s : Finset ℕ => lo.value.val + s.card)
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases enabled : lo.value.val + i < hi.value.val
    · simp only [smaller, dite_eq_left enabled, decide_eq_true_eq]
    · simp only [smaller, dite_eq_right enabled, Bool.false_eq_true]
  have fits : Fits w (lo.value.val + count.value.val) :=
    eq ▸ hi.value.property.of_le upperRank
  refine ⟨_, Expr.eval_bin_of_eval (op := .add) loRun evaluated fits, eq.symm, ?_, ?_⟩
  · change lo.steps + count.steps + 1 ≤ _
    omega
  · exact max_le (by omega) (by omega)

end Cslib.PRAM.Cole
