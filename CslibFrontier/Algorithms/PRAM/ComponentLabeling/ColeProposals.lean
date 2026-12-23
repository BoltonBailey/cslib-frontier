/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProgram
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.SortedScatter
public import CslibFrontier.Algorithms.PRAM.Sort.ColeRecords
import Mathlib.Tactic.FinCases

/-!
# Sorting proposals for exclusive minimum scatter

For `n` vertices, target `t` occupies the interval `((n - 1 - t) * n, (n - t) * n]`.
Within each interval, candidates increase from the least to the greatest.
The code subtracts `n - 1 - candidate` from the upper endpoint. The disabled
target `n` makes the upper endpoint zero, so truncated subtraction returns
zero for every candidate word. Disabled proposals come first. After the first
slot, a strict decrease in target detects a live run head.

## Main results

`coleProposalSorter` rearranges both fields of every proposal and certifies
the order required by exclusive scatter. `coleProposalSorter_limit` specializes
`Cole.recordLimit` to two columns. For `k` proposals this gives `O(log(k + 2))`
span, `O((k + 1) log(k + 2))` work and `O(k + 1)` scratch and local words.

`Workspace.coleScatter` installs this sorter after the proposal columns of a
Liu–Tarjan workspace. Plug it into `Workspace.program_spec` for the diameter
bound or `Workspace.backend` for the worst-case component labeler.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.MinimumScatter

open WordRAM (Fits)

variable {n k M P w : ℕ}

/-- Maximum comparison key, attained by the largest candidate at vertex zero when nonempty. -/
@[expose] def proposalBound (n : ℕ) : ℕ := n * n

private def comparisonKey (proposals : Fin k → Option (Proposal n)) (i : Fin k) : ℕ :=
  match proposals i with
  | none => 0
  | some p => Cole.packedKey n (n - 1 - p.target.val) p.candidate.val + 1

private theorem live_upper_bound (p : Proposal n) :
    Cole.packedKey n (n - 1 - p.target.val) p.candidate.val + 1 ≤ (n - p.target.val) * n := by
  rw [show n - p.target.val = (n - 1 - p.target.val) + 1 by omega, Nat.succ_mul,
    Cole.packedKey, Nat.add_assoc]
  exact Nat.add_le_add_left p.candidate.isLt _

private theorem comparisonKey_le (proposals : Fin k → Option (Proposal n)) (i : Fin k) :
    comparisonKey proposals i ≤ proposalBound n := by
  unfold comparisonKey
  split
  · exact Nat.zero_le _
  · exact (live_upper_bound _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

private def proposalExpr (columns : Columns k M) (n : ℕ) (i : Fin k) : Expr :=
  let index := Expr.bin .sub (.literal n) (.readAt (columns.target.cell i))
  .bin .sub (.bin .mul index (.literal n))
    (.bin .sub (.literal (n - 1)) (.readAt (columns.candidate.cell i)))

private theorem proposalExpr_eval (columns : Columns k M) {memory : Memory M w}
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (i : Fin k) (width : M ≤ 2 ^ w) (keyFits : Fits w (proposalBound n)) :
    Evaluates memory (proposalExpr columns n i) (comparisonKey proposals i) 11 3 := by
  have lengthFits := keyFits.of_le (Nat.le_mul_self n)
  have length := Evaluates.literal memory lengthFits
  have target := Evaluates.readAt memory (columns.target.cell i) (Fin.val_lt_of_le _ width)
  rw [reads.target] at target
  have index := length.bin (op := .sub) target (lengthFits.of_le (Nat.sub_le _ _))
  have top := keyFits.of_le (Nat.mul_le_mul_right n (Nat.sub_le n (targetKey proposals i)))
  have upper := index.bin (op := .mul) length top
  have candidate := Evaluates.readAt memory (columns.candidate.cell i) (Fin.val_lt_of_le _ width)
  have last := lengthFits.of_le (Nat.sub_le n 1)
  have offset := (Evaluates.literal memory last).bin (op := .sub) candidate
    (last.of_le (Nat.sub_le _ _))
  have value := upper.bin (op := .sub) offset (top.of_le (Nat.sub_le _ _))
  have eq : (n - targetKey proposals i) * n -
      (n - 1 - (memory (columns.candidate.cell i)).val) = comparisonKey proposals i := by
    cases h : proposals i with
    | none => simp [comparisonKey, targetKey, h]
    | some p =>
      simp only [comparisonKey, Cole.packedKey, targetKey, h, Option.map_some, Option.getD_some,
        reads.candidate h]
      rw [show n - p.target.val = (n - 1 - p.target.val) + 1 by omega, Nat.succ_mul]
      omega
  rw [← eq]
  exact value

private theorem proposal_order (proposals : Fin k → Option (Proposal n))
    (p : Equiv.Perm (Fin k)) (order : Monotone (comparisonKey proposals ∘ p)) :
    Sorted (proposals ∘ p) := by
  constructor
  · intro i j le
    have ordered := order le
    by_contra! lt
    simp only [targetKey, Function.comp_apply] at lt
    simp only [comparisonKey, Function.comp_apply] at ordered
    cases left : proposals (p i) with
    | none =>
      cases right : proposals (p j) <;> simp [left, right] at lt
      omega
    | some a =>
      cases right : proposals (p j) with
      | none => simp [left, right] at ordered
      | some b =>
        simp only [left, right, Option.map_some, Option.getD_some] at lt ordered
        have high := (live_upper_bound b).trans
          (Nat.mul_le_mul_right n (by omega : n - b.target.val ≤ n - 1 - a.target.val))
        unfold Cole.packedKey at ordered high
        omega
  · intro i j a b le left right same
    have ordered := order le
    change proposals (p i) = some a at left
    change proposals (p j) = some b at right
    simp only [Function.comp_apply, comparisonKey, left, right, Cole.packedKey, same] at ordered
    omega

private def proposalLayout (columns : Columns k M)
    (scratch : Block (Cole.permutationWords k) M)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (apart : Disjoint columns.cells (Set.range scratch.cell)) : Cole.RecordLayout k 2 M where
  column := ![columns.target, columns.candidate]
  separate := by
    intro i j neq
    fin_cases i <;> fin_cases j
    all_goals first | exact (neq rfl).elim | exact disjoint | exact disjoint.symm
  scratch := scratch
  scratchDisjoint := by
    intro i
    fin_cases i
    · exact (apart.mono_left Set.subset_union_left).symm
    · exact (apart.mono_left Set.subset_union_right).symm

/-- A checked sorter for two-column proposals with a target sentinel. -/
def coleProposalSorter (columns : Columns k M)
    (scratch : Block (Cole.permutationWords k) M)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (apart : Disjoint columns.cells (Set.range scratch.cell))
    (capacity : 7 * Cole.bankSize (Nat.clog 2 k) ≤ P)
    (packWidth : (proposalBound n + 1) * Cole.padded k ≤ 2 ^ w) :
    Sorter columns (Set.range scratch.cell) n P w where
  code := (proposalLayout columns scratch disjoint apart).program (proposalExpr columns n)
    (proposalBound n)
  limit := Cole.recordLimit k 2 M 11 3
  correct := by
    intro memory proposals address reads
    let layout := proposalLayout columns scratch disjoint apart
    rw [Nat.succ_mul] at packWidth
    have keyFits : Fits w (proposalBound n) :=
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))).trans_le packWidth
    let p := Tuple.sort (comparisonKey proposals)
    obtain ⟨out, ran, frame, cost, words⟩ :=
      layout.program_spec memory capacity (Cole.fieldLanes capacity (by decide)) address
        packWidth (comparisonKey_le proposals)
        11 3 (fun j => proposalExpr_eval columns reads j address keyFits)
    have frame' : Modifies (columns.cells ∪ Set.range scratch.cell) memory out.memory := by
      apply frame.mono
      rintro a (table | temporary)
      · obtain ⟨j, i, rfl⟩ := Set.mem_iUnion.mp table
        left
        fin_cases j
        · exact .inl ⟨i, rfl⟩
        · exact .inr ⟨i, rfl⟩
      · exact .inr temporary
    refine ⟨out, ran, frame', cost, p, ⟨?_, ?_⟩,
      proposal_order proposals p (Tuple.monotone_sort _)⟩
    · intro i
      exact (congrArg Subtype.val (words 0 i)).trans (reads.target (p i))
    · intro i q enabled
      exact (congrArg Subtype.val (words 1 i)).trans (reads.candidate enabled)

/-- The proposal sorter has the bound for two record fields. -/
theorem coleProposalSorter_limit (columns : Columns k M)
    (scratch : Block (Cole.permutationWords k) M)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (apart : Disjoint columns.cells (Set.range scratch.cell))
    (capacity : 7 * Cole.bankSize (Nat.clog 2 k) ≤ P)
    (packWidth : (proposalBound n + 1) * Cole.padded k ≤ 2 ^ w) :
    (coleProposalSorter columns scratch disjoint apart
      capacity packWidth).limit = Cole.recordLimit k 2 M 11 3 := by
  simp only [coleProposalSorter]

end Cslib.PRAM.ComponentLabeling.MinimumScatter

namespace Cslib.PRAM.ComponentLabeling.LiuTarjan

open MinimumScatter

variable {n e M P w extra : ℕ} {graph : ComponentLabeling.Layout n e M}

namespace Workspace

variable {k : ℕ}

/-- Use just the first `k` rows of each proposal column. The full length
serves labeling, while one row per vertex suffices for anchor publication. -/
@[expose] def prefixColumns (work : Workspace graph extra) (len : k ≤ n + (n + e)) :
    Columns k M :=
  let cols := work.proposalLayout.output
  ⟨⟨cols.target.base, (Nat.add_le_add_left len _).trans cols.target.bounds⟩,
   ⟨cols.candidate.base, (Nat.add_le_add_left len _).trans cols.candidate.bounds⟩⟩

/-- Sorting uses the extra space above both proposal columns. -/
@[expose] def sortBlock (work : Workspace graph extra) (space : Cole.permutationWords k ≤ extra) :
    Block (Cole.permutationWords k) M :=
  ⟨work.base + workspaceSize n e, (Nat.add_le_add_left space _).trans work.fits⟩

/-- Neither sorting nor preparing a prefix can disturb the saved labels. -/
theorem sortCells_subset (work : Workspace graph extra) (len : k ≤ n + (n + e))
    (space : Cole.permutationWords k ≤ extra) :
    (work.prefixColumns len).cells ∪ Set.range (work.sortBlock space).cell ⊆
      {a | work.base + n ≤ a.val ∧ a ∈ work.scratch} := by
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;>
    simp only [prefixColumns, proposalLayout, sortBlock, Block.cell, Set.mem_ofPred_eq,
      scratch, workspaceSize] <;> omega

/-- Stable sorting of any prefix of the proposal table. -/
def coleSorter (work : Workspace graph extra) (len : k ≤ n + (n + e))
    (space : Cole.permutationWords k ≤ extra)
    (workers : 7 * Cole.bankSize (Nat.clog 2 k) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded k ≤ 2 ^ w) :
    Sorter (work.prefixColumns len) (Set.range (work.sortBlock space).cell) n P w :=
  have after : work.base + n + (n + (n + e)) + k ≤ work.base + workspaceSize n e := by
    unfold workspaceSize
    omega
  coleProposalSorter _ _ (Block.cells_disjoint_of_before (Nat.add_le_add_left len _))
    (Disjoint.union_left (Block.cells_disjoint_of_before
      ((Nat.add_le_add_left len _).trans ((Nat.le_add_right _ k).trans after)))
      (Block.cells_disjoint_of_before after)) workers width

/-- Sorting costs depend on the prefix length, even in a larger workspace. -/
theorem coleSorter_limit (work : Workspace graph extra) (len : k ≤ n + (n + e))
    (space : Cole.permutationWords k ≤ extra)
    (workers : 7 * Cole.bankSize (Nat.clog 2 k) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded k ≤ 2 ^ w) :
    (work.coleSorter len space workers width).limit = Cole.recordLimit k 2 M 11 3 := by
  dsimp only [coleSorter]
  erw [coleProposalSorter_limit]

/-- Sort all proposals and write the minimum at each parent. -/
def coleScatter (work : Workspace graph extra)
    (space : Cole.permutationWords (n + (n + e)) ≤ extra)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + (n + e))) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded (n + (n + e)) ≤ 2 ^ w) :
    MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells .crew P w :=
  .crew graph.labels (work.coleSorter le_rfl space workers width)
    (by simpa only [one_mul] using Cole.fieldLanes workers (f := 1) (by decide))
    (Set.union_subset ((work.sortCells_subset le_rfl space).trans Set.subset_union_right)
      Set.subset_union_left)

/-- One hook step pays for the two-field sort and one exclusive scatter. -/
theorem coleScatter_limit (work : Workspace graph extra)
    (space : Cole.permutationWords (n + (n + e)) ≤ extra)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + (n + e))) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded (n + (n + e)) ≤ 2 ^ w) :
    let k := n + (n + e)
    (work.coleScatter space workers width).limit =
      (Cole.recordLimit k 2 M 11 3).thenDo (MinimumScatter.crewLimit k M) := by
  rw [coleScatter]
  erw [MinimumScatter.Backend.crew_limit, coleSorter_limit]

end Workspace

end Cslib.PRAM.ComponentLabeling.LiuTarjan
