/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Unification.LabelWorkspace
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ColeProposals
import CslibFrontier.Algorithms.PRAM.Unification.ExclusivePublication

/-!
# Exclusive writes for Huet rounds

A graph with `n` vertices and `s` edge slots needs `2 * n + s` proposals
for component labeling. Publication uses just the first `n` rows of the same
two columns and reuses the sorting space above them.

## Main results

`RoundLayout.crewKernels` provides the two programs for `RoundLayout.program_spec`.
`RoundLayout.crewKernels_limits` expresses their costs in terms of two-field
record sorts and the component labeling bound.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel.RoundLayout

open PRAM PRAM.ComponentLabeling.LiuTarjan PRAM.ComponentLabeling.MinimumScatter

variable {n s M P w : ℕ}

/-- Both sorts fit in the budget of the larger hook step. The caller supplies
space after the status words and enough bits for the packed proposal keys. -/
def crewKernels (layout : RoundLayout n s M) (base : ℕ)
    (fresh : layout.clash.val < base)
    (room : base + workspaceSize n s + Cole.permutationWords (n + (n + s)) ≤ M)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + (n + s))) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded (n + (n + s)) ≤ 2 ^ w) :
    layout.Kernels .crew P w :=
  let work := layout.labelWorkspace base fresh room
  have lanes : n + (n + s) ≤ P := by
    simpa only [one_mul] using Cole.fieldLanes workers (f := 1) (by decide)
  have len : n ≤ n + (n + s) := Nat.le_add_right _ _
  have pad : Cole.padded n ≤ Cole.padded (n + (n + s)) :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 len)
  have space : Cole.permutationWords n ≤ Cole.permutationWords (n + (n + s)) := by
    rw [Cole.permutationWords_eq, Cole.permutationWords_eq]
    exact Nat.mul_le_mul_left _ pad
  have short : 7 * Cole.bankSize (Nat.clog 2 n) ≤ P := by
    rw [Cole.bankSize, Nat.pow_succ] at workers ⊢
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pad)).trans workers
  let sorter := work.coleSorter len space short ((Nat.mul_le_mul_left _ pad).trans width)
  have included : (work.prefixColumns len).cells ∪ Set.range (work.sortBlock space).cell ⊆
      work.scratch := fun _ h => (work.sortCells_subset len space h).2
  have safe : Disjoint work.scratch (Set.range layout.graph.anchors.cell) := by
    apply Set.disjoint_left.mpr
    intro a temp anchor
    have hi := ((layout.graph.anchors.mem_range_cell a).mp anchor).2
    have before : layout.graph.base + n + n ≤ work.base := work.labelsBefore
    exact hi.not_ge ((Nat.le_add_right _ _).trans (before.trans temp.1))
  ⟨work.scratch, layout.labelWorkspace_safe base fresh room,
    .crew (len.trans lanes) sorter (Block.cells_disjoint_of_before (Nat.add_le_add_left len _))
      included (safe.mono_left included),
    work.backend lanes layout.parentSeparate (work.coleScatter le_rfl workers width)⟩

/-- Each publication sorts `n` proposals. Each hook step sorts `2 * n + s`. -/
theorem crewKernels_limits (layout : RoundLayout n s M) (base : ℕ)
    (fresh : layout.clash.val < base)
    (room : base + workspaceSize n s + Cole.permutationWords (n + (n + s)) ≤ M)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + (n + s))) ≤ P)
    (width : (proposalBound n + 1) * Cole.padded (n + (n + s)) ≤ 2 ^ w) :
    let kernels := layout.crewKernels base fresh room workers width
    let sort := Cole.recordLimit n 2 M 11 3
    let k := n + (n + s)
    kernels.publisher.limit =
      ⟨30 + sort.time, 4 + 26 * n + sort.work, max (M + 2 * n) sort.liveWords⟩ ∧
      kernels.labeling.limit = labelingLimit n s M
        ((Cole.recordLimit k 2 M 11 3).thenDo (crewLimit k M)) := by
  dsimp only [crewKernels]
  erw [Publisher.crew_limit, Workspace.backend_limit, Workspace.coleScatter_limit,
    Workspace.coleSorter_limit]
  exact ⟨rfl, rfl⟩

end Cslib.TermRewriting.RankedTermGraph.Parallel.RoundLayout
