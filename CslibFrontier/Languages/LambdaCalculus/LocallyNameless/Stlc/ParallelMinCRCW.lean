/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelResources
public import CslibFrontier.Algorithms.PRAM.Unification.MinCRCW

/-!
# Parallel STLC with certified component labeling

Initial requests and subsequent Huet rounds share both their columns and
their Liu–Tarjan S program. Concurrent minimum writes implement both kinds of
publication directly.

The supplied program takes scope-resolved rows and may overwrite them. The
bounds cover execution only. They exclude parsing, scope resolution, input
validation, program generation and storage, and expansion of the shared output.

## Main results

* `minCrcwSolver` supplies `ClosedSolver.spec` and `ClosedSolver.of_principalDepth`
  with a min-CRCW program on `16 * (n + 1)` processors. At principal depth *D*,
  its time is at most `3240 * (D + 1) * clog₂(n + 2)²`, hence `O(D log² n)`.
* `crcwWorkspaceWords_le` and `crcwWidth` give linear capacity and logarithmic
  word width. With `85 * (n + 1)` shared words, the
  peak bound is `145 * (n + 1)` live words including registers.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM TermRewriting.RankedTermGraph.Parallel
open PRAM.ComponentLabeling.LiuTarjan

variable {n M w : ℕ}

/-- The same labeling program initializes and extends the partition.
Direct publication needs only the ordinary solver lanes. -/
def crcwKernels (fit : crcwWorkspaceWords n ≤ M) :
    (workspace n M (crcwWorkspace_fixedFits fit)).finish.round.Kernels .minCrcw
      (16 * (n + 1)) w :=
  (workspace n M (crcwWorkspace_fixedFits fit)).finish.round.crcwKernels (tableBase n)
    (by simp only [workspace, tableBase]; omega) fit (by omega)

/-- Concrete bounds for minimum-combining publication and labeling. -/
private theorem crcwKernels_limits (fit : crcwWorkspaceWords n ≤ M) :
    let kernels := crcwKernels (w := w) fit
    kernels.publisher.limit ≤ publicationLimit (3 * n) M ⟨0, 0, M⟩ ∧
      kernels.labeling.limit = crcwLimit (3 * n) (2 * n) M := by
  dsimp only [crcwKernels, RoundLayout.crcwKernels]
  rw [Publisher.minCrcw_limit, Workspace.crcwBackend_limit]
  refine ⟨?_, rfl⟩
  simp only [publicationLimit, Usage.le_iff]
  omega

/-- Logarithmic word width suffices to address the linear workspace. -/
theorem crcwWidth (n : ℕ) : 85 * (n + 1) ≤ 2 ^ (7 + Nat.clog 2 (n + 1)) := by
  rw [pow_add]
  have := Nat.le_pow_clog (b := 2) (by decide) (n + 1)
  omega

/-- Verified closed inference on a min-CRCW PRAM. The two kernels share
the same proposal workspace. The bounds count execution of a supplied program
on validated, scope-resolved rows and exclude parsing, validation and resolution. -/
@[expose] def minCrcwSolver (fit : crcwWorkspaceWords n ≤ M) (width : M ≤ 2 ^ w) :
    ClosedSolver .minCrcw n M (16 * (n + 1)) w where
  fit := crcwWorkspace_fixedFits fit
  width := width
  capacity := le_rfl
  kernels := crcwKernels fit
  spanFactor := 3240
  spaceFactor := 60
  bounds d := by
    obtain ⟨pub, label⟩ := crcwKernels_limits (w := w) fit
    have used := (workspace _ _ (crcwWorkspace_fixedFits fit)).limit_estimate (crcwKernels fit)
      pub label.le (workspace_exponent _) d
    have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
    have time := inferenceLimits_time n M d ⟨0, 0, M⟩
      (ComponentLabeling.MinimumScatter.limit (3 * n + (3 * n + 2 * n)) M)
      (b := 0) (s := 13) (Nat.zero_le _) (Nat.le_mul_of_pos_right _ pos)
    have lab : (crcwLimit (3 * n) (2 * n) M).liveWords ≤ M + (32 * n + 1) := by
      rw [crcwLimit, labelingLimit, labelingLimitWithin_space]
      dsimp only [ComponentLabeling.MinimumScatter.limit]
      omega
    exact ⟨used.1.trans time, used.2.2.trans
      (max_le le_rfl (max_le (lab.trans (by omega)) (Nat.le_add_right _ _)))⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
