/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelResources
public import CslibFrontier.Algorithms.PRAM.Unification.CREW
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Parallel STLC with exclusive writes

Constructor publication and component labeling both scatter minima by
sorting pairs of targets and candidates. The two sorts reuse the same
workspace. The supplied program may overwrite the input.
The bounds cover execution on validated, scope-resolved rows. They exclude
parsing, validation, scope resolution, program generation and storage, and
expansion of the result graph into trees.

## Main results

* `crewSolver` supplies `ClosedSolver.spec` and `ClosedSolver.of_principalDepth` on
  at most `224 * (n + 1)` processors by `crewWorkers_le`. At joint depth *D*, time is at most
  `262344 * (D + 1) * clog₂(n + 2)²`, hence `O(D log² n)`.
* `crewWorkspaceWords_le` and `crewWidth` give sufficient shared space and word
  width, respectively `O(n)` and `O(log n)`. With `341 * (n + 1)` shared words,
  `ClosedSolver.limit` bounds peak storage by `2133 * (n + 1)` words including registers.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM TermRewriting.RankedTermGraph.Parallel
open PRAM.ComponentLabeling.LiuTarjan PRAM.ComponentLabeling.MinimumScatter

variable {n M w : ℕ}

/-- Shared words for the solver, connectivity proposals and the largest record sort. -/
@[expose] def crewWorkspaceWords (n : ℕ) : ℕ :=
  crcwWorkspaceWords n + Cole.permutationWords (8 * n)

/-- A single worker pool for the solver and the two sorts. -/
@[expose] def crewWorkers (n : ℕ) : ℕ :=
  max (16 * (n + 1)) (14 * Cole.padded (8 * n))

/-- Cardinality needed for shared addresses and the largest packed proposal. -/
@[expose] def crewWordBound (n M : ℕ) : ℕ :=
  max M ((proposalBound (3 * n) + 1) * Cole.padded (8 * n))

theorem crewWorkspace_fixedFits (fit : crewWorkspaceWords n ≤ M) : workspaceWords n ≤ M :=
  crcwWorkspace_fixedFits ((Nat.le_add_right _ _).trans fit)

private theorem padded_le {k : ℕ} (len : k ≤ 8 * n) : Cole.padded k ≤ 16 * (n + 1) :=
  (Nat.two_pow_clog_two_le k).trans (by omega)

theorem crewWorkspaceWords_le (n : ℕ) : crewWorkspaceWords n ≤ 341 * (n + 1) := by
  have fixed := crcwWorkspaceWords_le n
  have pad := padded_le (n := n) le_rfl
  rw [crewWorkspaceWords, Cole.permutationWords_eq]
  omega

theorem crewWorkers_le (n : ℕ) : crewWorkers n ≤ 224 * (n + 1) := by
  have pad := padded_le (n := n) le_rfl
  unfold crewWorkers
  omega

/-- The compiler reserves three vertices and two edge slots per row. -/
def crewKernels (fit : crewWorkspaceWords n ≤ M) (width : crewWordBound n M ≤ 2 ^ w) :
    (workspace n M (crewWorkspace_fixedFits fit)).finish.round.Kernels .crew (crewWorkers n) w :=
  have slots : 3 * n + (3 * n + 2 * n) = 8 * n := by omega
  (workspace n M (crewWorkspace_fixedFits fit)).finish.round.crewKernels (tableBase n)
    (by simp only [workspace, tableBase]; omega)
    (by rw [slots]; exact fit)
    (by
      rw [slots, Cole.bankSize, Nat.pow_succ, crewWorkers]
      change 7 * (Cole.padded (8 * n) * 2) ≤ _
      omega)
    (by rw [slots]; exact (le_max_right _ _).trans width)

/-- Sorting one constructor proposal per vertex. -/
private def crewAnchorSortLimit (n M : ℕ) : Usage :=
  Cole.recordLimit (3 * n) 2 M 11 3

/-- CREW hook bound, including sorting and exclusive publication. -/
private def crewScatterLimit (n M : ℕ) : Usage :=
  (Cole.recordLimit (3 * n + (3 * n + 2 * n)) 2 M 11 3).thenDo
    (ComponentLabeling.MinimumScatter.crewLimit (3 * n + (3 * n + 2 * n)) M)

/-- The component bound for a fixed-size table of two edges per source row. -/
private def crewComponentLimit (n M : ℕ) : Usage :=
  labelingLimit (3 * n) (2 * n) M (crewScatterLimit n M)

private theorem crewKernels_limits (fit : crewWorkspaceWords n ≤ M)
    (width : crewWordBound n M ≤ 2 ^ w) :
    let kernels := crewKernels fit width
    kernels.publisher.limit ≤ publicationLimit (3 * n) M (crewAnchorSortLimit n M) ∧
      kernels.labeling.limit = crewComponentLimit n M := by
  dsimp only [crewKernels]
  refine ⟨(RoundLayout.crewKernels_limits _ _ _ _ _ _).1.le.trans ?_,
    (RoundLayout.crewKernels_limits _ _ _ _ _ _).2⟩
  simp only [publicationLimit, crewAnchorSortLimit, Usage.le_iff]
  omega

/-- Any two-field publication sort within the proposal capacity fits the same live bound. -/
theorem crewRecordLimit_space {slots : ℕ} (h : slots ≤ 8 * n) :
    (Cole.recordLimit slots 2 M 11 3).liveWords ≤ M + 1792 * (n + 1) := by
  have padded := padded_le h
  apply Cole.recordLimit_space
  · omega
  · rw [Cole.bankSize, Nat.pow_succ]
    change 56 * (Cole.padded slots * 2) ≤ _
    omega
  · omega

/-- Logarithmic width fits all addresses, labels and packed keys at linear capacity. -/
theorem crewWidth (n : ℕ) :
    crewWordBound n (341 * (n + 1)) ≤ 2 ^ (9 + 3 * Nat.clog 2 (n + 1)) := by
  have key : proposalBound (3 * n) + 1 ≤ 9 * (n + 1) ^ 2 := by
    unfold proposalBound
    ring_nf
    omega
  have packed : (proposalBound (3 * n) + 1) * Cole.padded (8 * n) ≤ 144 * (n + 1) ^ 3 := by
    refine (Nat.mul_le_mul key (padded_le (n := n) le_rfl)).trans ?_
    exact le_of_eq (by ring)
  have linear : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have padded := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (n + 1)) 3
  rw [Nat.add_comm 9, pow_add, Nat.mul_comm 3, pow_mul]
  unfold crewWordBound
  omega

/-- Closed inference on a CREW PRAM with a shared sorting workspace. -/
@[expose] def crewSolver (fit : crewWorkspaceWords n ≤ M) (width : crewWordBound n M ≤ 2 ^ w) :
    ClosedSolver .crew n M (crewWorkers n) w where
  fit := crewWorkspace_fixedFits fit
  width := (le_max_left _ _).trans width
  capacity := le_max_left _ _
  kernels := crewKernels fit width
  spanFactor := 262344
  spaceFactor := 1792
  bounds d := by
    obtain ⟨pub, label⟩ := crewKernels_limits fit width
    have used := (workspace _ _ (crewWorkspace_fixedFits fit)).limit_estimate
      (crewKernels fit width) pub label.le (workspace_exponent _) d
    let L := Nat.clog 2 (n + 2)
    let slots := 3 * n + (3 * n + 2 * n)
    have pos : 1 ≤ L := Nat.clog_pos (b := 2) (by decide) (by omega)
    have len : slots ≤ 8 * n := by unfold slots; omega
    have descTime : (crewAnchorSortLimit n M).time ≤ (40 + 2 * 13014) * L := by
      have small := input_log_bound (n := n) (slots := 3 * n) (by omega)
      rw [crewAnchorSortLimit, Cole.recordLimit_time]
      omega
    have scatterTime : (crewScatterLimit n M).time ≤ (54 + 2 * 13014) * L := by
      have small := input_log_bound len
      change (Cole.recordLimit slots 2 M 11 3).time + 14 ≤ _
      rw [Cole.recordLimit_time]
      omega
    have span := inferenceLimits_time n M d _ _ descTime scatterTime
    have desc : (crewAnchorSortLimit n M).liveWords ≤ M + 1792 * (n + 1) :=
      crewRecordLimit_space (by omega)
    have scatter : (crewScatterLimit n M).liveWords ≤ M + 1792 * (n + 1) := by
      change max (Cole.recordLimit slots 2 M 11 3).liveWords (M + slots * 2) ≤ _
      exact max_le (crewRecordLimit_space len) (by omega)
    have components : (crewComponentLimit n M).liveWords ≤ M + 1792 * (n + 1) := by
      rw [crewComponentLimit, labelingLimit, labelingLimitWithin_space]
      exact max_le (by omega) scatter
    exact ⟨used.1.trans span, used.2.2.trans (max_le (by omega) (max_le components desc))⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
