/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelInference
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProgram
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Processor, workspace and cost bounds for conditional STLC inference

A concrete layout gives a linear number of words and processors before
accounting for the backends. Backends may use the allotted shared workspace
and their own local words. All costs refer to the actual closed-array program.

## Main results

* `workspace_linear` bounds the shared layout by `51 * (n + 1)` words.
  `InferenceLayout.limit_estimate` separates the kernel costs from those of the
  compiler, round controller and peeling loop.
* `inferenceLimits_time` bounds the run in terms of descriptor sorting and
  proposal scattering with Liu–Tarjan labeling.
* `ClosedSolver.spec` decides typability of a resolved array of *n* rows within
  `ClosedSolver.limit (3 * n + 1)`, including rejection.
* `ClosedSolver.of_principalDepth` gives `ClosedSolver.limit (D + 1)` and acceptance
  at joint principal depth *D*. With fixed solver factors, the span is
  `O(D log²(n + 2))`. Active work is bounded by the processor count times span.
  Peak storage is `M + O(n + 1)` words, including the shared memory of size *M*.

Both theorems measure execution of a supplied program. They exclude parsing,
scope resolution, input validation, generation and storage of the program,
and expansion of the output DAG. The specification permits overwriting the input.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM Untyped TermRewriting.RankedTermGraph.Parallel
open PRAM.ComponentLabeling.LiuTarjan

variable {n M P w : ℕ} {rule : WriteRule}

/-- Round flags and peeling use the smallest power of two covering 3*n + 1. -/
@[expose] def scratchExponent (n : ℕ) : ℕ := Nat.clog 2 (3 * n + 1)

/-- End of the graph, flags and two control words. The output table and
the labeling workspace can use the same addresses starting here. -/
@[expose] def tableBase (n : ℕ) : ℕ := 33 * n + 2 ^ scratchExponent n + 2

/-- The fixed workspace includes the four output columns. -/
@[expose] def workspaceWords (n : ℕ) : ℕ :=
  tableBase n + 4 * (3 * n)

/-- A linear address layout of all shared solver data, with extra room when
the supplied memory is larger than its fixed workspace size. -/
@[expose] def workspace (n M : ℕ) (capacity : workspaceWords n ≤ M) :
    InferenceLayout n M :=
  let v := 3 * n
  let s := 2 * n
  let e := scratchExponent n
  let q := 2 ^ e
  have hq : v + 1 ≤ q := Nat.le_pow_clog Nat.one_lt_two _
  let flags := 7 * v + 6 * s
  let base := flags + q + 2
  have tableFits : base + 4 * v ≤ M := by
    change 33 * n + q + 2 + 4 * (3 * n) ≤ M at capacity
    dsimp [base, flags, v, s]
    omega
  let graph : ChildRequests.Layout v s M := ⟨3 * v, by omega⟩
  let round : RoundLayout v s M :=
    ⟨graph, e, ⟨flags, by omega⟩, by dsimp [graph, flags]; omega,
      max_le (by omega) (by dsimp [s, v] at *; omega),
      ⟨flags + q, by omega⟩, ⟨flags + q + 1, by omega⟩, le_rfl,
      by change flags + q < flags + q + 1; omega⟩
  -- The compiler uses the prefix that will later hold the publication buffer.
  have prefixFits : 7 * n ≤ M := by
    unfold workspaceWords tableBase at capacity
    omega
  ⟨⟨round, base, tableFits, by change flags + q + 1 < base; omega⟩,
    ⟨0, 3 * n, by omega, by omega, .inl (Nat.zero_add _).le⟩⟩

/-- The canonical layout has logarithmic flag-reduction depth. -/
@[simp] theorem workspace_exponent (fit : workspaceWords n ≤ M) :
    (workspace n M fit).finish.round.exponent = scratchExponent n := rfl

/-- The shared workspace and the number of lanes used by reductions are linear. -/
theorem workspace_linear (n : ℕ) :
    workspaceWords n ≤ 51 * (n + 1) ∧ 2 ^ scratchExponent n ≤ 16 * (n + 1) := by
  have hq : 2 ^ scratchExponent n ≤ 2 * (3 * n + 1) :=
    Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero (3 * n))
  unfold workspaceWords tableBase
  omega

/-- Shared words for the fixed data and one Liu–Tarjan workspace. Both write
rules use this prefix. Minimum writes need no additional sorting space. -/
@[expose] def crcwWorkspaceWords (n : ℕ) : ℕ :=
  tableBase n + workspaceSize (3 * n) (2 * n)

theorem crcwWorkspace_fixedFits (fit : crcwWorkspaceWords n ≤ M) : workspaceWords n ≤ M := by
  unfold workspaceWords
  unfold crcwWorkspaceWords workspaceSize at fit
  omega

theorem crcwWorkspaceWords_le (n : ℕ) : crcwWorkspaceWords n ≤ 85 * (n + 1) := by
  have fixed := (workspace_linear n).1
  unfold workspaceWords at fixed
  unfold crcwWorkspaceWords workspaceSize
  omega

/-- Size of the logarithmic overhead expressed in terms of the source row count. -/
private theorem scratchExponent_le (n : ℕ) : scratchExponent n ≤ Nat.clog 2 (n + 2) + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
  omega

/-- Factored resource bound in terms of input size, iteration count and the
kernel bounds. The shared capacity counts toward peak live space. -/
@[expose] def inferenceLimits (n M d : ℕ) (sort cc : Usage) : Usage :=
  ⟨(d + 1) * (456 + 32 * Nat.clog 2 (n + 2) + 2 * sort.time + 2 * cc.time),
   (d + 1) * (1100 * (n + 1) + 2 * sort.work + 2 * cc.work),
   max (M + 60 * (n + 1)) (max cc.liveWords sort.liveWords)⟩

-- Charge setup and the terminal guard once. Each round and each peeling wave
-- can occur at most k times. This arithmetic applies to both time and work.
private theorem scale_cost {k initial guard body finish wave bound : ℕ}
    (positive : 0 < k) (single : initial + guard + finish + body + wave ≤ bound) :
    initial + (k * body + guard + (finish + k * wave)) ≤ k * bound := by
  have fixed := Nat.le_mul_of_pos_left (initial + guard + finish) positive
  refine le_trans ?_ (Nat.mul_le_mul_left k single)
  rw [Nat.mul_add, Nat.mul_add k (initial + guard + finish)]
  omega

/-- Common upper bound for direct publication and publication by sorting records. -/
@[expose] def publicationLimit (n M : ℕ) (sort : Usage) : Usage :=
  ⟨35 + sort.time, 5 + 30 * n + sort.work, max (M + 2 * n) sort.liveWords⟩

/-- A common bound at principal depth on success and at the vertex count
on all inputs. The sort cost is zero for direct publication. Both labeling sites
use the same code and resource bound. -/
theorem InferenceLayout.limit_estimate (layout : InferenceLayout n M)
    (kernels : layout.finish.round.Kernels rule P w) {sort cc : Usage}
    (pub : kernels.publisher.limit ≤ (publicationLimit (3 * n) M sort))
    (label : kernels.labeling.limit ≤ cc)
    (exp : layout.finish.round.exponent = scratchExponent n) (d : ℕ) :
    (layout.limit kernels d (d + 1)) ≤ (inferenceLimits n M d sort cc) := by
  have hp : 2 ^ scratchExponent n ≤ 2 * (3 * n + 1) :=
    Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero (3 * n))
  have helog := scratchExponent_le n
  obtain ⟨pt, pw, ps⟩ := pub
  obtain ⟨lt, lw, ls⟩ := label
  simp only [publicationLimit] at pt pw ps
  simp only [InferenceLayout.limit, Usage.le_iff, Usage.thenDo_time, Usage.thenDo_work,
    Usage.thenDo_liveWords, Usage.loopLimit, setupLimit, RoundLayout.limit, FinishLayout.limit,
    inferenceLimits, exp, max_le_iff]
  refine ⟨scale_cost (Nat.succ_pos d) ?_, scale_cost (Nat.succ_pos d) ?_, ?_⟩ <;> omega

/-- An array with at most eight slots per row has a logarithmic height bound. -/
private theorem input_log_bound {slots n : ℕ} (h : slots ≤ 8 * n) :
    Nat.clog 2 slots ≤ 4 * Nat.clog 2 (n + 2) := by
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  refine le_trans (b := Nat.clog 2 (n + 2) + 3) (Nat.clog_le_of_le_pow ?_) (by omega)
  have high := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
  rw [Nat.pow_add]
  change slots ≤ 2 ^ Nat.clog 2 (n + 2) * 8
  omega

/-- Logarithmic descriptor and scatter costs give quadratic logarithmic span
per unit of depth. One scatter precedes the shortcuts of each labeling
round. Descriptor sorting runs once per publication. -/
theorem inferenceLimits_time (n M depth : ℕ) (sort scatter : Usage) {b s : ℕ}
    (descTime : sort.time ≤ b * Nat.clog 2 (n + 2))
    (scatterTime : scatter.time ≤ s * Nat.clog 2 (n + 2)) :
    (inferenceLimits n M depth sort (labelingLimit (3 * n) (2 * n) M scatter)).time ≤
      (depth + 1) * ((3032 + 2 * b + 16 * s) * (Nat.clog 2 (n + 2)) ^ 2) := by
  let L := Nat.clog 2 (n + 2)
  let ℓ := Nat.clog 2 (3 * n)
  let t := (3 * n + 2 * n).log2
  have pos : 1 ≤ L := Nat.clog_pos (b := 2) (by decide) (by omega)
  have square : L ≤ L ^ 2 := by simpa [sq] using Nat.mul_le_mul_left L pos
  change scatter.time ≤ s * L at scatterTime
  have small : ℓ ≤ 4 * L := input_log_bound (by omega)
  have test : t ≤ 4 * L := by
    rw [show t = Nat.log 2 (3 * n + 2 * n) from Nat.log2_eq_log_two]
    exact (Nat.log_le_clog _ _).trans (input_log_bound (by omega))
  have body : 85 + scatter.time + ℓ * 8 + 8 * t ≤ (149 + s) * L := by
    rw [Nat.add_mul]
    omega
  have component : (labelingLimit (3 * n) (2 * n) M scatter).time ≤
      (1272 + 8 * s) * L ^ 2 := by
    rw [labelingLimit, labelingLimitWithin_time]
    calc
      _ ≤ 80 * L ^ 2 + 8 * L * ((149 + s) * L) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) body)
      _ = _ := by ring
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 488 * L ^ 2 + 2 * (b * L ^ 2) + 2 * ((1272 + 8 * s) * L ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (descTime.trans (Nat.mul_le_mul_left _ square))))
        (Nat.mul_le_mul_left _ component)
    _ = _ := by ring

/-- A concrete implementation chooses a layout and two kernels for the configured
word width and processor count. The two constants bound time per iteration and
additional live words, respectively. -/
structure ClosedSolver (rule : WriteRule) (n M P w : ℕ) where
  /-- The fixed compiler and graph workspace fits in shared memory. -/
  fit : workspaceWords n ≤ M
  /-- Every shared address fits in one word. -/
  width : M ≤ 2 ^ w
  /-- The compiler and reduction stages fit on this many processors. -/
  capacity : 16 * (n + 1) ≤ P
  /-- Implementations of constructor publication and component labeling. -/
  kernels : (workspace n M fit).finish.round.Kernels rule P w
  /-- Coefficient of the squared logarithm in the per-iteration span. -/
  spanFactor : ℕ
  /-- Number of local words per row, including the constant overhead for empty tables. -/
  spaceFactor : ℕ
  /-- Combined costs of setup, saturation, and the final cycle test. -/
  bounds : ∀ d, let cost := (workspace n M fit).limit kernels d (d + 1)
    cost.time ≤ (d + 1) * (spanFactor * (Nat.clog 2 (n + 2)) ^ 2) ∧
    cost.liveWords ≤ M + spaceFactor * (n + 1)

namespace ClosedSolver

variable (solver : ClosedSolver rule n M P w)

/-- The layout is determined by the row count and shared capacity. -/
abbrev layout : InferenceLayout n M := workspace n M solver.fit

/-- A program for all resolved arrays with `n` rows. -/
def program : Program P :=
  solver.layout.program solver.kernels

/-- The span bound for `k` iterations, all active work and peak live storage.
The processor count bounds the work done during each time step. -/
@[expose] def limit (k : ℕ) : Usage :=
  let span := k * (solver.spanFactor * (Nat.clog 2 (n + 2)) ^ 2)
  ⟨span, P * span, M + solver.spaceFactor * (n + 1)⟩

variable {Var : Type*} {rows : Fin n → ScopedRow n} {root : Fin n} {t : Term Var}
  (source : ResolvedLayout rows [] root t) (covers : source.preorder.Perm (List.finRange n))
  (memory : Memory M w) (encoded : solver.layout.compiler.Encodes memory rows)

include covers encoded

private theorem run_bounded (Base : Type*) {d : ℕ}
    (bound : 3 * n ≤ d ∨ principalDepth t ≤ d) :
    solver.program.FramedSpec rule memory Set.univ (solver.limit (d + 1))
      (fun m => (solver.layout.Accepts m ↔ principalDepth t < ⊤) ∧
        ∃ waves, InferenceResult solver.layout Base rows m waves) := by
  obtain ⟨out, run, frame, cost, result⟩ := solver.layout.program_spec solver.kernels
    solver.capacity ((workspace_linear n).2.trans solver.capacity) source covers memory encoded
    solver.width Base bound
  have time := cost.1.trans (solver.bounds d).1
  have work := (Program.work_bounds run).2
  have lanes := solver.capacity
  rw [max_eq_right (show 1 ≤ P by omega)] at work
  exact ⟨out, run, frame, ⟨time, work.trans (Nat.mul_le_mul_left _ time),
    cost.2.2.trans (solver.bounds d).2⟩, result⟩

/-- Every valid encoding terminates within the vertex-count bound. The program
accepts exactly when the original term has finite principal depth. Executing the
supplied program may overwrite the rows. The cost excludes parsing, input
validation and scope resolution. -/
theorem spec (Base : Type*) :
    solver.program.FramedSpec rule memory Set.univ (solver.limit (3 * n + 1))
      (fun m => (solver.layout.Accepts m ↔ principalDepth t < ⊤) ∧
        ∃ waves, InferenceResult solver.layout Base rows m waves) :=
  solver.run_bounded source covers memory encoded Base (.inl le_rfl)

/-- At finite joint principal depth `D` the program accepts. The quotient
first finishes peeling at wave `D + 1`. Execution takes at most
`(D + 1) * spanFactor * clog₂(n + 2)²` time.
The shared descriptor table contains the principal types at all original ports.
As in `spec`, the supplied program may overwrite the rows. Its execution bound
excludes parsing, input validation and scope resolution. -/
theorem of_principalDepth (Base : Type*) {D : ℕ} (depth : principalDepth t = D) :
    solver.program.FramedSpec rule memory Set.univ (solver.limit (D + 1))
      (fun m => solver.layout.Accepts m ∧ InferenceResult solver.layout Base rows m (D + 1)) := by
  have run := solver.run_bounded source covers memory encoded Base (.inr depth.le)
  refine run.map ?_
  rintro m ⟨iffDepth, waves, result⟩
  have accepted := iffDepth.mpr (depth.trans_lt (ENat.natCast_lt_top D))
  have count := result.waves_eq_principalDepth source covers accepted
  rw [depth] at count
  have eq : waves = D + 1 := by exact_mod_cast count
  exact ⟨accepted, eq ▸ result⟩

end ClosedSolver

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
