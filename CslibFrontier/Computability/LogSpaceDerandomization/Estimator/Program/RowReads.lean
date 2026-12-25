/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedRows
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits

/-!
# The digit procedures of a row call

The procedures that answer digits of a row call (`RowCallData`) receive the call through the
row-call interface (`RowArgIdx.call`: arguments in registers, environment and suffixes in the
shared global registers) and the cursor in its global register (`RowCallIdx.curAt`). This file
states what three of them answer, as specifications that other procedures assume at their
numbers:

* `RowDigitProc`: the digits of the row, `cappedRowRead`.
* `EntryOperandProc`: the first signal of the final clamped row at the endpoint of a retained
  ordinal, zero if the ordinal has no position (`entryOperandRead`). The ordinal is the port
  argument. The endpoint is never an argument: the exposure test reads the entry by ordinal at
  the source cursor (the space rule of the evaluator: no position is held across a call).
* `FinalRankProc`: the padded rank of the final clamped row (`finalRankRead`).

The reads on stored calls agree with the reads of the estimator on its tasks
(`entryOperandRead_ofTask`, `finalRankRead_ofTask`), and the prefixes read by the exposure test
are prefixes of these digits (`encodedEntry_eq_entryOperandRead`, `encodedRank_eq_finalRankRead`).

The procedures are specified with the need `α * M + c₀` at budget `M` (the budget argument) and
place slope `D`, so that a caller at budget `M` pays them from its own `α * M` potential.

## Main definitions

* `RowCallData.taskRead`: a read of a task on a stored call.
* `entryOperandRead`, `finalRankRead`: the reads on a stored call, through `taskRead`.
* `RowDigitProc`, `EntryOperandProc`, `FinalRankProc`: the specifications.

## Main results

* `RowCallData.taskRead_ofTask`, `entryOperandRead_ofTask`, `finalRankRead_ofTask`: agreement on
  the calls of tasks.
* `encodedEntry_eq_entryOperandRead`, `encodedRank_eq_finalRankRead`: the values of the exposure
  test are prefixes of the digits.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable (P : ℕ) [Fact P.Prime]

/-- A read of a task on a stored call: the read `f` of its task, budget and environment, or `d`
if the call stores an invalid frame. -/
@[expose] noncomputable def RowCallData.taskRead {α : Type} (r : RowCallData concreteParams.m)
    (f : RowTask P concreteParams → ℕ → Environment P 3 → α) (d : α) : α :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t then
    f (r.task.toTask h.1 h.2) r.clock (toEnv P r.environment)
  else d

/-- The first signal of the final clamped row of a stored call at cursor `z`, at the endpoint of
the retained ordinal `r.port`, zero without a position. A call that stores an invalid frame reads
zero. -/
@[expose] noncomputable def entryOperandRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (r : RowCallData concreteParams.m)
    (z : ℕ) : ℕ → Dig :=
  RowCallData.taskRead P r (fun τ M σ =>
    (encodedStreams read p N ζBits ηBits c margin τ M σ z).firstRankOperand
      (encodedPos read p N ζBits ηBits c margin τ M σ z) r.port) fun _ => zeroDig

/-- The padded rank of the final clamped row of a stored call at cursor `z`. A call that stores
an invalid frame reads zero. -/
@[expose] noncomputable def finalRankRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (r : RowCallData concreteParams.m)
    (z : ℕ) : ℕ → Dig :=
  RowCallData.taskRead P r (fun τ M σ =>
    (encodedStreams read p N ζBits ηBits c margin τ M σ z).finalRankDigits
      (encodedPos read p N ζBits ηBits c margin τ M σ z) concreteParams.K
      (NormalizedMoments.compatibleCapacity concreteParams.K 1 0)) fun _ => zeroDig

variable {P}

/-- On the call of a task, a task read is the read of the task. -/
theorem RowCallData.taskRead_ofTask {α : Type} (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (f : RowTask P concreteParams → ℕ → Environment P 3 → α) (d : α)
    (port : ℕ) : RowCallData.taskRead P ⟨.ofTask τ, M, ofEnv σ, port⟩ f d = f τ M σ := by
  rw [RowCallData.taskRead, dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv]

theorem entryOperandRead_ofTask (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (i : ℕ) (x : ZMod P) :
    entryOperandRead P read p N ζBits ηBits c margin ⟨.ofTask τ, M, ofEnv σ, i⟩ x.val =
      (encodedStreams read p N ζBits ηBits c margin τ M σ x).firstRankOperand
        (encodedPos read p N ζBits ηBits c margin τ M σ x) i := by
  rw [entryOperandRead, RowCallData.taskRead_ofTask, ZMod.natCast_zmod_val]

theorem finalRankRead_ofTask (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (i : ℕ) (x : ZMod P) :
    finalRankRead P read p N ζBits ηBits c margin ⟨.ofTask τ, M, ofEnv σ, i⟩ x.val =
      (encodedStreams read p N ζBits ηBits c margin τ M σ x).finalRankDigits
        (encodedPos read p N ζBits ηBits c margin τ M σ x) concreteParams.K
        (NormalizedMoments.compatibleCapacity concreteParams.K 1 0) := by
  rw [finalRankRead, RowCallData.taskRead_ofTask, ZMod.natCast_zmod_val]

/-- **The entry of the exposure test by ordinal.** At the endpoint `y` of the ordinal `i`, the
entry read by the exposure test is the prefix of the entry operand of the ordinal, read at the
source cursor. -/
theorem encodedEntry_eq_entryOperandRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision : ℕ) (τ : RowTask P concreteParams)
    (M : ℕ) (σ : Environment P 3) (i : ℕ) (x y : ZMod P)
    (hy : encodedPos read p N ζBits ηBits c margin τ M σ x i = some y) :
    encodedEntry read p N ζBits ηBits c margin precision τ M σ x y =
      (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
        (entryOperandRead P read p N ζBits ηBits c margin ⟨.ofTask τ, M, ofEnv σ, i⟩ x.val
          t).val) precision := by
  rw [entryOperandRead_ofTask, encodedEntry]
  simp only [RetentionInputDigits.firstRankOperand, hy, Option.elim_some]

/-- The rank read by the exposure test is the prefix of the final rank digits. -/
theorem encodedRank_eq_finalRankRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision : ℕ) (τ : RowTask P concreteParams)
    (M : ℕ) (σ : Environment P 3) (i : ℕ) (x : ZMod P) :
    encodedRank read p N ζBits ηBits c margin precision τ M σ x =
      (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun t =>
        (finalRankRead P read p N ζBits ηBits c margin ⟨.ofTask τ, M, ofEnv σ, i⟩ x.val
          t).val) precision := by
  rw [finalRankRead_ofTask, encodedRank]

/-! ### Specifications -/

variable (P) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
  (Y : RowCallIdx) (A : RowArgIdx) (read : DescriptorRead concreteParams.m)
  (p : EstimatorParams) (J D α c₀ : ℕ)

/-- **The row digit procedure.** At every budget `M` in the budget argument, the procedure `d`
answers the digits `cappedRowRead` of the row call of its arguments at the cursor, with need
`α * M + c₀` (and `D` per place). -/
@[expose] def RowDigitProc (N ζBits ηBits c margin precision K : ℕ) : Prop :=
  ∀ M, DigitProc Q w W G pl d (fun g => Ok g ∧ g.getD A.budget 0 = M)
    (fun g t => (cappedRowRead P read p N ζBits ηBits c margin precision K
      (A.call concreteParams.m Y g) (Y.curAt g) t).val) J D (α * M + c₀)

/-- **The entry operand procedure.** At every budget `M`, the procedure `d` answers the digits
`entryOperandRead` of the row call of its arguments at the cursor: the first signal at the
endpoint of the ordinal in the port argument, with need `α * M + c₀`. -/
@[expose] def EntryOperandProc (N ζBits ηBits c margin : ℕ) : Prop :=
  ∀ M, DigitProc Q w W G pl d (fun g => Ok g ∧ g.getD A.budget 0 = M)
    (fun g t => (entryOperandRead P read p N ζBits ηBits c margin
      (A.call concreteParams.m Y g) (Y.curAt g) t).val) J D (α * M + c₀)

/-- **The final rank procedure.** At every budget `M`, the procedure `d` answers the digits
`finalRankRead` of the row call of its arguments at the cursor, with need `α * M + c₀`. -/
@[expose] def FinalRankProc (N ζBits ηBits c margin : ℕ) : Prop :=
  ∀ M, DigitProc Q w W G pl d (fun g => Ok g ∧ g.getD A.budget 0 = M)
    (fun g t => (finalRankRead P read p N ζBits ηBits c margin
      (A.call concreteParams.m Y g) (Y.curAt g) t).val) J D (α * M + c₀)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
