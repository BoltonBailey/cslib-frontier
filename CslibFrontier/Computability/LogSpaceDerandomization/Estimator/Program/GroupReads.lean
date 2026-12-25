/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowReads

/-!
# The updated entry procedure of a group of the clamped row

The final clamped row of a task (`encodedRowDigits`) is the clamped row after the last group of
`encodedGroupDigits`. This file names the entry after a group at a retained ordinal
(`encodedUpdatedEntry`), read at the source cursor and by ordinal, never by endpoint (the space
rule of the evaluator: no endpoint is held across a call).

It states this read on stored calls (`RowCallData`, through `RowCallData.taskRead` of `RowReads`)
and specifies the procedure that answers it (`UpdatedEntryProc`). The group, the ordinal and the
signal are argument registers (`GroupArgIdx`), and a procedure is called only at a scheduled group
`j < groups M` (`GroupArgIdx.At`). The need of a procedure of group `j` at budget `M` is
`α * M - β * d_j + c₀` with `d_j = dyadicSlack (groups M) j`, so that a procedure of group `j`
pays one of group `j - 1` from the margin `β * d_j` (`groupNeed_pred_add_le`).

The final reads of `RowReads` are reads of the last group (`entryOperandRead_eq_updatedEntryRead`),
so the updated entry procedure at the last group is an entry operand procedure
(`UpdatedEntryProc.entryOperandProc`).

## Main definitions

* `encodedUpdatedEntry`: the entry after a group at a retained ordinal.
* `GroupArgIdx`, `GroupArgIdx.At`, `groupNeed`: the argument registers, the registers of a call
  at a scheduled group, and the need of a group.
* `UpdatedEntryAt`, `UpdatedEntryProc`: the specification at one group and at every group.

## Main results

* `entryOperandRead_eq_updatedEntryRead`: the entry operand is the first signal of the updated
  entry of the last group.
* `groupNeed_pred_add_le`: the need of a group pays the need of the previous group with the
  margin of the group.
* `UpdatedEntryProc.entryOperandProc`: the updated entry procedure at the last group is an entry
  operand procedure.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-! ### The reads of a group of a task -/

section Task

variable [NeZero P]

/-- **The updated entry** after the group `j` at the retained ordinal `o`; zero without a
position. It describes the clamped row for a scheduled group `j < groups M`. -/
@[expose] noncomputable def encodedUpdatedEntry (j o : ℕ) (ν : Fin 2) : ℕ → Dig :=
  let next := encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (j + 1)
  (next.position o).elim (fun _ => zeroDig) fun y => next.coordinate y ν

/-- Every budget has a last group. -/
private theorem groups_eq_succ : groups M = (groups M - 1) + 1 := by
  simp [groups]

/-- **The entry operand is the first signal of the updated entry of the last group.** -/
theorem firstRankOperand_eq_updatedEntry (i : ℕ) :
    (encodedStreams read p N ζBits ηBits c margin τ M σ x).firstRankOperand
        (encodedPos read p N ζBits ηBits c margin τ M σ x) i =
      encodedUpdatedEntry read p N ζBits ηBits c margin τ M σ x (groups M - 1) i 0 := by
  funext t
  simp only [RetentionInputDigits.firstRankOperand, encodedStreams, encodedPos, encodedRowDigits,
    encodedUpdatedEntry, ← groups_eq_succ]
  cases (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (groups M)).position i <;> rfl

end Task

/-! ### Reads on stored calls -/

variable [Fact P.Prime]

/-- **The entry operand is the first signal of the updated entry of the last group**, on every
stored call. -/
theorem entryOperandRead_eq_updatedEntryRead (r : RowCallData concreteParams.m) (z : ℕ) :
    entryOperandRead P read p N ζBits ηBits c margin r z =
      RowCallData.taskRead P r (fun τ M' σ =>
        encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ z (groups M' - 1) r.port 0)
        fun _ => zeroDig := by
  rw [entryOperandRead, RowCallData.taskRead, RowCallData.taskRead]
  split_ifs
  · exact firstRankOperand_eq_updatedEntry ..
  · rfl

/-! ### Specifications -/

/-- Registers of the arguments of a group procedure besides the row call: the group, the
retained ordinal, and the signal. -/
structure GroupArgIdx where
  /-- The group `j`. -/
  group : ℕ
  /-- The retained ordinal. -/
  index : ℕ
  /-- The signal `ν`. -/
  signal : ℕ

variable (P) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
  (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- The registers of a call at budget `M` and a scheduled group `j < groups M`. -/
@[expose] def GroupArgIdx.At (A : RowArgIdx) (E : GroupArgIdx) (Ok : List ℕ → Prop) (M j : ℕ)
    (g : List ℕ) : Prop :=
  Ok g ∧ g.getD A.budget 0 = M ∧ g.getD E.group 0 = j ∧ j < groups M

/-- The need of a procedure of group `j` at budget `M`. -/
@[expose] def groupNeed (α β c₀ M j : ℕ) : ℕ := α * M - β * dyadicSlack (groups M) j + c₀

omit [Fact P.Prime] in
/-- **The margin of a group.** With `β ≤ α`, the need of a procedure of a group `j > 0` pays one
of the group `j - 1` from the margin `β * dyadicSlack (groups M) j`: the slack of the group
`j - 1` is twice that of `j` and at most `M`, so neither subtraction floors. -/
theorem groupNeed_pred_add_le {α β c₀ M j : ℕ} (hβ : β ≤ α) (hj : 0 < j) (hjM : j < groups M) :
    groupNeed α β c₀ M (j - 1) + β * dyadicSlack (groups M) j ≤ groupNeed α β c₀ M j := by
  have h2 := dyadicSlack_succ (m := groups M) (i := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at h2
  have hM : M ≠ 0 := by
    rintro rfl
    simp [groups] at hjM
    omega
  have h0 : dyadicSlack (groups M) (j - 1) ≤ M :=
    calc dyadicSlack (groups M) (j - 1) ≤ dyadicSlack (groups M) 0 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ Nat.log 2 M := by simp [dyadicSlack, groups]
      _ ≤ M := Nat.pow_log_le_self 2 hM
  have hb : β * dyadicSlack (groups M) (j - 1) ≤ α * M := Nat.mul_le_mul hβ h0
  have e : β * (2 * dyadicSlack (groups M) j) = 2 * (β * dyadicSlack (groups M) j) := by ring
  unfold groupNeed
  rw [h2, e] at hb ⊢
  omega

/-- The signal in its register, `0` or `1`. -/
@[expose] def GroupArgIdx.signalAt (E : GroupArgIdx) (g : List ℕ) : Fin 2 :=
  if g.getD E.signal 0 = 0 then 0 else 1

/-- **The updated entry procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the digits of the entry after the group at the retained ordinal in the index
register (`encodedUpdatedEntry`). -/
@[expose] def UpdatedEntryAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0)
        (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The updated entry procedure.** At every budget `M` and scheduled group `j`, the procedure `d`
answers the digits of the entry after the group at the retained ordinal in the index register
(`UpdatedEntryAt`). -/
@[expose] def UpdatedEntryProc : Prop :=
  ∀ M j, UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j

/-- **The updated entry procedure at the last group is an entry operand procedure**: at registers
of the last group `groups M - 1` whose index is the port argument and whose signal is `0`, it
answers the entry operand of the row call, within the need `α * M + c₀`. -/
theorem UpdatedEntryProc.entryOperandProc
    (h : UpdatedEntryProc P read p N ζBits ηBits c margin Q w W G pl d Ok Y A E J D α β c₀)
    {Ok' : List ℕ → Prop} (hOk : ∀ g, Ok' g → Ok g ∧
      g.getD E.group 0 = groups (g.getD A.budget 0) - 1 ∧ g.getD E.index 0 = g.getD A.port 0 ∧
      g.getD E.signal 0 = 0) :
    EntryOperandProc P Q w W G pl d Ok' Y A read p J D α c₀ N ζBits ηBits c margin := by
  rintro M g ⟨hg, rfl⟩ t ht
  obtain ⟨hOk, hj, hi, hs⟩ := hOk g hg
  have hlast : groups (g.getD A.budget 0) - 1 < groups (g.getD A.budget 0) := by
    have := groups_eq_succ (g.getD A.budget 0)
    omega
  refine ((h _ _ g ⟨hOk, rfl, hj, hlast⟩ t ht).mono (by unfold groupNeed; omega)).conseq
    (fun _ h => h) fun y ⟨h₁, h₂⟩ => ⟨h₁, h₂.trans ?_⟩
  simp only [entryOperandRead_eq_updatedEntryRead, GroupArgIdx.signalAt, hs, hi, ite_true]
  rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
