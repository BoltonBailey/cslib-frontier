/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses

/-!
# Record addresses through repeated blocks

Each block contributes new records and embeds the preceding ones. The composite
transfer recovers the original position and address. Starting with a single
address per position gives a lower bound on every terminal record count.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration

variable {K D : Type} [Fintype D] {B : BlockTables K D}

/-- Unfold the local record addresses backward from one terminal network. -/
def terminalRecords {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t L F) :
    RecordFamily (NumberedPosition n (B.inputLanes r t)) →
      RecordFamily (NumberedPosition (B.outputBases t n) r) :=
  match history with
  | .nil _ => id
  | .cons block rest =>
    let next := terminalRecords rest
    fun old => next (block.terminalRecords old)
termination_by structural history

/-- Follow the old record to its unique terminal vertex across the actual selected history. -/
def recordTransfer {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t L F) :
    ∀ old, RecordTransfer old (history.terminalRecords old) history.place :=
  match history with
  | .nil _ => RecordTransfer.identity
  | .cons block rest =>
    let next := recordTransfer rest
    fun old => (block.recordTransfer old).append (next (block.terminalRecords old))
termination_by structural history

/-- Distinct original owners contribute distinct terminal records even if the
intervening blocks also allocate new records. -/
theorem divisor_pow_le_card {r t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t L F) (v : NumberedPosition (B.outputBases t n) r) :
    divisor B.degrees ^ t ≤ (history.terminalRecords (.original _)).card v := by
  let old := RecordFamily.original (NumberedPosition n (B.inputLanes r t))
  let transfer := history.recordTransfer old
  let := (history.terminalRecords old).finite v
  rw [← history.card_fiber v]
  refine Nat.card_le_card_of_injective (fun u => transfer.embedAt v u ()) ?_
  intro u u' h
  have same := (transfer.recover_embedAt v u ()).symm.trans
    ((congrArg (transfer.recover v) h).trans (transfer.recover_embedAt v u' ()))
  exact congrArg Sigma.fst (Option.some.inj same)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration
