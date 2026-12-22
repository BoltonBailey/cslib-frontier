/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockAddresses

/-!
# Translating addresses through a block iteration

`addrShift` extends any given family of address equivalences to the terminal
records. By `recover_addrShift`, recovery translates the original owner and
address together, and preserves a failed lookup.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration

variable {K D : Type} [Fintype D] {B : BlockTables K D} {r : ℕ} (s : BitString r)

/-- Extend the given address translations through every block, in execution order. -/
@[expose] def addrShift : {depth n : ℕ} →
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) (2 ^ B.degrees.headD B.port) r} →
    (history : VertexIteration B r depth L F) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r depth))) →
    (∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    ∀ v, (history.terminalRecords old).Address v ≃
      (history.terminalRecords old).Address (shiftNum s v)
  | 0, _, _, _, .nil _, _, σ => σ
  | _ + 1, _, _, _, .cons block rest, old, σ =>
    addrShift rest (block.terminalRecords old) (block.addrShift _ old σ)

/-- Record recovery through an iteration commutes with translation. -/
theorem recover_addrShift : {depth n : ℕ} →
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) (2 ^ B.degrees.headD B.port) r} →
    (history : VertexIteration B r depth L F) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r depth))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    ∀ v x, (history.recordTransfer old).recover (shiftNum s v) (history.addrShift s old σ v x) =
      ((history.recordTransfer old).recover v x).map
        fun p => ⟨history.fiberShift s v p.1, σ p.1.val p.2⟩
  | 0, _, _, _, .nil _, _, _, _, _ => rfl
  | _ + 1, _, _, _, .cons block rest, old, σ, v, x => by
    refine (congrArg (Option.bind · _) (recover_addrShift rest
      (block.terminalRecords old) (block.addrShift _ old σ) v x)).trans ?_
    refine (Option.bind_map ..).trans ((congrArg _ (funext fun ⟨mid, m⟩ => ?_)).trans
      (Option.map_bind ..).symm)
    refine (congrArg (Option.map _) (block.recover_addrShift _ old σ mid.val m)).trans ?_
    change _ = Option.map _ (Option.map _ ((block.recordTransfer old).recover mid.val m))
    cases (block.recordTransfer old).recover mid.val m <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration
