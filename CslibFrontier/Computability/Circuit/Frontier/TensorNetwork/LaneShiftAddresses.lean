/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses

/-!
# Translating addresses through a shrinking history

`ShrinkVertexStep.addrShift` combines the local record permutation with
the address equivalences on the owners. Iterating gives
`ShrinkVertexHistory.addrShift`. The equation `recover_addrShift`
identifies the recovered owner and address, including the failure case.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
  (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (shrinkLaneEmbed j r t) u))

/-- Translate both immediate records and old addresses indexed by their owners. -/
@[expose] def addrShift (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    (step.terminalRecords old).Address v ≃ (step.terminalRecords old).Address (shiftNum t v) :=
  Equiv.sumCongr (step.recordsShift t v) (Equiv.sigmaCongr (step.fiberShift t v) fun u => σ u.val)

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ} (s : BitString (port + suffix))

/-- The addresses at the end of a shrinking history at a position and at its translate, stage
after stage, from a correspondence of the old addresses. -/
@[expose] def addrShift : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    ∀ v, (hist.terminalRecords old).Address v ≃ (hist.terminalRecords old).Address (shiftNum s v)
  | [], _, _, _, .nil _, _, σ => σ
  | _ :: _, _, _, _, .cons step rest, old, σ =>
    addrShift rest (step.terminalRecords old) (step.addrShift _ old σ)

/-- Recovering a translated address translates both the original owner and
the original address. A local record still has no old address. -/
theorem recover_addrShift : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    ∀ v x, (hist.recordTransfer old).recover (shiftNum s v) (hist.addrShift s old σ v x) =
      ((hist.recordTransfer old).recover v x).map fun p => ⟨hist.fiberShift s v p.1, σ p.1.val p.2⟩
  | [], _, _, _, .nil _, _, _, _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, old, σ, v, x => by
    refine (congrArg (Option.bind · _) (recover_addrShift rest (step.terminalRecords old)
      (step.addrShift _ old σ) v x)).trans ?_
    refine (Option.bind_map ..).trans
      ((congrArg _ (funext fun ⟨_, p⟩ => by cases p <;> rfl)).trans (Option.map_bind ..).symm)

end ShrinkVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
