/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftAddresses

/-!
# Record addresses through the final refresh

`BlockVertexHistory.addrShift` extends the shrinking history permutation
to the refreshed level. The theorem `recover_addrShift` tracks both the
original owner and its dependent address through the final renumbering.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh RotationMap RefreshNumbering

private theorem RecordTransfer.recover_cast {V W : Type} {R : RecordFamily V} {T : RecordFamily W}
    {place : V → W} (tr : RecordTransfer R T place) {w₁ w₂ : W} (h : w₁ = w₂)
    (y : T.Address w₁) :
    tr.recover w₂ (Equiv.cast (congrArg T.Address h) y) =
      (tr.recover w₁ y).map fun p => ⟨⟨p.1.val, p.1.property.trans h⟩, p.2⟩ := by
  subst h
  change tr.recover w₁ y = _
  cases tr.recover w₁ y <;> rfl

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F) (t : BitString suffix)

/-- Keep the refresh records fixed and translate the addresses of the pre-refresh history. -/
@[expose] def addrShift
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix) :
    (history.terminalRecords old).Address v ≃
      (history.terminalRecords old).Address (shiftNum t v) :=
  Equiv.sumCongr (Equiv.refl _)
    ((history.shrinking.addrShift (refreshLaneEmbed port suffix t) old σ _).trans
      (Equiv.cast (congrArg _ (vertices_symm_shiftNum t v).symm)))

/-- Recovering an original address commutes with translation of the block. -/
theorem recover_addrShift
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)
    (x : (history.terminalRecords old).Address v) :
    (history.recordTransfer old).recover (shiftNum t v) (history.addrShift t old σ v x) =
      ((history.recordTransfer old).recover v x).map
        fun p => ⟨history.fiberShift t v p.1, σ p.1.val p.2⟩ := by
  rcases x with _ | e
  · rfl
  · change Option.map _ ((history.shrinking.recordTransfer old).recover _
        (Equiv.cast (congrArg _ (vertices_symm_shiftNum t v).symm)
          (history.shrinking.addrShift _ old σ _ e))) =
      Option.map _ (Option.map _ ((history.shrinking.recordTransfer old).recover _ e))
    rw [RecordTransfer.recover_cast _ (vertices_symm_shiftNum t v).symm,
      ShrinkVertexHistory.recover_addrShift]
    cases (history.shrinking.recordTransfer old).recover _ e <;> rfl

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
