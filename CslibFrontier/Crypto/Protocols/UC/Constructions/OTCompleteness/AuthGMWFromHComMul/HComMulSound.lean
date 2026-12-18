/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim

/-!
# `HComMulState` Soundness and Framing for `authGMW2Protocol`

State-soundness invariants and backdoor frame lemmas for `HComMulState` supporting
single-corrupt-party (`h ∉ C ∧ 1 - h ∈ C`) simulation of `authGMW2Protocol` against `fAuthGMW 2`
in this library's call-bounded, static-corruption, pull-based UC port model (adapting
[Canetti2020], Section 4). The CorruptMulEq / pubEq_* congruence layer, single-corrupt
simulation proof, full `Realizes`, and completeness proofs are outside this module and tracked by
#1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.IsMulOutSlot`: predicate identifying commitment slots that
  hold `fHComMul` multiplication outputs (disjoint from zero, share, and local-AND slots).
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMOutSound`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound`: output-commitment and full
  commitment/AND/multiplication soundness invariants on `HComMulState`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound.stepInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound.simStepBackdoor`: soundness preservation under
  arbitrary party inputs and deterministic backdoor steps (for `C ≠ ∅`).
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.simStepBackdoor_frame`: honest-slot framing and
  monotonicity of multiplication slot fields under deterministic backdoor steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2OC

/-! ### Slot-tag and bank-update helpers -/

/-- Commitment slots reserved for `fHComMul` output shares (cross-terms and opening pads). -/
@[expose] def IsMulOutSlot (id : ℕ) : Prop :=
  (∃ w, id = agmwSlotMulAB w) ∨ (∃ w, id = agmwSlotMulBA w) ∨ (∃ w r, id = agmwSlotPad w r)

theorem IsMulOutSlot.ne_zero {id : ℕ} (h : IsMulOutSlot id) : id ≠ agmwSlotZero := by
  rcases h with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩ <;>
    dsimp only [agmwSlotMulAB, agmwSlotMulBA, agmwSlotPad, agmwSlotZero] <;> omega

theorem IsMulOutSlot.ne_share {id : ℕ} (h : IsMulOutSlot id) (w' : ℕ) :
    id ≠ agmwSlotShare w' := by
  rcases h with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
  · dsimp only [agmwSlotMulAB, agmwSlotShare]; omega
  · dsimp only [agmwSlotMulBA, agmwSlotShare]; omega
  · have := r.isLt; dsimp only [agmwSlotPad, agmwSlotShare]; omega

theorem IsMulOutSlot.ne_locAnd {id : ℕ} (h : IsMulOutSlot id) (w' : ℕ) :
    id ≠ agmwSlotLocAnd w' := by
  rcases h with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
  · dsimp only [agmwSlotMulAB, agmwSlotLocAnd]; omega
  · dsimp only [agmwSlotMulBA, agmwSlotLocAnd]; omega
  · have := r.isLt; dsimp only [agmwSlotPad, agmwSlotLocAnd]; omega

theorem bank_setBit_self (hm : HComMulState) (i : Fin 2) (id : ℕ) (b : Bool) :
    agmwBank (hm.setBankBit i id b) i =
      { agmwBank hm i with bits := Function.update (agmwBank hm i).bits id (some b) } := by
  simp [agmwBank, HComMulState.setBankBit]

theorem bank_setBit_ne (hm : HComMulState) {i k : Fin 2} (h : k ≠ i) (id : ℕ) (b : Bool) :
    agmwBank (hm.setBankBit i id b) k = agmwBank hm k := by
  simp [agmwBank, HComMulState.setBankBit, h]

theorem bank_setOpened_self (hm : HComMulState) (i : Fin 2) (ids : List ℕ) (v : Bool) :
    agmwBank (agmwSetBankOpened hm i ids v) i =
      { agmwBank hm i with opened := Function.update (agmwBank hm i).opened ids (some v) } := by
  simp [agmwBank, agmwSetBankOpened]

theorem bank_setOpened_ne (hm : HComMulState) {i k : Fin 2} (h : k ≠ i) (ids : List ℕ) (v : Bool) :
    agmwBank (agmwSetBankOpened hm i ids v) k = agmwBank hm k := by
  simp [agmwBank, agmwSetBankOpened, h]

private theorem bank_setBit_mono {hm : HComMulState} {i k : Fin 2} {id id' : ℕ} {b b' : Bool}
    (hnone : (agmwBank hm i).bits id = none) (h : (agmwBank hm k).bits id' = some b') :
    (agmwBank (hm.setBankBit i id b) k).bits id' = some b' := by
  by_cases hk : k = i
  · subst hk; rw [bank_setBit_self]
    have hne : id' ≠ id := fun e => by rw [e, hnone] at h; cases h
    simpa [hne] using h
  · rwa [bank_setBit_ne hm hk]

theorem bank_reqMul (hm : HComMulState) (i k : Fin 2) (mId : ℕ) (sp : MulSpec) :
    agmwBank (hm.stepInput i (.reqMul mId sp)).2 k = agmwBank hm k := by
  dsimp only [HComMulState.stepInput]; split <;> rfl

private theorem corruptMulShares_xor (s : HComMulState) (a b cs : Bool) :
    ((s.corruptMulShares a b cs).1 ^^ (s.corruptMulShares a b cs).2) = (a && b) := by
  dsimp only [HComMulState.corruptMulShares]
  split_ifs <;> cases cs <;> cases (a && b) <;> rfl

private theorem stepInput_commit_cases (hm : HComMulState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (hm.stepInput i (.commit id b)).2 = hm ∨
      (id < (agmwBank hm i).cap ∧ (agmwBank hm i).bits id = none ∧
        (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b) := by
  by_cases hc : id < (agmwBank hm i).cap ∧ (agmwBank hm i).bits id = none
  · exact Or.inr ⟨hc.1, hc.2, agmw_stepInput_commit_eq hc.1 hc.2⟩
  · left
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender]
    simp only [agmwBank] at hc
    simp [ite_eq_right hc]

private theorem stepInput_openLin_cases (hm : HComMulState) (i : Fin 2) (ids : List ℕ) :
    (hm.stepInput i (.openLin ids)).2 = hm ∨
      ((agmwBank hm i).allCommitted ids = true ∧
        (hm.stepInput i (.openLin ids)).2 =
          agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids)) := by
  by_cases ha : (agmwBank hm i).allCommitted ids = true
  · exact Or.inr ⟨ha, agmw_stepInput_openLin_eq ha⟩
  · left
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender]
    simp only [agmwBank] at ha; simp [ha]

private theorem stepInput_reqMul_cases (hm : HComMulState) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    (hm.stepInput i (.reqMul mId sp)).2 = hm ∨
      (mId < hm.cap ∧ sp.inBounds hm.cap = true ∧ (hm.mulSlots mId).req i = none ∧
        (hm.stepInput i (.reqMul mId sp)).2 = hm.setMul mId
          { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) }) := by
  by_cases hc : mId < hm.cap ∧ sp.inBounds hm.cap = true ∧ (hm.mulSlots mId).req i = none
  · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2, agmw_stepInput_reqMul_eq hc.1 hc.2.1 hc.2.2⟩
  · left
    dsimp only [HComMulState.stepInput]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, and_assoc] at *
    simp [hc]

private abbrev SimStepBackdoorCases (s s' : HComMulState) : Prop :=
  s' = s ∨
  (∃ bq, s' = { s with hcomAnd := (s.hcomAnd.stepBackdoor bq).2 }) ∨
  (∃ mId i, s' = s.setMul mId { s.mulSlots mId with
    aborted := Function.update (s.mulSlots mId).aborted i true }) ∨
  (∃ mId cs sp a b, (s.mulSlots mId).shares = none ∧
    (s.mulSlots mId).req 0 = some sp ∧ (s.mulSlots mId).req 1 = some sp ∧
    (agmwBank s 0).bits sp.idA = some a ∧ (agmwBank s 1).bits sp.idB = some b ∧
    s' = s.setMul mId { s.mulSlots mId with
      shares := some (if s.corrupt = ∅ then (false, false) else s.corruptMulShares a b cs) }) ∨
  (∃ mId i sp u v, (s.mulSlots mId).req 0 = some sp ∧
    (s.mulSlots mId).shares = some (u, v) ∧
    (agmwBank s i).bits (if i = 0 then sp.idU else sp.idV) = none ∧
    s' = (s.setMul mId { s.mulSlots mId with
      outCommitted := Function.update (s.mulSlots mId).outCommitted i true }).setBankBit
        i (if i = 0 then sp.idU else sp.idV) (if i = 0 then u else v)) ∨
  (∃ mId i sp u v, (s.mulSlots mId).req 0 = some sp ∧
    (s.mulSlots mId).shares = some (u, v) ∧
    (agmwBank s 0).bits sp.idU = some u ∧ (agmwBank s 1).bits sp.idV = some v ∧
    s' = s.setMul mId { s.mulSlots mId with
      delivered := Function.update (s.mulSlots mId).delivered i true })

private theorem simStepBackdoor_snd_computeMul (s : HComMulState) (mId : ℕ) (cs : Bool) :
    SimStepBackdoorCases s (agmwSimStepBackdoor (.computeMul mId cs) s).2 := by
  dsimp only [agmwSimStepBackdoor]
  by_cases h1 : mId < s.cap
  · cases hsh : (s.mulSlots mId).shares with
    | some _ => simp [h1, SimStepBackdoorCases]
    | none =>
      cases hr0 : (s.mulSlots mId).req 0 with
      | none => simp [h1, SimStepBackdoorCases]
      | some sp0 =>
        cases hr1 : (s.mulSlots mId).req 1 with
        | none => simp [h1, SimStepBackdoorCases]
        | some sp1 =>
          by_cases hsp : sp0 = sp1
          · subst hsp
            cases ha : (agmwBank s 0).bits sp0.idA with
            | none => simp [h1, ha, SimStepBackdoorCases]
            | some a =>
              cases hb : (agmwBank s 1).bits sp0.idB with
              | none => simp [h1, ha, hb, SimStepBackdoorCases]
              | some b =>
                simp only [ite_eq_left h1, Option.isNone_none, ↓reduceIte, ha, hb]
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mId, cs, sp0, a, b, hsh, hr0, hr1,
                  ha, hb, rfl⟩)))
          · simp [h1, hsp, SimStepBackdoorCases]
  · simp [h1, SimStepBackdoorCases]

private theorem simStepBackdoor_snd_deliverMul (s : HComMulState) (mId : ℕ) (i : Fin 2) :
    SimStepBackdoorCases s (agmwSimStepBackdoor (.deliverMul mId i) s).2 := by
  dsimp only [agmwSimStepBackdoor]
  by_cases h1 : mId < s.cap
  · by_cases h2 : (!(s.mulSlots mId).aborted i && !(s.mulSlots mId).delivered i) = true
    · cases hr0 : (s.mulSlots mId).req 0 with
      | none => simp [h1, h2, SimStepBackdoorCases]
      | some sp =>
        rcases hsh : (s.mulSlots mId).shares with _ | ⟨u, v⟩
        · simp [h1, h2, SimStepBackdoorCases]
        · by_cases hc : ((0 : Fin 2) ∈ s.corrupt ∨ (s.mulSlots mId).outCommitted 0 = true) ∧
              ((1 : Fin 2) ∈ s.corrupt ∨ (s.mulSlots mId).outCommitted 1 = true) ∧
              (agmwBank s 0).bits sp.idU = some u ∧ (agmwBank s 1).bits sp.idV = some v
          · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
            obtain ⟨_, _, hu, hv⟩ := hc
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨mId, i, sp, u, v, hr0, hsh, hu, hv, by dsimp only; rw [hsh]⟩))))
          · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_right hc]
            exact Or.inl rfl
    · simp [h1, h2, SimStepBackdoorCases]
  · simp [h1, SimStepBackdoorCases]

private theorem simStepBackdoor_snd_cases (q : HComMulBackdoor) (s : HComMulState) :
    SimStepBackdoorCases s (agmwSimStepBackdoor q s).2 := by
  cases q with
  | hcomAnd bq => exact Or.inr (Or.inl ⟨bq, rfl⟩)
  | queryMul mId =>
    dsimp only [agmwSimStepBackdoor]
    by_cases h : mId < s.cap <;> simp [h, SimStepBackdoorCases]
  | abortMul mId i =>
    dsimp only [agmwSimStepBackdoor]
    by_cases h1 : mId < s.cap
    · by_cases h2 : (!(s.mulSlots mId).delivered i) = true
      · simp only [ite_eq_left h1, ite_eq_left h2]
        exact Or.inr (Or.inr (Or.inl ⟨mId, i, rfl⟩))
      · simp [h1, h2, SimStepBackdoorCases]
    · simp [h1, SimStepBackdoorCases]
  | computeMul mId cs => exact simStepBackdoor_snd_computeMul s mId cs
  | commitMulOut mId i =>
    dsimp only [agmwSimStepBackdoor]
    by_cases h1 : mId < s.cap
    · cases hr0 : (s.mulSlots mId).req 0 with
      | none => simp [h1, SimStepBackdoorCases]
      | some sp =>
        rcases hsh : (s.mulSlots mId).shares with _ | ⟨u, v⟩
        · simp [h1, SimStepBackdoorCases]
        · by_cases hn : (agmwBank s i).bits (if i = 0 then sp.idU else sp.idV) = none
          · simp only [ite_eq_left h1, ite_eq_left hn]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨mId, i, sp, u, v, hr0, hsh, hn, by dsimp only; rw [hsh]⟩))))
          · simp [h1, hn, SimStepBackdoorCases]
    · simp [h1, SimStepBackdoorCases]
  | deliverMul mId i => exact simStepBackdoor_snd_deliverMul s mId i

/-! ### `HMOutSound` and `HMSound` -/

/-- Every multiplication slot with `outCommitted i = true` has its output share committed in bank
`i` at the requested output slot. -/
@[expose] def HMOutSound (hm : HComMulState) : Prop :=
  ∀ mId i, (hm.mulSlots mId).outCommitted i = true →
    ∃ sp uv, (hm.mulSlots mId).req 0 = some sp ∧ (hm.mulSlots mId).shares = some uv ∧
      (agmwBank hm i).bits (if i = 0 then sp.idU else sp.idV) = some (agmwPickShare i uv)

/-- Soundness invariant maintained by the real `fHComMul` state. -/
structure HMSound (c : ℕ) (C : Finset (Fin 2)) (hm : HComMulState) : Prop where
  /-- Corruption set equals `C`. -/
  corrupt_eq : hm.corrupt = C
  /-- Both banks have capacity `6 * c + 1`. -/
  cap_eq : ∀ i, (agmwBank hm i).cap = 6 * c + 1
  /-- Delivered commitments are occupied. -/
  comDeliv : ∀ i id, (agmwBank hm i).comDelivered id = true →
    ((agmwBank hm i).bits id).isSome = true
  /-- Opened linear combinations are committed and equal `xorBits`. -/
  opened_sound : ∀ i ids v, (agmwBank hm i).opened ids = some v →
    (agmwBank hm i).allCommitted ids = true ∧ xorBits (agmwBank hm i).bits ids = v
  /-- Pending and verified AND proofs satisfy `bitsAndHolds`. -/
  and_sound : ∀ i idD idA idB,
    (hm.hcomAnd.andSlots i idD = .pending idA idB ∨
      hm.hcomAnd.andSlots i idD = .verified idA idB) →
    bitsAndHolds (agmwBank hm i).bits idA idB idD = true
  /-- Computed multiplication shares come from matching requests and XOR to `a && b`. -/
  mul_shares : ∀ mId uv, (hm.mulSlots mId).shares = some uv →
    ∃ sp a b, (hm.mulSlots mId).req 0 = some sp ∧ (hm.mulSlots mId).req 1 = some sp ∧
      (agmwBank hm 0).bits sp.idA = some a ∧ (agmwBank hm 1).bits sp.idB = some b ∧
      (uv.1 ^^ uv.2) = (a && b)
  /-- Output-commitment soundness. -/
  mul_out : HMOutSound hm
  /-- Delivered multiplication shares are committed in both banks. -/
  mul_deliv : ∀ mId i, (hm.mulSlots mId).delivered i = true →
    ∃ sp uv, (hm.mulSlots mId).req 0 = some sp ∧ (hm.mulSlots mId).shares = some uv ∧
      (agmwBank hm 0).bits sp.idU = some uv.1 ∧ (agmwBank hm 1).bits sp.idV = some uv.2

theorem HMOutSound.setBankBit {hm : HComMulState} (h : HMOutSound hm) {i : Fin 2}
    {id : ℕ} (b : Bool) (hnone : (agmwBank hm i).bits id = none) :
    HMOutSound (hm.setBankBit i id b) := fun mId k hk => by
  obtain ⟨sp, uv, hr, hs, hb⟩ := h mId k hk
  exact ⟨sp, uv, hr, hs, bank_setBit_mono hnone hb⟩

theorem HMOutSound.setBankOpened {hm : HComMulState} (h : HMOutSound hm)
    (i : Fin 2) (ids : List ℕ) (v : Bool) : HMOutSound (agmwSetBankOpened hm i ids v) :=
  fun mId k hk => by
    obtain ⟨sp, uv, hr, hs, hb⟩ := h mId k hk
    refine ⟨sp, uv, hr, hs, ?_⟩
    by_cases hki : k = i
    · subst hki; rwa [bank_setOpened_self]
    · rwa [bank_setOpened_ne hm hki]

theorem HMOutSound.simProveAnd {hm : HComMulState} (h : HMOutSound hm)
    (i : Fin 2) (a b d : ℕ) : HMOutSound (agmwSimProveAnd i a b d hm) := fun mId k hk => by
  rw [agmw_mul_simProveAnd] at hk ⊢; rw [agmw_bank_simProveAnd]; exact h mId k hk

private theorem HMOutSound.setMul {hm : HComMulState} (h : HMOutSound hm) (mId : ℕ) (sl : MulSlot)
    (hsl : ∀ k, sl.outCommitted k = true → ∃ sp uv, sl.req 0 = some sp ∧ sl.shares = some uv ∧
      (agmwBank hm k).bits (if k = 0 then sp.idU else sp.idV) = some (agmwPickShare k uv)) :
    HMOutSound (hm.setMul mId sl) := fun m k hk => by
  by_cases hm' : m = mId
  · subst hm'; simp only [HComMulState.setMul, Function.update_self] at hk ⊢; exact hsl k hk
  · simp only [HComMulState.setMul, Function.update_of_ne hm'] at hk ⊢; exact h m k hk

theorem HMOutSound.stepInput {hm : HComMulState} (h : HMOutSound hm)
    (i : Fin 2) (x : HComMulInput) : HMOutSound (hm.stepInput i x).2 := by
  cases x with
  | commit id b =>
    rcases stepInput_commit_cases hm i id b with he | ⟨_, hn, he⟩ <;> rw [he]
    · exact h
    · exact h.setBankBit b hn
  | openLin ids =>
    rcases stepInput_openLin_cases hm i ids with he | ⟨_, he⟩ <;> rw [he]
    · exact h
    · exact h.setBankOpened i ids _
  | proveAnd _ _ _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split <;> exact h
  | queryCommit _ => rwa [agmw_stepInput_queryCommit_snd]
  | queryOpen _ => rwa [agmw_stepInput_queryOpen_snd]
  | queryAnd _ _ _ => rwa [agmw_stepInput_queryAnd_snd]
  | queryMul _ => rwa [agmw_stepInput_queryMul_snd]
  | reqMul mId sp =>
    rcases stepInput_reqMul_cases hm i mId sp with he | ⟨_, _, hrn, he⟩ <;> rw [he]
    · exact h
    · refine h.setMul mId _ fun k hk => ?_
      obtain ⟨sp', uv, hr, hs, hb⟩ := h mId k hk
      have hi0 : (0 : Fin 2) ≠ i := fun e => by cases (e ▸ hr).symm.trans hrn
      exact ⟨sp', uv, by simpa [hi0] using hr, hs, hb⟩

theorem HMOutSound.simStepBackdoor {hm : HComMulState} (h : HMOutSound hm)
    (q : HComMulBackdoor) : HMOutSound (agmwSimStepBackdoor q hm).2 := by
  rcases simStepBackdoor_snd_cases q hm with
    he | ⟨bq, he⟩ | ⟨mId, i, he⟩ | ⟨mId, _, _, _, _, hsh, _, _, _, _, he⟩ |
    ⟨mId, i, sp, u, v, hr0, hsh, hn, he⟩ | ⟨mId, i, _, _, _, _, _, _, _, he⟩ <;> rw [he]
  · exact h
  · intro m k hk; obtain ⟨sp, uv, hr, hs, hb⟩ := h m k hk
    refine ⟨sp, uv, hr, hs, ?_⟩
    change ((hm.hcomAnd.stepBackdoor bq).2.hcom.bank k).bits _ = _
    rw [HComAndState.stepBackdoor_bits hm.hcomAnd bq k]; exact hb
  · exact h.setMul mId _ (h mId)
  · exact h.setMul mId _ fun k hk => by
      obtain ⟨_, _, _, hs, _⟩ := h mId k hk; rw [hsh] at hs; cases hs
  · have hbb := h.setBankBit (if i = 0 then u else v) hn
    change HMOutSound ((hm.setBankBit i (if i = 0 then sp.idU else sp.idV)
      (if i = 0 then u else v)).setMul mId _)
    refine hbb.setMul mId _ fun k hk => ?_
    by_cases hki : k = i
    · subst hki; exact ⟨sp, (u, v), hr0, hsh, by rw [bank_setBit_self]; simp [agmwPickShare]⟩
    · exact hbb mId k (by simpa [HComMulState.setBankBit, hki] using hk)
  · exact h.setMul mId _ (h mId)

private theorem HMSound.setMul {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (mId : ℕ) (sl : MulSlot)
    (hout : HMOutSound (hm.setMul mId sl))
    (hsh : ∀ uv, sl.shares = some uv → ∃ sp a b, sl.req 0 = some sp ∧ sl.req 1 = some sp ∧
      (agmwBank hm 0).bits sp.idA = some a ∧ (agmwBank hm 1).bits sp.idB = some b ∧
      (uv.1 ^^ uv.2) = (a && b))
    (hdel : ∀ k, sl.delivered k = true → ∃ sp uv, sl.req 0 = some sp ∧ sl.shares = some uv ∧
      (agmwBank hm 0).bits sp.idU = some uv.1 ∧ (agmwBank hm 1).bits sp.idV = some uv.2) :
    HMSound c C (hm.setMul mId sl) :=
  ⟨h.corrupt_eq, h.cap_eq, h.comDeliv, h.opened_sound, h.and_sound,
    fun m uv hs => by
      by_cases hm' : m = mId
      · subst hm'; simp only [HComMulState.setMul, Function.update_self] at hs ⊢; exact hsh uv hs
      · simp only [HComMulState.setMul, Function.update_of_ne hm'] at hs ⊢
        exact h.mul_shares m uv hs,
    hout,
    fun m k hd => by
      by_cases hm' : m = mId
      · subst hm'; simp only [HComMulState.setMul, Function.update_self] at hd ⊢; exact hdel k hd
      · simp only [HComMulState.setMul, Function.update_of_ne hm'] at hd ⊢
        exact h.mul_deliv m k hd⟩

theorem HMSound.setBankBit {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) {i : Fin 2} {id : ℕ} (b : Bool)
    (hnone : (agmwBank hm i).bits id = none) : HMSound c C (hm.setBankBit i id b) := by
  have hnone' : ((agmwBank hm i).bits id).isNone = true := by simp [hnone]
  refine ⟨h.corrupt_eq, fun k => ?_, fun k id' hd => ?_, fun k ids v ho => ?_,
    fun k idD idA idB ha => ?_, fun m uv hs => ?_, h.mul_out.setBankBit b hnone,
    fun m k hd => ?_⟩
  · by_cases hk : k = i
    · subst hk
      rw [bank_setBit_self]
      exact h.cap_eq k
    · rw [bank_setBit_ne hm hk]
      exact h.cap_eq k
  · by_cases hk : k = i
    · subst hk
      rw [bank_setBit_self] at hd ⊢
      by_cases he : id' = id <;> simp [he, h.comDeliv k id' hd]
    · rw [bank_setBit_ne hm hk] at hd ⊢
      exact h.comDeliv k id' hd
  · by_cases hk : k = i
    · subst hk
      rw [bank_setBit_self] at ho ⊢
      obtain ⟨ha, hx⟩ := h.opened_sound k ids v ho
      exact ⟨allCommitted_update_of_allCommitted ha,
        (xorBits_update_of_allCommitted ha hnone').trans hx⟩
    · rw [bank_setBit_ne hm hk] at ho ⊢
      exact h.opened_sound k ids v ho
  · by_cases hk : k = i
    · subst hk
      rw [bank_setBit_self]
      exact bitsAndHolds_update_of_isNone (h.and_sound k idD idA idB ha) hnone'
    · rw [bank_setBit_ne hm hk]
      exact h.and_sound k idD idA idB ha
  · obtain ⟨sp, a, b', hr0, hr1, ha, hb, hx⟩ := h.mul_shares m uv hs
    exact ⟨sp, a, b', hr0, hr1, bank_setBit_mono hnone ha, bank_setBit_mono hnone hb, hx⟩
  · obtain ⟨sp, uv, hr0, hs, h0, h1⟩ := h.mul_deliv m k hd
    exact ⟨sp, uv, hr0, hs, bank_setBit_mono hnone h0, bank_setBit_mono hnone h1⟩

private theorem HMSound.stepInput_openLin {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (i : Fin 2) (ids : List ℕ) :
    HMSound c C (hm.stepInput i (.openLin ids)).2 := by
  rcases stepInput_openLin_cases hm i ids with he | ⟨ha, he⟩ <;> rw [he]
  · exact h
  · have hbits : ∀ k, (agmwBank (agmwSetBankOpened hm i ids
        (xorBits (agmwBank hm i).bits ids)) k).bits = (agmwBank hm k).bits := fun k => by
      by_cases hk : k = i <;> simp [agmwBank, agmwSetBankOpened, hk]
    refine ⟨h.corrupt_eq, fun k => ?_, fun k id hd => ?_, fun k ids' v ho => ?_,
      fun k d a b hs => by rw [hbits]; exact h.and_sound k d a b hs,
      fun m uv hs => by simp only [hbits]; exact h.mul_shares m uv hs,
      h.mul_out.setBankOpened i ids _,
      fun m k hd => by simp only [hbits]; exact h.mul_deliv m k hd⟩
    · by_cases hk : k = i
      · subst hk
        rw [bank_setOpened_self]
        exact h.cap_eq k
      · rw [bank_setOpened_ne hm hk]
        exact h.cap_eq k
    · by_cases hk : k = i
      · subst hk
        rw [bank_setOpened_self] at hd ⊢
        exact h.comDeliv k id hd
      · rw [bank_setOpened_ne hm hk] at hd ⊢
        exact h.comDeliv k id hd
    · by_cases hk : k = i
      · subst hk
        rw [bank_setOpened_self] at ho ⊢
        by_cases he' : ids' = ids
        · subst he'
          simp only [Function.update_self, Option.some.injEq] at ho
          exact ⟨ha, ho⟩
        · simp only [Function.update_of_ne he'] at ho
          exact h.opened_sound k ids' v ho
      · rw [bank_setOpened_ne hm hk] at ho ⊢
        exact h.opened_sound k ids' v ho

private theorem HMSound.stepInput_reqMul {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HMSound c C (hm.stepInput i (.reqMul mId sp)).2 := by
  have hout := h.mul_out.stepInput i (.reqMul mId sp)
  rcases stepInput_reqMul_cases hm i mId sp with he | ⟨_, _, hrn, he⟩ <;> rw [he] at hout ⊢
  · exact h
  · refine h.setMul mId _ hout (fun uv hs => ?_) (fun k hd => ?_)
    · obtain ⟨sp', a, b, hr0, hr1, ha, hb, hx⟩ := h.mul_shares mId uv hs
      have h0 : (0 : Fin 2) ≠ i := fun e => by rw [← e, hr0] at hrn; cases hrn
      have h1 : (1 : Fin 2) ≠ i := fun e => by rw [← e, hr1] at hrn; cases hrn
      exact ⟨sp', a, b, by simpa [h0] using hr0, by simpa [h1] using hr1, ha, hb, hx⟩
    · obtain ⟨sp', uv, hr0, hs, h0, h1⟩ := h.mul_deliv mId k hd
      have hi0 : (0 : Fin 2) ≠ i := fun e => by rw [← e, hr0] at hrn; cases hrn
      exact ⟨sp', uv, by simpa [hi0] using hr0, hs, h0, h1⟩

private theorem HMSound.and_sound_setAnd {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) {i : Fin 2} {idD : ℕ} {slot : AndSlotState}
    (hnew : ∀ a b, slot = .pending a b ∨ slot = .verified a b →
      bitsAndHolds (hm.hcomAnd.hcom.bank i).bits a b idD = true) :
    ∀ k d a b,
      (hm.hcomAnd.setAnd i idD slot).andSlots k d = .pending a b ∨
        (hm.hcomAnd.setAnd i idD slot).andSlots k d = .verified a b →
      bitsAndHolds (hm.hcomAnd.hcom.bank k).bits a b d = true := by
  intro k d a b hs
  by_cases hk : k = i <;> by_cases hd : d = idD
  · subst hk hd
    simp only [HComAndState.setAnd, Function.update_self] at hs
    exact hnew a b hs
  · subst hk; exact h.and_sound k d a b (by simpa [HComAndState.setAnd, hd] using hs)
  · exact h.and_sound k d a b (by simpa [HComAndState.setAnd, hk] using hs)
  · exact h.and_sound k d a b (by simpa [HComAndState.setAnd, hk] using hs)

/-- Honest and corrupt party input steps preserve the `HMSound` invariant. -/
theorem HMSound.stepInput {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (i : Fin 2) (x : HComMulInput) :
    HMSound c C (hm.stepInput i x).2 := by
  cases x with
  | commit id b =>
    rcases stepInput_commit_cases hm i id b with he | ⟨_, hn, he⟩ <;> rw [he]
    · exact h
    · exact h.setBankBit b hn
  | openLin ids => exact h.stepInput_openLin i ids
  | proveAnd idA idB idD =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine { h with and_sound := h.and_sound_setAnd fun a b hs => ?_ }
      simp only [AndSlotState.pending.injEq, reduceCtorEq, or_false] at hs
      rcases hs with ⟨rfl, rfl⟩; exact hc.2
    · exact h
  | queryCommit _ => rwa [agmw_stepInput_queryCommit_snd]
  | queryOpen _ => rwa [agmw_stepInput_queryOpen_snd]
  | queryAnd _ _ _ => rwa [agmw_stepInput_queryAnd_snd]
  | queryMul _ => rwa [agmw_stepInput_queryMul_snd]
  | reqMul mId sp => exact h.stepInput_reqMul i mId sp

private theorem HMSound.hcomAndBack_comDeliv {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) (k : Fin 2) (id : ℕ)
    (hd : (agmwBank { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } k).comDelivered id =
      true) :
    ((agmwBank { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } k).bits id).isSome = true := by
  cases bq with
  | hcom q =>
    dsimp only [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor] at hd ⊢
    by_cases hk : k = q.sender
    · subst hk
      simp only [Function.update_self] at hd ⊢
      cases hcmd : q.cmd <;> rw [hcmd] at hd <;> dsimp only [HComState.stepBackdoor] at hd ⊢
      case deliverCommit id' =>
        split_ifs at hd ⊢ with hc
        · by_cases he : id = id'
          · subst he
            exact (Bool.and_eq_true _ _ ▸ hc).2
          · exact h.comDeliv q.sender id (by simpa [agmwBank, he] using hd)
        · exact h.comDeliv q.sender id hd
      case deliverOpen _ =>
        split_ifs at hd ⊢ <;> exact h.comDeliv q.sender id hd
      all_goals exact h.comDeliv q.sender id hd
    · simp only [Function.update_of_ne hk] at hd ⊢
      exact h.comDeliv k id hd
  | queryAnd s d | abortAnd s d =>
    dsimp only [agmwBank, HComAndState.stepBackdoor] at hd ⊢
    cases ha : hm.hcomAnd.andSlots s d <;> simp only [ha] at hd <;> exact h.comDeliv k id hd
  | deliverAnd s d =>
    dsimp only [agmwBank, HComAndState.stepBackdoor] at hd ⊢
    split_ifs at hd ⊢
    · cases ha : hm.hcomAnd.andSlots s d <;> simp only [ha] at hd <;> exact h.comDeliv k id hd
    · exact h.comDeliv k id hd

private theorem HMSound.hcomAndBack_andSound {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) (k : Fin 2) (idD idA idB : ℕ)
    (hs : (hm.hcomAnd.stepBackdoor bq).2.andSlots k idD = .pending idA idB ∨
      (hm.hcomAnd.stepBackdoor bq).2.andSlots k idD = .verified idA idB) :
    bitsAndHolds ((hm.hcomAnd.stepBackdoor bq).2.hcom.bank k).bits idA idB idD = true := by
  rw [HComAndState.stepBackdoor_bits hm.hcomAnd bq k]
  cases bq with
  | hcom _ => exact h.and_sound k idD idA idB hs
  | queryAnd s d =>
    dsimp only [HComAndState.stepBackdoor] at hs
    cases ha : hm.hcomAnd.andSlots s d <;> simp only [ha] at hs <;>
      exact h.and_sound k idD idA idB hs
  | deliverAnd s d =>
    dsimp only [HComAndState.stepBackdoor] at hs
    split_ifs at hs
    · cases ha : hm.hcomAnd.andSlots s d <;> simp only [ha] at hs
      case pending a b =>
        refine h.and_sound_setAnd (fun _ _ h' => ?_) k idD idA idB hs
        simp only [reduceCtorEq, false_or, AndSlotState.verified.injEq] at h'
        rcases h' with ⟨rfl, rfl⟩
        exact h.and_sound s d a b (Or.inl ha)
      all_goals exact h.and_sound k idD idA idB hs
    · exact h.and_sound k idD idA idB hs
  | abortAnd s d =>
    dsimp only [HComAndState.stepBackdoor] at hs
    cases ha : hm.hcomAnd.andSlots s d <;> simp only [ha] at hs
    case verified _ _ => exact h.and_sound k idD idA idB hs
    all_goals exact h.and_sound_setAnd (fun _ _ h' => by simp at h') k idD idA idB hs

private theorem HMSound.hcomAndBack {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) :
    HMSound c C { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } :=
  ⟨h.corrupt_eq,
    fun k => (HComAndState.stepBackdoor_cap hm.hcomAnd bq k).trans (h.cap_eq k),
    h.hcomAndBack_comDeliv bq,
    fun k ids v ho => by
      change ((hm.hcomAnd.stepBackdoor bq).2.hcom.bank k).opened ids = some v at ho
      rw [HComAndState.stepBackdoor_opened hm.hcomAnd bq k] at ho
      simpa only [HComState.allCommitted, agmwBank,
        HComAndState.stepBackdoor_bits hm.hcomAnd bq k] using h.opened_sound k ids v ho,
    h.hcomAndBack_andSound bq,
    fun m uv hs => by
      simpa only [agmwBank, HComAndState.stepBackdoor_bits hm.hcomAnd bq 0,
        HComAndState.stepBackdoor_bits hm.hcomAnd bq 1] using h.mul_shares m uv hs,
    h.mul_out.simStepBackdoor (.hcomAnd bq),
    fun m k hd => by
      simpa only [agmwBank, HComAndState.stepBackdoor_bits hm.hcomAnd bq 0,
        HComAndState.stepBackdoor_bits hm.hcomAnd bq 1] using h.mul_deliv m k hd⟩

/-- Simulator backdoor queries preserve `HMSound` when at least one party is corrupt. -/
theorem HMSound.simStepBackdoor {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (hC : C ≠ ∅) (q : HComMulBackdoor) :
    HMSound c C (agmwSimStepBackdoor q hm).2 := by
  have hout := h.mul_out.simStepBackdoor q
  rcases simStepBackdoor_snd_cases q hm with
    he | ⟨bq, he⟩ | ⟨mId, i, he⟩ | ⟨mId, cs, sp, a, b, hsh, hr0, hr1, ha, hb, he⟩ |
    ⟨mId, i, sp, u, v, _, _, hn, he⟩ | ⟨mId, i, sp, u, v, hr0, hsh, hu, hv, he⟩ <;>
    rw [he] at hout ⊢
  · exact h
  · exact h.hcomAndBack bq
  · exact h.setMul mId _ hout (h.mul_shares mId) (h.mul_deliv mId)
  · have hcor : hm.corrupt ≠ ∅ := h.corrupt_eq ▸ hC
    refine h.setMul mId _ hout (fun uv hs => ?_) (fun k hd => ?_)
    · simp only [ite_eq_right hcor, Option.some.injEq] at hs
      subst hs
      exact ⟨sp, a, b, hr0, hr1, ha, hb, corruptMulShares_xor hm a b cs⟩
    · obtain ⟨_, _, _, hs, _⟩ := h.mul_deliv mId k hd
      simp [hsh] at hs
  · have hbb := h.setBankBit (if i = 0 then u else v) hn
    exact hbb.setMul mId _ hout (hbb.mul_shares mId) (hbb.mul_deliv mId)
  · refine h.setMul mId _ hout (h.mul_shares mId) (fun k hd => ?_)
    by_cases hk : k = i
    · exact ⟨sp, (u, v), hr0, hsh, hu, hv⟩
    · exact h.mul_deliv mId k (by simpa [hk] using hd)

/-- Backdoor steps preserve non-output honest bank bits and monotonic slot fields. -/
theorem simStepBackdoor_frame {c : ℕ} {C : Finset (Fin 2)} {h : Fin 2}
    {hm : HComMulState} (hs : HMSound c C hm)
    (hreq : ∀ mId sp, (hm.mulSlots mId).req h = some sp →
      IsMulOutSlot (if h = 0 then sp.idU else sp.idV))
    (q : HComMulBackdoor) :
    let hm' := (agmwSimStepBackdoor q hm).2
    (∀ id, ¬ IsMulOutSlot id → (agmwBank hm' h).bits id = (agmwBank hm h).bits id) ∧
    (∀ id b, (agmwBank hm (1 - h)).bits id = some b → (agmwBank hm' (1 - h)).bits id = some b) ∧
    (∀ m, (hm'.mulSlots m).req = (hm.mulSlots m).req) ∧
    (∀ m uv, (hm.mulSlots m).shares = some uv → (hm'.mulSlots m).shares = some uv) ∧
    (∀ m k, (hm.mulSlots m).delivered k = true → (hm'.mulSlots m).delivered k = true) := by
  dsimp only
  rcases simStepBackdoor_snd_cases q hm with
    he | ⟨bq, he⟩ | ⟨mId, i, he⟩ | ⟨mId, _, _, _, _, hsh, _, _, _, _, he⟩ |
    ⟨mId, i, sp, u, v, hr0, hsh, hn, he⟩ | ⟨mId, i, _, _, _, _, _, _, _, he⟩ <;> rw [he]
  · exact ⟨fun _ _ => rfl, fun _ _ h' => h', fun _ => rfl, fun _ _ h' => h', fun _ _ h' => h'⟩
  · exact ⟨fun id _ => congrFun (HComAndState.stepBackdoor_bits hm.hcomAnd bq h) id,
      fun id b hb =>
        (congrFun (HComAndState.stepBackdoor_bits hm.hcomAnd bq (1 - h)) id).trans hb,
      fun _ => rfl, fun _ _ h' => h', fun _ _ h' => h'⟩
  · exact ⟨fun _ _ => rfl, fun _ _ h' => h',
      fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
      fun m uv h' => by rcases eq_or_ne m mId with rfl | hm' <;> simp [HComMulState.setMul, *],
      fun m k h' => by rcases eq_or_ne m mId with rfl | hm' <;> simp [HComMulState.setMul, *]⟩
  · refine ⟨fun _ _ => rfl, fun _ _ h' => h',
      fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
      fun m uv h' => ?_,
      fun m k h' => by rcases eq_or_ne m mId with rfl | hm' <;> simp [HComMulState.setMul, *]⟩
    by_cases hm' : m = mId
    · subst hm'; rw [hsh] at h'; cases h'
    · simpa [HComMulState.setMul, hm'] using h'
  · refine ⟨fun id hid => ?_, fun id b hb => bank_setBit_mono hn hb,
      fun m => by
        by_cases hm' : m = mId <;> simp [HComMulState.setMul, HComMulState.setBankBit, hm'],
      fun m uv h' => by
        rcases eq_or_ne m mId with rfl | hm' <;>
          simp [HComMulState.setMul, HComMulState.setBankBit, *],
      fun m k h' => by
        rcases eq_or_ne m mId with rfl | hm' <;>
          simp [HComMulState.setMul, HComMulState.setBankBit, *]⟩
    by_cases hi : h = i
    · subst hi
      obtain ⟨sp', _, _, hr0', hr1', _⟩ := hs.mul_shares mId (u, v) hsh
      rw [hr0] at hr0'; cases hr0'
      have hrh : (hm.mulSlots mId).req h = some sp := by fin_cases h <;> assumption
      have hne : id ≠ (if h = 0 then sp.idU else sp.idV) := fun e => hid (e ▸ hreq mId sp hrh)
      rw [bank_setBit_self]; simp [hne, agmwBank, HComMulState.setMul]
    · rw [bank_setBit_ne _ hi]; rfl
  · refine ⟨fun _ _ => rfl, fun _ _ h' => h',
      fun m => by by_cases hm' : m = mId <;> simp [HComMulState.setMul, hm'],
      fun m uv h' => by rcases eq_or_ne m mId with rfl | hm' <;> simp [HComMulState.setMul, *],
      fun m k h' => ?_⟩
    by_cases hm' : m = mId
    · subst hm'; by_cases hk : k = i <;> simp [HComMulState.setMul, hk, h']
    · simpa [HComMulState.setMul, hm'] using h'

end Cslib.Crypto.Protocols.UC.AuthGMW2OC
