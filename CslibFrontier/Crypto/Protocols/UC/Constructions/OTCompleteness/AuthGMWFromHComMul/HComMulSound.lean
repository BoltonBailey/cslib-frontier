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

State-soundness invariants, backdoor frame lemmas, and public-equivalence congruence laws for
`HComMulState` supporting single-corrupt-party (`h ∉ C ∧ 1 - h ∈ C`) simulation of
`authGMW2Protocol` against `fAuthGMW 2` in this library's call-bounded, static-corruption,
pull-based UC port model (adapting [Canetti2020], Section 4). The single-corrupt simulation
proof, composed `Realizes`, and completeness proofs are outside this module and tracked by #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.IsMulOutSlot`: predicate identifying commitment slots that
  hold `fHComMul` multiplication outputs (disjoint from zero, share, and local-AND slots).
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMOutSound`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound`: output-commitment and full
  commitment/AND/multiplication soundness invariants on `HComMulState`.
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.CorruptMulEq`: agreement of a party's `fHComMul` output
  share across two states wherever both states hold computed multiplication shares.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound.stepInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.HMSound.simStepBackdoor`: soundness preservation under
  arbitrary party inputs and deterministic backdoor steps (for `C ≠ ∅`).
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.simStepBackdoor_frame`: honest-slot framing and
  monotonicity of multiplication slot fields under deterministic backdoor steps.
* `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_setBankBit`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_setBankOpened`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_simProveAnd`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_reqMul`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.corruptMul_reqMul`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_corrupt_stepInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMW2OC.pubEq_simStepBackdoor`: preservation of `AGMWMulPubEq` and
  corrupted-party views across honest simulation helpers, corrupt inputs, and simulator backdoors.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2OC

open scoped AuthGMW2API

/-! ### Slot-tag and bank-update helpers -/

/-- Commitment slots reserved for `fHComMul` output shares (cross-terms and opening pads). -/
@[expose] def IsMulOutSlot (id : ℕ) : Prop :=
  (∃ w, id = agmwSlotMulAB w) ∨ (∃ w, id = agmwSlotMulBA w) ∨ (∃ w r, id = agmwSlotPad w r)

theorem IsMulOutSlot.ne_zero {id : ℕ} (h : IsMulOutSlot id) : id ≠ agmwSlotZero := by
  grind [IsMulOutSlot]

theorem IsMulOutSlot.ne_share {id : ℕ} (h : IsMulOutSlot id) (w' : ℕ) :
    id ≠ agmwSlotShare w' := by
  grind [IsMulOutSlot]

theorem IsMulOutSlot.ne_locAnd {id : ℕ} (h : IsMulOutSlot id) (w' : ℕ) :
    id ≠ agmwSlotLocAnd w' := by
  grind [IsMulOutSlot]

theorem bank_setBit_self (hm : HComMulState) (i : Fin 2) (id : ℕ) (b : Bool) :
    agmwBank (hm.setBankBit i id b) i =
      { agmwBank hm i with bits := Function.update (agmwBank hm i).bits id (some b) } := by
  simp [agmwBank_setBankBit]

theorem bank_setBit_ne (hm : HComMulState) {i k : Fin 2} (h : k ≠ i) (id : ℕ) (b : Bool) :
    agmwBank (hm.setBankBit i id b) k = agmwBank hm k := by
  simp [agmwBank_setBankBit, h]

theorem bank_setOpened_self (hm : HComMulState) (i : Fin 2) (ids : List ℕ) (v : Bool) :
    agmwBank (agmwSetBankOpened hm i ids v) i =
      { agmwBank hm i with opened := Function.update (agmwBank hm i).opened ids (some v) } := by
  simp [agmwBank_setBankOpened]

theorem bank_setOpened_ne (hm : HComMulState) {i k : Fin 2} (h : k ≠ i) (ids : List ℕ) (v : Bool) :
    agmwBank (agmwSetBankOpened hm i ids v) k = agmwBank hm k := by
  simp [agmwBank_setBankOpened, h]

private theorem bank_setBit_mono {hm : HComMulState} {i k : Fin 2} {id id' : ℕ} {b b' : Bool}
    (hnone : (agmwBank hm i).bits id = none) (h : (agmwBank hm k).bits id' = some b') :
    (agmwBank (hm.setBankBit i id b) k).bits id' = some b' := by
  by_cases hk : k = i
  · subst hk
    have hne : id' ≠ id := fun e => by cases (e ▸ h).symm.trans hnone
    simpa [agmwBank_setBankBit, hne] using h
  · simpa [agmwBank_setBankBit, hk] using h

theorem bank_reqMul (hm : HComMulState) (i k : Fin 2) (mId : ℕ) (sp : MulSpec) :
    agmwBank (hm.stepInput i (.reqMul mId sp)).2 k = agmwBank hm k :=
  (agmw_stepInput_reqMul_frame hm i mId sp).2.1 k

private theorem corruptMulShares_xor (s : HComMulState) (a b cs : Bool) :
    ((s.corruptMulShares a b cs).1 ^^ (s.corruptMulShares a b cs).2) = (a && b) := by
  dsimp only [HComMulState.corruptMulShares]
  split_ifs <;> cases cs <;> cases (a && b) <;> rfl

private theorem pick_corruptMulShares {s : HComMulState} {h : Fin 2}
    (hh : h ∉ s.corrupt) (hC : s.corrupt ≠ ∅) (a b cs : Bool) :
    agmwPickShare (1 - h) (s.corruptMulShares a b cs) = cs := by
  obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hC
  fin_cases h <;> fin_cases k <;> simp_all [agmwPickShare, HComMulState.corruptMulShares]

private theorem stepInput_commit_cases (hm : HComMulState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (hm.stepInput i (.commit id b)).2 = hm ∨
      (id < (agmwBank hm i).cap ∧ (agmwBank hm i).bits id = none ∧
        (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b) := by
  by_cases hc : id < (agmwBank hm i).cap ∧ (agmwBank hm i).bits id = none
  · exact Or.inr ⟨hc.1, hc.2, agmw_stepInput_commit_eq hc.1 hc.2⟩
  · simp only [agmwBank] at hc
    exact Or.inl (by simp [HComMulState.stepInput, HComMulState.stepHComAnd,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, ite_eq_right hc])

private theorem stepInput_openLin_cases (hm : HComMulState) (i : Fin 2) (ids : List ℕ) :
    (hm.stepInput i (.openLin ids)).2 = hm ∨
      ((agmwBank hm i).allCommitted ids = true ∧
        (hm.stepInput i (.openLin ids)).2 =
          agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids)) := by
  by_cases ha : (agmwBank hm i).allCommitted ids = true
  · exact Or.inr ⟨ha, agmw_stepInput_openLin_eq ha⟩
  · simp only [agmwBank] at ha
    exact Or.inl (by simp [HComMulState.stepInput, HComMulState.stepHComAnd,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, ha])

private theorem stepInput_reqMul_cases (hm : HComMulState) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    (hm.stepInput i (.reqMul mId sp)).2 = hm ∨
      (mId < hm.cap ∧ sp.inBounds hm.cap = true ∧ (hm.mulSlots mId).req i = none ∧
        (hm.stepInput i (.reqMul mId sp)).2 = hm.setMul mId
          { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) }) := by
  by_cases hc : mId < hm.cap ∧ sp.inBounds hm.cap = true ∧ (hm.mulSlots mId).req i = none
  · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2, agmw_stepInput_reqMul_eq hc.1 hc.2.1 hc.2.2⟩
  · exact Or.inl (by simp [HComMulState.stepInput, Option.isNone_iff_eq_none, and_assoc, hc])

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

private theorem simStepBackdoor_snd_cases (q : HComMulBackdoor) (s : HComMulState) :
    SimStepBackdoorCases s (agmwSimStepBackdoor q s).2 := by
  cases q with
  | hcomAnd bq => exact Or.inr (Or.inl ⟨bq, rfl⟩)
  | queryMul _ | abortMul _ _ =>
    dsimp only [agmwSimStepBackdoor]
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  | computeMul mId cs =>
    dsimp only [agmwSimStepBackdoor]
    repeat' split
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨mId, cs, _, _, _, Option.isNone_iff_eq_none.mp (by grind), ‹_›, by grind, ‹_›, ‹_›,
            by simp [*]⟩)))
  | commitMulOut mId i | deliverMul mId i =>
    dsimp only [agmwSimStepBackdoor]
    repeat' split
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨mId, i, _, _, _, ‹_›, ‹_›, by grind, by simp [*]⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨mId, i, _, _, _, ‹_›, ‹_›, by grind, by grind, rfl⟩))))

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
  fun mId k hk =>
    let ⟨sp, uv, hr, hs, hb⟩ := h mId k hk
    ⟨sp, uv, hr, hs, by by_cases hki : k = i <;> simpa [agmwBank_setBankOpened, hki] using hb⟩

theorem HMOutSound.simProveAnd {hm : HComMulState} (h : HMOutSound hm)
    (i : Fin 2) (a b d : ℕ) : HMOutSound (agmwSimProveAnd i a b d hm) := fun mId k hk => by
  simpa using h mId k (by simpa using hk)

private theorem HMOutSound.setMul {hm : HComMulState} (h : HMOutSound hm) (mId : ℕ) (sl : MulSlot)
    (hsl : ∀ k, sl.outCommitted k = true → ∃ sp uv, sl.req 0 = some sp ∧ sl.shares = some uv ∧
      (agmwBank hm k).bits (if k = 0 then sp.idU else sp.idV) = some (agmwPickShare k uv)) :
    HMOutSound (hm.setMul mId sl) := fun m k hk =>
  if hm' : m = mId then hm' ▸ by simpa using hsl k (by simpa [hm'] using hk)
  else by simpa [hm'] using h m k (by simpa [hm'] using hk)

attribute [local simp]
  HComMulState.stepInput_queryCommit_snd HComMulState.stepInput_queryOpen_snd
  HComMulState.stepInput_queryAnd_snd HComMulState.stepInput_queryMul_snd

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
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ | queryMul _ => simpa using h
  | reqMul mId sp =>
    rcases stepInput_reqMul_cases hm i mId sp with he | ⟨_, _, hrn, he⟩ <;> rw [he]
    · exact h
    · exact h.setMul mId _ fun k hk =>
        let ⟨sp', uv, hr, hs, hb⟩ := h mId k hk; ⟨sp', uv, by grind, hs, hb⟩

theorem HMOutSound.simStepBackdoor {hm : HComMulState} (h : HMOutSound hm)
    (q : HComMulBackdoor) : HMOutSound (agmwSimStepBackdoor q hm).2 := by
  rcases simStepBackdoor_snd_cases q hm with
    he | ⟨bq, he⟩ | ⟨mId, i, he⟩ | ⟨mId, _, _, _, _, hsh, _, _, _, _, he⟩ |
    ⟨mId, i, sp, u, v, hr0, hsh, hn, he⟩ | ⟨mId, i, _, _, _, _, _, _, _, he⟩ <;> rw [he]
  · exact h
  · exact fun m k hk => let ⟨sp, uv, hr, hs, hb⟩ := h m k hk
      ⟨sp, uv, hr, hs, by simpa [agmwBank, HComAndState.stepBackdoor_bits hm.hcomAnd bq k] using hb⟩
  · exact h.setMul mId _ (h mId)
  · exact h.setMul mId _ fun k hk => by
      obtain ⟨_, _, _, hs, _⟩ := h mId k hk
      grind
  · have hbb := h.setBankBit (if i = 0 then u else v) hn
    exact hbb.setMul mId _ fun k hk =>
      if hki : k = i then hki ▸ ⟨sp, (u, v), hr0, hsh, by simp [agmwBank_setBankBit, agmwPickShare]⟩
      else hbb mId k (by simpa [hki] using hk)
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
    fun m uv hs => if hm' : m = mId then hm' ▸ by simpa using hsh uv (by simpa [hm'] using hs)
      else by simpa [hm'] using h.mul_shares m uv (by simpa [hm'] using hs),
    hout,
    fun m k hd => if hm' : m = mId then hm' ▸ by simpa using hdel k (by simpa [hm'] using hd)
      else by simpa [hm'] using h.mul_deliv m k (by simpa [hm'] using hd)⟩

theorem HMSound.setBankBit {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) {i : Fin 2} {id : ℕ} (b : Bool)
    (hnone : (agmwBank hm i).bits id = none) : HMSound c C (hm.setBankBit i id b) := by
  have hnone' : ((agmwBank hm i).bits id).isNone = true := by simp [hnone]
  exact ⟨h.corrupt_eq, fun k => by grind [agmwBank_setBankBit, h.cap_eq k],
    fun k id' hd => by
      have := h.comDeliv k id'
      by_cases hk : k = i <;> by_cases he : id' = id <;> simp_all [agmwBank_setBankBit],
    fun k ids v ho => by
      by_cases hk : k = i
      · subst hk
        obtain ⟨ha, hx⟩ := h.opened_sound k ids v (by simpa [agmwBank_setBankBit] using ho)
        simpa [agmwBank_setBankBit] using
          ⟨allCommitted_update_of_allCommitted ha,
            (xorBits_update_of_allCommitted ha hnone').trans hx⟩
      · simpa [agmwBank_setBankBit, hk] using
          h.opened_sound k ids v (by simpa [agmwBank_setBankBit, hk] using ho),
    fun k idD idA idB ha => by
      by_cases hk : k = i
      · subst hk
        simpa [agmwBank_setBankBit] using
          bitsAndHolds_update_of_isNone (h.and_sound k idD idA idB ha) hnone'
      · simpa [agmwBank_setBankBit, hk] using h.and_sound k idD idA idB ha,
    fun m uv hs =>
      let ⟨sp, a, b', hr0, hr1, ha, hb, hx⟩ := h.mul_shares m uv hs
      ⟨sp, a, b', hr0, hr1, bank_setBit_mono hnone ha, bank_setBit_mono hnone hb, hx⟩,
    h.mul_out.setBankBit b hnone,
    fun m k hd =>
      let ⟨sp, uv, hr0, hs, h0, h1⟩ := h.mul_deliv m k hd
      ⟨sp, uv, hr0, hs, bank_setBit_mono hnone h0, bank_setBit_mono hnone h1⟩⟩

private theorem HMSound.stepInput_openLin {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (i : Fin 2) (ids : List ℕ) :
    HMSound c C (hm.stepInput i (.openLin ids)).2 := by
  rcases stepInput_openLin_cases hm i ids with he | ⟨ha, he⟩ <;> rw [he]
  · exact h
  · have hb k : (agmwBank (agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids)) k).cap =
        6 * c + 1 ∧
      (agmwBank (agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids)) k).bits =
        (agmwBank hm k).bits ∧
      (agmwBank (agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids)) k).comDelivered =
        (agmwBank hm k).comDelivered := by grind [agmwBank_setBankOpened, h.cap_eq k]
    exact ⟨h.corrupt_eq, fun k => (hb k).1,
      fun k id hd => (hb k).2.1.symm ▸ h.comDeliv k id ((hb k).2.2 ▸ hd),
      fun k ids' v ho => by
        have := h.opened_sound k ids' v
        by_cases hk : k = i <;> by_cases he : ids' = ids <;>
          simp_all [agmwBank_setBankOpened, HComState.allCommitted],
      fun k d a b hs => (hb k).2.1.symm ▸ h.and_sound k d a b hs,
      fun m uv hs => by simpa [(hb 0).2.1, (hb 1).2.1] using h.mul_shares m uv hs,
      h.mul_out.setBankOpened i ids _,
      fun m k hd => by simpa [(hb 0).2.1, (hb 1).2.1] using h.mul_deliv m k hd⟩

private theorem HMSound.stepInput_reqMul {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HMSound c C (hm.stepInput i (.reqMul mId sp)).2 := by
  have hout := h.mul_out.stepInput i (.reqMul mId sp)
  rcases stepInput_reqMul_cases hm i mId sp with he | ⟨_, _, hrn, he⟩ <;> rw [he] at hout ⊢
  · exact h
  · exact h.setMul mId _ hout
      (fun uv hs => let ⟨sp', a, b, _, _, ha, hb, hx⟩ := h.mul_shares mId uv hs
        ⟨sp', a, b, by grind, by grind, ha, hb, hx⟩)
      (fun k hd => let ⟨sp', uv, _, hs, h0, h1⟩ := h.mul_deliv mId k hd
        ⟨sp', uv, by grind, hs, h0, h1⟩)

private theorem HMSound.and_sound_setAnd {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) {i : Fin 2} {idD : ℕ} {slot : AndSlotState}
    (hnew : ∀ a b, slot = .pending a b ∨ slot = .verified a b →
      bitsAndHolds (hm.hcomAnd.hcom.bank i).bits a b idD = true) :
    ∀ k d a b,
      (hm.hcomAnd.setAnd i idD slot).andSlots k d = .pending a b ∨
        (hm.hcomAnd.setAnd i idD slot).andSlots k d = .verified a b →
      bitsAndHolds (hm.hcomAnd.hcom.bank k).bits a b d = true := fun k d a b hs =>
  if hk : k = i then
    if hd : d = idD then hk ▸ hd ▸ hnew a b (by simpa [HComAndState.setAnd, hk, hd] using hs)
    else h.and_sound k d a b (by simpa [HComAndState.setAnd, hk, hd] using hs)
  else h.and_sound k d a b (by simpa [HComAndState.setAnd, hk] using hs)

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
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HComAndState.andHolds]
    by_cases hc : (decide (hm.hcomAnd.andSlots i idD = .idle) &&
        bitsAndHolds (hm.hcomAnd.hcom.bank i).bits idA idB idD) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact { h with and_sound := h.and_sound_setAnd fun a b hs => by grind }
    · simpa [hc] using h
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ | queryMul _ => simpa using h
  | reqMul mId sp => exact h.stepInput_reqMul i mId sp

private theorem HMSound.hcomAndBack_comDeliv {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) (k : Fin 2) (id : ℕ)
    (hd : (agmwBank { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } k).comDelivered id =
      true) :
    ((agmwBank { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } k).bits id).isSome = true := by
  cases bq with
  | hcom q =>
    rcases q with ⟨sender, cmd⟩
    dsimp only [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor] at hd ⊢
    by_cases hk : k = sender
    · subst hk
      simp only [Function.update_self] at hd ⊢
      cases cmd with
      | deliverCommit id' =>
        dsimp only [HComState.stepBackdoor] at hd ⊢
        split_ifs at hd ⊢ with hc
        · exact if he : id = id' then (Bool.and_eq_true _ _ ▸ he ▸ hc).2
            else h.comDeliv k id (by simpa [agmwBank, he] using hd)
        · exact h.comDeliv k id hd
      | _ =>
        dsimp only [HComState.stepBackdoor] at hd ⊢
        repeat' split_ifs at hd ⊢
        all_goals exact h.comDeliv k id hd
    · simpa [agmwBank, hk] using h.comDeliv k id (by simpa [agmwBank, hk] using hd)
  | queryAnd s d | deliverAnd s d | abortAnd s d =>
    dsimp only [agmwBank, HComAndState.stepBackdoor] at hd ⊢
    try split_ifs at hd ⊢
    all_goals cases hslot : hm.hcomAnd.andSlots s d <;> simp only [hslot] at hd ⊢ <;>
      exact h.comDeliv k id hd

private theorem HMSound.hcomAndBack_andSound {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) (k : Fin 2) (idD idA idB : ℕ)
    (hs : (hm.hcomAnd.stepBackdoor bq).2.andSlots k idD = .pending idA idB ∨
      (hm.hcomAnd.stepBackdoor bq).2.andSlots k idD = .verified idA idB) :
    bitsAndHolds ((hm.hcomAnd.stepBackdoor bq).2.hcom.bank k).bits idA idB idD = true := by
  rw [HComAndState.stepBackdoor_bits hm.hcomAnd bq k]
  cases bq with
  | hcom _ => exact h.and_sound k idD idA idB hs
  | queryAnd s d | abortAnd s d | deliverAnd s d =>
    dsimp only [HComAndState.stepBackdoor] at hs
    repeat' split at hs
    all_goals
      first
      | exact h.and_sound k idD idA idB hs
      | exact h.and_sound_setAnd (fun a b h' => by
          have := h.and_sound s d a b
          grind [agmwBank]) k idD idA idB hs

private theorem HMSound.hcomAndBack {c : ℕ} {C : Finset (Fin 2)} {hm : HComMulState}
    (h : HMSound c C hm) (bq : HComAndBackdoor) :
    HMSound c C { hm with hcomAnd := (hm.hcomAnd.stepBackdoor bq).2 } :=
  have hb := HComAndState.stepBackdoor_bits hm.hcomAnd bq
  ⟨h.corrupt_eq, fun k => (HComAndState.stepBackdoor_cap hm.hcomAnd bq k).trans (h.cap_eq k),
    h.hcomAndBack_comDeliv bq,
    fun k ids v ho => by
      simpa only [HComState.allCommitted, agmwBank, hb k] using
        h.opened_sound k ids v
          (by simpa [agmwBank, HComAndState.stepBackdoor_opened hm.hcomAnd bq k] using ho),
    h.hcomAndBack_andSound bq,
    fun m uv hs => by simpa only [agmwBank, hb 0, hb 1] using h.mul_shares m uv hs,
    h.mul_out.simStepBackdoor (.hcomAnd bq),
    fun m k hd => by simpa only [agmwBank, hb 0, hb 1] using h.mul_deliv m k hd⟩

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
    exact h.setMul mId _ hout
      (fun uv hs => by
        simp only [ite_eq_right hcor, Option.some.injEq] at hs
        exact hs ▸ ⟨sp, a, b, hr0, hr1, ha, hb, corruptMulShares_xor hm a b cs⟩)
      (fun k hd => by
        obtain ⟨_, _, _, hs, _⟩ := h.mul_deliv mId k hd
        grind)
  · have hbb := h.setBankBit (if i = 0 then u else v) hn
    exact hbb.setMul mId _ hout (hbb.mul_shares mId) (hbb.mul_deliv mId)
  · exact h.setMul mId _ hout (h.mul_shares mId) fun k hd =>
      if hk : k = i then ⟨sp, (u, v), hr0, hsh, hu, hv⟩
      else h.mul_deliv mId k (by simpa [hk] using hd)

private theorem frame_setMul {hm : HComMulState} {mId : ℕ} {sl : MulSlot}
    (hr : sl.req = (hm.mulSlots mId).req := by rfl)
    (hs : ∀ uv, (hm.mulSlots mId).shares = some uv → sl.shares = some uv := by intro _ h; exact h)
    (hd : ∀ k, (hm.mulSlots mId).delivered k = true → sl.delivered k = true := by
      intro _ h; exact h) :
    (∀ m, ((hm.setMul mId sl).mulSlots m).req = (hm.mulSlots m).req) ∧
    (∀ m uv, (hm.mulSlots m).shares = some uv → ((hm.setMul mId sl).mulSlots m).shares = some uv) ∧
    (∀ m k, (hm.mulSlots m).delivered k = true →
      ((hm.setMul mId sl).mulSlots m).delivered k = true) :=
  ⟨fun m => by by_cases hm' : m = mId <;> simp [hm', hr],
   fun m uv h' =>
     if hm' : m = mId then hm' ▸ by simpa using hs uv (hm' ▸ h') else by simpa [hm'] using h',
   fun m k h' =>
     if hm' : m = mId then hm' ▸ by simpa using hd k (hm' ▸ h') else by simpa [hm'] using h'⟩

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
  · exact ⟨fun _ _ => rfl, fun _ _ => id, fun _ => rfl, fun _ _ => id, fun _ _ => id⟩
  · exact ⟨fun id _ => congrFun (HComAndState.stepBackdoor_bits hm.hcomAnd bq h) id,
      fun id b hb =>
        (congrFun (HComAndState.stepBackdoor_bits hm.hcomAnd bq (1 - h)) id).trans hb,
      fun _ => rfl, fun _ _ => id, fun _ _ => id⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => id, frame_setMul rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => id, frame_setMul rfl (hs := fun _ h' => by grind)⟩
  · refine ⟨fun id hid => ?_, fun id b hb => bank_setBit_mono hn hb, frame_setMul rfl⟩
    rcases eq_or_ne h i with rfl | hi
    · obtain ⟨sp', _, _, hr0', hr1', _⟩ := hs.mul_shares mId (u, v) hsh
      have hrh : (hm.mulSlots mId).req h = some sp := by fin_cases h <;> grind
      have hne : id ≠ (if h = 0 then sp.idU else sp.idV) := fun e => hid (e ▸ hreq mId sp hrh)
      simp [agmwBank_setBankBit, hne]
    · simp [agmwBank_setBankBit, hi]
  · exact ⟨fun _ _ => rfl, fun _ _ => id,
      frame_setMul rfl (hd := fun k h' => by by_cases hk : k = i <;> simp [hk, h'])⟩

/-! ### Public equivalence and corrupted-party congruence -/

/-- Agreement of party `j`'s share across `fHComMul` slots with shares in both states. -/
@[expose] def CorruptMulEq (j : Fin 2) (s₁ s₂ : HComMulState) : Prop :=
  ∀ mId uv₁ uv₂, (s₁.mulSlots mId).shares = some uv₁ → (s₂.mulSlots mId).shares = some uv₂ →
    agmwPickShare j uv₁ = agmwPickShare j uv₂

private theorem CorruptMulEq.setMul {j : Fin 2} {s₁ s₂ : HComMulState}
    (hcm : CorruptMulEq j s₁ s₂) (mId : ℕ) {sl₁ sl₂ : MulSlot}
    (h : ∀ u1 u2, sl₁.shares = some u1 → sl₂.shares = some u2 →
      agmwPickShare j u1 = agmwPickShare j u2 := by exact hcm mId) :
    CorruptMulEq j (s₁.setMul mId sl₁) (s₂.setMul mId sl₂) := fun m u1 u2 h1 h2 =>
  if hm : m = mId then h u1 u2 (by simpa [hm] using h1) (by simpa [hm] using h2)
  else hcm m u1 u2 (by simpa [hm] using h1) (by simpa [hm] using h2)

private theorem pubEq_setMul {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (mId : ℕ) {sl₁ sl₂ : MulSlot}
    (hr : sl₁.req = sl₂.req := by first | rfl | exact hp.mul_req mId)
    (hs : sl₁.shares.isSome = sl₂.shares.isSome := by first | rfl | exact hp.mul_isSome mId)
    (ho : sl₁.outCommitted = sl₂.outCommitted := by first | rfl | exact hp.mul_out mId)
    (hd : sl₁.delivered = sl₂.delivered := by first | rfl | exact hp.mul_deliv mId)
    (ha : sl₁.aborted = sl₂.aborted := by first | rfl | exact hp.mul_abort mId) :
    AGMWMulPubEq (s₁.setMul mId sl₁) (s₂.setMul mId sl₂) :=
  ⟨hp.corrupt_eq, hp.bank_eq, hp.and_eq,
    fun m => by by_cases hm : m = mId <;> simp [hm, hr, hp.mul_req],
    fun m => by by_cases hm : m = mId <;> simp [hm, hs, hp.mul_isSome],
    fun m => by by_cases hm : m = mId <;> simp [hm, ho, hp.mul_out],
    fun m => by by_cases hm : m = mId <;> simp [hm, hd, hp.mul_deliv],
    fun m => by by_cases hm : m = mId <;> simp [hm, ha, hp.mul_abort]⟩

/-- Writing committed bits to bank `i` preserves `AGMWMulPubEq`. -/
theorem pubEq_setBankBit {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (id : ℕ) (b₁ b₂ : Bool) :
    AGMWMulPubEq (s₁.setBankBit i id b₁) (s₂.setBankBit i id b₂) := by
  refine { hp with bank_eq := fun k => ?_ }
  by_cases hk : k = i
  · subst hk
    have hb := hp.bank_eq k
    simp only [agmwBank_setBankBit, ↓reduceIte]
    exact { hb with
      bits_rel := fun id' => by by_cases he : id' = id <;> simp [he, hb.bits_rel] }
  · simpa [agmwBank_setBankBit, hk] using hp.bank_eq k

/-- Recording an opened linear combination in bank `i` preserves `AGMWMulPubEq`. -/
theorem pubEq_setBankOpened {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (ids : List ℕ) (v : Bool) :
    AGMWMulPubEq (agmwSetBankOpened s₁ i ids v) (agmwSetBankOpened s₂ i ids v) := by
  refine { hp with bank_eq := fun k => ?_ }
  by_cases hk : k = i
  · subst hk
    have hb := hp.bank_eq k
    simp only [agmwBank_setBankOpened, ↓reduceIte]
    exact { hb with opened_eq := by rw [hb.opened_eq] }
  · simpa [agmwBank_setBankOpened, hk] using hp.bank_eq k

/-- Simulator dummy `proveAnd` updates preserve `AGMWMulPubEq`. -/
theorem pubEq_simProveAnd {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (a b d : ℕ) :
    AGMWMulPubEq (agmwSimProveAnd i a b d s₁) (agmwSimProveAnd i a b d s₂) := by
  dsimp only [agmwSimProveAnd]
  rw [hp.and_eq]
  split
  · exact { hp with and_eq := by simp [HComAndState.setAnd, hp.and_eq] }
  · exact hp

/-- Party `i`'s `reqMul` step preserves `AGMWMulPubEq`. -/
theorem pubEq_reqMul {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    AGMWMulPubEq (s₁.stepInput i (.reqMul mId sp)).2 (s₂.stepInput i (.reqMul mId sp)).2 := by
  dsimp only [HComMulState.stepInput]
  rw [hp.cap_eq, hp.mul_req mId]
  split
  · exact pubEq_setMul hp mId (hr := rfl)
  · exact hp

/-- Party `i`'s `reqMul` step preserves `CorruptMulEq j`. -/
theorem corruptMul_reqMul {j : Fin 2} {s₁ s₂ : HComMulState} (hcm : CorruptMulEq j s₁ s₂)
    (i : Fin 2) (mId : ℕ) (sp : MulSpec) :
    CorruptMulEq j (s₁.stepInput i (.reqMul mId sp)).2 (s₂.stepInput i (.reqMul mId sp)).2 :=
  fun m u1 u2 h1 h2 =>
    hcm m u1 u2
      (((agmw_stepInput_reqMul_frame s₁ i mId sp).2.2 m).1.symm.trans h1)
      (((agmw_stepInput_reqMul_frame s₂ i mId sp).2.2 m).1.symm.trans h2)

private theorem pubEq_queryMul {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (hcm : CorruptMulEq i s₁ s₂) (mId : ℕ) :
    (s₁.stepInput i (.queryMul mId)).1 = (s₂.stepInput i (.queryMul mId)).1 := by
  dsimp only [HComMulState.stepInput]
  rw [h.cap_eq, h.mul_deliv mId, h.mul_abort mId]
  by_cases hlt : mId < s₂.cap <;> simp only [hlt, ↓reduceIte]
  by_cases hd : (s₂.mulSlots mId).delivered i = true <;> simp only [hd, ↓reduceIte]
  · have hms := h.mul_isSome mId
    rcases h1 : (s₁.mulSlots mId).shares with _ | ⟨u1, v1⟩ <;>
      rcases h2 : (s₂.mulSlots mId).shares with _ | ⟨u2, v2⟩ <;>
      first | rfl | simpa [agmwPickShare] using hcm mId (u1, v1) (u2, v2) h1 h2 | simp_all
  · by_cases ha : (s₂.mulSlots mId).aborted i = true <;> simp [ha]

private abbrev CorruptStepOk (h : Fin 2) (s₁ r₁ r₂ : HComMulState)
    (o₁ o₂ : Option HComMulOutput) : Prop :=
  let j := 1 - h
  o₁ = o₂ ∧ AGMWMulPubEq r₁ r₂ ∧ agmwBank r₁ j = agmwBank r₂ j ∧
    CorruptMulEq j r₁ r₂ ∧ agmwBank r₁ h = agmwBank s₁ h ∧
    (∀ id b, (agmwBank s₁ j).bits id = some b → (agmwBank r₁ j).bits id = some b) ∧
    (∀ m, (r₁.mulSlots m).req h = (s₁.mulSlots m).req h ∧
      (r₁.mulSlots m).shares = (s₁.mulSlots m).shares ∧
      (r₁.mulSlots m).delivered = (s₁.mulSlots m).delivered)

private theorem corruptStepOk_noop {h : Fin 2} {s₁ s₂ : HComMulState}
    (hp : AGMWMulPubEq s₁ s₂) (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h))
    (hcm : CorruptMulEq (1 - h) s₁ s₂) (y : HComMulInput)
    (h1 : (s₁.stepInput (1 - h) y).1 = (s₂.stepInput (1 - h) y).1)
    (e1 : (s₁.stepInput (1 - h) y).2 = s₁) (e2 : (s₂.stepInput (1 - h) y).2 = s₂) :
    CorruptStepOk h s₁ (s₁.stepInput (1 - h) y).2 (s₂.stepInput (1 - h) y).2
      (s₁.stepInput (1 - h) y).1 (s₂.stepInput (1 - h) y).1 := by
  rw [e1, e2]
  exact ⟨h1, hp, hcb, hcm, rfl, fun _ _ => id, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem stepInput_sender_fst_eq {s₁ s₂ : HComMulState} {j : Fin 2}
    (hcb : agmwBank s₁ j = agmwBank s₂ j) (x : HComMulInput)
    (hx : (∃ id b, x = .commit id b) ∨ (∃ ids, x = .openLin ids)) :
    (s₁.stepInput j x).1 = (s₂.stepInput j x).1 := by
  rcases hx with ⟨id, b, rfl⟩ | ⟨ids, rfl⟩ <;>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput] <;>
    rw [show s₁.hcomAnd.hcom.bank j = s₂.hcomAnd.hcom.bank j from hcb]

private theorem pubEq_corrupt_commit {h : Fin 2} {s₁ s₂ : HComMulState}
    (hp : AGMWMulPubEq s₁ s₂) (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h))
    (hcm : CorruptMulEq (1 - h) s₁ s₂) (hne : h ≠ 1 - h) (id : ℕ) (b : Bool) :
    CorruptStepOk h s₁ (s₁.stepInput (1 - h) (.commit id b)).2
      (s₂.stepInput (1 - h) (.commit id b)).2
      (s₁.stepInput (1 - h) (.commit id b)).1 (s₂.stepInput (1 - h) (.commit id b)).1 := by
  set j := 1 - h
  have hfst := stepInput_sender_fst_eq hcb _ (Or.inl ⟨id, b, rfl⟩)
  by_cases hc : id < (agmwBank s₁ j).cap ∧ (agmwBank s₁ j).bits id = none
  · have hc2 : id < (agmwBank s₂ j).cap ∧ (agmwBank s₂ j).bits id = none := hcb ▸ hc
    rw [agmw_stepInput_commit_eq (b := b) hc.1 hc.2, agmw_stepInput_commit_eq (b := b) hc2.1 hc2.2]
    exact ⟨hfst, pubEq_setBankBit hp j id b b,
      by simp [agmwBank_setBankBit, j, hcb], hcm, by simp [agmwBank_setBankBit, hne],
      fun _ _ hb => bank_setBit_mono hc.2 hb, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · exact corruptStepOk_noop hp hcb hcm _ hfst
      ((stepInput_commit_cases s₁ j id b).resolve_right fun h' => hc ⟨h'.1, h'.2.1⟩)
      ((stepInput_commit_cases s₂ j id b).resolve_right fun h' => hc (hcb.symm ▸ ⟨h'.1, h'.2.1⟩))

private theorem pubEq_corrupt_openLin {h : Fin 2} {s₁ s₂ : HComMulState}
    (hp : AGMWMulPubEq s₁ s₂) (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h))
    (hcm : CorruptMulEq (1 - h) s₁ s₂) (hne : h ≠ 1 - h) (ids : List ℕ) :
    CorruptStepOk h s₁ (s₁.stepInput (1 - h) (.openLin ids)).2
      (s₂.stepInput (1 - h) (.openLin ids)).2
      (s₁.stepInput (1 - h) (.openLin ids)).1 (s₂.stepInput (1 - h) (.openLin ids)).1 := by
  set j := 1 - h
  have hfst := stepInput_sender_fst_eq hcb _ (Or.inr ⟨ids, rfl⟩)
  by_cases ha : (agmwBank s₁ j).allCommitted ids = true
  · rw [agmw_stepInput_openLin_eq ha, agmw_stepInput_openLin_eq (hcb ▸ ha), hcb]
    exact ⟨hfst, pubEq_setBankOpened hp j ids _,
      by simp [agmwBank_setBankOpened, j, hcb], hcm, by simp [agmwBank_setBankOpened, hne],
      fun _ _ hb => by simpa [agmwBank_setBankOpened, j, hcb] using hb,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  · exact corruptStepOk_noop hp hcb hcm _ hfst
      ((stepInput_openLin_cases s₁ j ids).resolve_right fun h' => ha h'.1)
      ((stepInput_openLin_cases s₂ j ids).resolve_right fun h' => ha (hcb.symm ▸ h'.1))

/-- Corrupt party input steps preserve public equivalence, corrupt views, and monotonicity. -/
theorem pubEq_corrupt_stepInput {h : Fin 2} {s₁ s₂ : HComMulState}
    (hp : AGMWMulPubEq s₁ s₂) (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h))
    (hcm : CorruptMulEq (1 - h) s₁ s₂) (x : HComMulInput) :
    let j := 1 - h
    let r₁ := s₁.stepInput j x
    let r₂ := s₂.stepInput j x
    r₁.1 = r₂.1 ∧ AGMWMulPubEq r₁.2 r₂.2 ∧ agmwBank r₁.2 j = agmwBank r₂.2 j ∧
      CorruptMulEq j r₁.2 r₂.2 ∧ agmwBank r₁.2 h = agmwBank s₁ h ∧
      (∀ id b, (agmwBank s₁ j).bits id = some b → (agmwBank r₁.2 j).bits id = some b) ∧
      (∀ m, (r₁.2.mulSlots m).req h = (s₁.mulSlots m).req h ∧
        (r₁.2.mulSlots m).shares = (s₁.mulSlots m).shares ∧
        (r₁.2.mulSlots m).delivered = (s₁.mulSlots m).delivered) := by
  set j := 1 - h
  have hne : h ≠ j := by fin_cases h <;> decide
  cases x with
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ | queryMul _ =>
    exact corruptStepOk_noop hp hcb hcm _
      (by first | exact hp.queryCommit_eq .. | exact hp.queryOpen_eq .. |
        exact hp.queryAnd_eq .. | exact pubEq_queryMul hp j hcm _) (by simp) (by simp)
  | commit id b => exact pubEq_corrupt_commit hp hcb hcm hne id b
  | openLin ids => exact pubEq_corrupt_openLin hp hcb hcm hne ids
  | proveAnd a b d =>
    have hcb' : s₁.hcomAnd.hcom.bank j = s₂.hcomAnd.hcom.bank j := hcb
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HComAndState.andHolds]
    simp only [hp.and_eq, hcb', Bool.and_eq_true, decide_eq_true_eq]
    by_cases hc : s₂.hcomAnd.andSlots j d = .idle ∧
        bitsAndHolds (s₂.hcomAnd.hcom.bank j).bits a b d = true
    · simp only [ite_eq_left hc]
      exact ⟨trivial, { hp with and_eq := by simp [HComAndState.setAnd, hp.and_eq] },
        hcb, hcm, rfl, fun _ _ => id, by simp⟩
    · simp [hc, hp, hcb, hcm]
  | reqMul mId sp =>
    have hf1 := agmw_stepInput_reqMul_frame s₁ j mId sp
    have hf2 := agmw_stepInput_reqMul_frame s₂ j mId sp
    refine ⟨by dsimp only [HComMulState.stepInput]; split_ifs <;> rfl,
      pubEq_reqMul hp j mId sp, by rw [hf1.2.1, hf2.2.1, hcb],
      corruptMul_reqMul hcm j mId sp, hf1.2.1 h, fun _ _ hb => by rwa [hf1.2.1],
      fun m => ⟨by
        dsimp only [HComMulState.stepInput]
        split
        · by_cases hm : m = mId <;> simp [hm, hne]
        · rfl, (hf1.2.2 m).1, (hf1.2.2 m).2.2⟩⟩

private theorem deliverMul_cond_iff {h : Fin 2} {s₁ s₂ : HComMulState}
    (hh : h ∉ s₁.corrupt) (hp : AGMWMulPubEq s₁ s₂)
    (ho1 : HMOutSound s₁) (ho2 : HMOutSound s₂)
    (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h)) (hcm : CorruptMulEq (1 - h) s₁ s₂)
    {mId : ℕ} {sp : MulSpec} {u1 v1 u2 v2 : Bool}
    (hr1 : (s₁.mulSlots mId).req 0 = some sp)
    (hs1 : (s₁.mulSlots mId).shares = some (u1, v1))
    (hs2 : (s₂.mulSlots mId).shares = some (u2, v2)) :
    (((0 : Fin 2) ∈ s₁.corrupt ∨ (s₁.mulSlots mId).outCommitted 0 = true) ∧
      ((1 : Fin 2) ∈ s₁.corrupt ∨ (s₁.mulSlots mId).outCommitted 1 = true) ∧
      (agmwBank s₁ 0).bits sp.idU = some u1 ∧ (agmwBank s₁ 1).bits sp.idV = some v1) ↔
    (((0 : Fin 2) ∈ s₂.corrupt ∨ (s₂.mulSlots mId).outCommitted 0 = true) ∧
      ((1 : Fin 2) ∈ s₂.corrupt ∨ (s₂.mulSlots mId).outCommitted 1 = true) ∧
      (agmwBank s₂ 0).bits sp.idU = some u2 ∧ (agmwBank s₂ 1).bits sp.idV = some v2) := by
  have hbit {s : HComMulState} {uv : Bool × Bool} (ho : HMOutSound s)
      (hr : (s.mulSlots mId).req 0 = some sp) (hs : (s.mulSlots mId).shares = some uv)
      (k : Fin 2) (hk : (s.mulSlots mId).outCommitted k = true) :
      (agmwBank s k).bits (if k = 0 then sp.idU else sp.idV) = some (agmwPickShare k uv) := by
    obtain ⟨_, _, hr', hs', hb'⟩ := ho mId k hk
    cases hr'.symm.trans hr
    cases hs'.symm.trans hs
    exact hb'
  have hpk := hcm mId (u1, v1) (u2, v2) hs1 hs2
  have hout := hp.mul_out mId
  rw [← hp.corrupt_eq]
  fin_cases h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self, agmwPickShare,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hh hcb hpk <;>
    simp only [hh, false_or, hout, hcb, hpk] <;>
    constructor <;>
    rintro ⟨h0, h1, hu, hv⟩ <;>
    first
    | exact ⟨h0, h1, by simpa [agmwPickShare] using hbit ho2 (hp.mul_req mId ▸ hr1) hs2 0 h0, hv⟩
    | exact ⟨h0, h1, by simpa [agmwPickShare] using hbit ho1 hr1 hs1 0 (hout.symm ▸ h0), hv⟩
    | exact ⟨h0, h1, hu, by simpa [agmwPickShare] using hbit ho2 (hp.mul_req mId ▸ hr1) hs2 1 h1⟩
    | exact ⟨h0, h1, hu, by simpa [agmwPickShare] using hbit ho1 hr1 hs1 1 (hout.symm ▸ h1)⟩

/-- Simulator backdoor queries preserve public equivalence and corrupt party views. -/
theorem pubEq_simStepBackdoor {h : Fin 2} {s₁ s₂ : HComMulState}
    (hh : h ∉ s₁.corrupt) (hp : AGMWMulPubEq s₁ s₂)
    (ho1 : HMOutSound s₁) (ho2 : HMOutSound s₂)
    (hcb : agmwBank s₁ (1 - h) = agmwBank s₂ (1 - h))
    (hcm : CorruptMulEq (1 - h) s₁ s₂) (q : HComMulBackdoor) :
    let r₁ := agmwSimStepBackdoor q s₁
    let r₂ := agmwSimStepBackdoor q s₂
    r₁.1 = r₂.1 ∧ AGMWMulPubEq r₁.2 r₂.2 ∧
      agmwBank r₁.2 (1 - h) = agmwBank r₂.2 (1 - h) ∧ CorruptMulEq (1 - h) r₁.2 r₂.2 := by
  cases q with
  | hcomAnd bq =>
    obtain ⟨hr, hp'⟩ := hp.hcomAnd_stepBackdoor bq
    exact ⟨congrArg HComMulBackR.hcomAnd hr, hp', agmwBank_hcomAnd_stepBackdoor hcb bq, hcm⟩
  | queryMul mId =>
    dsimp only [agmwSimStepBackdoor]
    rw [hp.cap_eq, hp.mul_req mId, hp.mul_isSome mId, hp.mul_deliv mId, hp.mul_abort mId]
    split_ifs <;> exact ⟨rfl, hp, hcb, hcm⟩
  | abortMul mId i =>
    dsimp only [agmwSimStepBackdoor]
    rw [hp.cap_eq, hp.mul_deliv mId]
    split_ifs
    · exact ⟨rfl, pubEq_setMul hp mId (ha := by simp [hp.mul_abort mId]), hcb, hcm.setMul mId⟩
    all_goals exact ⟨rfl, hp, hcb, hcm⟩
  | computeMul mId cs =>
    rcases hp.computeMul_cases mId cs with ⟨e1, e2⟩ | ⟨a₁, b₁, a₂, b₂, e1, e2⟩
    · rw [e1, e2]
      exact ⟨rfl, hp, hcb, hcm⟩
    · rw [e1, e2, ← hp.corrupt_eq]
      refine ⟨rfl, pubEq_setMul hp mId (hs := rfl), hcb, hcm.setMul mId fun _ _ h1 h2 => ?_⟩
      cases h1
      cases h2
      by_cases hC : s₁.corrupt = ∅ <;> simp only [hC, ↓reduceIte]
      rw [pick_corruptMulShares hh hC,
        pick_corruptMulShares (hp.corrupt_eq ▸ hh) (hp.corrupt_eq ▸ hC)]
  | commitMulOut mId i =>
    rcases hp.commitMulOut_cases mId i with ⟨e1, e2⟩ | ⟨sp, u1, v1, u2, v2, hs1, hs2, e1, e2⟩
    · rw [e1, e2]
      exact ⟨rfl, hp, hcb, hcm⟩
    · rw [e1, e2]
      refine ⟨rfl, pubEq_setBankBit (pubEq_setMul hp mId (ho := by simp [hp.mul_out mId])) i _ _ _,
        ?_, hcm.setMul mId⟩
      by_cases hi : 1 - h = i
      · have hpk : (if 1 - h = 0 then u1 else v1) = if 1 - h = 0 then u2 else v2 := by
          simpa [agmwPickShare] using hcm mId _ _ hs1 hs2
        simp [agmwBank_setBankBit, ← hi, hcb, hpk]
      · simp [agmwBank_setBankBit, hi, hcb]
  | deliverMul mId i =>
    rcases hp.deliverMul_cases mId i with ⟨e1, e2⟩ | ⟨sp, u1, v1, u2, v2, hr1, hs1, hs2, e1, e2⟩
    · rw [e1, e2]
      exact ⟨rfl, hp, hcb, hcm⟩
    · rw [e1, e2]
      simp only [deliverMul_cond_iff hh hp ho1 ho2 hcb hcm hr1 hs1 hs2]
      split_ifs
      · exact ⟨rfl, pubEq_setMul hp mId (hd := by simp [hp.mul_deliv mId]), hcb, hcm.setMul mId⟩
      · exact ⟨rfl, hp, hcb, hcm⟩

end Cslib.Crypto.Protocols.UC.AuthGMW2OC
