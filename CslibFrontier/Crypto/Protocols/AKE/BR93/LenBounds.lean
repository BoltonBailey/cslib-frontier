/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared polynomial-time and encoding-length helpers for BR93 reductions

Internal helper module factoring the `ComputableInPolyTime` lemmas for `BR93State` operations and
the `encBR93State` length-growth bounds shared by `CslibFrontier.Crypto.Protocols.AKE.BR93.Forge`
and `CslibFrontier.Crypto.Protocols.AKE.BR93.DDH`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM

/-! ### Shared `BR93State` polynomial-time helpers -/

/-- Validating a canonical `SignedShareMsg` wire framing is polynomial-time computable. -/
private theorem computableInPolyTime_checkSignedShareMsg :
    ComputableInPolyTime (fun w : List Bool => encSignedShareMsg (decSignedShareMsg.decode w) == w)
      encBits encBool :=
  ComputableInPolyTime.beq (encA := encBits)
    (ComputableInPolyTime.encoding_comp decSignedShareMsg.computableInPolyTime)
    ComputableInPolyTime.id'

/-- `BR93State.getSlot` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_getSlot :
    ComputableInPolyTime (fun p : BR93State × Role × ℕ => p.1.getSlot p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encNat)) (encSilentOption encBR93Slot) := by
  realize_ppt [BR93State.getSlot, BR93State.slots]

/-- Product encoding for a BR93 challenger state paired with a role, session index, and slot. -/
abbrev encBR93SlotQuery : BR93State × Role × ℕ × BR93Slot ↪ List Bool :=
  encProd encBR93State (encProd encRole (encProd encNat encBR93Slot))

/-- `BR93State.setSlot` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_setSlot :
    ComputableInPolyTime (fun p : BR93State × Role × ℕ × BR93Slot =>
      p.1.setSlot p.2.1 p.2.2.1 p.2.2.2)
      encBR93SlotQuery encBR93State := by
  realize_ppt [BR93State.setSlot]

/-- `BR93Slot.matchesPartner` is polynomial-time computable. -/
theorem computableInPolyTime_br93_matchesPartner :
    ComputableInPolyTime (fun p : BR93Slot × BR93Slot => p.1.matchesPartner p.2)
      (encProd encBR93Slot encBR93Slot) encBool := by
  realize_ppt [BR93Slot.matchesPartner]

/-- `BR93State.hasPartnerRevealed` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_hasPartnerRevealed :
    ComputableInPolyTime (fun p : BR93State × Role × BR93Slot =>
      p.1.hasPartnerRevealed p.2.1 p.2.2)
      (encProd encBR93State (encProd encRole encBR93Slot)) encBool := by
  have _ := computableInPolyTime_br93_matchesPartner
  realize_ppt [BR93State.hasPartnerRevealed]

/-- `BR93State.isTestedOrPartner` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_isTestedOrPartner :
    ComputableInPolyTime (fun p : BR93State × Role × ℕ × BR93Slot =>
      p.1.isTestedOrPartner p.2.1 p.2.2.1 p.2.2.2)
      encBR93SlotQuery encBool := by
  have _ := computableInPolyTime_br93_matchesPartner
  realize_ppt [BR93State.isTestedOrPartner]

/-- `BR93State.finishSlot` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_finishSlot :
    ComputableInPolyTime (fun p : BR93State × ℕ × BR93Slot × List Bool × List Bool × List Bool =>
      p.1.finishSlot p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encBR93State (encProd encNat (encProd encBR93Slot
        (encProd encBits (encProd encBits encBits))))) encBR93State := by
  realize_ppt [BR93State.finishSlot]

/-- `BR93State.corruptStep false [] []` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_corruptStep :
    ComputableInPolyTime (fun p : BR93State × List Bool => p.1.corruptStep false [] [] p.2)
      (encProd encBR93State encBits) (encProd encBits encBR93State) := by
  have _ := decRole.computableInPolyTime
  realize_ppt [BR93State.corruptStep]

/-- `BR93State.revealStep` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_revealStep :
    ComputableInPolyTime (fun p : BR93State × List Bool => p.1.revealStep p.2)
      (encProd encBR93State encBits) (encProd encBits encBR93State) := by
  have _ := decBR93SessionRef.computableInPolyTime
  have _ := computableInPolyTime_br93_getSlot
  have _ := computableInPolyTime_br93_setSlot
  have _ := computableInPolyTime_br93_isTestedOrPartner
  realize_ppt [BR93State.revealStep]

/-- `BR93State.testCheck` is polynomial-time computable. -/
private theorem computableInPolyTime_br93_testCheck :
    ComputableInPolyTime (fun p : BR93State × List Bool => p.1.testCheck p.2)
      (encProd encBR93State encBits) (encSilentOption (encProd encBR93Slot encBR93State)) := by
  have _ := decBR93SessionRef.computableInPolyTime
  have _ := computableInPolyTime_br93_getSlot
  have _ := computableInPolyTime_br93_hasPartnerRevealed
  realize_ppt [BR93State.testCheck]

/-- Encoding `AKEPublic` from `(d, pkA, pkB)` to bits is polynomial-time computable. -/
private theorem computableInPolyTime_encAKEPublic (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      encAKEPublic F.Desc F.encDesc ⟨p.1, p.2.1, p.2.2⟩)
      (encProd F.encDesc (encProd encBits encBits)) encBits :=
  ComputableInPolyTime.encoding_comp (output := encAKEPublic F.Desc F.encDesc) (by realize_ppt)

/-- Pair-uncurried `F.sampleExp` is uniform strict PPT. -/
private theorem isPPTOn_sampleExp_pair (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 :=
  F.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

/-- Encoding `F.generator d` to bits is polynomial-time computable. -/
private theorem computableInPolyTime_encode_gen (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d)) F.encDesc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_encode_generator ComputableInPolyTime.id'

/-! ### Shared encoding-length caps and `BR93State` step bounds -/

/-- Bundled polynomial output-length bounds for the group, signature, and wire-decoder primitives
used by both BR93 reductions (`signedDHToEUFCMA` and `signedDHToDDH`). -/
structure BR93LenCaps (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) where
  /-- Constant factor for `F.sampleExp` binary output length. -/
  cE : ℕ
  /-- Degree for `F.sampleExp` binary output length. -/
  dE : ℕ
  /-- Output-length bound for `F.sampleExp`. -/
  hExp : ∀ p : ℕ × F.Desc, ∀ a ∈ (ProbComp.eval (F.sampleExp p.1 p.2)).support,
    (encNat a).length ≤ cE * ((encProd encUnary F.encDesc p).length + 1) ^ dE
  /-- Constant factor for `F.encode d (F.generator d)` length. -/
  cG : ℕ
  /-- Degree for `F.encode d (F.generator d)` length. -/
  dG : ℕ
  /-- Output-length bound for encoding the generator. -/
  hGen : ∀ d : F.Desc,
    (F.encode d (F.generator d)).length ≤ cG * ((F.encDesc d).length + 1) ^ dG
  /-- Constant factor for `F.smul` output length. -/
  cM : ℕ
  /-- Degree for `F.smul` output length. -/
  dM : ℕ
  /-- Output-length bound for `F.smul`. -/
  hSmul : ∀ p : F.Desc × ℕ × List Bool,
    (F.smul p).length ≤ cM * ((encProd F.encDesc (encProd encNat encBits) p).length + 1) ^ dM
  /-- Constant factor for `S.sign` output length. -/
  cS : ℕ
  /-- Degree for `S.sign` output length. -/
  dS : ℕ
  /-- Output-length bound for `S.sign`. -/
  hSign : ∀ p : List Bool × List Bool, ∀ sig ∈ (ProbComp.eval (S.sign p.1 p.2)).support,
    sig.length ≤ cS * ((encProd encBits encBits p).length + 1) ^ dS
  /-- Constant factor for `decSignedShareMsg` output length. -/
  cW : ℕ
  /-- Degree for `decSignedShareMsg` output length. -/
  dW : ℕ
  /-- Output-length bound for `decSignedShareMsg`. -/
  hWire : ∀ w : List Bool,
    (encSignedShareMsg (decSignedShareMsg.decode w)).length ≤ cW * (w.length + 1) ^ dW
  /-- Constant factor for `decBR93FinishReq` output length. -/
  cF : ℕ
  /-- Degree for `decBR93FinishReq` output length. -/
  dF : ℕ
  /-- Output-length bound for `decBR93FinishReq`. -/
  hFin : ∀ w : List Bool,
    (encBR93FinishReq (decBR93FinishReq.decode w)).length ≤ cF * (w.length + 1) ^ dF
  /-- Constant factor for `decBR93SessionRef` output length. -/
  cR : ℕ
  /-- Degree for `decBR93SessionRef` output length. -/
  dR : ℕ
  /-- Output-length bound for `decBR93SessionRef`. -/
  hRef : ∀ w : List Bool,
    (encBR93SessionRef (decBR93SessionRef.decode w)).length ≤ cR * (w.length + 1) ^ dR
  /-- Constant factor for `ofBits` (`Decoder.nat`) output length. -/
  cN : ℕ
  /-- Degree for `ofBits` (`Decoder.nat`) output length. -/
  dN : ℕ
  /-- Output-length bound for `ofBits`. -/
  hOf : ∀ w : List Bool, (encNat (ofBits w)).length ≤ cN * (w.length + 1) ^ dN

namespace BR93LenCaps

/-- Construct `BR93LenCaps F S` from the polynomial-time witnesses of `F`, `S`, and the BR93
decoders. -/
theorem nonempty (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    Nonempty (BR93LenCaps F S) := by
  have hSample : IsPPTOn (encProd encUnary F.encDesc) encNat fun p => F.sampleExp p.1 p.2 := by
    realize_ppt
  have hGenP : ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d))
      F.encDesc encBits := by
    realize_ppt
  obtain ⟨cE, dE, hExp⟩ := hSample.length_le
  obtain ⟨cG, dG, hGen⟩ := hGenP.isPPTOn.length_le
  obtain ⟨cM, dM, hSmul⟩ := F.computableInPolyTime_smul.isPPTOn.length_le
  obtain ⟨cS, dS, hSign⟩ := S.sign_ppt.length_le
  obtain ⟨cW, dW, hWire⟩ := decSignedShareMsg.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cF, dF, hFin⟩ := decBR93FinishReq.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cR, dR, hRef⟩ := decBR93SessionRef.computableInPolyTime.isPPTOn.length_le
  obtain ⟨cN, dN, hOf⟩ := Decoder.nat.computableInPolyTime.isPPTOn.length_le
  exact ⟨⟨cE, dE, hExp, cG, dG, fun d => by simpa using hGen d _ (by simp),
    cM, dM, fun p => by simpa using hSmul p _ (by simp),
    cS, dS, fun p sig hs => by simpa using hSign p sig hs,
    cW, dW, fun w => by simpa using hWire w _ (by simp),
    cF, dF, fun w => by simpa using hFin w _ (by simp),
    cR, dR, fun w => by simpa using hRef w _ (by simp),
    cN, dN, fun w => by simpa only [encBits_apply] using hOf w (ofBits w) (by simp [Decoder.nat])⟩⟩

variable {F : PrimeOrderGroupFamily} {S : WordSignatureScheme} (C : BR93LenCaps F S)

/-- Polynomial bound on `(encNat a).length` for `a ∈ F.sampleExp n d`. -/
@[expose] def expCap (n : ℕ) (d : F.Desc) : ℕ :=
  C.cE * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ C.dE

/-- Polynomial bound on `(encNat (ofBits bits)).length` when `bits.length ≤ expCap n d`. -/
@[expose] def ofExpCap (n : ℕ) (d : F.Desc) : ℕ :=
  C.cN * (C.expCap n d + 1) ^ C.dN

/-- Polynomial bound on `(F.encode d (F.generator d)).length`. -/
@[expose] def genCap (d : F.Desc) : ℕ :=
  C.cG * ((F.encDesc d).length + 1) ^ C.dG

/-- Polynomial bound on `(F.smul (d, e, x)).length`. -/
@[expose] def smulCap (d : F.Desc) (eLen xLen : ℕ) : ℕ :=
  C.cM * (2 * (F.encDesc d).length + 2 * eLen + xLen + 5) ^ C.dM

/-- Polynomial bound on decoded `SignedShareMsg` field lengths from a `wLen`-bit word. -/
@[expose] def wireCap (wLen : ℕ) : ℕ := C.cW * (wLen + 1) ^ C.dW

/-- Polynomial bound on decoded `BR93FinishReq` message length from a `wLen`-bit word. -/
@[expose] def finCap (wLen : ℕ) : ℕ := C.cF * (wLen + 1) ^ C.dF

/-- Polynomial bound on decoded `BR93SessionRef` index encoding length from a `wLen`-bit word. -/
@[expose] def refCap (wLen : ℕ) : ℕ := C.cR * (wLen + 1) ^ C.dR

/-- Monotonicity of `wireCap`. -/
theorem wireCap_mono {a b : ℕ} (h : a ≤ b) : C.wireCap a ≤ C.wireCap b :=
  Nat.mul_le_mul_left C.cW (Nat.pow_le_pow_left (by omega) C.dW)

/-- Length bound on `F.smul (d, e, x)`. -/
theorem smul_le (d : F.Desc) (e : ℕ) (x : List Bool) {eLen xLen : ℕ}
    (he : (encNat e).length ≤ eLen) (hx : x.length ≤ xLen) :
    (F.smul (d, e, x)).length ≤ C.smulCap d eLen xLen := by
  refine (C.hSmul (d, e, x)).trans (Nat.mul_le_mul_left C.cM (Nat.pow_le_pow_left ?_ C.dM))
  enc_len

/-- Length bound on the `share` and `sig` fields of `decSignedShareMsg.decode w`. -/
theorem decWire_le (w : List Bool) :
    (decSignedShareMsg.decode w).share.length ≤ C.wireCap w.length ∧
      (decSignedShareMsg.decode w).sig.length ≤ C.wireCap w.length := by
  have h := C.hWire w
  simp only [encSignedShareMsg_apply, encSignedShareMsgFields, length_encProd, encBits_apply] at h
  dsimp only [wireCap]
  exact ⟨by omega, by omega⟩

/-- Length bound on `(decBR93FinishReq.decode w).message`. -/
theorem decFin_le (w : List Bool) :
    (decBR93FinishReq.decode w).message.length ≤ C.finCap w.length := by
  have h := C.hFin w
  simp only [encBR93FinishReq_apply, encBR93FinishReqFields, length_encProd, encBits_apply] at h
  dsimp only [finCap]
  omega

/-- Length bound on `(encNat (decBR93SessionRef.decode w).sessionIdx).length`. -/
private theorem decRef_le (w : List Bool) :
    (encNat (decBR93SessionRef.decode w).sessionIdx).length ≤ C.refCap w.length := by
  have h := C.hRef w
  simp only [encBR93SessionRef_apply, encBR93SessionRefFields, length_encProd] at h
  dsimp only [refCap]
  omega

/-- Length bound on `(encNat (ofBits bits)).length`. -/
theorem ofBits_le (n : ℕ) (d : F.Desc) (bits : List Bool) (hb : bits.length ≤ C.expCap n d) :
    (encNat (ofBits bits)).length ≤ C.ofExpCap n d :=
  (C.hOf bits).trans (Nat.mul_le_mul_left C.cN (Nat.pow_le_pow_left (by omega) C.dN))

/-- Length bound on `S.sign sk p` given key and payload caps. -/
theorem sign_le {sk p sig : List Bool} {pkLen payLen : ℕ}
    (hsk : sk.length ≤ pkLen) (hp : p.length ≤ payLen)
    (hsig : sig ∈ (ProbComp.eval (S.sign sk p)).support) :
    sig.length ≤ C.cS * (2 * pkLen + payLen + 4) ^ C.dS := by
  refine (C.hSign (sk, p) sig hsig).trans (Nat.mul_le_mul_left C.cS (Nat.pow_le_pow_left ?_ C.dS))
  enc_len

end BR93LenCaps

/-- Encoding-length increase from appending an initiator slot to `s.alice`. -/
private theorem length_encBR93State_append_alice (s : BR93State) (slot : BR93Slot) :
    (encBR93State { s with alice := s.alice ++ [slot] }).length =
      (encBR93State s).length + 4 * (encBR93Slot slot).length + 2 := by
  have happ := length_encList_append_singleton encBR93Slot s.alice slot
  enc_len [encBR93State_apply]

/-- Encoding-length increase from appending a responder slot to `s.bob`. -/
private theorem length_encBR93State_append_bob (s : BR93State) (slot : BR93Slot) :
    (encBR93State { s with bob := s.bob ++ [slot] }).length =
      (encBR93State s).length + 4 * (encBR93Slot slot).length + 2 := by
  have happ := length_encList_append_singleton encBR93Slot s.bob slot
  enc_len [encBR93State_apply]

/-- Encoding-length increase from `BR93State.finishSlot`. -/
private theorem length_encBR93State_finishSlot (s : BR93State) (idx : ℕ) (slot : BR93Slot)
    (msg2 share2 key : List Bool) (hget : s.alice[idx]? = some slot) :
    (encBR93State (s.finishSlot idx slot msg2 share2 key)).length ≤
      (encBR93State s).length + 8 * msg2.length + 8 * share2.length + 8 * key.length + 32 := by
  have hph := length_encPhase_le .finished
  have hbool : (encBool slot.revealed).length = 1 := by cases slot.revealed <;> rfl
  have hset := length_encList_set_eq encBR93Slot s.alice idx slot
    { slot with msg2 := msg2, share2 := share2, phase := .finished, sessionKey := key } hget
  simp only [encBR93Slot_apply, encBR93SlotFields, length_encProd, encBits_apply, hbool] at hset
  enc_len [BR93State.finishSlot, encBR93State_apply]

/-- Updating `revealed := true` on an existing slot preserves `encBR93State` length. -/
private theorem length_encBR93State_setSlot_revealed (s : BR93State) (role : Role) (idx : ℕ)
    (slot : BR93Slot) (hget : s.getSlot role idx = some slot) :
    (encBR93State (s.setSlot role idx { slot with revealed := true })).length =
      (encBR93State s).length := by
  have hslot : (encBR93Slot { slot with revealed := true }).length = (encBR93Slot slot).length := by
    simp [encBR93Slot_apply, encBool]
  cases role with
  | left =>
    simp only [BR93State.getSlot, BR93State.slots, beq_self_eq_true, ↓reduceIte] at hget
    have hset := length_encList_set_eq encBR93Slot s.alice idx slot
      { slot with revealed := true } hget
    simp only [BR93State.setSlot, beq_self_eq_true, ↓reduceIte]
    enc_len [encBR93State_apply]
  | right =>
    simp only [BR93State.getSlot, BR93State.slots, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hget
    have hset := length_encList_set_eq encBR93Slot s.bob idx slot
      { slot with revealed := true } hget
    simp only [BR93State.setSlot, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    enc_len [encBR93State_apply]

/-- `BR93State.revealStep` preserves `encBR93State` length and all slot fields other than
`revealed`. -/
private theorem revealStep_length_and_mem (s : BR93State) (req : List Bool) :
    (encBR93State (s.revealStep req).2).length = (encBR93State s).length ∧
    (∀ a ∈ (s.revealStep req).2.alice,
      a ∈ s.alice ∨ ∃ old ∈ s.alice, a = { old with revealed := true }) ∧
    (∀ b ∈ (s.revealStep req).2.bob,
      b ∈ s.bob ∨ ∃ old ∈ s.bob, b = { old with revealed := true }) := by
  simp only [BR93State.revealStep]
  set r := decBR93SessionRef.decode req
  cases hget : s.getSlot r.role r.sessionIdx with
  | none => exact ⟨rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | some slot =>
    dsimp only
    split_ifs
    · refine ⟨length_encBR93State_setSlot_revealed s r.role r.sessionIdx slot hget, ?_, ?_⟩
      · intro a ha
        cases hr : r.role with
        | left =>
          simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at hget
          simp only [BR93State.setSlot, hr, beq_self_eq_true, ↓reduceIte] at ha
          exact (List.mem_or_eq_of_mem_set ha).imp id fun h => ⟨slot, List.mem_of_getElem? hget, h⟩
        | right =>
          simp only [BR93State.setSlot, hr, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] at ha
          exact Or.inl ha
      · intro b hb
        cases hr : r.role with
        | left =>
          simp only [BR93State.setSlot, hr, beq_self_eq_true, ↓reduceIte] at hb
          exact Or.inl hb
        | right =>
          simp only [BR93State.getSlot, BR93State.slots, hr,
            show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hget
          simp only [BR93State.setSlot, hr, show (Role.right == .left) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] at hb
          exact (List.mem_or_eq_of_mem_set hb).imp id fun h => ⟨slot, List.mem_of_getElem? hget, h⟩
    · exact ⟨rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

/-- `BR93State.corruptStep` preserves `encBR93State` length and both session tables. -/
private theorem corruptStep_length_and_tables (s : BR93State) (leakSK : Bool)
    (skA skB req : List Bool) :
    (encBR93State (s.corruptStep leakSK skA skB req).2).length = (encBR93State s).length ∧
    (s.corruptStep leakSK skA skB req).2.alice = s.alice ∧
    (s.corruptStep leakSK skA skB req).2.bob = s.bob := by
  simp only [BR93State.corruptStep]
  split_ifs <;> exact ⟨by enc_len [encBR93State_apply], rfl, rfl⟩

/-- `BR93State.testCheck` preserves both session tables and increases `encBR93State` length by at
most `(encNat (decBR93SessionRef.decode req).sessionIdx).length`. -/
private theorem testCheck_length_and_tables (s : BR93State) (req : List Bool) {slot : BR93Slot}
    {s' : BR93State} (htc : s.testCheck req = some (slot, s')) :
    (encBR93State s').length ≤
      (encBR93State s).length + (encNat (decBR93SessionRef.decode req).sessionIdx).length ∧
    s'.alice = s.alice ∧ s'.bob = s.bob := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := BR93State.spec_of_testCheck_eq_some htc
  have h1 := length_encRole s.testRole
  have h2 := length_encRole (decBR93SessionRef.decode req).role
  exact ⟨by enc_len [encBR93State_apply], rfl, rfl⟩

/-- Slot-length invariant maintained across `BR93State` transitions in both `signedDHToEUFCMA` and
`signedDHToDDH`: all stored ephemeral states lie below `expCap`, all initiator shares lie below
`shareCap`, and every initiator slot's decoded `msg1.share` equals `share1`. -/
@[expose] def BR93LenInv (expCap shareCap : ℕ) (s : BR93State) : Prop :=
  (∀ a ∈ s.alice, a.ephState.length ≤ expCap ∧ a.share1.length ≤ shareCap ∧
    (decSignedShareMsg.decode a.msg1).share = a.share1) ∧
  (∀ b ∈ s.bob, b.ephState.length ≤ expCap)

/-- The empty `BR93State` satisfies `BR93LenInv`. -/
theorem br93LenInv_empty (expCap shareCap : ℕ) : BR93LenInv expCap shareCap {} :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Encoding-length bound for an `.init` signature payload. -/
private theorem length_encSignedDHAuthPayload_init_le (pkA pkB shareX : List Bool)
    {pkCap shareCap : ℕ} (hA : pkA.length ≤ pkCap) (hB : pkB.length ≤ pkCap)
    (hX : shareX.length ≤ shareCap) :
    (encSignedDHAuthPayload (.init pkA pkB shareX)).length ≤ 8 * pkCap + 8 * shareCap + 40 := by
  enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
    encSignedDHAuthPayloadPayload]

/-- Encoding-length bound for a `.respond` signature payload. -/
private theorem length_encSignedDHAuthPayload_respond_le (pkA pkB shareX shareY : List Bool)
    {pkCap shareCap wireCap : ℕ} (hA : pkA.length ≤ pkCap) (hB : pkB.length ≤ pkCap)
    (hX : shareX.length ≤ wireCap) (hY : shareY.length ≤ shareCap) :
    (encSignedDHAuthPayload (.respond pkA pkB shareX shareY)).length ≤
      8 * pkCap + 8 * shareCap + 8 * wireCap + 40 := by
  enc_len [encSignedDHAuthPayload_apply, encSignedDHAuthPayload_toSum,
    encSignedDHAuthPayloadPayload]

/-- Appending a freshly signed initiator slot preserves `BR93LenInv` and bounds `encBR93State`
length growth. -/
private theorem br93LenInv_append_alice {expCap shareCap sigCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) {eph shareX sigA : List Bool}
    (heph : eph.length ≤ expCap) (hx : shareX.length ≤ shareCap) (hsig : sigA.length ≤ sigCap) :
    let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
    let s' : BR93State :=
      { s with alice := s.alice ++ [⟨eph, msg1, [], shareX, [], .running, [], false⟩] }
    BR93LenInv expCap shareCap s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + 8 * expCap + 24 * shareCap + 8 * sigCap + 100 := by
  intro msg1 s'
  have hph := length_encPhase_le .running
  have hmsg : msg1.length ≤ 2 * shareCap + sigCap + 1 := by
    enc_len [msg1, encSignedShareMsg_apply, encSignedShareMsgFields]
  have hslot : (encBR93Slot ⟨eph, msg1, [], shareX, [], .running, [], false⟩).length ≤
      2 * expCap + 6 * shareCap + 2 * sigCap + 24 := by
    enc_len [encBR93Slot_apply]
  have happ := length_encBR93State_append_alice s ⟨eph, msg1, [], shareX, [], .running, [], false⟩
  refine ⟨⟨fun a ha => ?_, hinv.2⟩, ?_⟩
  · simp only [s', List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hinv.1 a ha
    · exact ⟨heph, hx, congrArg SignedShareMsg.share (decSignedShareMsg.decode_enc _)⟩
  · dsimp only [s']
    omega

/-- Appending a responder slot preserves `BR93LenInv` and bounds `encBR93State` length growth. -/
private theorem br93LenInv_append_bob {expCap shareCap sigCap wireCap keyCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) {eph req wShare shareY sigB key : List Bool}
    (heph : eph.length ≤ expCap) (hws : wShare.length ≤ wireCap) (hy : shareY.length ≤ shareCap)
    (hsig : sigB.length ≤ sigCap) (hk : key.length ≤ keyCap) :
    let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
    let s' : BR93State :=
      { s with bob := s.bob ++ [⟨eph, req, msg2, wShare, shareY, .finished, key, false⟩] }
    BR93LenInv expCap shareCap s' ∧
      (encBR93State s').length ≤ (encBR93State s).length +
        8 * expCap + 8 * req.length + 24 * shareCap + 8 * sigCap + 8 * wireCap + 8 * keyCap +
          102 := by
  intro msg2 s'
  have hph := length_encPhase_le .finished
  have hmsg : msg2.length ≤ 2 * shareCap + sigCap + 1 := by
    enc_len [msg2, encSignedShareMsg_apply, encSignedShareMsgFields]
  have hslot : (encBR93Slot ⟨eph, req, msg2, wShare, shareY, .finished, key, false⟩).length ≤
      2 * expCap + 2 * req.length + 6 * shareCap + 2 * sigCap + 2 * wireCap + 2 * keyCap + 25 := by
    enc_len [encBR93Slot_apply]
  have happ := length_encBR93State_append_bob s
    ⟨eph, req, msg2, wShare, shareY, .finished, key, false⟩
  refine ⟨⟨hinv.1, fun b hb => ?_⟩, ?_⟩
  · simp only [s', List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hinv.2 b hb
    · exact heph
  · dsimp only [s']
    omega

/-- `BR93State.finishSlot` preserves `BR93LenInv` and bounds `encBR93State` length growth. -/
private theorem br93LenInv_finishSlot {expCap shareCap finCap wireCap keyCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) {idx : ℕ} {slot : BR93Slot}
    (hget : s.alice[idx]? = some slot) {msg2 share2 key : List Bool}
    (hm : msg2.length ≤ finCap) (hs2 : share2.length ≤ wireCap) (hk : key.length ≤ keyCap) :
    BR93LenInv expCap shareCap (s.finishSlot idx slot msg2 share2 key) ∧
      (encBR93State (s.finishSlot idx slot msg2 share2 key)).length ≤
        (encBR93State s).length + 8 * finCap + 8 * wireCap + 8 * keyCap + 32 := by
  have hslot := hinv.1 slot (List.mem_of_getElem? hget)
  have hlen := length_encBR93State_finishSlot s idx slot msg2 share2 key hget
  refine ⟨⟨fun a ha => ?_, hinv.2⟩, by omega⟩
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact hinv.1 a ha
  · exact hslot

/-- `BR93State.revealStep` preserves `BR93LenInv` and exact `encBR93State` length. -/
private theorem br93LenInv_revealStep {expCap shareCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) (req : List Bool) :
    BR93LenInv expCap shareCap (s.revealStep req).2 ∧
      (encBR93State (s.revealStep req).2).length = (encBR93State s).length := by
  obtain ⟨hlen, hA, hB⟩ := revealStep_length_and_mem s req
  refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, hlen⟩
  · rcases hA a ha with ha | ⟨old, hold, rfl⟩
    · exact hinv.1 a ha
    · exact hinv.1 old hold
  · rcases hB b hb with hb | ⟨old, hold, rfl⟩
    · exact hinv.2 b hb
    · exact hinv.2 old hold

/-- `BR93State.corruptStep` preserves `BR93LenInv` and exact `encBR93State` length. -/
private theorem br93LenInv_corruptStep {expCap shareCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) (leakSK : Bool) (skA skB req : List Bool) :
    BR93LenInv expCap shareCap (s.corruptStep leakSK skA skB req).2 ∧
      (encBR93State (s.corruptStep leakSK skA skB req).2).length = (encBR93State s).length := by
  obtain ⟨hlen, hA, hB⟩ := corruptStep_length_and_tables s leakSK skA skB req
  refine ⟨⟨?_, ?_⟩, hlen⟩
  · rw [hA]
    exact hinv.1
  · rw [hB]
    exact hinv.2

/-- `BR93State.testCheck` preserves `BR93LenInv` and bounds `encBR93State` length growth. -/
private theorem br93LenInv_testCheck {expCap shareCap : ℕ} {s : BR93State}
    (hinv : BR93LenInv expCap shareCap s) (req : List Bool) {slot : BR93Slot} {s' : BR93State}
    (htc : s.testCheck req = some (slot, s')) :
    BR93LenInv expCap shareCap s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + (encNat (decBR93SessionRef.decode req).sessionIdx).length := by
  obtain ⟨hlen, hA, hB⟩ := testCheck_length_and_tables s req htc
  refine ⟨⟨?_, ?_⟩, hlen⟩
  · rw [hA]
    exact hinv.1
  · rw [hB]
    exact hinv.2

namespace BR93LenCaps

variable {F : PrimeOrderGroupFamily} {S : WordSignatureScheme} (C : BR93LenCaps F S)

/-- Combined share-length cap allowing an extra context word length (`0` for EUF-CMA,
`uWord.length + vWord.length + wWord.length` for DDH). -/
@[expose] def shareCap (n : ℕ) (d : F.Desc) (extraLen : ℕ) : ℕ :=
  C.smulCap d (C.expCap n d) (C.genCap d) + extraLen

/-- Combined signature-payload cap for `.init` and `.respond` messages. -/
@[expose] def payCap (n : ℕ) (d : F.Desc) (pkLen extraLen wLen : ℕ) : ℕ :=
  8 * pkLen + 8 * C.shareCap n d extraLen + 8 * C.wireCap (C.finCap wLen + wLen) + 40

/-- Combined signature-length cap (with optional `sigExtra` oracle-truncation headroom). -/
@[expose] def sigCap (n : ℕ) (d : F.Desc) (pkLen extraLen sigExtra wLen : ℕ) : ℕ :=
  C.cS * (2 * pkLen + C.payCap n d pkLen extraLen wLen + 4) ^ C.dS + sigExtra

/-- Combined session-key length cap. -/
@[expose] def keyCap (n : ℕ) (d : F.Desc) (extraLen wLen : ℕ) : ℕ :=
  C.smulCap d (C.expCap n d + C.ofExpCap n d)
    (C.wireCap (C.finCap wLen + wLen) + C.shareCap n d extraLen) + extraLen

/-- Per-query `encBR93State` length-growth budget shared by both BR93 reductions. -/
@[expose] def stepGrowth (n : ℕ) (d : F.Desc) (pkLen extraLen sigExtra wLen : ℕ) : ℕ :=
  200 * (C.expCap n d + C.shareCap n d extraLen + C.keyCap n d extraLen wLen +
    C.payCap n d pkLen extraLen wLen + C.sigCap n d pkLen extraLen sigExtra wLen +
    C.wireCap (C.finCap wLen + wLen) + C.finCap wLen + C.refCap wLen + wLen + 40)

/-- `stepGrowth` is polynomially bounded whenever all parameter-length components are. -/
theorem polyBounded_stepGrowth {α : Type*} {base : α → ℕ}
    {nFn : α → ℕ} {dFn : α → F.Desc} {pkFn extraFn sigExtraFn wFn : α → ℕ}
    (hn : PolyBounded base nFn) (hd : PolyBounded base fun x => (F.encDesc (dFn x)).length)
    (hpk : PolyBounded base pkFn) (hex : PolyBounded base extraFn)
    (hse : PolyBounded base sigExtraFn) (hw : PolyBounded base wFn) :
    PolyBounded base fun x =>
      C.stepGrowth (nFn x) (dFn x) (pkFn x) (extraFn x) (sigExtraFn x) (wFn x) := by
  dsimp only [stepGrowth, keyCap, sigCap, payCap, shareCap, wireCap, finCap, refCap, smulCap,
    genCap, ofExpCap, expCap]
  growth_poly [hn, hd, hpk, hex, hse, hw]

/-- `BR93State` Alice-append growth fits inside `C.stepGrowth / 2`. -/
theorem append_alice_step {n pkLen extraLen sigExtra wLen : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) {eph shareX sigA : List Bool}
    (heph : eph.length ≤ C.expCap n d) (hx : shareX.length ≤ C.shareCap n d extraLen)
    (hsig : sigA.length ≤ C.sigCap n d pkLen extraLen sigExtra wLen) :
    let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
    let s' : BR93State :=
      { s with alice := s.alice ++ [⟨eph, msg1, [], shareX, [], .running, [], false⟩] }
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra wLen / 2 := by
  have h := br93LenInv_append_alice hinv heph hx hsig
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [stepGrowth]
  omega

/-- `BR93State` Bob-append growth fits inside `C.stepGrowth / 2`. -/
theorem append_bob_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s)
    {eph req wShare shareY sigB key : List Bool}
    (heph : eph.length ≤ C.expCap n d)
    (hws : wShare.length ≤ C.wireCap (C.finCap req.length + req.length))
    (hy : shareY.length ≤ C.shareCap n d extraLen)
    (hsig : sigB.length ≤ C.sigCap n d pkLen extraLen sigExtra req.length)
    (hk : key.length ≤ C.keyCap n d extraLen req.length) :
    let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
    let s' : BR93State :=
      { s with bob := s.bob ++ [⟨eph, req, msg2, wShare, shareY, .finished, key, false⟩] }
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 := by
  have h := br93LenInv_append_bob (req := req) hinv heph hws hy hsig hk
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [stepGrowth]
  omega

/-- `BR93State.finishSlot` growth fits inside `C.stepGrowth / 2`. -/
theorem finishSlot_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s)
    {idx : ℕ} {slot : BR93Slot} (hget : s.alice[idx]? = some slot)
    {req msg2 share2 key : List Bool}
    (hm : msg2.length ≤ C.finCap req.length)
    (hs2 : share2.length ≤ C.wireCap (C.finCap req.length + req.length))
    (hk : key.length ≤ C.keyCap n d extraLen req.length) :
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) (s.finishSlot idx slot msg2 share2 key) ∧
      (encBR93State (s.finishSlot idx slot msg2 share2 key)).length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 := by
  have h := br93LenInv_finishSlot hinv hget hm hs2 hk
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [stepGrowth]
  omega

/-- `BR93State.testCheck` growth fits inside `C.stepGrowth / 2`. -/
theorem testCheck_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s)
    (req : List Bool) {slot : BR93Slot} {s' : BR93State} (htc : s.testCheck req = some (slot, s')) :
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 := by
  have h := br93LenInv_testCheck hinv req htc
  have hr := C.decRef_le req
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [stepGrowth]
  omega

/-- Signature length bound for `.init` payloads under `C.sigCap`. -/
theorem sign_init_le {n pkLen extraLen sigExtra wLen : ℕ} {d : F.Desc}
    {sk pkA pkB shareX sig : List Bool} (hsk : sk.length ≤ pkLen) (hA : pkA.length ≤ pkLen)
    (hB : pkB.length ≤ pkLen) (hX : shareX.length ≤ C.shareCap n d extraLen)
    (hsig : sig ∈ (ProbComp.eval
      (S.sign sk (encSignedDHAuthPayload (.init pkA pkB shareX)))).support) :
    sig.length ≤ C.sigCap n d pkLen extraLen sigExtra wLen := by
  have hp : (encSignedDHAuthPayload (.init pkA pkB shareX)).length ≤
      C.payCap n d pkLen extraLen wLen := by
    have h1 := length_encSignedDHAuthPayload_init_le pkA pkB shareX hA hB hX
    dsimp only [payCap]
    omega
  exact (C.sign_le hsk hp hsig).trans (Nat.le_add_right _ _)

/-- Signature length bound for `.respond` payloads under `C.sigCap`. -/
theorem sign_respond_le {n pkLen extraLen sigExtra wLen : ℕ} {d : F.Desc}
    {sk pkA pkB wShare shareY sig : List Bool} (hsk : sk.length ≤ pkLen) (hA : pkA.length ≤ pkLen)
    (hB : pkB.length ≤ pkLen) (hW : wShare.length ≤ C.wireCap (C.finCap wLen + wLen))
    (hY : shareY.length ≤ C.shareCap n d extraLen)
    (hsig : sig ∈ (ProbComp.eval
      (S.sign sk (encSignedDHAuthPayload (.respond pkA pkB wShare shareY)))).support) :
    sig.length ≤ C.sigCap n d pkLen extraLen sigExtra wLen :=
  (C.sign_le hsk (length_encSignedDHAuthPayload_respond_le pkA pkB wShare shareY hA hB hW hY)
    hsig).trans (Nat.le_add_right _ _)

/-- Length bound on `F.smul (d, e, F.encode d (F.generator d))` under `C.shareCap`. -/
theorem smul_gen_le {n extraLen : ℕ} {d : F.Desc} {e : ℕ}
    (he : e ∈ (ProbComp.eval (F.sampleExp n d)).support) :
    (F.smul (d, e, F.encode d (F.generator d))).length ≤ C.shareCap n d extraLen :=
  (C.smul_le d e _ (C.hExp (n, d) e he) (C.hGen d)).trans (Nat.le_add_right _ _)

/-- Combined Alice-sampling step bound for `F.sampleExp` + signed initiator share. -/
theorem sample_alice_step {n pkLen extraLen sigExtra wLen : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) {a : ℕ}
    (ha : a ∈ (ProbComp.eval (F.sampleExp n d)).support) {sigA : List Bool}
    (hsig : sigA.length ≤ C.sigCap n d pkLen extraLen sigExtra wLen) :
    let shareX := F.smul (d, a, F.encode d (F.generator d))
    let msg1 := encSignedShareMsg ⟨shareX, sigA⟩
    let s' : BR93State :=
      { s with alice := s.alice ++ [⟨encNat a, msg1, [], shareX, [], .running, [], false⟩] }
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra wLen / 2 := by
  have haL := C.hExp (n, d) a ha
  have hxL : (F.smul (d, a, F.encode d (F.generator d))).length ≤ C.shareCap n d extraLen :=
    (C.smul_le d a _ haL (C.hGen d)).trans (Nat.le_add_right _ _)
  exact C.append_alice_step hinv haL hxL hsig

/-- Combined Bob-sampling step bound for `F.sampleExp` + signed responder share with DH key. -/
theorem sample_bob_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) {b : ℕ}
    (hb : b ∈ (ProbComp.eval (F.sampleExp n d)).support) {eph req sigB : List Bool}
    (heph : eph.length ≤ C.expCap n d)
    (hsig : sigB.length ≤ C.sigCap n d pkLen extraLen sigExtra req.length) :
    let w := decSignedShareMsg.decode req
    let shareY := F.smul (d, b, F.encode d (F.generator d))
    let msg2 := encSignedShareMsg ⟨shareY, sigB⟩
    let key := F.smul (d, b, w.share)
    let s' : BR93State :=
      { s with bob := s.bob ++ [⟨eph, req, msg2, w.share, shareY, .finished, key, false⟩] }
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 := by
  have hbL := C.hExp (n, d) b hb
  have hws := (C.decWire_le req).1.trans (C.wireCap_mono (Nat.le_add_left _ (C.finCap req.length)))
  have hyL : (F.smul (d, b, F.encode d (F.generator d))).length ≤ C.shareCap n d extraLen :=
    (C.smul_le d b _ hbL (C.hGen d)).trans (Nat.le_add_right _ _)
  have hkL : (F.smul (d, b, (decSignedShareMsg.decode req).share)).length ≤
      C.keyCap n d extraLen req.length :=
    (C.smul_le d b _ (hbL.trans (Nat.le_add_right _ _))
      (hws.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
  exact C.append_bob_step hinv heph hws hyL hsig hkL

/-- Combined `finishSlot` step bound when computing `F.smul (d, ofBits slot.ephState, w2.share)`. -/
theorem finishSlot_smul_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) {req : List Bool}
    {slot : BR93Slot} (hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? = some slot) :
    let f := decBR93FinishReq.decode req
    let w2 := decSignedShareMsg.decode f.message
    let s' := s.finishSlot f.sessionIdx slot f.message w2.share
      (F.smul (d, ofBits slot.ephState, w2.share))
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s' ∧
      (encBR93State s').length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 := by
  have hfm := C.decFin_le req
  have hw2s := (C.decWire_le (decBR93FinishReq.decode req).message).1.trans
    (C.wireCap_mono (hfm.trans (Nat.le_add_right _ req.length)))
  have hkL : (F.smul (d, ofBits slot.ephState,
      (decSignedShareMsg.decode (decBR93FinishReq.decode req).message).share)).length ≤
      C.keyCap n d extraLen req.length :=
    (C.smul_le d _ _ ((C.ofBits_le n d _ (hinv.1 _ (List.mem_of_getElem? hget)).1).trans
      (Nat.le_add_left _ _)) (hw2s.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
  exact C.finishSlot_step hinv hget hfm hw2s hkL

/-- `BR93State.revealStep` growth fits inside `C.stepGrowth / 2`. -/
theorem revealStep_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) (req : List Bool) :
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) (s.revealStep req).2 ∧
      (encBR93State (s.revealStep req).2).length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 :=
  let h := br93LenInv_revealStep hinv req
  ⟨h.1, h.2.le.trans (Nat.le_add_right _ _)⟩

/-- `BR93State.corruptStep` growth fits inside `C.stepGrowth / 2`. -/
theorem corruptStep_step {n pkLen extraLen sigExtra : ℕ} {d : F.Desc} {s : BR93State}
    (hinv : BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) s) (req : List Bool) :
    BR93LenInv (C.expCap n d) (C.shareCap n d extraLen) (s.corruptStep false [] [] req).2 ∧
      (encBR93State (s.corruptStep false [] [] req).2).length ≤
        (encBR93State s).length + C.stepGrowth n d pkLen extraLen sigExtra req.length / 2 :=
  let h := br93LenInv_corruptStep hinv false [] [] req
  ⟨h.1, h.2.le.trans (Nat.le_add_right _ _)⟩

/-- Decoded `SignedShareMsg` share length from `req` fits in `wireCap`. -/
theorem decWire_share_le_req (req : List Bool) :
    (decSignedShareMsg.decode req).share.length ≤ C.wireCap (C.finCap req.length + req.length) :=
  (C.decWire_le req).1.trans (C.wireCap_mono (Nat.le_add_left _ (C.finCap req.length)))

/-- Decoded finish-message `SignedShareMsg` share length fits in `wireCap`. -/
theorem decWire_share_le_fin (req : List Bool) :
    (decSignedShareMsg.decode (decBR93FinishReq.decode req).message).share.length ≤
      C.wireCap (C.finCap req.length + req.length) :=
  (C.decWire_le _).1.trans
    (C.wireCap_mono ((C.decFin_le req).trans (Nat.le_add_right _ req.length)))

/-- Length of `encSignedDHAuthPayload (.init pkA pkB sh)` fits in `payCap`. -/
theorem init_payload_le {n pkLen extraLen wLen : ℕ} {d : F.Desc} {pkA pkB sh : List Bool}
    (hpkA : pkA.length ≤ pkLen) (hpkB : pkB.length ≤ pkLen)
    (hsh : sh.length ≤ C.shareCap n d extraLen + C.wireCap (C.finCap wLen + wLen)) :
    (encSignedDHAuthPayload (.init pkA pkB sh)).length ≤ C.payCap n d pkLen extraLen wLen := by
  have h1 := length_encSignedDHAuthPayload_init_le pkA pkB sh hpkA hpkB hsh
  dsimp only [payCap]
  omega

/-- Length of `encSignedDHAuthPayload (.respond pkA pkB sh1 sh2)` fits in `payCap`. -/
theorem respond_payload_le {n pkLen extraLen wLen : ℕ} {d : F.Desc} {pkA pkB sh1 sh2 : List Bool}
    (hpkA : pkA.length ≤ pkLen) (hpkB : pkB.length ≤ pkLen)
    (hsh : sh1.length + sh2.length ≤ C.shareCap n d extraLen + C.wireCap (C.finCap wLen + wLen)) :
    (encSignedDHAuthPayload (.respond pkA pkB sh1 sh2)).length ≤
      C.payCap n d pkLen extraLen wLen := by
  have h1 := length_encSignedDHAuthPayload_respond_le pkA pkB sh1 sh2 hpkA hpkB le_rfl le_rfl
  dsimp only [payCap]
  omega

end BR93LenCaps

/-- Shared polynomial-time and PPT step facts for BR93 simulator handlers (`ddhSimHandler` and
`forgeSimHandler`). -/
theorem br93_step_ppt_facts (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    IsPPTOn (encProd encUnary F.encDesc) encNat (fun p => F.sampleExp p.1 p.2) ∧
      IsPPTOn (encProd encBits encBits) encBits (fun p => S.sign p.1 p.2) ∧
      ComputableInPolyTime F.smul (encProd F.encDesc (encProd encNat encBits)) encBits ∧
      ComputableInPolyTime (fun d : F.Desc => F.encode d (F.generator d)) F.encDesc encBits ∧
      ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => S.verify p.1 p.2.1 p.2.2)
        (encProd encBits (encProd encBits encBits)) encBool ∧
      ComputableInPolyTime
        (fun w : List Bool => encSignedShareMsg (decSignedShareMsg.decode w) == w)
        encBits encBool ∧
      ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
          encAKEPublic F.Desc F.encDesc ⟨p.1, p.2.1, p.2.2⟩)
        (encProd F.encDesc (encProd encBits encBits)) encBits ∧
      ComputableInPolyTime (fun p : BR93State × Role × ℕ => p.1.getSlot p.2.1 p.2.2)
        (encProd encBR93State (encProd encRole encNat)) (encSilentOption encBR93Slot) ∧
      ComputableInPolyTime (fun p : BR93State × Role × ℕ × BR93Slot =>
          p.1.isTestedOrPartner p.2.1 p.2.2.1 p.2.2.2)
        encBR93SlotQuery encBool ∧
      ComputableInPolyTime (fun p : BR93State × ℕ × BR93Slot × List Bool × List Bool × List Bool =>
          p.1.finishSlot p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (encProd encBR93State (encProd encNat
          (encProd encBR93Slot (encProd encBits (encProd encBits encBits))))) encBR93State ∧
      ComputableInPolyTime (fun p : BR93State × List Bool => p.1.revealStep p.2)
        (encProd encBR93State encBits) (encProd encBits encBR93State) ∧
      ComputableInPolyTime (fun p : BR93State × List Bool => p.1.corruptStep false [] [] p.2)
        (encProd encBR93State encBits) (encProd encBits encBR93State) ∧
      ComputableInPolyTime (fun p : BR93State × List Bool => p.1.testCheck p.2)
        (encProd encBR93State encBits) (encSilentOption (encProd encBR93Slot encBR93State)) :=
  ⟨isPPTOn_sampleExp_pair F, S.sign_ppt, F.computableInPolyTime_smul,
    computableInPolyTime_encode_gen F, S.verify_polyTime, computableInPolyTime_checkSignedShareMsg,
    computableInPolyTime_encAKEPublic F, computableInPolyTime_br93_getSlot,
    computableInPolyTime_br93_isTestedOrPartner, computableInPolyTime_br93_finishSlot,
    computableInPolyTime_br93_revealStep, computableInPolyTime_br93_corruptStep,
    computableInPolyTime_br93_testCheck⟩

end Cslib.Crypto.Protocols.AKE
