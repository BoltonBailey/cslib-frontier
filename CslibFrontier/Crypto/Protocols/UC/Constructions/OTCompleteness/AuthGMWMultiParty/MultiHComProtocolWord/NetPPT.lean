/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# State Word Codecs and Oracle-PPT Step Certificates for `multiHComHybridWord`

Defines total `Decoder` codecs for `MultiHComPartyWordState n`, `MultiHComPubWordState n`, and
`MultiHComHybridWordState n`, together with polynomial-time / strict oracle-PPT step certificates
(`computable_multiHComPairCap`, `computable_partyStepInput`, `oppt_netHandleWord`) consumed by
`AuthGMWMultiParty.MultiHComProtocolWord` and `MultiHComProtocolWord.SubPPT` (#1212).

All declarations live in `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord` in this library's
fixed-`n`, static-corruption, pull-based word-port UC model; no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.encMaskKey`, `encMultiHComPartyWordState`,
  `multiHComPartyWordStateDecoder`, `encMultiHComPubWordState`, `multiHComPubWordStateDecoder`,
  `encMultiHComHybridWordState`, `multiHComHybridWordStateDecoder`: framed binary encodings and
  total decoders for the `multiHComHybridWord` states.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.subIface`: finite-channel `WordInterface` for
  `MultiHComSubSpec n` via `hetMultiPartyInterface`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_multiHComPairCap`: polynomial-time
  closure of `multiHComPairCap n cap`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_partyStepInput`: polynomial-time
  certificate for `MultiHComPartyWordState.stepInput`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.oppt_netHandleWord`: uniform strict oracle-PPT
  certificate for `netHandleWord` over `subIface n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

open Turing.MultiTapeTM Cslib.Probability

/-! ### State encodings and total decoders -/

/-- Framed binary encoding of a mask key `(id, challenger, round) : ℕ × Fin n × ℕ`. -/
abbrev encMaskKey (n : ℕ) : (ℕ × Fin n × ℕ) ↪ List Bool :=
  encProd encNat (encProd (encFinEnum (Fin n)) encNat)

/-- Framed binary encoding of `MultiHComPartyWordState n`. -/
enc_structure encMultiHComPartyWordState (n : ℕ) : MultiHComPartyWordState n where
  localBit : (encList (encProd encNat encBool)),
  openReq : (encList (encList encNat)),
  dataCommitted : (encList encNat),
  mask : (encList (encProd (encMaskKey n) encBool)),
  openSent : (encList (encList encNat)),
  comDelivered : (encList (encProd (encFinEnum (Fin n)) encNat)),
  opened : (encList (encProd (encProd (encFinEnum (Fin n)) (encList encNat)) encBool)),
  aborted : (encList (encFinEnum (Fin n)))

/-- Total decoder for `encMultiHComPartyWordState n` (`n ≥ 1`). -/
@[expose] def multiHComPartyWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComPartyWordState n) :=
  let dF := WordPort.finDecoder n
  let dL := Decoder.list Decoder.nat
  let dMK := Decoder.nat.pair (dF.pair Decoder.nat)
  ((Decoder.list (Decoder.nat.pair Decoder.bool)).pair
    ((Decoder.list dL).pair
      (dL.pair
        ((Decoder.list (dMK.pair Decoder.bool)).pair
          ((Decoder.list dL).pair
            ((Decoder.list (dF.pair Decoder.nat)).pair
              ((Decoder.list ((dF.pair dL).pair Decoder.bool)).pair
                (Decoder.list dF)))))))).map
    (fun ⟨lb, orq, dc, msk, os, cd, op, ab⟩ => ⟨lb, orq, dc, msk, os, cd, op, ab⟩)
    (fun p => (p.localBit, p.openReq, p.dataCommitted, p.mask, p.openSent, p.comDelivered,
      p.opened, p.aborted))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `MultiHComPubWordState n`. -/
enc_structure encMultiHComPubWordState (n : ℕ) : MultiHComPubWordState n where
  pubAckMask : (encList (encVerKey n)),
  challenge : (encList (encProd (encCheckKey n) encBool)),
  response : (encList (encProd (encCheckKey n) encBool)),
  pubVer : (encList (encVerKey n))

/-- Total decoder for `encMultiHComPubWordState n` (`n ≥ 1`). -/
@[expose] def multiHComPubWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComPubWordState n) :=
  let dCKB := Decoder.list ((checkKeyDecoder n).pair Decoder.bool)
  let dVK := Decoder.list (verKeyDecoder n)
  (dVK.pair (dCKB.pair (dCKB.pair dVK))).map
    (fun ⟨am, ch, rs, pv⟩ => ⟨am, ch, rs, pv⟩)
    (fun pub => (pub.pubAckMask, pub.challenge, pub.response, pub.pubVer))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `MultiHComHybridWordState n`. -/
enc_structure encMultiHComHybridWordState (n : ℕ) : MultiHComHybridWordState n where
  party : (encFinFn n (encMultiHComPartyWordState n)),
  pub : (encMultiHComPubWordState n)

/-- Total decoder for `encMultiHComHybridWordState n` (`n ≥ 1`). -/
@[expose] def multiHComHybridWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComHybridWordState n) :=
  ((Decoder.finFn n (multiHComPartyWordStateDecoder n)).pair
    (multiHComPubWordStateDecoder n)).map
    (fun ⟨pt, pub⟩ => ⟨pt, pub⟩) (fun st => (st.party, st.pub))
    (fun _ => rfl) (fun _ => rfl)

/-- Finite-channel (`Fin (pairCount n)`) word interface for `MultiHComSubSpec n`. -/
noncomputable abbrev subIface (n : ℕ) [NeZero n] : WordInterface (MultiHComSubSpec n) :=
  hetMultiPartyInterface fun _ : Fin (pairCount n) => WordPort.party hcomIn

/-! ### Polynomial-time state accessors, slot layout, and predicates -/

@[local fun_prop] private theorem computable_hybrid_party_apply {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → MultiHComHybridWordState n} {i : γ → Fin n}
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).party (i a)) encIn (encMultiHComPartyWordState n) :=
  ComputableInPolyTime.finFn_apply' (encMultiHComHybridWordState_party_polyTime n hst) hi

@[local fun_prop] private theorem computable_hybrid_updParty {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → MultiHComHybridWordState n} {i : γ → Fin n}
    {p : γ → MultiHComPartyWordState n}
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p encIn (encMultiHComPartyWordState n)) :
    ComputableInPolyTime (fun a => (st a).updParty (i a) (p a))
      encIn (encMultiHComHybridWordState n) := by
  realize_ppt [MultiHComHybridWordState.updParty]

@[local fun_prop] private theorem computable_fin_mem_finset {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => decide (i a ∈ C a)) encIn encBool :=
  (ComputableInPolyTime.of_finite (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))).comp
    (hC.prod hi)

@[local fun_prop] private theorem computable_fin_notMem_finset {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => decide (i a ∉ C a)) encIn encBool :=
  (ComputableInPolyTime.of_finite (fun x : Finset (Fin n) × Fin n => decide (x.2 ∉ x.1))).comp
    (hC.prod hi)

@[local fun_prop] private theorem computable_hybrid_setAbortAll {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {sender : γ → Fin n}
    {st : γ → MultiHComHybridWordState n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hs : ComputableInPolyTime sender encIn (encFinEnum (Fin n)))
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n)) :
    ComputableInPolyTime (fun a => (st a).setAbortAll (C a) (sender a))
      encIn (encMultiHComHybridWordState n) := by
  have hpt : ComputableInPolyTime
      (fun a => fun i : Fin n =>
        if i ∈ C a then (st a).party i
        else { (st a).party i with aborted := sender a :: ((st a).party i).aborted })
      encIn (encFinFn n (encMultiHComPartyWordState n)) :=
    ComputableInPolyTime.finFn fun i => by
      have hi : ComputableInPolyTime (fun _ : γ => i) encIn (encFinEnum (Fin n)) := .const i
      realize_ppt
  exact encMultiHComHybridWordState_mk_polyTime n hpt
    (encMultiHComHybridWordState_pub_polyTime n hst)

/-- `multiHComPairCap n cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_multiHComPairCap (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (multiHComPairCap n cap) encUnary encNat := by
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => (n * (p.1 + 1) + 1) * p.2)
      (encProd encNat encNat) encNat := by
    realize_ppt
  exact hmul.comp (ComputableInPolyTime.unary_to_binary.prod hcap)

@[local fun_prop] private theorem computable_dataSlot_bin (n : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => multiHComDataSlot n p.1 p.2)
      (encProd encNat encNat) encNat := by
  realize_ppt [multiHComDataSlot]

@[local fun_prop] private theorem computable_dataSlot_unary {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ id : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun a => multiHComDataSlot n (κ a) (id a)) encIn encNat := by
  have hκ' : ComputableInPolyTime κ encIn encNat := ComputableInPolyTime.unary_to_binary.comp hκ
  realize_ppt [multiHComDataSlot]

@[local fun_prop] private theorem computable_map_dataSlot {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ids : γ → List ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hids : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (ids a).map (multiHComDataSlot n (κ a)))
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWith (computable_dataSlot_bin n)
    (ComputableInPolyTime.unary_to_binary.comp hκ) hids

@[local fun_prop] private theorem computable_maskSlot_ck {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime
      (fun a => multiHComMaskSlot (κ a) (ck a).id (ck a).challenger (ck a).round)
      encIn encNat := by
  have hbin : ComputableInPolyTime
      (fun p : ℕ × CheckKey n => multiHComMaskSlot p.1 p.2.id p.2.challenger p.2.round)
      (encProd encNat (encCheckKey n)) encNat := by
    realize_ppt [multiHComMaskSlot]
  exact hbin.comp ((ComputableInPolyTime.unary_to_binary.comp hκ).prod hck)

@[local fun_prop] private theorem computable_checkIds_ck {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ck : γ → CheckKey n} {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n))
    (hch : ComputableInPolyTime ch encIn encBool) :
    ComputableInPolyTime
      (fun a => multiHComCheckIds (κ a) (ck a).id (ck a).challenger (ck a).round (ch a))
      encIn (encList encNat) := by
  realize_ppt [multiHComCheckIds]

@[local fun_prop] private theorem computable_checkKey_valid {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ c : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime (fun a => (ck a).valid (κ a) (c a)) encIn encBool := by
  have hκb : ComputableInPolyTime (fun a => κ a + 1) encIn encNat :=
    (by realize_ppt : ComputableInPolyTime (fun k : ℕ => k + 1) encNat encNat).comp
      (ComputableInPolyTime.unary_to_binary.comp hκ)
  have h1 : ComputableInPolyTime (fun a => decide ((ck a).id < c a)) encIn encBool :=
    ComputableInPolyTime.binary_lt' (encCheckKey_id_polyTime n hck) hc
  have h2 : ComputableInPolyTime (fun a => decide ((ck a).round < κ a + 1)) encIn encBool :=
    ComputableInPolyTime.binary_lt' (encCheckKey_round_polyTime n hck) hκb
  realize_ppt [CheckKey.valid]

@[local fun_prop] private theorem computable_allAckMask {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {pub : γ → MultiHComPubWordState n} {ck : γ → CheckKey n}
    (hpub : ComputableInPolyTime pub encIn (encMultiHComPubWordState n))
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime (fun a => (pub a).allAckMask (ck a)) encIn encBool := by
  refine ComputableInPolyTime.allConst (List.finRange n) fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ => j) encIn (encFinEnum (Fin n)) := .const j
  realize_ppt

@[local fun_prop] private theorem computable_canDeliverCommit {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {pub : γ → MultiHComPubWordState n}
    {sender : γ → Fin n} {id : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hpub : ComputableInPolyTime pub encIn (encMultiHComPubWordState n))
    (hs : ComputableInPolyTime sender encIn (encFinEnum (Fin n)))
    (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun a => (pub a).canDeliverCommit (κ a) (sender a) (id a))
      encIn encBool := by
  have hrange : ComputableInPolyTime (fun a => List.range (κ a + 1)) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary' (by realize_ppt)
  refine ComputableInPolyTime.allConst (List.finRange n) fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ => j) encIn (encFinEnum (Fin n)) := .const j
  have hinner : ComputableInPolyTime (fun a =>
      (List.finRange n).all fun k =>
        if k = sender a then true
        else (List.range (κ a + 1)).all fun t =>
          (pub a).pubAckMask.contains ⟨j, ⟨sender a, id a, k, t⟩⟩ &&
            (pub a).pubVer.contains ⟨j, ⟨sender a, id a, k, t⟩⟩) encIn encBool := by
    refine ComputableInPolyTime.allConst (List.finRange n) fun k _ => ?_
    have hk : ComputableInPolyTime (fun _ : γ => k) encIn (encFinEnum (Fin n)) := .const k
    have hrounds : ComputableInPolyTime (fun a =>
        (List.range (κ a + 1)).all fun t =>
          (pub a).pubAckMask.contains ⟨j, ⟨sender a, id a, k, t⟩⟩ &&
            (pub a).pubVer.contains ⟨j, ⟨sender a, id a, k, t⟩⟩) encIn encBool :=
      ComputableInPolyTime.allWith
        (test := fun z : γ × ℕ =>
          (pub z.1).pubAckMask.contains ⟨j, ⟨sender z.1, id z.1, k, z.2⟩⟩ &&
            (pub z.1).pubVer.contains ⟨j, ⟨sender z.1, id z.1, k, z.2⟩⟩)
        (by realize_ppt) .id' hrange
    realize_ppt
  realize_ppt

@[local fun_prop] private theorem computable_extractPairOpened {γ : Type}
    {encIn : γ ↪ List Bool} {ids : γ → List ℕ} {res : γ → Option HComOutput}
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComOutput)) :
    ComputableInPolyTime (fun a => extractPairOpened (ids a) (res a))
      encIn (encSilentOption encBool) := by
  have helim := encHComOutput_elim_polyTime
    (encP := encList encNat) (encE := encSilentOption encBool)
    (g0 := fun _ : List ℕ × ℕ => (none : Option Bool))
    (g1 := fun p : List ℕ × (List ℕ × Bool) => if p.2.1 = p.1 then some p.2.2 else none)
    (g2 := fun _ : List ℕ × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  let g : γ → HComOutput → Option Bool := fun a o =>
    encHComOutput_elim o (fun _ => none)
      (fun y => if y.1 = ids a then some y.2 else none) (fun _ => none)
  have hbody : ComputableInPolyTime (fun p : γ × HComOutput => g p.1 p.2)
      (encProd encIn encHComOutput) (encSilentOption encBool) :=
    helim.comp ((hids.comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput hres (.const none) hbody).of_enc_eq fun a => by
    cases res a with
    | none => rfl
    | some o => cases o <;> rfl

@[local fun_prop] private theorem computable_hcomEqCommit {γ : Type} {encIn : γ ↪ List Bool}
    {res : γ → Option HComOutput} {slot : γ → ℕ}
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComOutput))
    (hslot : ComputableInPolyTime slot encIn encNat) :
    ComputableInPolyTime (fun a => decide (res a = some (.committed (slot a)))) encIn encBool := by
  have htarget : ComputableInPolyTime (fun a => (some (.committed (slot a)) : Option HComOutput))
      encIn (encSilentOption encHComOutput) := by realize_ppt
  exact (ComputableInPolyTime.beq hres htarget).of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp))

@[local fun_prop] private theorem computable_hcomEqOpen {γ : Type} {encIn : γ ↪ List Bool}
    {res : γ → Option HComOutput} {ids : γ → List ℕ} {z : γ → Bool}
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComOutput))
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encBool) :
    ComputableInPolyTime (fun a => decide (res a = some (.openedLin (ids a) (z a))))
      encIn encBool := by
  have htarget : ComputableInPolyTime
      (fun a => (some (.openedLin (ids a) (z a)) : Option HComOutput))
      encIn (encSilentOption encHComOutput) := by realize_ppt
  exact (ComputableInPolyTime.beq hres htarget).of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp))

private structure PartyStepCtx (n : ℕ) : Type where
  capVal : ℕ
  party : Fin n
  state : MultiHComPartyWordState n

private enc_structure encPartyStepCtx (n : ℕ) : PartyStepCtx n where
  capVal : encNat,
  party : (encFinEnum (Fin n)),
  state : (encMultiHComPartyWordState n)

/-- `MultiHComPartyWordState.stepInput` is computable in polynomial time over
`multiHComPartyPort n` for every fixed `n ≥ 1`. -/
theorem computable_partyStepInput (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (ℕ × MultiHComPartyWordState n) × (Fin n × MultiHComInput n) =>
        p.1.2.stepInput p.1.1 p.2.1 p.2.2)
      (encProd (encProd encNat (encMultiHComPartyWordState n)) (multiHComPartyPort n).query)
      (encProd (multiHComPartyPort n).reply (encMultiHComPartyWordState n)) := by
  have helim : ComputableInPolyTime
      (fun p : PartyStepCtx n × MultiHComInput n =>
        p.1.state.stepInput p.1.capVal p.1.party p.2)
      (encProd (encPartyStepCtx n) (encMultiHComInput n))
      (encProd (encSilentOption (encMultiHComOutput n)) (encMultiHComPartyWordState n)) := by
    refine encMultiHComInput_elim_polyTime
      (f := fun (t : PartyStepCtx n) x => t.state.stepInput t.capVal t.party x) ?_ ?_ ?_ ?_
    all_goals realize_ppt [MultiHComPartyWordState.stepInput]
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × MultiHComPartyWordState n) × (Fin n × MultiHComInput n) =>
        ((⟨p.1.1, p.2.1, p.1.2⟩ : PartyStepCtx n), p.2.2))
      (encProd (encProd encNat (encMultiHComPartyWordState n))
        (encProd (encFinEnum (Fin n)) (encMultiHComInput n)))
      (encProd (encPartyStepCtx n) (encMultiHComInput n)) := by
    realize_ppt
  exact helim.comp hprep

/-! ### Lowered oracle-PPT combinators over `subIface n` -/

private theorem oppt_pure {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ} {f : α → β}
    (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (pure (f a)) :=
  hf.isOraclePPTOn.congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_pure]

private theorem oppt_cond {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ} {c : α → Bool}
    {yes no : α → ProbOracleComp (MultiHComSubSpec n) β}
    (hc : ComputableInPolyTime c ea encBool)
    (hy : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (yes a))
    (hn : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (no a)) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (if c a then yes a else no a) :=
  (IsOraclePPTOn.cond hc hy hn).congr fun _ _ _ _ => by split_ifs <;> rfl

private theorem oppt_sample_unifBool {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {k : α → Bool → ProbOracleComp (MultiHComSubSpec n) γ}
    (hk : IsOraclePPTOn (encProd ea encBool) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (ProbOracleComp.sample unifBool >>= k a) := by
  have hs : IsPPTOn ea encBool (fun _ => unifBool) :=
    (isPPTOn_uniform_bool ea).congr fun _ => by simp [eval_unifBool]
  exact (hs.isOraclePPTOn.bind_with hk).congr fun _ _ _ _ => by
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]

private theorem oppt_qPairSub_fixed {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {i j : Fin n} (hne : i ≠ j) {lim : α → ℕ} {qx : α → HComInput}
    {k : α → Option HComOutput → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qPairSub i j hne (qx a) >>= k a) := by
  let dec := (WordPort.party (n := n) hcomIn).replyDecoder
  have hreq : ComputableInPolyTime
      (fun a => (subIface n).request ⟨findPair i j hne, i, qx a⟩) ea encBits :=
    ((ComputableInPolyTime.const (encIn := ea) (encOut := encFinEnum (Fin n)) i).prod
      hqx).encoding_comp
  have hprep : ComputableInPolyTime (fun p : α × List Bool => (p.1, dec.decode p.2))
      (encProd ea encBits) (encProd ea (encSilentOption encHComOutput)) := by
    have _ := dec.computableInPolyTime
    realize_ppt
  refine ((subIface n).isOraclePPTOn_lowerWith_queryBind
    (q := fun a => ⟨findPair i j hne, i, qx a⟩)
    (k := fun a w => k a (dec.decode w))
    (.const (findPair i j hne)) hreq hlim (hk.preprocess hprep)).congr fun a _ h s => ?_
  refine congrArg
    (fun p => ProbOracleComp.runWith h (ProbOracleComp.lowerWith (subIface n) (lim a) p) s) ?_
  exact congrArg (ProbOracleComp.query _ >>= ·)
    (funext fun r => congrArg (k a) (dec.decode_enc r))

private theorem oppt_ite {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ}
    {P : α → Prop} [∀ a, Decidable (P a)]
    {yes no : α → ProbOracleComp (MultiHComSubSpec n) β}
    (hc : ComputableInPolyTime (fun a => decide (P a)) ea encBool)
    (hy : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (yes a))
    (hn : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (no a)) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (if P a then yes a else no a) :=
  (oppt_cond hc hy hn).congr fun _ _ _ _ => by simp only [decide_eq_true_eq]

private theorem oppt_optBool {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ}
    {o : α → Option Bool}
    {hs : α → Bool → ProbOracleComp (MultiHComSubSpec n) β}
    {hn : α → ProbOracleComp (MultiHComSubSpec n) β}
    (ho : ComputableInPolyTime o ea (encSilentOption encBool))
    (hys : IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (hs a ((o a).getD false)))
    (hyn : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (hn a)) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (match o a with | some b => hs a b | none => hn a) :=
  (oppt_cond (c := fun a => (o a).isSome) (by realize_ppt) hys hyn).congr fun a _ _ _ => by
    cases o a <;> rfl

private theorem oppt_optBool2 {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ}
    {o₁ o₂ : α → Option Bool}
    {hs : α → Bool → Bool → ProbOracleComp (MultiHComSubSpec n) β}
    {hn : α → ProbOracleComp (MultiHComSubSpec n) β}
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption encBool))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption encBool))
    (hys : IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (hs a ((o₁ a).getD false) ((o₂ a).getD false)))
    (hyn : IsOraclePPTOn ea eb fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (hn a)) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (match o₁ a, o₂ a with | some b₁, some b₂ => hs a b₁ b₂ | _, _ => hn a) :=
  (oppt_cond (c := fun a => (o₁ a).isSome && (o₂ a).isSome) (by realize_ppt) hys hyn).congr
    fun a _ _ _ => by cases o₁ a <;> cases o₂ a <;> rfl

private def qPairSubOr {n : ℕ} (i j : Fin n) (x : HComInput) :
    ProbOracleComp (MultiHComSubSpec n) (Option HComOutput) :=
  if hne : i ≠ j then qPairSub i j hne x else pure none

private theorem qPairSub_eq_or {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : HComInput) :
    qPairSub i j hne x = qPairSubOr i j x := by
  simp only [qPairSubOr, dite_eq_left hne]

private theorem dite_const_eq_ite {c : Prop} [Decidable c] {α : Type} (t e : α) :
    (if _ : c then t else e) = if c then t else e := by
  split_ifs <;> rfl

private theorem oppt_qPairSubOr {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qi qj : α → Fin n} {qx : α → HComInput}
    {k : α → Option HComOutput → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qPairSubOr (qi a) (qj a) (qx a) >>= k a) := by
  refine IsOraclePPTOn.finite_cases (hqi.prod hqj)
    (branch := fun ij a => ProbOracleComp.lowerWith (subIface n) (lim a)
      (qPairSubOr ij.1 ij.2 (qx a) >>= k a)) ?_
  rintro ⟨i, j⟩
  by_cases hne : i ≠ j
  · simpa only [qPairSubOr, dite_eq_left hne] using oppt_qPairSub_fixed hne hlim hqx hk
  · refine (hk.preprocess (ComputableInPolyTime.id'.prod (.const none))).congr fun _ _ _ _ => ?_
    simp only [qPairSubOr, dite_eq_right hne, pure_bind]

private theorem oppt_foldlM_peers {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    (sender : Fin n) (xs : List (Fin n)) {lim : α → ℕ} {qx : α → HComInput}
    {k : α → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (xs.foldlM (fun _ j =>
          if h : j ≠ sender then do
            let _ ← qPairSub sender j h.symm (qx a)
            pure ()
          else pure ()) () >>= fun _ => k a) := by
  induction xs with
  | nil =>
    exact hk.congr fun _ _ _ _ => by simp only [List.foldlM_nil, pure_bind]
  | cons j rest ih =>
    by_cases h : j ≠ sender
    · refine (oppt_qPairSub_fixed h.symm
        (k := fun a _ => rest.foldlM (fun _ j =>
          if h' : j ≠ sender then do
            let _ ← qPairSub sender j h'.symm (qx a)
            pure ()
          else pure ()) () >>= fun _ => k a)
        hlim hqx
        (ih.preprocess (.fst ea (encSilentOption encHComOutput)))).congr fun _ _ _ _ => ?_
      simp only [List.foldlM_cons, dite_eq_left h, bind_assoc, pure_bind]
    · exact ih.congr fun _ _ _ _ => by
        simp only [List.foldlM_cons, dite_eq_right h, pure_bind]

private theorem oppt_qAllPeers_then {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qs : α → Fin n} {qx : α → HComInput}
    {k : α → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqs : ComputableInPolyTime qs ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qAllPeers (qs a) (qx a) >>= fun _ => k a) :=
  IsOraclePPTOn.finite_cases hqs
    (branch := fun sender a => ProbOracleComp.lowerWith (subIface n) (lim a)
      (qAllPeers sender (qx a) >>= fun _ => k a))
    fun sender => oppt_foldlM_peers sender (List.finRange n) hlim hqx hk

/-! ### Structured network-call context and per-branch oracle-PPT proofs -/

private structure NetQArgs (n : ℕ) : Type where
  p1 : Fin n
  p2 : Fin n
  slot : ℕ
  ck : CheckKey n
  vk : VerKey n
  bit : Bool
  ids : List ℕ

private enc_structure encNetQArgs (n : ℕ) : NetQArgs n where
  p1 : (encFinEnum (Fin n)),
  p2 : (encFinEnum (Fin n)),
  slot : encNat,
  ck : (encCheckKey n),
  vk : (encVerKey n),
  bit : encBool,
  ids : (encList encNat)

private structure NetCtx (n : ℕ) : Type where
  param : PPTParam n
  capVal : ℕ
  state : MultiHComHybridWordState n
  args : NetQArgs n

noncomputable section

private enc_structure encNetCtx (n : ℕ) : NetCtx n where
  param : (encPPTParam n),
  capVal : encNat,
  state : (encMultiHComHybridWordState n),
  args : (encNetQArgs n)

private abbrev encNetOut (n : ℕ) :
    (MultiHComNetR × MultiHComHybridWordState n) ↪ List Bool :=
  encProd encMultiHComNetR (encMultiHComHybridWordState n)

private theorem oppt_ack {n : ℕ} [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (pure (MultiHComNetR.ack, x.state)) :=
  oppt_pure (by realize_ppt)

private theorem oppt_netCommitData (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netCommitData x.param.secParam x.capVal x.param.corrupted x.args.p1 x.args.slot
          x.state) := by
  dsimp only [netCommitData]
  exact oppt_cond (by realize_ppt)
    (oppt_optBool (by realize_ppt)
      (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (oppt_pure (by realize_ppt)))
      oppt_ack)
    oppt_ack

private theorem oppt_netCommitMask (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netCommitMask x.param.secParam x.capVal x.param.corrupted x.args.ck x.state) := by
  dsimp only [netCommitMask]
  exact oppt_cond (by realize_ppt)
    (oppt_sample_unifBool (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_pure (by realize_ppt))))
    oppt_ack

private theorem oppt_netAckMask (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netAckMask x.param.secParam x.capVal x.param.corrupted x.args.vk x.state) := by
  simp only [netAckMask, qPairSub_eq_or, dite_const_eq_ite]
  exact oppt_ite (by realize_ppt)
    (oppt_cond (by realize_ppt)
      (oppt_ite (by realize_ppt) (oppt_pure (by realize_ppt))
        (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (oppt_cond (by realize_ppt) (oppt_pure (by realize_ppt))
              (oppt_pure (by realize_ppt))))))
      oppt_ack)
    oppt_ack

private theorem oppt_netSampleChallenge (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSampleChallenge x.param.secParam x.capVal x.param.corrupted
          x.args.ck x.args.bit x.state) := by
  dsimp only [netSampleChallenge]
  exact oppt_cond (by realize_ppt)
    (oppt_ite (by realize_ppt) (oppt_pure (by realize_ppt))
      (oppt_sample_unifBool (oppt_pure (by realize_ppt))))
    (oppt_pure (by realize_ppt))

private theorem oppt_netRespondCheck (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netRespondCheck x.param.secParam x.capVal x.param.corrupted
          x.args.ck x.args.bit x.state) := by
  dsimp only [netRespondCheck]
  exact oppt_cond (by realize_ppt)
    (oppt_optBool (by realize_ppt)
      (oppt_ite (by realize_ppt) (oppt_pure (by realize_ppt))
        (oppt_cond (by realize_ppt)
          (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (oppt_pure (by realize_ppt)))
          (oppt_pure (by realize_ppt))))
      (oppt_pure (by realize_ppt)))
    (oppt_pure (by realize_ppt))

private theorem oppt_netVerifyCheck (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netVerifyCheck x.param.secParam x.capVal x.param.corrupted x.args.vk x.state) := by
  simp only [netVerifyCheck, qPairSub_eq_or, dite_const_eq_ite]
  exact oppt_ite (by realize_ppt)
    (oppt_cond (by realize_ppt)
      (oppt_optBool2 (by realize_ppt) (by realize_ppt)
        (oppt_ite (by realize_ppt) (oppt_pure (by realize_ppt))
          (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (oppt_ite (by realize_ppt) (oppt_pure (by realize_ppt))
              (oppt_pure (by realize_ppt)))))
        oppt_ack)
      oppt_ack)
    oppt_ack

private theorem oppt_netDeliverCommit (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netDeliverCommit x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.p2 x.args.slot x.state) := by
  dsimp only [netDeliverCommit]
  exact oppt_cond (by realize_ppt) (oppt_pure (by realize_ppt)) oppt_ack

private theorem oppt_netExecOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netExecOpen x.param.secParam x.param.corrupted x.args.p1 x.args.ids x.state) := by
  dsimp only [netExecOpen]
  exact oppt_cond (by realize_ppt)
    (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_pure (by realize_ppt)))
    oppt_ack

private theorem oppt_netDeliverOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netDeliverOpen x.param.secParam x.param.corrupted
          x.args.p1 x.args.p2 x.args.ids x.state) := by
  simp only [netDeliverOpen, qPairSub_eq_or, dite_const_eq_ite]
  exact oppt_ite (by realize_ppt)
    (oppt_cond (by realize_ppt)
      (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (oppt_optBool (by realize_ppt) (oppt_pure (by realize_ppt))
          (oppt_pure (by realize_ppt))))
      oppt_ack)
    oppt_ack

/-! ### Tag/argument decoding and `oppt_netHandleWord` -/

private def defaultCK (n : ℕ) [NeZero n] : CheckKey n := ⟨0, 0, 0, 0⟩
private def defaultVK (n : ℕ) [NeZero n] : VerKey n := ⟨0, defaultCK n⟩

private def netQUnpack (n : ℕ) [NeZero n] : MultiHComNetQ n → Fin 10 × NetQArgs n
  | .commitData s id => (0, ⟨s, 0, id, defaultCK n, defaultVK n, false, []⟩)
  | .commitMask ck => (1, ⟨0, 0, 0, ck, defaultVK n, false, []⟩)
  | .ackMask vk => (2, ⟨0, 0, 0, defaultCK n, vk, false, []⟩)
  | .sampleChallenge ck b => (3, ⟨0, 0, 0, ck, defaultVK n, b, []⟩)
  | .respondCheck ck b => (4, ⟨0, 0, 0, ck, defaultVK n, b, []⟩)
  | .verifyCheck vk => (5, ⟨0, 0, 0, defaultCK n, vk, false, []⟩)
  | .deliverCommit r s id => (6, ⟨r, s, id, defaultCK n, defaultVK n, false, []⟩)
  | .execOpen s ids => (7, ⟨s, 0, 0, defaultCK n, defaultVK n, false, ids⟩)
  | .deliverOpen r s ids => (8, ⟨r, s, 0, defaultCK n, defaultVK n, false, ids⟩)
  | .abort s => (9, ⟨s, 0, 0, defaultCK n, defaultVK n, false, []⟩)

private def netQUnpackPayload (n : ℕ) [NeZero n] :
    (Fin n × ℕ) ⊕ (CheckKey n ⊕ (VerKey n ⊕ ((CheckKey n × Bool) ⊕ ((CheckKey n × Bool) ⊕
      (VerKey n ⊕ ((Fin n × Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
        ((Fin n × Fin n × List ℕ) ⊕ Fin n)))))))) → Fin 10 × NetQArgs n :=
  let ck0 := defaultCK n
  let vk0 := defaultVK n
  Sum.elim (fun p => (0, ⟨p.1, 0, p.2, ck0, vk0, false, []⟩)) <|
  Sum.elim (fun ck => (1, ⟨0, 0, 0, ck, vk0, false, []⟩)) <|
  Sum.elim (fun vk => (2, ⟨0, 0, 0, ck0, vk, false, []⟩)) <|
  Sum.elim (fun p => (3, ⟨0, 0, 0, p.1, vk0, p.2, []⟩)) <|
  Sum.elim (fun p => (4, ⟨0, 0, 0, p.1, vk0, p.2, []⟩)) <|
  Sum.elim (fun vk => (5, ⟨0, 0, 0, ck0, vk, false, []⟩)) <|
  Sum.elim (fun p => (6, ⟨p.1, p.2.1, p.2.2, ck0, vk0, false, []⟩)) <|
  Sum.elim (fun p => (7, ⟨p.1, 0, 0, ck0, vk0, false, p.2⟩)) <|
  Sum.elim (fun p => (8, ⟨p.1, p.2.1, 0, ck0, vk0, false, p.2.2⟩))
    (fun s => (9, ⟨s, 0, 0, ck0, vk0, false, []⟩))

private theorem computable_netQUnpack (n : ℕ) [NeZero n] :
    ComputableInPolyTime (netQUnpack n) (encMultiHComNetQ n)
      (encProd (encFinEnum (Fin 10)) (encNetQArgs n)) := by
  have hpay : ComputableInPolyTime (netQUnpackPayload n) (encMultiHComNetQPayload n)
      (encProd (encFinEnum (Fin 10)) (encNetQArgs n)) := by
    dsimp only [netQUnpackPayload]
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hto : ComputableInPolyTime (multiHComNetQEquiv n) (encMultiHComNetQ n)
      (encMultiHComNetQPayload n) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun q => by cases q <;> rfl

private def netBranch (n : ℕ) (tag : Fin 10) (x : NetCtx n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  match tag with
  | 0 => netCommitData x.param.secParam x.capVal x.param.corrupted x.args.p1 x.args.slot x.state
  | 1 => netCommitMask x.param.secParam x.capVal x.param.corrupted x.args.ck x.state
  | 2 => netAckMask x.param.secParam x.capVal x.param.corrupted x.args.vk x.state
  | 3 => netSampleChallenge x.param.secParam x.capVal x.param.corrupted
      x.args.ck x.args.bit x.state
  | 4 => netRespondCheck x.param.secParam x.capVal x.param.corrupted x.args.ck x.args.bit x.state
  | 5 => netVerifyCheck x.param.secParam x.capVal x.param.corrupted x.args.vk x.state
  | 6 => netDeliverCommit x.param.secParam x.capVal x.param.corrupted
      x.args.p1 x.args.p2 x.args.slot x.state
  | 7 => netExecOpen x.param.secParam x.param.corrupted x.args.p1 x.args.ids x.state
  | 8 => netDeliverOpen x.param.secParam x.param.corrupted x.args.p1 x.args.p2 x.args.ids x.state
  | 9 => pure (.ack, x.state.setAbortAll x.param.corrupted x.args.p1)

/-- `netHandleWord` is uniform strict oracle PPT over `subIface n` for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem oppt_netHandleWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n))
        (multiHComNetPort n).query)
      (encProd (multiHComNetPort n).reply (encMultiHComHybridWordState n))
      fun x : (PPTParam n × MultiHComHybridWordState n) × MultiHComNetQ n =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface n) p.replyBound
          (netHandleWord p.secParam (cap p.secParam) p.corrupted x.2 st) := by
  have hdisp : IsOraclePPTOn (encProd (encFinEnum (Fin 10)) (encNetCtx n)) (encNetOut n)
      fun z : Fin 10 × NetCtx n =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n z.1 z.2) := by
    refine IsOraclePPTOn.finite_cases (.fst _ _)
      (branch := fun tag z =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n tag z.2))
      fun tag => ?_
    have htag : IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
        ProbOracleComp.lowerWith (subIface n) x.param.replyBound (netBranch n tag x) := by
      fin_cases tag
      · exact oppt_netCommitData n
      · exact oppt_netCommitMask n
      · exact oppt_netAckMask n
      · exact oppt_netSampleChallenge n
      · exact oppt_netRespondCheck n
      · exact oppt_netVerifyCheck n
      · exact oppt_netDeliverCommit n
      · exact oppt_netExecOpen n
      · exact oppt_netDeliverOpen n
      · exact oppt_pure (by realize_ppt)
    exact htag.preprocess (.snd _ _)
  have hunp := computable_netQUnpack n
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam n × MultiHComHybridWordState n) × MultiHComNetQ n =>
        ((netQUnpack n x.2).1,
          (⟨x.1.1, cap x.1.1.secParam, x.1.2, (netQUnpack n x.2).2⟩ : NetCtx n)))
      (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n)) (encMultiHComNetQ n))
      (encProd (encFinEnum (Fin 10)) (encNetCtx n)) := by
    realize_ppt
  refine (hdisp.preprocess hprep).congr fun ⟨⟨p, st⟩, q⟩ _ _ _ => ?_
  cases q <;> rfl

end

end Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

end
