/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificates for Multi-Session Diffie–Hellman Key Exchange

This module establishes uniform strict-PPT (`PPTCertificate`, `Machine.IsPPTFamily`,
`Machine.IsReplyBounded`, `MultiDDHDistinguisher.IsPPT`, `DDHDistinguisher.IsPPT`) certificates
for the multi-session UC Diffie–Hellman simulator `dhMultiSim` and reduction distinguishers
`dhMultiMultiDDHDistinguisherProg` / `dhMultiDistinguisherOfQueryBounded` in the
static-corruption, pull-based, uniform strict-PPT word model (#11047, #8377, #6043, #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhMultiAdversaryAdmissible`: structural admissibility condition
  (`SteadyAdversaryAdmissible`) on a multi-session real-world adversary `A`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_dhMultiSim`: `(dhMultiSim F SID).IsPPT` over
  `dhMultiIdealNetPort` and `dhMultiRealNetPort`.
* `Cslib.Crypto.Protocols.UC.dhMultiAdversaryAdmissible_dummy`: `dummyAdversary` is
  unconditionally admissible.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_dhMultiSim`: `compSim (dhMultiSim F SID) A` is strict
  PPT for every admissible `A`.
* `Cslib.Crypto.Protocols.UC.isPPT_dhMultiMultiDDHDistinguisher_prog`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiDistinguisher_of_queryBounded`: strict-PPT certificates
  for the Multi-DDH and single-DDH reduction distinguishers.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.PrimeOrderGroupFamily
open Turing.MultiTapeTM

section SimCert

private def optMultiQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (ob : Option KeBackdoor) :
    FunctionOracleComp Unit Unit :=
  match ob with
  | none => pure ()
  | some b =>
    (fun _ => ()) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (dhMultiIdealNetPort F descDecoder sidDecoder).query (.inr (.inr ⟨sid, b⟩))))

private theorem optMultiQueryBackdoor_some (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (b : KeBackdoor) :
    optMultiQueryBackdoor F descDecoder sidDecoder limit sid (some b) =
      ((fun _ => ()) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dhMultiIdealNetPort F descDecoder sidDecoder).query (.inr (.inr ⟨sid, b⟩))))) :=
  rfl

private theorem lowerWith_dhMultiCallBackdoors_toList (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (o : Option KeBackdoor) :
    ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        limit (dhMultiCallBackdoors F sid o.toList) =
      optMultiQueryBackdoor F descDecoder sidDecoder limit sid o := by
  cases o with
  | none => rfl
  | some b =>
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$>
        queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
          (.inr (.inr ⟨sid, b⟩))) >>= fun _ => pure ()) = _
    rw [bind_pure]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, queryNet,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
      optMultiQueryBackdoor_some, Functor.map_map]

private theorem lowerWith_dhMultiCallBackdoors_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) :
    ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        limit (dhMultiCallBackdoors F sid (dhFlushBackdoor F C d e auth)) =
      (do
        let slots := dhFlushSlots F C d e auth
        optMultiQueryBackdoor F descDecoder sidDecoder limit sid slots.1
        optMultiQueryBackdoor F descDecoder sidDecoder limit sid slots.2) := by
  rw [dhFlushBackdoor_eq_slots F C d e auth]
  simp only [dhMultiCallBackdoors, List.foldlM_append, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind]
  exact congrArg₂ (· >>= ·)
    (lowerWith_dhMultiCallBackdoors_toList F descDecoder sidDecoder limit sid _)
    (funext fun _ => lowerWith_dhMultiCallBackdoors_toList F descDecoder sidDecoder limit sid _)

private theorem isOraclePPTOn_optMultiQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Γ : Type} {encIn : Γ ↪ List Bool}
    {limit : Γ → ℕ} {sid : Γ → SID} {ob : Γ → Option KeBackdoor}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hsid : ComputableInPolyTime sid encIn encSID)
    (hob : ComputableInPolyTime ob encIn (encSilentOption (keBackdoorPort F descDecoder).query)) :
    IsOraclePPTOn encIn encUnit (fun x =>
      optMultiQueryBackdoor F descDecoder sidDecoder (limit x) (sid x) (ob x)) := by
  have hmkQ : ComputableInPolyTime (fun p : Γ × KeBackdoor =>
      (dhMultiIdealNetPort F descDecoder sidDecoder).query (.inr (.inr ⟨sid p.1, p.2⟩)))
      (encProd encIn (keBackdoorPort F descDecoder).query) encBits :=
    (by realize_ppt : ComputableInPolyTime (fun p : Γ × KeBackdoor =>
        (Sum.inr (Sum.inr (sid p.1, p.2)) : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕
          Unit ⊕ SID × KeBackdoor))
      (encProd encIn (keBackdoorPort F descDecoder).query)
      (encSum (keGroupMultiPartyPort F descDecoder sidDecoder).query
        (encSum encUnit
          (encProd encSID (keBackdoorPort F descDecoder).query)))).encoding_comp.of_enc_eq
      fun _ => by simp [dhMultiIdealNetPort, WordPort.sum, keMultiBackdoorPort_query]
  realize_ppt [optMultiQueryBackdoor]

private theorem lowerWith_sum_elim {ι α β γ : Type} {E : ι → Type} (I : WordInterface E)
    (lim : ℕ) (f : α → ProbOracleComp E γ) (g : β → ProbOracleComp E γ) (x : α ⊕ β) :
    ProbOracleComp.lowerWith I lim (Sum.elim f g x) =
      Sum.elim (fun a => ProbOracleComp.lowerWith I lim (f a))
        (fun b => ProbOracleComp.lowerWith I lim (g b)) x :=
  congrFun (Sum.comp_elim (ProbOracleComp.lowerWith I lim) f g) x

private theorem sum_elim_apply {α β γ δ : Type} (f : α → γ → δ) (g : β → γ → δ)
    (x : α ⊕ β) (y : γ) :
    Sum.elim f g x y = Sum.elim (fun a => f a y) (fun b => g b y) x :=
  congrFun (Sum.comp_elim (fun (h : γ → δ) => h y) f g) x

private def dhSimActiveCond (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (s : KeGroupStatus F) : Bool :=
  decide (C ≠ ∅) || s.req0 || s.req1

private theorem dhSimActiveCond_eq_true (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (s : KeGroupStatus F) :
    (C ≠ ∅ ∨ s.req0 = true ∨ s.req1 = true) ↔ dhSimActiveCond F C s = true := by
  cases h0 : s.req0 <;> cases h1 : s.req1 <;> by_cases hC : C = ∅ <;>
    simp [dhSimActiveCond, hC, h0, h1]

private theorem dhMultiRealNetPort_query_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiRawNetPort F descDecoder sidDecoder).query =
      encSum encUnit (duplexMultiNetPort sidDecoder).query :=
  DFunLike.ext _ _ (dhMultiRawNetPort_query F descDecoder sidDecoder)

private theorem dhMultiRealNetPort_reply_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiRawNetPort F descDecoder sidDecoder).reply =
      encSum (encSilentOption F.encDesc) (duplexMultiNetPort sidDecoder).reply :=
  DFunLike.ext _ _ (dhMultiRawNetPort_reply F descDecoder sidDecoder)

private theorem keGroupMultiPartyPort_reply_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (keGroupMultiPartyPort F descDecoder sidDecoder).reply =
      encSilentOption (encSum F.encDesc encBits) :=
  DFunLike.ext _ _ fun _ => by simp only [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]

private theorem computable_dhMultiRealNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime (dhMultiRealNetPort F descDecoder sidDecoder).reply
      (encSum (encSilentOption (encSum F.encDesc encBits))
        (encSum (encSilentOption F.encDesc) duplexNetPort.reply))
      encBits := by
  have h :
      (dhMultiRealNetPort F descDecoder sidDecoder).reply =
        encSum (encSilentOption (encSum F.encDesc encBits))
          (encSum (encSilentOption F.encDesc) duplexNetPort.reply) := by
    rw [show (dhMultiRealNetPort F descDecoder sidDecoder).reply =
        encSum (keGroupMultiPartyPort F descDecoder sidDecoder).reply
          (dhMultiRawNetPort F descDecoder sidDecoder).reply from rfl,
      keGroupMultiPartyPort_reply_eq, dhMultiRealNetPort_reply_eq,
      show (duplexMultiNetPort sidDecoder).reply = duplexNetPort.reply from
        DFunLike.ext _ _ (duplexMultiNetPort_reply sidDecoder)]
  rw [← h]
  exact ComputableInPolyTime.id'.encoding_comp

private theorem computable_assocGet_sid {SID V : Type} [DecidableEq SID]
    (encSID : SID ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : List (SID × V) × SID => assocGet p.1 p.2)
      (encProd (encAssocList encSID encV) encSID) (encSilentOption encV) :=
  computable_assocGet (by fun_prop) (by fun_prop)

private theorem computable_assocSet_sid {SID V : Type} [DecidableEq SID]
    (encSID : SID ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : List (SID × V) × SID × V => assocSet p.1 p.2.1 p.2.2)
      (encProd (encAssocList encSID encV) (encProd encSID encV))
      (encAssocList encSID encV) :=
  computable_assocSet (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computable_dhSyncAuth_multi (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState =>
        dhSyncAuth F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encFinite (Finset (Fin 2)))
        (encProd (keMultiBackdoorPort F descDecoder sidDecoder).reply
          (encProd encDhExps encDuplexState)))
      encDuplexState := by
  have h := computable_dhSyncAuth F descDecoder
  rw [keBackdoorPort_reply] at h
  rw [show encKeGroupStatus F = (keMultiBackdoorPort F descDecoder sidDecoder).reply from
    (DFunLike.ext _ _ (keMultiBackdoorPort_reply F descDecoder sidDecoder)).symm] at h
  exact h

private theorem isOraclePPTOn_dhMultiIdeal_queryParams (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let netI := dhMultiIdealNetPort F descDecoder sidDecoder
    IsOraclePPTOn (Operation := Unit) (encPPTParam 2) netI.reply fun p =>
      ProbOracleComp.lowerWith (WordInterface.net netI) p.replyBound
        (queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F) (.inr (.inl ()))) :=
  (dhMultiIdealNetPort F descDecoder sidDecoder).isOraclePPTOn_netCall
    (.const (Sum.inr (Sum.inl ()) : KeMultiGroupNetQ SID)) (by realize_ppt)

private theorem isOraclePPTOn_dhMultiIdeal_queryStatus (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let netI := dhMultiIdealNetPort F descDecoder sidDecoder
    IsOraclePPTOn (Operation := Unit) (encProd (encPPTParam 2) encSID) netI.reply fun p =>
      ProbOracleComp.lowerWith (WordInterface.net netI) p.1.replyBound
        (queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
          (.inr (.inr ⟨p.2, KeBackdoor.status⟩))) :=
  (dhMultiIdealNetPort F descDecoder sidDecoder).isOraclePPTOn_netCall
    ((by realize_ppt : ComputableInPolyTime
        (fun p : PPTParam 2 × SID => (Sum.inr (Sum.inr (p.2, KeBackdoor.status)) :
          (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ Unit ⊕ SID × KeBackdoor))
        (encProd (encPPTParam 2) encSID)
        (encSum (keGroupMultiPartyPort F descDecoder sidDecoder).query
          (encSum encUnit (encProd encSID (keBackdoorPort F descDecoder).query)))).of_enc_eq
      fun _ => by simp [dhMultiIdealNetPort, WordPort.sum, keMultiBackdoorPort_query])
    (by realize_ppt)

private theorem computable_dhSimActiveCond_multi (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (fun a : PPTParam 2 × KeGroupStatus F => dhSimActiveCond F a.1.corrupted a.2)
      (encProd (encPPTParam 2) (keMultiBackdoorPort F descDecoder sidDecoder).reply) encBool := by
  rw [DFunLike.ext _ _ (keMultiBackdoorPort_reply F descDecoder sidDecoder)]
  realize_ppt [dhSimActiveCond]

private theorem dhMultiSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net
        (dhMultiRealNetPort F descDecoder sidDecoder)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dhMultiSim F SID)
        (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        (WordInterface.net (dhMultiRealNetPort F descDecoder sidDecoder))
        (fun _ _ => dhMultiSimWordCodec sidDecoder) x.1 x.2.1 x.2.2) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  have := isPPTOn_dhResolveExps F
  have := computable_dhSyncAuth_multi F descDecoder sidDecoder
  have := computable_duplexRouted
  have := computable_dhFlushSlots F descDecoder
  have := isOraclePPTOn_optMultiQueryBackdoor F descDecoder sidDecoder
    (Γ := ℕ × SID × Option KeBackdoor)
    (encIn := encProd encUnary (encProd encSID
      (encSilentOption (keBackdoorPort F descDecoder).query)))
    (limit := fun p => p.1) (sid := fun p => p.2.1) (ob := fun p => p.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have := computable_assocGet_sid encSID encDhSimState
  have := computable_assocSet_sid encSID encDhSimState
  have := computable_routedNetSID sidDecoder
  have := computable_routedNetToSingle sidDecoder
  have : ComputableInPolyTime (dhMultiSimWordCodec sidDecoder).decode
      encBits (encAssocList encSID encDhSimState) := by
    rw [dhMultiSimWordCodec_decode]; exact (dhMultiSimStateDecoder sidDecoder).computableInPolyTime
  have := isOraclePPTOn_dhMultiIdeal_queryParams F descDecoder sidDecoder
  have := isOraclePPTOn_dhMultiIdeal_queryStatus F descDecoder sidDecoder
  have : ComputableInPolyTime KeGroupStatus.desc
      (keMultiBackdoorPort F descDecoder sidDecoder).reply F.encDesc := by
    rw [DFunLike.ext _ _ (keMultiBackdoorPort_reply F descDecoder sidDecoder)]
    exact encKeGroupStatus_desc_polyTime F .id'
  have := computable_dhSimActiveCond_multi F descDecoder sidDecoder
  have : ComputableInPolyTime (fun w => netR.queryDecoder.decode w) encBits
      (encSum (keGroupMultiPartyPort F descDecoder sidDecoder).query
        (encSum encUnit (duplexMultiNetPort sidDecoder).query)) := by
    rw [← dhMultiRealNetPort_query_eq F descDecoder sidDecoder]
    exact netR.queryDecoder.computableInPolyTime
  let netRMid := encSum (encSilentOption (encSum F.encDesc encBits))
    (encSum (encSilentOption F.encDesc) duplexNetPort.reply)
  refine (IsOraclePPTOn.congr (program := fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
    (fun result : DhMultiRealR F × List (SID × DhSimState) =>
      (netR.reply result.1, encDhMultiSimState encSID result.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net netI) x.1.replyBound
        (((dhMultiSim F SID x.1.secParam x.1.corrupted).handle
          (netR.queryDecoder.decode x.2.1.2)).run
          ((dhMultiSimWordCodec sidDecoder).decode x.2.2))) ?_
    (fun _ _ _ _ => by
      simp only [wordHandle, WordInterface.net, dhMultiSimWordCodec_enc]
      rfl))
  refine IsOraclePPTOn.map ?_
    (((computable_dhMultiRealNetPort_reply F descDecoder sidDecoder).comp
      (ComputableInPolyTime.fst netRMid (encAssocList encSID encDhSimState))).prod
      ((ComputableInPolyTime.snd netRMid (encAssocList encSID encDhSimState)).encoding_comp))
  dsimp only [dhMultiSim, StateT.run, netSpec, netI]
  sum_match_to_elim
  simp only [sum_elim_apply, lowerWith_sum_elim, ProbOracleComp.lowerWith_pure,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_sample,
    lowerWith_dhMultiCallBackdoors_eq, dhSimActiveCond_eq_true]
  realize_ppt

end SimCert

section SimBoundsAndComp

private noncomputable def dhMultiSimDelta0 (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) : ℕ :=
  6 * B.orderCap p.replyBound + 4 + 2 * p.secParam + 6 * (B.shareCap p.replyBound + 1)

private def dhMultiSimSess0Len (p : PPTParam 2) : ℕ :=
  2 * p.secParam + 17

private noncomputable def dhMultiSimK (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) : ℕ :=
  B.descCap p.replyBound + B.shareCap p.replyBound + 2 * dhMultiSimSess0Len p +
    2 * dhMultiSimDelta0 F descDecoder B p + 30

private theorem computable_dhMultiSimK (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) :
    ComputableInPolyTime (dhMultiSimK F descDecoder B) (encPPTParam 2) encUnary := by
  have _ : ComputableInPolyTime (fun p : PPTParam 2 => B.descCap p.replyBound)
      (encPPTParam 2) encUnary := by realize_ppt [DhSimBounds.descCap]
  have _ : ComputableInPolyTime (fun p : PPTParam 2 => B.orderCap p.replyBound)
      (encPPTParam 2) encUnary := by realize_ppt [DhSimBounds.orderCap]
  have _ : ComputableInPolyTime (fun p : PPTParam 2 => B.shareCap p.replyBound)
      (encPPTParam 2) encUnary := by realize_ppt [DhSimBounds.shareCap]
  realize_ppt [dhMultiSimK, dhMultiSimSess0Len, dhMultiSimDelta0]

private theorem length_encDhSimState_init_le (p : PPTParam 2) :
    (encDhSimState ({ auth := { secParam := p.secParam } } : DhSimState)).length ≤
      dhMultiSimSess0Len p := by
  have hslot : (encAuthSlot ({} : AuthSlot)).length = 2 := rfl
  have hnat := length_encNat_le_self p.secParam
  enc_len [encDhSimState_apply, encDhSimStateFields, encDuplexState_apply, encDuplexStateFields,
    hslot, dhMultiSimSess0Len]

private theorem slotLen_assocGet_le {SID : Type} [DecidableEq SID] (encSID : SID ↪ List Bool)
    (tbl : List (SID × DhSimState)) (sid : SID) (κ : ℕ) :
    let sess := (assocGet tbl sid).getD { auth := { secParam := κ } }
    max (encSilentOption encBits sess.auth.slot0.msg).length
        (encSilentOption encBits sess.auth.slot1.msg).length ≤
      (encDhMultiSimState encSID tbl).length + 1 := by
  cases hg : assocGet tbl sid with
  | none => simp
  | some v =>
    have hvmem : (sid, v) ∈ tbl := by
      obtain ⟨⟨k, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact (by simpa using List.find?_some hf : k = sid) ▸ List.mem_of_find?_eq_some hf
    have hmemEnc : (encDhSimState v).length ≤ (encDhMultiSimState encSID tbl).length :=
      (by simp : (encDhSimState v).length ≤ (encProd encSID encDhSimState (sid, v)).length).trans
        (length_le_encList_of_mem (encProd encSID encDhSimState) hvmem)
    have := encDuplexState_slot0_length_le v.auth
    have := encDuplexState_slot1_length_le v.auth
    have := encDhSimState_auth_length_le v
    have := encAuthSlot_msg_length_le v.auth.slot0
    have := encAuthSlot_msg_length_le v.auth.slot1
    simp only [Option.getD_some]
    omega

private theorem dhMultiSim_falseBranch_step_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (ha : match routedNetToSingle a with | .inl (_, .send w) => w.length ≤ mw | _ => True)
    (sess0 : DhSimState) :
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
      { sess0.auth with secParam := p.secParam }
    DhSimRel B p mw sess0 { sess0 with auth := step.2 } ∧
      ((duplexMultiNetPort sidDecoder).reply step.1).length ≤
        max (encSilentOption encBits sess0.auth.slot0.msg).length
          (encSilentOption encBits sess0.auth.slot1.msg).length + 2 := by
  dsimp only
  obtain ⟨hsp, hmsg, hrep⟩ := duplexRouted_step_bounds p.corrupted mw (routedNetToSingle a)
    (fun k w h => by simpa [h] using ha) { sess0.auth with secParam := p.secParam }
  have hdget (j : Fin 2) :
      ({ sess0.auth with secParam := p.secParam } : DuplexState).get j = sess0.auth.get j := by
    fin_cases j <;> rfl
  refine ⟨⟨.inl rfl, .inr hsp, fun i => ?_⟩, ?_⟩
  · rcases hmsg i with heq | ⟨m, heq, hm⟩
    · exact .inl (heq.trans (congrArg AuthSlot.msg (hdget i)))
    · exact .inr ⟨m, heq, hm.trans (le_max_right _ _)⟩
  · rw [duplexMultiNetPort_reply]
    exact hrep.trans (Nat.le_succ _)

private theorem mem_support_dhCallBackdoors_nil (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (qs : List KeBackdoor) :
    () ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F qs)) := by
  induction qs with
  | nil =>
    simp [dhCallBackdoors, queryNetAll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  | cons q qs ih =>
    simp only [dhCallBackdoors, queryNetAll, List.map_cons, List.foldlM_cons,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨(), ?_, ih⟩
    simp only [queryNet, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, WordInterface.net]
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨.inl none, ?_, rfl⟩
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨[], ?_, rfl⟩
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨[], by simp, List.take_nil⟩

private theorem dhMultiSim_trueBranch_step_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (ha : match routedNetToSingle a with | .inl (_, .send w) => w.length ≤ mw | _ => True)
    (sess0 : DhSimState) (w : List Bool) (st : KeGroupStatus F)
    (hdec : (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode
      (List.take p.replyBound w) = .inr st)
    (e : DhExps) (he : e ∈ (dhResolveExps F p.secParam st.desc sess0.exps).eval.support) :
    let auth₁ := dhSyncAuth F p.corrupted st e { sess0.auth with secParam := p.secParam }
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
    DhSimRel B p mw sess0 { exps := some e, auth := step.2 } ∧
      ((duplexMultiNetPort sidDecoder).reply step.1).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (encSilentOption encBits sess0.auth.slot0.msg).length
            (encSilentOption encBits sess0.auth.slot1.msg).length + 4 := by
  have hsup : ((.inr (.inr (DuplexState.routed (fun _ _ => true) p.corrupted
      (routedNetToSingle a) (dhSyncAuth F p.corrupted st e
        { sess0.auth with secParam := p.secParam })).1) : DhRealR F),
      { exps := some e, auth := (DuplexState.routed (fun _ _ => true) p.corrupted
        (routedNetToSingle a) (dhSyncAuth F p.corrupted st e
          { sess0.auth with secParam := p.secParam })).2 }) ∈
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
        (((dhSim F p.secParam p.corrupted).handle (.inr (.inr (routedNetToSingle a)))).run
          sess0)) := by
    have hdec1 : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w) =
        .inr st := by
      rwa [← dhMultiIdealNetPort_replyDecoder_decode F descDecoder sidDecoder]
    simp only [dhSim, StateT.run, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net]
    refine OracleComp.mem_supportWith_bind_iff.2 ⟨.inr st,
      OracleComp.mem_supportWith_map_iff.2 ⟨List.take p.replyBound w,
        OracleComp.mem_supportWith_map_iff.2 ⟨w, by simp, rfl⟩, hdec1⟩, ?_⟩
    simp only [ProbOracleComp.simulate_bind]
    refine OracleComp.mem_supportWith_bind_iff.2
      ⟨e, by simpa [ProbOracleComp.support_sample] using he,
        OracleComp.mem_supportWith_bind_iff.2
          ⟨(), mem_support_dhCallBackdoors_nil F descDecoder p.replyBound _,
            by simp [ProbOracleComp.simulate_pure]⟩⟩
  have ha1 : match (.inr (.inr (routedNetToSingle a)) : DhRealQ) with
      | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw | _ => True := by
    rcases hsingle : routedNetToSingle a with ⟨_, _ | _⟩ | _ <;> simp_all
  have hb := dhSim_step_bounds B p mw (.inr (.inr (routedNetToSingle a))) ha1 sess0 _ hsup
  refine ⟨hb.1, le_trans ?_ hb.2⟩
  rw [duplexMultiNetPort_reply]
  enc_len [WordPort.sum, dhRealNetPort, dhRawNetPort_reply]

private theorem length_encDesc_le_dhMultiIdealNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (st : KeGroupStatus F) :
    (F.encDesc st.desc).length ≤
      ((dhMultiIdealNetPort F descDecoder sidDecoder).reply (.inr st)).length := by
  rw [dhMultiIdealNetPort_reply_inr F descDecoder sidDecoder st]
  exact length_encDesc_le_dhIdealNetPort_reply F descDecoder st

private theorem mem_supportWith_lowerWith_queryNet_bind {Q R α : Type} (P : WordPort Q R)
    (b : ℕ) (q : Q) (k : R → ProbOracleComp (netSpec Q R) α) {y : α}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net P) b
      (queryNet q >>= k))) :
    ∃ w : List Bool, y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net P) b
      (k (P.replyDecoder.decode (List.take b w)))) := by
  supp_cases hy [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net]
    with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, hy'⟩
  exact ⟨w, hy'⟩

private theorem mem_supportWith_lowerWith_queryNet_bind_pure {Q R α : Type} (P : WordPort Q R)
    (b : ℕ) (q : Q) (k : R → α) {y : α}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net P) b
      (queryNet q >>= fun r => pure (k r)))) :
    ∃ w : List Bool, y = k (P.replyDecoder.decode (List.take b w)) := by
  obtain ⟨w, hw⟩ := mem_supportWith_lowerWith_queryNet_bind P b q (fun r => pure (k r)) hy
  exact ⟨w, OracleComp.eq_of_mem_supportWith_pure hw⟩

private theorem dhMultiSim_step_param_bound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ Unit) (tbl : List (SID × DhSimState))
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (((dhMultiSim F SID p.secParam p.corrupted).handle
        (q.elim Sum.inl (fun _ => .inr (.inl ())))).run tbl))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        dhMultiSimK F descDecoder B p ∧ y.2 = tbl := by
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  rcases q with pQ | ⟨⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨by enc_len [WordPort.sum, keGroupMultiPartyPort, WordPort.party, dhMultiSimK], rfl⟩
  · dsimp only [Sum.elim_inr, dhMultiSim, StateT.run] at hy
    obtain ⟨w, hy'⟩ := mem_supportWith_lowerWith_queryNet_bind netI p.replyBound (.inr (.inl ()))
      _ hy
    cases hdec : netI.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      supp_cases hy' [hdec, ProbOracleComp.lowerWith_pure]
      exact ⟨by enc_len [WordPort.sum, dhMultiRawNetPort_reply, dhMultiSimK], rfl⟩
    | inr st =>
      supp_cases hy' [hdec, ProbOracleComp.lowerWith_pure]
      have hdl : (F.encDesc st.desc).length ≤ B.descCap p.replyBound := by
        refine (length_encDesc_le_dhMultiIdealNetPort_reply F descDecoder sidDecoder st).trans ?_
        have heq : (dhMultiIdealNetPort F descDecoder sidDecoder).reply (.inr st) =
            (dhIdealNetPort F descDecoder).reply
              ((dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w)) := by
          rw [dhMultiIdealNetPort_reply_inr,
            ← dhMultiIdealNetPort_replyDecoder_decode F descDecoder sidDecoder, hdec]
        rw [heq]
        exact (B.hd _).trans (Nat.mul_le_mul_left B.cd
          (Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) B.kd))
      exact ⟨by enc_len [WordPort.sum, dhMultiRawNetPort_reply, dhMultiSimK], rfl⟩

private theorem dhMultiSim_step_duplex_join (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (tbl : List (SID × DhSimState)) (w : List Bool) (st : KeGroupStatus F)
    (hdec : (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode
      (List.take p.replyBound w) = .inr st)
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (let sid := routedNetSID a
       let sess := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
       if p.corrupted ≠ ∅ ∨ st.req0 ∨ st.req1 then do
         let e ← ProbOracleComp.sample (dhResolveExps F p.secParam st.desc sess.exps)
         let auth₁ := dhSyncAuth F p.corrupted st e { sess.auth with secParam := p.secParam }
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
         dhMultiCallBackdoors F sid (dhFlushBackdoor F p.corrupted st.desc e step.2)
         pure (.inr (.inr step.1), assocSet tbl sid { exps := some e, auth := step.2 })
       else
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
           { sess.auth with secParam := p.secParam }
         pure (.inr (.inr step.1), assocSet tbl sid { sess with auth := step.2 })))) :
    let sid := routedNetSID a
    let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
    let sess0 := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
    ∃ stepRel : DhMultiRealR F × DhSimState,
      y = (stepRel.1, assocSet tbl sid stepRel.2) ∧
      DhSimRel B p mw sess0 stepRel.2 ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply stepRel.1).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          (B.descCap p.replyBound + B.shareCap p.replyBound + 7) := by
  let sid := routedNetSID a
  let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
  let sess0 := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
  have hslot0 := slotLen_assocGet_le encSID tbl sid p.secParam
  have ha : match routedNetToSingle a with
      | .inl (_, .send msg) => msg.length ≤ mw | _ => True := by
    rcases h : routedNetToSingle a with ⟨j, _ | m⟩ | _ <;> simp [mw, h]
  dsimp only at hy'
  split_ifs at hy' with hcond
  · supp_cases hy' [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.support_sample]
      with ⟨e, he', -, -, rfl⟩
    obtain ⟨hrel, hrep⟩ := dhMultiSim_trueBranch_step_bounds F descDecoder sidDecoder B p mw
      a ha sess0 w st hdec e he'
    refine ⟨(_, _), rfl, hrel, ?_⟩
    dsimp only [sess0, sid] at hslot0 hrep ⊢
    enc_len [WordPort.sum, dhMultiRawNetPort_reply, dhMultiSimWordCodec_enc] at hrep hslot0 ⊢
  · supp_cases hy' [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    obtain ⟨hrel, hrep⟩ := dhMultiSim_falseBranch_step_bounds F descDecoder sidDecoder B p mw
      a ha sess0
    refine ⟨(_, _), rfl, hrel, ?_⟩
    dsimp only [sess0, sid] at hslot0 hrep ⊢
    enc_len [WordPort.sum, dhMultiRawNetPort_reply, dhMultiSimWordCodec_enc] at hrep hslot0 ⊢

private theorem dhMultiSim_step_linear_bound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (q : DhMultiRealQ SID) (tbl : List (SID × DhSimState))
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (((dhMultiSim F SID p.secParam p.corrupted).handle q).run tbl))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query q).length + 1) ∧
      ((dhMultiSimWordCodec sidDecoder).enc y.2).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query q).length + 1) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  have hKle : dhMultiSimK F descDecoder B p ≤
      dhMultiSimK F descDecoder B p * ((netR.query q).length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases q with pQ | ⟨⟨⟩ | a⟩
  case inl =>
    obtain ⟨h1, h2⟩ := dhMultiSim_step_param_bound F descDecoder sidDecoder B p (.inl pQ) tbl y hy
    exact ⟨h1.trans (hKle.trans (Nat.le_add_left _ _)), h2 ▸ Nat.le_add_right _ _⟩
  case inr.inl =>
    obtain ⟨h1, h2⟩ := dhMultiSim_step_param_bound F descDecoder sidDecoder B p (.inr ()) tbl y hy
    exact ⟨h1.trans (hKle.trans (Nat.le_add_left _ _)), h2 ▸ Nat.le_add_right _ _⟩
  case inr.inr =>
    dsimp only [dhMultiSim, StateT.run] at hy
    obtain ⟨w, hy'⟩ := mem_supportWith_lowerWith_queryNet_bind netI p.replyBound
      (.inr (.inr ⟨routedNetSID a, KeBackdoor.status⟩)) _ hy
    cases hdec : netI.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      supp_cases hy' [hdec, ProbOracleComp.lowerWith_pure]
      have hrep : (netR.reply (.inr (.inr (.inl none)))).length ≤
          dhMultiSimK F descDecoder B p := by
        enc_len [netR, WordPort.sum, dhMultiRawNetPort_reply, duplexMultiPartyPort_reply,
          duplexPartyPort_reply, dhMultiSimK]
      exact ⟨hrep.trans (hKle.trans (Nat.le_add_left _ _)), Nat.le_add_right _ _⟩
    | inr st =>
      rw [hdec] at hy'
      let sid := routedNetSID a
      let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
      let v₀ : DhSimState := { auth := { secParam := p.secParam } }
      obtain ⟨hsidQ, hmwQ⟩ := length_routed_send_and_sid_le F descDecoder sidDecoder a
      have hmwQ' : mw ≤ (netR.query (.inr (.inr a))).length := hmwQ
      obtain ⟨⟨rOut, sess'⟩, hyeq, hrel, hrep⟩ :=
        dhMultiSim_step_duplex_join F descDecoder sidDecoder B p a tbl w st hdec y hy'
      have hv0 := length_encDhSimState_init_le p
      have hrelLen : (encDhSimState sess').length ≤
          (encDhSimState ((assocGet tbl sid).getD v₀)).length +
            (dhMultiSimDelta0 F descDecoder B p + 6 * mw) :=
        (length_encDhSimState_of_rel hrel).trans
          (Nat.add_le_add_left (by
            unfold dhMultiSimDelta0
            omega) _)
      have htbl' := length_encList_assocSet_le encSID encDhSimState tbl sid v₀ sess'
        (dhMultiSimDelta0 F descDecoder B p + 6 * mw)
        (fun hnone => by simpa [hnone] using hrelLen)
        (fun v hsome => by simpa [hsome] using hrelLen)
      have hmul : 16 * (netR.query (.inr (.inr a))).length ≤
          dhMultiSimK F descDecoder B p * (netR.query (.inr (.inr a))).length :=
        Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (Nat.le_add_left 30 _))
      have hmuladd := Nat.mul_add_one (dhMultiSimK F descDecoder B p)
        (netR.query (.inr (.inr a))).length
      rw [hyeq]
      refine ⟨hrep.trans (by
        dsimp only [netR, mw] at hrep hmul hmuladd hmwQ' ⊢
        unfold dhMultiSimK at *
        omega), ?_⟩
      simp only [dhMultiSimWordCodec_enc, encDhMultiSimState]
      dsimp only [encAssocList, netR, sid, v₀] at htbl' hsidQ hmwQ' hv0 hmul hmuladd ⊢
      unfold dhMultiSimK at *
      omega

private noncomputable def dhMultiSimGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (req : List Bool) : ℕ :=
  dhMultiSimK F descDecoder B p *
    (((dhMultiRealNetPort F descDecoder sidDecoder).query
      ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req)).length + 1)

private theorem polyBounded_dhMultiSimGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => dhMultiSimGrowth F descDecoder sidDecoder B pair.1 pair.2) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let e := encProd (encPPTParam 2) encBits
  have hK := (computable_dhMultiSimK F descDecoder B).comp
    (ComputableInPolyTime.fst (encPPTParam 2) encBits)
  have hq : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => netR.query (netR.queryDecoder.decode x.2)) e encBits :=
    netR.queryDecoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  have hfull : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => dhMultiSimGrowth F descDecoder sidDecoder B x.1 x.2)
      e encUnary := by
    unfold dhMultiSimGrowth; fun_prop
  simpa only [encUnary_apply, List.length_replicate] using hfull.polyBounded_length

private noncomputable def dhMultiSimCertificate (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    PPTCertificate (dhMultiSim F SID)
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
      (WordInterface.net (dhMultiRealNetPort F descDecoder sidDecoder)) where
  codec _ _ := dhMultiSimWordCodec sidDecoder
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    ((dhMultiSimWordCodec sidDecoder).enc [])).isPPTOn.congr fun p => by
    rw [dhMultiSimWordCodec_enc]
    simp only [dhMultiSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl
  handle := dhMultiSim_handle_isOraclePPTOn F descDecoder sidDecoder
  normalize := (dhMultiSimWordCodec_normalize sidDecoder).comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth := dhMultiSimGrowth F descDecoder sidDecoder (mkDhSimBounds F descDecoder)
  growth_poly := polyBounded_dhMultiSimGrowth F descDecoder sidDecoder
    (mkDhSimBounds F descDecoder)
  preserve p req s res hres := by
    obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    exact (dhMultiSim_step_linear_bound F descDecoder sidDecoder
      (mkDhSimBounds F descDecoder) p _ s y
      ((dhMultiSimWordCodec sidDecoder).decode_enc s ▸ hy0)).2

/-- `dhMultiSim F SID` is uniform strict PPT over `dhMultiIdealNetPort` and `dhMultiRealNetPort`
(#11047, #8377, #5293). -/
theorem isPPT_dhMultiSim (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiSim F SID).IsPPT
      (dhMultiIdealNetPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) :=
  ⟨dhMultiSimCertificate F descDecoder sidDecoder⟩

/-! ### Composed multi-session simulator strict-PPT certificate under steady admissibility -/

/-- Structural admissibility predicate (`SteadyAdversaryAdmissible`) for a multi-session
real-world Diffie–Hellman adversary `A` relative to `dhMultiRealNetPort` and `control`
(#11047, #8377, #5293). -/
abbrev DhMultiAdversaryAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) : Prop :=
  SteadyAdversaryAdmissible (dhMultiRealNetPort F descDecoder sidDecoder) control A

/-- The dummy adversary satisfies `DhMultiAdversaryAdmissible` unconditionally. -/
theorem dhMultiAdversaryAdmissible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    DhMultiAdversaryAdmissible F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) :=
  steadyAdversaryAdmissible_dummy 2 (dhMultiRealNetPort F descDecoder sidDecoder)

/-- Every adversary `A` satisfying `DhMultiAdversaryAdmissible` yields a uniform strict-PPT
composed simulator `compSim (dhMultiSim F SID) A` over `dhMultiIdealNetPort` and `control`
(#11047, #8377, #5293). -/
theorem isPPT_compSim_dhMultiSim (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : DhMultiAdversaryAdmissible F descDecoder sidDecoder control A) :
    (compSim (dhMultiSim F SID) A).IsPPT
      (dhMultiIdealNetPort F descDecoder sidDecoder) control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  let B := mkDhSimBounds F descDecoder
  let d := dhMultiSimCertificate F descDecoder sidDecoder
  refine a.isPPT_comp_of_steady d hsteady budget hbudget (fun p req s => hsends p req.2 s)
    (dhMultiSimK F descDecoder B) (computable_dhMultiSimK F descDecoder B) ?_
  intro p q s y hy
  exact dhMultiSim_step_linear_bound F descDecoder sidDecoder B p q s y hy

end SimBoundsAndComp

section ReductionCert

private enc_structure encDhTriple : DhTriple where
  share0 : encBits, share1 : encBits, key : encBits

private def dhTripleDecoder : Decoder encDhTriple :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun p => { share0 := p.1, share1 := p.2.1, key := p.2.2 })
    (fun t => (t.share0, t.share1, t.key)) (fun _ => rfl) (fun _ => rfl)

private enc_structure encDhMultiTriples (F : DecodablePrimeOrderGroupFamily) :
    DhMultiTriples F where
  desc : F.encDesc, triples : (encList encDhTriple) using ((encList encDhTriple).injective)

private def dhMultiTriplesDecoder (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Decoder (encDhMultiTriples F) :=
  (Decoder.pair descDecoder (Decoder.list dhTripleDecoder)).map
    (fun p => { desc := p.1, triples := p.2 })
    (fun tr => (tr.desc, tr.triples)) (fun _ => rfl) (fun _ => rfl)

private def dhMultiTriplesPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort Unit (DhMultiTriples F) :=
  WordPort.ofDecoder Decoder.unit (dhMultiTriplesDecoder F descDecoder)

private instance : Finite DhFlags :=
  Finite.of_injective (fun f => (f.started0, f.started1, f.released0, f.released1))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl)

private enc_structure encDhFlags : DhFlags where
  started0 : encBool, started1 : encBool, released0 : encBool, released1 : encBool

private def dhFlagsDecoder : Decoder encDhFlags :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool Decoder.bool))).map
    (fun p => { started0 := p.1, started1 := p.2.1, released0 := p.2.2.1, released1 := p.2.2.2 })
    (fun f => (f.started0, f.started1, f.released0, f.released1)) (fun _ => rfl) (fun _ => rfl)

private abbrev encDhMultiChState {SID : Type} (encSID : SID ↪ List Bool) :=
  encProd (encList encSID) (encList (encProd encSID encDhFlags))

private def dhMultiChStateDecoder {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) : Decoder (encDhMultiChState encSID) :=
  Decoder.pair (Decoder.list sidDecoder) (Decoder.list (Decoder.pair sidDecoder dhFlagsDecoder))

private theorem list_idxOf?_eq_zipIdx {α : Type} [DecidableEq α] (l : List α) (a : α) :
    l.idxOf? a = (l.zipIdx.find? fun p => decide (p.1 = a)).map Prod.snd := by
  suffices ∀ n, (l.zipIdx n).find? (fun p => decide (p.1 = a)) =
      (l.idxOf? a).map fun k => (a, n + k) by
    simpa only [Option.map_map] using by rw [this 0]; cases l.idxOf? a <;> simp
  intro n
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.idxOf?, List.findIdx?_cons]
    · simp only [List.zipIdx_cons, List.find?_cons, decide_eq_false hxa, List.idxOf?,
        List.findIdx?_cons, beq_eq_false_iff_ne.mpr hxa, ih (n + 1)]
      cases xs.findIdx? (· == a) <;> simp
      omega

private theorem computable_SSP.allocSlotVal {SID Γ : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} {encIn : Γ ↪ List Bool}
    {m : Γ → ℕ} {seen : Γ → List SID} {sid : Γ → SID}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hseen : ComputableInPolyTime seen encIn (encList encSID))
    (hsid : ComputableInPolyTime sid encIn encSID) :
    ComputableInPolyTime (fun x =>
      let r := SSP.allocSlot (m x) (seen x) (sid x)
      (r.1.val, r.2)) encIn (encProd encUnary (encList encSID)) := by
  have hidx : ComputableInPolyTime (fun x => (seen x).idxOf? (sid x)) encIn
      (encSilentOption encUnary) := by
    simp_rw [list_idxOf?_eq_zipIdx]
    realize_ppt
  refine (by realize_ppt : ComputableInPolyTime (fun x =>
      ((seen x).idxOf? (sid x)).elim
        (if (seen x).length < m x then ((seen x).length, seen x ++ [sid x]) else (m x, seen x))
        (fun n => if n < m x + 1 then (n, seen x) else (m x, seen x)))
      encIn (encProd encUnary (encList encSID))).of_enc_eq fun x => ?_
  dsimp only [SSP.allocSlot, Option.elim]
  cases (seen x).idxOf? (sid x) <;> dsimp only <;> split_ifs <;> rfl

private theorem computable_dhDefaultTriple (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (dhDefaultTriple F) F.encDesc encDhTriple := by
  have hg := F.computableInPolyTime_encode_generator .id'
  unfold dhDefaultTriple
  fun_prop

private theorem computable_dhChallengeGetTriple (F : DecodablePrimeOrderGroupFamily)
    (_descDecoder : Decoder F.encDesc) {Γ : Type} {encIn : Γ ↪ List Bool}
    {tr : Γ → DhMultiTriples F} {idx : Γ → ℕ}
    (htr : ComputableInPolyTime tr encIn (encDhMultiTriples F))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (tr x).triples.getD (idx x) (dhDefaultTriple F (tr x).desc))
      encIn encDhTriple := by
  have hlist : ComputableInPolyTime (fun x => (tr x).triples) encIn (encList encDhTriple) :=
    ((Decoder.list dhTripleDecoder).computableInPolyTime.comp
      (encDhMultiTriples_triples_polyTime F htr)).of_enc_eq fun x => by
      simp only [Function.comp_apply, Decoder.decode_enc]
  have hopt : ComputableInPolyTime (fun x => (tr x).triples[idx x]?) encIn
      (encSilentOption encDhTriple) :=
    ComputableInPolyTime.getElem? (encA := encDhTriple) hlist hidx
  exact (hopt.optionGetDWithInput
    ((computable_dhDefaultTriple F).comp (encDhMultiTriples_desc_polyTime F htr))).of_enc_eq
    fun x => congrArg encDhTriple List.getD_eq_getElem?_getD.symm

private def dhChallengeAllocTriple (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (m : ℕ) (seen : List SID) (sid : SID) (tr : DhMultiTriples F) :
    DhTriple × List SID :=
  let (j, seen') := SSP.allocSlot m seen sid
  (tr.triples.getD j.val (dhDefaultTriple F tr.desc), seen')

private theorem computable_dhChallengeAllocTriple (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} :
    ComputableInPolyTime
      (fun p : (ℕ × List SID × SID) × DhMultiTriples F =>
        dhChallengeAllocTriple F p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd (encList encSID) encSID)) (encDhMultiTriples F))
      (encProd encDhTriple (encList encSID)) := by
  have halloc := computable_SSP.allocSlotVal (encSID := encSID)
    (encIn := encProd (encProd encUnary (encProd (encList encSID) encSID)) (encDhMultiTriples F))
    (m := fun p : (ℕ × List SID × SID) × DhMultiTriples F => p.1.1)
    (seen := fun p => p.1.2.1) (sid := fun p => p.1.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (computable_dhChallengeGetTriple F descDecoder
    (tr := fun p : (ℕ × List SID × SID) × DhMultiTriples F => p.2)
    (idx := fun p => (SSP.allocSlot p.1.1 p.1.2.1 p.1.2.2).1.val)
    (by realize_ppt) halloc.fst').prod halloc.snd'

private def duplexBackdoorIsLeak : DuplexBackdoor → Bool
  | .leak _ => true
  | .release _ => false

private def duplexBackdoorParty : DuplexBackdoor → Fin 2
  | .leak i => i
  | .release i => i

private noncomputable def dhMultiChallengeNormRun (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ)
    (req : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID)
    (s : List SID × List (SID × DhFlags)) :
    ProbOracleComp (netSpec Unit (DhMultiTriples F))
      ((Option (F.Desc ⊕ List Bool) ⊕ DhMultiRealR F) × (List SID × List (SID × DhFlags))) :=
  match req with
  | .inl (i, ireq) => do
      let tr ← queryNet (NetR := DhMultiTriples F) ()
      if decide (ireq.input = .params) then
        pure (.inl (some (.inl tr.desc)), s)
      else
        let res := dhChallengeAllocTriple F (Q κ) s.1 ireq.ssid tr
        let fl₁ := ((assocGet s.2 ireq.ssid).getD {}).setStarted i
        pure (.inl (if fl₁.released (1 - i) then some (.inr res.1.key) else none),
          (res.2, assocSet s.2 ireq.ssid fl₁))
  | .inr (.inl _) => pure (.inr (.inl none), s)
  | .inr (.inr (.inl ())) => do
      let tr ← queryNet (NetR := DhMultiTriples F) ()
      pure (.inr (.inr (.inl (some tr.desc))), s)
  | .inr (.inr (.inr a)) =>
      match a with
      | .inl _ => pure (.inr (.inr (.inr (.inl none))), s)
      | .inr b =>
        let fl := (assocGet s.2 b.ssid).getD {}
        let i := duplexBackdoorParty b.query
        if duplexBackdoorIsLeak b.query then
          if fl.started i then do
            let tr ← queryNet (NetR := DhMultiTriples F) ()
            let res := dhChallengeAllocTriple F (Q κ) s.1 b.ssid tr
            pure (.inr (.inr (.inr (.inr (some (res.1.share i))))), (res.2, s.2))
          else pure (.inr (.inr (.inr (.inr none))), s)
        else
          let st' := if fl.started i then assocSet s.2 b.ssid (fl.setReleased i) else s.2
          pure (.inr (.inr (.inr (.inr none))), (s.1, st'))

private instance : Finite KeGroupInput :=
  Finite.of_injective (fun i : KeGroupInput => match i with | .params => false | .key => true)
    (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)

private instance : Finite DuplexBackdoor :=
  Finite.of_injective (fun b : DuplexBackdoor => match b with
    | .leak i => (Sum.inl i : Fin 2 ⊕ Fin 2) | .release i => .inr i)
    (fun a₁ a₂ h => by
      rcases a₁ with i | i <;> rcases a₂ with j | j <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> subst h <;> rfl)

private theorem isOraclePPTOn_dhMultiTriples_call (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    let triplesP := dhMultiTriplesPort F descDecoder
    IsOraclePPTOn (Operation := Unit) (encPPTParam 2) triplesP.reply fun p =>
      ProbOracleComp.lowerWith (WordInterface.net triplesP) p.replyBound
        (queryNet (NetR := DhMultiTriples F) ()) :=
  (dhMultiTriplesPort F descDecoder).isOraclePPTOn_netCall (.const ()) (by realize_ppt)

private theorem computable_dhChallengeAllocTriple_triples (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] (encSID : SID ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × List SID × SID) × DhMultiTriples F =>
        dhChallengeAllocTriple F p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd (encList encSID) encSID))
        (dhMultiTriplesPort F descDecoder).reply)
      (encProd encDhTriple (encList encSID)) :=
  computable_dhChallengeAllocTriple F descDecoder (encSID := encSID)

private theorem computable_dhMultiTriples_desc (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime DhMultiTriples.desc (dhMultiTriplesPort F descDecoder).reply
      F.encDesc := by
  change ComputableInPolyTime DhMultiTriples.desc (encDhMultiTriples F) F.encDesc; fun_prop

private theorem computable_dhTriple_share :
    ComputableInPolyTime (fun p : DhTriple × Fin 2 => p.1.share p.2)
      (encProd encDhTriple (encFinEnum (Fin 2))) encBits := by
  unfold DhTriple.share; realize_ppt

private theorem computable_dhMultiChState_decode {SID : Type}
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    ComputableInPolyTime (WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).decode
      encBits (encDhMultiChState encSID) :=
  (dhMultiChStateDecoder sidDecoder).computableInPolyTime

private theorem dhMultiChallenge_party_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let chOutMid := encSum (encSilentOption (encSum F.encDesc encBits))
      (encSum (encSilentOption (encSum F.encDesc encBits))
        (encSum (encSilentOption F.encDesc) duplexNetPort.reply))
    let chMid := encProd chOutMid (encDhMultiChState encSID)
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits) encUnit) chMid
      fun p => ProbOracleComp.lowerWith (WordInterface.net triplesP) p.1.1.replyBound
        (dhMultiChallengeNormRun F SID Q p.1.1.secParam
          (.inl (party.queryDecoder.decode p.1.2.1.2)) (wc.decode p.1.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  have := computable_dhChallengeAllocTriple_triples F descDecoder encSID
  have htrDesc := computable_dhMultiTriples_desc F descDecoder
  have : ComputableInPolyTime
      (fun x : DhMultiTriples F => (some (Sum.inl x.desc) : Option (F.Desc ⊕ List Bool)))
      (dhMultiTriplesPort F descDecoder).reply (encSilentOption (encSum F.encDesc encBits)) :=
    (ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumInl F.encDesc encBits).comp htrDesc)
  have : ComputableInPolyTime
      (fun k : List Bool => (some (Sum.inr k) : Option (F.Desc ⊕ List Bool)))
      encBits (encSilentOption (encSum F.encDesc encBits)) :=
    (ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.sumInr F.encDesc encBits)
  have := computable_assocGet_sid encSID encDhFlags
  have := computable_assocSet_sid encSID encDhFlags
  have := computable_dhTriple_share
  have := computable_dhMultiChState_decode sidDecoder
  have : ComputableInPolyTime party.queryDecoder.decode encBits
      (encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query)) := by
    rw [show encProd (encFinEnum (Fin 2)) (encSubSessionInput SID KeGroupInput encSID
        (keGroupInputPort F descDecoder).query) = party.query from
      by simp only [party, WordPort.party, keGroupMultiInputPort_query]]
    exact party.queryDecoder.computableInPolyTime
  have := isOraclePPTOn_dhMultiTriples_call F descDecoder
  have : ComputableInPolyTime (fun i : KeGroupInput => decide (i = .params))
      (keGroupInputPort F descDecoder).query encBool := ComputableInPolyTime.of_finite _
  dsimp only [dhMultiChallengeNormRun, netSpec]
  simp only [ProbOracleComp.lowerWith_pure, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_ite]
  realize_ppt

private theorem dhMultiChallenge_net_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let chOutMid := encSum (encSilentOption (encSum F.encDesc encBits))
      (encSum (encSilentOption (encSum F.encDesc encBits))
        (encSum (encSilentOption F.encDesc) duplexNetPort.reply))
    let chMid := encProd chOutMid (encDhMultiChState encSID)
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits) encUnit) chMid
      fun p => ProbOracleComp.lowerWith (WordInterface.net triplesP) p.1.1.replyBound
        (dhMultiChallengeNormRun F SID Q p.1.1.secParam
          (.inr (netR.queryDecoder.decode p.1.2.1.2)) (wc.decode p.1.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  have := computable_dhChallengeAllocTriple_triples F descDecoder encSID
  have := computable_dhMultiTriples_desc F descDecoder
  have : ComputableInPolyTime
      (fun w : List Bool => (some w : Option (List Bool))) encBits duplexBackdoorPort.reply := by
    rw [DFunLike.ext _ _ duplexBackdoorPort_reply]; exact ComputableInPolyTime.optionSome encBits
  have := computable_assocGet_sid encSID encDhFlags
  have := computable_assocSet_sid encSID encDhFlags
  have := computable_dhTriple_share
  have := computable_dhMultiChState_decode sidDecoder
  have hbackQ := duplexMultiBackdoorPort_query sidDecoder
  have : ComputableInPolyTime (fun b : SubSessionBackdoor SID DuplexBackdoor => b.ssid)
      (duplexMultiBackdoorPort sidDecoder).query encSID := by rw [hbackQ]; fun_prop
  have : ComputableInPolyTime (fun b : SubSessionBackdoor SID DuplexBackdoor => b.query)
      (duplexMultiBackdoorPort sidDecoder).query duplexBackdoorPort.query := by
    rw [hbackQ]; fun_prop
  have : ComputableInPolyTime netR.queryDecoder.decode encBits
      (encSum party.query (encSum encUnit (duplexMultiNetPort sidDecoder).query)) := by
    rw [← dhMultiRealNetPort_query_eq F descDecoder sidDecoder]
    exact netR.queryDecoder.computableInPolyTime
  have := isOraclePPTOn_dhMultiTriples_call F descDecoder
  dsimp only [dhMultiChallengeNormRun, netSpec]
  sum_match_to_elim
  simp only [Sum.elim_inr, lowerWith_sum_elim, ProbOracleComp.lowerWith_pure,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_ite]
  realize_ppt

private theorem dhMultiChallenge_handle_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ)
    (x : PPTParam 2 × ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)).Channel × List Bool) × List Bool)
    (State : Type)
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle
        ((fun result : (Option (F.Desc ⊕ List Bool) ⊕ DhMultiRealR F) ×
            (List SID × List (SID × DhFlags)) =>
          (Sum.elim (keGroupMultiPartyPort F descDecoder sidDecoder).reply
              (dhMultiRealNetPort F descDecoder sidDecoder).reply result.1,
            (WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc result.2)) <$>
          x.2.1.1.elim
            (fun _ =>
              ProbOracleComp.lowerWith (WordInterface.net (dhMultiTriplesPort F descDecoder))
                x.1.replyBound (dhMultiChallengeNormRun F SID Q x.1.secParam
                  (.inl ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode
                    x.2.1.2))
                  ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).decode x.2.2)))
            (fun _ =>
              ProbOracleComp.lowerWith (WordInterface.net (dhMultiTriplesPort F descDecoder))
                x.1.replyBound (dhMultiChallengeNormRun F SID Q x.1.secParam
                  (.inr ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode
                    x.2.1.2))
                  ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).decode x.2.2))))
        s =
      ProbOracleComp.runWith oracle
        (wordHandle (dhMultiChallenge F SID Q)
          (WordInterface.net (dhMultiTriplesPort F descDecoder))
          (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
            (dhMultiRealNetPort F descDecoder sidDecoder))
          (fun _ _ => WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)) x.1 x.2.1 x.2.2)
        s := by
  rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
    dsimp only [wordHandle, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, dhMultiChallenge, dhMultiChallengeNormRun, StateT.run]
  · cases (keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req |>.2.input <;>
      simp only [map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind, dhChallengeAllocTriple,
        Function.comp_def] <;>
      rfl
  · rcases (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
        _ | ⟨⟨⟩ | ⟨_ | ⟨sid, bq⟩⟩⟩
    case inr.inl =>
      simp only [map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, Function.comp_def]
      rfl
    case inr.inr.inr =>
      cases bq with
      | leak i =>
        dsimp only [duplexBackdoorIsLeak, duplexBackdoorParty]
        by_cases hst : ((assocGet ((dhMultiChStateDecoder sidDecoder).decode sw).2 sid).getD
            {}).started i <;>
          simp only [hst, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp,
            ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, dhChallengeAllocTriple,
            Function.comp_def] <;>
          rfl
      | release i =>
        dsimp only [duplexBackdoorIsLeak, duplexBackdoorParty]
        simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith_pure]
        rfl
    all_goals
      simp only [ProbOracleComp.lowerWith_pure]
      rfl

private theorem dhMultiChallenge_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let iI := WordInterface.net (dhMultiTriplesPort F descDecoder)
    let iE := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dhMultiChallenge F SID Q) iI iE
        (fun _ _ => WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)) x.1 x.2.1 x.2.2) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let chOutMid := encSum (encSilentOption (encSum F.encDesc encBits))
    (encSum (encSilentOption (encSum F.encDesc encBits))
      (encSum (encSilentOption F.encDesc) duplexNetPort.reply))
  have _ : ComputableInPolyTime party.reply (encSilentOption (encSum F.encDesc encBits))
      encBits := by
    rw [keGroupMultiPartyPort_reply_eq]
    exact ComputableInPolyTime.id'.encoding_comp
  have _ := computable_dhMultiRealNetPort_reply F descDecoder sidDecoder
  have _ : ComputableInPolyTime wc.enc (encDhMultiChState encSID) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hchSum : ComputableInPolyTime
      (fun x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
      (encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits) (encSum encUnit encUnit) :=
    (ComputableInPolyTime.of_finite id).comp (by realize_ppt [encHandlerCall])
  change IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits)
    (encProd encBits encBits) _
  refine IsOraclePPTOn.congr (program := fun x :
      PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool =>
    (fun result : (Option (F.Desc ⊕ List Bool) ⊕ DhMultiRealR F) ×
        (List SID × List (SID × DhFlags)) =>
      (Sum.elim party.reply netR.reply result.1, wc.enc result.2)) <$>
      x.2.1.1.elim
        (fun _ => ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.replyBound
          (dhMultiChallengeNormRun F SID Q x.1.secParam (.inl (party.queryDecoder.decode x.2.1.2))
            (wc.decode x.2.2)))
        (fun _ => ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.replyBound
          (dhMultiChallengeNormRun F SID Q x.1.secParam (.inr (netR.queryDecoder.decode x.2.1.2))
            (wc.decode x.2.2))))
    ((IsOraclePPTOn.sumElim (Op := Unit) (output := encProd chOutMid (encDhMultiChState encSID))
      hchSum (dhMultiChallenge_party_isOraclePPTOn F descDecoder sidDecoder hQ)
      (dhMultiChallenge_net_isOraclePPTOn F descDecoder sidDecoder hQ)).map (by realize_ppt))
    (dhMultiChallenge_handle_eq F descDecoder sidDecoder Q)

private def dhMultiChGrowth (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (_ : PPTParam 2) (req : List Bool) : ℕ :=
  8 * max
    ((encSID
      ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req).2.ssid).length)
    (match (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
      | .inr (.inr a) => (encSID (routedNetSID a)).length
      | _ => 0) + 25

private theorem polyBounded_dhMultiChGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => dhMultiChGrowth F descDecoder sidDecoder pair.1 pair.2) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  have hreq : PolyBounded (fun p : PPTParam 2 × List Bool =>
      (encProd (encPPTParam 2) encBits p).length) (fun p => p.2.length) :=
    PolyBounded.self.mono fun _ => by simp
  have hP := party.queryDecoder.computableInPolyTime.polyBounded_length.comp hreq
  have hN := netR.queryDecoder.computableInPolyTime.polyBounded_length.comp hreq
  refine (((PolyBounded.const 8).mul (hP.add hN)).add (.const 25)).mono fun p => ?_
  have hs1 : (encSID (party.queryDecoder.decode p.2).2.ssid).length ≤
      (party.query (party.queryDecoder.decode p.2)).length := by
    enc_len [party, WordPort.party, keGroupMultiInputPort_query, encSubSessionInput_apply]
  have hs2 : (match netR.queryDecoder.decode p.2 with
      | .inr (.inr a) => (encSID (routedNetSID a)).length | _ => 0) ≤
      (netR.query (netR.queryDecoder.decode p.2)).length := by
    rcases h : netR.queryDecoder.decode p.2 with _ | ⟨⟨⟩ | a⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (length_routed_send_and_sid_le F descDecoder sidDecoder a).1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8
    (max_le (hs1.trans (Nat.le_add_right _ _)) (hs2.trans (Nat.le_add_left _ _)))) 25

private theorem dhMultiChallenge_state_step_le {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) (m : ℕ)
    (seen : List SID) (flags : List (SID × DhFlags)) (sid : SID)
    (s' : List SID × List (SID × DhFlags))
    (hs1 : s'.1 = seen ∨ s'.1 = (SSP.allocSlot m seen sid).2)
    (hs2 : s'.2 = flags ∨ ∃ fl, s'.2 = assocSet flags sid fl) :
    ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc s').length ≤
      ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc (seen, flags)).length +
        (8 * (encSID sid).length + 25) := by
  have hseen : (encList encSID s'.1).length ≤
      (encList encSID seen).length + (2 * (encSID sid).length + 1) := by
    rcases hs1 with hs1 | hs1 <;> rw [hs1]
    · omega
    rcases hidx : seen.idxOf? sid with _ | k
    · dsimp only [SSP.allocSlot]; rw [hidx]; split_ifs <;> simp [length_encList]
    · dsimp only [SSP.allocSlot]; rw [hidx]
      by_cases hk : k ≤ m <;> simp [hk, length_encList]
  have hflags : (encList (encProd encSID encDhFlags) s'.2).length ≤
      (encList (encProd encSID encDhFlags) flags).length + (4 * (encSID sid).length + 23) := by
    rcases hs2 with hs2 | ⟨fl, hs2⟩ <;> rw [hs2]
    · omega
    · exact length_encList_assocSet_le encSID encDhFlags flags sid {} fl 0
        (fun _ => by simp) (fun _ _ => by simp)
  enc_len [WordCodec.ofDecoder, dhMultiChStateDecoder]

private theorem dhMultiChallenge_net_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (p : PPTParam 2) (req : List Bool)
    (seen : List SID) (flags : List (SID × DhFlags))
    (y : (DhMultiRealR F) × (List SID × List (SID × DhFlags)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiTriplesPort F descDecoder)) p.replyBound
      (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
        (.inr ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req))).run
        (seen, flags)))) :
    ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc y.2).length ≤
      ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc (seen, flags)).length +
        dhMultiChGrowth F descDecoder sidDecoder p req := by
  rcases hdec : (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
    _ | ⟨⟨⟩ | ⟨_ | ⟨sid, bq⟩⟩⟩ <;> rw [hdec] at hy
  case inr.inr.inr =>
    cases bq <;> dsimp only [dhMultiChallenge, StateT.run] at hy <;> split_ifs at hy <;>
      supp_cases hy [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure]
    · exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags sid _
        (.inr rfl) (.inl rfl)).trans (by
          unfold dhMultiChGrowth
          simp [hdec, routedNetSID])
    · exact Nat.le_add_right _ _
    · exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags sid _
        (.inl rfl) (.inr ⟨_, rfl⟩)).trans (by
          unfold dhMultiChGrowth
          simp [hdec, routedNetSID])
    · exact Nat.le_add_right _ _
  all_goals
    supp_cases hy [dhMultiChallenge, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
    exact Nat.le_add_right _ _

private theorem dhMultiChallenge_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) :
    let iI := WordInterface.net (dhMultiTriplesPort F descDecoder)
    let iE := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    ∀ p req s res,
      res ∈ OracleComp.support (wordHandle (dhMultiChallenge F SID Q) iI iE
        (fun _ _ => wc) p req (wc.enc s)) →
      res.2.length ≤ (wc.enc s).length + dhMultiChGrowth F descDecoder sidDecoder p req.2 := by
  intro iI iE wc p ⟨ch, req⟩ ⟨seen, flags⟩ res hres
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · supp_cases hres [wordHandle, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeQuery] with ⟨y, hy0, rfl⟩
    have hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
          (.inl ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req))).run
          (seen, flags))) := by
      simpa only [wc.decode_enc] using hy0
    rcases hdec : (keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req with
      ⟨i, inp⟩
    rw [hdec] at hy
    cases h : inp.input with
    | params =>
      supp_cases hy [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _
    | key =>
      supp_cases hy [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      have hm := Nat.le_max_left (encSID inp.ssid).length
        (match (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
          | .inr (.inr a) => (encSID (routedNetSID a)).length | _ => 0)
      exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags inp.ssid _
        (.inr rfl) (.inr ⟨_, rfl⟩)).trans (by
          simp only [dhMultiChGrowth, hdec]
          dsimp only [wc]
          omega)
  · supp_cases hres [wordHandle, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeQuery] with ⟨y, hy0, rfl⟩
    have hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
          (.inr ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req))).run
          (seen, flags))) := by
      simpa only [wc.decode_enc] using hy0
    exact dhMultiChallenge_net_preserve F descDecoder sidDecoder Q p req seen flags y hy

private theorem dhMultiChallenge_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    Machine.IsPPTFamily (dhMultiChallenge F SID Q)
      (WordInterface.net (dhMultiTriplesPort F descDecoder))
      (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)) :=
  ⟨{ codec := fun _ _ => WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
     init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
       (encDhMultiChState encSID ([], []))).isPPTOn
     handle := dhMultiChallenge_handle_isOraclePPTOn F descDecoder sidDecoder hQ
     normalize := WordCodec.computable_normalize_ofDecoder (dhMultiChStateDecoder sidDecoder)
     growth := dhMultiChGrowth F descDecoder sidDecoder
     growth_poly := polyBounded_dhMultiChGrowth F descDecoder sidDecoder
     preserve := dhMultiChallenge_preserve F descDecoder sidDecoder Q }⟩

private theorem dhMultiTriples_reply_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ∃ cap : ℕ → ℕ, PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
        (fun p => cap p.replyBound) ∧
      ∀ (b : ℕ) (w : List Bool) (j : ℕ),
        let tr := (dhMultiTriplesPort F descDecoder).replyDecoder.decode (List.take b w)
        let t := tr.triples.getD j (dhDefaultTriple F tr.desc)
        (F.encDesc tr.desc).length ≤ cap b ∧
          t.share0.length ≤ cap b ∧ t.share1.length ≤ cap b ∧ t.key.length ≤ cap b := by
  let dec := (dhMultiTriplesPort F descDecoder).replyDecoder
  obtain ⟨c1, d1, h1⟩ := dec.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2⟩ := ((computable_dhDefaultTriple F).comp
    (encDhMultiTriples_desc_polyTime F dec.computableInPolyTime)).polyBounded_length.exists_le
  let cap (b : ℕ) := c1 * (b + 1) ^ d1 + c2 * (b + 1) ^ d2
  have hrb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => p.replyBound) :=
    by simpa only [encUnary_apply, List.length_replicate] using
      (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
        (encPPTParam 2) encUnary).polyBounded_length
  refine ⟨cap, ((PolyBounded.const c1).mul ((hrb.add (.const 1)).pow d1)).add
    ((PolyBounded.const c2).mul ((hrb.add (.const 1)).pow d2)), fun b w j => ?_⟩
  let tw := List.take b w
  have htw : tw.length ≤ b := List.length_take_le b w
  have h1' : (encDhMultiTriples F (dec.decode tw)).length ≤ cap b :=
    (h1 tw).trans (le_trans (Nat.mul_le_mul_left c1
      (Nat.pow_le_pow_left (Nat.add_le_add_right htw 1) d1)) (Nat.le_add_right _ _))
  have h2' : (encDhTriple (dhDefaultTriple F (dec.decode tw).desc)).length ≤ cap b :=
    (h2 tw).trans (le_trans (Nat.mul_le_mul_left c2
      (Nat.pow_le_pow_left (Nat.add_le_add_right htw 1) d2)) (Nat.le_add_left _ _))
  have htlen : (encDhTriple ((dec.decode tw).triples.getD j
      (dhDefaultTriple F (dec.decode tw).desc))).length ≤ cap b := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hj : j < (dec.decode tw).triples.length
    · rw [List.getElem?_eq_getElem hj, Option.getD_some]
      have hmem := length_le_encList_of_mem encDhTriple (List.getElem_mem hj)
      enc_len [encDhMultiTriples_apply, encDhMultiTriplesFields] at h1' ⊢
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]; exact h2'
  dsimp only [dec, tw] at h1' htlen
  refine ⟨by enc_len [encDhMultiTriples_apply, encDhMultiTriplesFields] at h1' ⊢, ?_, ?_, ?_⟩ <;>
    enc_len [encDhTriple_apply, encDhTripleFields] at htlen ⊢

private theorem dhMultiChallenge_net_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (cap : ℕ → ℕ)
    (hbd : ∀ (b : ℕ) (w : List Bool) (j : ℕ),
      let tr := (dhMultiTriplesPort F descDecoder).replyDecoder.decode (List.take b w)
      let t := tr.triples.getD j (dhDefaultTriple F tr.desc)
      (F.encDesc tr.desc).length ≤ cap b ∧
        t.share0.length ≤ cap b ∧ t.share1.length ≤ cap b ∧ t.key.length ≤ cap b)
    (p : PPTParam 2) (nq : DhMultiRealQ SID)
    (s : (dhMultiChallenge F SID Q p.secParam p.corrupted).State)
    (r : DhMultiRealR F) (s' : (dhMultiChallenge F SID Q p.secParam p.corrupted).State)
    (hr : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiTriplesPort F descDecoder)) p.replyBound
      (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle (.inr nq)).run s))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤ cap p.replyBound + 5 := by
  rcases nq with _ | ⟨⟨⟩ | ⟨_ | ⟨sid, bq⟩⟩⟩
  case inr.inl =>
    obtain ⟨w, hw⟩ := mem_supportWith_lowerWith_queryNet_bind_pure
      (dhMultiTriplesPort F descDecoder) p.replyBound () _ hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    have hb := (hbd p.replyBound w 0).1
    enc_len [WordPort.sum, dhMultiRawNetPort_reply] at hb ⊢
  case inr.inr.inr =>
    cases bq with
    | leak i =>
      dsimp only [dhMultiChallenge, StateT.run] at hr
      split_ifs at hr
      · obtain ⟨w, hw⟩ := mem_supportWith_lowerWith_queryNet_bind_pure
          (dhMultiTriplesPort F descDecoder) p.replyBound () _ hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
        have hb := hbd p.replyBound w (SSP.allocSlot (Q p.secParam) s.1 sid).1.val
        have hsh0 : (((((dhMultiTriplesPort F descDecoder).replyDecoder.decode
            (List.take p.replyBound w)).triples.getD (SSP.allocSlot (Q p.secParam) s.1 sid).1.val
            (dhDefaultTriple F ((dhMultiTriplesPort F descDecoder).replyDecoder.decode
              (List.take p.replyBound w)).desc)).share i).length) ≤ cap p.replyBound := by
          fin_cases i <;> [exact hb.2.1; exact hb.2.2.1]
        enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiBackdoorPort_reply,
          duplexBackdoorPort_reply] at hsh0 ⊢
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
        simp [WordPort.sum, dhMultiRawNetPort_reply, duplexBackdoorPort_reply, encSum_inr,
          encSilentOption_none]
    | release _ =>
      dsimp only [dhMultiChallenge, StateT.run] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
      simp [WordPort.sum, dhMultiRawNetPort_reply, duplexBackdoorPort_reply, encSum_inr,
        encSilentOption_none]
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    simp [WordPort.sum, keGroupMultiPartyPort, WordPort.party, dhMultiRawNetPort_reply,
      encSum_inl, encSum_inr, encSilentOption_none]

private theorem dhMultiChallenge_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) :
    Machine.IsReplyBounded (dhMultiChallenge F SID Q)
      (WordInterface.net (dhMultiTriplesPort F descDecoder))
      (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)) := by
  obtain ⟨cap, hcap, hbd⟩ := dhMultiTriples_reply_bounds F descDecoder
  refine ⟨fun p => cap p.replyBound + 5, hcap.add (PolyBounded.const 5), fun p q s ⟨r, s'⟩ hr => ?_⟩
  rcases q with ⟨i, inp⟩ | nq
  · dsimp only [dhMultiChallenge, StateT.run] at hr
    cases h : inp.input <;> rw [h] at hr <;>
      obtain ⟨w, hw⟩ := mem_supportWith_lowerWith_queryNet_bind_pure
        (dhMultiTriplesPort F descDecoder) p.replyBound () _ hr <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    · have hb := (hbd p.replyBound w 0).1
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
        keGroupMultiPartyPort_reply, keGroupPartyPort_reply] at hb ⊢
    · have hb := (hbd p.replyBound w (SSP.allocSlot (Q p.secParam) s.1 inp.ssid).1.val).2.2.2
      split_ifs <;>
        enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
          keGroupMultiPartyPort_reply, keGroupPartyPort_reply] at hb ⊢
  · exact dhMultiChallenge_net_isReplyBounded F descDecoder sidDecoder Q cap hbd p nq s r s' hr

private theorem computable_dhMultiTriples_of_input (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        ({ desc := x.groupParameters
           triples := x.blocks.map (dhTripleOfBlock F x.groupParameters) } : DhMultiTriples F))
      F.toPrimeOrderGroupFamily.encMultiDDHInput (encDhMultiTriples F) := by
  let decBlocks : Decoder (encList (encProd encBits (encList (encProd encBits encBits)))) :=
    Decoder.list (Decoder.pair Decoder.bits (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))
  have hraw := decBlocks.computableInPolyTime.comp
    (F.toPrimeOrderGroupFamily.encMultiDDHInput_blocks_polyTime .id')
  have hg := F.computableInPolyTime_encode_generator
    (F.toPrimeOrderGroupFamily.encMultiDDHInput_groupParameters_polyTime .id')
  let step : (List Bool × List Bool) × (List Bool × List (List Bool × List Bool)) → DhTriple :=
    fun z => let p := z.2.2.head?.getD z.1; { share0 := z.2.1, share1 := p.1, key := p.2 }
  have hstep : ComputableInPolyTime step
      (encProd (encProd encBits encBits) (encProd encBits (encList (encProd encBits encBits))))
      encDhTriple := by
    have : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool × List (List Bool × List Bool) =>
          z.2.2.head?.getD z.1)
        (encProd (encProd encBits encBits) (encProd encBits (encList (encProd encBits encBits))))
        (encProd encBits encBits) := by
      fun_prop
    realize_ppt [step]
  have hmap := ComputableInPolyTime.mapWith hstep (hg.prod hg) hraw
  refine (encDhMultiTriples_mk_polyTime F
    (F.toPrimeOrderGroupFamily.encMultiDDHInput_groupParameters_polyTime .id')
    hmap.encoding_comp).of_enc_eq fun x => ?_
  have hdec : decBlocks.decode (encList (F.toPrimeOrderGroupFamily.encMultiDDHBlock
      x.groupParameters) x.blocks) =
      x.blocks.map fun b =>
        (F.encode x.groupParameters b.1,
          b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) := by
    rw [F.toPrimeOrderGroupFamily.encList_encMultiDDHBlock, decBlocks.decode_enc]
  dsimp only [Function.comp_def]
  rw [hdec, List.map_map]
  congr 1
  congr 1
  exact List.map_congr_left fun b _ => by cases hb : b.2 <;> simp [step, dhTripleOfBlock, hb]

private theorem isPPT_dhMultiMultiDDHDistinguisher_prog_aux (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    (prog : ℕ → List Bool → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (hprog : Environment.IsPPT prog (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)) :
    IsPPTOn (encProd F.toPrimeOrderGroupFamily.encMultiDDHInput encBits) encBool
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput × List Bool =>
        dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ x.2)
          x.1.secParam x.1.groupParameters x.1.blocks) := by
  have hctx := hprog.isOraclePPTOn_lowerWith_link
    (dhMultiChallenge_isPPT F descDecoder sidDecoder hQ)
    (dhMultiChallenge_isReplyBounded F descDecoder sidDecoder Q) ∅
  have _ := computable_dhMultiTriples_of_input F
  exact ((dhMultiTriplesPort F descDecoder).isPPTOn_run_constReply
    (K := fun κ aux => (dhMultiChallenge F SID Q κ ∅).link (prog κ aux)) hctx
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).congr fun _ => rfl

/-- Fixed-`aux` specialization of `isPPT_dhMultiMultiDDHDistinguisher_prog_aux`. -/
theorem isPPT_dhMultiMultiDDHDistinguisher_prog (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    (prog : ℕ → List Bool → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (hprog : Environment.IsPPT prog (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder))
    (aux : List Bool) :
    (dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ aux)).IsPPT := by
  have h : IsPPTOn F.toPrimeOrderGroupFamily.encMultiDDHInput encBool
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ aux)
          x.secParam x.groupParameters x.blocks) :=
    ((isPPT_dhMultiMultiDDHDistinguisher_prog_aux F descDecoder sidDecoder Q hQ prog
        hprog).preprocess
      (ComputableInPolyTime.id'.prod (.const aux))).congr fun x =>
      congrArg (fun p => ProbComp.eval (p x.secParam x.groupParameters x.blocks))
        (congrArg (dhMultiMultiDDHDistinguisherProg F SID Q) rfl)
  exact (MultiDDHDistinguisher.isPPT_iff _).mpr h

private theorem isPPT_dhMultiMultiDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (aux : List Bool) :
    (dhMultiMultiDDHDistinguisher F SID Q A Z aux).IsPPT := by
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hcapA
  have hAZ := hZ.link_of_reachable (hA.liftAdversary
    (party := keGroupMultiPartyPort F descDecoder sidDecoder)) ∅ capA hcapPoly hcapReach
  exact isPPT_dhMultiMultiDDHDistinguisher_prog F descDecoder sidDecoder Q hQ
    (fun κ z => absorbAdversary ∅ A Z κ z) hAZ aux

/-- Strict-PPT certificate for `dhMultiDistinguisherOfQueryBounded` at any fixed `aux`. -/
theorem isPPT_dhMultiDistinguisher_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (aux : List Bool) :
    (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux).IsPPT := by
  unfold dhMultiDistinguisherOfQueryBounded
  exact F.toPrimeOrderGroupFamily.isPPT_multiDDHToDDHDistinguisher
    (hQ.unary_add' (.const 1)) (.const 1)
    (isPPT_dhMultiMultiDDHDistinguisher F descDecoder sidDecoder Q hQ hA hZ hcapA aux)

end ReductionCert

end Cslib.Crypto.Protocols.UC
