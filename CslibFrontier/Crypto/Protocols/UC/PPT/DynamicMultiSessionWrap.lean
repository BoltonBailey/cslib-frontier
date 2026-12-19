/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.PPT
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Word ports, session interface, and hybrid absorption for dynamic-SID UC

Library infrastructure toward #5293 and #6043 (no cited result): equips dynamic-SID hybrid
protocols (`Cslib.Crypto.Protocols.UC.DynHybridProtocol`) with total word-port presentations
(`WordPort.dynParty`, `WordPort.dynNet`), the dynamic session word interface
(`WordInterface.dynSession`), a strict-PPT predicate (`DynHybridProtocol.IsPPT`), and strict-PPT
closure for `absorbDynHybrid`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.dynParty`, `Cslib.Crypto.Protocols.UC.WordPort.dynNet`:
  canonical total word ports for dynamic-SID party calls and composed network messages.
* `Cslib.Crypto.Protocols.UC.WordInterface.dynSession`: word-interface presentation for
  `SSP.dynSessionSpec SID E`.
* `Cslib.Crypto.Protocols.UC.DynHybridProtocol.IsPPT`: strict-PPT predicate for dynamic-SID
  hybrid protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.DynHybridProtocol.IsPPT.absorbDynHybrid`: absorbing a reply-bounded
  strict-PPT dynamic-SID hybrid protocol into a strict-PPT environment yields a strict-PPT
  `SSP.Distinguisher` over `WordInterface.dynSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Total word ports and dynamic session interface -/

section Ports

/-- Library construction (no cited definition): canonical total `WordPort` for dynamic-SID
subroutine party calls `DynSessionCall SID n SubIn` / `Option SubOut`. -/
@[expose] noncomputable def WordPort.dynParty {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) :
    WordPort (DynSessionCall SID n SubIn) (Option SubOut) :=
  WordPort.ofEquiv
    { toFun c := (c.sid, (c.party, c.input))
      invFun | (sid, (party, input)) => ⟨sid, party, input⟩
      left_inv _ := rfl
      right_inv | (_, (_, _)) => rfl }
    (Decoder.pair dSID subParty.queryDecoder)
    (Equiv.refl _) subParty.replyDecoder

/-- Library construction (no cited definition): canonical total `WordPort` for dynamic-SID
composed network traffic `DynNetQ SID NetQ SubQ` / `NetR ⊕ SubR`. -/
@[expose] noncomputable def WordPort.dynNet {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {NetQ NetR SubQ SubR : Type}
    (net : WordPort NetQ NetR) (subNet : WordPort SubQ SubR) :
    WordPort (DynNetQ SID NetQ SubQ) (NetR ⊕ SubR) :=
  WordPort.ofEquiv
    { toFun := DynNetQ.split
      invFun
        | .inl q => .outer q
        | .inr (sid, q) => .sub sid q
      left_inv
        | .outer _ => rfl
        | .sub _ _ => rfl
      right_inv
        | .inl _ => rfl
        | .inr (_, _) => rfl }
    (Decoder.sum net.queryDecoder (Decoder.pair dSID subNet.queryDecoder))
    (Equiv.refl _) (Decoder.sum net.replyDecoder subNet.replyDecoder)

/-- Library construction (no cited definition): a dynamic-SID hybrid protocol is strict PPT in
this library's word model when it admits a `PPTCertificate` from `WordPort.dynParty` to
`WordInterface.protocol party net`. -/
@[expose] def DynHybridProtocol.IsPPT {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) : Prop :=
  Machine.IsPPTFamily ρ
    (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net)

/-- Library construction (no cited definition): word-interface presentation for
`SSP.dynSessionSpec SID E`, framing the encoded session identifier ahead of the inner request
word while keeping the inner channel set `iE.Channel`. -/
noncomputable abbrev WordInterface.dynSession {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {ι : Type} {E : ι → Type} (iE : WordInterface E) :
    WordInterface (SSP.dynSessionSpec SID E) where
  Channel := iE.Channel
  channel q := iE.channel q.2
  request q := encProd encSID encBits (q.1, iE.request q.2)
  decodeQuery c w := (dSID.decode (undelimit w), iE.decodeQuery c (dropDelimited w))
  decodeQuery_request q := Prod.ext
    (by simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dSID.decode_enc])
    (by simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append,
      iE.decodeQuery_request])
  reply q := iE.reply q.2
  decodeReply q := iE.decodeReply q.2
  decodeReply_reply q r := iE.decodeReply_reply q.2 r
  replyNormalize := iE.replyNormalize
  reply_decodeReply q w := iE.reply_decodeReply q.2 w
  computable_replyNormalize := iE.computable_replyNormalize
  requestNormalize c w :=
    encProd encSID encBits (dSID.decode (undelimit w), iE.requestNormalize c (dropDelimited w))
  request_decodeQuery c w :=
    ⟨(iE.request_decodeQuery c (dropDelimited w)).1, by
      simp only [encProd_apply, encBits_apply, (iE.request_decodeQuery c (dropDelimited w)).2]⟩
  computable_requestNormalize := by
    have hsid := dSID.computableInPolyTime.encoding_comp
    have hreq := iE.computable_requestNormalize
    realize_ppt

end Ports

/-! ### Strict-PPT wrapping and absorption for dynamic-SID hybrid protocols -/

section Wrap

private noncomputable def liftDynPartyPortMap {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) :
    WordInterface.PortMap (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) where
  queryMap q := (q.sid, .inl (q.party, q.input))
  replyBack _ r := r
  channelMap _ := .inl ()
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftDynPartyPortMap {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    (liftDynPartyPortMap dSID subParty subNet).adapt prog = liftDynParty prog :=
  (OracleComp.substitute_eq_interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (fun j : DynSessionCall SID n SubIn =>
        (fun r => r) <$> ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
          (j.sid, .inl (j.party, j.input))))
    prog).trans
    (congrArg (OracleComp.interpret · prog)
      (funext fun | .inl _ => rfl | .inr _ => id_map _))

private theorem liftDynParty_map {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α β : Type}
    (f : α → β) (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    liftDynParty (NQ := NQ) (NR := NR) (f <$> prog) =
      f <$> liftDynParty (NQ := NQ) (NR := NR) prog :=
  OracleComp.interpret_map _ _ _

private theorem support_lowerWith_liftDynParty {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (limit : ℕ) (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) limit
        (liftDynParty (NQ := NQ) (NR := NR) prog)) =
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.dynParty dSID subParty)) limit prog) :=
  adapt_liftDynPartyPortMap dSID subParty subNet prog ▸
    (liftDynPartyPortMap dSID subParty subNet).support_lowerWith_adapt (fun _ _ => rfl) limit prog

private theorem dynHybridWrap_isPPT
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (hρ : ρ.IsPPT dSID party net subParty) :
    Machine.IsPPTFamily (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet))
      (WordInterface.protocol party (WordPort.dynNet dSID net subNet)) :=
  let ⟨cert⟩ := hρ
  ⟨cert.hybridWrapWithEquiv
    (nq := WordPort.ofDecoder (Decoder.pair dSID subNet.queryDecoder) subNet.replyDecoder)
    (WordPort.dynNet dSID net subNet) liftDynParty DynNetQ.split
    (fun p => ProbOracleComp.query
      (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)) (p.1, Sum.inr p.2))
    (fun w => by
      dsimp only [WordPort.dynNet, WordPort.ofEquiv, WordPort.ofDecoder, WordPort.sum,
        Decoder.mapEquiv, Decoder.map, Decoder.sum, Equiv.coe_fn_symm_mk]
      cases w.headD false <;> rfl)
    (fun _ => rfl) (liftDynPartyPortMap dSID subParty subNet) (fun _ _ => rfl)
    (fun prog => adapt_liftDynPartyPortMap dSID subParty subNet prog) (.inr ()) (fun _ _ => rfl)⟩

private theorem dynHybridWrap_isReplyBounded
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    Machine.IsReplyBounded (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet))
      (WordInterface.protocol party (WordPort.dynNet dSID net subNet)) :=
  hρR.hybridWrapWithEquiv
    (nq := WordPort.ofDecoder (Decoder.pair dSID subNet.queryDecoder) subNet.replyDecoder)
    (WordPort.dynNet dSID net subNet) liftDynParty DynNetQ.split
    (fun p => ProbOracleComp.query
      (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)) (p.1, Sum.inr p.2))
    (fun _ => rfl)
    (fun f prog => liftDynParty_map f prog)
    (fun limit prog => support_lowerWith_liftDynParty dSID subParty subNet limit prog)
    (fun p => (p.1, Sum.inr p.2)) (fun _ _ => rfl)

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a reply-bounded
strict-PPT dynamic-SID hybrid protocol into a strict-PPT environment (`absorbDynHybrid`) yields a
strict-PPT `SSP.Distinguisher` over `WordInterface.dynSession`. -/
theorem DynHybridProtocol.IsPPT.absorbDynHybrid
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.dynNet dSID net (WordPort.sum subParty nq))))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    SSP.Distinguisher.IsPPT (absorbDynHybrid C ρ Z)
      (WordInterface.dynSession dSID (WordInterface.exec subParty (WordPort.sum subParty nq))) :=
  Machine.isOraclePPTOn_lowerWith_link hZ
    ((dynHybridWrap_isPPT dSID (WordPort.sum subParty nq) hρ).routeCorrupt hparty)
    (dynHybridWrap_isReplyBounded dSID (WordPort.sum subParty nq) hρR).routeCorrupt C

end Wrap

end Cslib.Crypto.Protocols.UC
