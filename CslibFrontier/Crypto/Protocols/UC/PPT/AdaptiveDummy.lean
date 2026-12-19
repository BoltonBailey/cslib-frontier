/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT closure for adaptive UC adversary absorption

Library infrastructure toward #5293 and #6043 (no cited result): equips the snapshot adaptive-UC
interfaces of `CslibFrontier.Crypto.Protocols.UC.Adaptive` and `AdaptiveDummyAdversary` with total
word-port presentations and uniform strict-PPT predicates (`AdaptiveAdversary.IsPPT`,
`AdaptiveEnvironment.IsPPT`), and directly certifies `absorbAdaptiveAdversary`.

No implication is claimed between these strict-PPT predicates and the call-budget predicates
(`PolyBounded`) of `UC.Adaptive`, nor to Canetti's ITM adaptive UC model ([Canetti2020],
Section 7.1).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encCorruptionReport`,
  `Cslib.Crypto.Protocols.UC.corruptionReportDecoder`,
  `Cslib.Crypto.Protocols.UC.WordPort.adaptiveNet`: canonical total codecs and word port for
  adaptive corruption reports and routed adaptive network messages.
* `Cslib.Crypto.Protocols.UC.WordInterface.adaptiveParty`,
  `Cslib.Crypto.Protocols.UC.WordInterface.adaptiveExec`: word-interface presentations for
  `adaptivePartySpec` and `adaptiveExecSpec`.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT`: strict-PPT predicates for adaptive UC
  adversaries and environments in this library's word model.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary_of_reachable`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary`: direct strict-PPT
  witnesses for `absorbAdaptiveAdversary`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

/-! ### Word presentations for adaptive party, report, and network ports -/

/-- Library construction (no cited definition): binary encoding of a `CorruptionReport` as its
framed current view followed by its silent-option snapshot history. -/
enc_structure encCorruptionReport (View : Type) (encView : View ↪ List Bool) :
    CorruptionReport View where
  current : encView, history : (encSilentOption (encList encView))

/-- Library construction (no cited definition): total polynomial-time decoder for
`encCorruptionReport`. -/
@[expose] def corruptionReportDecoder {View : Type} {encView : View ↪ List Bool}
    (dView : Decoder encView) : Decoder (encCorruptionReport View encView) :=
  (Decoder.pair dView (Decoder.option (Decoder.list dView))).map
    (fun p => ⟨p.1, p.2⟩) (fun r => (r.current, r.history)) (fun _ => rfl) (fun _ => rfl)

/-- Library construction (no cited definition): canonical `WordPort` for routed adaptive network
traffic `AdaptiveNetQ n In NetQ` / `AdaptiveNetR Out NetR View`. Nonemptiness of `Fin n` is
derived from `party.queryDecoder.decode []`. -/
@[expose] noncomputable def WordPort.adaptiveNet {n : ℕ} {In Out NetQ NetR View : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) :
    WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) :=
  letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let qEquiv : AdaptiveNetQ n In NetQ ≃ (Fin n × In) ⊕ (Fin n ⊕ NetQ) :=
    { toFun
        | .party i x => .inl (i, x)
        | .corrupt i => .inr (.inl i)
        | .net q => .inr (.inr q)
      invFun
        | .inl (i, x) => .party i x
        | .inr (.inl i) => .corrupt i
        | .inr (.inr q) => .net q
      left_inv q := by cases q <;> rfl
      right_inv q := by rcases q with ⟨_, _⟩ | _ | _ <;> rfl }
  let rEquiv : AdaptiveNetR Out NetR View ≃ Option Out ⊕ (Option (CorruptionReport View) ⊕ NetR) :=
    { toFun
        | .party out => .inl out
        | .corrupt rep => .inr (.inl rep)
        | .net r => .inr (.inr r)
      invFun
        | .inl out => .party out
        | .inr (.inl rep) => .corrupt rep
        | .inr (.inr r) => .net r
      left_inv r := by cases r <;> rfl
      right_inv r := by rcases r with _ | _ | _ <;> rfl }
  WordPort.ofEquiv
    qEquiv
    (Decoder.sum party.queryDecoder (Decoder.sum (Decoder.finite (Fin n)) net.queryDecoder))
    rEquiv
    (Decoder.sum party.replyDecoder
      (Decoder.sum (Decoder.option (corruptionReportDecoder dView)) net.replyDecoder))

/-- Library construction (no cited definition): two-channel word interface for `adaptivePartySpec`
(`false` carries `.party i x` via `party`; `true` carries `.status` returning `Finset (Fin n)`). -/
@[expose] noncomputable def WordInterface.adaptiveParty {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    WordInterface (adaptivePartySpec n In Out) where
  Channel := Bool
  channel
    | .party _ _ => false
    | .status => true
  request
    | .party i x => party.query (i, x)
    | .status => []
  decodeQuery
    | false, w => let p := party.queryDecoder.decode w; .party p.1 p.2
    | true, _ => .status
  decodeQuery_request
    | .party i x => by simp [party.queryDecoder.decode_enc]
    | .status => rfl
  reply
    | .party _ _ => party.reply
    | .status => encFinite (Finset (Fin n))
  decodeReply
    | .party _ _ => party.replyDecoder.decode
    | .status => (Decoder.finite (Finset (Fin n))).decode
  decodeReply_reply
    | .party _ _, r => party.replyDecoder.decode_enc r
    | .status, C => (Decoder.finite (Finset (Fin n))).decode_enc C
  replyNormalize
    | false, w => party.reply (party.replyDecoder.decode w)
    | true, w => encFinite (Finset (Fin n)) ((Decoder.finite (Finset (Fin n))).decode w)
  reply_decodeReply
    | .party _ _, _ => rfl
    | .status, _ => rfl
  computable_replyNormalize := by
    have _ := party.replyDecoder.computableInPolyTime
    have _ := (Decoder.finite (Finset (Fin n))).computableInPolyTime
    refine (ComputableInPolyTime.finite_cases (tagEncoding := encFinite Bool)
      (tag := Prod.fst) (branch := fun b (p : Bool × List Bool) =>
        if b then encFinite (Finset (Fin n)) ((Decoder.finite (Finset (Fin n))).decode p.2)
        else party.reply (party.replyDecoder.decode p.2))
      (ComputableInPolyTime.fst (encFinite Bool) encBits) ?_).of_enc_eq fun ⟨b, _⟩ => by
        cases b <;> rfl
    rintro (_ | _)
    · change ComputableInPolyTime (fun p : Bool × List Bool =>
        party.reply (party.replyDecoder.decode p.2)) _ _
      realize_ppt
    · change ComputableInPolyTime (fun p : Bool × List Bool =>
        encFinite (Finset (Fin n)) ((Decoder.finite (Finset (Fin n))).decode p.2)) _ _
      realize_ppt
  requestNormalize
    | false, w => party.query (party.queryDecoder.decode w)
    | true, _ => []
  request_decodeQuery
    | false, _ => ⟨rfl, rfl⟩
    | true, _ => ⟨rfl, rfl⟩
  computable_requestNormalize := by
    have _ := party.queryDecoder.computableInPolyTime
    refine (ComputableInPolyTime.finite_cases (tagEncoding := encFinite Bool)
      (tag := Prod.fst) (branch := fun b (p : Bool × List Bool) =>
        if b then [] else party.query (party.queryDecoder.decode p.2))
      (ComputableInPolyTime.fst (encFinite Bool) encBits) ?_).of_enc_eq fun ⟨b, _⟩ => by
        cases b <;> rfl
    rintro (_ | _)
    · change ComputableInPolyTime (fun p : Bool × List Bool =>
        party.query (party.queryDecoder.decode p.2)) _ _
      realize_ppt
    · change ComputableInPolyTime (fun _ : Bool × List Bool => ([] : List Bool)) _ _
      realize_ppt

/-- Library construction (no cited definition): word interface for an adaptive UC execution
environment `adaptiveExecSpec n In Out AdvQ AdvR`. -/
noncomputable abbrev WordInterface.adaptiveExec {n : ℕ} {In Out AdvQ AdvR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR) :
    WordInterface (adaptiveExecSpec n In Out AdvQ AdvR) :=
  (WordInterface.adaptiveParty party).sum (WordInterface.net adv)

/-! ### Strict-PPT predicates and `absorbAdaptiveAdversary` closure -/

/-- Library construction (no cited definition): an adaptive UC adversary is strict PPT in this
library's word model when its machine family admits a `PPTCertificate` over `net` and `adv`. -/
@[expose] def AdaptiveAdversary.IsPPT {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (adv : WordPort AdvQ AdvR) : Prop :=
  Machine.IsPPTFamily (n := 0) (fun κ _ => A.machine κ)
    (WordInterface.net net) (WordInterface.net adv)

/-- Library construction (no cited definition): an adaptive UC environment is uniform strict
oracle PPT in this library's word model over `WordInterface.adaptiveExec party adv`. -/
@[expose] def AdaptiveEnvironment.IsPPT {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR) : Prop :=
  IsOraclePPTOn (Operation := (WordInterface.adaptiveExec party adv).Channel)
    encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (WordInterface.adaptiveExec party adv) e.replyBound
        (Z e.secParam e.aux)

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a strict-PPT
adaptive adversary into a strict-PPT adaptive environment preserves `AdaptiveEnvironment.IsPPT`
under a caller-specific reachable reply cap. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary_of_reachable
    {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)}
    {adv : WordPort AdvQ AdvR}
    (hZ : Z.IsPPT party adv) (hA : A.IsPPT net adv)
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
      (WordInterface.adaptiveExec party net) (WordInterface.adaptiveExec party adv) ∅ Z) :
    (absorbAdaptiveAdversary A Z).IsPPT party net :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    (hA.liftRight (iL := WordInterface.adaptiveParty party)) ∅ cap hcapPoly hreach

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a reply-bounded
strict-PPT adaptive adversary into a strict-PPT adaptive environment (`absorbAdaptiveAdversary`)
preserves `AdaptiveEnvironment.IsPPT`. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary
    {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    {Z : AdaptiveEnvironment n In Out AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)}
    {adv : WordPort AdvQ AdvR}
    (hZ : Z.IsPPT party adv) (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded (n := 0) (fun κ _ => A.machine κ)
      (WordInterface.net net) (WordInterface.net adv)) :
    (absorbAdaptiveAdversary A Z).IsPPT party net :=
  hZ.absorbAdaptiveAdversary_of_reachable hA
    (Computational.ReplyCapOn.of_global Z ∅
      (hAR.liftRight (iL := WordInterface.adaptiveParty party)))

end Cslib.Crypto.Protocols.UC
