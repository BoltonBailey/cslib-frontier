/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Word Interfaces and Polytime Slot Transitions for Platform Quote-Signing (`piPlatQuote`)

This module equips the two-party UC platform quote-signing protocol `piPlatQuote` over an
idealized local plaintext storage ledger
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean`) with canonical binary
word ports (`WordPort`), framed slot encodings (`encVerifyRequest`, `encAttestSlots`,
`attestSlotsDecoder`), and polynomial-time computability certificates for `AttestSlots.onHost`,
`AttestSlots.onVerifier`, and `AttestSlots.enclaveViews`.

These interfaces are consumed by the strict oracle-PPT cut forger `attestCutForger` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/ForgerCertificate.lean` and the
computational UC closeness theorem `platQuote_close` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Realize.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.encVerifyRequest`,
  `Cslib.Crypto.Protocols.UC.Attestation.decVerifyRequest`,
  `Cslib.Crypto.Protocols.UC.Attestation.encEnclaveRecord`,
  `Cslib.Crypto.Protocols.UC.Attestation.decEnclaveRecord`,
  `Cslib.Crypto.Protocols.UC.Attestation.encEnclaveView`,
  `Cslib.Crypto.Protocols.UC.Attestation.decEnclaveView`,
  `Cslib.Crypto.Protocols.UC.Attestation.encAttestSlots`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestSlotsDecoder`: framed tuple encodings and total
  decoders for verification requests, enclave records, enclave views, and `AttestSlots`.
* `Cslib.Crypto.Protocols.UC.Attestation.attestIOPort`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestPartyPort`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestNetPort`,
  `Cslib.Crypto.Protocols.UC.Attestation.attestRealNetPort`: party and network word ports for
  `piPlatQuote`.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.computable_attestSlots_onHost`: party `0`'s
  `AttestSlots.onHost checkEpoch` transition is computable in polynomial time on `encAttestSlots`.
* `Cslib.Crypto.Protocols.UC.Attestation.computable_attestSlots_onVerifier`: party `1`'s
  `AttestSlots.onVerifier` transition is computable in polynomial time on `encAttestSlots`.
* `Cslib.Crypto.Protocols.UC.Attestation.computable_attestSlots_enclaveViews`: computing
  `AttestSlots.enclaveViews` is computable in polynomial time on `encAttestSlots`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time. The word ports here are library constructions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc upsertAssoc_eq_idx)

/-! ### Record, slot, and port encodings -/

/-- Framed tuple encoding and total decoder for `VerifyRequest` (`pk`, `hk`, `stmt` framed;
`quote` unframed). -/
dec_structure encVerifyRequest decVerifyRequest : VerifyRequest where
  pk : Decoder.bits,
  hk : Decoder.bits,
  stmt : decQuoteClaim,
  quote : Decoder.bits

/-- Framed tuple encoding and total decoder for `EnclaveRecord` (`prog` framed, binary `epoch`
framed, optional `sealed` tail). -/
dec_structure encEnclaveRecord decEnclaveRecord : EnclaveRecord where
  prog : Decoder.bits,
  epoch : Decoder.nat,
  sealed : (Decoder.option Decoder.bits)

/-- Framed tuple encoding and total decoder for `EnclaveView` (`prog` framed, binary `epoch`). -/
dec_structure encEnclaveView decEnclaveView : EnclaveView where
  prog : Decoder.bits,
  epoch : Decoder.nat

/-- Framed tuple encoding and total decoder for `AttestSlots` in field declaration order. -/
dec_structure encAttestSlots attestSlotsDecoder : AttestSlots where
  keyGenPending : Decoder.bool,
  enclaves : (Decoder.list (Decoder.bits.pair decEnclaveRecord)),
  pendingAttest : (Decoder.option decQuoteClaim),
  quoteOut : (Decoder.option Decoder.bits),
  pendingVerify : (Decoder.option decVerifyRequest),
  verifyOut : (Decoder.option Decoder.bool),
  sealedBlobs : (Decoder.list decSealedBlob)

/-- Right-nested sum encoding and total decoder of `AttestInput` in constructor order. -/
dec_inductive encAttestInput decAttestInput attestInputEquiv : AttestInput where
  | keyGen
  | pollParams
  | install : Decoder.bits, Decoder.bits
  | attest : Decoder.bits, Decoder.bits, Decoder.bits
  | pollQuote
  | sealState : Decoder.bits, Decoder.bits
  | unsealState : Decoder.bits, decSealedBlob
  | verify : Decoder.bits, Decoder.bits, decQuoteClaim, Decoder.bits
  | pollVerify

/-- Right-nested sum encoding and total decoder of `AttestOutput` in constructor order. -/
dec_inductive encAttestOutput decAttestOutput attestOutputEquiv : AttestOutput where
  | installed : Decoder.bool
  | quote : Decoder.bits
  | sealed : (Decoder.option decSealedBlob)
  | unsealed : (Decoder.option Decoder.bits)
  | verified : Decoder.bool
  | params : Decoder.bits, Decoder.bits

/-- Right-nested sum encoding and total decoder of `AttestNetQ` in constructor order. -/
dec_inductive encAttestNetQ decAttestNetQ attestNetQEquiv : AttestNetQ where
  | tickKeyGen
  | getSecretKey
  | listEnclaves
  | tickAttest
  | tickVerify

/-- Right-nested sum encoding and total decoder of `AttestNetR` in constructor order. -/
dec_inductive encAttestNetR decAttestNetR attestNetREquiv : AttestNetR where
  | secretKey : (Decoder.option Decoder.bits)
  | enclaveList : (Decoder.list (Decoder.bits.pair decEnclaveView))
  | ack

/-! ### Word ports of `piPlatQuote` -/

/-- Single-party word port for `AttestInput` and `AttestOutput`. -/
def attestIOPort : WordPort AttestInput AttestOutput :=
  .ofDecoder decAttestInput decAttestOutput

/-- Two-party word port for `piPlatQuote` (party `0` platform, party `1` verifier). -/
abbrev attestPartyPort : WordPort (Fin 2 × AttestInput) (Option AttestOutput) :=
  WordPort.party attestIOPort

/-- Raw network word port for `piPlatQuote` (`AttestNetQ` / `AttestNetR`). -/
def attestNetPort : WordPort AttestNetQ AttestNetR :=
  .ofDecoder decAttestNetQ decAttestNetR

/-- Statically routed network word port of `piPlatQuote`. -/
abbrev attestRealNetPort :
    WordPort (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) :=
  WordPort.sum attestPartyPort attestNetPort

/-! ### Polynomial-time computability of `AttestSlots` transitions -/

private structure UpsertInput : Type where
  eid : List Bool
  val : EnclaveRecord
  enclaves : List (List Bool × EnclaveRecord)

private enc_structure encUpsertInput : UpsertInput where
  eid : encBits,
  val : encEnclaveRecord,
  enclaves : (encList (encProd encBits encEnclaveRecord))

private theorem computable_upsertAssoc_enclaves :
    ComputableInPolyTime
      (fun u : UpsertInput => upsertAssoc u.eid u.val u.enclaves)
      encUpsertInput (encList (encProd encBits encEnclaveRecord)) := by
  let encE := encProd encBits encEnclaveRecord
  have hzip : ComputableInPolyTime (fun u : UpsertInput => u.enclaves.zipIdx)
      encUpsertInput (encList (encProd encE encUnary)) :=
    (ComputableInPolyTime.zipIdx encE).comp (by realize_ppt)
  have hfind : ComputableInPolyTime
      (fun u : UpsertInput => (u.enclaves.zipIdx.find? fun q => q.1.1 == u.eid).map Prod.snd)
      encUpsertInput (encSilentOption encUnary) := by
    have h1 := ComputableInPolyTime.findWith
      (encIn := encUpsertInput) (encA := encProd encE encUnary) (encP := encBits)
      (test := fun q : List Bool × ((List Bool × EnclaveRecord) × ℕ) => q.2.1.1 == q.1)
      (par := fun u : UpsertInput => u.eid)
      (by realize_ppt) (by realize_ppt) hzip
    realize_ppt
  have hmap : ComputableInPolyTime
      (fun p : UpsertInput × ℕ =>
        p.1.enclaves.zipIdx.map fun q => if q.2 == p.2 then (p.1.eid, p.1.val) else q.1)
      (encProd encUpsertInput encUnary) (encList encE) :=
    ComputableInPolyTime.mapWith
      (encIn := encProd encUpsertInput encUnary) (encA := encProd encE encUnary) (encB := encE)
      (encP := encProd encE encUnary)
      (f := fun q : ((List Bool × EnclaveRecord) × ℕ) × ((List Bool × EnclaveRecord) × ℕ) =>
        if q.2.2 == q.1.2 then q.1.1 else q.2.1)
      (par := fun p : UpsertInput × ℕ => ((p.1.eid, p.1.val), p.2))
      (list := fun p : UpsertInput × ℕ => p.1.enclaves.zipIdx)
      (by realize_ppt) (by realize_ppt) (hzip.comp (ComputableInPolyTime.fst _ _))
  refine (by realize_ppt : ComputableInPolyTime
      (fun u : UpsertInput =>
        match (u.enclaves.zipIdx.find? fun p => p.1.1 == u.eid).map Prod.snd with
        | none => u.enclaves ++ [(u.eid, u.val)]
        | some j => u.enclaves.zipIdx.map fun q => if q.2 == j then (u.eid, u.val) else q.1)
      encUpsertInput (encList encE)).of_enc_eq fun u => by
    rw [upsertAssoc_eq_idx]
    rfl

/-- Computing `AttestSlots.enclaveViews` is computable in polynomial time on `encAttestSlots`. -/
theorem computable_attestSlots_enclaveViews :
    ComputableInPolyTime AttestSlots.enclaveViews encAttestSlots
      (encList (encProd encBits encEnclaveView)) := by
  have : ComputableInPolyTime
      (fun p : List (List Bool × EnclaveRecord) => p.map fun e => (e.1, e.2.toView))
      (encList (encProd encBits encEnclaveRecord)) (encList (encProd encBits encEnclaveView)) :=
    ComputableInPolyTime.map (by realize_ppt [EnclaveRecord.toView])
  realize_ppt [AttestSlots.enclaveViews]

/-- Party `0`'s `AttestSlots.onHost checkEpoch` transition is computable in polynomial time on
`encAttestSlots`. -/
theorem computable_attestSlots_onHost (checkEpoch : Bool) :
    ComputableInPolyTime
      (fun x : (Option (List Bool × List Bool) × AttestSlots) × AttestInput =>
        x.1.2.onHost checkEpoch x.1.1 x.2)
      (encProd (encProd (encSilentOption encAttestPubKey) encAttestSlots) attestIOPort.query)
      (encProd (encSilentOption attestIOPort.reply) encAttestSlots) := by
  have hup : ComputableInPolyTime
      (fun p : (List Bool × EnclaveRecord) × List (List Bool × EnclaveRecord) =>
        upsertAssoc p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encEnclaveRecord) (encList (encProd encBits encEnclaveRecord)))
      (encList (encProd encBits encEnclaveRecord)) :=
    computable_upsertAssoc_enclaves.comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (List Bool × EnclaveRecord) × List (List Bool × EnclaveRecord) =>
          (⟨p.1.1, p.1.2, p.2⟩ : UpsertInput)) _ _)
  have hcont : ComputableInPolyTime
      (fun p : List SealedBlob × SealedBlob => p.1.contains p.2)
      (encProd (encList encSealedBlob) encSealedBlob) encBool :=
    ComputableInPolyTime.contains (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  change ComputableInPolyTime _
    (encProd (encProd (encSilentOption encAttestPubKey) encAttestSlots) encAttestInput)
    (encProd (encSilentOption encAttestOutput) encAttestSlots)
  refine (encAttestInput_elim_polyTime
    (g0 := fun p : (Option (List Bool × List Bool) × AttestSlots) × Unit =>
      p.1.2.onHost checkEpoch p.1.1 .keyGen)
    (g1 := fun p : (Option (List Bool × List Bool) × AttestSlots) × Unit =>
      p.1.2.onHost checkEpoch p.1.1 .pollParams)
    (g2 := fun p : (Option (List Bool × List Bool) × AttestSlots) × (List Bool × List Bool) =>
      p.1.2.onHost checkEpoch p.1.1 (.install p.2.1 p.2.2))
    (g3 := fun p : (Option (List Bool × List Bool) × AttestSlots) ×
        (List Bool × List Bool × List Bool) =>
      p.1.2.onHost checkEpoch p.1.1 (.attest p.2.1 p.2.2.1 p.2.2.2))
    (g4 := fun p : (Option (List Bool × List Bool) × AttestSlots) × Unit =>
      p.1.2.onHost checkEpoch p.1.1 .pollQuote)
    (g5 := fun p : (Option (List Bool × List Bool) × AttestSlots) × (List Bool × List Bool) =>
      p.1.2.onHost checkEpoch p.1.1 (.sealState p.2.1 p.2.2))
    (g6 := fun p : (Option (List Bool × List Bool) × AttestSlots) × (List Bool × SealedBlob) =>
      p.1.2.onHost checkEpoch p.1.1 (.unsealState p.2.1 p.2.2))
    (g7 := fun p : (Option (List Bool × List Bool) × AttestSlots) ×
        (List Bool × List Bool × QuoteClaim × List Bool) =>
      p.1.2.onHost checkEpoch p.1.1 (.verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (g8 := fun p : (Option (List Bool × List Bool) × AttestSlots) × Unit =>
      p.1.2.onHost checkEpoch p.1.1 .pollVerify)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals
    dsimp only [AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave]
    realize_ppt

/-- Party `1`'s `AttestSlots.onVerifier` transition is computable in polynomial time on
`encAttestSlots`. -/
theorem computable_attestSlots_onVerifier :
    ComputableInPolyTime (fun x : AttestSlots × AttestInput => x.1.onVerifier x.2)
      (encProd encAttestSlots attestIOPort.query)
      (encProd (encSilentOption attestIOPort.reply) encAttestSlots) := by
  change ComputableInPolyTime _ (encProd encAttestSlots encAttestInput)
    (encProd (encSilentOption encAttestOutput) encAttestSlots)
  refine (encAttestInput_elim_polyTime
    (g0 := fun p : AttestSlots × Unit => p.1.onVerifier .keyGen)
    (g1 := fun p : AttestSlots × Unit => p.1.onVerifier .pollParams)
    (g2 := fun p : AttestSlots × (List Bool × List Bool) => p.1.onVerifier (.install p.2.1 p.2.2))
    (g3 := fun p : AttestSlots × (List Bool × List Bool × List Bool) =>
      p.1.onVerifier (.attest p.2.1 p.2.2.1 p.2.2.2))
    (g4 := fun p : AttestSlots × Unit => p.1.onVerifier .pollQuote)
    (g5 := fun p : AttestSlots × (List Bool × List Bool) =>
      p.1.onVerifier (.sealState p.2.1 p.2.2))
    (g6 := fun p : AttestSlots × (List Bool × SealedBlob) =>
      p.1.onVerifier (.unsealState p.2.1 p.2.2))
    (g7 := fun p : AttestSlots × (List Bool × List Bool × QuoteClaim × List Bool) =>
      p.1.onVerifier (.verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (g8 := fun p : AttestSlots × Unit => p.1.onVerifier .pollVerify)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals
    dsimp only [AttestSlots.onVerifier]
    realize_ppt

end Cslib.Crypto.Protocols.UC.Attestation
