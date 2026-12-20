/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.RealizePPT

/-!
# Word interfaces of the signature functionality and the signature protocol

The strict polynomial-time predicates of this library's UC development
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) and its computational notion of emulation
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) speak about machines through binary
presentations of their ports (`Cslib.Crypto.Protocols.UC.WordPort`). This module supplies these
presentations for the ideal signature functionality `fsig` and for the signature protocol
`sigProtocol` of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`.

Each of the five interface types (`SigInput`, `SigOutput`, `SigNetQ`, `SigBackQ`, `SigBackR`) is
declared via `dec_inductive`, presenting it as a right-nested sum with one summand per constructor
in declaration order and encoding the sum with `Turing.MultiTapeTM.encSum`. A word therefore starts
with the tag of the constructor (one `true` bit per skipped constructor, then a `false` bit unless
the constructor is the last), followed by the fields, all but the last one framed. The decoders
are total: every word decodes to some value.

This is a presentation layer only. It is used by the polynomial-time certificate of the simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Certificates.lean`. The
computational realization (`sig_emulatesOn`, `sig_dummy_witness`) and EUF-CMA converse
(`eufCma_of_emulatesOn`) are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Converse.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigIOPort`, `Cslib.Crypto.Protocols.UC.sigPartyPort`: the party
  interface, for one party and for the two parties.
* `Cslib.Crypto.Protocols.UC.sigTickPort`, `Cslib.Crypto.Protocols.UC.sigRealNetPort`: the
  network port of `sigProtocol`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.sigBackPort`, `Cslib.Crypto.Protocols.UC.sigIdealNetPort`: the
  backdoor of `fsig`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.encSigVerifyTriple`: framed triple encoding of a verification
  request `(pk, msg, sig)`.
* `Cslib.Crypto.Protocols.UC.encSigSlots`, `Cslib.Crypto.Protocols.UC.sigSlotsDecoder`: the
  framed tuple encoding and total decoder of the protocol slots `SigSlots`.
* `Cslib.Crypto.Protocols.UC.signRequest`, `Cslib.Crypto.Protocols.UC.verifyRequest`: extractors
  for pending signing and verification requests from routed backdoor replies.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_sigBackREquiv`: the sum-presentation conversion of
  `SigBackR` is polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_signRequest`,
  `Cslib.Crypto.Protocols.UC.computable_verifyRequest`: extracting pending signing and
  verification requests from routed backdoor replies is polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_sigSlots_onSigner`,
  `Cslib.Crypto.Protocols.UC.computable_sigSlots_onVerifier`: the party slot transitions of
  `fsig` and `sigProtocol` are polynomial time on `encSigSlots`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Section 2.2: the signature
  functionality (Section 2.3 treats CMA equivalence).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model of this library is a construction of its own.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Sum presentations, encodings, and total decoders -/

/-- Right-nested sum encoding of `SigInput` in constructor order. -/
dec_inductive encSigInput decSigInput sigInputEquiv : SigInput where
  | keyGen
  | pollKey
  | sign : Decoder.bits
  | pollSign
  | verify : Decoder.bits, Decoder.bits, Decoder.bits
  | pollVerify

/-- Right-nested sum encoding of `SigOutput` in constructor order. -/
dec_inductive encSigOutput decSigOutput sigOutputEquiv : SigOutput where
  | key : Decoder.bits
  | signature : Decoder.bits
  | verified : Decoder.bool

/-- Right-nested sum encoding of `SigNetQ` in constructor order. -/
dec_inductive encSigNetQ decSigNetQ sigNetQEquiv : SigNetQ where
  | tickKeyGen
  | tickSign
  | tickVerify

/-- Right-nested sum encoding of `SigBackQ` in constructor order. -/
dec_inductive encSigBackQ decSigBackQ sigBackQEquiv : SigBackQ where
  | pollKeyGen
  | deliverKeyGen : Decoder.bits
  | pollSign
  | deliverSign : Decoder.bits
  | pollVerify
  | deliverVerify : Decoder.bool

/-- Right-nested sum encoding of `SigBackR` in constructor order. -/
dec_inductive encSigBackR decSigBackR sigBackREquiv : SigBackR where
  | keyGenPending : Decoder.bool
  | signPending : (Decoder.option Decoder.bits)
  | verifyPending : (Decoder.option (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))
  | ack

/-! ### Ports -/

/-- Framed triple encoding of a signature verification request `(pk, msg, sig)`: the public key
`pk` (framed), followed by the message `msg` (framed), followed by the signature `sig` (unframed
tail). -/
abbrev encSigVerifyTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- The word port of the party interface of `fsig` and `sigProtocol` for one party: inputs
`SigInput` and outputs `SigOutput`, each encoded as its sum presentation. -/
def sigIOPort : WordPort SigInput SigOutput := .ofDecoder decSigInput decSigOutput

/-- The word port of the party interface for the signer `0` and the verifier `1`: an input with
the index of its party, and an optional output. -/
abbrev sigPartyPort : WordPort (Fin 2 × SigInput) (Option SigOutput) := WordPort.party sigIOPort

/-- The word port of the network port of `sigProtocol`: the scheduling queries `SigNetQ`, with
the reply `()`. -/
def sigTickPort : WordPort SigNetQ Unit := .ofDecoder decSigNetQ .unit

/-- The word port of the network port of `sigProtocol` behind static-corruption routing: an input
of a corrupted party or a scheduling query. -/
abbrev sigRealNetPort : WordPort (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  WordPort.sum sigPartyPort sigTickPort

/-- The word port of the backdoor of `fsig`: queries `SigBackQ` and replies `SigBackR`, each
encoded as its sum presentation. -/
def sigBackPort : WordPort SigBackQ SigBackR := .ofDecoder decSigBackQ decSigBackR

/-- The word port of the network port of `fsig` behind static-corruption routing: an input of a
corrupted party or a backdoor query. -/
abbrev sigIdealNetPort :
    WordPort (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) :=
  WordPort.sum sigPartyPort sigBackPort

/-! ### Port word-length equations -/

/-- Party-port reply length on `none` is `0`. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigPartyPort_reply_none : (sigPartyPort.reply none).length = 0 := rfl

/-- Party-port reply length on `some out` adds one option-tag bit. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigPartyPort_reply_some (out : SigOutput) :
    (sigPartyPort.reply (some out)).length = (sigIOPort.reply out).length + 1 := rfl

/-- IO-port reply length on `.key pk` is `pk.length + 1`. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigIOPort_reply_key (pk : List Bool) :
    (sigIOPort.reply (.key pk)).length = pk.length + 1 := rfl

/-- IO-port reply length on `.signature sig` is `sig.length + 2`. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigIOPort_reply_signature (sig : List Bool) :
    (sigIOPort.reply (.signature sig)).length = sig.length + 2 := rfl

/-- IO-port reply length on `.verified ok` is `3`. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigIOPort_reply_verified (ok : Bool) :
    (sigIOPort.reply (.verified ok)).length = 3 := by
  cases ok <;> rfl

/-- Party replies on `sigRealNetPort` add a 1-bit routing tag. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigRealNetPort_reply_inl (o : Option SigOutput) :
    (sigRealNetPort.reply (.inl o)).length = (sigPartyPort.reply o).length + 1 := rfl

/-- Real network tick reply length on `sigRealNetPort` is `1`. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigRealNetPort_reply_inr : (sigRealNetPort.reply (.inr ())).length = 1 := rfl

/-- Party replies on `sigIdealNetPort` add a 1-bit routing tag. -/
@[scoped grind =, uc_sig_simps]
theorem length_sigIdealNetPort_reply_inl (o : Option SigOutput) :
    (sigIdealNetPort.reply (.inl o)).length = (sigPartyPort.reply o).length + 1 := rfl

/-- Backdoor replies on `sigIdealNetPort` add a 1-bit routing tag. -/
@[uc_sig_simps]
theorem length_sigIdealNetPort_reply_inr (r : SigBackR) :
    (sigIdealNetPort.reply (.inr r)).length = (sigBackPort.reply r).length + 1 := rfl

/-- Encoded per-party input length is at most the encoded two-party query length. -/
theorem length_sigIOPort_query_le_party (q : Fin 2 × SigInput) :
    (sigIOPort.query q.2).length ≤ (sigPartyPort.query q).length := by
  have h : (sigPartyPort.query q).length =
      2 * (encFinEnum (Fin 2) q.1).length + 1 + (sigIOPort.query q.2).length :=
    length_encProd _ _ q
  omega

/-! ### Slot state encoding and decoder -/

/-- The framed tuple encoding of the protocol slots `SigSlots` in declaration order:
`keyGenPending` (Boolean, framed), `pendingSign` (optional bits, framed), `sigOut` (optional bits,
framed), `pendingVerify` (optional triple of bits, framed), and `verifyOut` (optional Boolean). -/
dec_structure encSigSlots sigSlotsDecoder : SigSlots where
  keyGenPending : Decoder.bool,
  pendingSign : (Decoder.option Decoder.bits),
  sigOut : (Decoder.option Decoder.bits),
  pendingVerify : (Decoder.option (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))),
  verifyOut : (Decoder.option Decoder.bool)

/-- Converting `SigBackR` to its sum presentation is polynomial time against
`sigBackPort.reply`. -/
theorem computable_sigBackREquiv :
    ComputableInPolyTime (sigBackREquiv : SigBackR → _) sigBackPort.reply
      (encSum encBool (encSum (encSilentOption encBits)
        (encSum (encSilentOption encSigVerifyTriple) encUnit))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Backdoor reply extractors and slot transitions -/

/-- The message that a routed backdoor reply reports as waiting for a signature, if any. -/
@[uc_sig_simps] def signRequest : RoutedNetR SigOutput SigBackR → Option (List Bool)
  | .inr (.signPending msg) => msg
  | _ => none

/-- The verification request that a routed backdoor reply reports as unanswered, if any. -/
@[uc_sig_simps] def verifyRequest :
    RoutedNetR SigOutput SigBackR → Option (List Bool × List Bool × List Bool)
  | .inr (.verifyPending req) => req
  | _ => none

/-- Extracting a pending signing request from a routed backdoor reply is polynomial time. -/
theorem computable_signRequest :
    ComputableInPolyTime signRequest sigIdealNetPort.reply (encSilentOption encBits) :=
  (by realize_ppt [sigIdealNetPort, WordPort.sum, sigBackPort, WordPort.ofDecoder] :
    ComputableInPolyTime
      (Sum.elim (fun _ => none) fun r => (encSigBackR_signPending_payload? r).getD none)
      sigIdealNetPort.reply (encSilentOption encBits)).of_enc_eq
    fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

/-- Extracting a pending verification request from a routed backdoor reply is polynomial time. -/
theorem computable_verifyRequest :
    ComputableInPolyTime verifyRequest sigIdealNetPort.reply
      (encSilentOption encSigVerifyTriple) :=
  (by realize_ppt [sigIdealNetPort, WordPort.sum, sigBackPort, WordPort.ofDecoder] :
    ComputableInPolyTime
      (Sum.elim (fun _ => none) fun r => (encSigBackR_verifyPending_payload? r).getD none)
      sigIdealNetPort.reply (encSilentOption encSigVerifyTriple)).of_enc_eq
    fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

/-- The signer's slot transition `SigSlots.onSigner` is polynomial time on `encSigSlots`. -/
theorem computable_sigSlots_onSigner :
    ComputableInPolyTime
      (fun x : (SigSlots × Option (List Bool)) × SigInput => x.1.1.onSigner x.1.2 x.2)
      (encProd (encProd encSigSlots (encSilentOption encBits)) sigIOPort.query)
      (encProd (encSilentOption sigIOPort.reply) encSigSlots) := by
  change ComputableInPolyTime _
    (encProd (encProd encSigSlots (encSilentOption encBits)) encSigInput)
    (encProd (encSilentOption encSigOutput) encSigSlots)
  refine (encSigInput_elim_polyTime
    (g0 := fun p : (SigSlots × Option (List Bool)) × Unit => p.1.1.onSigner p.1.2 .keyGen)
    (g1 := fun p => p.1.1.onSigner p.1.2 .pollKey)
    (g2 := fun p => p.1.1.onSigner p.1.2 (.sign p.2))
    (g3 := fun p => p.1.1.onSigner p.1.2 .pollSign)
    (g4 := fun p => p.1.1.onSigner p.1.2 (.verify p.2.1 p.2.2.1 p.2.2.2))
    (g5 := fun p => p.1.1.onSigner p.1.2 .pollVerify)
    ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals realize_ppt [SigSlots.onSigner]

/-- The verifier's slot transition `SigSlots.onVerifier` is polynomial time on `encSigSlots`. -/
theorem computable_sigSlots_onVerifier :
    ComputableInPolyTime (fun x : SigSlots × SigInput => x.1.onVerifier x.2)
      (encProd encSigSlots sigIOPort.query) (encProd (encSilentOption sigIOPort.reply)
        encSigSlots) := by
  change ComputableInPolyTime _ (encProd encSigSlots encSigInput)
    (encProd (encSilentOption encSigOutput) encSigSlots)
  refine (encSigInput_elim_polyTime
    (g0 := fun p : SigSlots × Unit => p.1.onVerifier .keyGen)
    (g1 := fun p => p.1.onVerifier .pollKey)
    (g2 := fun p => p.1.onVerifier (.sign p.2))
    (g3 := fun p => p.1.onVerifier .pollSign)
    (g4 := fun p => p.1.onVerifier (.verify p.2.1 p.2.2.1 p.2.2.2))
    (g5 := fun p => p.1.onVerifier .pollVerify)
    ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  all_goals realize_ppt [SigSlots.onVerifier]

end Cslib.Crypto.Protocols.UC
