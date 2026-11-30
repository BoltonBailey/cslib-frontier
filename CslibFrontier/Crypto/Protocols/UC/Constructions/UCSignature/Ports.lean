/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Word interfaces of the signature functionality and the signature protocol

The strict polynomial-time predicates of this library's UC development
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) and its computational notion of emulation
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) speak about machines through binary
presentations of their ports (`Cslib.Crypto.Protocols.UC.WordPort`). This module supplies these
presentations for the ideal signature functionality `fsig` and for the signature protocol
`sigProtocol` of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`.

Each of the five interface types (`SigInput`, `SigOutput`, `SigNetQ`, `SigBackQ`, `SigBackR`) is
presented as a sum with one summand per constructor, in declaration order, through an explicit
equivalence, and the sum is encoded with `Turing.MultiTapeTM.encSum`. A word therefore starts
with the tag of the constructor (one `true` bit per skipped constructor, then a `false` bit unless
the constructor is the last), followed by the fields, all but the last one framed. The decoders
are total: every word decodes to some value.

This is a presentation layer only. It is used by the polynomial-time certificate of the simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Certificates.lean`. The statement
that `sigProtocol` realizes `fsig` for an unforgeable scheme and its converse are not proved here;
they are tracked in #6043, #5293 and #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigIOPort`, `Cslib.Crypto.Protocols.UC.sigPartyPort`: the party
  interface, for one party and for the two parties.
* `Cslib.Crypto.Protocols.UC.sigTickPort`, `Cslib.Crypto.Protocols.UC.sigRealNetPort`: the
  network port of `sigProtocol`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.sigBackPort`, `Cslib.Crypto.Protocols.UC.sigIdealNetPort`: the
  backdoor of `fsig`, alone and behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.encSigSlots`, `Cslib.Crypto.Protocols.UC.sigSlotsDecoder`: the
  framed tuple encoding and total decoder of the protocol slots `SigSlots`.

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

/-! ### Sum presentations -/

/-- Party inputs as a sum with one summand per constructor of `SigInput`. -/
def sigInputEquiv :
    SigInput ≃ Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool × List Bool) ⊕ Unit where
  toFun
    | .keyGen => .inl ()
    | .pollKey => .inr (.inl ())
    | .sign msg => .inr (.inr (.inl msg))
    | .pollSign => .inr (.inr (.inr (.inl ())))
    | .verify pk msg sig => .inr (.inr (.inr (.inr (.inl (pk, msg, sig)))))
    | .pollVerify => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl _ => .keyGen
    | .inr (.inl _) => .pollKey
    | .inr (.inr (.inl msg)) => .sign msg
    | .inr (.inr (.inr (.inl _))) => .pollSign
    | .inr (.inr (.inr (.inr (.inl (pk, msg, sig))))) => .verify pk msg sig
    | .inr (.inr (.inr (.inr (.inr _)))) => .pollVerify
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;> rfl

/-- Party outputs as a sum with one summand per constructor of `SigOutput`. -/
def sigOutputEquiv : SigOutput ≃ List Bool ⊕ List Bool ⊕ Bool where
  toFun
    | .key pk => .inl pk
    | .signature sig => .inr (.inl sig)
    | .verified ok => .inr (.inr ok)
  invFun
    | .inl pk => .key pk
    | .inr (.inl sig) => .signature sig
    | .inr (.inr ok) => .verified ok
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

/-- Scheduling queries as a sum with one summand per constructor of `SigNetQ`. -/
def sigNetQEquiv : SigNetQ ≃ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .tickKeyGen => .inl ()
    | .tickSign => .inr (.inl ())
    | .tickVerify => .inr (.inr ())
  invFun
    | .inl _ => .tickKeyGen
    | .inr (.inl _) => .tickSign
    | .inr (.inr _) => .tickVerify
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ <;> rfl

/-- Backdoor queries as a sum with one summand per constructor of `SigBackQ`. -/
def sigBackQEquiv : SigBackQ ≃ Unit ⊕ List Bool ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ Bool where
  toFun
    | .pollKeyGen => .inl ()
    | .deliverKeyGen pk => .inr (.inl pk)
    | .pollSign => .inr (.inr (.inl ()))
    | .deliverSign sig => .inr (.inr (.inr (.inl sig)))
    | .pollVerify => .inr (.inr (.inr (.inr (.inl ()))))
    | .deliverVerify ok => .inr (.inr (.inr (.inr (.inr ok))))
  invFun
    | .inl _ => .pollKeyGen
    | .inr (.inl pk) => .deliverKeyGen pk
    | .inr (.inr (.inl _)) => .pollSign
    | .inr (.inr (.inr (.inl sig))) => .deliverSign sig
    | .inr (.inr (.inr (.inr (.inl _)))) => .pollVerify
    | .inr (.inr (.inr (.inr (.inr ok)))) => .deliverVerify ok
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ | _ | _ <;> rfl

/-- Backdoor replies as a sum with one summand per constructor of `SigBackR`. -/
def sigBackREquiv :
    SigBackR ≃ Bool ⊕ Option (List Bool) ⊕ Option (List Bool × List Bool × List Bool) ⊕ Unit where
  toFun
    | .keyGenPending pending => .inl pending
    | .signPending msg => .inr (.inl msg)
    | .verifyPending req => .inr (.inr (.inl req))
    | .ack => .inr (.inr (.inr ()))
  invFun
    | .inl pending => .keyGenPending pending
    | .inr (.inl msg) => .signPending msg
    | .inr (.inr (.inl req)) => .verifyPending req
    | .inr (.inr (.inr _)) => .ack
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ <;> rfl

/-! ### Ports -/

/-- The word port of the party interface of `fsig` and `sigProtocol` for one party: inputs
`SigInput` and outputs `SigOutput`, each encoded as its sum presentation. -/
def sigIOPort : WordPort SigInput SigOutput where
  query := sigInputEquiv.toEmbedding.trans
    (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
      (encSum (encPair encBits (encPair encBits encBits)) encUnit)))))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.sum
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))
        Decoder.unit))))).map sigInputEquiv.symm sigInputEquiv sigInputEquiv.symm_apply_apply
      (fun _ => by simp)
  reply := sigOutputEquiv.toEmbedding.trans (encSum encBits (encSum encBits encBool))
  replyDecoder :=
    (Decoder.sum Decoder.bits (Decoder.sum Decoder.bits Decoder.bool)).map
      sigOutputEquiv.symm sigOutputEquiv sigOutputEquiv.symm_apply_apply (fun _ => by simp)

/-- The word port of the party interface for the signer `0` and the verifier `1`: an input with
the index of its party, and an optional output. -/
abbrev sigPartyPort : WordPort (Fin 2 × SigInput) (Option SigOutput) := WordPort.party sigIOPort

/-- The word port of the network port of `sigProtocol`: the scheduling queries `SigNetQ`, with
the reply `()`. -/
def sigTickPort : WordPort SigNetQ Unit where
  query := sigNetQEquiv.toEmbedding.trans (encSum encUnit (encSum encUnit encUnit))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit Decoder.unit)).map
      sigNetQEquiv.symm sigNetQEquiv sigNetQEquiv.symm_apply_apply (fun _ => by simp)
  reply := encUnit
  replyDecoder := Decoder.unit

/-- The word port of the network port of `sigProtocol` behind static-corruption routing: an input
of a corrupted party or a scheduling query. -/
abbrev sigRealNetPort : WordPort (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  WordPort.sum sigPartyPort sigTickPort

/-- The word port of the backdoor of `fsig`: queries `SigBackQ` and replies `SigBackR`, each
encoded as its sum presentation. -/
def sigBackPort : WordPort SigBackQ SigBackR where
  query := sigBackQEquiv.toEmbedding.trans
    (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits (encSum encUnit encBool)))))
  queryDecoder :=
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits (Decoder.sum Decoder.unit
      (Decoder.sum Decoder.bits (Decoder.sum Decoder.unit Decoder.bool))))).map
      sigBackQEquiv.symm sigBackQEquiv sigBackQEquiv.symm_apply_apply (fun _ => by simp)
  reply := sigBackREquiv.toEmbedding.trans
    (encSum encBool (encSum (encOption encBits)
      (encSum (encOption (encPair encBits (encPair encBits encBits))) encUnit)))
  replyDecoder :=
    (Decoder.sum Decoder.bool (Decoder.sum (Decoder.option Decoder.bits)
      (Decoder.sum (Decoder.option
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))
        Decoder.unit))).map
      sigBackREquiv.symm sigBackREquiv sigBackREquiv.symm_apply_apply (fun _ => by simp)

/-- The word port of the network port of `fsig` behind static-corruption routing: an input of a
corrupted party or a backdoor query. -/
abbrev sigIdealNetPort :
    WordPort (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) :=
  WordPort.sum sigPartyPort sigBackPort

/-! ### Slot state encoding and decoder -/

/-- The framed tuple encoding of the protocol slots `SigSlots` in declaration order:
`keyGenPending` (Boolean, framed), `pendingSign` (optional bits, framed), `sigOut` (optional bits,
framed), `pendingVerify` (optional triple of bits, framed), and `verifyOut` (optional Boolean). -/
enc_structure encSigSlots : SigSlots where
  keyGenPending : encBool,
  pendingSign : (encOption encBits),
  sigOut : (encOption encBits),
  pendingVerify : (encOption (encPair encBits (encPair encBits encBits))),
  verifyOut : (encOption encBool)

/-- Total decoder for `encSigSlots`, decoding each framed slot component in declaration order. -/
def sigSlotsDecoder : Decoder encSigSlots :=
  (Decoder.bool.pair ((Decoder.option Decoder.bits).pair ((Decoder.option Decoder.bits).pair
    ((Decoder.option (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).pair
      (Decoder.option Decoder.bool))))).map
    (fun (keyGenPending, pendingSign, sigOut, pendingVerify, verifyOut) =>
      { keyGenPending, pendingSign, sigOut, pendingVerify, verifyOut })
    (fun s => (s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut))
    (fun _ => rfl) fun _ => rfl

end Cslib.Crypto.Protocols.UC
