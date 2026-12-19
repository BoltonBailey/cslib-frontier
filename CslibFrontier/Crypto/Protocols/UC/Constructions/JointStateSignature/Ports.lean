/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports

/-!
# Word interfaces of the joint-state signature protocol

The strict polynomial-time predicates of this library's UC development
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) and its computational notion of emulation
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) speak about machines through binary
presentations of their ports (`Cslib.Crypto.Protocols.UC.WordPort`). This module supplies these
presentations for the joint-state signature protocol `jucSigProtocol m` and for the multi-session
signature functionality `fsig.multiSession (Fin m)` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`, after
[CanettiRabin2003] in the execution model of [Canetti2020].

Nothing that the library already encodes is encoded again. Inputs, outputs and backdoor messages
of a session are those of `fsig` and use `sigIOPort`, `sigBackPort` and `sigIdealNetPort`. A
session index is written as `WordPort.party` writes a party index: in unary, framed, in front of
the message; an arbitrary word decodes to an index modulo the number `m` of sessions, which is why
every port asks for `[NeZero m]`. The scheduling queries of the protocol carry no payload beyond
their indices. All decoders are total.

This is a presentation layer only. It is used by the polynomial-time certificate of the simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Certificates.lean`. The
number of sessions is fixed, corruption is static and messages are pulled (#8377); polynomial
time is measured on these word interfaces (#5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucPartyPort`: the party interface of the protocol and of the
  multi-session functionality, for the two parties; `Cslib.Crypto.Protocols.UC.jucIOPort` is the
  interface of one party.
* `Cslib.Crypto.Protocols.UC.jucTickPort`, `Cslib.Crypto.Protocols.UC.jucRealNetPort`: the
  scheduling queries of the protocol, and its network port behind static-corruption routing.
* `Cslib.Crypto.Protocols.UC.jucBackPort`, `Cslib.Crypto.Protocols.UC.jucIdealNetPort`: the
  backdoor of the multi-session functionality, alone and behind static-corruption routing.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model of this library is a construction of its own.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- The word port of the party interface of `jucSigProtocol m` and of `fsig.multiSession (Fin m)`
for one party: an input of `fsig` tagged by its session, and an output of `fsig`. The input is
read as the pair of its session and the input of `fsig`. The session index is written as
`WordPort.party` writes a party index, in unary and framed, in front of the word of `sigIOPort`,
and an arbitrary word decodes to an index modulo `m`. -/
def jucIOPort (m : ℕ) [NeZero m] : WordPort (SubSessionInput (Fin m) SigInput) SigOutput :=
  .ofDecoder
    ((WordPort.party (n := m) sigIOPort).queryDecoder.mapEquiv
      (port_equiv% (SubSessionInput (Fin m) SigInput ≃ Fin m × SigInput)
        | ⟨j, x⟩ <=> (j, x)))
    sigIOPort.replyDecoder

/-- The word port of the party interface for the signer `0` and the verifier `1`: an input to a
session with the index of its party, and an optional output. -/
abbrev jucPartyPort (m : ℕ) [NeZero m] :
    WordPort (Fin 2 × SubSessionInput (Fin m) SigInput) (Option SigOutput) :=
  WordPort.party (jucIOPort m)

/-- The word port of the scheduling queries `JucNetQ m` of the joint-state protocol. A query is
read as a sum with one summand per constructor: `key j` is the session `j`, and `submit i j` is
the party `i` with the session `j`. Each session is paired with `()`, the payload of a query that
carries none, whose word is empty. The session index is written as `WordPort.party` writes a party
index, and the party of `submit i j` is written by `WordPort.party` in front of it. The reply is
`()`. -/
def jucTickPort (m : ℕ) [NeZero m] : WordPort (JucNetQ m) Unit :=
  let session := WordPort.party (n := m) (WordPort.ofDecoder .unit .unit)
  .ofDecoder
    ((Decoder.sum session.queryDecoder (WordPort.party (n := 2) session).queryDecoder).mapEquiv
      (port_equiv% (JucNetQ m ≃ (Fin m × Unit) ⊕ (Fin 2 × (Fin m × Unit)))
        | .key j <=> .inl (j, ())
        | .submit i j <=> .inr (i, j, ())))
    .unit

/-- The word port of the network port of `jucSigProtocol m` behind static-corruption routing: an
input of a corrupted party to a session, a scheduling query, or a routed network query of the
shared copy of `fsig` (`sigIdealNetPort`). -/
abbrev jucRealNetPort (m : ℕ) [NeZero m] : WordPort (JucRoutedQ m) JucRoutedR :=
  WordPort.sum (jucPartyPort m) (WordPort.sum (jucTickPort m) sigIdealNetPort)

/-- The word port of the backdoor of `fsig.multiSession (Fin m)`: a backdoor query of `fsig`
tagged by the session of the copy that it addresses, and a backdoor reply of `fsig`. The query is
read as the pair of its session and the query of `fsig`, and the session index is written as
`WordPort.party` writes a party index, in front of the word of `sigBackPort`. -/
def jucBackPort (m : ℕ) [NeZero m] : WordPort (SubSessionBackdoor (Fin m) SigBackQ) SigBackR :=
  .ofDecoder
    ((WordPort.party (n := m) sigBackPort).queryDecoder.mapEquiv
      (port_equiv% (SubSessionBackdoor (Fin m) SigBackQ ≃ Fin m × SigBackQ)
        | ⟨j, b⟩ <=> (j, b)))
    sigBackPort.replyDecoder

/-- The word port of the network port of `fsig.multiSession (Fin m)` behind static-corruption
routing: an input of a corrupted party to a session, or a backdoor query to the copy of a
session. -/
abbrev jucIdealNetPort (m : ℕ) [NeZero m] :
    WordPort (JucIdealQ m) (RoutedNetR SigOutput SigBackR) :=
  WordPort.sum (jucPartyPort m) (jucBackPort m)

/-! ### Port word-length equations -/

/-- Party-port replies on `jucPartyPort` have the same length as on `sigPartyPort`. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucPartyPort_reply (m : ℕ) [NeZero m] (o : Option SigOutput) :
    ((jucPartyPort m).reply o).length = (sigPartyPort.reply o).length := rfl

/-- Party replies on `jucRealNetPort` add a 1-bit routing tag. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucRealNetPort_reply_inl (m : ℕ) [NeZero m] (o : Option SigOutput) :
    ((jucRealNetPort m).reply (.inl o)).length = (sigPartyPort.reply o).length + 1 := rfl

/-- Scheduling tick replies on `jucRealNetPort` have length 2. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucRealNetPort_reply_tick (m : ℕ) [NeZero m] :
    ((jucRealNetPort m).reply (.inr (.inl ()))).length = 2 := rfl

/-- Shared-functionality replies on `jucRealNetPort` add a 2-bit routing tag. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucRealNetPort_reply_inr_inr (m : ℕ) [NeZero m]
    (r : RoutedNetR SigOutput SigBackR) :
    ((jucRealNetPort m).reply (.inr (.inr r))).length = (sigIdealNetPort.reply r).length + 2 := rfl

/-- Shared-functionality queries on `jucRealNetPort` add a 2-bit routing tag. -/
@[simp, scoped grind =, juc_simps]
theorem length_jucRealNetPort_query_inr_inr (m : ℕ) [NeZero m]
    (q : RoutedNetQ 2 SigInput SigBackQ) :
    ((jucRealNetPort m).query (.inr (.inr q))).length = (sigIdealNetPort.query q).length + 2 := rfl

attribute [juc_simps]
  length_sigPartyPort_reply_none
  length_sigPartyPort_reply_some
  length_sigIOPort_reply_key
  length_sigIOPort_reply_signature
  length_sigIOPort_reply_verified
  length_sigRealNetPort_reply_inl
  length_sigRealNetPort_reply_inr
  length_sigIdealNetPort_reply_inl

end Cslib.Crypto.Protocols.UC
