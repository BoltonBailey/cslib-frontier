/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Layout
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Word Ports and Binary Codecs for the Committed-AND Protocol

Defines injective binary encodings with total decoders and `WordPort` interfaces for the
committed-AND protocol `comAndProtocol` and ideal functionality `fHComAnd` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Protocol.lean`
(#1212, #5293, #11047), reusing the party and child `fHCom2` ports of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment/Ports.lean` (`hcomPartyPort`,
`hcom2BackPort`, `hcomAndPartyPort`, and `hcomAndBackPort`) without duplicate codecs.

## Model boundary

All encodings and the polynomial-time reply eliminator operate in this library's two-party,
pull-based, static-corruption word-port model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence to the interactive Turing machine UC
framework of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encComAndNetQ`, `Cslib.Crypto.Protocols.UC.comAndNetQDecoder`,
  `Cslib.Crypto.Protocols.UC.comAndNetQEquiv`: binary encoding, total decoder, and sum equivalence
  for `ComAndNetQ`.
* `Cslib.Crypto.Protocols.UC.encComAndNetR`, `Cslib.Crypto.Protocols.UC.comAndNetRDecoder`,
  `Cslib.Crypto.Protocols.UC.comAndNetREquiv`: binary encoding, total decoder, and sum equivalence
  for `ComAndNetR`.
* `Cslib.Crypto.Protocols.UC.comAndNetPort`: word port for `(ComAndNetQ, ComAndNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndFullNetPort`: word port for the unrouted protocol network
  `(ComAndFullNetQ, ComAndFullNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndRealNetPort`: word port for the routed real network
  `(RoutedNetQ 2 HComAndInput ComAndFullNetQ, RoutedNetR HComAndOutput ComAndFullNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndIdealNetPort`: word port for the routed ideal network
  `(RoutedNetQ 2 HComAndInput HComAndBackdoor, RoutedNetR HComAndOutput (Option HComAndOutput))`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_comAndIdealNetPort_reply_elim`: polynomial-time case
  eliminator with captured context over `comAndIdealNetPort.reply`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: universally composable security
  framework; the binary word-port codecs here are library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Binary codecs and word ports for `ComAnd` -/

/-- Tagged binary encoding, total decoder, and sum equivalence for `ComAndNetQ` proof messages,
charging slot indices in binary `encNat` and trailing challenge bitvectors unframed (`encBits`). -/
dec_inductive encComAndNetQ comAndNetQDecoder comAndNetQEquiv : ComAndNetQ where
  | readProof : (WordPort.finDecoder 2), Decoder.nat
  | sendChallenge : (WordPort.finDecoder 2), Decoder.nat, Decoder.nat, Decoder.nat
  | deliverChallenge : (WordPort.finDecoder 2), Decoder.nat, Decoder.bits
  | finishVerify : (WordPort.finDecoder 2), Decoder.nat

/-- Tagged binary encoding, total decoder, and sum equivalence for `ComAndNetR` proof replies. -/
dec_inductive encComAndNetR comAndNetRDecoder comAndNetREquiv : ComAndNetR where
  | proofAnn : (Decoder.option (Decoder.nat.pair Decoder.nat))
  | challenge : (Decoder.option Decoder.bits)
  | ack

/-- Total word port for the hybrid committed-AND proof network messages `(ComAndNetQ, ComAndNetR)`.
-/
@[reducible, expose] def comAndNetPort : WordPort ComAndNetQ ComAndNetR :=
  WordPort.ofDecoder comAndNetQDecoder comAndNetRDecoder

/-- Total word port for the unrouted real network `(ComAndFullNetQ, ComAndFullNetR)` of
`comAndProtocol`, combining `comAndNetPort` with the child `fHCom2` port
`WordPort.sum hcomPartyPort hcom2BackPort`. -/
@[reducible, expose] def comAndFullNetPort : WordPort ComAndFullNetQ ComAndFullNetR :=
  WordPort.sum comAndNetPort (WordPort.sum hcomPartyPort hcom2BackPort)

/-- Total word port for the statically routed real network of `comAndProtocol`, definitionally equal
to `Computational.outerNetPort hcomAndPartyPort comAndNetPort hcomPartyPort hcom2BackPort`. -/
@[reducible, expose] def comAndRealNetPort :
    WordPort (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  WordPort.sum hcomAndPartyPort comAndFullNetPort

/-- Total word port for the statically routed ideal network of `fHComAnd.toProtocol`. -/
@[reducible, expose] def comAndIdealNetPort :
    WordPort (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput)) :=
  WordPort.sum hcomAndPartyPort hcomAndBackPort

/-! ### Polynomial-time reply eliminator -/

/-- Eliminate a routed ideal-network reply alongside captured context `γ` in polynomial time over
`comAndIdealNetPort.reply`. -/
theorem computable_comAndIdealNetPort_reply_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fParty : γ → Option HComAndOutput → δ}
    {fBack : γ → Option HComAndOutput → δ}
    (hParty : ComputableInPolyTime (fun p : γ × Option HComAndOutput => fParty p.1 p.2)
      (encProd eg hcomAndPartyPort.reply) ed)
    (hBack : ComputableInPolyTime (fun p : γ × Option HComAndOutput => fBack p.1 p.2)
      (encProd eg hcomAndBackPort.reply) ed) :
    ComputableInPolyTime
      (fun p : γ × RoutedNetR HComAndOutput (Option HComAndOutput) => match p.2 with
        | .inl r => fParty p.1 r
        | .inr r => fBack p.1 r)
      (encProd eg comAndIdealNetPort.reply) ed := by
  have hAll := ComputableInPolyTime.sumElimSnd (left := fParty) (right := fBack) hParty hBack
  refine hAll.of_enc_eq fun p => ?_
  rcases p with ⟨_, _ | _⟩ <;> rfl

end Cslib.Crypto.Protocols.UC

end
