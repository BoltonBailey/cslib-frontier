/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Certified binary word ports for ideal 1-out-of-2 oblivious transfer (`fot`)

Total, polynomial-time-decodable binary `WordPort` presentations, codecs, message-parametric
equivalences, and finiteness witnesses for the ideal 1-out-of-2 oblivious transfer functionality
`Cslib.Crypto.Protocols.UC.fot` (`CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`) in
this library's static-corruption, two-party, pull-based word model (#1212, #5293, #8377; no
equivalence with polynomial-time ITM UC [Canetti2020] is claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encOTBoolMsgs`, `Cslib.Crypto.Protocols.UC.otBoolMsgsDecoder`,
  `Cslib.Crypto.Protocols.UC.encOTStatus`, `Cslib.Crypto.Protocols.UC.otStatusDecoder`: binary
  encodings and total polynomial-time decoders for `OTMessages Bool` and `OTStatus`.
* `Cslib.Crypto.Protocols.UC.otInputEquiv`, `Cslib.Crypto.Protocols.UC.otOutputEquiv`,
  `Cslib.Crypto.Protocols.UC.otBackdoorEquiv`, `Cslib.Crypto.Protocols.UC.otBackdoorReplyEquiv`:
  message-parametric party and backdoor payload equivalences for `fot`.
* `Cslib.Crypto.Protocols.UC.fotBoolPartyPort`, `Cslib.Crypto.Protocols.UC.fotBoolBackPort`,
  `Cslib.Crypto.Protocols.UC.fotBoolIdealNetPort`: two-party, backdoor, and statically routed
  ideal network word ports for `fot Bool`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.finite_otInputBool`, `Cslib.Crypto.Protocols.UC.finite_otOutputBool`,
  `Cslib.Crypto.Protocols.UC.finite_otStatus`,
  `Cslib.Crypto.Protocols.UC.finite_otBackdoorReply`: finiteness witnesses for `fot Bool` port
  types.

## Main results

* `Cslib.Crypto.Protocols.UC.length_fotBoolPartyPort_reply_le`: every encoded reply of
  `fotBoolPartyPort` has at most `3` bits.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Codecs and total decoders for `fot` wire records -/

/-- Binary encoding and total polynomial-time decoder for `OTMessages Bool` as `(m₀, m₁)` via
`encProd encBool encBool`. -/
dec_structure encOTBoolMsgs otBoolMsgsDecoder : OTMessages Bool where
  m₀ : Decoder.bool, m₁ : Decoder.bool

/-- Binary encoding and total polynomial-time decoder for `OTStatus` as four framed/unframed
bits. -/
dec_structure encOTStatus otStatusDecoder : OTStatus where
  senderReady : Decoder.bool, receiverReady : Decoder.bool,
  delivered : Decoder.bool, aborted : Decoder.bool

/-! ### Shared port equivalences and finiteness witnesses for `fot` -/

/-- Message-parametric equivalence between `OTInput M` and `OTMessages M ⊕ Option Bool`
(`send msgs ↦ .inl msgs`, `choose b ↦ .inr (some b)`, `query ↦ .inr none`). -/
@[expose] def otInputEquiv (M : Type) : OTInput M ≃ OTMessages M ⊕ Option Bool :=
  port_equiv% (OTInput M ≃ OTMessages M ⊕ Option Bool)
    | .send msgs <=> .inl msgs
    | .choose b <=> .inr (some b)
    | .query <=> .inr none

/-- Message-parametric equivalence between `OTOutput M` and `Option M`
(`delivered msg ↦ some msg`, `aborted ↦ none`). -/
@[expose] def otOutputEquiv (M : Type) : OTOutput M ≃ Option M :=
  port_equiv% (OTOutput M ≃ Option M)
    | .delivered msg <=> some msg
    | .aborted <=> none

/-- Equivalence between `OTBackdoor` and `Option Bool` (`query ↦ none`, `deliver ↦ some false`,
`abort ↦ some true`). -/
@[expose] port_equiv otBackdoorEquiv : OTBackdoor ≃ Option Bool where
  | .query <=> none
  | .deliver <=> some false
  | .abort <=> some true

/-- Equivalence between `OTBackdoorReply` and `Option OTStatus` (`ack ↦ none`,
`status st ↦ some st`). -/
@[expose] port_equiv otBackdoorReplyEquiv : OTBackdoorReply ≃ Option OTStatus where
  | .ack <=> none
  | .status st <=> some st

private theorem finite_otMessagesBool : Finite (OTMessages Bool) :=
  Finite.of_equiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun m => (m.m₀, m.m₁),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }

/-- Finiteness witness for `OTInput Bool`. -/
theorem finite_otInputBool : Finite (OTInput Bool) := by
  have := finite_otMessagesBool
  exact Finite.of_equiv _ (otInputEquiv Bool).symm

/-- Finiteness witness for `OTOutput Bool`. -/
theorem finite_otOutputBool : Finite (OTOutput Bool) :=
  Finite.of_equiv _ (otOutputEquiv Bool).symm

/-- Finiteness witness for `OTStatus`. -/
theorem finite_otStatus : Finite OTStatus :=
  Finite.of_equiv (Bool × Bool × Bool × Bool)
    { toFun := fun (a, b, c, d) => ⟨a, b, c, d⟩,
      invFun := fun s => (s.senderReady, s.receiverReady, s.delivered, s.aborted),
      left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Finiteness witness for `OTBackdoorReply`. -/
theorem finite_otBackdoorReply : Finite OTBackdoorReply := by
  have := finite_otStatus
  exact Finite.of_equiv _ otBackdoorReplyEquiv.symm

/-! ### Certified binary word ports for `fot Bool` -/

/-- Certified binary word presentation of the two-party `fot Bool` party port. Built with
`WordPort.party` over `otInputEquiv Bool` (`send msgs ↦ false :: encOTBoolMsgs msgs`,
`choose b ↦ [true, true, b]`, `query ↦ [true]`) and `otOutputEquiv Bool` (`aborted ↦ []`,
`delivered b ↦ [true, b]`). -/
@[expose] def fotBoolPartyPort : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)) :=
  WordPort.party
    (WordPort.ofEquiv (otInputEquiv Bool)
      (Decoder.sum otBoolMsgsDecoder (Decoder.option Decoder.bool))
      (otOutputEquiv Bool) (Decoder.option Decoder.bool))

/-- Certified binary word presentation of the pull-based `fot Bool` backdoor port: requests
`query ↦ []`, `deliver ↦ [true, false]`, `abort ↦ [true, true]`, and replies `ack ↦ []`,
`status st ↦ true :: encOTStatus st`. -/
@[expose] def fotBoolBackPort : WordPort OTBackdoor OTBackdoorReply :=
  WordPort.ofEquiv otBackdoorEquiv (Decoder.option Decoder.bool)
    otBackdoorReplyEquiv (Decoder.option otStatusDecoder)

/-- Certified routed ideal network word port for `fot Bool` behind static two-party corruption
routing, formed as `WordPort.sum fotBoolPartyPort fotBoolBackPort`. -/
@[expose] def fotBoolIdealNetPort :
    WordPort (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  WordPort.sum fotBoolPartyPort fotBoolBackPort

/-- Every encoded reply of `fotBoolPartyPort` has at most `3` bits. -/
theorem length_fotBoolPartyPort_reply_le (r : Option (OTOutput Bool)) :
    (fotBoolPartyPort.reply r).length ≤ 3 := by
  rcases r with _ | ((_ | _) | _) <;> decide

/-! ### Checked layout pins -/

/- Encoded-word and equivalence pins for `otInputEquiv` / `otOutputEquiv` (at `Bool` and
`List Bool`), `fotBoolPartyPort`, `fotBoolBackPort`, and `fotBoolIdealNetPort`. -/
private example :
    otInputEquiv Bool (.send ⟨false, true⟩) = .inl ⟨false, true⟩ ∧
      otOutputEquiv Bool (.delivered true) = some true ∧
      otInputEquiv (List Bool) (.send ⟨[true], [false]⟩) = .inl ⟨[true], [false]⟩ ∧
      otInputEquiv (List Bool) (.choose true) = .inr (some true) ∧
      otInputEquiv (List Bool) .query = .inr none ∧
      otOutputEquiv (List Bool) (.delivered [true, false]) = some [true, false] ∧
      otOutputEquiv (List Bool) .aborted = none ∧
      fotBoolPartyPort.query (0, .send ⟨false, true⟩) =
        [false, false, true, false, false, true] ∧
      fotBoolPartyPort.query (1, .choose true) = [true, true, false, true, true, true] ∧
      fotBoolPartyPort.query (1, .query) = [true, true, false, true] ∧
      fotBoolPartyPort.reply none = [] ∧
      fotBoolPartyPort.reply (some .aborted) = [true] ∧
      fotBoolPartyPort.reply (some (.delivered true)) = [true, true, true] ∧
      fotBoolBackPort.query .query = [] ∧
      fotBoolBackPort.query .deliver = [true, false] ∧
      fotBoolBackPort.query .abort = [true, true] ∧
      fotBoolIdealNetPort.reply (.inr (.status ⟨true, false, false, true⟩)) =
        [true, true, true, true, false, true, false, false, true, false, false, true] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

end Cslib.Crypto.Protocols.UC
