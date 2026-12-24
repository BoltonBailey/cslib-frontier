/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete

/-!
# Certified Binary Word Ports for the `fHComMul`-Hybrid Protocol `authGMW2Protocol`

Defines total, polynomial-time-decodable binary `WordPort` presentations for the outer scheduling
network and the routed real network of the two-party `fHComMul`-hybrid protocol
`authGMW2Protocol cap`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComMul/Protocol.lean`),
consumed by the word-state counterparts and strict-PPT certificates in
`AuthGMWFromHComMul.WordState` (#1212).

The party port reuses `authGMWPartyPort 2`, the ideal network reuses `authGMWIdealNetPort 2`,
and wire-op codecs reuse `authGMWGateOpDecoder`, `encAuthGMWWireOp`, and `authGMWWireOpDecoder`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean`); the `fHComMul` sub-network
reuses `hcomMulPartyPort` and `hcomMulBackPort` (`AuthGMWFromHComAnd.HComMulPorts`),
so no codec is duplicated.

## Model boundary

These codecs live in this library's static-corruption, two-party, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). Because `AGMWPartyState` and `AuthGMWState` store
`ℕ`-indexed functions, strict-PPT certificates are proved in `AuthGMWFromHComMul.WordState` for the
association-list word-state counterparts `authGMW2HybridWord`, `authGMW2WordProtocol`, and
`fAuthGMW2Word` rather than directly on `authGMW2Protocol` / `fAuthGMW 2`. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAGMWNetQ`, `Cslib.Crypto.Protocols.UC.agmwNetQDecoder`,
  `Cslib.Crypto.Protocols.UC.agmwNetQEquiv`, `Cslib.Crypto.Protocols.UC.encAGMWNetR`,
  `Cslib.Crypto.Protocols.UC.agmwNetRDecoder`, `Cslib.Crypto.Protocols.UC.agmwNetREquiv`:
  binary encodings, total decoders, and sum equivalences for `AGMWNetQ` / `AGMWNetR`.
* `Cslib.Crypto.Protocols.UC.agmwNetPort`: word port for `(AGMWNetQ, AGMWNetR)`.
* `Cslib.Crypto.Protocols.UC.agmwCompNetPort`: word port for the unrouted composed network
  `(AGMWCompNetQ, AGMWCompNetR)` of `authGMW2Protocol`.
* `Cslib.Crypto.Protocols.UC.agmwRealNetPort`: word port for the statically routed real network
  `(AGMWRealQ, AGMWRealR)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs for the outer scheduling network -/

/-- Right-nested sum encoding, total decoder, and sum equivalence for `AGMWNetQ`, with binary
`encNat` wire indices, unary `Fin 2` party indices, and `authGMWWireOpDecoder 2` wire commands. -/
dec_inductive encAGMWNetQ agmwNetQDecoder agmwNetQEquiv : AGMWNetQ where
  | initZero : (WordPort.finDecoder 2)
  | startWire : (WordPort.finDecoder 2), Decoder.nat, (authGMWWireOpDecoder 2)
  | finishAndShare : (WordPort.finDecoder 2), Decoder.nat
  | finalizeWire : Decoder.nat, (authGMWWireOpDecoder 2)
  | startOpen : (WordPort.finDecoder 2), Decoder.nat, (WordPort.finDecoder 2)
  | sendOpen : Decoder.nat, (WordPort.finDecoder 2)
  | finalizeOpen : Decoder.nat, (WordPort.finDecoder 2)
  | abort

/-- Equivalence between the acknowledgement-only reply type `AGMWNetR` and `Unit`. -/
@[expose] def agmwNetREquiv : AGMWNetR ≃ Unit :=
  port_equiv% (AGMWNetR ≃ Unit)
    | .ack <=> ()

/-- Binary encoding of `AGMWNetR`: the acknowledgement encodes as the empty word `encUnit ()`. -/
abbrev encAGMWNetR : AGMWNetR ↪ List Bool :=
  agmwNetREquiv.toEmbedding.trans encUnit

/-- Total decoder for `encAGMWNetR`. -/
@[expose] def agmwNetRDecoder : Decoder encAGMWNetR :=
  Decoder.unit.mapEquiv agmwNetREquiv

/-! ### Certified `WordPort` interfaces -/

/-- Total word port for the outer scheduling messages `(AGMWNetQ, AGMWNetR)` of
`authGMW2Hybrid`. -/
@[reducible, expose] def agmwNetPort : WordPort AGMWNetQ AGMWNetR :=
  WordPort.ofDecoder agmwNetQDecoder agmwNetRDecoder

/-- Total word port for the unrouted composed network `(AGMWCompNetQ, AGMWCompNetR)` of
`authGMW2Protocol`, combining `agmwNetPort` with the routed `fHComMul` sub-network port
`WordPort.sum hcomMulPartyPort hcomMulBackPort`. -/
@[reducible, expose] def agmwCompNetPort : WordPort AGMWCompNetQ AGMWCompNetR :=
  WordPort.sum agmwNetPort (WordPort.sum hcomMulPartyPort hcomMulBackPort)

/-- Total word port for the statically routed real network `(AGMWRealQ, AGMWRealR)` of
`authGMW2Protocol`, definitionally equal to
`Computational.outerNetPort (authGMWPartyPort 2) agmwNetPort hcomMulPartyPort hcomMulBackPort`. -/
@[reducible, expose] def agmwRealNetPort : WordPort AGMWRealQ AGMWRealR :=
  WordPort.sum (authGMWPartyPort 2) agmwCompNetPort

/-! ### Checked encoded-word and adversary witnesses -/

/- Encoded-word pin: every outer scheduling reply encodes as the empty word, party indices in
`AGMWNetQ` are unary (`initZero 0` and `initZero 1` differ only in the trailing `encFinEnum (Fin 2)`
bit), and `abort` is the last tag. -/
private example :
    (agmwNetPort.reply .ack).length = 0 ∧
      agmwNetPort.query (.initZero 0) = [false] ∧
      agmwNetPort.query (.initZero 1) = [false, true] ∧
      agmwNetPort.query .abort = [true, true, true, true, true, true, true] := by
  decide

/- `dummyAdversary` is uniform strict PPT over the routed real network port `agmwRealNetPort`. -/
private example :
    (dummyAdversary 2 AGMWRealQ AGMWRealR).IsPPT agmwRealNetPort agmwRealNetPort :=
  Adversary.isPPT_dummyAdversary 2 agmwRealNetPort

end Cslib.Crypto.Protocols.UC

end
