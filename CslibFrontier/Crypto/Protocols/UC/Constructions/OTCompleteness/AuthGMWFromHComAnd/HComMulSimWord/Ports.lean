/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulReal
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts

/-!
# Certified Binary Word Ports for `hComMulSimWord`

Defines total, polynomial-time-decodable binary `WordPort` presentations for the outer scheduling
network, the dynamic multi-session fixed-length string-OT subroutine, and the statically routed
real and ideal networks consumed by the word-state simulator `hComMulSimWord`
(`AuthGMWFromHComAnd.HComMulSimWord.Core`, #1212). Declarations are placed in
`Cslib.Crypto.Protocols.UC.HComMulSimWord` so they stay cleanly scoped alongside the simulator.

Existing codecs are reused without duplication: `hcomMulPartyPort`, `hcomMulBackPort`, and
`mulSpecDecoder` from `AuthGMWFromHComAnd.HComMulPorts`, `hcomAndPartyPort` and `hcomAndBackPort`
from `Functionality.HomomorphicCommitment.Ports`, `fotBoolBackPort` (for the message-independent
`OTBackdoor` / `OTBackdoorReply` wire interface) from `ObliviousTransfer.Ports`,
`subSessionInputPort` / `subSessionBackdoorPort` from `UC.SubSessionPorts`, and
`WordPort.hetMultiNet` from `UC.PPT.HetMultiSession`. Slot, session, and repetition indices use
binary `encNat` (`Decoder.nat`), party indices in `Fin 2` use unary `encFinEnum (Fin 2)`
(`WordPort.finDecoder 2`), and bit-string messages and challenges use raw `encBits`
(`Decoder.bits`).

## Model boundary

These codecs live in this library's static-corruption, two-party, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). `hcomMulCompNetPort` and `hcomMulRealNetPort` are
`noncomputable` solely because `WordPort.hetMultiNet` tags the `Fin 2` subroutine session index via
`encFinite (Fin 2)` / `Decoder.finite (Fin 2)`; no `ℕ` or `List Bool` payload is truncated. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.encMulOTSID`, `mulOTSIDDecoder`: framed tuple encoding
  and total decoder for `MulOTSID`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.encOTBitsMsgs`, `otBitsMsgsDecoder`,
  `encOTBitsInput`, `otBitsInputDecoder`, `encOTBitsOutput`, `otBitsOutputDecoder`, `fotBitsIn`:
  binary encodings, total decoders, and single-session party word port for `OTInput (List Bool)` /
  `OTOutput (List Bool)` (reusing `otInputEquiv` and `otOutputEquiv`).
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.mulOTPartyPort`, `mulOTBackPort`: two-party and
  backdoor word ports for `MulOTSID`-indexed multi-session string OT.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.encMulNetQ`, `mulNetQDecoder`, `mulNetQEquiv`,
  `encMulNetR`, `mulNetRDecoder`, `mulNetREquiv`, `mulNetPort`: binary encodings, total decoders,
  sum equivalences, and word port for `(MulNetQ, MulNetR)`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.hcomMulSubPartyPort`, `hcomMulSubBackPort`,
  `hcomMulSubRoutedNetPort`, `hcomMulCompNetPort`, `hcomMulRealNetPort`:
  heterogeneous subroutine, composed network, and statically routed real network word ports for
  `hComMulSimWord` (while `hcomMulIdealNetPort` is imported from `HComMulPorts`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord

open Turing.MultiTapeTM

/-! ### Codecs for `MulOTSID` and `List Bool` string-OT ports -/

/-- Framed tuple encoding `(spec, mId, rep)` and total decoder for `MulOTSID`, reusing
`mulSpecDecoder` with binary `encNat` session and repetition indices. -/
dec_structure encMulOTSID mulOTSIDDecoder : MulOTSID where
  spec : mulSpecDecoder, mId : Decoder.nat, rep : Decoder.nat

/-- Framed pair encoding `(m₀, m₁)` and total decoder for `OTMessages (List Bool)` over raw
`encBits` words. -/
dec_structure encOTBitsMsgs otBitsMsgsDecoder : OTMessages (List Bool) where
  m₀ : Decoder.bits, m₁ : Decoder.bits

/-- Binary encoding of `OTInput (List Bool)` via `otInputEquiv (List Bool)`:
`send msgs ↦ false :: encOTBitsMsgs msgs`, `choose b ↦ [true, true, b]`, `query ↦ [true]`. -/
abbrev encOTBitsInput : OTInput (List Bool) ↪ List Bool :=
  (otInputEquiv (List Bool)).toEmbedding.trans (encSum encOTBitsMsgs (encSilentOption encBool))

/-- Total polynomial-time decoder for `encOTBitsInput`. -/
@[expose] def otBitsInputDecoder : Decoder encOTBitsInput :=
  (Decoder.sum otBitsMsgsDecoder (Decoder.option Decoder.bool)).mapEquiv (otInputEquiv (List Bool))

/-- Binary encoding of `OTOutput (List Bool)` via `otOutputEquiv (List Bool)`:
`aborted ↦ []`, `delivered bs ↦ true :: bs`. -/
abbrev encOTBitsOutput : OTOutput (List Bool) ↪ List Bool :=
  (otOutputEquiv (List Bool)).toEmbedding.trans (encSilentOption encBits)

/-- Total polynomial-time decoder for `encOTBitsOutput`. -/
@[expose] def otBitsOutputDecoder : Decoder encOTBitsOutput :=
  (Decoder.option Decoder.bits).mapEquiv (otOutputEquiv (List Bool))

/-- Single-session per-party word port for `OTInput (List Bool) → OTOutput (List Bool)`. -/
@[expose] def fotBitsIn : WordPort (OTInput (List Bool)) (OTOutput (List Bool)) :=
  .ofDecoder otBitsInputDecoder otBitsOutputDecoder

/-- Two-party word port for `MulOTSID`-indexed multi-session string OT. -/
abbrev mulOTPartyPort :
    WordPort (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool)))
      (Option (OTOutput (List Bool))) :=
  WordPort.party (subSessionInputPort mulOTSIDDecoder fotBitsIn)

/-- Backdoor word port for `MulOTSID`-indexed multi-session string OT, reusing `fotBoolBackPort`
for the message-independent `OTBackdoor` / `OTBackdoorReply` interface. -/
@[expose] def mulOTBackPort :
    WordPort (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  subSessionBackdoorPort mulOTSIDDecoder fotBoolBackPort

/-! ### Codecs for the outer scheduling network `(MulNetQ, MulNetR)` -/

/-- Balanced four-way payload-shape wire sum for the 18 constructors of `MulNetQ`:
7 unary-`mId` commands (`Fin 7 × ℕ`), 8 `(mId, j)` commands (`Fin 8 × (ℕ × ℕ)`),
2 challenge-response commands (`Bool × (ℕ × ℕ × List Bool)`), and `abortParty` (`ℕ × Fin 2`). -/
abbrev MulNetQWire : Type :=
  (Fin 7 × ℕ ⊕ Fin 8 × (ℕ × ℕ)) ⊕ (Bool × (ℕ × ℕ × List Bool) ⊕ ℕ × Fin 2)

/-- Equivalence between `MulNetQ` and its balanced payload-shape wire sum `MulNetQWire`. -/
@[expose] def mulNetQEquiv : MulNetQ ≃ MulNetQWire where
  toFun
    | .initR m => .inl (.inl (0, m))
    | .openD m => .inl (.inl (1, m))
    | .openE m => .inl (.inl (2, m))
    | .commitU m => .inl (.inl (3, m))
    | .commitV m => .inl (.inl (4, m))
    | .finish0 m => .inl (.inl (5, m))
    | .finish1 m => .inl (.inl (6, m))
    | .startOT0 m j => .inl (.inr (0, (m, j)))
    | .startOT1 m j => .inl (.inr (1, (m, j)))
    | .commitOT1 m j => .inl (.inr (2, (m, j)))
    | .check0Com m j => .inl (.inr (3, (m, j)))
    | .sendChal1 m j => .inl (.inr (4, (m, j)))
    | .verifyChal1 m j => .inl (.inr (5, (m, j)))
    | .sendChal2 m j => .inl (.inr (6, (m, j)))
    | .verifyChal2 m j => .inl (.inr (7, (m, j)))
    | .respondChal1 m j es => .inr (.inl (false, (m, j, es)))
    | .respondChal2 m j es => .inr (.inl (true, (m, j, es)))
    | .abortParty m p => .inr (.inr (m, p))
  invFun
    | .inl (.inl (0, m)) => .initR m
    | .inl (.inl (1, m)) => .openD m
    | .inl (.inl (2, m)) => .openE m
    | .inl (.inl (3, m)) => .commitU m
    | .inl (.inl (4, m)) => .commitV m
    | .inl (.inl (5, m)) => .finish0 m
    | .inl (.inl (6, m)) => .finish1 m
    | .inl (.inr (0, (m, j))) => .startOT0 m j
    | .inl (.inr (1, (m, j))) => .startOT1 m j
    | .inl (.inr (2, (m, j))) => .commitOT1 m j
    | .inl (.inr (3, (m, j))) => .check0Com m j
    | .inl (.inr (4, (m, j))) => .sendChal1 m j
    | .inl (.inr (5, (m, j))) => .verifyChal1 m j
    | .inl (.inr (6, (m, j))) => .sendChal2 m j
    | .inl (.inr (7, (m, j))) => .verifyChal2 m j
    | .inr (.inl (false, (m, j, es))) => .respondChal1 m j es
    | .inr (.inl (true, (m, j, es))) => .respondChal2 m j es
    | .inr (.inr (m, p)) => .abortParty m p
  left_inv q := by cases q <;> rfl
  right_inv w := by
    rcases w with (⟨t, _⟩ | ⟨t, _, _⟩) | (⟨_ | _, _, _, _⟩ | ⟨_, _⟩)
    · fin_cases t <;> rfl
    · fin_cases t <;> rfl
    · rfl
    · rfl
    · rfl

/-- Binary encoding of `MulNetQWire` using `encFinEnum` sub-tags, binary `encNat` indices, raw
`encBits` challenge vectors, and unary `Fin 2` party indices. -/
abbrev encMulNetQWire : MulNetQWire ↪ List Bool :=
  encSum
    (encSum (encProd (encFinEnum (Fin 7)) encNat)
      (encProd (encFinEnum (Fin 8)) (encProd encNat encNat)))
    (encSum (encProd encBool (encProd encNat (encProd encNat encBits)))
      (encProd encNat (encFinEnum (Fin 2))))

/-- Balanced binary encoding of `MulNetQ` via `mulNetQEquiv` and `encMulNetQWire`. -/
abbrev encMulNetQ : MulNetQ ↪ List Bool :=
  mulNetQEquiv.toEmbedding.trans encMulNetQWire

/-- Total polynomial-time decoder for `encMulNetQ`. -/
@[expose] def mulNetQDecoder : Decoder encMulNetQ :=
  (Decoder.sum
    (Decoder.sum ((WordPort.finDecoder 7).pair Decoder.nat)
      ((WordPort.finDecoder 8).pair (Decoder.nat.pair Decoder.nat)))
    (Decoder.sum (Decoder.bool.pair (Decoder.nat.pair (Decoder.nat.pair Decoder.bits)))
      (Decoder.nat.pair (WordPort.finDecoder 2)))).mapEquiv mulNetQEquiv

/-- Right-nested sum encoding, total decoder, and sum equivalence for `MulNetR`. -/
dec_inductive encMulNetR mulNetRDecoder mulNetREquiv : MulNetR where
  | challenge : (Decoder.option Decoder.bits)
  | ack

/-! ### Certified `WordPort` interfaces -/

/-- Total word port for the outer scheduling messages `(MulNetQ, MulNetR)` of `hComMulHybrid`. -/
@[reducible, expose] def mulNetPort : WordPort MulNetQ MulNetR :=
  WordPort.ofDecoder mulNetQDecoder mulNetRDecoder

/-- Session-indexed subroutine party word ports for `hComMulHybrid`: session `0` is
`hcomAndPartyPort`, session `1` is `mulOTPartyPort`. -/
@[expose] def hcomMulSubPartyPort :
    (j : Fin 2) → WordPort (Fin 2 × HComMulSubIn j) (Option (HComMulSubOut j))
  | 0 => hcomAndPartyPort
  | 1 => mulOTPartyPort

/-- Session-indexed ideal subroutine backdoor word ports for `hComMulProtocol`: session `0` is
`hcomAndBackPort`, session `1` is `mulOTBackPort`. -/
@[expose] def hcomMulSubBackPort :
    (j : Fin 2) → WordPort (HComMulIdealNQ j) (HComMulIdealNR j)
  | 0 => hcomAndBackPort
  | 1 => mulOTBackPort

/-- Session-indexed statically routed subroutine network word ports for `hComMulProtocol`. -/
@[reducible, expose] def hcomMulSubRoutedNetPort (j : Fin 2) :
    WordPort (RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j))
      (RoutedNetR (HComMulSubOut j) (HComMulIdealNR j)) :=
  WordPort.sum (hcomMulSubPartyPort j) (hcomMulSubBackPort j)

/-- Total word port for the unrouted composed network `(HComMulCompNetQ, HComMulCompNetR)` of
`hComMulProtocol`, built via `WordPort.hetMultiNet`. -/
@[reducible, expose] noncomputable def hcomMulCompNetPort :
    WordPort HComMulCompNetQ HComMulCompNetR :=
  WordPort.hetMultiNet mulNetPort hcomMulSubRoutedNetPort

/-- Total word port for the statically routed real network of `hComMulProtocol`. -/
@[reducible, expose] noncomputable def hcomMulRealNetPort :
    WordPort (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR) :=
  WordPort.sum hcomMulPartyPort hcomMulCompNetPort

/-! ### Checked encoded-word witnesses -/

/- Encoded-word pins and concrete round-trip checks for `mulNetPort`, `fotBitsIn`, and
`mulOTPartyPort`. -/
private example :
    mulNetPort.reply .ack = [true] ∧
      mulNetPort.reply (.challenge none) = [false] ∧
      mulNetPort.reply (.challenge (some [true, false])) = [false, true, true, false] ∧
      mulNetPort.query (.initR 0) = [false, false, false] ∧
      mulNetPort.queryDecoder.decode (mulNetPort.query (.respondChal1 2 1 [true, false])) =
        .respondChal1 2 1 [true, false] ∧
      fotBitsIn.query .query = [true] ∧
      fotBitsIn.query (.choose true) = [true, true, true] ∧
      mulOTPartyPort.reply none = [] ∧
      mulOTPartyPort.reply (some .aborted) = [true] ∧
      mulOTPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] := by
  decide

/- `dummyAdversary` is uniform strict PPT over `hcomMulRealNetPort` and `hcomMulIdealNetPort`. -/
private example :
    (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)).IsPPT hcomMulRealNetPort hcomMulRealNetPort ∧
    (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR)).IsPPT hcomMulIdealNetPort hcomMulIdealNetPort :=
  ⟨Adversary.isPPT_dummyAdversary 2 hcomMulRealNetPort,
    Adversary.isPPT_dummyAdversary 2 hcomMulIdealNetPort⟩

end Cslib.Crypto.Protocols.UC.HComMulSimWord

end
