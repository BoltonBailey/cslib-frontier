/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMul
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for Ideal Committed Multiplication `fHComMul`

Defines total, polynomial-time-decodable binary `WordPort` presentations for the two-party ideal
XOR-homomorphic bit-commitment functionality with committed-AND proofs and cross-party committed
multiplication, `fHComMul cap`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComAnd/HComMul.lean`),
consumed by the word-state counterpart and strict-PPT certificate `fHComMulWord` in
`AuthGMWFromHComAnd.HComMulWordState` (#1212).

The `fHComAnd` sub-commands reuse the shared decoders of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment/Ports.lean`
(`hcomAndBackdoorDecoder`, `hcomAndOutputDecoder`) without duplicate codecs. Slot and session
indices use binary `encNat` (`Decoder.nat`), index lists use framed `encList encNat`, party indices
in `Fin 2` use unary `encFinEnum (Fin 2)` (`WordPort.finDecoder 2`), and the per-party tables of
`HComMulBackR.mulStatus` are read through `finTwoArrowEquiv` (requests) and `Decoder.bitString 2`
(flags). No `Decoder.finite` truncation is used.

## Model boundary

These codecs live in this library's static-corruption, two-party, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). Because `HComMulState` stores `ℕ`-indexed tables,
the `IdealFunctionality.IsPPT` certificate is proved for the association-list word-state counterpart
`fHComMulWord` in `AuthGMWFromHComAnd.HComMulWordState` rather than directly for `fHComMul`. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encMulSpec`, `Cslib.Crypto.Protocols.UC.mulSpecDecoder`: framed tuple
  encoding and total decoder for `MulSpec`.
* `Cslib.Crypto.Protocols.UC.encMulReq`, `Cslib.Crypto.Protocols.UC.mulReqDecoder`: binary
  encoding and total decoder for per-party request tables `Fin 2 → Option MulSpec`.
* `Cslib.Crypto.Protocols.UC.encHComMulInput`, `hcomMulInputDecoder`, `hcomMulInputEquiv`,
  `encHComMulOutput`, `hcomMulOutputDecoder`, `hcomMulOutputEquiv`, `encHComMulBackdoor`,
  `hcomMulBackdoorDecoder`, `hcomMulBackdoorEquiv`, `encHComMulBackR`, `hcomMulBackRDecoder`,
  `hcomMulBackREquiv`: binary encodings, total decoders, and sum equivalences for the `fHComMul`
  wire types.
* `Cslib.Crypto.Protocols.UC.hcomMulIn`, `hcomMulPartyPort`, `hcomMulBackPort`,
  `hcomMulIdealNetPort`: per-party, two-party, backdoor, and statically routed ideal-network word
  ports for `fHComMul`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_hcomAndOutput_toMul`: `HComAndOutput.toMul` is computable
  in polynomial time over `encHComAndOutput` and `encHComMulOutput`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and total decoders for `fHComMul` wire types -/

/-- Framed tuple encoding `(idA, idB, idU, idV)` with binary `encNat` slot indices, and total
decoder, for `MulSpec`. -/
dec_structure encMulSpec mulSpecDecoder : MulSpec where
  idA : Decoder.nat, idB : Decoder.nat, idU : Decoder.nat, idV : Decoder.nat

/-- Binary encoding of the per-party multiplication-request table `Fin 2 → Option MulSpec`: the pair
`(req 0, req 1)` (via `finTwoArrowEquiv`) under `encProd`, framing only the first entry, with each
entry under `encSilentOption encMulSpec` (empty word for `none`). -/
abbrev encMulReq : (Fin 2 → Option MulSpec) ↪ List Bool :=
  (finTwoArrowEquiv (Option MulSpec)).toEmbedding.trans
    (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))

/-- Total decoder for `encMulReq`. -/
@[expose] def mulReqDecoder : Decoder encMulReq :=
  ((Decoder.option mulSpecDecoder).pair (Decoder.option mulSpecDecoder)).mapEquiv
    (finTwoArrowEquiv (Option MulSpec))

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComMulInput`. -/
dec_inductive encHComMulInput hcomMulInputDecoder hcomMulInputEquiv : HComMulInput where
  | commit : Decoder.nat, Decoder.bool
  | openLin : (Decoder.list Decoder.nat)
  | queryCommit : Decoder.nat
  | queryOpen : (Decoder.list Decoder.nat)
  | proveAnd : Decoder.nat, Decoder.nat, Decoder.nat
  | queryAnd : Decoder.nat, Decoder.nat, Decoder.nat
  | reqMul : Decoder.nat, mulSpecDecoder
  | queryMul : Decoder.nat

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComMulOutput`. -/
dec_inductive encHComMulOutput hcomMulOutputDecoder hcomMulOutputEquiv : HComMulOutput where
  | committed : Decoder.nat
  | openedLin : (Decoder.list Decoder.nat), Decoder.bool
  | andVerified : (WordPort.finDecoder 2), Decoder.nat, Decoder.nat, Decoder.nat
  | mulShare : Decoder.nat, Decoder.bool
  | aborted

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComMulBackdoor`, reusing
`hcomAndBackdoorDecoder` for the `fHComAnd` sub-commands. -/
dec_inductive encHComMulBackdoor hcomMulBackdoorDecoder hcomMulBackdoorEquiv : HComMulBackdoor where
  | hcomAnd : hcomAndBackdoorDecoder
  | queryMul : Decoder.nat
  | computeMul : Decoder.nat, Decoder.bool
  | commitMulOut : Decoder.nat, (WordPort.finDecoder 2)
  | deliverMul : Decoder.nat, (WordPort.finDecoder 2)
  | abortMul : Decoder.nat, (WordPort.finDecoder 2)

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComMulBackR`, reusing
`hcomAndOutputDecoder` for forwarded `fHComAnd` replies and reading the per-party delivery and
abort flags as fixed-width `Decoder.bitString 2` words. -/
dec_inductive encHComMulBackR hcomMulBackRDecoder hcomMulBackREquiv : HComMulBackR where
  | hcomAnd : (Decoder.option hcomAndOutputDecoder)
  | mulStatus : mulReqDecoder, Decoder.bool, (Decoder.bitString 2), (Decoder.bitString 2)
  | ack

/-! ### Certified `WordPort` interfaces -/

/-- Per-party word port for `fHComMul` (`HComMulInput → HComMulOutput`). -/
@[expose] def hcomMulIn : WordPort HComMulInput HComMulOutput :=
  .ofDecoder hcomMulInputDecoder hcomMulOutputDecoder

/-- Two-party word port for `fHComMul` party queries and optional outputs. -/
abbrev hcomMulPartyPort : WordPort (Fin 2 × HComMulInput) (Option HComMulOutput) :=
  WordPort.party hcomMulIn

/-- Backdoor word port for `fHComMul` (`HComMulBackdoor → HComMulBackR`). -/
@[expose] def hcomMulBackPort : WordPort HComMulBackdoor HComMulBackR :=
  .ofDecoder hcomMulBackdoorDecoder hcomMulBackRDecoder

/-- Total word port for the statically routed ideal network of `fHComMul` and `fHComMulWord`. -/
@[reducible, expose] def hcomMulIdealNetPort :
    WordPort (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) :=
  WordPort.sum hcomMulPartyPort hcomMulBackPort

/-! ### Polynomial-time output embedding -/

/-- Embedding `HComAndOutput` into `HComMulOutput` (`HComAndOutput.toMul`) is computable in
polynomial time over `encHComAndOutput` and `encHComMulOutput`. -/
@[fun_prop]
theorem computable_hcomAndOutput_toMul :
    ComputableInPolyTime HComAndOutput.toMul encHComAndOutput encHComMulOutput := by
  have helim : ComputableInPolyTime
      (fun p : Unit × HComAndOutput =>
        encHComAndOutput_elim p.2 (fun id => HComMulOutput.committed id)
          (fun l => HComMulOutput.openedLin l.1 l.2)
          (fun t => HComMulOutput.andVerified t.1 t.2.1 t.2.2.1 t.2.2.2)
          (fun _ => HComMulOutput.aborted))
      (encProd encUnit encHComAndOutput) encHComMulOutput :=
    encHComAndOutput_elim_polyTime
      (g0 := fun p : Unit × ℕ => HComMulOutput.committed p.2)
      (g1 := fun p : Unit × (List ℕ × Bool) => HComMulOutput.openedLin p.2.1 p.2.2)
      (g2 := fun p : Unit × (Fin 2 × ℕ × ℕ × ℕ) =>
        HComMulOutput.andVerified p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (g3 := fun _ : Unit × Unit => HComMulOutput.aborted)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (helim.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by
    cases x <;> rfl

/- Encoded-word pin: `ack` encodes in 2 bits, each `none` entry of an empty request table encodes as
the empty word under `encSilentOption`, and the trailing fixed-width per-party flags of `mulStatus`
read `(delivered 0, delivered 1)` then `(aborted 0, aborted 1)`, here `[false, false]` and
`[false, true]`. -/
private example :
    (hcomMulBackPort.reply .ack).length = 2 ∧
      hcomMulBackPort.reply (.mulStatus (fun _ => none) true (fun _ => false) (fun i => i = 1)) =
        [true, false, true, false, false, true, true, false, true, false, true, false, false,
          false, true] := by
  decide

/- `computable_hcomAndOutput_toMul` is picked up by `fun_prop` under `Option.map`, as needed when
forwarding optional `fHComAnd` party replies through `fHComMul`. -/
private example :
    ComputableInPolyTime (fun o : Option HComAndOutput => o.map HComAndOutput.toMul)
      (encSilentOption encHComAndOutput) (encSilentOption encHComMulOutput) := by
  fun_prop

end Cslib.Crypto.Protocols.UC

end
