/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for Ideal XOR-Homomorphic Bit Commitment

This module defines total, polynomial-time-decodable binary `WordPort` presentations for the
ideal XOR-homomorphic bit-commitment functionality `fHCom` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean` (#1212, #5293, #8377,
#11047).

Every slot index `id : ℕ` uses binary `encNat` (`Decoder.nat`) and every linear-combination list
`ids : List ℕ` uses framed `encList encNat` (`Decoder.list Decoder.nat`); party indices in `Fin 2`
use unary `encFinEnum (Fin 2)` via `WordPort.party`. No `Decoder.finite` truncation is used.

These definitions live in the library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. The ports and
interface length lemmas here are consumed by `HomomorphicCommitment.WordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encHComInput`, `hcomInputDecoder`, `hcomInputEquiv`,
  `encHComOutput`, `hcomOutputDecoder`, `hcomOutputEquiv`,
  `encHComBackdoor`, `hcomBackdoorDecoder`, `hcomBackdoorEquiv`: binary encodings and total
  decoders for `HComInput`, `HComOutput`, and `HComBackdoor`.
* `Cslib.Crypto.Protocols.UC.hcomIn`, `hcomPartyPort`, `hcomBackPort`:
  per-party, two-party, and backdoor word ports for `fHCom`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.length_encNat_commit_le_hcomPartyPort`,
  `Cslib.Crypto.Protocols.UC.length_encList_openLin_le_hcomPartyPort`,
  `Cslib.Crypto.Protocols.UC.length_encNat_deliverCommit_le_hcomBackPort`,
  `Cslib.Crypto.Protocols.UC.length_encList_deliverOpen_le_hcomBackPort`: query-payload length
  interface bounds consumed by word-state transition certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and total decoders for `fHCom` wire types -/

/-- Binary `encNat` / framed `encList encNat` sum encoding, total decoder, and equivalence for
`HComInput`. -/
dec_inductive encHComInput hcomInputDecoder hcomInputEquiv : HComInput where
  | commit : Decoder.nat, Decoder.bool
  | openLin : (Decoder.list Decoder.nat)
  | queryCommit : Decoder.nat
  | queryOpen : (Decoder.list Decoder.nat)

/-- Binary `encNat` / framed `encList encNat` sum encoding, total decoder, and equivalence for
`HComOutput`. -/
dec_inductive encHComOutput hcomOutputDecoder hcomOutputEquiv : HComOutput where
  | committed : Decoder.nat
  | openedLin : (Decoder.list Decoder.nat), Decoder.bool
  | aborted

/-- Binary `encNat` / framed `encList encNat` sum encoding, total decoder, and equivalence for
`HComBackdoor`. -/
dec_inductive encHComBackdoor hcomBackdoorDecoder hcomBackdoorEquiv : HComBackdoor where
  | queryCommit : Decoder.nat
  | queryOpen : (Decoder.list Decoder.nat)
  | deliverCommit : Decoder.nat
  | deliverOpen : (Decoder.list Decoder.nat)
  | abort

/-! ### Certified `WordPort` interfaces -/

/-- Per-party word port for `fHCom` (`HComInput → HComOutput`). -/
@[expose] def hcomIn : WordPort HComInput HComOutput :=
  .ofDecoder hcomInputDecoder hcomOutputDecoder

/-- Two-party word port for `fHCom` party queries and optional outputs. -/
abbrev hcomPartyPort : WordPort (Fin 2 × HComInput) (Option HComOutput) :=
  WordPort.party hcomIn

/-- Backdoor word port for `fHCom` (`HComBackdoor → Option HComOutput`). -/
@[expose] def hcomBackPort : WordPort HComBackdoor (Option HComOutput) :=
  .ofDecoder hcomBackdoorDecoder (.option hcomOutputDecoder)

/-! ### Query-payload length bounds -/

/-- The committed slot index `id` encodes within the `hcomPartyPort` query length. -/
theorem length_encNat_commit_le_hcomPartyPort (i : Fin 2) (id : ℕ) (b : Bool) :
    (encNat id).length ≤ (hcomPartyPort.query (i, .commit id b)).length := by
  have h1 : (encNat id).length ≤ (encHComInput (.commit id b)).length := by
    rw [encHComInput_apply]
    enc_len [encHComInput_toSum]
  change (encNat id).length ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, .commit id b)).length
  enc_len [h1]

/-- The opened index list `ids` encodes within the `hcomPartyPort` query length. -/
theorem length_encList_openLin_le_hcomPartyPort (i : Fin 2) (ids : List ℕ) :
    (encList encNat ids).length ≤ (hcomPartyPort.query (i, .openLin ids)).length := by
  have h1 : (encList encNat ids).length ≤ (encHComInput (.openLin ids)).length := by
    rw [encHComInput_apply]
    enc_len [encHComInput_toSum]
  change (encList encNat ids).length ≤
    (encProd (encFinEnum (Fin 2)) encHComInput (i, .openLin ids)).length
  enc_len [h1]

/-- A `deliverCommit id` index encodes within the `hcomBackPort` query length. -/
theorem length_encNat_deliverCommit_le_hcomBackPort (id : ℕ) :
    (encNat id).length ≤ (hcomBackPort.query (.deliverCommit id)).length := by
  change (encNat id).length ≤ (encHComBackdoor (.deliverCommit id)).length
  rw [encHComBackdoor_apply]
  enc_len [encHComBackdoor_toSum]

/-- A `deliverOpen ids` index list encodes within the `hcomBackPort` query length. -/
theorem length_encList_deliverOpen_le_hcomBackPort (ids : List ℕ) :
    (encList encNat ids).length ≤ (hcomBackPort.query (.deliverOpen ids)).length := by
  change (encList encNat ids).length ≤ (encHComBackdoor (.deliverOpen ids)).length
  rw [encHComBackdoor_apply]
  enc_len [encHComBackdoor_toSum]

end Cslib.Crypto.Protocols.UC

end
