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
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for Ideal XOR-Homomorphic Bit Commitment

This module defines total, polynomial-time-decodable binary `WordPort` presentations for the three
ideal XOR-homomorphic bit-commitment functionalities `fHCom`, `fHCom2`, and `fHComAnd` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment.lean` (#1212, #5293, #8377,
#11047).

Every slot index `id : ℕ` uses binary `encNat` (`Decoder.nat`) and every linear-combination list
`ids : List ℕ` uses framed `encList encNat` (`Decoder.list Decoder.nat`); party and sender indices
in `Fin 2` use unary `encFinEnum (Fin 2)` (`WordPort.finDecoder 2`). No `Decoder.finite`
truncation is used.

These definitions live in the library's static-corruption, two-party, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed. The ports and
interface length lemmas here are consumed by `HomomorphicCommitment.WordState`,
`HomomorphicCommitment.WordState2`, and `HomomorphicCommitment.AndWordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encHComInput`, `hcomInputDecoder`, `hcomInputEquiv`,
  `encHComOutput`, `hcomOutputDecoder`, `hcomOutputEquiv`,
  `encHComBackdoor`, `hcomBackdoorDecoder`, `hcomBackdoorEquiv`: binary encodings and total
  decoders for `HComInput`, `HComOutput`, and `HComBackdoor`.
* `Cslib.Crypto.Protocols.UC.encHCom2Backdoor`, `hcom2BackdoorDecoder`: binary encoding and total
  decoder for `HCom2Backdoor`.
* `Cslib.Crypto.Protocols.UC.encHComAndInput`, `hcomAndInputDecoder`, `hcomAndInputEquiv`,
  `encHComAndOutput`, `hcomAndOutputDecoder`, `hcomAndOutputEquiv`,
  `encHComAndBackdoor`, `hcomAndBackdoorDecoder`, `hcomAndBackdoorEquiv`: binary encodings and total
  decoders for `HComAndInput`, `HComAndOutput`, and `HComAndBackdoor`.
* `Cslib.Crypto.Protocols.UC.hcomIn`, `hcomPartyPort`, `hcomBackPort`:
  per-party, two-party, and backdoor word ports for `fHCom`.
* `Cslib.Crypto.Protocols.UC.hcom2BackPort`: backdoor word port for `fHCom2`.
* `Cslib.Crypto.Protocols.UC.hcomAndPartyPort`, `hcomAndBackPort`:
  two-party and backdoor word ports for `fHComAnd`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.computable_hcomOutput_toAnd`: `HComOutput.toAnd` is computable in
  polynomial time over `encHComOutput` and `encHComAndOutput`.
* `Cslib.Crypto.Protocols.UC.length_encNat_commit_le_hcomPartyPort`,
  `Cslib.Crypto.Protocols.UC.length_encList_openLin_le_hcomPartyPort`,
  `Cslib.Crypto.Protocols.UC.length_encNat_deliverCommit_le_hcomBackPort`,
  `Cslib.Crypto.Protocols.UC.length_encList_deliverOpen_le_hcomBackPort`,
  `Cslib.Crypto.Protocols.UC.length_proveAnd_le_hcomAndPartyPort`,
  `Cslib.Crypto.Protocols.UC.length_encNat_abortAnd_le_hcomAndBackPort`: query-payload length
  interface bounds consumed by word-state transition certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and total decoders for `fHCom`, `fHCom2`, and `fHComAnd` wire types -/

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

/-- Framed tuple encoding and total decoder for `HCom2Backdoor` (`(sender, cmd)`). -/
dec_structure encHCom2Backdoor hcom2BackdoorDecoder : HCom2Backdoor where
  sender : (WordPort.finDecoder 2),
  cmd : hcomBackdoorDecoder

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComAndInput`. -/
dec_inductive encHComAndInput hcomAndInputDecoder hcomAndInputEquiv : HComAndInput where
  | commit : Decoder.nat, Decoder.bool
  | openLin : (Decoder.list Decoder.nat)
  | queryCommit : Decoder.nat
  | queryOpen : (Decoder.list Decoder.nat)
  | proveAnd : Decoder.nat, Decoder.nat, Decoder.nat
  | queryAnd : Decoder.nat, Decoder.nat, Decoder.nat

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComAndOutput`. -/
dec_inductive encHComAndOutput hcomAndOutputDecoder hcomAndOutputEquiv : HComAndOutput where
  | committed : Decoder.nat
  | openedLin : (Decoder.list Decoder.nat), Decoder.bool
  | andVerified : (WordPort.finDecoder 2), Decoder.nat, Decoder.nat, Decoder.nat
  | aborted

/-- Right-nested sum encoding, total decoder, and sum equivalence for `HComAndBackdoor`. -/
dec_inductive encHComAndBackdoor hcomAndBackdoorDecoder hcomAndBackdoorEquiv : HComAndBackdoor where
  | hcom : hcom2BackdoorDecoder
  | queryAnd : (WordPort.finDecoder 2), Decoder.nat
  | deliverAnd : (WordPort.finDecoder 2), Decoder.nat
  | abortAnd : (WordPort.finDecoder 2), Decoder.nat

/-! ### Certified `WordPort` interfaces -/

/-- Per-party word port for `fHCom` and `fHCom2` (`HComInput → HComOutput`). -/
@[expose] def hcomIn : WordPort HComInput HComOutput :=
  .ofDecoder hcomInputDecoder hcomOutputDecoder

/-- Two-party word port for `fHCom` and `fHCom2` party queries and optional outputs. -/
abbrev hcomPartyPort : WordPort (Fin 2 × HComInput) (Option HComOutput) :=
  WordPort.party hcomIn

/-- Backdoor word port for `fHCom` (`HComBackdoor → Option HComOutput`). -/
@[expose] def hcomBackPort : WordPort HComBackdoor (Option HComOutput) :=
  .ofDecoder hcomBackdoorDecoder (.option hcomOutputDecoder)

/-- Backdoor word port for `fHCom2` (`HCom2Backdoor → Option HComOutput`). -/
@[expose] def hcom2BackPort : WordPort HCom2Backdoor (Option HComOutput) :=
  .ofDecoder hcom2BackdoorDecoder (.option hcomOutputDecoder)

/-- Two-party word port for `fHComAnd` party queries and optional outputs. -/
abbrev hcomAndPartyPort : WordPort (Fin 2 × HComAndInput) (Option HComAndOutput) :=
  WordPort.party (.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder)

/-- Backdoor word port for `fHComAnd` (`HComAndBackdoor → Option HComAndOutput`). -/
@[expose] def hcomAndBackPort : WordPort HComAndBackdoor (Option HComAndOutput) :=
  .ofDecoder hcomAndBackdoorDecoder (.option hcomAndOutputDecoder)

/-! ### Polynomial-time helper and query-payload length bounds -/

/-- Embedding `HComOutput` into `HComAndOutput` (`HComOutput.toAnd`) is computable in polynomial
time over `encHComOutput` and `encHComAndOutput`. -/
@[fun_prop]
theorem computable_hcomOutput_toAnd :
    ComputableInPolyTime HComOutput.toAnd encHComOutput encHComAndOutput := by
  have helim : ComputableInPolyTime
      (fun p : Unit × HComOutput =>
        encHComOutput_elim p.2 (fun id => HComAndOutput.committed id)
          (fun l => HComAndOutput.openedLin l.1 l.2) (fun _ => HComAndOutput.aborted))
      (encProd encUnit encHComOutput) encHComAndOutput :=
    encHComOutput_elim_polyTime
      (g0 := fun p : Unit × ℕ => HComAndOutput.committed p.2)
      (g1 := fun p : Unit × (List ℕ × Bool) => HComAndOutput.openedLin p.2.1 p.2.2)
      (g2 := fun _ : Unit × Unit => HComAndOutput.aborted)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (helim.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun x => by
    cases x <;> rfl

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

/-- All three slot indices of `proveAnd idA idB idD` fit inside the `hcomAndPartyPort` query
length. -/
theorem length_proveAnd_le_hcomAndPartyPort (i : Fin 2) (idA idB idD : ℕ) :
    (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
      (hcomAndPartyPort.query (i, .proveAnd idA idB idD)).length := by
  have h1 : (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
      (encHComAndInput (.proveAnd idA idB idD)).length := by
    rw [encHComAndInput_apply]
    enc_len [encHComAndInput_toSum]
  change (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
    (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .proveAnd idA idB idD)).length
  enc_len [h1]

/-- An `abortAnd sender idD` target slot fits inside the `hcomAndBackPort` query length. -/
theorem length_encNat_abortAnd_le_hcomAndBackPort (sender : Fin 2) (idD : ℕ) :
    (encNat idD).length ≤ (hcomAndBackPort.query (.abortAnd sender idD)).length := by
  change (encNat idD).length ≤ (encHComAndBackdoor (.abortAnd sender idD)).length
  rw [encHComAndBackdoor_apply]
  enc_len [encHComAndBackdoor_toSum]

end Cslib.Crypto.Protocols.UC

end
