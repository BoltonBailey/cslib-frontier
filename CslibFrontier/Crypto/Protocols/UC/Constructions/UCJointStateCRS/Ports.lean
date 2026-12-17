/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.SimStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.EncLen

/-!
# Certified Word Ports and Simulator Codecs for Joint-State CRS Commitment

This module defines total polynomial-time binary `WordPort` presentations for the multi-session
joint-state Dual-Mode DDH commitment protocol `jucCRSProtocol F d m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Defs.lean`) and the
multi-session ideal commitment functionality `fcom.multiSession (Fin m)`, together with the
`enc_structure` / `dec_structure` / `Decoder.pi` binary state codecs for `jucCRSSim` (#1212,
#8377, #5293).

All session-level payloads (`CRSCommitMsg`, `CRSOpenMsg`, `CRSTriple`, `crsCommitRawNetPort`,
`valComInputPort`, `fcomBackPort`, `crsPartyPort`, `crsBackPort`, `encCRSSimCommit`,
`encCRSSimRec`) are reused from
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Ports.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/SimStep.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS.lean`,
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`, while the multi-session `fcom` party
and backdoor ports instantiate the generic wrappers `subSessionInputPort` and
`subSessionBackdoorPort` (`CslibFrontier/Crypto/Protocols/UC/SubSessionPorts.lean`). Following
`WordPort.party`, session identifiers `ssid : Fin m` (`m ≥ 1`, `[NeZero m]`) are framed in unary
via `WordPort.finDecoder m` and reduced modulo `m` on arbitrary malformed words, while simulator
state tables `Fin m → JucCRSSimSlot` use `encPi` / `Decoder.pi` without `Decoder.finite`
truncation.

## Model boundary

Every definition belongs to this library's static-corruption, fixed-`m` (`m ≥ 1` for ports),
single-committer (`0 → 1`), pull-based, uniform strict-PPT word model
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with ITM UC [Canetti2020] is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.encJucCRSSimSlot`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSimSlotDecoder`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.encJucCRSSimState`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSimStateDecoder`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSimWordCodec`: binary `dec_structure` /
  `Decoder.pi` codecs for `JucCRSSimSlot` and `JucCRSSimState m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.fcomMultiInputPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.fcomMultiPartyPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.fcomMultiBackPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.fcomMultiIdealNetPort`: total `WordPort`s for
  `(fcom.multiSession (Fin m)).toProtocol`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.encJucCRSNetQ`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSRawPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSRealNetPort`: `enc_structure` wire encoding and
  total `WordPort`s for the session-tagged commitment channel and routed real network of
  `jucCRSProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.length_encJucCRSSimSlot`: wire-length formula for
  `encJucCRSSimSlot`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSRawPort_query`: definitional equality linking
  `(jucCRSRawPort m).query` to `encJucCRSNetQ m` (whose `enc_structure` supplies
  `encJucCRSNetQ_ssid_polyTime` and `encJucCRSNetQ_query_polyTime`).
* `Cslib.Crypto.Protocols.UC.JointStateCRS.computableInPolyTime_fcomMultiIdealNetPort_party`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.computableInPolyTime_fcomMultiIdealNetPort_backdoor`:
  polynomial-time constructors for routed `fcom.multiSession` network queries.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-! ### Binary simulator state codecs -/

/-- Binary encoding and total polynomial-time decoder for a per-session `JucCRSSimSlot` in field
order `(simCommit, recState, extracted)` via
`encProd (encSilentOption encCRSSimCommit) (encProd encCRSSimRec (encSilentOption encBool))`:
`simCommit` and `recState` are framed and `extracted` is unframed, with both optional fields
using `encSilentOption` (`none ↦ []`, `some x ↦ true :: ...`). Reuses `crsSimCommitDecoder` and
`crsSimRecDecoder`. -/
dec_structure encJucCRSSimSlot jucCRSSimSlotDecoder : JucCRSSimSlot where
  simCommit : (Decoder.option crsSimCommitDecoder),
  recState : crsSimRecDecoder,
  extracted : (Decoder.option Decoder.bool)

/-- Wire length of an encoded `JucCRSSimSlot` in terms of its three encoded fields. -/
theorem length_encJucCRSSimSlot (sl : JucCRSSimSlot) :
    (encJucCRSSimSlot sl).length =
      2 * (encSilentOption encCRSSimCommit sl.simCommit).length +
        2 * (encCRSSimRec sl.recState).length +
        (encSilentOption encBool sl.extracted).length + 2 := by
  enc_len [encJucCRSSimSlot_apply, encJucCRSSimSlotFields]

noncomputable section

/-- Binary encoding and total polynomial-time decoder for `JucCRSSimState m` in field order
`(x, s, wh, wu, wv, wDelta, slots)`: exponents `x` and `s` are encoded in binary (`encNat`), the
four CRS/delta words in `encBits`, and the fixed `Fin m` slot table via `encPi` / `Decoder.pi` as
a framed list (`encList encJucCRSSimSlot`); every field is framed except the last (`slots`). -/
dec_structure encJucCRSSimState jucCRSSimStateDecoder (m : ℕ) : JucCRSSimState m where
  x : Decoder.nat,
  s : Decoder.nat,
  wh : Decoder.bits,
  wu : Decoder.bits,
  wv : Decoder.bits,
  wDelta : Decoder.bits,
  slots : (Decoder.pi (Index := Fin m) jucCRSSimSlotDecoder)

/-- Total binary `WordCodec` for `JucCRSSimState m` backed by `jucCRSSimStateDecoder m`. -/
@[expose] def jucCRSSimWordCodec (m : ℕ) : WordCodec (JucCRSSimState m) :=
  WordCodec.ofDecoder (jucCRSSimStateDecoder m)

end

/-! ### Certified binary word ports for `fcom.multiSession (Fin m)` and `jucCRSProtocol` -/

/-- Certified single-party input word port for `fcom.multiSession (Fin m)`: wraps
`valComInputPort Decoder.bool` via `subSessionInputPort (WordPort.finDecoder m)`
(`encSubSessionInput` framing the unary session index `j : Fin m` in front of the
`CommitmentInput` query). -/
@[expose] def fcomMultiInputPort (m : ℕ) [NeZero m] :
    WordPort (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput :=
  subSessionInputPort (WordPort.finDecoder m) (valComInputPort Decoder.bool)

/-- Certified two-party routed party word port for `fcom.multiSession (Fin m)` and
`jucCRSProtocol F d m`
(`Fin 2 × SubSessionInput (Fin m) CommitmentInput → Option CommitmentOutput`), with reply layout
identical to `fcomPartyPort`. -/
abbrev fcomMultiPartyPort (m : ℕ) [NeZero m] :
    WordPort (Fin 2 × SubSessionInput (Fin m) CommitmentInput) (Option CommitmentOutput) :=
  WordPort.party (fcomMultiInputPort m)

/-- Certified backdoor word port for `fcom.multiSession (Fin m)`: wraps `fcomBackPort` via
`subSessionBackdoorPort (WordPort.finDecoder m)` (`encSubSessionBackdoor` framing the unary session
index `j : Fin m` in front of `CommitmentBackdoor`), with reply layout identical to
`fcomBackPort`. -/
@[expose] def fcomMultiBackPort (m : ℕ) [NeZero m] :
    WordPort (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) :=
  subSessionBackdoorPort (WordPort.finDecoder m) fcomBackPort

/-- Certified corruption-routed ideal network word port for `(fcom.multiSession (Fin m)).toProtocol`
via `WordPort.sum (fcomMultiPartyPort m) (fcomMultiBackPort m)` (`false :: _` for routed party
requests and replies via `fcomMultiPartyPort`, `true :: _` for backdoor requests and replies via
`fcomMultiBackPort`), matching `fcomIdealNetPort`'s reply layout bit-for-bit. -/
abbrev fcomMultiIdealNetPort (m : ℕ) [NeZero m] :
    WordPort (JucIdealNetQ m) JucIdealNetR :=
  WordPort.sum (fcomMultiPartyPort m) (fcomMultiBackPort m)

/-- Binary encoding of `JucCRSNetQ m` in declaration order `(ssid, query)` via
`encProd (encFinEnum (Fin m)) crsCommitRawNetPort.query` (`ssid` framed via `encFinEnum (Fin m)`
in unary, `query` trailing unframed via `crsCommitRawNetPort.query`). -/
enc_structure encJucCRSNetQ (m : ℕ) : JucCRSNetQ m where
  ssid : (encFinEnum (Fin m)),
  query : crsCommitRawNetPort.query

/-- Certified unrouted commitment-channel word port of `jucCRSProtocol F d m`: frames the unary
session index `ssid : Fin m` in front of `crsCommitRawNetPort` via `encJucCRSNetQ m`. -/
@[expose] def jucCRSRawPort (m : ℕ) [NeZero m] : WordPort (JucCRSNetQ m) CRSCommitNetR :=
  WordPort.ofDecoder
    (((Decoder.pair (WordPort.finDecoder m) crsCommitRawNetPort.queryDecoder).map
      (fun p => ⟨p.1, p.2⟩)
      (fun q => (q.ssid, q.query))
      (fun _ => rfl) (fun _ => rfl)) : Decoder (encJucCRSNetQ m))
    crsCommitRawNetPort.replyDecoder

/-- Certified routed real network word port of `jucCRSProtocol F d m` in nested `WordPort.sum`
layout (`false :: _` selects `fcomMultiPartyPort`, `true :: false :: _` selects `jucCRSRawPort`,
`true :: true :: false :: _` selects `crsPartyPort 2`, and `true :: true :: true :: _` selects
`crsBackPort`), matching `crsCommitRealNetPort`'s reply layout bit-for-bit. -/
abbrev jucCRSRealNetPort (m : ℕ) [NeZero m] :
    WordPort (JucCRSRoutedQ m) JucCRSRoutedR :=
  WordPort.sum (fcomMultiPartyPort m) (WordPort.sum (jucCRSRawPort m)
    (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder)))

/-! ### Polynomial-time request projections and ideal query constructors -/

/-- The query encoding of `jucCRSRawPort m` is definitionally `encJucCRSNetQ m`. -/
@[simp] theorem jucCRSRawPort_query (m : ℕ) [NeZero m] :
    (jucCRSRawPort m).query = encJucCRSNetQ m := rfl

/-- Constructing a corrupted-party multi-session `fcom` query `.inl (i, ⟨j, inp⟩)` is computable in
polynomial time into `(fcomMultiIdealNetPort m).query`. -/
@[fun_prop] theorem computableInPolyTime_fcomMultiIdealNetPort_party {m : ℕ} [NeZero m]
    {α : Type} {enc : α ↪ List Bool} (i : Fin 2) {j : α → Fin m} {inp : α → CommitmentInput}
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hinp : ComputableInPolyTime inp enc (valComInputPort Decoder.bool).query) :
    ComputableInPolyTime (fun a => (Sum.inl (i, ⟨j a, inp a⟩) : JucIdealNetQ m))
      enc (fcomMultiIdealNetPort m).query :=
  ComputableInPolyTime.sumInl (fcomMultiPartyPort m).query (fcomMultiBackPort m).query |>.comp
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) i).prod
      (encSubSessionInput_mk_polyTime (Fin m) CommitmentInput (encFinEnum (Fin m))
        (valComInputPort Decoder.bool).query hj hinp))

/-- Constructing a multi-session `fcom` backdoor query `.inr ⟨j, bd⟩` is computable in polynomial
time into `(fcomMultiIdealNetPort m).query`. -/
@[fun_prop] theorem computableInPolyTime_fcomMultiIdealNetPort_backdoor {m : ℕ} [NeZero m]
    {α : Type} {enc : α ↪ List Bool} {j : α → Fin m} {bd : α → CommitmentBackdoor}
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hbd : ComputableInPolyTime bd enc fcomBackPort.query) :
    ComputableInPolyTime (fun a => (Sum.inr ⟨j a, bd a⟩ : JucIdealNetQ m))
      enc (fcomMultiIdealNetPort m).query :=
  ComputableInPolyTime.sumInr (fcomMultiPartyPort m).query (fcomMultiBackPort m).query |>.comp
    (encSubSessionBackdoor_mk_polyTime (Fin m) CommitmentBackdoor (encFinEnum (Fin m))
      fcomBackPort.query hj hbd)

end Cslib.Crypto.Protocols.UC.JointStateCRS
