/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.JointState
public import CslibFrontier.Crypto.Protocols.UC.WordInterface

/-!
# Generic binary word ports for joint-state sub-session interfaces

This module defines generic `enc_structure` binary wire encodings, total polynomial-time decoders,
and `WordPort` wrappers lifting arbitrary single-session `WordPort` interfaces to `SubSessionInput
SID SubIn` and `SubSessionBackdoor SID BackQ` over any session identifier type `SID` with decoder
`sidDecoder : Decoder encSID` (#11155, #1212, #8377, #5293).

## Model boundary

Every definition is infrastructure for this library's static-corruption, pull-based, uniform
strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with ITM UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSubSessionInput`,
  `Cslib.Crypto.Protocols.UC.encSubSessionBackdoor`: `enc_structure` wire encodings for
  `SubSessionInput` and `SubSessionBackdoor`.
* `Cslib.Crypto.Protocols.UC.subSessionInputDecoder`,
  `Cslib.Crypto.Protocols.UC.subSessionBackdoorDecoder`: total polynomial-time decoders for
  `encSubSessionInput` and `encSubSessionBackdoor`.
* `Cslib.Crypto.Protocols.UC.subSessionInputPort`,
  `Cslib.Crypto.Protocols.UC.subSessionBackdoorPort`: `WordPort` wrappers for multi-session party
  and backdoor requests.

## Main results

* `Cslib.Crypto.Protocols.UC.subSessionBackdoorPort_query`,
  `Cslib.Crypto.Protocols.UC.subSessionBackdoorPort_reply`: query and reply simp equations for
  `subSessionBackdoorPort`.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Reusable `enc_structure` encodings for multi-session wire records -/

/-- Binary encoding of `SubSessionInput SID SubIn` in field order `(ssid, input)` via
`encProd encSID encIn`. -/
enc_structure encSubSessionInput (SID : Type) (SubIn : Type)
    (encSID : SID ↪ List Bool) (encIn : SubIn ↪ List Bool) : SubSessionInput SID SubIn where
  ssid : encSID, input : encIn

/-- Binary encoding of `SubSessionBackdoor SID BackQ` in field order `(ssid, query)` via
`encProd encSID encBackQ`. -/
enc_structure encSubSessionBackdoor (SID : Type) (BackQ : Type)
    (encSID : SID ↪ List Bool) (encBackQ : BackQ ↪ List Bool) :
    SubSessionBackdoor SID BackQ where
  ssid : encSID, query : encBackQ

/-- Decoder for `SubSessionInput SID SubIn`. -/
@[expose]
def subSessionInputDecoder {SID SubIn : Type} {encSID : SID ↪ List Bool}
    {encIn : SubIn ↪ List Bool} (sidDecoder : Decoder encSID) (inDecoder : Decoder encIn) :
    Decoder (encSubSessionInput SID SubIn encSID encIn) :=
  (Decoder.pair sidDecoder inDecoder).map
    (fun p => { ssid := p.1, input := p.2 })
    (fun req => (req.ssid, req.input))
    (fun _ => rfl) (fun _ => rfl)

/-- Decoder for `SubSessionBackdoor SID BackQ`. -/
@[expose]
def subSessionBackdoorDecoder {SID BackQ : Type} {encSID : SID ↪ List Bool}
    {encBackQ : BackQ ↪ List Bool} (sidDecoder : Decoder encSID)
    (backDecoder : Decoder encBackQ) :
    Decoder (encSubSessionBackdoor SID BackQ encSID encBackQ) :=
  (Decoder.pair sidDecoder backDecoder).map
    (fun p => { ssid := p.1, query := p.2 })
    (fun req => (req.ssid, req.query))
    (fun _ => rfl) (fun _ => rfl)

/-- Port wrapper for `SubSessionInput SID SubIn`. -/
@[expose]
def subSessionInputPort {SID SubIn Out : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort SubIn Out) :
    WordPort (SubSessionInput SID SubIn) Out where
  query := encSubSessionInput SID SubIn encSID port.query
  queryDecoder := subSessionInputDecoder sidDecoder port.queryDecoder
  reply := port.reply
  replyDecoder := port.replyDecoder

/-- Wrap a single-session backdoor port `port : WordPort BackQ BackR` with session identifiers
`SID` using `encSubSessionBackdoor`. -/
@[expose]
def subSessionBackdoorPort {SID BackQ BackR : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort BackQ BackR) :
    WordPort (SubSessionBackdoor SID BackQ) BackR where
  query := encSubSessionBackdoor SID BackQ encSID port.query
  queryDecoder := subSessionBackdoorDecoder sidDecoder port.queryDecoder
  reply := port.reply
  replyDecoder := port.replyDecoder

@[simp] theorem subSessionBackdoorPort_query {SID BackQ BackR : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort BackQ BackR) :
    (subSessionBackdoorPort sidDecoder port).query =
      encSubSessionBackdoor SID BackQ encSID port.query := rfl

@[simp] theorem subSessionBackdoorPort_reply {SID BackQ BackR : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (port : WordPort BackQ BackR) :
    (subSessionBackdoorPort sidDecoder port).reply = port.reply := rfl

end Cslib.Crypto.Protocols.UC
