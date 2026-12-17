/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for `fAuthGMW`-Hybrid Malicious GMW and `fsfe`

Defines total polynomial-time binary `WordPort` presentations for the ideal SFE functionality
`fsfe (MPC.circuitFunctionality n wIn wOut C)` (`sfeInputPort`, `sfePartyPort`, `sfeBackPort`,
`gmwAuthIdealNetPort`) and the real `fAuthGMW`-hybrid network (`gmwAuthRealNetPort`, reusing
`WordPort.ofDecoder Decoder.unit Decoder.unit`, `authGMWPartyPort`, `authGMWBackPort`, and
`authGMWIdealNetPort` from `CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete`),
together with finiteness witnesses and constant encoded reply-length bounds for `sfePartyPort`,
`sfeBackPort`, and `GMWAuthRealR n wOut`.

## Model boundary

Every construction belongs to this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) toward
`#1212` (fixed-circuit `PPTCertificate` packaging and UC realization over these ports are in
`MaliciousGMW.Certificates` and `MaliciousGMW.Realize`). No equivalence with interactive Turing
machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sfeInputPort`, `Cslib.Crypto.Protocols.UC.sfePartyPort`,
  `Cslib.Crypto.Protocols.UC.sfeBackPort`, `Cslib.Crypto.Protocols.UC.gmwAuthIdealNetPort`:
  binary word ports for `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.gmwAuthRealNetPort`:
  binary word port for `maliciousGMWAuthProtocol` reusing `authGMWIdealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.finite_sfeInput`, `Cslib.Crypto.Protocols.UC.finite_sfeOutput`,
  `Cslib.Crypto.Protocols.UC.finite_sfeBackdoor`,
  `Cslib.Crypto.Protocols.UC.finite_gmwAuthIdealR`,
  `Cslib.Crypto.Protocols.UC.finite_gmwAuthRealR`,
  `Cslib.Crypto.Protocols.UC.finite_finGateOp`,
  `Cslib.Crypto.Protocols.UC.finite_finWireOp`,
  `Cslib.Crypto.Protocols.UC.finite_boundedAuthState`: finiteness witnesses
  for fixed `n, wIn, wOut, M`.
* `Cslib.Crypto.Protocols.UC.length_sfePartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_sfeBackPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_gmwAuthRealNetPort_reply_le`: constant reply-length bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Decoders and payload equivalences for `fsfe` -/

private def sfeInputEquiv (In : Type) : SFEInput In ≃ Option In :=
  port_equiv% (SFEInput In ≃ Option In)
    | .input v <=> some v
    | .query <=> none

private def sfeOutputEquiv (Out : Type) : SFEOutput Out ≃ Option Out :=
  port_equiv% (SFEOutput Out ≃ Option Out)
    | .output v <=> some v
    | .aborted <=> none

private def sfeBackdoorEquiv (n : ℕ) : SFEBackdoor n ≃ Option (Option (Fin n)) :=
  port_equiv% (SFEBackdoor n ≃ Option (Option (Fin n)))
    | .query <=> none
    | .abort <=> some none
    | .deliver i <=> some (some i)

/-- Binary encoding and total polynomial-time decoder for `SFEStatus n`. -/
private dec_structure encSFEStatus sfeStatusDecoder (n : ℕ) : SFEStatus n where
  submitted : (Decoder.bitString n), delivered : (Decoder.bitString n), aborted : Decoder.bool

private def sfeBackdoorReplyEquiv (n : ℕ) : SFEBackdoorReply n ≃ Option (SFEStatus n) :=
  port_equiv% (SFEBackdoorReply n ≃ Option (SFEStatus n))
    | .ack <=> none
    | .status st <=> some st

/-! ### Certified binary word ports -/

/-- Total binary word port for single-party `SFEInput (BitString wIn)` /
`SFEOutput (BitString wOut)` messages. Queries encode as `Option (BitString wIn)` (`none` for
`.query`, `some v` for `.input v` via `Decoder.bitString wIn`); replies encode as
`Option (BitString wOut)` (`none` for `.aborted`, `some v` for `.output v` via
`Decoder.bitString wOut`), fitting in at most `wOut + 2` bits with party-reply `Option` framing in
`sfePartyPort`. -/
def sfeInputPort (wIn wOut : ℕ) :
    WordPort (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) :=
  WordPort.ofEquiv (sfeInputEquiv (BitString wIn)) (Decoder.option (Decoder.bitString wIn))
    (sfeOutputEquiv (BitString wOut)) (Decoder.option (Decoder.bitString wOut))

/-- Total binary party word port for `fsfe` over `n ≥ 1` parties (`[NeZero n]`) with `wIn`-bit
inputs and `wOut`-bit outputs. Built via `WordPort.party`, so `WordPort.computable_partyIndex`
discharges **unary** `Fin n` party-index decoding (`encFinEnum (Fin n)`, length `< n`)
automatically. -/
abbrev sfePartyPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (Fin n × SFEInput (BitString wIn)) (Option (SFEOutput (BitString wOut))) :=
  WordPort.party (sfeInputPort wIn wOut)

/-- Total binary backdoor word port for `n`-party `fsfe` (`[NeZero n]`). Queries encode as
`Option (Option (Fin n))` (`none` for `.query`, `some none` for `.abort`, `some (some i)` for
`.deliver i` using **unary** `Fin n` via `WordPort.finDecoder n` / `encFinEnum (Fin n)`); replies
encode as `Option (SFEStatus n)` (`none` for `.ack`, `some st` for `.status st` with
`w = (submitted, delivered, aborted)` via `Decoder.bitString n`). -/
def sfeBackPort (n : ℕ) [NeZero n] : WordPort (SFEBackdoor n) (SFEBackdoorReply n) :=
  WordPort.ofEquiv (sfeBackdoorEquiv n) (Decoder.option (Decoder.option (WordPort.finDecoder n)))
    (sfeBackdoorReplyEquiv n) (Decoder.option (sfeStatusDecoder n))

/-- Total binary ideal-network word port for `fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
abbrev gmwAuthIdealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  WordPort.sum (sfePartyPort n wIn wOut) (sfeBackPort n)

/-- Total binary routed real-network word port for `maliciousGMWAuthProtocol n wIn wOut C`. -/
abbrev gmwAuthRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) :=
  WordPort.sum (sfePartyPort n wIn wOut)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n))

/-! ### Finiteness witnesses for fixed parameters -/

/-- `SFEInput (BitString wIn)` is finite for every fixed `wIn`. -/
theorem finite_sfeInput (wIn : ℕ) : Finite (SFEInput (BitString wIn)) :=
  Finite.of_equiv _ (sfeInputEquiv (BitString wIn)).symm

/-- `SFEOutput (BitString wOut)` is finite for every fixed `wOut`. -/
theorem finite_sfeOutput (wOut : ℕ) : Finite (SFEOutput (BitString wOut)) :=
  Finite.of_equiv _ (sfeOutputEquiv (BitString wOut)).symm

/-- `SFEBackdoor n` is finite for every fixed `n`. -/
theorem finite_sfeBackdoor (n : ℕ) : Finite (SFEBackdoor n) :=
  Finite.of_equiv _ (sfeBackdoorEquiv n).symm

/-- `SFEStatus n` is finite for every fixed `n`. -/
private theorem finite_sfeStatus (n : ℕ) : Finite (SFEStatus n) :=
  Finite.of_equiv ((Fin n → Bool) × (Fin n → Bool) × Bool)
    { toFun := fun (s, d, a) => ⟨s, d, a⟩
      invFun := fun st => (st.submitted, st.delivered, st.aborted)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- `SFEBackdoorReply n` is finite for every fixed `n`. -/
private theorem finite_sfeBackdoorReply (n : ℕ) : Finite (SFEBackdoorReply n) := by
  have := finite_sfeStatus n
  exact Finite.of_equiv _ (sfeBackdoorReplyEquiv n).symm

/-- `GMWAuthIdealR n wOut` is finite for every fixed `n` and `wOut`. -/
theorem finite_gmwAuthIdealR (n wOut : ℕ) : Finite (GMWAuthIdealR n wOut) := by
  have := finite_sfeOutput wOut
  have := finite_sfeBackdoorReply n
  infer_instance

/-- `GMWAuthRealR n wOut` is finite for every fixed `n` and `wOut`. -/
theorem finite_gmwAuthRealR (n wOut : ℕ) : Finite (GMWAuthRealR n wOut) := by
  have := finite_sfeOutput wOut
  have := finite_authGMWOutput
  have := finite_authGMWBackR n
  infer_instance

/-- `FinGateOp M` is finite for every fixed `M`. -/
theorem finite_finGateOp (M : ℕ) : Finite (FinGateOp M) :=
  Finite.of_equiv (Bool ⊕ Fin M ⊕ (Fin M × Fin M) ⊕ (Fin M × Fin M))
    { toFun
        | .inl b => .const b
        | .inr (.inl w) => .not w
        | .inr (.inr (.inl (w₁, w₂))) => .xor w₁ w₂
        | .inr (.inr (.inr (w₁, w₂))) => .and w₁ w₂
      invFun
        | .const b => .inl b
        | .not w => .inr (.inl w)
        | .xor w₁ w₂ => .inr (.inr (.inl (w₁, w₂)))
        | .and w₁ w₂ => .inr (.inr (.inr (w₁, w₂)))
      left_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- `FinWireOp n M` is finite for every fixed `n` and `M`. -/
theorem finite_finWireOp (n M : ℕ) : Finite (FinWireOp n M) := by
  have := finite_finGateOp M
  exact Finite.of_equiv (Fin n ⊕ FinGateOp M)
    { toFun
        | .inl i => .input i
        | .inr op => .gate op
      invFun
        | .input i => .inl i
        | .gate op => .inr op
      left_inv := fun x => by rcases x with _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- `BoundedAuthState n M` is finite for every fixed `n` and `M`. -/
theorem finite_boundedAuthState (n M : ℕ) : Finite (BoundedAuthState n M) := by
  have := finite_finWireOp n M
  exact Finite.of_equiv
    ((Fin M → Option Bool) × (Fin M → Fin n → Option Bool) ×
      (Fin M → Fin n → Option (FinWireOp n M)) × (Fin M → Fin n → Fin n → Bool) ×
      (Fin M → Fin n → Bool) × Bool)
    { toFun := fun (w, iv, wc, ov, op, ab) => ⟨w, iv, wc, ov, op, ab⟩
      invFun := fun b => (b.wires, b.inputVal, b.wireCmd, b.openVote, b.opened, b.aborted)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- `BoundedAuthState n M` is nonempty for every `n` and `M`. -/
theorem nonempty_boundedAuthState (n M : ℕ) : Nonempty (BoundedAuthState n M) := ⟨{}⟩

/-! ### Constant encoded reply-length bounds -/

/-- Constant reply-length upper bound for `sfePartyPort n wIn wOut`. -/
theorem length_sfePartyPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : Option (SFEOutput (BitString wOut))) :
    ((sfePartyPort n wIn wOut).reply r).length ≤ wOut + 2 := by
  rcases r with _ | (_ | _) <;>
    simp [sfePartyPort, WordPort.party, sfeInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      sfeOutputEquiv]

/-- Constant reply-length upper bound for `sfeBackPort n`. -/
theorem length_sfeBackPort_reply_le (n : ℕ) [NeZero n] (r : SFEBackdoorReply n) :
    ((sfeBackPort n).reply r).length ≤ 4 * n + 8 := by
  cases r with
  | ack => simp [sfeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, sfeBackdoorReplyEquiv]
  | status st =>
    simp [sfeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, sfeBackdoorReplyEquiv]
    omega

/-- Constant reply-length upper bound for `gmwAuthRealNetPort n wIn wOut`. -/
theorem length_gmwAuthRealNetPort_reply_le (n wIn wOut : ℕ) [NeZero n]
    (r : GMWAuthRealR n wOut) :
    ((gmwAuthRealNetPort n wIn wOut).reply r).length ≤ max wOut (3 * n) + 14 := by
  rcases r with rP | ⟨⟩ | rSub
  · have := length_sfePartyPort_reply_le n wIn wOut rP
    enc_len [gmwAuthRealNetPort, WordPort.sum]
  · simp [gmwAuthRealNetPort, WordPort.sum, WordPort.ofDecoder]
  · have h := length_authGMWIdealNetPort_reply_le n rSub
    dsimp only [authGMWDummyReplyBound, authGMWBackReplyBound] at h
    enc_len [gmwAuthRealNetPort, WordPort.sum] at h ⊢

end Cslib.Crypto.Protocols.UC
