/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.SumCodec
public import CslibFrontier.Crypto.Protocols.SFrame.Confidentiality
public import CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi

/-!
# Core Polytime Encodings and Hybrid Vector Helper for RFC 9605 SFrame

This module provides SFrame-specific framed encodings and hybrid-vector assembly shared by the
forgery and confidentiality strict oracle-PPT certificates:

* Framed `enc_structure` encodings for SFrame queries and challenger states (`encMuEncQuery`,
  `encMuVerQuery`, `encMuTruncTagState`, `encMuCpaState`) and named compound input/reply
  abbreviations (`encEtMEncInput`, `encEtMAuthInput`, `encMuEncReply`, `encAeadEncInput`,
  `encMuCpaReply`).
* Piecewise `Fin u` hybrid vector assembly (`computableInPolyTime_finFn_hybrid`).

Generic two-channel `sumElimCodec` combinators and bounded-growth stateful simulation live in
`CslibFrontier.Computability.Probabilistic.Oracle.SumCodec`, and nested `simulateState`
commutation/fusion lemmas live in `CslibFrontier.Languages.Probabilistic.Oracle.SimulateState`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.encMuEncQuery`, `Cslib.Crypto.Protocols.SFrame.encMuVerQuery`,
  `Cslib.Crypto.Protocols.SFrame.encMuTruncTagState`,
  `Cslib.Crypto.Protocols.SFrame.encMuCpaState`: framed encodings for SFrame queries and states.

## Main results

* `Cslib.Crypto.Protocols.SFrame.computableInPolyTime_finFn_hybrid`: polynomial-time assembly of a
  piecewise `< j / = j / > j` hybrid vector on `Fin u`.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Canonical Framed Encodings for SFrame Queries and States -/

section Encodings

variable {CTR AAD PT CT : Type}

/-- Framed tuple encoding of `MuEncQuery u CTR AAD PT`. -/
enc_structure encMuEncQuery (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encPT : PT ↪ List Bool) : MuEncQuery u CTR AAD PT where
  user : (encFinEnum (Fin u)), ctr : encCTR, aad : encAAD, pt : encPT

/-- Framed tuple encoding of `MuVerQuery u CTR AAD CT τ`. -/
enc_structure encMuVerQuery (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encCT : CT ↪ List Bool) (τ : ℕ) : MuVerQuery u CTR AAD CT τ where
  user : (encFinEnum (Fin u)), ctr : encCTR, aad : encAAD, ct : encCT, tag : (encBitVec τ)

/-- Framed tuple encoding of `MuTruncTagState u CTR AAD CT τ`. -/
enc_structure encMuTruncTagState (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encCT : CT ↪ List Bool) (τ : ℕ) : MuTruncTagState u CTR AAD CT τ where
  log : (encList (encMuVerQuery u encCTR encAAD encCT τ)), won : encBool

/-- Framed tuple encoding of `MuCpaState u CTR`. -/
enc_structure encMuCpaState (u : ℕ) (encCTR : CTR ↪ List Bool) : MuCpaState u CTR where
  ok : encBool, seen : (encList (encProd (encFinEnum (Fin u)) encCTR))

/-- Framed tuple encoding of an Encrypt-then-MAC encryption input `(encKey, nonce, pt)`. -/
abbrev encEtMEncInput {EncKey Nonce PT : Type} (encEncKey : EncKey ↪ List Bool)
    (encNonce : Nonce ↪ List Bool) (encPT : PT ↪ List Bool) :
    EncKey × Nonce × PT ↪ List Bool :=
  encProd encEncKey (encProd encNonce encPT)

/-- Framed tuple encoding of an Encrypt-then-MAC authentication input `(nonce, aad, ct)`. -/
abbrev encEtMAuthInput {Nonce AAD CT : Type} (encNonce : Nonce ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encCT : CT ↪ List Bool) :
    Nonce × AAD × CT ↪ List Bool :=
  encProd encNonce (encProd encAAD encCT)

/-- Framed tuple encoding of a multi-user Encrypt-then-MAC encryption query paired with its
ciphertext-and-truncated-tag reply. -/
abbrev encMuEncReply (u : ℕ) {CTR AAD PT CT : Type} (τ : ℕ) (encCTR : CTR ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encPT : PT ↪ List Bool) (encCT : CT ↪ List Bool) :
    MuEncQuery u CTR AAD PT × (CT × BitVec τ) ↪ List Bool :=
  encProd (encMuEncQuery u encCTR encAAD encPT) (encProd encCT (encBitVec τ))

/-- Framed tuple encoding of a base `NonceCipher` encryption input `(aeadKey, pt, aad, nonce)`. -/
abbrev encAeadEncInput {AEADKey PT AAD Nonce : Type} (encAEADKey : AEADKey ↪ List Bool)
    (encPT : PT ↪ List Bool) (encAAD : AAD ↪ List Bool) (encNonce : Nonce ↪ List Bool) :
    AEADKey × PT × AAD × Nonce ↪ List Bool :=
  encProd encAEADKey (encProd encPT (encProd encAAD encNonce))

/-- Framed tuple encoding of a multi-user SFrame `mu-IND$-CPA` encryption query paired with its
optional ciphertext reply. -/
abbrev encMuCpaReply (u : ℕ) {CTR AAD PT CT : Type} (encCTR : CTR ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encPT : PT ↪ List Bool) (encCT : CT ↪ List Bool) :
    MuEncQuery u CTR AAD PT × Option CT ↪ List Bool :=
  encProd (encMuEncQuery u encCTR encAAD encPT) (encSilentOption encCT)

end Encodings

/-! ## 2. Piecewise Hybrid Vector Assembly -/

/-- Piecewise hybrid vector assembly on `Fin u`: selects `fLt` for `i < j`, `fEq` for `i = j`,
and `fGt` for `i > j`. -/
theorem computableInPolyTime_finFn_hybrid {u : ℕ} {In Out : Type}
    {encIn : In ↪ List Bool} {encOut : Out ↪ List Bool}
    {fLt fGt : In → Fin u → Out} {fEq : In → Out} (j : Fin u)
    (hfLt : ∀ i : Fin u, i.val < j.val → ComputableInPolyTime (fun p => fLt p i) encIn encOut)
    (hfEq : ComputableInPolyTime fEq encIn encOut)
    (hfGt : ∀ i : Fin u, ¬i.val < j.val → i ≠ j →
      ComputableInPolyTime (fun p => fGt p i) encIn encOut) :
    ComputableInPolyTime
      (fun p => fun i : Fin u => if i.val < j.val then fLt p i else if i = j then fEq p
        else fGt p i)
      encIn (encFinFn u encOut) := by
  refine ComputableInPolyTime.finFn fun i => ?_
  by_cases hlt : i.val < j.val
  · simpa only [hlt, ↓reduceIte] using hfLt i hlt
  · by_cases heq : i = j
    · subst heq
      simpa only [Nat.lt_irrefl, ↓reduceIte] using hfEq
    · simpa only [hlt, heq, ↓reduceIte] using hfGt i hlt heq

end Cslib.Crypto.Protocols.SFrame
