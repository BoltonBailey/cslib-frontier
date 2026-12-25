/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Circular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Public artifacts for fixed-key bootstrapping

The public artifact is one base public key and one vector encrypting its secret-key bits.
Its encoding is the same one used by the explicit circular-security experiment. A total
native decoder handles arbitrary bit strings, and `validPublicKey` checks canonical
`encPublicKey` framing. The private key remains the base secret word.

## Main definitions

* `Cslib.Crypto.Homomorphic.FixedKey.encPublicKey`: the serialized public artifact.
* `Cslib.Crypto.Homomorphic.FixedKey.publicKeyDecoder`: its total decoder.
* `Cslib.Crypto.Homomorphic.FixedKey.validPublicKey`: canonical public-artifact framing check.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.validPublicKey_encPublicKey`: serialized artifacts validate.
* `Cslib.Crypto.Homomorphic.FixedKey.validPublicKey_eq_true_iff`: exact image characterization.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009], Section 2.
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Turing.MultiTapeTM

/-- Use the joint circular-experiment encoding for the fixed public artifact. -/
abbrev encPublicKey : (List Bool × List (List Bool)) ↪ List Bool :=
  Encryption.encCircularPublicKey

/-- Decode every public string with the standard total framing behavior. -/
def publicKeyDecoder : Decoder encPublicKey := Decoder.bits.pair Decoder.bits.list

@[simp] theorem publicKeyDecoder_decode_enc (pk : List Bool) (encryptedKey : List (List Bool)) :
    publicKeyDecoder.decode (encPublicKey (pk, encryptedKey)) = (pk, encryptedKey) :=
  publicKeyDecoder.decode_enc _

/-- Check whether a raw public-key word is the canonical `encPublicKey` serialization of its
decoded base public key and encrypted-secret vector. -/
def validPublicKey (pk : List Bool) : Bool :=
  encPublicKey (publicKeyDecoder.decode pk) == pk

/-- Every canonically serialized public artifact passes `validPublicKey`. -/
@[simp] theorem validPublicKey_encPublicKey (artifact : List Bool × List (List Bool)) :
    validPublicKey (encPublicKey artifact) = true := by
  simp [validPublicKey, publicKeyDecoder.decode_enc]

/-- Canonical public-key framing holds if and only if `pk` lies in the image of `encPublicKey`. -/
theorem validPublicKey_eq_true_iff (pk : List Bool) :
    validPublicKey pk = true ↔
      ∃ pk₀ encryptedKey, encPublicKey (pk₀, encryptedKey) = pk := by
  simp only [validPublicKey, beq_iff_eq]
  exact ⟨fun h => ⟨(publicKeyDecoder.decode pk).1, (publicKeyDecoder.decode pk).2, h⟩,
    fun ⟨pk₀, encryptedKey, h⟩ => h ▸ by rw [publicKeyDecoder_decode_enc]⟩

end Cslib.Crypto.Homomorphic.FixedKey
