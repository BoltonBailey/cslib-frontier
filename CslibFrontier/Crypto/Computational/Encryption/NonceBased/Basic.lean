/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Nonce-based symmetric encryption syntax and typed query records

This lightweight leaf module defines the core syntax of a deterministic nonce-based symmetric
cipher with associated data (`NonceCipher`, [BonehShoup2023], Section 5.5, printed pp. 201–202,
and Section 9.5, printed p. 378), together with its structural correctness (`Correct`), tidiness
(`Tidy`), and structured encryption/decryption/forgery query records (`EncQuery`, `Forgery`,
`DecQuery`).

It publicly imports only `CslibFrontier.Init` (zero Turing-machine, word-encoding, or
polynomial-time imports), so typed AEAD constructions (such as chunked streaming, nonce-extension,
SIV, or protocol-level ciphers) can import `NonceBased.Basic` without pulling in computational
complexity machinery. Chosen-plaintext games, canonical word codecs, and asymptotic security
definitions live in the companion modules `NonceBased.CPA`, `NonceBased.IntCtxt`, `NonceBased.AE`,
`NonceBased.MRAE`, and `NonceBased.Committing` (all re-exported by `NonceBased`).

## Main definitions

* `Cslib.Crypto.NonceCipher`: deterministic nonce-based cipher with associated data.
* `Cslib.Crypto.NonceCipher.Correct`: decryption recovers every honestly encrypted message.
* `Cslib.Crypto.NonceCipher.Tidy`: re-encryption reproduces every accepted ciphertext.
* `Cslib.Crypto.NonceCipher.EncQuery`, `Cslib.Crypto.NonceCipher.Forgery`,
  `Cslib.Crypto.NonceCipher.DecQuery`: structured encryption, forgery, and decryption query records
  for nonce-based AEAD games.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (syntax and correctness, printed pp. 201–202) and Section 9.5 (associated-data
  syntax, printed p. 378).
-/

public section

namespace Cslib.Crypto

/-- A deterministic nonce-based symmetric cipher with key space `K`, message space `M`,
associated-data space `D`, ciphertext space `C`, and nonce space `N` ([BonehShoup2023],
Section 5.5, printed pp. 201–202, for `D = Unit`; Section 9.5, printed p. 378, with associated
data). -/
structure NonceCipher (K M D C N : Type) where
  /-- Deterministically encrypt message `m` with associated data `d` and nonce `nonce` under key
  `k`. -/
  encrypt : K → M → D → N → C
  /-- Deterministically decrypt ciphertext `c` with associated data `d` and nonce `nonce` under
  key `k`, returning `none` on rejection. -/
  decrypt : K → C → D → N → Option M

namespace NonceCipher

variable {K M D C N : Type}

/-- Perfect decryption correctness ([BonehShoup2023], Section 5.5, printed p. 202; Section 9.5,
printed p. 378): decrypting a ciphertext under the same key, associated data, and nonce recovers
the plaintext. -/
@[expose]
def Correct (E : NonceCipher K M D C N) : Prop :=
  ∀ k m d nonce, E.decrypt k (E.encrypt k m d nonce) d nonce = some m

/-- Tidiness for a nonce-based cipher: whenever decryption accepts a ciphertext `c` and returns
`some m`, re-encrypting `m` under the same `(k, d, nonce)` reproduces `c`. -/
@[expose]
def Tidy (E : NonceCipher K M D C N) : Prop :=
  ∀ k c d nonce m, E.decrypt k c d nonce = some m → E.encrypt k m d nonce = c

/-- Structured encryption query `(msg, ad, nonce)` for nonce-based AEAD games. -/
structure EncQuery (M D N : Type) where
  /-- Plaintext message to encrypt. -/
  msg : M
  /-- Associated data authenticated alongside the ciphertext. -/
  ad : D
  /-- Nonce supplied to deterministic encryption. -/
  nonce : N
deriving DecidableEq

/-- A ciphertext-associated-data-nonce triple `(ct, ad, nonce)` logged by encryption, queried on a
decryption or verification channel, or submitted as a candidate forgery in nonce-based AEAD games
([BonehShoup2023], Section 9.5, Attack Game 9.3, printed p. 379). -/
structure Forgery (C D N : Type) where
  /-- Ciphertext submitted for decryption, verification, or forgery. -/
  ct : C
  /-- Associated data bound to the ciphertext. -/
  ad : D
  /-- Nonce bound to the ciphertext. -/
  nonce : N
deriving DecidableEq

/-- Reducible alias for `Forgery` used on decryption and verification channels. -/
abbrev DecQuery (C D N : Type) : Type := Forgery C D N

end NonceCipher

end Cslib.Crypto
