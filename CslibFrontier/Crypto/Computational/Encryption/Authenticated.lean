/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.CPA
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Reductions
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.AEImpliesCCA

/-!
# Authenticated Encryption and Adaptive Chosen-Ciphertext Security

This umbrella module re-exports the formalization of symmetric authenticated encryption
(`AuthenticatedEncryption`) and adaptive chosen-ciphertext security (`INDCCA`) following
[Boneh and Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
Chapter 5 (Section 5.3 and Exercise 5.10(a)) and Chapter 9 (Sections 9.1 and 9.2.2-9.2.3):

* `CslibFrontier.Crypto.Computational.Encryption.Authenticated.CPA`: `CIAdversary`,
  `CCAAdversary`, `SymmetricCipher`, length-checked decryption (`decryptChecked`), ciphertext and
  decryption length bounds, adaptive and one-time IND-CPA security (`cpaGame`, `INDCPA`,
  `cpaOneTimeGame`, `OneTimeINDCPA`, `INDCPA.oneTimeINDCPA`), and impossibility of deterministic
  and zero-expansion CPA-secure ciphers (`not_indcpa_of_deterministic`,
  `not_indcpa_of_ciphertext_length_eq`, Example 5.1 and Exercise 5.10(a)).
* `CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA`: multi-query and
  one-time ciphertext integrity (`ciGame`, `CiphertextIntegrity`, `ciOneTimeGame`,
  `OneTimeCiphertextIntegrity`), authenticated encryption (`AuthenticatedEncryption`,
  `OneTimeAuthenticatedEncryption`), adaptive and one-time CCA security (`ccaGame`, `INDCCA`,
  `ccaOneTimeGame`, `OneTimeINDCCA`), shared encryption-admission policy games (`ciGameOn`,
  `ccaGameOn`), strict-PPT experiment certificates, and multi-query-to-one-time implications.
* `CslibFrontier.Crypto.Computational.Encryption.Authenticated.Reductions`: structural
  per-channel query-budget predicates (`IsEncryptionQueryBounded`, `IsDecryptionQueryBounded`),
  all-reject hybrid games (`ccaRejectGame`, `ccaOneTimeRejectGame`), Theorem 9.1 CPA and CI
  reductions (`ccaToCPAAdversary`, `ccaToCIAtIndexAdversary`, `ccaToCIAdversary`,
  `ccaToCIHiddenBitAdversary`), strict oracle-PPT certificates, exact CPA distribution equivalences,
  and encryption-query preservation.
* `CslibFrontier.Crypto.Computational.Encryption.Authenticated.AEImpliesCCA`: difference-lemma
  decryption-rejection hop, quantitative bounds (9.3') and (9.4') in the decryption-query budget
  `Qd` (`advantage_ccaGame_le`, `advantage_ccaGame_le_two_mul`,
  `guessingAdvantage_guessBit_ccaGame_le`, `guessingAdvantage_guessBit_ccaGame_le_two_mul`, and
  their one-time counterparts), and the asymptotic headlines `AuthenticatedEncryption.indcca`
  (`AE ⇒ CCA`) and `OneTimeAuthenticatedEncryption.oneTimeINDCCA` (`1AE ⇒ 1CCA`, Theorem 9.1).

The generic **Encrypt-then-MAC** composition ([BonehShoup2023], Section 9.4.1, Theorem 9.2,
printed pp. 367–368) and its concrete non-vacuous PRF-based cipher instance ([BonehShoup2023],
Section 5.4.1, Example 5.2 and Theorem 5.2, printed pp. 183–187) are formalized in
`CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC`.

## Specializations and losses relative to Boneh–Shoup Chapter 9

* **Ciphertext space**: a cipher declares its ciphertext space `ctSpace`, every word by default,
  and decryption rejects outside it (`decrypt_eq_none_of_ctSpace_eq_false`). Attack Game 9.1 asks
  for a forgery in `C`, and Attack Game 9.2 for decryption queries in `C`. On a cipher with
  `ctSpace = C`, a forgery outside `C` loses and a decryption query outside `C` is answered with a
  rejection, so the integrity games are the source's on `C`, and `INDCCA` and `OneTimeINDCCA`
  imply the source's CCA and 1CCA security on `C` (and are equivalent to them when `C` is
  efficiently recognizable, as Definition 2.10 requires).
* **Fixed `n`-bit plaintext domain at security parameter `n`**: encryption queries take `n`-bit
  messages (`msg.length = n` in `ciGame`, `m0.length = n ∧ m1.length = n` in `cpaGame` and
  `ccaGame`). Malformed encryption queries return `[]` without invoking `encrypt` or recording a
  challenge ciphertext.
* **Challenge-ciphertext decryption queries in `ccaOracle`**: decryption queries on previously
  returned challenge ciphertexts (`queriedCiphertexts`) are answered with
  `[] = encSilentOption encBits none` (rejection), matching Section 9.2.2's prohibition on
  challenge decryption queries while keeping `ccaOracle` total on all queries.
* **Power-of-two index range in Theorem 9.1**: `ccaToCIAdversary` draws its decryption-query index
  via `sampleDyadicIndex (Qd n - 1)` from fair coins so that it runs in strict polynomial time,
  scaling the CI term by `dyadicSize (Qd n - 1)` (`2` when `Qd n ≤ 1`, and at most `2 * Qd n` once
  `Qd n ≥ 1`). `guessingAdvantage_guessBit_ccaGame_le_two_mul` recovers the `2 * Qd n` factor for
  all `Qd n : ℕ`.

## Implementation notes

* The development is split into four linearly ordered submodules (`CPA` → `IntegrityAndCCA` →
  `Reductions` → `AEImpliesCCA`) re-exported here so downstream callers importing
  `CslibFrontier.Crypto.Computational.Encryption.Authenticated` keep the full public API without
  modification.
* Additional extensions building on `Authenticated` live in sibling modules
  `Authenticated.ConstForgeExtension` (`IND-CCA ⇏ CI`) and `Authenticated.Malleability` (generic
  ciphertext-mauling attacks).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 5.3 (pp. 181–182), Exercise 5.10(a) (p. 211), and Chapter 9,
  Sections 9.1 and 9.2.2–9.2.3 (pp. 357–365).
-/
