/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.MRAE
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Committing

/-!
# Nonce-based symmetric encryption and canonical AEAD security spine

This umbrella module re-exports the canonical nonce-based authenticated encryption with associated
data (AEAD) spine over `Cslib.Crypto.NonceCipher`:

* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic`: lightweight typed core
  (`NonceCipher`, `Correct`, `Tidy`, `EncQuery`, `Forgery`, `DecQuery`) importing only
  `CslibFrontier.Init` (zero Turing-machine, encoding, or polynomial-time imports).
* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA`: left-or-right CPA
  (`cpaOracle`, `cpaExperiment`, `eval_cpaExperiment`), `enc_structure` query encodings and
  parameter-free canonical word codecs (`unitCPACodec`, `adCPACodec`, `encQueryCodec`,
  `intCtxtTwoChannelCodec`, `aeadTwoChannelCodec`), length-bound predicates (`CiphertextLengthLE`,
  `DecryptionLengthLE`), and asymptotic `INDCPA` / `INDCPAAD` ([BonehShoup2023], Sections 5.5 and
  9.5, printed pp. 201–202 and 378).
* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt`: Boneh–Shoup Attack
  Game 9.3 single-forgery ciphertext integrity (`IntCtxtState`, `intCtxtOracle`, `intCtxtWins`,
  `intCtxtExperiment`, `ciGame`, `CiphertextIntegrity`, `AEAD`, [BonehShoup2023], Section 9.5,
  printed p. 379), multi-verification-query ciphertext integrity (`VerifyIntCtxtState`,
  `verifyIntCtxtOracle`, `verifyIntCtxtExperiment`, `verifyIntCtxtGame`, `INTCTXT`), and the
  certified implication `INTCTXT.ciphertextIntegrity`.
* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE`: real-or-random nonce-respecting
  authenticated encryption (`aeRealOracle`, `aeIdealOracle`, `aeRealGame`, `aeIdealGame`, `AE`)
  and certified uniform strict oracle-PPT implications `AE.indcpaAD`, `AE.intCtxt`,
  `AE.ciphertextIntegrity`, and `AE.aead` with concrete advantage bounds.
* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.MRAE`: real-or-random
  misuse-resistant authenticated encryption (`mraeRealOracle`, `mraeIdealOracle`, `mraeRealGame`,
  `mraeIdealGame`, `MRAE`, modeled on Rogaway and Shrimpton, EUROCRYPT 2006) and certified
  implications `MRAE.ae`, `MRAE.indcpaAD`, `MRAE.intCtxt`, `MRAE.ciphertextIntegrity`, and
  `MRAE.aead`.
* `CslibFrontier.Crypto.Computational.Encryption.NonceBased.Committing`: key-committing and
  full context-and-message-committing AEAD (`CMTClaim`, `CMTCollision`, `IsCMT1Collision`,
  `IsCMT4Collision`, `cmt1Experiment`, `cmt4Experiment`, `CMT1`, `CMT4`, modeled on Bellare and
  Hoang, EUROCRYPT 2022), structural characterizations under `Correct` and `Tidy`, and the
  implication `CMT4.cmt1`.

Nonce-based counter mode, Theorem 5.6, and the unscaled-nonce counter-overlap separation remain in
`CslibFrontier.Crypto.Computational.Encryption.NonceCTR`, importing this module unchanged.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (printed pp. 201-204; syntax and Attack Game 5.3 on pp. 201-202) and Section 9.5
  (printed pp. 377-379; Definitions 9.7-9.9 and Attack Game 9.3 on pp. 378-379).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2.1 (Definition 5.4, pp. 152–153).
-/
