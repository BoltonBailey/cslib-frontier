/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Security
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong

/-!
# RFC 8032 EdDSA Cofactor Taxonomy and BUFF Security

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy`: RFC 8032 Ed25519 cofactored vs. cofactorless
  verification taxonomy, canonical vs. non-canonical `S` and small-order key checks, and explicit
  defensive counterexamples (torsion-`R` and torsion-`A` verification divergence, `S + L`
  malleability, and small-order key MBS and malicious-key CEO/DEO collapse).
* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Security`: certified uniform strict-PPT EdDSA EUF-CMA
  under `PrimeOrderGroupFamily.DiscreteLog`, canonical typed EdDSA completeness and response
  uniqueness, BUFF ROM bounds (`MBS`, `CEO`, `DEO`, `NR`), and the missing-`pk`-in-hash
  plain-Schnorr DEO counterexample.
* `CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong`: certified uniform strict-PPT `SUF-CMA`
  security of canonical EdDSA (`eddsaStrictNativeROMScheme`, enforcing canonical scalar encoding
  `S < q`) under `PrimeOrderGroupFamily.DiscreteLog` via an explicit certified two-pass native
  forking adversary (`schnorrSufForkingAdversary`).
-/
