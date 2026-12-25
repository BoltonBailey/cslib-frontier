/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CompositeSig.BUFF
public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
public import CslibFrontier.Crypto.Protocols.CompositeSig.NonSeparability
public import CslibFrontier.Crypto.Protocols.CompositeSig.Spec
public import CslibFrontier.Crypto.Protocols.CompositeSig.StrongUnforgeability

/-!
# LAMPS Composite ML-DSA Signatures (RFC 10073 / RFC 10082)

Umbrella module re-exporting the LAMPS Composite ML-DSA formalization:

* `CslibFrontier.Crypto.Protocols.CompositeSig.Spec`: exact L1 specification of RFC 10073 (X.509)
  and RFC 10082 (CMS) — the 32-byte ASCII domain prefix `"CompositeAlgorithmSignatures2025"`, all
  18 IANA algorithms/OIDs/labels with pairwise prefix-freeness, message representative framing
  `M' = Prefix || Label || len(ctx) || ctx || PH(M)`, Section 4 serialization/deserialization, and
  concrete `ML-DSA + Ed25519` verification/signing.
* `CslibFrontier.Crypto.Protocols.CompositeSig.Combiner`: canonical `WordSignatureScheme`
  combiner, cross-algorithm bit-level framing injectivity, tight hybrid EUF-CMA OR-combiner
  reductions (`eufCma_of_left`, `eufCma_of_right`, `eufCma_of_either`), and a typed
  `ROMSignature.Scheme` combiner bridge compatible with `SigmaProtocol.schnorrROMScheme`.
* `CslibFrontier.Crypto.Protocols.CompositeSig.StrongUnforgeability`: composite SUF-CMA
  reductions when both components are `SUFCMA` and at least one is deterministic
  (`sufCma_of_detRight`, `sufCma_of_detLeft`, `sufCma_of_both_and_one_det`), paired with defensive
  RFC 10073 Section 9.2.2 counterexamples for single-component malleability pass-through and
  randomized mix-and-match attacks.
* `CslibFrontier.Crypto.Protocols.CompositeSig.NonSeparability`: prefix-guarded standalone
  anti-stripping, cross-algorithm/cross-context non-separability, fresh-message component
  unforgeability, and the defensive missing-domain-prefix stripping counterexample.
* `CslibFrontier.Crypto.Protocols.CompositeSig.BUFF`: public-key-bound BUFF transform achieving
  `CEO`, strong `DEO` (`UEO = CEO ∧ DEO`), and `MBS` under `CollisionResistant H`, plus a
  specialized uniform-message (no auxiliary leakage, no signing oracle) non-resignability step
  (`BuffUniformNRROM`) in the Random Oracle Model with concrete bound `(Q + 1) / 2 ^ n` (falling
  short of full Cremers et al. 2021 `NR`), paired with a defensive missing-public-key-binding
  `CEO` counterexample.
-/
