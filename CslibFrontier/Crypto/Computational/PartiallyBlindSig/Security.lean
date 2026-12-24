/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.WitnessIndistinguishability
public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.PartialBlindness
public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.Unforgeability

/-!
# Partial blindness and static-info EUF-CMA for Abe–Okamoto Schnorr-OR signatures

This umbrella module re-exports the security analysis of the Abe–Okamoto CRYPTO 2000 partially
blind Schnorr-OR signature construction over a `PrimeOrderGroupFamily`:

1. **Adaptive interactive signer witness indistinguishability**
   (`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.WitnessIndistinguishability`):
   `pbsWitnessIndistIdealGame_eq` (`0` advantage) and `advantage_pbsWitnessIndistWordGame_le`
   (`≤ 6 / 2 ^ n` with `pbsSampleSignerCoins`).
2. **Adaptive interactive concurrent two-session partial blindness and shared-tag necessity**
   (`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.PartialBlindness`):
   `pbsTwoSessionWordIdealView_false_eq_true` (`0` advantage), `closeTo_pbsTwoSessionWordView`,
   `advantage_pbsTwoSessionWordGame_le` (`≤ 16 / 2 ^ n`), `negligible_pbsTwoSessionWordGame`
   against arbitrarily interleaved (concurrent or sequential) signers, and the distinct-tag
   boundary refutation `not_partialBlindness_diffTag`.
3. **Unblinded static-info ROM EUF-CMA step under `DiscreteLog` and constant-group necessity**
   (`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security.Unforgeability`):
   `pbsForkOutput`, `pbsForkingAdversary`, `isPPTOn_pbsForkingAdversary`,
   `succProbability_eufCmaGame_pbsWordROMScheme_sampled_le`,
   `DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme` (not interactive blind-signature one-more
   unforgeability; `#5293`), and the constant-group boundary refutation
   `not_eufCma_pbsStaticInfo_const_group`.

## Implementation notes

The three security facets live in mutually independent sub-modules under
`CslibFrontier/Crypto/Computational/PartiallyBlindSig/Security/`: witness indistinguishability
and partial blindness depend only on `PartiallyBlindSig.Scheme`, whereas the forking reduction
depends additionally on `PartiallyBlindSig.ForkPass` and `DiscreteLog`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/
