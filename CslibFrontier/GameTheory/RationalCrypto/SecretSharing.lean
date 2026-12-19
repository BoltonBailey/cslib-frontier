/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Basic
public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Reconstruction
public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.GeometricProtocol

/-!
# Rational Secret Sharing

Umbrella module re-exporting the rational secret-sharing formalization ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2 and Theorem 8.9):

* `SecretSharing.Basic`: `SecretSharingPrefs` (`U⁺ > U > U⁻`), `outcomeUtility`,
  `criticalStoppingProb`, and `(t, n)` reconstruction model `ReconstructionGame`.
* `SecretSharing.Reconstruction`: Halpern–Teague bounded-round `IDoWDS` impossibility
  (`simultaneousGame`, `gradualReleaseGame`, `uniformRampGame`, `knownHorizonGame`) and the
  randomized geometric stage game (`geometricStageGame`).
* `SecretSharing.GeometricProtocol`: telescoping geometric-stopping utility (`reachProb`,
  `geometricExpectedUtility`) and infinite-horizon cryptographic `GeometricProtocol` (including
  `GeometricProtocol.ofShamir`) with joint share-pooling coalition resilience and sharp thresholds.

**Scope boundary vs `[DodisRabin2007]`, Theorem 8.9:** `IDoWDS` survival is proved on the one-shot
`n`-out-of-`n` stage game `geometricStageGame` (`idowdsIter_geometricStageGame_one`), and only the
`k < n` (`t - 1 < n`) utility-dependent geometric-termination regime is formalized for multi-round
`GeometricProtocol`; fixed-round `k < n/2` and utility-independent `k < n/3` protocols are out of
scope.

## References

* [J. Y. Halpern, V. Teague,
  *Rational Secret Sharing and Multiparty Computation*][HalpernTeague2004]
* [I. Abraham, D. Dolev, R. Gonen, J. Y. Halpern,
  *Distributed Computing Meets Game Theory*][AbrahamDolevGonenHalpern2006]
* [Y. Dodis, T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.5.2 and
  Theorem 8.9
-/
