/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Basic
public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.KunnethDistance
public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.TillichZemor

/-!
# Tillich–Zémor hypergraph product and binary quantum LDPC parity-check family

Barrel module re-exporting the Tillich–Zémor hypergraph product construction [TillichZemor2014]
and its concrete `noncomputable` `O(1)`-LDPC `[[N, Θ(N), Θ(√N)]]` binary CSS parity-check family:

* `CslibFrontier.Foundations.Data.Code.HypergraphProduct.Basic`: block-indexed and `Fin`-indexed
  hypergraph product matrices (`Cslib.Code.hgpHX`, `Cslib.Code.hgpHZ`, `Cslib.Code.hgpQubitEquiv`,
  `Cslib.Code.hgpHXFin`, `Cslib.Code.hgpHZFin`), CSS orthogonality
  (`Cslib.Code.hgpHX_mul_hgpHZ_transpose`, `Cslib.Code.hgpHXFin_mul_hgpHZFin_transpose`), LDPC row
  and column weight bounds, and non-truncation rank bounds.
* `CslibFrontier.Foundations.Data.Code.HypergraphProduct.KunnethDistance`: exact `𝔽₂` Künneth
  logical dimension formula ([TillichZemor2014], Proposition 14; `Cslib.Code.hgp_kunneth_finrank`,
  `Cslib.Code.hgpFin_kunneth_finrank`) and Tillich–Zémor Theorem 15 minimum X- and Z-logical
  weights (`Cslib.Code.hgp_distZ`, `Cslib.Code.hgp_distX`, `Cslib.Code.hgpFin_distZ`,
  `Cslib.Code.hgpFin_distX`, `Cslib.Code.hgpFin_self_distZ`, `Cslib.Code.hgpFin_self_distX`).
* `CslibFrontier.Foundations.Data.Code.HypergraphProduct.TillichZemor`: concrete `noncomputable`
  `O(1)`-LDPC `[[N, Θ(N), Θ(√N)]]` binary CSS family (`Cslib.Code.tzDegree`,
  `Cslib.Code.tzBaseRank`, `Cslib.Code.tillichZemorBase`, `Cslib.Code.tzNumQubits`,
  `Cslib.Code.tzNumChecksX`, `Cslib.Code.tzNumChecksZ`, `Cslib.Code.tzHX`, `Cslib.Code.tzHZ`,
  `Cslib.Code.tzDistLB`) from powered `RotationMap.arithmeticExpander` bipartite Tanner codes
  [SipserSpielman1996] [ReingoldVadhanWigderson2002] and a constant-size Gilbert–Varshamov local
  code [Varshamov1957; MacWilliamsSloane1977], achieving linear rate `K ≥ N / 18`
  (`Cslib.Code.tz_rate_lb`) and matching `Θ(√N)` X- and Z-logical minimum weights
  (`Cslib.Code.tz_distZ`, `Cslib.Code.tz_distX`, `Cslib.Code.tz_sqrt_le_distLB`,
  `Cslib.Code.tz_distZ_le_sqrt`, `Cslib.Code.tz_distX_le_sqrt`).

## Main definitions

* `Cslib.Code.hgpHX`, `Cslib.Code.hgpHZ`: block-indexed hypergraph product parity-check matrices.
* `Cslib.Code.hgpQubitEquiv`, `Cslib.Code.hgpHXFin`, `Cslib.Code.hgpHZFin`: `Fin`-indexed
  hypergraph product matrices.
* `Cslib.Code.tzDegree`, `Cslib.Code.tzBaseRank`, `Cslib.Code.tzNumQubits`,
  `Cslib.Code.tzNumChecksX`, `Cslib.Code.tzNumChecksZ`, `Cslib.Code.tzHX`, `Cslib.Code.tzHZ`,
  `Cslib.Code.tzDistLB`: concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC CSS
  parity-check family.

## References

* [J.-P. Tillich, G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*][TillichZemor2014]
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
-/
