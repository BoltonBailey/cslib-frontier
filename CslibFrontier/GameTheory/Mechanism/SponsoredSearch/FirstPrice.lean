/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.FullInfo
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Mechanism
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Sawtooth
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Bernstein
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Bayesian

/-!
# Generalized first price (GFP) sponsored search auction

Umbrella module re-exporting the unit-weight generalized first price (GFP) sponsored search auction
formalization ([LahaiePennockSaberiVohra2007], Chapter 28, §§28.2–28.3, pp. 702, 704–705, and
Exercise 28.5, p. 716):

* `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.FullInfo`: full-information GFP
  payments, utility, pure Nash equilibrium on an allowable bid set `S`, non-truthfulness (§28.3.1),
  continuous pure-equilibrium non-existence (§28.3.2), and Exercise 28.5 discretized-grid
  non-existence.
* `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Mechanism`: deterministic
  priority-ranked single-parameter GFP mechanism (`slotCtr`, `bidRank`, `gfpAssign`,
  `gfpAllocation`, `gfpMechanism`) and monotonicity.
* `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Sawtooth`: explicit period-10
  myopic best-response sawtooth cycle (`sawtoothBid`) and allocative inefficiency (§28.3.2).
* `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Bernstein`: Bernstein interim CTR
  polynomial (`interimCtrPoly`) and its analytic continuity, bounds, and monotonicity theory.
* `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Bayesian`: symmetric i.i.d.
  bidding (`gfpEquilibriumBid`), interim optimality inequalities
  (`interimOptimal_gfpEquilibriumBid`), uniqueness among strictly increasing symmetric strategies
  satisfying them, ex-post optimality, Bayesian non-truthfulness, single-slot coincidence with
  `SingleParameter.FirstPrice.mechanism`, and revenue equivalence with Myerson's DSIC slot auction
  and VCG (§28.3.2). Integrability of deviations is separate.

No running-time claim is made.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/
