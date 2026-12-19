/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Ironing.Continuous
public import CslibFrontier.GameTheory.Mechanism.Ironing.Discrete
public import CslibFrontier.GameTheory.Mechanism.Ironing.Empirical
public import CslibFrontier.GameTheory.Mechanism.Ironing.MonopolyAndCost

/-!
# Myerson ironing, discrete virtual valuations, monopoly pricing, and empirical Myerson

This umbrella module re-exports four focused submodules extending
`CslibFrontier/GameTheory/Mechanism/OptimalAuction.lean` (see
`CslibFrontier/GameTheory/Mechanism/ConstructiveIroning.lean` for the unconditional continuous
concave-envelope construction and the unconditional DSIC and Bayes–Nash / BIC irregular optimal
auction theorems):

* `Ironing.Continuous`: Bulow–Roberts tail identity, continuous Myerson ironing inequalities and
  pooling equality (`IsIronedVirtualValue`), and ironed allocation rules (`ironedAllocation`,
  `Vickrey.ironedAllocation`).
* `Ironing.MonopolyAndCost`: necessity of monotone virtual valuations ([HartlineKarlin2007],
  Lemma 13.12), seller production costs and reservation value `v₀ ≥ 0` (Theorem 13.10 and
  Exercise 13.1), and monopoly pricing `opt(F)` / optimal Bayesian digital goods without regularity
  (Definition 13.17 and Theorem 13.18).
* `Ironing.Discrete`: discrete finite-support virtual valuations (`DiscretePrior`, Exercise 13.3),
  constructive discrete ironing (`IsDiscreteIronedVirtualValue`,
  `DiscretePrior.ironedVirtualValue`), uniqueness, top-point invariance, and
  `DiscretePrior.ironedVirtualBid`.
* `Ironing.Empirical`: empirical monopoly pricing `opt(F_{b₋ᵢ})`, `DOP` and its `k²`-bidder
  worst-case family (`dopMechanism`, `dopBadBids`; Definitions 13.19–13.21, Example 13.23), and
  single-item `EM = Vickrey` (`empiricalDiscretePrior`, `empiricalSingleItemMechanism`;
  Exercise 13.4).

## References

* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
-/
