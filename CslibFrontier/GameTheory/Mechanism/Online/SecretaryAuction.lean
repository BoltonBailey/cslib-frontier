/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Mechanism
public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Competitive

/-!
# Adaptive limited-supply online secretary auction (`Auction 3`)

Umbrella module for Parkes's single-unit limited-supply online secretary auction `Auction 3`
([Parkes2007], §16.3.3, pp. 424–427) and its `Binomial(N, 1/2)` sample-split variant
([HajiaghayiKleinbergParkes2004]), re-exporting two focused submodules:

* `CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Mechanism`: straw-man fixed-cutoff
  secretary auction (`naiveSecretaryPolicy`, `naiveSecretaryMechanism`, Example 16.20
  `naiveSecretary_not_isDSIC`) and `Auction 3` (`secretaryPolicy`, `secretaryMechanism`,
  `auction3Cutoff`, Transition and Accepting outcome characterizations, causality, single-unit
  feasibility, IR, NPT, loser-zero, Theorem 16.21 `secretaryMechanism_isDSICNoEarlyArrival`,
  monotonicity, and critical-value payment equality).
* `CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Competitive`: random-ordering model
  (`randomOrderProfile`, `expectedWelfare`, `expectedRevenue`), finite-`N` bounds
  (`expectedWelfare_ge`, `expectedRevenue_ge`), Theorem 16.23 `⌊N / e⌋` bounds and `1 / e²`
  asymptotics (`expectedWelfare_floor_ge`, `expectedRevenue_floor_ge`,
  `tendsto_revenueRatio_floor`), and `Binomial(N, 1/2)` `4`-competitive efficiency and
  `8`-competitive VCG revenue bounds (`binomialExpectedWelfare`, `binomialExpectedRevenue`,
  `binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`).

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
* [M. T. Hajiaghayi, R. Kleinberg, and D. C. Parkes, *Adaptive Limited-Supply Online
  Auctions*][HajiaghayiKleinbergParkes2004]
-/
