/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.Basic
public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.TwoPass
public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.SingleLink
public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.PathLowerBound

/-!
# Multicast Cost Sharing: Shapley (`SH`) vs. Marginal Cost (`MC`), Welfare Loss, and Communication

Re-exports the four focused submodules formalizing the multicast cost-sharing problem
([MoulinShenker2001]; [FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007];
[JainMahdian2007]):

* `MulticastCostSharing.Basic`: rooted trees (`Cslib.GameTheory.RootedTree`), excludable-link OR
  games (`Cslib.GameTheory.orGame`, `Cslib.GameTheory.shapleyValue_orGame`), multicast instances
  (`Cslib.GameTheory.MulticastInstance`,
  `Cslib.GameTheory.MulticastInstance.toCostSharingGame_isSubmodular`), the group-strategyproof
  per-link Shapley mechanism (`Cslib.GameTheory.MulticastInstance.shShare`,
  `Cslib.GameTheory.MulticastInstance.shapleyScheme_share_eq_shShare`,
  `Cslib.GameTheory.MulticastInstance.shMechanism`,
  `Cslib.GameTheory.MulticastInstance.shMechanism_isGroupStrategyproof`), supermodular net welfare
  (`Cslib.GameTheory.MulticastInstance.netWelfare_supermodular`), unique greatest
  welfare-maximizing receiver set (`Cslib.GameTheory.MulticastInstance.mcReceivers`,
  `Cslib.GameTheory.MulticastInstance.isGreatest_isWelfareMaximizingSet_mcReceivers`), and the
  Clarke VCG Marginal Cost mechanism (`Cslib.GameTheory.MulticastInstance.mcMechanism`,
  `Cslib.GameTheory.MulticastInstance.mcMechanism_isDSIC`,
  `Cslib.GameTheory.MulticastInstance.mcMechanism_payment_sum_le_cost`).
* `MulticastCostSharing.TwoPass`: exact `2`-messages-per-link distributed tree algorithm for `MC`
  (`Cslib.GameTheory.MulticastInstance.nodeWelfare_root_eq_maxNetWelfare`,
  `Cslib.GameTheory.MulticastInstance.twoPassReceivers_eq_mcReceivers`,
  `Cslib.GameTheory.MulticastInstance.twoPassPayment_eq_mcMechanism_payment`).
* `MulticastCostSharing.SingleLink`: canonical single-link public good
  (`Cslib.GameTheory.singleLinkMulticast`), constructed nonnegative-domain beneficial coalition
  deviation for `MC` solving the `MC` half of NRTV 2007 Exercise 14.4
  (`Cslib.GameTheory.exists_beneficial_deviation_mcMechanism_singleLink`) and its all-real
  group-strategyproofness negation corollary
  (`Cslib.GameTheory.not_mcMechanism_isGroupStrategyproof_singleLink`), impossibility of combining
  DSIC, voluntary participation, no positive transfers, exact budget balance, and efficiency
  (`Cslib.GameTheory.not_exists_dsic_budgetBalanced_welfareMaximizing_singleLink`), and the tight
  Moulin–Shenker `(H_n - 1) C` minimax welfare-loss bound
  (`Cslib.GameTheory.netWelfare_sub_shMechanism_le_harmonic_sub_one`,
  `Cslib.GameTheory.exists_welfareLoss_gt_harmonic_sub_one`).
* `MulticastCostSharing.PathLowerBound`: `(k + 2)`-node path instance
  (`Cslib.GameTheory.pathMulticast`) and `(k + 1)`-bit deterministic cut communication lower bound
  for `SH` (`Cslib.GameTheory.le_ecomplexityFun_pathMulticast_shServiced`).

## References

* [H. Moulin, S. Shenker, *Strategyproof Sharing of Submodular Costs: Budget Balance versus
  Efficiency*][MoulinShenker2001]
* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [K. Jain, M. Mahdian, *Cost Sharing*][JainMahdian2007]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/
