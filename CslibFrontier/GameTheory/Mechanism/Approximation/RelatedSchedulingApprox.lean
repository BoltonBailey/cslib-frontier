/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.LowerBound
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.FractionalRounding
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.AAS

/-!
# Truthful Approximation Mechanisms for Scheduling on Related Machines

Barrel re-exporting the three submodules under `RelatedSchedulingApprox/` formalizing Section 12.2.1
and Exercise 12.3 of Ron Lavi, *Computationally Efficient Approximation Mechanisms* ([Lavi2007],
Chapter 12 of [NisanRoughgardenTardosVazirani2007], pp. 305–310 and p. 328), building on the
Archer–Tardos characterization and related-machine model in
`CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling`:

* `RelatedSchedulingApprox.LowerBound`: canonical descending sort (`descOrderEquiv`), sorted prefix
  sums (`jobPrefix`, `jobBefore`, `speedPrefix`, `speedBefore`), and the makespan lower bound
  `jobLB`, `makespanLB`, `makespanLBOf` (**Lemma 12.3**, p. 306), plus shared monotonicity and
  large-cost helpers.
* `RelatedSchedulingApprox.FractionalRounding`: sequential fractional allocation (`fracJobWork`,
  `fracLoadSorted`, `fracWork`, **Definition 12.4, Lemmas 12.5–12.6**, pp. 306–307, correcting the
  printed speed-direction typo on p. 307), coupled uniform-threshold randomized rounding
  (`coupledRoundSorted`, `coupledRoundAlloc`, `coupledRoundMechanism`, **Definition 12.7,
  Theorem 12.8**, pp. 307–308), and natural deterministic greedy rounding (`greedyRoundAlloc`,
  **Exercise 12.3**, p. 328: `2`-approximation and non-monotonicity refutation).
* `RelatedSchedulingApprox.AAS`: Andelman–Azar–Sorani virtual-speed rounding (`aasExponent`,
  `aasVirtualSpeedFrom`), greedy prefix assignment (`prefixSumNat`, `aasNextEnd`, `aasEndIdx`,
  `aasAssignSorted`), Observation 1, deterministic `5`-approximation (`aasAlloc`, `aasWork`),
  unit-cost antitonicity (**Lemma 12.10**), integrable tails, and deterministic DSIC / IR mechanism
  (`aasMechanism`, **Definition 12.9, Theorem 12.11**, pp. 308–309).

No machine-model running-time claim is made (the polynomial-time clauses of Theorems 12.8 and 12.11
remain tracked under `#7789`).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.2.1 and
  Exercise 12.3, pp. 305–310 and 328][Lavi2007]
* [A. Archer and É. Tardos, *Truthful Mechanisms for One-Parameter Agents*][ArcherTardos2001]
-/
