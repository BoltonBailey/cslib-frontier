# Game Theory & Mechanism Design Guide (`CslibFrontier/GameTheory/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), and
[manual/canonical-spines.md](../../manual/canonical-spines.md#communication-query-automata-game-theory-and-foundations).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Strategic games & equilibria | [Strategic/Basic.lean](Strategic/Basic.lean), [Strategic/Payoff.lean](Strategic/Payoff.lean), [MixedStrategy.lean](MixedStrategy.lean), [Strategic/Nash.lean](Strategic/Nash.lean), [Strategic/Correlated.lean](Strategic/Correlated.lean) | `CostGame`, `PayoffGame`, `PayoffGame.toCostGame`, `IsMixedStrategy`, `expectedCost`, `exists_isCorrelatedEquilibrium` |
| Dominance, potential & smoothness | [Strategic/Dominance.lean](Strategic/Dominance.lean), [Strategic/Potential.lean](Strategic/Potential.lean), [Strategic/Smooth.lean](Strategic/Smooth.lean), [Congestion/Basic.lean](Congestion/Basic.lean) | `IsDominantStrategy`, `IsExactPotential`, `hasFIP_iff_wellFounded`, `IsSmooth.expected_socialCost_le`, `CongestionGame`, `rosenthalPotential` |
| Mechanism design & auctions | [Mechanism/VCG.lean](Mechanism/VCG.lean), [Mechanism/Myerson.lean](Mechanism/Myerson.lean), [Mechanism/Indirect.lean](Mechanism/Indirect.lean), [Bayesian/Basic.lean](Bayesian/Basic.lean) | `IndirectMechanism`, `groves_isDSICOn`, `myerson_isDSIC`, `isImplementable_iff_isMonotone`, `Bayesian.Game` |
| Markets & cooperative games | [Market/ProductionExistence.lean](Market/ProductionExistence.lean), [Cooperative/Core.lean](Cooperative/Core.lean), [Cooperative/ShapleyValue.lean](Cooperative/ShapleyValue.lean), [Cooperative/NashBargaining.lean](Cooperative/NashBargaining.lean) | `exists_isCompetitiveEquilibrium` (Arrow–Debreu), `nonemptyCore_iff_balanced` (Bondareva–Shapley), `shapleyValue`, `existsUnique_nashBargainingSolution` |
| Complexity of equilibria | [Bimatrix/NashHardness.lean](Bimatrix/NashHardness.lean) | `gilboaZemelGame`, NP-hardness of Nash equilibrium decision problems |

## Conventions, Layering & Hubs

- **`CostGame` is canonical for normal-form games:** Strategic normal-form games minimize cost
  (`CostGame`). When formalizing payoff-maximizing settings, use `PayoffGame` and lift via
  `PayoffGame.toCostGame` rather than duplicating equilibrium predicates.
- **Reuse `IsMixedStrategy` and simplex helpers:** Import [MixedStrategy.lean](MixedStrategy.lean)
  instead of redefining finite probability distributions over strategies. Keep `Real`/simplex
  topological arguments separated from combinatorial graph/congestion invariants.
- **Hub modules:** `MixedStrategy.lean`, `Strategic/{Basic,Nash,Correlated,Potential,Smooth}.lean`,
  `Bimatrix/Basic.lean`, and `Mechanism/{VCG,Bayesian,Vickrey}.lean` (verify fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Place new mechanism families and
  price-of-anarchy bounds in topic leaves.

## Golden-Path Exemplars

- **`scoped grind` simplex & strategy APIs:** [MixedStrategy.lean](MixedStrategy.lean) (clean
  normalization and `scoped grind` membership/nonnegativity laws) and
  [Strategic/Dominance.lean](Strategic/Dominance.lean).
- **Structured economic & flow proofs:**
  [Market/BalancedFlow/BipartiteNetwork.lean](Market/BalancedFlow/BipartiteNetwork.lean) and
  [Cooperative/MulticastCostSharing/Basic.lean](Cooperative/MulticastCostSharing/Basic.lean).
