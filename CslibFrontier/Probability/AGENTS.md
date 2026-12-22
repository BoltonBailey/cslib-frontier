# Probability Guide (`CslibFrontier/Probability/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/taste.md](../../policy/taste.md), and
[probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md) (`pmf_swap`,
`supp_cases`, game hops, randomized-routine certification).

## Canonical Spine

| Area | Modules | Key APIs |
|---|---|---|
| Core `PMF` & uniform | [PMF.lean](PMF.lean), [Pointwise.lean](PMF/Pointwise.lean), [Uniform.lean](PMF/Uniform.lean) | `monad_pure_eq_pure`, `monad_bind_eq_bind`, `sum_toReal`, `bind_apply_toReal`, `map_apply_eq_of_unique`, `uniformOfFintype_bind_bijective` |
| Events & union | [Event.lean](PMF/Event.lean), [EventCalculus.lean](PMF/EventCalculus.lean), [Union.lean](PMF/Union.lean) | `map_apply_eq_toOuterMeasure`, `toOuterMeasure_compl`, `toOuterMeasure_congr_on_support`, `toOuterMeasure_toReal_biUnion_finset_le`, `toOuterMeasure_toReal_le_card_mul` |
| Expect, variance, tail | [SupportTsum.lean](PMF/SupportTsum.lean), [RealExpect.lean](PMF/RealExpect.lean), [Variance.lean](PMF/Variance.lean), [Chebyshev.lean](PMF/Chebyshev.lean) | `tsum_mul_congr_support`, `sum_toReal_mul_le_of_support`, `PMF.expect`, `PMF.variance`, `PMF.iid_expect_abs_sub_gt_le`, `sum_mul_ite_le_sum_mul_sq_div` |
| Median amplification | [MedianTrick.lean](MedianTrick.lean), [MedianOfMeans.lean](MedianOfMeans.lean) | `pmf_iid_abs_median_sub_gt_le`, `medianOfMeans`, `medianOfMeansPMF`, `pmf_medianOfMeans_simultaneous_le` |
| Uniform averages (`𝔼`) | [Finset/Expect.lean](../Foundations/Data/Finset/Expect.lean) | `Fintype.expect_boole`, `Fintype.mul_dens_filter_le_expect`, `Fintype.sq_expect_le_dens_mul_expect_sq`, `Finset.sq_expect_le_expect_sq` |
| Divergences & TV | [FDivergence.lean](FDivergence.lean), [BinaryKL.lean](BinaryKL.lean), [StatisticalDistance.lean](StatisticalDistance.lean) | `IsFDivGen`, `efDiv`, `stdFDiv`, `binaryKL`, `binaryKL_nonneg`, `convexOn_binaryKL`, `dist_bind_pair`, `dist_filter` |
| Hashing & order | [KWiseIndependent.lean](KWiseIndependent.lean), [HashFamily.lean](HashFamily.lean), [StochasticDomination.lean](StochasticDomination.lean) | `IsKWiseIndependentHash`, `IsUniversalHash`, `IsDeltaUniversalHash`, `StochasticallyDominates` / `PMF.StochasticallyDominates` |

- **No open-coded `PMF` stacks:** Reuse `PMF.expect`, `PMF.variance`, `PMF.iid_expect_abs_sub_gt_le`,
  `pmf_iid_abs_median_sub_gt_le`, and `medianOfMeansPMF` / `pmf_medianOfMeans_simultaneous_le`.
- **Stochastic domination:** Prefer focused leaves under `StochasticDomination/` (`Basic`,
  `Adapted`, `Stopping`, `SequentialSupport`, `SequentialUpper`) over the umbrella.

## Layering, Hubs & Proof Style

- **One-way edge (`Foundations/Probability/` ← `Probability/`):** `Foundations/Probability/` holds
  Mathlib-candidate theory; `Probability/` holds `PMF` and CS probability. Never add new
  `Foundations/Probability/ → Probability/` imports (legacy edges are tech debt, not precedent).
- **Hubs:** High-fan-in hubs include [PMF.lean](PMF.lean), [PMF/Map.lean](PMF/Map.lean),
  [PMF/ToReal.lean](PMF/ToReal.lean), [PMF/Bind.lean](PMF/Bind.lean),
  [PMF/Uniform.lean](PMF/Uniform.lean), [PMF/Expect.lean](PMF/Expect.lean),
  [PMF/Event.lean](PMF/Event.lean), and [PMF/SupportTsum.lean](PMF/SupportTsum.lean) (check live
  fan-out with [check_hub_impact.py](../../scripts/check_hub_impact.py))—put new lemmas in leaves
  and demote proof-only `public import`s to plain `import`.
- **Monadic `do` & tactics:** Prefer `do` notation for sequential experiments
  ([AGENTS.md](../../AGENTS.md#proof-hygiene)); keep `PMF.bind` for bind laws and cross-universe
  ops. Reuse `pmf_swap` ([PMFSwap.lean](../Tactic/PMFSwap.lean)) and `supp_cases`
  ([SuppCases.lean](../Tactic/SuppCases.lean)).
