# Machine Learning Guide (`CslibFrontier/MachineLearning/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), and
[manual/canonical-spines.md](../../manual/canonical-spines.md).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| PAC learning & VC dimension | [PACLearning/VCDimension.lean](PACLearning/VCDimension.lean), [PACLearning/Realizable.lean](PACLearning/Realizable.lean), [PACLearning/FundamentalTheorem.lean](PACLearning/FundamentalTheorem.lean), [PACLearning/AgnosticLowerBound.lean](PACLearning/AgnosticLowerBound.lean) | `evcDim`, `vcDim`, `IsRealizableBy`, `isPACLearnable_univ_iff_hasFiniteVCDim`, `tfae_hasFiniteVCDim`, `sampleComplexity_realizable_ge_of_vcDim` |
| Online learning & bandits | [OnlineLearning/Hedge.lean](OnlineLearning/Hedge.lean), [OnlineLearning/MistakeBound/Littlestone.lean](OnlineLearning/MistakeBound/Littlestone.lean), [OnlineLearning/MistakeBound/AgnosticLowerBound.lean](OnlineLearning/MistakeBound/AgnosticLowerBound.lean), [OnlineLearning/Bandits/UCB1.lean](OnlineLearning/Bandits/UCB1.lean), [OnlineLearning/Bandits/EXP3.lean](OnlineLearning/Bandits/EXP3.lean) | `hedge_regret_le_sqrt`, `littlestoneDim`, `exists_expectedMistakes_ge_of_le_littlestoneDim`, `ucb1Policy`, `exp3Prob` |
| Rademacher, boosting & kernels | [Rademacher/Basic.lean](Rademacher/Basic.lean), [Boosting/Margin.lean](Boosting/Margin.lean), [Kernel/Representer.lean](Kernel/Representer.lean), [LossMinimization/Stability.lean](LossMinimization/Stability.lean) | `rademacherAverage`, `convexHull_uniform_margin_bound`, `starProjection_sampleSpan_apply` |
| Uniform, SQ & inductive inference | [UniformLearning/ComplexityDistinguisher.lean](UniformLearning/ComplexityDistinguisher.lean), [StatisticalQuery/Basic.lean](StatisticalQuery/Basic.lean), [InductiveInference/Informant.lean](InductiveInference/Informant.lean) | `HasNontrivialLearner.exists_isComplexityDistinguisher`, `StatisticalQuery.Algorithm`, `identifiableFromInformant_of_countable` |

## Conventions, Reuse & Hubs

- **Reuse canonical combinatorial dimensions:** Express sample-complexity and regret characterizations
  via `evcDim` (`ℕ∞`), `vcDim`, `littlestoneDim`, and `rademacherAverage` rather than redefining
  shattering or mistake-tree predicates locally. Use `ℕ∞`-valued dimensions (`evcDim`,
  `littlestoneDim`) so infinite-dimension classes return `⊤` rather than `0`
  ([junk values](../../policy/taste.md#check-lean-junk-values-at-boundaries)).
- **Share probability & concentration infrastructure:** Import `Probability/` (`PMF`,
  `Probability/AGENTS.md`) and `Foundations/Data/Finset/Expect.lean` instead of proving inline
  Hoeffding/McDiarmid or uniform-average bounds.
- **Hub modules:** `PACLearning/{VCDimension,Realizable,GrowthFunction}.lean`,
  `OnlineLearning/{Hedge,MultiplicativeWeights,MistakeBound/Littlestone,MistakeBound/Basic}.lean`,
  and `UniformLearning/CIKK/Learner.lean` (check fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)).

## Golden-Path Exemplars

- **`scoped grind` bandit & online-learning spines:**
  [OnlineLearning/Bandits/Basic.lean](OnlineLearning/Bandits/Basic.lean) and
  [OnlineLearning/Bandits/Oblivious.lean](OnlineLearning/Bandits/Oblivious.lean).
- **Compact headline assembly over reusable lemmas:**
  [PACLearning/FundamentalTheorem.lean](PACLearning/FundamentalTheorem.lean) (assembles the
  equivalence `tfae_hasFiniteVCDim` from focused upper- and lower-bound leaves).
