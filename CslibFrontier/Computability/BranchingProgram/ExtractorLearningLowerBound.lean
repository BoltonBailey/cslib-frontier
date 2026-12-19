/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Basic
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.L2Extractor
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Parity

/-!
# Three-Parameter `L₂`-Extractor and Parity-Learning Lower Bounds

This umbrella module re-exports the full three-parameter `(k, ℓ, r)`-`L₂`-extractor memory-sample
lower bound of [GargRazTal2018, Theorem 1] (`learningSuccProb_le_of_isL2Extractor`), together with
an `Ω(n²)`-memory vs. `2 ^ Ω(n)`-sample lower bound for parity learning on read-once branching
programs (`parityLearning_memory_sample_lower_bound`, `readOnceProgram_parityLearning_lower_bound`)
— a fixed-constant specialization (`c = 1 / 400`, `α = 1 / 40`) of [Raz2018, Theorem 1] for all
`n : ℕ`.

The development is organized into focused submodules:

* `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Basic`: read-once
  learner model (`learningSuccProb`), three-parameter `L₂`-extractors (`IsL2Extractor`,
  `IsL2Extractor.two_pow_two_mul_lt_card`), and second-moment extractors
  (`IsSecondMomentExtractor`).
* `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Internal.TruncatedWalk`
  (internal): 3-condition truncated walk (`WalkConfig`), layer mass recursion, probabilistic
  identification, and Condition 2 bounds.
* `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Internal`
  (`MomentMartingale`, internal): incoming-layer `L_∞` posterior bound and perspective-Jensen
  `k`-th moment martingale bounding significant-vertex reach probabilities.
* `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.L2Extractor`: four-way
  walk partition, master second-moment inequality, and the full three-parameter `L₂`-extractor
  lower bound (`learningSuccProb_le_of_isL2Extractor`).
* `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Parity`: Markov bridge
  (`IsSecondMomentExtractor.toL2Extractor`), Parseval inner-product extractor
  (`isSecondMomentExtractor_dotProduct`), query-bit bound (`learningSuccProb_le_two_pow_div_card`),
  parity learning lower bound (`parityLearning_memory_sample_lower_bound`), and bit-by-bit stream
  encoding (`encodeSample`, `encodeSampleStream`, `readOnceProgram_parityLearning_lower_bound`).

## Main definitions

* `Cslib.BranchingPrograms.Learning.learningSuccProb`: success probability of a
  `ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X`.
* `Cslib.BranchingPrograms.Learning.IsL2Extractor`: three-parameter `(k, ℓ, r)`-`L₂`-extractor
  property of [GargRazTal2018, Definition 2.1].
* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor`: two-parameter second-moment
  extractor condition, bridged to `IsL2Extractor` by Markov's inequality.
* `Cslib.BranchingPrograms.Learning.encodeSample`, `encodeSampleStream`: canonical bit-stream
  encoding for `ReadOnceProgram (m * (n + 1)) S Bool`.

## Main results

* `Cslib.BranchingPrograms.Learning.IsL2Extractor.two_pow_two_mul_lt_card`: point-mass
  domain-size lower bound `2 ^ (2 * ℓ') < |X|` for any `L₂`-extractor with `0 < k'` and `0 ≤ r'`.
* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor.toL2Extractor`: Markov bridge from
  `IsSecondMomentExtractor` to `IsL2Extractor` (`k = 2 * (r_exp - r')`).
* `Cslib.BranchingPrograms.Learning.isSecondMomentExtractor_dotProduct`: inner product modulo two
  satisfies `IsSecondMomentExtractor` via `BitString.sum_sq_sum_mul_signVal_dotProduct`.
* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_two_pow_div_card`: unconditional query-bit
  upper bound `learningSuccProb P guess M ≤ 2 ^ m / |X|`.
* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isL2Extractor`: full three-parameter
  `(k', ℓ', r')`-`L₂`-extractor memory-sample lower bound of [GargRazTal2018, Theorem 1].
* `Cslib.BranchingPrograms.Learning.parityLearning_memory_sample_lower_bound`: fixed-constant
  (`c = 1 / 400`, `α = 1 / 40`) specialization of [Raz2018, Theorem 1] for all `n : ℕ` on
  `ReadOnceProgram m S (BitString n × Bool)`.
* `Cslib.BranchingPrograms.Learning.readOnceProgram_parityLearning_lower_bound`: bit-by-bit
  `ReadOnceProgram (m * (n + 1)) S Bool` specialization via `ReadOnceProgram.blocks`.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
* [R. Raz, *Fast Learning Requires Good Memory: A Time-Space Lower Bound for Parity
  Learning*][Raz2018]
-/
