# Work with randomized and oracle programs

Randomized algorithms, interactive verifiers and cryptographic reductions separate three layers:
program syntax (`ProbComp α` and `ProbOracleComp spec α`), probability distributions (`PMF α`,
obtained via `ProbComp.eval` or stateful oracle execution), and strict polynomial-time machine
certificates (`IsPPTOn`, `IsPPT`, `IsOraclePPTOn`, `IsOraclePPT`). Prove distributional equalities
and distance bounds on the semantic side, certify runtime separately on the program syntax, and
join them at the final theorem. Each Lean block below is a **contextual excerpt** from a checked
test client, reproduced under the repository's Apache 2.0 license; open the linked file for full
imports and surrounding context. [cslib-frontier][complexitylib]

## State a probability and sample uniformly

Import [Notation.lean](../../CslibFrontier/Languages/Probabilistic/Notation.lean) and
`open Cslib.Probability` so public statements match textbook conventions:

- **Named advantages** have type `ℝ≥0`, defined via `Experiment.advantage`,
  `Experiment.succProbability` or `Game.advantage`, because `Negligible`, `Game.Indistinguishable`
  and reductions consume `ℝ≥0`. Rewrite real casts with `Experiment.coe_advantage` and
  `Experiment.coe_succProbability` (`|Pr[e₀] - Pr[e₁]|` and `Pr[e]`).
- **Standalone probabilities** have type `Pr[e] : ℝ` for one-sided bounds (`Pr[e] ≤ 1 / q`), exact
  values (`Pr[e] = 1 / 2`) and hop differences, rather than exposing `(ProbComp.eval e true).toReal`
  or `ℝ≥0∞` masses in public theorem signatures.
- **Set events** use `Pr[μ, event]` for a distribution `μ : PMF α` and a set `event : Set α`.
  This elaborates to `(μ.toOuterMeasure event).toReal` and accepts arbitrary sets.
- **Exact game hops** stay distribution equalities (`ProbComp.eval G₁ = ProbComp.eval G₂`, or
  `G₁ = G₂` by `rfl`), which are stronger than `Pr[G₁] = Pr[G₂]` and rewrite directly with `rw`.
- **`ℝ≥0∞` masses** stay inside internal `PMF` algebra (`eval_*`, `bind_apply_*` and private
  helpers consumed by other `PMF` proofs).

Write uniform sampling with `$ᵗ α` (`let a ← $ᵗ ZMod q`, parenthesizing compound types as
`$ᵗ (ZMod q × Bool)`). It is notation for `ProbComp.uniform α`, so `ProbComp.eval_uniform`,
`pmf_norm` and all `ProbComp.uniform` lemmas apply directly; see
[ProbabilityNotation.lean](../../CslibFrontierTests/ProbabilityNotation.lean).

## Normalize the law of a program

To compute with `ProbComp.eval` of a `do` block, import
[Norm.lean](../../CslibFrontier/Languages/Probabilistic/Norm.lean) in the proof and run
`simp only [pmf_norm]`. It rewrites program evaluation into right-nested `PMF.bind` chains with
returned values substituted and `map`s pushed into continuations—the exact shape expected by
`PMF.bind_congr_on_support`, `PMF.bind_apply` and support lemmas, without unfolding support
membership or masses ([PMFNorm.lean](../../CslibFrontierTests/PMFNorm.lean)).

To align independent draws across two sampling chains, import
[PMFSwap.lean](../../CslibFrontier/Tactic/PMFSwap.lean) (for `pmf_swap` and `pmf_hoist`) and
[GameHop.lean](../../CslibFrontier/Tactic/GameHop.lean) (for `peel_binds` and `game_trans`):

- `pmf_swap` discharges equalities of two chains that differ only in the order of independent
  samples, normalizing visible monadic notation, nested binds, maps and `ProbComp.eval` along the
  path to each stripped draw (unfold named program definitions first).
- `peel_binds` aligns an independent draw from anywhere in the opposite chain while keeping its
  support witness in context for the remaining equality or `Game.advantage` bound (using
  `game_trans` to hop through an intermediate game), leaving matching leading draws in order.
- `pmf_hoist q` (or `pmf_hoist [commutation_rule] sampler`, such as
  `pmf_hoist [Game.bind_runStatelessOracle_comm] (Game.runStatelessOracle _ _)`) pulls a chosen
  distribution or stateless-oracle call to the front explicitly.

See [CslibFrontierTests/PMFSwap.lean](../../CslibFrontierTests/PMFSwap.lean) and
[GameHopTactic.lean](../../CslibFrontierTests/GameHopTactic.lean) for positive examples and failure
boundaries.

## Bind a program inside a distribution

When a security game must be a `PMF Bool` (for instance because its setup distribution is not
assumed efficiently sampleable), import
[Lift.lean](../../CslibFrontier/Languages/Probabilistic/Lift.lean) to bind `ProbComp` steps
directly inside a `PMF` `do`-block without repeating `ProbComp.eval` on every line. The lift
unfolds definitionally to `ProbComp.eval`; `simp only [pmf_norm]` and `ProbComp.liftM_eq_eval`
restore explicit `ProbComp.eval` for rewriting
([ProbabilisticLift.lean](../../CslibFrontierTests/ProbabilisticLift.lean)).

Keep public theorem statements explicit (`ProbComp.eval`, `Pr[e]` or `Experiment`), and keep any
experiment whose steps are all programs as a `ProbComp Bool` rather than lifting it prematurely to
`PMF`.

## Invert a support membership

To extract the intermediate random choices behind `h : x ∈ m.support`, import
[SuppCases.lean](../../CslibFrontier/Tactic/SuppCases.lean) and run
`supp_cases h with ⟨a, ha, b, hb, rfl⟩`. It pushes support membership through `bind`, `map`,
`pure`, conditionals and uniform draws for `PMF`, `ProbComp.eval`, `OracleComp.supportWith` and
`OracleComp.support`:

- Uniform draws contribute only the sampled value; returned pairs split into components; `if`
  becomes a disjunction (`⟨-, h⟩ | ⟨-, h⟩`), and dependent `PMF` conditionals retain the branch
  hypothesis (`⟨hc, h⟩ | ⟨hc, h⟩`; for dependent conditionals of oracle programs, run
  `split_ifs at h` first).
- Pass local definitions or deciding hypotheses in brackets (`supp_cases h [handler_def]`), or
  inspect the normalized hypothesis without destructuring via `simp only [supp_norm] at h`.
- Without `with`, `supp_cases h` destructures completely, substitutes variable equations and closes
  contradictory constructor equalities.
- For stateful oracle executions, import
  [Oracle/Norm.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Norm.lean) and call
  `supp_cases h [runWith_norm, program_def]` to retain joint `(result, state)` support witnesses on
  opaque subprograms.

See [SuppCases.lean](../../CslibFrontierTests/SuppCases.lean) for checked patterns and diagnostics.

## Sample uniformly, reject within a budget and count coins

A strict polynomial-time fair-coin machine can sample exact uniform distributions only on dyadic
sizes (such as `Bool`, `BitString.sampleList n`, or powers of two). `ProbComp.uniform (Fin 3)` has
an exact uniform `PMF` law, but cannot be realized in strict polynomial time without either
truncation error or unbounded coin flips. Choose the matching sampling layer for your claim:

- **Fixed-width bit words and seeded universal hashes.** Sample `k` fair bits with
  `BitString.sampleList k`. For pairwise-independent hashing and leftover-hash extraction, pair the
  statistical bounds in
  [Extractor/LeftoverHash.lean](../../CslibFrontier/Probability/Extractor/LeftoverHash.lean) with
  [Probabilistic/LinearHash.lean](../../CslibFrontier/Computability/Probabilistic/LinearHash.lean):
  `LinearHash.computableInPolyTime_wordHash` certifies matrix-vector hashing from plain unary
  count, seed and input certificates, and `LinearHash.isPPTOn_extract` certifies sampling the seed
  and outputting `(seed, digest)` in strict polynomial time.
- **Bounded-trial rejection sampling (strict PPT with exponential tail).** When decoding
  `width`-bit blocks via `attempt : List Bool → Option α`, combine `BlockRejectionSpec` in
  [DDGTree/Rejection.lean](../../CslibFrontier/Probability/DDGTree/Rejection.lean), the programs
  `sampleBlockTrials`, `sampleSeededTrials` and `sampleBlockCapped` in
  [Languages/Probabilistic/RejectionSampling.lean](../../CslibFrontier/Languages/Probabilistic/RejectionSampling.lean),
  and the certificates `isPPTOn_sampleBlockTrials`, `isPPTOn_sampleSeededTrials` and
  `isPPTOn_sampleBlockCapped` in
  [Computability/Probabilistic/RejectionSampling.lean](../../CslibFrontier/Computability/Probabilistic/RejectionSampling.lean)
  (taking unary `trials` and `width` plus polynomial-time `attempt` and `fallback`). After `t`
  trials, `runTrials_none` gives exact failure `rejectProb ^ t` and `dist_runCapped_le` bounds
  statistical distance to the exact target law by `(rejectProb ^ t).toReal`.
  `uniformFinRejectionSpec` specializes this to `Fin n` with failure `≤ (1 / 2) ^ t`
  ([FairBitRejectionAndCondExp.lean](../../CslibFrontierTests/FairBitRejectionAndCondExp.lean)).
  Carry that `2 ^ (-n)` statistical tail into the game-hop bound rather than assuming an idealized
  exact sampler.
- **Centered-binomial noise.** For lattice constructions using `sampleCenteredBinomial η`,
  [CenteredBinomial/Concentration.lean](../../CslibFrontier/Languages/Probabilistic/CenteredBinomial/Concentration.lean)
  provides `sampleCenteredBinomial_tail_le` and `sampleCenteredBinomial_strict_tail_le`
  (`4 exp(-B² / (2η))` for `η > 0`, `B ≥ 0`), compatible with `IsPPTOn encUnary encIntBin`
  ([CenteredBinomialConcentration.lean](../../CslibFrontierTests/CenteredBinomialConcentration.lean)).
- **Unbounded exact samplers and expected coin counts.** To study exact discrete distribution
  generating trees over unbounded fair or biased coin streams, import
  [DDGTree.lean](../../CslibFrontier/Probability/DDGTree.lean),
  [DDGTree/KnuthYao.lean](../../CslibFrontier/Probability/DDGTree/KnuthYao.lean)
  (`entropy_le_expectedFlips`, `knuthYao_generates`, `expectedFlips_knuthYao_lt` within `H(p) + 2`;
  [KnuthYao.lean](../../CslibFrontierTests/KnuthYao.lean)), and
  [DDGTree/Biased.lean](../../CslibFrontier/Probability/DDGTree/Biased.lean)
  (`vonNeumann_generatesWith_coin` and `expectedFlipsWith_coin_vonNeumann`;
  [BiasedCoinSamplers.lean](../../CslibFrontierTests/BiasedCoinSamplers.lean)). These count coin
  flips only, not Turing-machine runtime.

## Bound statistical distance, divergences and hybrids

Keep normalization conventions explicit when converting between distance and divergence measures:

- **Statistical distance `dist μ ν`** on finite `PMF`s (`open scoped Cslib.Probability.PMF`,
  [StatisticalDistance/Event.lean](../../CslibFrontier/Probability/StatisticalDistance/Event.lean))
  uses the **half-L1** convention (`dist ∈ [0, 1]`, distinct point masses at distance `1`). Use
  `abs_toOuterMeasure_toReal_sub_le_dist` for event differences, `abs_bind_apply_toReal_sub_le_dist`
  for randomized postprocessing, and `dist_map_of_injective` for injections. Product, XOR and
  Sahai–Vadhan polarization bounds live in
  [StatisticalDistance/DirectProduct.lean](../../CslibFrontier/Probability/StatisticalDistance/DirectProduct.lean),
  [StatisticalDistance/XOR.lean](../../CslibFrontier/Probability/StatisticalDistance/XOR.lean) and
  [StatisticalDistance/Polarization.lean](../../CslibFrontier/Probability/StatisticalDistance/Polarization.lean).
- **All-event closeness `CloseTo μ ν ε`** applies on arbitrary discrete types and bridges to both
  L1 metrics via
  [StatisticalDistance/TotalVariation.lean](../../CslibFrontier/Probability/StatisticalDistance/TotalVariation.lean):
  `closeTo_coe_iff_dist_le` (`dist μ ν ≤ ε` on finite types) and `closeTo_iff_etvDist_le`
  (`etvDist ≤ 2 * ε` on types with measurable singletons).
- **Measure-theoretic `tvDist` / `etvDist`** uses Mathlib's **full-L1** convention (distinct
  probability atoms at distance `2`, so `dist_eq_tvDist_toMeasure_div_two`). Push bounds through
  measurable maps with `Cslib.ForMathlib.MeasureTheory.tvDist_map_le` in
  [TotalVariation/Map.lean](../../CslibFrontier/Foundations/MeasureTheory/Measure/TotalVariation/Map.lean)
  and combine component and mixture-weight errors with `MeasureTheory.tvDist_finsetSum_smul_le` in
  [TotalVariation/Mixture.lean](../../CslibFrontier/Foundations/MeasureTheory/Measure/TotalVariation/Mixture.lean).
- **Hellinger distance and chi-square divergence** on finite `PMF`s tensorize cleanly across
  product and mixture distributions: import
  [Hellinger.lean](../../CslibFrontier/Probability/Hellinger.lean) (`bhattacharyya_pi`,
  `dist_le_sqrt_two_mul_hellingerDist`) and
  [ChiSquare.lean](../../CslibFrontier/Probability/ChiSquare.lean) (`one_add_chiSquare_pi`,
  `one_add_chiSquare_bind_iid_eq`, `dist_le_sqrt_chiSquare_div_two`;
  [HellingerChiSquare.lean](../../CslibFrontierTests/HellingerChiSquare.lean)).

For conditioned finite laws `p.filter s h` (requiring `h : ∃ a ∈ s, a ∈ p.support`), import
[PMF/Filter.lean](../../CslibFrontier/Probability/PMF/Filter.lean) for
`toOuterMeasure_filter_mul_eq_inter`, `filter_filter`, `filter_map` and `filter_bind_pair`. For
independence of observables, use `indepFun_iff_map_pair_eq_bind` and `IndepUniform` in
[PMF/Independence.lean](../../CslibFrontier/Probability/PMF/Independence.lean); for splitting
product distributions `PMF.pi p`, import
[Product/Split.lean](../../CslibFrontier/Probability/Product/Split.lean); for finite-`PMF`
expectation, variance, i.i.d. batch means and median-of-means bounds, use
[PMF/Variance.lean](../../CslibFrontier/Probability/PMF/Variance.lean) (`PMF.expect`,
`PMF.variance`, `PMF.variance_iid_expect`, `PMF.iid_expect_abs_sub_gt_le`),
[MedianTrick.lean](../../CslibFrontier/Probability/MedianTrick.lean)
(`pmf_iid_abs_median_sub_gt_le`) and
[MedianOfMeans.lean](../../CslibFrontier/Probability/MedianOfMeans.lean) (`medianOfMeansPMF`,
`pmf_medianOfMeans_abs_sub_gt_le`); for discrete moment and
Markov-chain coupling bounds, use
[EventCount.lean](../../CslibFrontier/Probability/EventCount.lean),
[PMF/Markov.lean](../../CslibFrontier/Probability/PMF/Markov.lean),
[PMF/Chebyshev.lean](../../CslibFrontier/Probability/PMF/Chebyshev.lean) and
[MarkovChain/Coupling.lean](../../CslibFrontier/Probability/MarkovChain/Coupling.lean).

In multi-hop security proofs, chain `Game.advantage_comm`, `Game.advantage_triangle` and
`Game.advantage_four_hop_le` to establish a concrete per-parameter bound
`Adv(A, n) ≤ Adv(B₁ A, n) + Adv(B₂ A, n) + δ n`, then close the asymptotic `Negligible` goal with
`negligible` (or `negligible using hbound` after applying each hardness assumption to obtain the
negligibility of `Adv(Bᵢ A, ·)`).

## Compare two runs one step at a time

To relate two iterative or stateful computations without inducting on full transcripts by hand:

1. **Rewrite loops as distribution chains** with `ProbComp.eval_iterate`,
   `ProbComp.eval_iterate_congr` and `OracleComp.run_interpret_iterate_pmf` from
   [Iteration/Chain.lean](../../CslibFrontier/Languages/Probabilistic/Iteration/Chain.lean).
2. **Couple loop states with invariants** using
   [PMF/Coupling.lean](../../CslibFrontier/Probability/PMF/Coupling.lean): `PMF.RepInv` bundles
   `d₁.map rep = d₂` with a support invariant (`PMF.RepInv.iterate`), while `PMF.HiddenCoupling`
   relates a real state `a` to an ideal run that first draws hidden randomness `exp a` and applies
   `rep a` (`PMF.HiddenCoupling.iterate`, composing via `.pure`, `.bind`, `.map` and `.congr`).
3. **Lift step relations across adaptive oracle queries** with
   `run_interpret_simulation_of_invariant` and `run_interpret_map_state_of_invariant` in
   [Simulation.lean](../../CslibFrontier/Languages/Probabilistic/Simulation.lean), or under a
   decreasing query budget (such as remaining space in a bounded cache) with
   `ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant` in
   [Oracle/QueryBoundedSimulation.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/QueryBoundedSimulation.lean).

## Certify a closed randomized routine

State closed runtime claims as `IsPPTOn encIn encOut program` (or `IsPPT encOut program` for
cryptographic algorithms taking unary security parameter `n : ℕ` and auxiliary word `List Bool`). A
certificate provides one finite-control fair-coin multi-tape Turing machine and one strict
polynomial clock valid on every input and coin path, charging output writing and matching
`ProbComp.eval (program x)` exactly.

<!-- worked-example -->

**Worked example: Compose a fair coin with a certified callback**

**Goal:** certify a coin-sampling routine and a parameter-capturing scan with `ppt`.

Open [CslibFrontierTests/PPTTactic.lean](../../CslibFrontierTests/PPTTactic.lean), which imports
`CslibFrontier.Tactic.PPT` and opens `Cslib Cslib.Probability Turing.MultiTapeTM`:

<!-- excerpt: ppt-coin-reverse -->
```lean
example : IsPPTOn encBits encBits (fun word => do
    let bit ← ProbComp.uniform Bool
    pure (if bit then word.reverse else word)) := by
  ppt
```

Choose the input and output encodings, prove or assume certificates for named subroutines, and call
`ppt` (or `ppt [myProg]` to unfold local definitions). `ppt` pairs probabilistic bind and sampling
rules with deterministic `polytime` search. When a deterministic callback captures outer inputs and
a sampled value, supply a single joint certificate matching the exact tuple grouping and
unary/binary choice:

<!-- excerpt: ppt-callback-scan -->
```lean
example (test : List Bool × Bool × ℕ → Bool)
    (htest : ComputableInPolyTime test
      (encProd encBits (encProd encBool encUnary)) encBool) :
    IsPPTOn encBits encBool (fun word => do
      let bit ← ProbComp.uniform Bool
      pure ((List.range word.length).any fun i => test (word, bit, i))) := by
  fail_if_success (clear htest; ppt)
  ppt
```

**Result:** strict polynomial-time realizability of both routines. Functional correctness of `test`
remains separate.

**When it fails:** check (1) whether every local definition was passed as a hint (`ppt [foo]`),
(2) whether a callback's encoding matches the goal's tuple association and unary vs. binary index
encoding, and (3) whether each sampler is genuinely dyadic. Register reusable routine certificates
with `@[program_certificate]`.

<!-- /worked-example -->

When a module certifies many reductions or `ppt` is slow on an adversary call with preprocessed
inputs, compose the combinators explicitly: apply `IsPPTOn.isPPT`, chain sampled words with
`(ComputableInPolyTime.sampleList (by fun_prop)).bind_with`, invoke the adversary via
`IsPPT.preprocess` (which takes separate certificates for the security parameter and word input,
avoiding metavariable ambiguity on pairs), and close deterministic leaves with `fun_prop`. Open
[InaccessibleEntropy.lean](../../CslibFrontierTests/Crypto/InaccessibleEntropy.lean):

<!-- excerpt: ppt-explicit-adversary-call -->
```lean
example {A : ℕ → List Bool → ProbComp (List Bool)} (hA : IsPPT encBits A) :
    IsPPT encBits (fun n y => do
      let pad ← Cslib.BitString.sampleList n
      let raw ← A n (y ++ pad)
      return raw.take n) := by
  apply IsPPTOn.isPPT
  refine (ComputableInPolyTime.sampleList (by fun_prop)).bind_with ?_
  exact (hA.preprocess (by fun_prop) (by fun_prop)).bind_with
    (ComputableInPolyTime.isPPTOn (by fun_prop))
```

For randomized loops, folds and iterated PRG stretch whose state grows across rounds:

- **Bounded iteration:** import
  [Adaptive.lean](../../CslibFrontier/Computability/Probabilistic/Adaptive.lean) and apply
  `IsPPTOn.iterate_spec`, `iterateWith_spec`, `iterate_of_length_le`,
  `iterate_of_bounded_growth` or `iterateWith_of_bounded_growth`, supplying plain
  `ComputableInPolyTime` count/init certificates and a bound on encoded state growth across every
  supported outcome ([AdaptivePPT.lean](../../CslibFrontierTests/AdaptivePPT.lean)).
- **Monadic list folds:** import
  [Probabilistic/Fold.lean](../../CslibFrontier/Computability/Probabilistic/Fold.lean) and apply
  `IsPPTOn.foldlM_of_bounded_growth` (or `IsOraclePPTOn.foldlM_of_bounded_growth`, after truncating
  or bounding external replies) with an additive growth bound on the encoded accumulator
  ([ProbabilisticFold.lean](../../CslibFrontierTests/ProbabilisticFold.lean)).
- **Emitted PRG prefixes:** for variable-length stream pads built from a one-bit PRG, use
  `polyTime_take_forwardIterate` and `indistinguishable_take_forwardIterate` in
  [Stretch/Prefix.lean](../../CslibFrontier/Crypto/Computational/Stretch/Prefix.lean)
  ([PRGStretch.lean](../../CslibFrontierTests/PRGStretch.lean)).

## Substitute an oracle while preserving private samples

In an oracle reduction, import
[Oracle/Substitution.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Substitution.lean)
and replace external queries with a `ProbOracleComp` handler via
`ProbOracleComp.simulate handler adversary`. External queries route through `handler` (which may
itself flip coins and issue target queries), while `adversary`'s private coin draws remain untouched
without case-splitting on `sumHandler`. Open
[ProbOracleSubstitution.lean](../../CslibFrontierTests/ProbOracleSubstitution.lean):

<!-- excerpt: private-sampling-substitution -->
```lean
private noncomputable def adversary : ProbOracleComp (fun _ : Bool => ℕ) (Bool × ℕ) := do
  let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let reply ← ProbOracleComp.query bit
  return (bit, reply)

private noncomputable def maskedQuery (bit : Bool) : ProbOracleComp (fun _ : Bool => ℕ) ℕ := do
  let mask ← ProbOracleComp.sample (ProbComp.uniform Bool)
  ProbOracleComp.query (bit ^^ mask)

private noncomputable def reduction : ProbOracleComp (fun _ : Bool => ℕ) (Bool × ℕ) :=
  ProbOracleComp.simulate maskedQuery adversary
```

Combine `ProbOracleComp.simulate` with three companion modules:

- **Interpretation and stateful runs:** `ProbOracleComp.interpret_simulate` composes a surrounding
  `OracleComp.interpret` with `handler`; for `runWith` against a stateful oracle (such as in
  identical-until-bad hops), import
  [Oracle/Substitution/RunWith.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Substitution/RunWith.lean)
  and rewrite with `ProbOracleComp.runWith_simulate`.
- **Query and predicate propagation:** import
  [Oracle/Substitution/QueryCount.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Substitution/QueryCount.lean)
  for `IsQueryBounded.simulate` (when each handler call makes at most one target query),
  `isCostBounded_simulate`, and `ProbOracleComp.queriesSatisfy_simulate`.
- **Typed channels for word adversaries:** when an adversary sends raw `List Bool` requests to an
  oracle that is naturally typed, define an `OracleCodec Op Q spec` once in
  [Oracle/Codec.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Codec.lean)
  (`OracleCodec.bitString`, `.comap`, `.withOp`). `c.adapt P` answers malformed requests with `[]`
  without querying, and `OracleCodec.run_adapt` / `runWith_adapt` equate the typed run to `P`
  running against `c.functionOracle O` while preserving query budgets (`isQueryBounded_adapt`;
  [OracleCodec.lean](../../CslibFrontierTests/OracleCodec.lean)).

## Pass a query adapter through an eager/lazy game hop

To switch between an eagerly sampled random function and a lazily memoized cache behind a query
adapter, import
[Oracle/Substitution.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Substitution.lean)
and
[RandomOracle/Probabilistic.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Probabilistic.lean),
and apply `RandomOracle.interpret_prob_eq_memoize` (or `interpret_prob_eq_memoize_map` when cache
keys and values map through a representation) directly to `ProbOracleComp.simulate handler program`.
Open [RandomOracleAdapter.lean](../../CslibFrontierTests/RandomOracleAdapter.lean):

<!-- excerpt: random-oracle-adapter -->
```lean
private def oneBitQuery (word : List Bool) : ProbOracleComp (fun _ : Bool => Bool) (List Bool) :=
  match word with
  | [bit] => List.singleton <$> ProbOracleComp.query bit
  | _ => pure []

private noncomputable def repeated : ProbOracleComp (fun _ : List Bool => List Bool) Bool := do
  let first ← ProbOracleComp.query [false]
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let rejected ← ProbOracleComp.query []
  let second ← ProbOracleComp.query [false]
  return (first == second) && rejected.isEmpty && coin

private noncomputable def adapted : ProbOracleComp (fun _ : Bool => Bool) Bool :=
  ProbOracleComp.simulate oneBitQuery repeated
```

Follow with `ProbOracleComp.interpret_simulate` and normalize closed state-threaded runs using
`simp only [runWith_norm, pmf_norm]` from
[Oracle/Norm.lean](../../CslibFrontier/Languages/Probabilistic/Oracle/Norm.lean).

When a game stores one or more random-oracle caches inside its own state record (rather than
calling `memoize` directly), import
[RandomOracle/Represented.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Represented.lean)
(and [RandomOracle/Sum.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Sum.lean) for
`⊕ₒ` multi-oracle interfaces): map state to `RandomOracle.Cache spec` with `RandomOracle.ofList`
and `Cache.sum`, prove each lazy call matches `RandomOracle.answer`, and apply
`RandomOracle.eval_run_interpret_eq_complete_bind` followed by `RandomOracle.bind_complete_sum`. If
a handler inspects the cache directly (so the hop is only statistically close), use
`OracleComp.closeTo_run_interpret_simulation_readOnly` in
[Simulation/CloseTo.lean](../../CslibFrontier/Languages/Probabilistic/Simulation/CloseTo.lean) with
`RandomOracle.complete`, charging only cache-reading calls.

## Bound stateful identical-until-bad hops and random-oracle collisions

When two stateful oracle worlds agree until a collision or guessing event occurs, use the shared
bad-flag framework in [UntilBad/Flag.lean](../../CslibFrontier/Languages/Probabilistic/UntilBad/Flag.lean)
and [Crypto/Game/UntilBad.lean](../../CslibFrontier/Crypto/Game/UntilBad.lean)
([UntilBadROMFramework.lean](../../CslibFrontierTests/Crypto/UntilBadROMFramework.lean)):

- **Monotone Boolean flags:** `OracleComp.withBadFlag step` latches a per-call Boolean bad
  indicator onto `State × Bool`; `ProbOracleComp.identicalUntilBad_withBadFlag` asks only for
  pointwise agreement on unflagged outcomes `(a, (s', false))`, supplies
  `ProbOracleComp.IdenticalUntilBad.advantage_le` and `closeTo_run`, and projects back to unflagged
  handlers via `ProbOracleComp.runWith_withBadFlag_map_fst`.
- **Linear and birthday (`choose 2`) union bounds:** apply `ProbOracleComp.toOuterMeasure_bad_le`
  for additive per-call budgets, or import
  [UntilBad/ChooseTwo.lean](../../CslibFrontier/Languages/Probabilistic/UntilBad/ChooseTwo.lean)
  (`ProbOracleComp.toOuterMeasure_bad_choose_two_le`, `toOuterMeasure_bad_choose_two_cost_le`) when
  each call triggers `bad` with probability `size s * δ` while incrementing table size, giving
  `(n * size s + n.choose 2) * δ` and two-channel active/passive bounds
  `(k₁ * size s + k₁ * k₂ + k₁.choose 2) * δ`.
- **Random-oracle collisions and programming:**
  [RandomOracle/Programming.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Programming.lean)
  and [CloseTo/RandomOracle.lean](../../CslibFrontier/Crypto/Game/CloseTo/RandomOracle.lean) prove
  the `q`-query birthday output-collision bound `q.choose 2 / Fintype.card Digest`
  (`toOuterMeasure_hasOutputCollision_memoize_uniform_le`), list-cache min-entropy hits
  (`toOuterMeasure_exists_mem_fst_eq_le`), and lazy-vs.-overwrite random-oracle programming bounds
  (`closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two`).
  For lazy sampling pulled back along a map `φ` whose collision probability is bounded after the run
  (such as averaging over a hash key), use `RandomOracle.closeTo_runWith_memoize_simulate_query` in
  [RandomOracle/Through.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Through.lean).
  For two independent list-memoized oracles, use `RandomOracle.memoizeSum` in
  [RandomOracle/Sum.lean](../../CslibFrontier/Languages/Probabilistic/RandomOracle/Sum.lean) with
  per-channel query lifts in
  [QueryCount/Sum.lean](../../CslibFrontier/Languages/Probabilistic/QueryCount/Sum.lean).

## Certify an adaptive oracle client

Strict polynomial-time oracle algorithms are written in `FunctionOracleComp Operation α` (finite
operation tags with `List Bool` requests and replies) and certified with
`IsOraclePPTOn encIn encOut prog` (or parameterized `IsOraclePPT`) from
[Oracle/Composition.lean](../../CslibFrontier/Computability/Probabilistic/Oracle/Composition.lean).

<!-- worked-example -->

**Worked example: Bound the reply prefix of an adaptive oracle call**

**Goal:** certify an adaptive oracle program whose second query depends on the first reply,
uniformly against arbitrary external replies.

Open [CslibFrontierTests/OracleComposition.lean](../../CslibFrontierTests/OracleComposition.lean),
which imports `CslibFrontier.Computability.Probabilistic.Oracle.Composition` and opens
`Cslib Cslib.Probability Turing Turing.MultiTapeTM`:

<!-- excerpt: oracle-adaptive-prefix -->
```lean
private noncomputable def adaptive (word : List Bool) : FunctionOracleComp Bool (List Bool) := do
  let first ← List.take 1 <$> ProbOracleComp.query (false, word)
  if first = [true] then List.take word.length <$> ProbOracleComp.query (true, first)
  else pure []

-- The certificate is found compositionally from the bounded-prefix query and the conditional.
private theorem adaptive_isOraclePPTOn : IsOraclePPTOn encBits encBits adaptive := by
  unfold adaptive
  fun_prop
```

Truncating each reply to a polynomial length (`List.take 1`, `List.take word.length`) lets a single
strict polynomial clock hold even if an external handler returns arbitrarily long words. With
`CslibFrontier.Tactic.PPT` imported, `ppt [adaptive]` unfolds and certifies oracle programs
directly, reusing certificates stored in local structure fields
([OraclePPTTactic.lean](../../CslibFrontierTests/OraclePPTTactic.lean)). For nonadaptive batch
queries over a computed list, apply `IsOraclePPTOn.mapM_query_take` in
[Oracle/Traverse.lean](../../CslibFrontier/Computability/Probabilistic/Oracle/Traverse.lean).

**Result:** one oracle machine and polynomial clock work across every input, state type, stateful
handler and initial state, preserving the joint `(output, finalState)` law, and `h.query_bounds`
extracts polynomial bounds on external query count and request length.

**When it fails:** if automation rejects a raw `ProbOracleComp.query` return value, add an explicit
polynomial `List.take` cap matched to the honest oracle's reply length (for instance via
`SymmetricCipher.exists_ciphertext_length_bound` when simulating a symmetric cipher).

<!-- /worked-example -->

To propagate query budgets and instantiate external handlers:

- **Worst-case, multi-channel and expected query budgets:** convert call bounds `IsQueryBounded` to
  cost bounds `IsCostBounded` with
  [QueryCount/Scale.lean](../../CslibFrontier/Languages/Probabilistic/QueryCount/Scale.lean), push
  multi-channel weights through handlers with `IsCostBounded.interpret_demand` in
  [QueryCount/Demand.lean](../../CslibFrontier/Languages/Probabilistic/QueryCount/Demand.lean)
  ([OracleChannelDemand.lean](../../CslibFrontierTests/OracleChannelDemand.lean)), and bound average
  query cost with `OracleComp.expectedCost` and `expectedCost_bind` in
  [QueryCount/Expected.lean](../../CslibFrontier/Languages/Probabilistic/QueryCount/Expected.lean).
- **Instantiating an oracle with a stateful PPT handler:** import
  [Oracle/Substitution.lean](../../CslibFrontier/Computability/Probabilistic/Oracle/Substitution.lean)
  and
  [Oracle/Parameter.lean](../../CslibFrontier/Computability/Probabilistic/Oracle/Parameter.lean) for
  `IsOraclePPTOn.run_interpret_preprocess_open` (or `_of_polyBounded` when the per-call reply and
  added-state allowance is `PolyBounded` rather than computed in unary; closed runs use
  `run_interpret_preprocess`, or `IsOraclePPTOn.isPPTOn_runState` in
  [Oracle/RunState.lean](../../CslibFrontier/Computability/Probabilistic/Oracle/RunState.lean)).
  Always supply a state-growth invariant: individual polynomial-time calls do not keep total time
  polynomial if the handler state doubles on each query
  ([OraclePlainSubstitution.lean](../../CslibFrontierTests/OraclePlainSubstitution.lean),
  [OracleRunStatePPT.lean](../../CslibFrontierTests/OracleRunStatePPT.lean)).

## Certify strict PPT and UC oracle handlers

For deterministic polynomial-time, closed PPT, and strict oracle-PPT certificates—especially UC
simulator, protocol, and reduction handlers—start with the syntax-directed tactic
[`realize_ppt`](../../CslibFrontier/Tactic/RealizePPT.lean) rather than assembling manual
`.comp`/`.prod`/`.fst`/`.snd`/`sumElim` combinator chains:

1. **Try `realize_ppt [def₁, …]` first.** It flattens irrefutable product matches, converts
   `Option` and `Sum` matches (`Option.isNone`, `Option.filter`, etc.) via
   [`option_match_to_elim`](../../CslibFrontier/Tactic/OptionMatch.lean) and
   [`sum_match_to_elim`](../../CslibFrontier/Tactic/SumMatch.lean), shares eligible deterministic
   and closed computed `let` bindings once via `comp'`/`preprocess` (peeling ineligible bindings
   without depth loss, and peeling oracle bindings without sharing), handles capped oracle calls
   (`List.take _ <$> ProbOracleComp.query _`), `ProbOracleComp.sample`, `Bool`-conditioned
   `if … then … else …` branches (`IsOraclePPTOn.cond` and `ComputableInPolyTime.ite`), explicit
   `Option`/`Sum` oracle and closed eliminator dispatch (directly applying
   `IsPPTOn.optionElim` from
   [`PPT/Cases.lean`](../../CslibFrontier/Computability/Probabilistic/PPT/Cases.lean) for closed
   `Option.elim`, `Internal.pptSumElim` in
   [`RealizePPT.lean`](../../CslibFrontier/Tactic/RealizePPT.lean) atop `IsPPTOn.sumElimSnd` for
   computed closed `Sum.elim`, and
   [`Oracle/Combinators.lean`](../../CslibFrontier/Computability/Probabilistic/Oracle/Combinators.lean)
   for oracle branches alongside `@[fun_prop]` head rules such as `enc_structure`,
   `enc_inductive`, and `WordPort.isOraclePPTOn_netCall`), and finite-domain subterms without
   Aesop search blowups. See [RealizePPT.lean](../../CslibFrontierTests/Tactic/RealizePPT.lean)
   and [SumMatch.lean](../../CslibFrontierTests/SumMatch.lean).
2. **Use `ppt` / `polytime` or a `.congr` hop when a routine hides non-syntactic rewrites.** If a
   handler needs a small rewrite (for instance replacing an opaque non-`@[expose]` port's `.query`
   or `.reply` encoding via a 1-line `DFunLike.ext` lemma in its defining module, or rewriting a
   complex expression to a cleaner normal form), apply `.congr` or `rw` first and hand the
   resulting term to `realize_ppt`. If a genuinely reusable primitive or eliminator is missing,
   register a `@[fun_prop]` rule or add a general branch in a low-fan-in module instead of writing
   one-off manual combinator ladders.
3. **Generate UC ports and decoders with [`PortCodec.lean`](../../CslibFrontier/Crypto/Protocols/UC/PortCodec.lean).**
   Declare typed record and sum codecs with `dec_structure`, `dec_inductive`, and `port_equiv`,
   build ports and state codecs with `WordPort.ofDecoder`, `WordPort.ofEquiv`, and
   `WordCodec.ofDecoder`, discharge `PPTCertificate.normalize` in one line via
   `WordCodec.computable_normalize_ofDecoder`, discharge `ProbOracleComp.lowerWith` handler goals
   with `WordPort.lowerWith_{pure,sample,bind,queryPure,forwardParty}` alongside the general
   [`Oracle/Combinators.lean`](../../CslibFrontier/Computability/Probabilistic/Oracle/Combinators.lean)
   pair-input combinators `IsOraclePPTOn.{transport_snd,of_sum_snd,of_option_snd}`, and let
   `realize_ppt` dispatch lowered `queryNet` calls automatically via `WordPort.isOraclePPTOn_netCall`.
4. **Pick the matching UC composition certificate in [`UC/PPT/Composition.lean`](../../CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean).**
   Use `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (or `_nongrowing`) when callee
   replies are uniformly length-bounded, `PPTCertificate.isPPT_comp_of_steady` for steady
   request-bounded state growth, and `PPTCertificate.isPPT_comp_of_stepRel` when reply and state
   bounds hold only along a reachable step relation. Because `IsReplyBounded` quantifies over all
   decoded states, sanitize or discard malformed off-invariant states in simulators (see
   `not_isReplyBounded_padSimWith` in
   [OTPSecureChannel/Certificates.lean](../../CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Certificates.lean)).

## Connect a randomized RAM loop to its answer law

When certifying a randomized algorithm on the Word-RAM rather than a Turing machine, import
[Randomized/LoopSegmentLaw.lean](../../CslibFrontier/Computability/WordRAM/Randomized/LoopSegmentLaw.lean)
and track `LoopSegmentLaw` (pairing exact equality of an observed output's `PMF` with pathwise
instruction and random-call upper bounds and a supported-state postcondition): lift a loop body's
`ExecRandLaw` with `LoopSegmentLaw.single` (charging two guard steps), chain phases across every
supported intermediate state with `LoopSegmentLaw.trans`, and exit on a falsified guard with
`LoopSegmentLaw.finish`
([WordRAMLoopSegmentLaw.lean](../../CslibFrontierTests/WordRAMLoopSegmentLaw.lean)).

## Carry the certificate into a security proof

Follow the contract of [AGENTS.md (Security theorems)](../../AGENTS.md#security-theorems) and
[policy/statements.md](../../policy/statements.md#security-theorems) from the start of every
cryptographic development:

1. **Check model boundaries before proving security.** In
   [Crypto/Computational/Basic.lean](../../CslibFrontier/Crypto/Computational/Basic.lean),
   `ComputationallyIndistinguishable` quantifies over uniform strict-PPT distinguishers
   (`IsPPT encBool`) without requiring the compared `PMF` ensembles themselves to be efficiently
   sampleable. In CCA and hybrid reductions
   ([Encryption/Hybrid.lean](../../CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean),
   [Hybrid/CompositionCCA.lean](../../CslibFrontier/Crypto/Computational/Encryption/Hybrid/CompositionCCA.lean),
   [KEMFromPKE/CCA.lean](../../CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE/CCA.lean)),
   verify canonical `encProd` framing and the KEM ciphertext-space predicate `ctSpace` on
   decryption, enforce challenge freshness on raw ciphertext words, distinguish failed decapsulation
   `none` from an empty key `some []`, and state public-key CPA assumptions with two-stage
   `PKE.cpaExperiment` on `ExplicitCoinPKE.toPKE`
   ([PKE/ExplicitCoin.lean](../../CslibFrontier/Crypto/Protocols/PKE/ExplicitCoin.lean)) rather than
   fixed message pairs.

   For a concrete-to-asymptotic claim, check whether the concrete game admits a different machine
   at each security parameter. With unbounded finite control, a machine can recognize any finite
   set of encoded inputs within a common linear transition bound. If two challenge distributions
   have disjoint supports, a finite subset of the real support with mass above one half then gives
   a constant advantage at each parameter. A negligible error along that transition budget is
   unsatisfiable. When the source counts installed code or precomputation, track it as a separate
   resource and check that the reduction preserves its bound.
   Finite search games can have the same problem when finite control stores a successful response for each supported challenge.
   For example, the checked Lamport and hash-and-sign reviews exhibit success probability one along polynomial transition schedules.
   [Program-size accounting and counterexamples](https://github.com/cslib-community/cslib-frontier/issues/5285#issuecomment-7433730050)
2. **Write every reduction as an explicit program with a strict-PPT witness.** Prove `isPPT_…` or
   `isOraclePPT_…` from the adversary's certificate and any component efficiency hypotheses, prove
   the concrete advantage inequality `Adv(A, n) ≤ f(Adv(B A, n)) + δ n` as a lemma, and derive the
   asymptotic security theorem first by applying each hardness assumption directly to `B A` through
   its efficiency witness
   ([ElGamal/ProbComp.lean](../../CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean) is a
   canonical template). Never leave a premise about a constructed reduction, simulator, extractor or
   hybrid on a security theorem; an algebraic helper taking such a premise must be named
   `…_of_reduction_le` and open its docstring by calling itself a step or helper, not a headline.
3. **Register and verify every named hardness assumption.** Every `Prop`-valued hardness assumption
   (including component security notions assumed of caller arguments) must appear in the
   [assumptions inventory](../programs-crypto-and-probability/assumptions.md) as **standard**
   (docstring cites the exact source definition with a locator verified at the source, listing every
   material deviation such as uniform adversaries or arbitrary setup laws), **novel** (docstring
   states `"novel to this library"`, relates it to standard assumptions and explains plausibility;
   theorems resting on it name the assumption and never claim a cited result), or **vocabulary**
   (generic relations such as `Game.Indistinguishable`, whose concrete instance review checks at
   each call site). Where an insecure instance exists (a constant function, fixed group or zero
   noise law), include a test proving the assumption fails on it
   ([AssumptionNonvacuity.lean](../../CslibFrontierTests/Crypto/AssumptionNonvacuity.lean)).
4. **Run the cryptographic audits before opening a PR.** After building the affected targets and
   `CslibFrontierResults`, run `python3 scripts/check_hardness_assumptions.py` (enforced in CI) and
   inspect any output from the advisory scans `python3 scripts/check_security_premises.py` and
   `python3 scripts/check_reduction_witnesses.py` on changed modules, alongside
   `python3 -B scripts/check_operator_manual.py`.

[complexitylib]: ../sources.md#complexitylib
