# A randomized negation lower bound for HALF-CLIQUE

[Check.lean](Check.lean) proves `Cslib.Circuits.Boolean.Signed.halfClique_negations`.
Write N = m(m−1)/2 for the number of input bits of an m-vertex undirected simple graph.
For every fixed natural A there is an additive constant D such that, for every
sufficiently large m, a randomized circuit with at most N^A gates and q NOT gates
that computes HALF-CLIQUE with success probability at least 2/3 on **each** graph satisfies

    ⌊log₂ N⌋ ≤ q + ⌊log₂ ⌊log₂ N⌋⌋ + D.

The clique target may be either rounding of m/2 at each m. A circuit is a finite
probability law on ordinary De Morgan circuits. The size and NOT budgets apply to
every coin outcome, even an outcome assigned weight zero. One outcome gives the
deterministic case. Inputs are free, constants cost one, depth and fan-out are
unrestricted. In the free-constants convention two shared constant gates suffice
to translate any circuit, and rounding the polynomial exponent up and increasing
it by one absorbs that cost for large N. This last convention comparison is on paper.

## Reproducing the theorem

From a built Frontier checkout, run

```sh
python3 comparisons/HalfClique/check.py
```

For offline use add `--source /path/to/lifting`, pointing at
[shmcg/lifting at 8f2c327](https://github.com/shmcg/lifting/tree/8f2c3279476e3a7c042d411281706feb150a0602).
The runner checks a digest of the 38 PCProof source files, applies
[proof-only changes](toolchain.patch) for the Frontier Lean and Mathlib versions,
and compiles the proof in a temporary directory. It does not import external
compiled objects or change the project's dependencies. The patch adapts Apache-2.0
sources from [Lifting theorems in communication complexity][lifting-notice].
See Frontier's [NOTICE](../../NOTICE) for attribution. The external development
targets Lean 4.29 and may emit deprecation warnings under 4.37. The Frontier
library and the three comparison clients are checked with warnings treated as
errors. The final client fails on any axiom outside `propext`, `Classical.choice`
and `Quot.sound`. The runner also invokes Lean's kernel replay tool on the
external proof, comparison clients and native transfer modules, relative to their imports.

The ordinary Frontier target contains the [general transfer](../../CslibFrontier/Computability/Circuit/Boolean/HalfCliqueNegations.lean).
The unconditional application uses this separate comparison, following the
[MatrixExponent](../MatrixExponent/README.md) layout. It has no seed hypothesis.
[Issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505)
tracks a seed for the ordinary library target. The native code builds on the
signed decomposition, sampling and threshold constructions in the same checkout.

## Proof

1. **One sample for all inputs.** Approximate the vector of success probabilities
   by a list of K = 1024(N+1) coin outcomes. Every positive input receives at
   least K/6 more accepting votes than any negative input. Decompose each
   sampled circuit into 2^q positive and 2^q−1 negative zero-NOT tests. Each
   test has size at most s+q+1 for original size s.
2. **A finite charging argument.** Suppose a monotone projection computes OR of
   B independent copies of a seed g with g(0)=0. Put r = K·2^q. A threshold of
   the sum of all positive votes on any one block costs at most
   r(s+q+1) + 40(r+1)^3 + 6 gates after fixing the other blocks. If this is
   below the exact monotone complexity of g, some accepting block has no
   more positive votes than a rejecting block. Fix that rejecting block.
   Its negative score must be at least K/6 above the accepting block's,
   which is at least the previous negative score by monotonicity. Iterating
   yields B ≤ 6(2^q−1). This variant of the argument of
   [Sheshadri v2, Theorem 17](https://arxiv.org/pdf/2608.07611v2#page=30)
   samples circuits and uses no input distribution hypothesis.
3. **Packing.** Use the control idea of [Sheshadri v2, Lemma 18](https://arxiv.org/pdf/2608.07611v2#page=31).
   For a block of length l take words of length h = ⌈log₂ l⌉ over 2h symbols.
   One unordered pair of distinct letters per coordinate gives a matching
   by all orientations. Crossing different orientations forces equality in
   some coordinate. Keeping l orientations per matching retains at least
   a quarter of all possible edges. Certificate parts choose one symbol
   each and check pairwise compatibility and required input bits. With
   polynomially many parts (here at most (l+1)^3) and a fixed alphabet the
   construction fits Ω(N/l) copies for each fixed logarithmic block scale.
   The projection allows repetitions, including for padding vertices.
4. **Seed.** [WalshSeed.lean](WalshSeed.lean) translates a native zero-NOT
   circuit to the zero-NOT model of [the pinned Walsh proof](https://github.com/shmcg/lifting/blob/8f2c3279476e3a7c042d411281706feb150a0602/PCDAG/PCProof/WalshLayout.lean#L82)
   without a gate increase. [WalshCertificate.lean](WalshCertificate.lean)
   groups the coefficients of selected GF(2) rows by vertex. The target
   coordinate is checked at the origin and each arc coordinate sees only
   its endpoints. This gives at most l parts and a constant alphabet. The
   seed is the formal Walsh construction in [Appendix A of the December 19 draft][walsh-paper].
5. **Choosing the block length.** For q at most log₂ N the threshold cost
   is polynomial in N. A sufficiently large constant multiple of the bit
   length of N makes exponential seed hardness exceed that polynomial.
   Taking logs of the finite bound gives the stated result.

[Sheshadri v2, Theorem 5](https://arxiv.org/pdf/2608.07611v2#page=7) gives a loss of
twice log₂ log₂ N plus a constant. This application reduces the coefficient
to one. The underlying ingredients are recent preprints. No priority claim
is implied. The theorem leaves a growing gap to a fixed additive deficit
from the general logarithmic NOT budget, and it does not separate P and NP.

[lifting-notice]: https://github.com/shmcg/lifting/blob/8f2c3279476e3a7c042d411281706feb150a0602/NOTICE
[walsh-paper]: https://raw.githubusercontent.com/shmcg/shmcg.github.io/401a96e61347328aed95b8650385066080e5978c/papers/explicit-monotone-lower-bounds.pdf#page=16
