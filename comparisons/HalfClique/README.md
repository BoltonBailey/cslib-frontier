# Two negation bounds from the Walsh span predicate

## A randomized negation lower bound for HALF-CLIQUE

[Check.lean](Check.lean) proves `Cslib.Circuits.Boolean.Signed.halfClique_negations` from the
Walsh seed. The library proves the same statement with a native seed, perfect matching on hosts of
degree at most three, in
[HalfCliqueMatching.lean](../../CslibFrontier/Computability/Circuit/Boolean/HalfCliqueMatching.lean);
this comparison is the independent second route.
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

## Cubic versus exponential size at adjacent NOT budgets

[NegationTransfer.lean](NegationTransfer.lean) proves
`Cslib.Circuits.Boolean.NegationTransfer.walsh_negation_separation`.
For a fixed positive integer $q$ and every sufficiently large total input
length $N$, put $m=\lfloor N/5\rfloor$ and $r=\lceil\log_2 m\rceil$.
The same single-output Boolean function has the following bounds.

| NOT budget | Gate count |
| --- | --- |
| Exactly $r+1$ | At most $40100(N+1)^3$ |
| Exactly $r$ | A circuit exists |
| At most $r$ | Every circuit has at least $2^{\lfloor N/(20q^{16})\rfloor}$ gates |

Take $h$ to be the Walsh span predicate on $m$ bits and set $b=2^r-1$.
The function on the first $2b+m$ inputs is

$$F(a,z,x)=h(x)\lor\bigvee_{i=1}^b(a_i\land\neg z_i).$$

The remaining bits are ignored. The seed is monotone. Raising the two bits
of a control pair successively can make the attached function decrease.

The Walsh layout has at most $m$ rows and $8m+1$ coordinates. The
[Boolean span circuit](../../CslibFrontier/Computability/Circuit/Boolean/SelectedRows.lean)
uses a kernel vector with prescribed first coordinate to test whether the
enabled rows span the target. Encoding each field element in one bit gives a
bound of $2500(9m+2)^3$ gates. The
[padded transfer](../../CslibFrontier/Computability/Circuit/Boolean/NegationTransfer/Padding.lean)
turns this into the upper bound in the table. At the smaller budget it extracts
a zero-NOT seed test of size at most one plus the circuit size. Applying
`WalshSeed.exponential` gives the lower bound on the same function.

## Reproducing both theorems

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
targets Lean 4.29 and may emit deprecation warnings under Frontier's toolchain.
The native targets and all four comparison clients are checked with warnings
treated as errors. Both applications reject any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. The runner exports the Walsh proof,
comparison clients and native transfer modules for kernel replay with
`leanchecker`.

The ordinary Frontier target contains the [general transfer](../../CslibFrontier/Computability/Circuit/Boolean/HalfCliqueNegations.lean)
and its native instantiation,
[HalfCliqueMatching.lean](../../CslibFrontier/Computability/Circuit/Boolean/HalfCliqueMatching.lean),
which closes [issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505).
Both unconditional Walsh applications use this separate comparison, following the
[MatrixExponent](../MatrixExponent/README.md) layout. Since the native theorem has the same full
name, no module should import both `HalfCliqueMatching` and this comparison's `Check`. The native
code builds on the signed decomposition, sampling and threshold constructions in the same checkout.

## Proof of the HALF-CLIQUE bound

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
   a quarter of all possible edges. Each position also carries an h-bit
   colour, and each matching shifts the colours of its left and right
   endpoints by two masks of its own, so each side of a matching has
   distinct colours. A clique then pays for at most 2^h ≤ 2l colours on
   each side rather than for every position, as in [Nunley v1, §13](https://hexagonmath.org/pdf/2612.04373v1).
   Certificate parts choose one symbol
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
