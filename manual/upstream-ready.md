# Upstream-ready Foundations graduation catalog

This appendix records a **dated snapshot** (at commit `0e24089be0cd`) of 50 selected
zero-local-dependency leaf modules under
[CslibFrontier/Foundations/](../CslibFrontier/Foundations/AGENTS.md) that are strong
candidates for upstreaming to Mathlib or CSLib. It complements
[upstream reuse and source credit](design-and-assurance/upstream-and-credit.md); for live
repository state, always treat `scripts/upstream_plan.py` as authoritative.

## Snapshot census and selection criteria

At commit `0e24089be0cd`, `CslibFrontier/Foundations/` contains **3,527** Lean
modules (**820** `mathlib-candidate` modules with **378**
zero-local-dependency leaves, **456** zero-local-dependency
`cslib-candidate` leaves, and **1** vendored module) out of
**20,131** modules scanned repository-wide by `scripts/upstream_plan.py summary`.

The 50 leaves below are a curated cross-area selection (balanced across 8 mathematical
sub-areas, prioritizing ready leaves and higher direct importer counts within each sub-area).
Every row passed all six programmatic screens at `0e24089be0cd`:

- **Strict zero-local-dependency leaf:** zero `CslibFrontier.*` imports other than
  `CslibFrontier.Init` (`transitive closure = 1` module) and zero non-`Init` `Cslib.*` imports.
- **Exact upstream classification:** `Target` (`Mathlib` or `CSLib`) and all readiness/blocker
  tags match `scripts/upstream_plan.py` directly.
- **Clean proof hygiene:** zero `sorry`, zero custom axioms, zero `native_decide`, zero
  `set_option maxHeartbeats` overrides, zero `erw` calls, and zero brittle positional
  (`swap`/`rotate_left`/`convert ... using`/6+-tuple) tactic chains.
- **Documentation completeness:** module docstring (`/-!`) present and at least `75%` of all
  public declarations (including `instance` declarations, excluding private docstrings) preceded
  directly by a `/--` docstring.
- **Demonstrated reuse:** active downstream consumers across `CslibFrontier/` (**1,314**
  direct downstream imports across the 50 leaves).
- **Track-specific readiness gate:** **38** `mathlib-candidate` leaves (**27**
  marked `ready now`, meaning zero `upstream_plan.py` warnings, a clean `prepare-mathlib` report
  with `target-file`/`new-file` destination, and zero `Cslib*` namespaces or qualified `Cslib.*`
  declarations anywhere in the file) and **12** `cslib-candidate` leaves (**12**
  marked `ready now`, meaning zero `upstream_plan.py` warnings, whole-new-file eligibility for
  `scripts/upstream.py`, and zero `Cslib.ForMathlib.*` blocks; standard `Cslib` / `Cslib.<Area>`
  namespaces are expected on CSLib-targeted modules).

## Graduation workflow

Query live readiness, inspect Mathlib export destinations, and stage whole-file CSLib exports
with the repository scripts:

```sh
# Whole-repository census and warning-free Mathlib leaves under Foundations/
python3 scripts/upstream_plan.py summary
python3 scripts/upstream_plan.py leaves --target mathlib --area Foundations --clean-only

# Inspect or stage an unblocked Mathlib leaf with destination and import checks
python3 scripts/upstream_plan.py prepare-mathlib CslibFrontier.Foundations.LinearAlgebra.FiniteCount

# Preview copying a whole-new-file CSLib leaf (for additions to existing files, merge manually)
python3 scripts/upstream.py CslibFrontier.Foundations.Data.Nat.Bitwise.Projection --cslib ../cslib --dry-run
```

Before opening an upstream PR, check three polish items on the target file:

- **Namespace alignment:** for Mathlib submissions, strip every `Cslib.ForMathlib.*` and
  `Cslib.*` namespace block across the entire file to the standard Mathlib namespace (`Matrix`,
  `EuclideanSpace`, `Finset`, `Polynomial`, `ProbabilityTheory`, `Nat`, `Real`).
- **Destination markers and additions:** resolve any `needs-destination`, `multi-dest`, or
  `directory-proposal` flag reported by `scripts/upstream_plan.py prepare-mathlib`; files marked
  `addition` or `existing-file-addition` must be merged manually into the existing upstream file.
- **Linter and style parity:** run `python3 -B scripts/run_linter.py` (or `python3 scripts/quick_check.py --lint-only`)
  and confirm general typeclass binders (`[CommRing R]`, `[Field K]`, `[RCLike 𝕜]`).

## Selected 50 zero-local-dependency Foundations leaves

All 50 rows below are strict zero-local-dependency leaves (`0` local `CslibFrontier` imports
beyond `Init`, `0` non-`Init` `Cslib` imports) at `0e24089be0cd`. Column key: **Target** is
the `upstream_plan.py` marker track (`Mathlib` or `CSLib`); **LOC** matches `wc -l` /
`upstream_plan.py`; **M** is the direct `Mathlib.*` import count; **In** is the direct
importer count across `CslibFrontier/`; **Thms** is the public `theorem`/`lemma` count;
**Summary & status notes** reports `ready now` under the track-specific readiness gate above
(for `Mathlib`: clean `prepare-mathlib` + zero warnings + zero `Cslib*` namespaces; for
`CSLib`: whole-new-file eligible + zero warnings + zero `Cslib.ForMathlib.*` blocks, with
ordinary `Cslib.*` namespaces expected).

### Linear algebra and matrices (8)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [LinearAlgebra/FiniteCount.lean](../CslibFrontier/Foundations/LinearAlgebra/FiniteCount.lean) | Mathlib | 160 | 5 | 47 | 8 | Finite Counting for Linear Maps, Hyperplanes, and Matrices (ready now) |
| [LinearAlgebra/Matrix/Rank.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean) | Mathlib | 376 | 7 | 56 | 16 | Subadditivity of matrix rank and rank factorization (strip `Cslib.ForMathlib.Matrix`; `needs-destination`) |
| [LinearAlgebra/Matrix/Spectral.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Spectral.lean) | Mathlib | 431 | 1 | 48 | 26 | Spectral Calculus, Quadratic Forms, and Gram Realization for Hermitian Matrices (strip `Cslib.ForMathlib.Matrix`; `needs-destination`) |
| [LinearAlgebra/Matrix/Stochastic.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Stochastic.lean) | Mathlib | 122 | 3 | 8 | 4 | Stationary vectors of row-stochastic matrices (ready now) |
| [LinearAlgebra/FreeAlgebra.lean](../CslibFrontier/Foundations/LinearAlgebra/FreeAlgebra.lean) | Mathlib | 317 | 2 | 2 | 32 | Coefficients of non-commutative polynomials (ready now) |
| [LinearAlgebra/Matrix/Toeplitz.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/Toeplitz.lean) | Mathlib | 192 | 3 | 4 | 10 | Toeplitz matrices (ready now) |
| [LinearAlgebra/Matrix/PosSemidefTrace.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/PosSemidefTrace.lean) | Mathlib | 132 | 1 | 24 | 6 | Traces of products of positive semidefinite matrices (`needs-destination`) |
| [LinearAlgebra/Matrix/UniformGram.lean](../CslibFrontier/Foundations/LinearAlgebra/Matrix/UniformGram.lean) | Mathlib | 127 | 6 | 3 | 4 | Families with a uniform Gram matrix (ready now) |

### Combinatorics and graphs (6)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Combinatorics/PermutationPattern/Basic.lean](../CslibFrontier/Foundations/Combinatorics/PermutationPattern/Basic.lean) | CSLib | 265 | 7 | 10 | 8 | Ordered permutation patterns in finite point sets (ready now) |
| [Combinatorics/SimpleGraph/Connectivity/WalkTransport.lean](../CslibFrontier/Foundations/Combinatorics/SimpleGraph/Connectivity/WalkTransport.lean) | Mathlib | 73 | 1 | 22 | 5 | Transport along graph reachability (`needs-destination`) |
| [Combinatorics/Sunflower.lean](../CslibFrontier/Foundations/Combinatorics/Sunflower.lean) | CSLib | 202 | 6 | 8 | 6 | The sunflower lemma (ready now) |
| [Combinatorics/SimpleGraph/IndepCount.lean](../CslibFrontier/Foundations/Combinatorics/SimpleGraph/IndepCount.lean) | Mathlib | 439 | 4 | 3 | 6 | Bounding 2-SAT solutions by the number of independent sets (ready now) |
| [Combinatorics/Expander/IteratedProd.lean](../CslibFrontier/Foundations/Combinatorics/Expander/IteratedProd.lean) | CSLib | 221 | 2 | 2 | 14 | Iterated left-nested products (ready now) |
| [Combinatorics/SetPartition/Basic.lean](../CslibFrontier/Foundations/Combinatorics/SetPartition/Basic.lean) | CSLib | 151 | 2 | 4 | 9 | Set partitions and their blocks (ready now) |

### Probability and Gaussian analysis (5)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Probability/Gaussian/Stein.lean](../CslibFrontier/Foundations/Probability/Gaussian/Stein.lean) | Mathlib | 120 | 3 | 13 | 5 | Gaussian integration by parts (ready now) |
| [Probability/Gaussian/PiLinear.lean](../CslibFrontier/Foundations/Probability/Gaussian/PiLinear.lean) | Mathlib | 87 | 5 | 5 | 4 | Linear statistics of Gaussian vectors with independent coordinates (ready now) |
| [Probability/CDF.lean](../CslibFrontier/Foundations/Probability/CDF.lean) | Mathlib | 106 | 2 | 1 | 6 | Continuity, strict monotonicity and the probability integral transform for a cdf (ready now) |
| [Probability/SecondMoment.lean](../CslibFrontier/Foundations/Probability/SecondMoment.lean) | Mathlib | 267 | 6 | 10 | 11 | Second-moment concentration for counts of locally dependent events (`multi-file`; `multi-dest`) |
| [Probability/Gaussian/Polar.lean](../CslibFrontier/Foundations/Probability/Gaussian/Polar.lean) | Mathlib | 148 | 4 | 4 | 5 | Planar standard Gaussian probabilities in polar coordinates (`directory-proposal`) |

### Analysis, inner product spaces, and lattices (8)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Analysis/ENNRealNatDiv.lean](../CslibFrontier/Foundations/Analysis/ENNRealNatDiv.lean) | Mathlib | 76 | 1 | 21 | 5 | Fractions in `ℝ≥0∞` (ready now) |
| [Analysis/BernoulliInequality.lean](../CslibFrontier/Foundations/Analysis/BernoulliInequality.lean) | Mathlib | 92 | 6 | 18 | 4 | Forms of Bernoulli's inequality (ready now) |
| [Analysis/SpecialFunctions/Sqrt.lean](../CslibFrontier/Foundations/Analysis/SpecialFunctions/Sqrt.lean) | CSLib | 183 | 5 | 24 | 9 | Square-root averaging and scaling lemmas (ready now) |
| [Analysis/SpecialFunctions/NthRoot.lean](../CslibFrontier/Foundations/Analysis/SpecialFunctions/NthRoot.lean) | CSLib | 70 | 3 | 12 | 6 | Real power bounds for `Nat.nthRoot` (ready now) |
| [Analysis/Asymptotics/GrowthDominance.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/GrowthDominance.lean) | Mathlib | 148 | 8 | 37 | 8 | Eventual growth-rate dominance bounds (strip `Cslib.ForMathlib.Real`) |
| [Analysis/SpecialFunctions/Trigonometric/Bounds.lean](../CslibFrontier/Foundations/Analysis/SpecialFunctions/Trigonometric/Bounds.lean) | Mathlib | 136 | 6 | 6 | 4 | Degree-ten Taylor bounds and tangent lines for `sin` and `cos` (ready now) |
| [Analysis/Convex/OneSidedDeriv.lean](../CslibFrontier/Foundations/Analysis/Convex/OneSidedDeriv.lean) | Mathlib | 165 | 3 | 4 | 6 | One-sided derivatives of convex functions on the line (ready now) |
| [Analysis/InnerProductSpace/PiL2.lean](../CslibFrontier/Foundations/Analysis/InnerProductSpace/PiL2.lean) | Mathlib | 110 | 2 | 18 | 6 | Norms of matrix-vector products on `EuclideanSpace ℂ ι` (strip `Cslib.ForMathlib.EuclideanSpace`; strip `Cslib.ForMathlib.Matrix`) |

### Finite sets, averaging, and counting (6)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Data/List/GetD.lean](../CslibFrontier/Foundations/Data/List/GetD.lean) | Mathlib | 107 | 2 | 61 | 8 | Defaulted lookups (ready now) |
| [Data/Finset/SumAveraging.lean](../CslibFrontier/Foundations/Data/Finset/SumAveraging.lean) | Mathlib | 109 | 4 | 46 | 7 | Strict constant bounds and averaging for finite sums (ready now) |
| [Data/Finset/Variance.lean](../CslibFrontier/Foundations/Data/Finset/Variance.lean) | Mathlib | 111 | 4 | 21 | 6 | Variance and covariance of uniform averages (ready now) |
| [Data/Finset/CardCover.lean](../CslibFrontier/Foundations/Data/Finset/CardCover.lean) | Mathlib | 71 | 3 | 56 | 5 | Cardinality Bounds for Covered and Filtered Finsets (ready now) |
| [Data/List/SumBounds.lean](../CslibFrontier/Foundations/Data/List/SumBounds.lean) | Mathlib | 72 | 2 | 56 | 5 | Constant bounds and nonnegativity for mapped list sums (ready now) |
| [Data/Finset/CardFilter.lean](../CslibFrontier/Foundations/Data/Finset/CardFilter.lean) | Mathlib | 68 | 2 | 44 | 4 | Complement, additive, and disjoint-union cardinality bounds for filtered finsets (ready now) |

### Bit strings and natural-number arithmetic (7)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Data/Nat/Power.lean](../CslibFrontier/Foundations/Data/Nat/Power.lean) | Mathlib | 221 | 3 | 70 | 14 | Inequalities on powers of natural numbers (ready now) |
| [Data/Nat/Bits.lean](../CslibFrontier/Foundations/Data/Nat/Bits.lean) | Mathlib | 129 | 4 | 26 | 11 | Recovering a natural number from its binary digits (ready now) |
| [Data/Nat/Log.lean](../CslibFrontier/Foundations/Data/Nat/Log.lean) | Mathlib | 133 | 1 | 85 | 9 | Powers with logarithmic exponents (ready now) |
| [Data/Nat/LeastGreatest.lean](../CslibFrontier/Foundations/Data/Nat/LeastGreatest.lean) | Mathlib | 79 | 1 | 53 | 6 | Least witnesses, greatest witnesses, and predicate transitions on `ℕ` (ready now) |
| [Data/Nat/Bitwise/Projection.lean](../CslibFrontier/Foundations/Data/Nat/Bitwise/Projection.lean) | CSLib | 392 | 6 | 29 | 34 | Bit projections and highest differing positions (ready now) |
| [Data/BitString/Counter.lean](../CslibFrontier/Foundations/Data/BitString/Counter.lean) | CSLib | 186 | 3 | 26 | 16 | A binary counter (ready now) |
| [Data/ZMod/NatCast.lean](../CslibFrontier/Foundations/Data/ZMod/NatCast.lean) | Mathlib | 56 | 2 | 83 | 4 | Casts of natural-number expressions to `ZMod` (ready now) |

### Univariate and multivariate polynomials (5)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Data/Polynomial/CoeffList.lean](../CslibFrontier/Foundations/Data/Polynomial/CoeffList.lean) | CSLib | 223 | 4 | 23 | 21 | Polynomials as lists of their low coefficients (ready now) |
| [Data/MvPolynomial/Shift.lean](../CslibFrontier/Foundations/Data/MvPolynomial/Shift.lean) | CSLib | 264 | 4 | 15 | 15 | Shifting the variables of a multivariate polynomial (ready now) |
| [Data/MvPolynomial/Degrees.lean](../CslibFrontier/Foundations/Data/MvPolynomial/Degrees.lean) | Mathlib | 145 | 2 | 40 | 16 | Total-degree bounds without nontriviality assumptions, and the degree vector (`addition`) |
| [Algebra/Polynomial/RootCount.lean](../CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean) | Mathlib | 98 | 1 | 53 | 6 | Root-counting bounds for univariate polynomials (strip `Cslib.ForMathlib.Polynomial`) |
| [Data/Polynomial/LagrangeEval.lean](../CslibFrontier/Foundations/Data/Polynomial/LagrangeEval.lean) | Mathlib | 130 | 1 | 34 | 5 | The value of a polynomial at any point from its values at the nodes (strip `Cslib.ForMathlib.Lagrange`) |

### Algebra, finite fields, and permutations (5)

| Module | Target | LOC | M | In | Thms | Summary & status notes |
|---|---|---:|---:|---:|---:|---|
| [Algebra/BigOperators/Fin.lean](../CslibFrontier/Foundations/Algebra/BigOperators/Fin.lean) | Mathlib | 187 | 7 | 36 | 11 | Truncation, telescoping and summation by parts for finite sums (ready now) |
| [FieldTheory/Finite/Basic.lean](../CslibFrontier/Foundations/FieldTheory/Finite/Basic.lean) | Mathlib | 138 | 6 | 14 | 6 | Finite fields, groups with zero, and torus Laurent extraction (ready now) |
| [GroupTheory/Perm/Fixing.lean](../CslibFrontier/Foundations/GroupTheory/Perm/Fixing.lean) | Mathlib | 137 | 5 | 11 | 4 | Counting the permutations that fix a set (ready now) |
| [NumberTheory/PrimeCounting.lean](../CslibFrontier/Foundations/NumberTheory/PrimeCounting.lean) | CSLib | 188 | 1 | 12 | 8 | Counting the primes up to m, in natural numbers (ready now) |
| [RingTheory/ChristolFurstenberg/FormalSeries.lean](../CslibFrontier/Foundations/RingTheory/ChristolFurstenberg/FormalSeries.lean) | CSLib | 740 | 3 | 6 | 17 | Computable Formal Power Series, Frobenius Dilation, and Cartier Operators (ready now) |

## Next-wave polish clusters (disjoint from the selected 50)

Every module named below is **outside** the 50-leaf snapshot table above and lies in a pure
`Foundations/` transitive closure of size at most 4 (with zero non-`Init` `Cslib.*` imports):

- **`Foundations/Data/BitString/` (`cslib-candidate`):** `Data/BitString/List/Binary` (in=97, closure=2 via `Data.Nat.Bits`, ns `Cslib.BitString`); `Data/BitString/ZModTwo` (in=45, closure=2 via `Data.BitString.Sign`, ns `Cslib.BitString`); `Data/BitString/ZModSpace` (in=29, closure=4 via `Data.BitString.ZModTwo`, `LinearAlgebra.FiniteCount`, ns `Cslib.BitString`); `Data/BitString/ShortWords` (in=26, closure=3 via `Data.BitString.WordsOfLength`, `Data.List.WordsLe`, ns `Cslib.BitString`); `Data/BitString/List/BinaryOrder` (in=26, closure=3 via `Data.BitString.List.Binary`, ns `Cslib.BitString`); `Data/BitString/List/LowBits` (in=25, closure=3 via `Data.BitString.List.Binary`, ns `Cslib.BitString`). Short closures (`2`–`4` modules) that graduate in topological order once their named `Foundations` prerequisites land upstream.
- **`Foundations/LinearAlgebra/Matrix/` (`mathlib-candidate`):** `LinearAlgebra/Matrix/BlockDiagonalOrder` (in=14, leaf, ns `Cslib.ForMathlib.Matrix`); `LinearAlgebra/Matrix/Kronecker` (in=14, closure=2 via `LinearAlgebra.Matrix.Rank`, ns `Cslib.ForMathlib.Matrix`); `LinearAlgebra/Matrix/Farkas` (in=13, closure=2 via `LinearAlgebra.Matrix.FourierMotzkin`, ns `Cslib.ForMathlib.Matrix`); `LinearAlgebra/Matrix/UnitaryGroup` (in=12, closure=2 via `Algebra.Star.Unitary`); `LinearAlgebra/Matrix/LinearProgramming` (in=12, closure=3 via `LinearAlgebra.Matrix.Farkas`); `LinearAlgebra/Matrix/Cramer` (in=10, leaf, addition). Short closures (`1`–`4` modules) that become clean Mathlib PRs once their `Cslib.ForMathlib.*` namespaces and destination markers are normalized.
- **`Foundations/Probability/` (`mathlib-candidate`):** `Probability/Gaussian/Multivariate` (in=36, closure=2 via `Probability.Gaussian.Real`); `Probability/Gaussian/Real` (in=32, leaf); `Probability/Gaussian/Discrete` (in=13, leaf); `Probability/Gaussian/Moments` (in=13, closure=3 via `MeasureTheory.Integral.CauchySchwarz`, `Probability.Gaussian.Stein`); `Probability/UnionBound` (in=8, leaf); `Probability/Gaussian/CDF` (in=7, closure=3 via `Probability.CDF`, `Probability.Gaussian.Real`). Compact Gaussian and concentration closures ready for Mathlib once their leaf prerequisite (e.g., `Probability.Gaussian.Real`) lands.
