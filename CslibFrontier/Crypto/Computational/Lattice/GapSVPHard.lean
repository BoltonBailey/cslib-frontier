/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Data.Matrix.RowTable

import CslibFrontier.Probability.PMF.Event

/-!
# Worst-case hardness of `GapSVP`

The worst-case hardness assumption for the promise problem `GapSVP_γ` on full-rank lattices,
stated for uniform strict probabilistic polynomial-time algorithms on multi-tape Turing machines.

An instance is a `GapSVPInput`: a unary security parameter `κ`, a row-major integer basis `B` of
a full-rank lattice `L(B) = intLattice B` in `ℝ^{n κ}`, and a rational squared threshold `d²`. The
answer `b : Bool` is correct when it accepts the YES instances `λ₁(L) ≤ d` and rejects the NO
instances `γ d < λ₁(L)` (`GapSVP.IsCorrect`). `GapSVP.WorstCaseHard n γ` says that each uniform
strict PPT algorithm answers correctly with probability at least `2 / 3` on every full-rank
instance of rank `n κ` for only finitely many `κ`.

The problem is `GapSVP_γ` of [AnthropicLattices2026P04], Definition 1.1(b), p. 2. When
`n κ = κ`, the frequency of success matches the abstract on p. 1. Corollary 1.4, p. 3,
turns an IND-CPA adversary with advantage at least `n^{-c}` at infinitely many ranks `n` into
an algorithm that solves `GapSVP` at all but finitely many of those ranks. The Lean definition
follows the conventions of `Cslib.Crypto.SIS.MR07.WorstCaseSIVPHard`.

## Differences from the source

* **Integer bases.** Instances are integer bases `B : Matrix (Fin n) (Fin n) ℤ` with `B.det ≠ 0`,
  presented as `RowTable.ofMatrix B`, where the source allows bases of lattices in `ℚⁿ`. Scaling a
  rational basis by the common denominator of its entries multiplies `λ₁` and the threshold by the
  same factor, so the two problems are equivalent.
* **Squared thresholds.** The threshold is `d = √d²` for a rational `d² > 0`, which includes every
  rational `d > 0` of the source.
* **Approximation factor.** `WorstCaseHard` requires `γ κ ≥ 1` eventually. The underlying
  `NoFrequentSolver` is monotone for arbitrary real factors. At positive rank
  and `γ κ < 1`, the identity basis with `d² = 1` is both a YES and a NO instance. At rank zero
  the shortest length is zero, so the YES and NO conditions cannot overlap for `0 ≤ γ κ`.
* **Security parameter.** The source indexes instances by rank. Here the algorithm also reads
  `κ` in unary, and the success condition counts parameters `κ`. Taking `n κ = κ` recovers the
  source's indexing. For a general schedule, infinitely many parameters can represent a single
  rank. A polynomial upper bound on `n κ` in terms of `κ` alone does not bound the length of
  the unary parameter in terms of the rank.

## Main definitions

* `Cslib.Crypto.GapSVPInput`, `Cslib.Crypto.GapSVPInput.enc`: structured input and encoding for
  `GapSVP`.
* `Cslib.Crypto.GapSVP.WorstCaseHard`: worst-case hardness of `GapSVP_γ` on full-rank integer
  bases. Each uniform strict PPT algorithm succeeds on all promised inputs at rank `n κ` for only
  finitely many parameters `κ`.

## Main results

* `Cslib.Crypto.GapSVP.isCorrect_prob_ge_of_yes_no`: combines YES-instance soundness and
  NO-instance completeness into a `GapSVP.IsCorrect` probability lower bound for any `PMF Bool`.
* `Cslib.Crypto.GapSVP.WorstCaseHard.eventually_disjoint`: eventual disjointness of the
  GapSVP promises under the validated hardness assumption; consumption is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.GapSVP.WorstCaseHard.anti`: hardness within a factor `γ'` implies hardness within
  every eventually valid smaller factor `γ ≤ γ'`.

## References

* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*][AnthropicLattices2026P04]
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Definition 2.2.
-/

public section

namespace Cslib.Crypto

open Filter Turing.MultiTapeTM Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto.SIS.MR07

/-- Irrational-free structured input for the gap shortest vector problem (`GapSVP`): unary security
parameter, row-major integer basis matrix (`IntTable`), and exact rational squared threshold
`distSq`. -/
structure GapSVPInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Exact rational squared threshold `d²`. -/
  distSq : ℚ
  deriving DecidableEq, Repr

namespace GapSVPInput

/-- Length-framed `enc_structure` bit-string layout for `GapSVPInput`: encodes the tuple
`(secParam, basisB, distSq)` using `encUnary`, `IntTable.enc`, and `encRat` in order. -/
enc_structure enc : GapSVPInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  distSq : encRat

end GapSVPInput

/-- Combine YES-instance soundness and NO-instance completeness into a lower bound on the
probability of `GapSVP.IsCorrect γ L d` for any `γ ≥ 1` and `p ≤ 1`. Outside the promise every
Boolean answer is correct, so the probability is `1 ≥ p`. -/
theorem GapSVP.isCorrect_prob_ge_of_yes_no {E : Type*} [NormedAddCommGroup E]
    {L : Submodule ℤ E} {γ d p : ℝ} {μ : PMF Bool} (hγ : 1 ≤ γ) (hp : p ≤ 1)
    (hyes : GapSVP.IsYes L d → p ≤ (μ true).toReal)
    (hno : GapSVP.IsNo γ L d → p ≤ (μ false).toReal) :
    p ≤ (μ.toOuterMeasure {b | GapSVP.IsCorrect γ L d b}).toReal := by
  by_cases hy : GapSVP.IsYes L d
  · refine (hyes hy).trans (PMF.toOuterMeasure_apply_singleton μ true ▸
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ fun b hb =>
          ⟨fun _ => hb.1, fun hn => (GapSVP.not_isYes_and_isNo hγ L d ⟨hy, hn⟩).elim⟩))
  · by_cases hn : GapSVP.IsNo γ L d
    · refine (hno hn).trans (PMF.toOuterMeasure_apply_singleton μ false ▸
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_mono _ fun b hb => ⟨fun h => (hy h).elim, fun _ => hb.1⟩))
    · have huniv : {b | GapSVP.IsCorrect γ L d b} = Set.univ := by
        ext b
        simp [GapSVP.IsCorrect, hy, hn]
      rw [huniv, (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _),
        ENNReal.toReal_one]
      exact hp

/-- Unguarded solver-absence helper for monotonicity: no uniform strict PPT algorithm succeeds
on every promised input with probability at least `2 / 3` for infinitely many parameters.
Unlike `GapSVP.WorstCaseHard`, this helper permits arbitrary real approximation factors. -/
@[expose] def GapSVP.NoFrequentSolver (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ A : GapSVPInput → ProbComp Bool, IsPPTOn GapSVPInput.enc encBool A →
    ¬ ∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ distSq : ℚ,
      0 < distSq → (2 / 3 : ℝ) ≤
        ((ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, distSq⟩)).toOuterMeasure
          {b | GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (distSq : ℝ)) b}).toReal

/-- Hardness of `GapSVP` within a factor `γ'` implies hardness within every smaller factor: an
answer that is correct for `GapSVP_γ` is correct for `GapSVP_{γ'}`, whose NO instances are among
those of `GapSVP_γ`. -/
theorem GapSVP.NoFrequentSolver.anti {n : ℕ → ℕ} {γ γ' : ℕ → ℝ} (hγ : ∀ κ, γ κ ≤ γ' κ)
    (h : GapSVP.NoFrequentSolver n γ') : GapSVP.NoFrequentSolver n γ := by
  intro A hA hfreq
  refine h A hA (hfreq.mono fun κ hκ B hB distSq hd => (hκ B hB distSq hd).trans ?_)
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  exact PMF.toOuterMeasure_mono _ fun b hb => hb.1.mono (hγ κ) (Real.sqrt_nonneg _)

/-- **Worst-case hardness of `GapSVP_γ`** ([AnthropicLattices2026P04], Definition 1.1(b), p. 2,
and the abstract, p. 1): no uniform strict PPT algorithm `A` decides `GapSVP_{γ κ}` with
probability at least `2 / 3` on every full-rank integer basis of rank `n κ` and every rational
squared threshold `d² > 0`, for infinitely many `κ`. The answer is correct when
`GapSVP.IsCorrect (γ κ) (intLattice B) √d²` holds; outside the promise every answer is correct.
The eventual guard `1 ≤ γ κ` makes the YES and NO promises disjoint at all sufficiently large
parameters. Integer bases, squared rational thresholds, and security-parameter indexing follow
the formalization differences documented in this module. -/
@[expose] def GapSVP.WorstCaseHard (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  (∀ᶠ κ in atTop, 1 ≤ γ κ) ∧ GapSVP.NoFrequentSolver n γ

/-- The two promises are eventually disjoint under the public hardness assumption. -/
theorem GapSVP.WorstCaseHard.eventually_disjoint {n : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : GapSVP.WorstCaseHard n γ) {E : Type*} [NormedAddCommGroup E] :
    ∀ᶠ κ in atTop, ∀ (L : Submodule ℤ E) (d : ℝ), ¬ (GapSVP.IsYes L d ∧ GapSVP.IsNo (γ κ) L d) :=
  h.1.mono fun _ hγ => GapSVP.not_isYes_and_isNo hγ

/-- Hardness descends to smaller factors as long as the smaller factor is eventually valid. -/
theorem GapSVP.WorstCaseHard.anti {n : ℕ → ℕ} {γ γ' : ℕ → ℝ}
    (h : GapSVP.WorstCaseHard n γ') (hvalid : ∀ᶠ κ in atTop, 1 ≤ γ κ)
    (hγ : ∀ κ, γ κ ≤ γ' κ) : GapSVP.WorstCaseHard n γ :=
  ⟨hvalid, h.2.anti hγ⟩

end Cslib.Crypto
