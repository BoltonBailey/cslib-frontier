/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Algebra.Polynomial.DyadicSignProduct
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Threshold degree of the intersection of two halfspaces

This module formalizes upper and lower bounds on the polynomial threshold function (PTF) degree
(`BitString.IsPTF`) and rational-approximation degree (`BitString.HasRationalApprox`) of
intersections of integer-weight halfspaces (`WeightedThreshold.ltfEval`), together with
pattern-matrix discrepancy and communication-complexity corollaries.

## Main results

1. **Beigel–Reingold–Spielman and Newman `O(M)` (`O(log W_margin)`) upper bounds**
   [BeigelReingoldSpielman1995], [Newman1964]:
   * `Cslib.BitString.hasRationalApprox_ltfEval`: every integer-weight halfspace with odd-shifted
     margin `|2 * (∑ i, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M` admits a rational approximation of
     degree `2 * s * (M + 1)` and error `< 2 / 3 ^ (2 * s)` (directly reusing
     `Polynomial.three_mul_abs_prod_two_pow_sub_le` from `DyadicSignProduct.lean`).
   * `Cslib.BitString.isPTF_and_of_hasRationalApprox`: any two Boolean functions admitting
     rational approximations of degrees `d₁, d₂` with errors `ε₁ + ε₂ ≤ 1` have conjunction
     represented by a PTF of degree at most `d₁ + d₂`.
   * `Cslib.BitString.isPTF_and_ltfEval`: the intersection of any two integer-weight halfspaces
     with odd-shifted margin bound `W_margin = 2 ^ M` has PTF degree at most `4 * (M + 1)`
     (`O(log W_margin)`, parameterized directly by the margin exponent `M`, distinct from the
     per-coordinate weight ceiling `W` in `exists_two_ltfEval_threshold_degree_bounds`).
   * `Cslib.BitString.isPTF_all_ltfEval`: the intersection of `k` integer-weight halfspaces with
     odd-shifted margin bound `W_margin = 2 ^ M` has PTF degree at most `2 * k * s * (M + 1)`
     whenever `3 * k ≤ 3 ^ (2 * s)` (`O(k · log k · log W_margin)`).

2. **Sherstov's one-way rational-approximation necessity lemma for conjunctions**
   [Sherstov2013Halfspaces]:
   * `Cslib.BitString.hasRationalApprox_or_of_isPTF_and`: if `f(x) && g(y)` on disjoint variables
     is a degree-`d` PTF, then either `f` or `g` admits a degree-`d` rational approximation with
     uniform error `< 4 / 5` (one-way implication with a disjunction; the converse
     `isPTF_and_of_hasRationalApprox` requires rational approximations of both factors with
     `ε₁ + ε₂ ≤ 1`). Proved via Hahn–Banach separation (`geometric_hahn_banach_open`) and an
     explicit four-quadrant bilinear dual matrix.

3. **Newman's univariate rational-approximation lower bound and `MAJ_n ∧ MAJ_n = Θ(log n)`**
   [Newman1964], [Sherstov2013Halfspaces]:
   * `Cslib.BitString.le_two_mul_natDegree_of_univariate_rational_approx`: any univariate rational
     approximation `(p, q)` of degree `≤ d` approximating `sgn(t)` to error `< 4 / 5` on
     `{±(R ^ 2) ^ i | i < k}` (`17 ≤ R`) satisfies `k ≤ 2 * d`, proved via complex factorization
     (`IsAlgClosed.splits`) and a finite geometric root-exclusion product bound.
   * `Cslib.BitString.isPTF_and_majority` and `Cslib.BitString.not_isPTF_and_majority_of_pow_le`:
     tight `Θ(log n)` threshold degree for the intersection of two majority functions
     `majority n (x) && majority n (y)` (settling the O'Donnell–Servedio conjecture).

4. **Explicit `Θ(min(√N, log W))` two-halfspace threshold-degree bounds (`Θ(√N)` for
   `log W = Ω(√N)`)** [Sherstov2013Halfspaces]:
   * `Cslib.BitString.dyadicBlockHalfspace`: an explicit integer-weight halfspace (`ltfEval`) on
     `(L + 1) * (d + 1)` bits with per-coordinate weights in `[-2 ^ L, 2 ^ L]` formed from `d + 1`
     copies of each power `2 ^ t` (`t < L`) minus `2 ^ L` times `d + 1` carry-subtraction bits.
   * `Cslib.BitString.not_hasRationalApprox_dyadicBlockHalfspace` and
     `Cslib.BitString.not_isPTF_and_dyadicBlockHalfspace`: whenever `20 * d < L`,
     `dyadicBlockHalfspace L d` has no degree-`d` `(4 / 5)`-rational approximation and the
     intersection of two disjoint copies has threshold degree `> d`, matching the BRS upper bound
     `isPTF_and_dyadicBlockHalfspace` up to constants (`Θ(√N)` at `L = 20 * d + 1`; both upper and
     lower bounds sit strictly below the trivial degree ceiling `N` starting at `d = 2`, `N = 252`).
   * `Cslib.BitString.twoHalfspacesEquiv`, `Cslib.BitString.twoHalfspacesWeightsLeft`,
     `Cslib.BitString.twoHalfspacesWeightsRight`, `Cslib.BitString.twoHalfspacesFin`,
     `Cslib.BitString.not_isPTF_twoHalfspacesFin`, `Cslib.BitString.isPTF_twoHalfspacesFin`:
     explicit computable integer weight vectors on `Fin N` (reindexing and zero-padding
     `dyadicBlockWeights` across disjoint supports in `[0, 2 * (L + 1) * (d + 1))`) and the
     resulting `Fin N → Bool` two-halfspace intersection, together with their existential corollary
     `Cslib.BitString.exists_two_ltfEval_threshold_degree_bounds` giving explicit finite bounds
     `d < deg_± ≤ 4 * (20 * d + 1 + Nat.clog 2 (2 * d + 3) + 1)` under
     `2 * (20 * d + 2) * (d + 1) ≤ N` and per-coordinate weight ceiling `2 ^ (20 * d + 1) ≤ W`
     (`Θ(min(√N, log W))` for `W ≥ 2`, and tight `Θ(√N)` for this family in the sufficiently large
     weight regime `log W = Ω(√N)`).

5. **Pattern-matrix discrepancy and randomized communication lower bounds**
   [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]:
   * `Cslib.Communication.exists_discrepancy_patternFun_le_of_not_isPTF`: any Boolean function with
     `¬ IsPTF d f` lifts to a distribution `ν` on the `(N, k)`-pattern matrix with
     `discrepancy ν (patternFun N k f) ≤ 1 / √(k ^ (d + 1))`.
   * `Cslib.BitString.exists_discrepancy_patternFun_twoHalfspacesFin_le`,
     `Cslib.BitString.publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge`,
     `Cslib.BitString.privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge`: `2 ^ (-Ω(√N))`
     discrepancy, weakly unbounded-error (`PP`), and `Ω(min(√N, log W))` (`Ω(√N)` when
     `log W = Ω(√N)`) bounded-error randomized communication lower bounds for the pattern-matrix
     lift of two halfspaces.

## Scope

This module formalizes the Beigel–Reingold–Spielman / Newman `O(M)` (`O(log W_margin)`) upper
bounds together with Sherstov's *SIAM J. Comput.* 2013 (`FOCS 2009`) results (`Θ(log n)` for
`MAJ_n ∧ MAJ_n`, the one-way disjunctive rational-approximation necessity lemma for disjoint
conjunctions paired with the two-factor `ε₁ + ε₂ ≤ 1` converse, and the explicit
`Θ(min(√N, log W))` two-halfspace threshold-degree bounds, giving tight `Θ(√N)` for this family in
the sufficiently large weight regime `log W = Ω(√N)` where both finite bounds beat the trivial
ceiling `N` starting at `d = 2`, `N = 252`, `W ≥ 2 ^ 41`, together with pattern-matrix
corollaries). The subsequent non-constructive
`Ω(√n) → Ω(n)` upgrade from Sherstov (STOC 2010 / *Combinatorica* 2013) and the explicit `Ω(n)`
hardest-halfspace construction remain open for follow-up work.

Primary journal texts were not consulted for section or theorem numbering, so citations reference
entries only without theorem numbers.

## References

* [R. Beigel, N. Reingold, D. A. Spielman, *PP Is Closed under Intersection*]
  [BeigelReingoldSpielman1995]
* [D. J. Newman, *Rational Approximation to `|x|`*][Newman1964]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [A. A. Sherstov, *The Intersection of Two Halfspaces Has High Threshold Degree*]
  [Sherstov2013Halfspaces]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Cslib.Circuits.Boolean.WeightedThreshold Cslib.Communication Finset Polynomial
open Cslib.ForMathlib.MvPolynomial (one_sub_sum_le_prod_one_sub)
open scoped BigOperators

/-! ### Part 1: Rational approximation and Beigel–Reingold–Spielman / Newman upper bounds -/

/-- A Boolean function `f` on `ι → Bool` admits a *rational approximation of degree at most `d`
and error `< ε`* if there exist real functions `p, q ∈ lowDegree ℝ ι d` with `q > 0` everywhere
such that `|p x / q x - signVal (f x)| < ε` for all `x` [Sherstov2013Halfspaces]. -/
@[expose] def HasRationalApprox {ι : Type*}
    (d : ℕ) (ε : ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ p q : (ι → Bool) → ℝ,
    p ∈ lowDegree ℝ ι d ∧ q ∈ lowDegree ℝ ι d ∧
    (∀ x, 0 < q x) ∧ ∀ x, |p x / q x - signVal (f x)| < ε

/-- Raising the degree or error bound preserves `HasRationalApprox`. -/
theorem HasRationalApprox.mono {ι : Type*}
    {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} {f : (ι → Bool) → Bool}
    (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) (h : HasRationalApprox d₁ ε₁ f) :
    HasRationalApprox d₂ ε₂ f :=
  let ⟨p, q, hp, hq, hq_pos, herr⟩ := h
  ⟨p, q, lowDegree_mono hd hp, lowDegree_mono hd hq, hq_pos, fun x => (herr x).trans_le hε⟩

/-- Clear a positive denominator from `|p / q - v| < ε`. -/
private theorem abs_sub_mul_lt_of_abs_div_sub_lt {p q v ε : ℝ} (hq : 0 < q)
    (h : |p / q - v| < ε) : |p - v * q| < ε * q := by
  rw [show p - v * q = (p / q - v) * q by rw [sub_mul, div_mul_cancel₀ _ hq.ne'],
    abs_mul, abs_of_pos hq]
  exact mul_lt_mul_of_pos_right h hq

/-- Divide out a positive denominator in `|p - v * q| < ε * q`. -/
private theorem abs_div_sub_lt_of_abs_sub_mul_lt {p q v ε : ℝ} (hq : 0 < q)
    (h : |p - v * q| < ε * q) : |p / q - v| < ε := by
  rw [show p / q - v = (p - v * q) / q by rw [sub_div, mul_div_cancel_right₀ _ hq.ne'],
    abs_div, abs_of_pos hq]
  exact (div_lt_iff₀ hq).mpr h

/-- Helper: any real linear combination of indicator bits `(x i).toNat` has degree at most `1`. -/
private theorem linear_toNat_mem_lowDegree {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (fun x : ι → Bool => ∑ i : ι, c i * (x i).toNat) ∈ lowDegree ℝ ι 1 := by
  have heq : (fun x : ι → Bool => ∑ i : ι, c i * (x i).toNat) =
      ∑ i : ι, c i • fun x : ι → Bool => bitVal ℝ (x i) :=
    funext fun x => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp [bitVal]
  exact heq ▸ sum_mem_lowDegree _ fun i _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree i)

/-- Helper: the dyadic sign product `(∏ j ∈ range (M + 1), (2 ^ j + g x)) ^ (2 * s)` has degree at
most `2 * s * (M + 1)` whenever `g ∈ lowDegree ℝ ι 1`. -/
private theorem dyadicProd_mem_lowDegree {ι : Type*} (M s : ℕ) {g : (ι → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ ι 1) :
    (fun x : ι → Bool => (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) ^ (2 * s)) ∈
      lowDegree ℝ ι (2 * s * (M + 1)) :=
  pow_mem_lowDegree (by
    simpa [Finset.prod_fn] using prod_mem_lowDegree (range (M + 1)) (a := 1)
      (f := fun j x => (2 : ℝ) ^ j + g x) fun j _ =>
        Submodule.add_mem _ (const_mem_lowDegree 1 _) hg) (2 * s)

/-- Helper: Newman–Beigel–Reingold–Spielman dyadic sign witnesses `A, B` for an integer-weight
halfspace with odd-shifted margin bounded by `2 ^ M`. -/
private theorem exists_dyadic_ltf_pair {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (θ : ℤ) (M s : ℕ)
    (hM : ∀ x : ι → Bool, |2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M) :
    ∃ A B : (ι → Bool) → ℝ,
      A ∈ lowDegree ℝ ι (2 * s * (M + 1)) ∧
      B ∈ lowDegree ℝ ι (2 * s * (M + 1)) ∧
      (∀ x, 0 ≤ A x) ∧ (∀ x, 0 ≤ B x) ∧
      (∀ x, ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x = true →
        1 ≤ A x ∧ (3 : ℝ) ^ (2 * s) * B x ≤ A x) ∧
      (∀ x, ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x = false →
        1 ≤ B x ∧ (3 : ℝ) ^ (2 * s) * A x ≤ B x) := by
  let g (x : ι → Bool) : ℝ := (2 : ℝ) * (∑ i : ι, (a i : ℝ) * (x i).toNat - (θ : ℝ)) + 1
  let A (x : ι → Bool) : ℝ := (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) ^ (2 * s)
  let B (x : ι → Bool) : ℝ := (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j - g x)) ^ (2 * s)
  have hg : g ∈ lowDegree ℝ ι 1 :=
    Submodule.add_mem _ (Submodule.smul_mem _ (2 : ℝ) (Submodule.sub_mem _
      (linear_toNat_mem_lowDegree fun i => (a i : ℝ)) (const_mem_lowDegree 1 (θ : ℝ))))
      (const_mem_lowDegree 1 1)
  have hg_int (x : ι → Bool) : g x = ((2 * (∑ i : ι, a i * (x i).toNat - θ) + 1 : ℤ) : ℝ) := by
    simp [g]
  have hg_abs_le (x : ι → Bool) : |g x| ≤ (2 : ℝ) ^ M := by
    rw [hg_int x, ← Int.cast_abs]
    exact_mod_cast hM x
  have hpair {z : ℝ} (hge1 : 1 ≤ z) (hleM : z ≤ (2 : ℝ) ^ M) :
      1 ≤ (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + z)) ^ (2 * s) ∧
      (3 : ℝ) ^ (2 * s) * (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j - z)) ^ (2 * s) ≤
        (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + z)) ^ (2 * s) :=
    ⟨one_le_pow₀ (Finset.one_le_prod₀ fun j _ =>
        by linarith [one_le_pow₀ (a := (2 : ℝ)) (by norm_num) (n := j)]),
     by
      simpa only [mul_pow, (even_two_mul s).pow_abs] using pow_le_pow_left₀ (by positivity)
        (Polynomial.three_mul_abs_prod_two_pow_sub_le hge1 hleM) (2 * s)⟩
  refine ⟨A, B, dyadicProd_mem_lowDegree M s hg,
    by simpa only [B, Pi.neg_apply, sub_eq_add_neg] using
      dyadicProd_mem_lowDegree M s (Submodule.neg_mem _ hg),
    fun _ => (even_two_mul s).pow_nonneg _, fun _ => (even_two_mul s).pow_nonneg _,
    fun x hx => hpair (by
      have : (θ : ℝ) ≤ ∑ i : ι, (a i : ℝ) * (x i).toNat := by simpa [ltfEval] using hx
      dsimp only [g]
      linarith) ((le_abs_self _).trans (hg_abs_le x)),
    fun x hx => ?_⟩
  have hlt : ∑ i : ι, a i * (x i).toNat < θ := by
    have : ((∑ i : ι, a i * (x i).toNat : ℤ) : ℝ) < (θ : ℝ) := by simpa [ltfEval] using hx
    exact_mod_cast this
  have hge1 : 1 ≤ -g x := by
    rw [hg_int x]
    cast_linarith [hlt]
  simpa only [A, B, sub_eq_add_neg, neg_neg] using
    hpair hge1 ((le_abs_self _).trans (abs_neg (g x) ▸ hg_abs_le x))

/-- **Newman / Beigel–Reingold–Spielman rational approximation of a halfspace**
[Newman1964], [BeigelReingoldSpielman1995]: any integer-weight halfspace with odd-shifted margin
bounded by `2 ^ M` admits a rational approximation of degree `2 * s * (M + 1)` and uniform error
strictly less than `2 / 3 ^ (2 * s)`. -/
theorem hasRationalApprox_ltfEval {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (θ : ℤ) (M s : ℕ)
    (hM : ∀ x : ι → Bool, |2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M) :
    HasRationalApprox (2 * s * (M + 1)) (2 / (3 : ℝ) ^ (2 * s))
      (ltfEval (fun i => (a i : ℝ)) (θ : ℝ)) := by
  obtain ⟨A, B, hA_deg, hB_deg, hA_nn, hB_nn, htrue, hfalse⟩ :=
    exists_dyadic_ltf_pair a θ M s hM
  have hbound {u v : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v) (h3 : (3 : ℝ) ^ (2 * s) * u ≤ v) :
      |(v - u) / (u + v) - 1| < 2 / (3 : ℝ) ^ (2 * s) := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * s) := by positivity
    refine abs_div_sub_lt_of_abs_sub_mul_lt (by linarith) ?_
    rw [show v - u - 1 * (u + v) = -(2 * u) by ring, abs_neg, abs_of_nonneg (by linarith),
      div_mul_eq_mul_div, lt_div_iff₀ h3pos]
    nlinarith
  refine ⟨B - A, A + B, Submodule.sub_mem _ hB_deg hA_deg, Submodule.add_mem _ hA_deg hB_deg,
    fun x => by
      simp only [Pi.add_apply]
      cases hx : ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x <;>
        [linarith [(hfalse x hx).1, hA_nn x]; linarith [(htrue x hx).1, hB_nn x]],
    fun x => ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply]
  cases hx : ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x
  · simpa only [signVal_false] using hbound (hA_nn x) (hfalse x hx).1 (hfalse x hx).2
  · rw [signVal_true, show (B x - A x) / (A x + B x) - -1 = -((A x - B x) / (B x + A x) - 1) by
      ring, abs_neg]
    exact hbound (hB_nn x) (htrue x hx).1 (htrue x hx).2

/-- **Conjunction of two rational-approximable Boolean functions is a PTF**
[BeigelReingoldSpielman1995], [Sherstov2013Halfspaces]: if `f` and `g` admit rational
approximations of degrees `d₁` and `d₂` on the same cube `ι → Bool` with errors `ε₁ + ε₂ ≤ 1`,
then `f && g` is a PTF of degree at most `d₁ + d₂` (via the clearing polynomial
`p₁ * q₂ + p₂ * q₁ + q₁ * q₂`). -/
theorem isPTF_and_of_hasRationalApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ + ε₂ ≤ 1) {f g : (ι → Bool) → Bool}
    (hf : HasRationalApprox d₁ ε₁ f) (hg : HasRationalApprox d₂ ε₂ g) :
    IsPTF (d₁ + d₂) (fun x => f x && g x) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁_pos, herr₁⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, hq₂_pos, herr₂⟩ := hg
  refine isPTF_iff.mpr ⟨p₁ * q₂ + p₂ * q₁ + q₁ * q₂,
    mem_lowDegree_iff_fourierCoeff_eq_zero.mp <| Submodule.add_mem _ (Submodule.add_mem _
      (mul_mem_lowDegree hp₁ hq₂) (add_comm d₂ d₁ ▸ mul_mem_lowDegree hp₂ hq₁))
      (mul_mem_lowDegree hq₁ hq₂), fun x => ?_⟩
  have h1 := abs_lt.mp (herr₁ x)
  have h2 := abs_lt.mp (herr₂ x)
  have hQ : (p₁ * q₂ + p₂ * q₁ + q₁ * q₂) x = (p₁ x / q₁ x + p₂ x / q₂ x + 1) * (q₁ x * q₂ x) := by
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp [(hq₁_pos x).ne', (hq₂_pos x).ne']
  rw [hQ]
  cases hf' : f x <;> cases hg' : g x <;>
    simp only [hf', hg', Bool.false_and, Bool.and_false, Bool.true_and, signVal_false, signVal_true,
      one_mul, neg_one_mul] at h1 h2 ⊢ <;>
    nlinarith [mul_pos (hq₁_pos x) (hq₂_pos x)]

/-- **Beigel–Reingold–Spielman `O(M)` (`O(log W_margin)`) PTF upper bound for two halfspaces**
[BeigelReingoldSpielman1995], [Newman1964]: the intersection of any two integer-weight halfspaces
whose odd-shifted margins are bounded by `W_margin = 2 ^ M` (parameterized by the margin exponent
`M`, distinct from the per-coordinate weight ceiling `W` in
`exists_two_ltfEval_threshold_degree_bounds`) is a PTF of degree at most `4 * (M + 1)`. -/
theorem isPTF_and_ltfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ : ι → ℤ) (θ₁ θ₂ : ℤ) (M : ℕ)
    (hM₁ : ∀ x : ι → Bool, |2 * (∑ i : ι, a₁ i * (x i).toNat - θ₁) + 1| ≤ 2 ^ M)
    (hM₂ : ∀ x : ι → Bool, |2 * (∑ i : ι, a₂ i * (x i).toNat - θ₂) + 1| ≤ 2 ^ M) :
    IsPTF (4 * (M + 1))
      (fun x => ltfEval (fun i => (a₁ i : ℝ)) (θ₁ : ℝ) x &&
                ltfEval (fun i => (a₂ i : ℝ)) (θ₂ : ℝ) x) :=
  (isPTF_and_of_hasRationalApprox (by norm_num) (hasRationalApprox_ltfEval a₁ θ₁ M 1 hM₁)
    (hasRationalApprox_ltfEval a₂ θ₂ M 1 hM₂)).mono (by omega)

/-- Helper: BRS upper bound specialized to two disjoint copies of an integer-weight halfspace. -/
private theorem isPTF_and_disjoint_ltfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (θ : ℤ) (M : ℕ)
    (hM : ∀ x : ι → Bool, |2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M) :
    IsPTF (4 * (M + 1)) (fun z : ι ⊕ ι → Bool =>
      ltfEval (fun i => (a i : ℝ)) (θ : ℝ) (z ∘ Sum.inl) &&
      ltfEval (fun i => (a i : ℝ)) (θ : ℝ) (z ∘ Sum.inr)) := by
  let a₁ : ι ⊕ ι → ℤ := Sum.elim a (fun _ => 0)
  let a₂ : ι ⊕ ι → ℤ := Sum.elim (fun _ => 0) a
  have hfun : (fun z : ι ⊕ ι → Bool =>
      ltfEval (fun i => (a i : ℝ)) (θ : ℝ) (z ∘ Sum.inl) &&
      ltfEval (fun i => (a i : ℝ)) (θ : ℝ) (z ∘ Sum.inr)) =
      fun z => ltfEval (fun i => (a₁ i : ℝ)) (θ : ℝ) z &&
               ltfEval (fun i => (a₂ i : ℝ)) (θ : ℝ) z :=
    funext fun z => by simp [ltfEval, a₁, a₂, Fintype.sum_sum_type]
  rw [hfun]
  exact isPTF_and_ltfEval a₁ a₂ θ θ M
    (fun z => by simpa [a₁, Fintype.sum_sum_type] using hM (z ∘ Sum.inl))
    (fun z => by simpa [a₂, Fintype.sum_sum_type] using hM (z ∘ Sum.inr))

/-- **Beigel–Reingold–Spielman `O(k · log k · log W_margin)` PTF upper bound for `k` halfspaces**
[BeigelReingoldSpielman1995]: the intersection of `k` integer-weight halfspaces with odd-shifted
margin bound `W_margin = 2 ^ M` is a PTF of degree at most `2 * k * s * (M + 1)` whenever
`3 * k ≤ 3 ^ (2 * s)`. -/
theorem isPTF_all_ltfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (a : Fin k → ι → ℤ) (θ : Fin k → ℤ) (M s : ℕ)
    (hs : 3 * k ≤ 3 ^ (2 * s))
    (hM : ∀ r : Fin k, ∀ x : ι → Bool,
      |2 * (∑ i : ι, a r i * (x i).toNat - θ r) + 1| ≤ 2 ^ M) :
    IsPTF (2 * k * s * (M + 1))
      (fun x => decide (∀ r : Fin k, ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x = true)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isPTF_iff.mpr ⟨-1, mem_lowDegree_iff_fourierCoeff_eq_zero.mp
      (by simpa using Submodule.neg_mem _ (one_mem_lowDegree (R := ℝ) (ι := ι) 0)),
      fun _ => by simp [signVal_true]⟩
  choose A B hA_deg hB_deg hA_nn hB_nn htrue hfalse using
    fun r : Fin k => exists_dyadic_ltf_pair (a r) (θ r) M s (hM r)
  have hprod_deg {f : Fin k → (ι → Bool) → ℝ} (hf : ∀ r, f r ∈ lowDegree ℝ ι (2 * s * (M + 1))) :
      (∏ r : Fin k, f r) ∈ lowDegree ℝ ι (2 * k * s * (M + 1)) := by
    simpa [show k * (2 * s * (M + 1)) = 2 * k * s * (M + 1) by ring] using
      prod_mem_lowDegree (univ : Finset (Fin k)) fun r _ => hf r
  have h3k : (3 : ℝ) * (k : ℝ) ≤ (3 : ℝ) ^ (2 * s) := by exact_mod_cast hs
  refine isPTF_iff.mpr ⟨(1 / 2 : ℝ) • (∏ r : Fin k, (A r + B r)) - ∏ r : Fin k, A r,
    mem_lowDegree_iff_fourierCoeff_eq_zero.mp <| Submodule.sub_mem _ (Submodule.smul_mem _ _
      (hprod_deg fun r => Submodule.add_mem _ (hA_deg r) (hB_deg r))) (hprod_deg hA_deg),
    fun x => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, Pi.add_apply]
  by_cases hall : ∀ r : Fin k, ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x = true
  · rw [decide_eq_true hall, signVal_true, neg_one_mul, neg_sub]
    have hprod_le : ∏ r : Fin k, (A r x + B r x) ≤
        (1 + 1 / (3 * (k : ℝ))) ^ k * ∏ r : Fin k, A r x := by
      simpa [Finset.prod_mul_distrib, Finset.prod_const] using Finset.prod_le_prod₀ (s := univ)
        (f := fun r => A r x + B r x) (g := fun r => (1 + 1 / (3 * (k : ℝ))) * A r x)
        (fun r _ => add_nonneg (hA_nn r x) (hB_nn r x)) fun r _ => by
          have := (mul_le_mul_of_nonneg_right h3k (hB_nn r x)).trans (htrue r x (hall r)).2
          field_simp
          linarith
    have hexp1 : (1 + 1 / (3 * (k : ℝ))) ^ k ≤ Real.exp (1 / 3) :=
      (pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (1 / (3 * (k : ℝ)))) k).trans_eq <| by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
    have hlt2 : Real.exp (1 / 3) < 2 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) <| by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [hexp1.trans_lt hlt2,
      Finset.prod_pos (s := univ) fun r _ => zero_lt_one.trans_le (htrue r x (hall r)).1]
  · rw [decide_eq_false hall, signVal_false, one_mul, sub_pos]
    push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    obtain ⟨hB1, h3A⟩ := hfalse r₀ x (Bool.eq_false_iff.mpr hr₀)
    have h2A_lt : 2 * A r₀ x < A r₀ x + B r₀ x := by
      cast_nlinarith [(mul_le_mul_of_nonneg_right h3k (hA_nn r₀ x)).trans h3A, hA_nn r₀ x]
    have hrest : ∏ r ∈ univ.erase r₀, A r x ≤ ∏ r ∈ univ.erase r₀, (A r x + B r x) :=
      Finset.prod_le_prod₀ (fun r _ => hA_nn r x) fun r _ => le_add_of_nonneg_right (hB_nn r x)
    have hrest_pos : 0 < ∏ r ∈ univ.erase r₀, (A r x + B r x) :=
      Finset.prod_pos fun r _ => by
        cases hrx : ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x <;>
          [linarith [(hfalse r x hrx).1, hA_nn r x]; linarith [(htrue r x hrx).1, hB_nn r x]]
    rw [← Finset.mul_prod_erase univ (fun r => A r x) (mem_univ r₀),
      ← Finset.mul_prod_erase univ (fun r => A r x + B r x) (mem_univ r₀)]
    linarith [mul_le_mul_of_nonneg_left hrest (by linarith [hA_nn r₀ x] : 0 ≤ 2 * A r₀ x),
      mul_lt_mul_of_pos_right h2A_lt hrest_pos]

/-! ### Part 2: Sherstov's one-way rational-approximation necessity lemma for `f(x) && g(y)` -/

/-- Farkas / Hahn–Banach dual for `¬ HasRationalApprox d (4 / 5) f`: produces nonnegative weights
`a, b` (not both zero) such that `s_f · (a - b)` and `9 b - a` are both orthogonal to
`lowDegree ℝ ι d`. -/
private theorem exists_dual_of_not_hasRationalApprox_four_fifths
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {f : (ι → Bool) → Bool}
    (hnot : ¬ HasRationalApprox d (4 / 5) f) :
    ∃ a b : (ι → Bool) → ℝ,
      (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ (0 < ∑ x, (a x + b x)) ∧
      (∀ p ∈ lowDegree ℝ ι d,
        ∑ x, (if f x then (1 : ℝ) else -1) * (a x - b x) * p x = 0) ∧
      (∀ q ∈ lowDegree ℝ ι d, ∑ x, (9 * b x - a x) * q x = 0) := by
  classical
  let E := Bool × (ι → Bool) → ℝ
  let sf : (ι → Bool) → ℝ := fun x => if f x then 1 else -1
  let T : (lowDegree ℝ ι d × lowDegree ℝ ι d) →ₗ[ℝ] E :=
    { toFun := fun pq cx =>
        if cx.1 then sf cx.2 * pq.1.val cx.2 - (1 / 5 : ℝ) * pq.2.val cx.2
        else -sf cx.2 * pq.1.val cx.2 + (9 / 5 : ℝ) * pq.2.val cx.2
      map_add' := fun _ _ => funext fun ⟨c, _⟩ => by cases c <;> simp [E] <;> ring
      map_smul' := fun _ _ => funext fun ⟨c, _⟩ => by cases c <;> simp [E] <;> ring }
  let U : Set E := Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)
  have hdisj : Disjoint (LinearMap.range T : Set E) U := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩ hz
    have h12 (x) : 0 < sf x * p x - (1 / 5 : ℝ) * q x ∧ 0 < -sf x * p x + (9 / 5 : ℝ) * q x :=
      ⟨hz (true, x) (Set.mem_univ _), hz (false, x) (Set.mem_univ _)⟩
    have hq_pos (x) : 0 < q x := by linarith [(h12 x).1, (h12 x).2]
    refine hnot ⟨-p, q, Submodule.neg_mem _ hp, hq, hq_pos, fun x =>
      abs_div_sub_lt_of_abs_sub_mul_lt (hq_pos x) ?_⟩
    obtain ⟨h1, h2⟩ := h12 x
    cases hx : f x <;>
      simp only [sf, hx, ↓reduceIte, Bool.false_eq_true, signVal_true, signVal_false,
        Pi.neg_apply, abs_lt] at h1 h2 ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  obtain ⟨L, c, hU_lt, hW_ge⟩ := geometric_hahn_banach_open
    (convex_pi fun _ _ => convex_Ioi (0 : ℝ))
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi) (LinearMap.range T).convex hdisj.symm
  have hc_nonpos : c ≤ 0 := by simpa using hW_ge 0 (LinearMap.range T).zero_mem
  have hL_W {v : E} (hv : v ∈ LinearMap.range T) : L v = 0 := by_contra fun hne => by
    have hge := hW_ge (((c - 1) / L v) • v) ((LinearMap.range T).smul_mem _ hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hge
    linarith
  let w : Bool × (ι → Bool) → ℝ := fun p => -L (Pi.single p 1)
  have hones_pos : 0 < -L (fun _ => 1) := by linarith [hU_lt (fun _ => 1) fun _ _ => one_pos]
  have hnonneg (p : Bool × (ι → Bool)) : 0 ≤ w p := by_contra fun hlt => by
    have hp_pos : 0 < L (Pi.single p 1) := by linarith
    have hlt' := hU_lt ((-L (fun _ => 1) / L (Pi.single p 1)) • (Pi.single p (1 : ℝ) : E) +
        fun _ => 1) fun q _ =>
      add_pos_of_nonneg_of_pos (mul_nonneg (div_pos hones_pos hp_pos).le <| by
        rw [Pi.single_apply]
        split_ifs <;> norm_num) one_pos
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp_pos.ne'] at hlt'
    linarith
  have hL_split (z : E) :
      -L z = ∑ x, (w (true, x) * z (true, x) + w (false, x) * z (false, x)) := by
    conv_lhs => rw [show z = ∑ p, z p • Pi.single p (1 : ℝ) from
      funext fun q => by simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [w, map_smul, smul_eq_mul, mul_neg, mul_comm]
  have hT_orth {p q : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) (hq : q ∈ lowDegree ℝ ι d) :
      ∑ x, (w (true, x) * (sf x * p x - (1 / 5 : ℝ) * q x) +
        w (false, x) * (-sf x * p x + (9 / 5 : ℝ) * q x)) = 0 := by
    have h0 : -L (T (⟨p, hp⟩, ⟨q, hq⟩)) = 0 := by rw [hL_W ⟨_, rfl⟩, neg_zero]
    simpa only [hL_split, T, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Bool.false_eq_true]
      using h0
  refine ⟨fun x => w (true, x), fun x => w (false, x), fun x => hnonneg (true, x),
    fun x => hnonneg (false, x), by simpa only [mul_one, hL_split] using hones_pos,
    fun p hp => by
      rw [← hT_orth hp (Submodule.zero_mem _)]
      exact Finset.sum_congr rfl fun x _ => by
        dsimp only [sf, Pi.zero_apply]
        ring,
    fun q hq => by
      rw [← mul_zero (5 : ℝ), ← hT_orth (Submodule.zero_mem _) hq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        dsimp only [Pi.zero_apply]
        ring⟩

/-- Helper for `hasRationalApprox_or_of_isPTF_and`: orthogonality of the two dual functions to `1`
forces positive `a`-mass on `{h = true}`. -/
private theorem exists_true_pos_of_dual_orth {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} {h : (α → Bool) → Bool} {u v : (α → Bool) → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hpos : 0 < ∑ x, (u x + v x))
    (h1 : ∀ p ∈ lowDegree ℝ α d, ∑ x, (if h x then (1 : ℝ) else -1) * (u x - v x) * p x = 0)
    (h2 : ∀ q ∈ lowDegree ℝ α d, ∑ x, (9 * v x - u x) * q x = 0) :
    ∃ x₀ : α → Bool, h x₀ = true ∧ 0 < u x₀ := by
  have h1' := h1 1 (one_mem_lowDegree d)
  have h2' := h2 1 (one_mem_lowDegree d)
  simp only [Pi.one_apply, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1' h2'
  have hsum : ∑ x, ((if h x then (1 : ℝ) else -1) + 1) * (u x - v x) =
      2 * ∑ x ∈ univ.filter (fun x => h x = true), (u x - v x) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by cases h x <;> norm_num
  simp only [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_add_distrib] at hpos
  have hAT_pos : 0 < ∑ x ∈ univ.filter (fun x => h x = true), u x := by
    linarith [Finset.sum_nonneg (s := univ.filter (fun x => h x = true)) fun x _ => hv x]
  obtain ⟨x₀, hx₀, hu₀⟩ :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hAT_pos)
  exact ⟨x₀, (mem_filter.mp hx₀).2, hu₀⟩

/-- Four-quadrant bilinear dual contradiction for Sherstov's rational-approximation lemma:
no matrix `P` strictly positive exactly on `{f = true} × {g = true}` can have every row and column
orthogonal to both pairs of `(4 / 5)`-rational-approximation duals for `f` and `g`. -/
private theorem false_of_fourQuadrant_dual {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool} {P : (ι → Bool) → (κ → Bool) → ℝ}
    {a b : (ι → Bool) → ℝ} {a' b' : (κ → Bool) → ℝ}
    (hP_pos : ∀ x y, (f x = true ∧ g y = true → 0 < P x y) ∧
      (¬ (f x = true ∧ g y = true) → P x y < 0))
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha'_nn : ∀ y, 0 ≤ a' y) (hb'_nn : ∀ y, 0 ≤ b' y)
    (hcol₁ : ∀ x, ∑ y, (if g y then (1 : ℝ) else -1) * (a' y - b' y) * P x y = 0)
    (hcol₂ : ∀ x, ∑ y, (9 * b' y - a' y) * P x y = 0)
    (hrow₁ : ∀ y, ∑ x, (if f x then (1 : ℝ) else -1) * (a x - b x) * P x y = 0)
    (hrow₂ : ∀ y, ∑ x, (9 * b x - a x) * P x y = 0)
    (hx₀ : ∃ x₀, f x₀ = true ∧ 0 < a x₀) (hy₀ : ∃ y₀, g y₀ = true ∧ 0 < a' y₀) :
    False := by
  let φ₁ (x) : ℝ := (if f x then 1 else -1) * (a x - b x)
  let φ₂ (x) : ℝ := 9 * b x - a x
  let ψ₁ (y) : ℝ := (if g y then 1 else -1) * (a' y - b' y)
  let ψ₂ (y) : ℝ := 9 * b' y - a' y
  let u₁ (x) : ℝ := if f x then 2 * a x + 4 * b x else a x - 5 * b x
  let u₂ (x) : ℝ := if f x then 2 * b x else -a x - 3 * b x
  let v₁ (y) : ℝ := if g y then 2 * a' y + 4 * b' y else a' y - 5 * b' y
  let v₂ (y) : ℝ := if g y then 2 * b' y else -a' y - 3 * b' y
  let Ψ (x) (y) : ℝ := u₁ x * ψ₁ y + u₂ x * ψ₂ y + φ₁ x * v₁ y + φ₂ x * v₂ y
  have hcol {u : (ι → Bool) → ℝ} {ψ : (κ → Bool) → ℝ} (hc : ∀ x, ∑ y, ψ y * P x y = 0) :
      ∑ x, ∑ y, u x * ψ y * P x y = 0 :=
    Finset.sum_eq_zero fun x _ => by
      simpa only [Finset.mul_sum, mul_assoc, mul_zero] using congrArg (u x * ·) (hc x)
  have hrow {φ : (ι → Bool) → ℝ} {v : (κ → Bool) → ℝ} (hr : ∀ y, ∑ x, φ x * P x y = 0) :
      ∑ x, ∑ y, φ x * v y * P x y = 0 :=
    Finset.sum_comm.trans <| Finset.sum_eq_zero fun y _ => by
      simpa only [Finset.mul_sum, mul_left_comm, mul_assoc, mul_zero] using
        congrArg (v y * ·) (hr y)
  have hsum_zero : ∑ x, ∑ y, Ψ x y * P x y = 0 := by
    simp only [Ψ, add_mul, Finset.sum_add_distrib]
    rw [hcol hcol₁, hcol hcol₂, hrow hrow₁, hrow hrow₂, add_zero, add_zero, add_zero]
  have hterm_nn (x) (y) : 0 ≤ Ψ x y * P x y := by
    obtain ⟨hP_T, hP_F⟩ := hP_pos x y
    cases hfx : f x <;> cases hgy : g y <;>
      simp only [Ψ, u₁, u₂, v₁, v₂, φ₁, φ₂, ψ₁, ψ₂, hfx, hgy, ↓reduceIte, Bool.false_eq_true]
    · nlinarith [hP_F (by simp [hfx]), mul_nonneg (hb_nn x) (hb'_nn y)]
    · nlinarith [hP_F (by simp [hfx]), mul_nonneg (ha_nn x) (hb'_nn y)]
    · nlinarith [hP_F (by simp [hgy]), mul_nonneg (hb_nn x) (ha'_nn y)]
    · nlinarith [hP_T ⟨hfx, hgy⟩, mul_nonneg (ha_nn x) (ha'_nn y), mul_nonneg (hb_nn x) (hb'_nn y)]
  obtain ⟨x₀, hx₀_true, ha₀_pos⟩ := hx₀
  obtain ⟨y₀, hy₀_true, ha'₀_pos⟩ := hy₀
  have hstrict : 0 < Ψ x₀ y₀ * P x₀ y₀ := by
    simp only [Ψ, u₁, u₂, v₁, v₂, φ₁, φ₂, ψ₁, ψ₂, hx₀_true, hy₀_true, ↓reduceIte]
    nlinarith [(hP_pos x₀ y₀).1 ⟨hx₀_true, hy₀_true⟩, mul_pos ha₀_pos ha'₀_pos,
      mul_nonneg (hb_nn x₀) (hb'_nn y₀)]
  exact hsum_zero.not_gt <|
    Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hterm_nn x y)
      ⟨x₀, mem_univ x₀, Finset.sum_pos' (fun y _ => hterm_nn x₀ y) ⟨y₀, mem_univ y₀, hstrict⟩⟩

/-- **One-way rational-approximation necessity lemma for disjoint conjunctions**
[Sherstov2013Halfspaces]: if the disjoint-variable conjunction
`f (z ∘ Sum.inl) && g (z ∘ Sum.inr)` is a PTF of degree at most `d`, then either `f` or `g`
admits a degree-`d` rational approximation with error `< 4 / 5`. (This is a one-way lemma with a
disjunction; the converse `isPTF_and_of_hasRationalApprox` requires rational approximations of
both `f` and `g` with `ε₁ + ε₂ ≤ 1`.) -/
theorem hasRationalApprox_or_of_isPTF_and {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool}
    (hptf : IsPTF d (fun z : ι ⊕ κ → Bool => f (z ∘ Sum.inl) && g (z ∘ Sum.inr))) :
    HasRationalApprox d (4 / 5) f ∨ HasRationalApprox d (4 / 5) g := by
  by_contra hboth
  push Not at hboth
  obtain ⟨a, b, ha_nn, hb_nn, hab_pos, hφ₁_orth, hφ₂_orth⟩ :=
    exists_dual_of_not_hasRationalApprox_four_fifths hboth.1
  obtain ⟨a', b', ha'_nn, hb'_nn, hab'_pos, hψ₁_orth, hψ₂_orth⟩ :=
    exists_dual_of_not_hasRationalApprox_four_fifths hboth.2
  obtain ⟨p, hp_deg_fc, hp_sign⟩ := isPTF_iff.mp hptf
  have hp_deg : p ∈ lowDegree ℝ (ι ⊕ κ) d := mem_lowDegree_iff_fourierCoeff_eq_zero.mpr hp_deg_fc
  let P : (ι → Bool) → (κ → Bool) → ℝ := fun x y => -p (Sum.elim x y)
  have hP_pos (x : ι → Bool) (y : κ → Bool) :
      (f x = true ∧ g y = true → 0 < P x y) ∧ (¬ (f x = true ∧ g y = true) → P x y < 0) := by
    have hs := hp_sign (Sum.elim x y)
    cases hfx : f x <;> cases hgy : g y <;>
      simp only [P, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hfx, hgy, Bool.false_and,
        Bool.and_false, Bool.true_and, signVal_false, signVal_true, one_mul, neg_one_mul,
        Bool.false_eq_true, and_self, and_false, not_false_eq_true, not_true_eq_false,
        false_implies, true_implies, true_and, and_true] at hs ⊢ <;>
      linarith
  have hP_row (y : κ → Bool) : (fun x => P x y) ∈ lowDegree ℝ ι d :=
    Submodule.neg_mem _ (comp_mem_lowDegree (Sum.rec (fun i => bitVal_mem_lowDegree i)
      (fun j => const_mem_lowDegree 1 (bitVal ℝ (y j)))) hp_deg)
  have hP_col (x : ι → Bool) : (fun y => P x y) ∈ lowDegree ℝ κ d :=
    Submodule.neg_mem _ (comp_mem_lowDegree
      (Sum.rec (fun i => const_mem_lowDegree 1 (bitVal ℝ (x i))) bitVal_mem_lowDegree) hp_deg)
  exact false_of_fourQuadrant_dual hP_pos ha_nn hb_nn ha'_nn hb'_nn
    (fun x => hψ₁_orth _ (hP_col x)) (fun x => hψ₂_orth _ (hP_col x))
    (fun y => hφ₁_orth _ (hP_row y)) (fun y => hφ₂_orth _ (hP_row y))
    (exists_true_pos_of_dual_orth hb_nn hab_pos hφ₁_orth hφ₂_orth)
    (exists_true_pos_of_dual_orth hb'_nn hab'_pos hψ₁_orth hψ₂_orth)

/-! ### Part 3: Newman's univariate rational lower bound and `MAJ_n ∧ MAJ_n = Θ(log n)` -/

/-- Single complex-root ratio lower bound: for `t > 0`, `a = r.re > 0`, and `x > 0` with
`min (t / a) (a / t) ≤ x` and `2 * x ≤ 1`, we have `(1 - 2 * x) * ‖(t : ℂ) + r‖ ≤ ‖(t : ℂ) - r‖`. -/
private theorem one_sub_two_mul_le_norm_sub_div_add {t x : ℝ} {r : ℂ}
    (ht : 0 < t) (ha : 0 < r.re) (hx0 : 0 ≤ x) (hx : 2 * x ≤ 1)
    (hmin : t ≤ x * r.re ∨ r.re ≤ x * t) :
    (1 - 2 * x) * ‖(t : ℂ) + r‖ ≤ ‖(t : ℂ) - r‖ := by
  refine (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.sub_re, Complex.sub_im, zero_sub]
  have him := mul_le_of_le_one_left (mul_self_nonneg r.im) (show (1 - 2 * x) ^ 2 ≤ 1 by nlinarith)
  rcases hmin with hle | hle
  · nlinarith [mul_nonneg (show 0 ≤ (r.re - t) - (1 - 2 * x) * (t + r.re) by nlinarith)
      (show 0 ≤ (r.re - t) + (1 - 2 * x) * (t + r.re) by nlinarith)]
  · nlinarith [mul_nonneg (show 0 ≤ (t - r.re) - (1 - 2 * x) * (t + r.re) by nlinarith)
      (show 0 ≤ (t - r.re) + (1 - 2 * x) * (t + r.re) by nlinarith)]

/-- For a single complex root `r` and geometric grid `t i = (R ^ 2) ^ i` (`17 ≤ R`), excluding at
most one index gives `(3 / 4) * ∏ i ∈ S, ‖t i + r‖ ≤ ∏ i ∈ S, ‖t i - r‖`. -/
private theorem exists_bad_idx_three_fourths_prod_le {k : ℕ} {R : ℝ} (hR : 17 ≤ R) (r : ℂ) :
    ∃ bad : Finset (Fin k), #bad ≤ 1 ∧
      ∀ S : Finset (Fin k), Disjoint S bad →
        (3 / 4 : ℝ) * ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖ ≤
          ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r‖ := by
  set B : ℝ := R ^ 2
  have hR_pos : 0 < R := by linarith
  have hB_pos : 0 < B := by positivity
  have hBm1 : 0 < B - 1 := by nlinarith
  by_cases hre : r.re ≤ 0
  · refine ⟨∅, by simp, fun S _ => le_trans
      (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
            Complex.ofReal_im, zero_add, Complex.sub_re, Complex.sub_im, zero_sub]
          nlinarith [pow_pos hB_pos (i : ℕ)])⟩
  · push Not at hre
    let bad : Finset (Fin k) := univ.filter fun i : Fin k =>
      r.re / R ≤ B ^ (i : ℕ) ∧ B ^ (i : ℕ) < R * r.re
    refine ⟨bad, Finset.card_le_one.mpr fun a ha b hb => ?_, fun S hdisj => ?_⟩
    · have hstep {u v : Fin k} (hu : u ∈ bad) (hv : v ∈ bad) (hlt : u < v) : False := by
        have hpow : B * B ^ (u : ℕ) ≤ B ^ (v : ℕ) :=
          pow_succ' B (u : ℕ) ▸ pow_le_pow_right₀ (by linarith) hlt
        nlinarith [mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.1 hB_pos.le,
          (mem_filter.mp hv).2.2, mul_div_cancel₀ r.re hR_pos.ne']
      exact by_contra fun hne => (lt_or_gt_of_ne hne).elim (hstep ha hb) (hstep hb ha)
    · let x : Fin k → ℝ := fun i => min (B ^ (i : ℕ) / r.re) (r.re / B ^ (i : ℕ))
      have hx_nn (i : Fin k) : 0 ≤ x i := le_min (by positivity) (by positivity)
      have hsub_sum {T : Finset (Fin k)} {I : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
          (hTI : ∀ i ∈ T, (i : ℕ) ∈ I) : ∑ i ∈ T, f i ≤ ∑ j ∈ I, f j := by
        rw [← Finset.sum_image (f := f) (g := Fin.val) fun _ _ _ _ h => Fin.ext h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hTI)
          fun j _ _ => hf j
      have hsum_y : ∑ i ∈ S, (2 * x i) ≤ 1 / 4 := by
        rw [← Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not S (fun i : Fin k => B ^ (i : ℕ) < r.re / R) x]
        set S₁ := S.filter (fun i : Fin k => B ^ (i : ℕ) < r.re / R)
        set S₂ := S.filter (fun i : Fin k => ¬ B ^ (i : ℕ) < r.re / R)
        have hS₁ : ∑ i ∈ S₁, x i ≤ (1 / R) * (B / (B - 1)) := by
          rcases S₁.eq_empty_or_nonempty with h | hne
          · simpa [h] using (by positivity : (0 : ℝ) ≤ (1 / R) * (B / (B - 1)))
          · set m := S₁.max' hne
            have hm : B ^ (m : ℕ) * R ≤ r.re := by
              linarith [(lt_div_iff₀ hR_pos).mp (mem_filter.mp (S₁.max'_mem hne)).2]
            refine (((Finset.sum_le_sum fun _ _ => min_le_left _ _).trans_eq
              (Finset.sum_div ..).symm).trans (div_le_div_of_nonneg_right
                (hsub_sum (I := range ((m : ℕ) + 1)) (fun _ => by positivity) fun i hi =>
                  mem_range.mpr (Nat.lt_succ_of_le (S₁.le_max' i hi))) hre.le)).trans ?_
            rw [geom_sum_eq (by linarith : B ≠ 1), pow_succ]
            field_simp
            nlinarith
        have hS₂ : ∑ i ∈ S₂, x i ≤ (1 / R) * (B / (B - 1)) := by
          rcases S₂.eq_empty_or_nonempty with h | hne
          · simpa [h] using (by positivity : (0 : ℝ) ≤ (1 / R) * (B / (B - 1)))
          · set m := S₂.min' hne
            have hm : R * r.re ≤ B ^ (m : ℕ) := by_contra fun hlt =>
              Finset.disjoint_left.mp hdisj (mem_filter.mp (S₂.min'_mem hne)).1
                (mem_filter.mpr ⟨mem_univ m, not_lt.mp (mem_filter.mp (S₂.min'_mem hne)).2,
                  not_le.mp hlt⟩)
            have h1 : ∑ i ∈ S₂, x i ≤ r.re * ∑ j ∈ Finset.Ico (m : ℕ) k, (1 / B) ^ j :=
              ((Finset.sum_le_sum fun _ _ => (min_le_right _ _).trans_eq
                  (by rw [one_div_pow, mul_one_div])).trans_eq (Finset.mul_sum ..).symm).trans
                (mul_le_mul_of_nonneg_left (hsub_sum (fun _ => by positivity) fun i hi =>
                  Finset.mem_Ico.mpr ⟨S₂.min'_le i hi, i.isLt⟩) hre.le)
            refine (h1.trans (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity)
              ((div_lt_one hB_pos).mpr (by linarith))) hre.le)).trans ?_
            rw [one_div_pow]
            field_simp
            nlinarith
        have hRB_le : (1 / R) * (B / (B - 1)) ≤ 1 / 16 := by
          field_simp
          nlinarith
        linarith
      have hy_le (i : Fin k) (hi : i ∈ S) : 2 * x i ≤ 1 :=
        ((Finset.single_le_sum (fun j _ => mul_nonneg (by norm_num) (hx_nn j)) hi).trans
          hsum_y).trans (by norm_num)
      have hber := one_sub_sum_le_prod_one_sub (R := ℝ) S (fun i => 2 * x i)
        (fun i _ => by linarith [hx_nn i]) hy_le
      refine (mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ ∏ i ∈ S, (1 - 2 * x i) by linarith)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun i hi => mul_nonneg (by linarith [hy_le i hi]) (norm_nonneg _)) fun i hi =>
          one_sub_two_mul_le_norm_sub_div_add (pow_pos hB_pos _) hre (hx_nn i) (hy_le i hi) <|
            (min_choice (B ^ (i : ℕ) / r.re) (r.re / B ^ (i : ℕ))).imp
              (fun h => by rw [show x i = _ from h, div_mul_cancel₀ _ hre.ne'])
              (fun h => by rw [show x i = _ from h, div_mul_cancel₀ _ (pow_ne_zero _ hB_pos.ne')])

/-- **Root-exclusion geometric product lower bound for a real polynomial**: for any `F : ℝ[X]` and
`17 ≤ R`, there exists `S : Finset (Fin k)` of size at least `k - F.natDegree` on which
`(3 / 4) ^ F.natDegree * ∏ i ∈ S, |F.eval (-(R ^ 2) ^ i)| ≤ ∏ i ∈ S, |F.eval ((R ^ 2) ^ i)|`. -/
private theorem exists_subset_three_fourths_pow_mul_prod_eval_le {k : ℕ} {R : ℝ} (hR : 17 ≤ R)
    {F : ℝ[X]} :
    ∃ S : Finset (Fin k), k - F.natDegree ≤ #S ∧
      (3 / 4 : ℝ) ^ F.natDegree * ∏ i ∈ S, |F.eval (-((R ^ 2) ^ (i : ℕ)))| ≤
        ∏ i ∈ S, |F.eval ((R ^ 2) ^ (i : ℕ))| := by
  let FC : ℂ[X] := F.map (algebraMap ℝ ℂ)
  have hsplits : FC.Splits := IsAlgClosed.splits FC
  have hcard_roots : FC.roots.card = F.natDegree := by
    rw [← hsplits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hnorm_mprod (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
    induction m using Multiset.induction_on <;> simp [*]
  have hcomm (S : Finset (Fin k)) (m : Multiset ℂ) (f : Fin k → ℂ → ℝ) :
      ∏ i ∈ S, (m.map fun r => f i r).prod = (m.map fun r => ∏ i ∈ S, f i r).prod := by
    induction m using Multiset.induction_on <;> simp [Finset.prod_mul_distrib, *]
  have hfactor_norm (u : ℝ) :
      |F.eval u| = ‖FC.leadingCoeff‖ * (FC.roots.map fun r : ℂ => ‖(u : ℂ) - r‖).prod := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.coe_algebraMap, ← Polynomial.eval₂_hom,
      ← Polynomial.eval_map]
    simpa [FC, hnorm_mprod, Multiset.map_map] using
      congrArg norm (hsplits.eval_eq_prod_roots (u : ℂ))
  choose bad hbad_card hbad_bound using fun r : ℂ =>
    exists_bad_idx_three_fourths_prod_le (k := k) hR r
  let badAll : Finset (Fin k) := FC.roots.toFinset.biUnion bad
  have hbadAll_card : #badAll ≤ F.natDegree :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun r _ => hbad_card r).trans <| by
      simpa [hcard_roots] using Multiset.toFinset_card_le FC.roots
  let S : Finset (Fin k) := univ \ badAll
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (subset_univ badAll), card_univ, Fintype.card_fin]
    omega
  have hnorm_neg (t : ℝ) (r : ℂ) : ‖((-t : ℝ) : ℂ) - r‖ = ‖(t : ℂ) + r‖ := by
    rw [Complex.ofReal_neg, ← neg_add', norm_neg]
  have hbind : ∀ m : Multiset ℂ, (∀ r ∈ m, Disjoint S (bad r)) →
      (3 / 4 : ℝ) ^ m.card *
        (m.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖).prod ≤
        (m.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r‖).prod := fun m hm => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm]
      exact mul_le_mul (hbad_bound a S (hm a (Multiset.mem_cons_self a m)))
        (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
        (mul_nonneg (by positivity) (Multiset.prod_nonneg fun _ hx => by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
          exact Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  simp_rw [← hcard_roots, hfactor_norm, hnorm_neg, Finset.prod_mul_distrib,
    Finset.prod_const, hcomm]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbind FC.roots fun r hr =>
    Finset.disjoint_left.mpr fun _ hi hbi =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨r, Multiset.mem_toFinset.mpr hr, hbi⟩))
    (by positivity)

/-- **Newman's univariate rational-approximation lower bound** [Newman1964]: if univariate
polynomials `p, q : ℝ[X]` of degree at most `d` satisfy `q > 0` and approximate `sgn` to error
`< 4 / 5` on `{±(R ^ 2) ^ i | i < k}` (`17 ≤ R`), then `k ≤ 2 * d`. -/
theorem le_two_mul_natDegree_of_univariate_rational_approx {d k : ℕ} {R : ℝ} (hR : 17 ≤ R)
    {p q : ℝ[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hq_pos : ∀ i : Fin k, 0 < q.eval ((R ^ 2) ^ (i : ℕ)) ∧ 0 < q.eval (-((R ^ 2) ^ (i : ℕ))))
    (herr : ∀ i : Fin k,
      |p.eval ((R ^ 2) ^ (i : ℕ)) / q.eval ((R ^ 2) ^ (i : ℕ)) - 1| < 4 / 5 ∧
      |p.eval (-((R ^ 2) ^ (i : ℕ))) / q.eval (-((R ^ 2) ^ (i : ℕ))) + 1| < 4 / 5) :
    k ≤ 2 * d := by
  by_contra hgt
  push Not at hgt
  let F : ℝ[X] := (q - p) + (q + p).comp (-X)
  have hF_deg : F.natDegree ≤ d := by nat_degree
  have hF_ratio (i : Fin k) :
      0 < F.eval (-((R ^ 2) ^ (i : ℕ))) ∧
      |F.eval ((R ^ 2) ^ (i : ℕ))| ≤ (2 / 3 : ℝ) * F.eval (-((R ^ 2) ^ (i : ℕ))) := by
    set t : ℝ := (R ^ 2) ^ (i : ℕ)
    have h1 := abs_lt.mp (abs_sub_mul_lt_of_abs_div_sub_lt (hq_pos i).1 (herr i).1)
    have h2 := abs_lt.mp (abs_sub_mul_lt_of_abs_div_sub_lt (v := -1) (hq_pos i).2
      (by simpa only [sub_neg_eq_add] using (herr i).2))
    simp only [F, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
    exact ⟨by linarith [(hq_pos i).1, (hq_pos i).2],
      abs_le.mpr ⟨by linarith [(hq_pos i).1, (hq_pos i).2],
        by linarith [(hq_pos i).1, (hq_pos i).2]⟩⟩
  obtain ⟨S, hS_ge, hroot_prod⟩ :=
    exists_subset_three_fourths_pow_mul_prod_eval_le (k := k) hR (F := F)
  have hpow_le : (3 / 4 : ℝ) ^ F.natDegree ≤ (2 / 3 : ℝ) ^ #S :=
    le_of_mul_le_mul_right (hroot_prod.trans <| by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        (abs_of_pos (hF_ratio i).1).symm ▸ (hF_ratio i).2)
      (Finset.prod_pos fun i _ => abs_pos.mpr (hF_ratio i).1.ne')
  have h34 := pow_le_pow_of_le_one (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num) hF_deg
  have h23 := pow_le_pow_of_le_one (a := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    (show d + 1 ≤ #S by omega)
  rw [pow_succ'] at h23
  nlinarith [pow_le_pow_left₀ (a := (2 / 3 : ℝ)) (b := 3 / 4) (by norm_num) (by norm_num) d,
    show (0 : ℝ) < (3 / 4 : ℝ) ^ d by positivity]

/-- **Upper bound for `MAJ_n ∧ MAJ_n`** [BeigelReingoldSpielman1995]: the intersection of two
disjoint `n`-bit majority functions is a PTF of degree at most `4 * (Nat.clog 2 (2 * n + 1) + 1)`
(`O(log n)`). -/
theorem isPTF_and_majority (n : ℕ) :
    IsPTF (4 * (Nat.clog 2 (2 * n + 1) + 1))
      (fun z : Fin n ⊕ Fin n → Bool =>
        majority n (z ∘ Sum.inl) && majority n (z ∘ Sum.inr)) := by
  have hmaj : majority n = ltfEval (fun _ : Fin n => ((1 : ℤ) : ℝ)) (((n + 1) / 2 : ℕ) : ℤ) :=
    funext fun x => by
      simp only [ltfEval, majority, threshold, Int.cast_one, one_mul, Int.cast_natCast]
      rw [← Nat.cast_sum, ← weight_eq_sum_toNat]
      exact (decide_eq_decide.mpr Nat.cast_le).symm
  rw [hmaj]
  refine isPTF_and_disjoint_ltfEval (fun _ => 1) ((n + 1) / 2 : ℕ) (Nat.clog 2 (2 * n + 1))
    fun x => ?_
  have hclog : (2 * n + 1 : ℤ) ≤ 2 ^ Nat.clog 2 (2 * n + 1) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (2 * n + 1)
  have hw := weight_le_length x
  rw [show ∑ i : Fin n, (1 : ℤ) * (x i).toNat = (weight x : ℤ) by simp [weight_eq_sum_toNat],
    abs_le]
  omega

/-- Averaging a pointwise rational approximation bound `|p x - v * q x| < ε * q x` over a
nonempty finite set `S` preserves positivity of `q` and the `< ε` relative error bound. -/
private theorem expect_rational_err_lt {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {p q : α → ℝ} {v ε : ℝ}
    (hq : ∀ x ∈ S, 0 < q x) (herr : ∀ x ∈ S, |p x - v * q x| < ε * q x) :
    0 < 𝔼 x ∈ S, q x ∧ |(𝔼 x ∈ S, p x) - v * (𝔼 x ∈ S, q x)| < ε * (𝔼 x ∈ S, q x) := by
  have hcard_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  simp only [Finset.expect_eq_sum_div_card]
  refine ⟨div_pos (Finset.sum_pos hq hS) hcard_pos, ?_⟩
  have hsum_lt : |∑ x ∈ S, (p x - v * q x)| < ∑ x ∈ S, ε * q x :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum_of_nonempty hS herr)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  rw [show (∑ x ∈ S, p x) / (#S : ℝ) - v * ((∑ x ∈ S, q x) / (#S : ℝ)) =
      (∑ x ∈ S, p x - v * ∑ x ∈ S, q x) / (#S : ℝ) by ring, abs_div, abs_of_pos hcard_pos,
    show ε * ((∑ x ∈ S, q x) / (#S : ℝ)) = (ε * ∑ x ∈ S, q x) / (#S : ℝ) by ring]
  exact div_lt_div_of_pos_right hsum_lt hcard_pos

/-- Layer-averaging a pointwise rational approximation bound on `{x | weight x = r}` (`r ≤ |ι|`)
preserves denominator positivity and the `< ε` error bound. -/
private theorem layerAverage_rational_err_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : (ι → Bool) → ℝ} {ε v : ℝ} {r : ℕ} (hr : r ≤ Fintype.card ι)
    (hq : ∀ x, 0 < q x) (herr : ∀ x, weight x = r → |p x / q x - v| < ε) :
    0 < layerAverage q r ∧ |layerAverage p r - v * layerAverage q r| < ε * layerAverage q r :=
  expect_rational_err_lt
    (Finset.card_pos.mp (by simpa only [card_filter_weight_eq] using Nat.choose_pos hr))
    (fun x _ => hq x)
    fun x hx => abs_sub_mul_lt_of_abs_div_sub_lt (hq x) (herr x (mem_filter.mp hx).2)

/-- **Lower bound for rational approximation of `majority n`** [Newman1964],
[Sherstov2013Halfspaces]: if `289 ^ (2 * d) ≤ n`, then `majority n` has no degree-`d` rational
approximation with uniform error `< 4 / 5`. -/
theorem not_hasRationalApprox_majority_of_pow_le {n d : ℕ} (hn : 289 ^ (2 * d) ≤ n) :
    ¬ HasRationalApprox d (4 / 5) (majority n) := by
  intro ⟨p, q, hp_deg, hq_deg, hq_pos, herr⟩
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp_deg
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hq_deg
  let m : ℕ := (n + 1) / 2
  let lin : ℝ[X] := C ((m : ℝ) - 1 / 2) + C (1 / 2 : ℝ) * X
  let Ps : ℝ[X] := (-P).comp lin
  let Qs : ℝ[X] := Q.comp lin
  have hlin (x : ℝ) : lin.eval x = (m : ℝ) - 1 / 2 + 1 / 2 * x := by simp [lin]
  have hpt (s : ℝ) (r : ℕ) (hr : r ≤ n) (hl : lin.eval s = r) :
      0 < Qs.eval s ∧ |Ps.eval s / Qs.eval s - (-signVal (decide (m ≤ r)))| < 4 / 5 := by
    obtain ⟨hq_avg, hexp_lt⟩ :=
      layerAverage_rational_err_lt (by simpa using hr) hq_pos fun x hx => by
      simpa [majority, threshold, m, hx] using herr x
    simp only [Ps, Qs, Polynomial.eval_comp, Polynomial.eval_neg, hl,
      hP_eval r (by simpa using hr), hQ_eval r (by simpa using hr)]
    refine ⟨hq_avg, abs_div_sub_lt_of_abs_sub_mul_lt hq_avg ?_⟩
    rwa [show -layerAverage p r - -signVal (decide (m ≤ r)) * layerAverage q r =
      -(layerAverage p r - signVal (decide (m ≤ r)) * layerAverage q r) by ring, abs_neg]
  have hgrid (i : Fin (2 * d + 1)) := by
    have h17 : ((17 : ℝ) ^ 2) ^ (i : ℕ) = ((289 ^ (i : ℕ) : ℕ) : ℝ) := by norm_num
    have hle : 289 ^ (i : ℕ) ≤ n :=
      (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp i.isLt)).trans hn
    let t : ℕ := 289 ^ (i : ℕ) / 2
    have ht : 289 ^ (i : ℕ) = 2 * t + 1 := by
      have hmod : 289 ^ (i : ℕ) % 2 = 1 := by simp [Nat.pow_mod]
      omega
    have h1 := hpt (((17 : ℝ) ^ 2) ^ (i : ℕ)) (m + t) (by omega) <| by
      rw [hlin, h17]
      cast_linarith [ht]
    have h2 := hpt (-(((17 : ℝ) ^ 2) ^ (i : ℕ))) (m - 1 - t) (by omega) <| by
      rw [hlin, h17, Nat.cast_sub (by omega : t ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
      cast_linarith [ht]
    rw [decide_eq_true (by omega : m ≤ m + t), signVal_true, neg_neg] at h1
    rw [decide_eq_false (by omega : ¬ m ≤ m - 1 - t), signVal_false, sub_neg_eq_add] at h2
    exact And.intro h1 h2
  have hle := le_two_mul_natDegree_of_univariate_rational_approx (R := 17) (by norm_num)
    (by nat_degree : Ps.natDegree ≤ d) (by nat_degree : Qs.natDegree ≤ d)
    (fun i => ⟨(hgrid i).1.1, (hgrid i).2.1⟩) (fun i => ⟨(hgrid i).1.2, (hgrid i).2.2⟩)
  omega

/-- **Tight `Ω(log n)` threshold-degree lower bound for `MAJ_n ∧ MAJ_n`**
[Sherstov2013Halfspaces]: settling the O'Donnell–Servedio conjecture, whenever `289 ^ (2 * d) ≤ n`,
the intersection of two disjoint `n`-bit majority functions is not a PTF of degree `d`. Together
with `isPTF_and_majority`, `deg_±(MAJ_n ∧ MAJ_n) = Θ(log n)`. -/
theorem not_isPTF_and_majority_of_pow_le {n d : ℕ} (hn : 289 ^ (2 * d) ≤ n) :
    ¬ IsPTF d (fun z : Fin n ⊕ Fin n → Bool =>
      majority n (z ∘ Sum.inl) && majority n (z ∘ Sum.inr)) := by
  intro hptf
  rcases hasRationalApprox_or_of_isPTF_and hptf with h | h <;>
    exact not_hasRationalApprox_majority_of_pow_le hn h

/-! ### Part 4: Explicit `Θ(min(√N, log W))` two-halfspace bounds (`Θ(√N)` for `log W = Ω(√N)`) -/

/-- Coordinate index type for the explicit hard halfspace `dyadicBlockHalfspace L d`:
`L` dyadic blocks of `d + 1` positive-weight bits (`Sum.inl (t, i)` with weight `2 ^ t`)
together with `d + 1` carry-subtraction bits (`Sum.inr j` with weight `-2 ^ L`). -/
abbrev DyadicBlockIdx (L d : ℕ) : Type := (Fin L × Fin (d + 1)) ⊕ Fin (d + 1)

/-- Integer weights for `dyadicBlockHalfspace L d`: `2 ^ t` on block `t < L`, and `-2 ^ L` on
each of the `d + 1` carry-subtraction bits. -/
@[expose] def dyadicBlockWeights (L d : ℕ) : DyadicBlockIdx L d → ℤ
  | Sum.inl (t, _) => (2 : ℤ) ^ (t : ℕ)
  | Sum.inr _ => -((2 : ℤ) ^ L)

/-- Explicit integer-weight halfspace on `(L + 1) * (d + 1)` bits with weights in
`[-2 ^ L, 2 ^ L]`: `∑_{t < L} 2 ^ t * ∑_{i ≤ d} x_{t, i} - 2 ^ L * ∑_{j ≤ d} y_j ≥ 0`. -/
@[expose] noncomputable def dyadicBlockHalfspace (L d : ℕ) :
    (DyadicBlockIdx L d → Bool) → Bool :=
  ltfEval (fun idx => (dyadicBlockWeights L d idx : ℝ)) 0

/-- Every weight of `dyadicBlockWeights L d` has magnitude at most `2 ^ L`. -/
theorem abs_dyadicBlockWeights_le (L d : ℕ) (idx : DyadicBlockIdx L d) :
    |dyadicBlockWeights L d idx| ≤ 2 ^ L := by
  cases idx with
  | inl p =>
    rw [dyadicBlockWeights, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) p.1.isLt.le
  | inr _ => rw [dyadicBlockWeights, abs_neg, abs_of_nonneg (by positivity)]

/-- The positive-weight dyadic block sum `∑ t < L, 2 ^ t * ∑ i ≤ d, x_{t, i}`. -/
private def dyadicSum (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) : ℕ :=
  ∑ t : Fin L, 2 ^ (t : ℕ) * ∑ i : Fin (d + 1), (x (t, i)).toNat

/-- Upper bound `dyadicSum L d x ≤ (d + 1) * (2 ^ L - 1)`. -/
private theorem dyadicSum_le (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) :
    dyadicSum L d x ≤ (d + 1) * (2 ^ L - 1) := by
  rw [← Nat.sum_fin_two_pow, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ <|
    (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by cases x (t, i) <;> decide).trans (by simp)

/-- Linear-form identity for `dyadicBlockWeights` on `Sum.elim x y`. -/
private theorem sum_dyadicBlockWeights_eq (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool)
    (y : Fin (d + 1) → Bool) :
    ∑ idx : DyadicBlockIdx L d, dyadicBlockWeights L d idx * (Sum.elim x y idx).toNat =
      (dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (weight y : ℤ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sub_eq_add_neg]
  simp only [Sum.elim_inl, Sum.elim_inr, dyadicBlockWeights, dyadicSum, neg_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum, weight_eq_sum_toNat, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- `dyadicSum L d`, read in `ℝ`, has degree at most `1`. -/
private theorem dyadicSum_mem_lowDegree (L d : ℕ) :
    (fun x : Fin L × Fin (d + 1) → Bool => (dyadicSum L d x : ℝ)) ∈
      lowDegree ℝ (Fin L × Fin (d + 1)) 1 := by
  have heq : (fun x : Fin L × Fin (d + 1) → Bool => (dyadicSum L d x : ℝ)) =
      fun x => ∑ p : Fin L × Fin (d + 1), (2 : ℝ) ^ (p.1 : ℕ) * (x p).toNat :=
    funext fun x => by
      simp only [dyadicSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Fintype.sum_prod_type, Finset.mul_sum]
  exact heq ▸ linear_toNat_mem_lowDegree _

/-- Shifted residue uniqueness: for any `base : ℕ` and `r < 2 ^ L`, there is a unique
`b : BitString L` such that `(base + (equivFin L b : ℕ)) % 2 ^ L = r`. -/
private theorem existsUnique_add_equivFin_mod (L base r : ℕ) (hr : r < 2 ^ L) :
    ∃! b : BitString L, (base + (equivFin L b : ℕ)) % 2 ^ L = r := by
  have h2 := Nat.two_pow_pos L
  let m : ℕ := (2 ^ L + r - base % 2 ^ L) % 2 ^ L
  have hbm : base % 2 ^ L < 2 ^ L := Nat.mod_lt base h2
  have hmod {a : ℕ} (ha : a < 2 * 2 ^ L) : a % 2 ^ L = if a < 2 ^ L then a else a - 2 ^ L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hiff {v : ℕ} (hv : v < 2 ^ L) : (base + v) % 2 ^ L = r ↔ v = m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hv, hmod (a := base % 2 ^ L + v) (by omega)]
    dsimp only [m]
    rw [hmod (a := 2 ^ L + r - base % 2 ^ L) (by omega)]
    split_ifs <;> omega
  refine ⟨(equivFin L).symm ⟨m, Nat.mod_lt _ h2⟩,
    by simpa only [Equiv.apply_symm_apply, Fin.val_mk] using (hiff (Nat.mod_lt _ h2)).mpr rfl,
    fun b hb => (equivFin L).injective (Fin.ext (by
      simpa only [Equiv.apply_symm_apply, Fin.val_mk] using (hiff (equivFin L b).isLt).mp hb))⟩

/-- Fiber of `dyadicSum L d` with fixed residue `r` modulo `2 ^ L`. -/
private def dyadicFiber (L d r : ℕ) : Finset (Fin L × Fin (d + 1) → Bool) :=
  univ.filter fun x => dyadicSum L d x % 2 ^ L = r

/-- Every set `S ⊆ Fin L × Fin (d + 1)` of size `≤ d` leaves at least one coordinate free in each
block `t : Fin L`. -/
private theorem exists_free_coord_per_block {L d : ℕ} (S : Finset (Fin L × Fin (d + 1)))
    (hS : #S ≤ d) (t : Fin L) : ∃ i : Fin (d + 1), (t, i) ∉ S := by
  by_contra hall
  push Not at hall
  have hle : #(univ.image fun i : Fin (d + 1) => (t, i)) ≤ #S :=
    Finset.card_le_card fun p hp => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact hall i
  rw [Finset.card_image_of_injective _ (Prod.mk_right_injective t), card_univ,
    Fintype.card_fin] at hle
  omega

/-- **Exact `d`-wise uniformity of `dyadicFiber L d r`**: every character `chi ℝ S` with `#S ≤ d`
sums over `dyadicFiber L d r` to `2 ^ (L * d)` if `S = ∅` and `0` otherwise. -/
private theorem sum_dyadicFiber_chi (L d r : ℕ) (hr : r < 2 ^ L)
    (S : Finset (Fin L × Fin (d + 1))) (hS : #S ≤ d) :
    ∑ x ∈ dyadicFiber L d r, chi ℝ S x = if S = ∅ then (2 : ℝ) ^ (L * d) else 0 := by
  classical
  choose i₀ hi₀ using exists_free_coord_per_block S hS
  let Rest : Type := { p : Fin L × Fin (d + 1) // p.2 ≠ i₀ p.1 }
  let combine : (Fin L → Bool) × (Rest → Bool) → (Fin L × Fin (d + 1) → Bool) :=
    fun br p => if h : p.2 = i₀ p.1 then br.1 p.1 else br.2 ⟨p, h⟩
  let e : (Fin L × Fin (d + 1) → Bool) ≃ (Fin L → Bool) × (Rest → Bool) :=
    ⟨fun x => (fun t => x (t, i₀ t), fun q => x q.val), combine,
     fun x => funext fun p => by
       dsimp only [combine]
       split_ifs with h
       · exact congrArg x (Prod.ext rfl h.symm)
       · rfl,
     fun br => Prod.ext (funext fun t => by simp [combine])
       (funext fun q => by simp [combine, q.property])⟩
  have hchi_indep (b : Fin L → Bool) (y : Rest → Bool) :
      chi ℝ S (combine (b, y)) = chi ℝ S (combine (fun _ => false, y)) :=
    Finset.prod_congr rfl fun p hp => by
      have hne : p.2 ≠ i₀ p.1 := fun h => hi₀ p.1 ((Prod.ext rfl h : p = (p.1, i₀ p.1)) ▸ hp)
      simp [combine, hne]
  let base (y : Rest → Bool) : ℕ :=
    ∑ t : Fin L, 2 ^ (t : ℕ) *
      ∑ i ∈ univ.erase (i₀ t), (combine (fun _ => false, y) (t, i)).toNat
  have hdyadic_split (b : Fin L → Bool) (y : Rest → Bool) :
      dyadicSum L d (combine (b, y)) = base y + (equivFin L b : ℕ) := by
    simp only [dyadicSum, base, val_equivFin_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.add_sum_erase univ _ (mem_univ (i₀ t)), mul_add, add_comm]
    congr 1
    · exact congrArg _ (Finset.sum_congr rfl fun i hi => by simp [combine, (mem_erase.mp hi).1])
    · simp [combine, mul_comm]
  have hsum_e (f : (Fin L × Fin (d + 1) → Bool) → ℝ) :
      ∑ x, f x = ∑ y : Rest → Bool, ∑ b : Fin L → Bool, f (combine (b, y)) := by
    rw [Fintype.sum_equiv e _ (fun p => f (combine p)) (fun x => congrArg f (e.left_inv x).symm),
      Fintype.sum_prod_type, Finset.sum_comm]
  have hfiber_eq : ∑ x ∈ dyadicFiber L d r, chi ℝ S x =
      ∑ y : Rest → Bool, chi ℝ S (combine (fun _ => false, y)) := by
    rw [dyadicFiber, Finset.sum_filter, hsum_e]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨b₀, hb₀, huniq⟩ := existsUnique_add_equivFin_mod L (base y) r hr
    rw [Finset.sum_eq_single b₀
      (fun b _ hne => by rw [hdyadic_split, ite_eq_right_iff.mpr fun h => (hne (huniq b h)).elim])
      (fun h => (h (mem_univ b₀)).elim), hdyadic_split,
      ite_eq_left_iff.mpr fun h => (h hb₀).elim, hchi_indep]
  have hfull : (2 : ℝ) ^ L * ∑ y : Rest → Bool, chi ℝ S (combine (fun _ => false, y)) =
      ∑ x : Fin L × Fin (d + 1) → Bool, chi ℝ S x := by
    rw [hsum_e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp [hchi_indep]
  rw [hfiber_eq]
  refine mul_left_cancel₀ (by positivity : ((2 : ℝ) ^ L) ≠ 0) ?_
  rw [hfull, sum_chi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  split_ifs
  · rw [← pow_add, show L + L * d = L * (d + 1) by ring]
  · ring

/-- Exact cardinality `#(dyadicFiber L d r) = 2 ^ (L * d)` for `r < 2 ^ L`. -/
private theorem card_dyadicFiber (L d r : ℕ) (hr : r < 2 ^ L) :
    #(dyadicFiber L d r) = 2 ^ (L * d) := by
  have h := sum_dyadicFiber_chi L d r hr ∅ (by simp)
  simp only [chi_empty, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h
  exact_mod_cast h

/-- Exact expectation invariance: every `g ∈ lowDegree ℝ (Fin L × Fin (d + 1)) d` has the same
average on `dyadicFiber L d r` (`r < 2 ^ L`) as on the full cube. -/
private theorem expect_dyadicFiber_eq_of_mem_lowDegree (L d r : ℕ) (hr : r < 2 ^ L)
    {g : (Fin L × Fin (d + 1) → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ (Fin L × Fin (d + 1)) d) :
    𝔼 x ∈ dyadicFiber L d r, g x = 𝔼 x : Fin L × Fin (d + 1) → Bool, g x := by
  rw [lowDegree_eq_signSpan] at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    rw [Finset.expect_eq_sum_div_card, sum_dyadicFiber_chi L d r hr S hS,
      card_dyadicFiber L d r hr, expect_chi, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs <;> simp
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, Finset.expect_add_distrib, ih₁, ih₂]
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect, ih]

/-- Monomial base case of partial layer-symmetrization with affine substitution: for any monomial
`monomial ℝ W` on `α ⊕ β` with `#W ≤ d`, `S ∈ lowDegree ℝ α 1`, and `c : ℝ`, averaging over
layers of `β` yields `Φ : (α → Bool) → ℝ[X]` and `R : ℝ[X]` of degree `≤ d`. -/
private theorem exists_partial_symm_poly_monomial {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {d : ℕ} {W : Finset (α ⊕ β)} (hW : #W ≤ d)
    {S : (α → Bool) → ℝ} (hS : S ∈ lowDegree ℝ α 1) (c : ℝ) :
    ∃ (Φ : (α → Bool) → ℝ[X]) (R : ℝ[X]),
      (∀ x : α → Bool, ∀ m ≤ Fintype.card β,
        (Φ x).eval (m : ℝ) = layerAverage (fun y => monomial ℝ W (Sum.elim x y)) m) ∧
      (∀ u : ℝ, (fun x => (Φ x).eval ((S x - u) / c)) ∈ lowDegree ℝ α d) ∧
      R.natDegree ≤ d ∧
      (∀ u : ℝ, R.eval u = 𝔼 x : α → Bool, (Φ x).eval ((S x - u) / c)) := by
  let W₁ : Finset α := univ.filter fun a : α => Sum.inl a ∈ W
  let W₂ : Finset β := univ.filter fun b : β => Sum.inr b ∈ W
  have hW_eq : W = W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ W₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (a | b) <;> simp [W₁, W₂]
  have hW_disj : Disjoint (W₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (W₂.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      simp at h2
  have hcard_sum : #W₁ + #W₂ = #W := by
    rw [hW_eq, Finset.card_union_of_disjoint hW_disj, Finset.card_map, Finset.card_map]
  obtain ⟨q, hq_deg, hq_eval⟩ :=
    exists_natDegree_le_eval_eq_layerAverage (monomial_mem_lowDegree (R := ℝ) (S := W₂) le_rfl)
  let Φ : (α → Bool) → ℝ[X] := fun x => C (monomial ℝ W₁ x) * q
  let R : ℝ[X] := (Fintype.card (α → Bool) : ℝ)⁻¹ •
    ∑ x : α → Bool, C (monomial ℝ W₁ x) * q.comp (C (c⁻¹ * S x) + C (-c⁻¹) * X)
  refine ⟨Φ, R, ?_, ?_, ?_, ?_⟩
  · intro x m hm
    simp only [Φ, Polynomial.eval_mul, Polynomial.eval_C, hq_eval m hm, layerAverage,
      Finset.mul_expect]
    exact Finset.expect_congr rfl fun y _ => by
      simp [monomial, hW_eq, Finset.prod_union hW_disj]
  · intro u
    have haff : (fun x => (S x - u) / c) ∈ lowDegree ℝ α 1 :=
      (funext fun x => (div_eq_inv_mul _ _).symm : c⁻¹ • (S - fun _ => u) = _) ▸
        Submodule.smul_mem _ c⁻¹ (Submodule.sub_mem _ hS (const_mem_lowDegree 1 u))
    exact (funext fun x => by simp [Φ] :
        monomial ℝ W₁ * (fun x => q.eval ((S x - u) / c)) = fun x => (Φ x).eval ((S x - u) / c)) ▸
      lowDegree_mono (by omega) (mul_mem_lowDegree (monomial_mem_lowDegree le_rfl)
        (mul_one #W₂ ▸ polynomial_eval_mem_lowDegree haff hq_deg))
  · have hq_le : q.natDegree ≤ d := hq_deg.trans (by omega)
    nat_degree
  · intro u
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    simp only [R, Polynomial.eval_smul, smul_eq_mul]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Φ, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      show ∀ x, c⁻¹ * S x + -c⁻¹ * u = (S x - u) / c from fun x => by
        rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, inv_mul_eq_div]]

/-- **Partial layer-symmetrization with affine substitution**: for any `f ∈ lowDegree ℝ (α ⊕ β) d`,
any degree-`1` function `S ∈ lowDegree ℝ α 1`, and any `c : ℝ`, averaging `f (Sum.elim x y)` over
layers of `y` gives polynomials `Φ x` such that `x ↦ (Φ x).eval ((S x - u) / c)` lies in
`lowDegree ℝ α d` and its expectation over `x` is a univariate polynomial `R` of degree `≤ d`. -/
private theorem exists_partial_symm_poly {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {d : ℕ} {f : (α ⊕ β → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (α ⊕ β) d) {S : (α → Bool) → ℝ} (hS : S ∈ lowDegree ℝ α 1)
    (c : ℝ) :
    ∃ (Φ : (α → Bool) → ℝ[X]) (R : ℝ[X]),
      (∀ x : α → Bool, ∀ m ≤ Fintype.card β,
        (Φ x).eval (m : ℝ) = layerAverage (fun y => f (Sum.elim x y)) m) ∧
      (∀ u : ℝ, (fun x => (Φ x).eval ((S x - u) / c)) ∈ lowDegree ℝ α d) ∧
      R.natDegree ≤ d ∧
      (∀ u : ℝ, R.eval u = 𝔼 x : α → Bool, (Φ x).eval ((S x - u) / c)) := by
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨W, hW, rfl⟩ := hf
    exact exists_partial_symm_poly_monomial hW hS c
  | zero =>
    exact ⟨fun _ => 0, 0, fun _ _ _ => by simp [layerAverage],
      fun _ => by simpa using const_mem_lowDegree d (0 : ℝ), by simp, fun _ => by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Φ₁, R₁, h1, hdeg1, hR1, hev1⟩ := ih₁
    obtain ⟨Φ₂, R₂, h2, hdeg2, hR2, hev2⟩ := ih₂
    exact ⟨fun x => Φ₁ x + Φ₂ x, R₁ + R₂,
      fun x m hm => by simp [h1 x m hm, h2 x m hm, layerAverage, Finset.expect_add_distrib],
      fun u => (funext fun x => Polynomial.eval_add :
          (fun x => (Φ₁ x + Φ₂ x).eval ((S x - u) / c)) = _) ▸
        Submodule.add_mem _ (hdeg1 u) (hdeg2 u),
      natDegree_add_le_of_degree_le hR1 hR2,
      fun u => by simp [hev1 u, hev2 u, Finset.expect_add_distrib]⟩
  | smul a _ _ ih =>
    obtain ⟨Φ, R, h1, hdeg, hR, hev⟩ := ih
    exact ⟨fun x => C a * Φ x, C a * R,
      fun x m hm => by simp [h1 x m hm, layerAverage, Finset.mul_expect],
      fun u => (funext fun x => by simp :
          (fun x => (C a * Φ x).eval ((S x - u) / c)) = a • fun x => (Φ x).eval ((S x - u) / c)) ▸
        Submodule.smul_mem _ a (hdeg u),
      (natDegree_C_mul_le _ _).trans hR,
      fun u => by simp [hev u, Finset.mul_expect]⟩

/-- The carry quotient `dyadicSum L d x / 2 ^ L` is strictly less than `d + 1`. -/
private theorem dyadicSum_div_lt (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) :
    dyadicSum L d x / 2 ^ L < d + 1 :=
  Nat.div_lt_of_lt_mul <| (dyadicSum_le L d x).trans_lt <| by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos L) Nat.zero_lt_one) (by omega)

/-- On any carry string `y` of Hamming weight `m`, `dyadicBlockHalfspace L d (Sum.elim x y)` is
the sign of `(dyadicSum L d x : ℤ) - 2 ^ L * m`. -/
private theorem dyadicBlockHalfspace_eq_decide {L d m : ℕ} (x : Fin L × Fin (d + 1) → Bool)
    {y : Fin (d + 1) → Bool} (hwy : weight y = m) :
    dyadicBlockHalfspace L d (Sum.elim x y) =
      decide ((0 : ℤ) ≤ (dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ)) := by
  simp only [dyadicBlockHalfspace, ltfEval]
  have h : ((∑ idx : DyadicBlockIdx L d,
      dyadicBlockWeights L d idx * (Sum.elim x y idx).toNat : ℤ) : ℝ) =
      (((dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hwy ▸ sum_dyadicBlockWeights_eq L d x y
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)

/-- **Rational-approximation lower bound for `dyadicBlockHalfspace L d`**
[Sherstov2013Halfspaces]: whenever `20 * d < L`, the explicit integer-weight halfspace
`dyadicBlockHalfspace L d` on `(L + 1) * (d + 1)` bits (with weights in `[-2 ^ L, 2 ^ L]`) admits
no degree-`d` rational approximation with error `< 4 / 5`. -/
theorem not_hasRationalApprox_dyadicBlockHalfspace {L d : ℕ} (hL : 20 * d < L) :
    ¬ HasRationalApprox d (4 / 5) (dyadicBlockHalfspace L d) := by
  intro ⟨p, q, hp_deg, hq_deg, hq_pos, herr⟩
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  obtain ⟨Φp, Rp, hΦp_eval, hΦp_deg, hRp_deg, hRp_eval⟩ :=
    exists_partial_symm_poly hp_deg (dyadicSum_mem_lowDegree L d) ((2 : ℝ) ^ L)
  obtain ⟨Φq, Rq, hΦq_eval, hΦq_deg, hRq_deg, hRq_eval⟩ :=
    exists_partial_symm_poly hq_deg (dyadicSum_mem_lowDegree L d) ((2 : ℝ) ^ L)
  have hfiber_eval (s : ℤ) (r δ : ℕ) (hr : r < 2 ^ L) (hδ : δ ≤ 1) (b : Bool)
      (hs : decide (0 ≤ s) = b) (hs_eq : (r : ℤ) - (2 : ℤ) ^ L * (δ : ℤ) = s) :
      0 < Rq.eval (s : ℝ) ∧ |(-Rp).eval (s : ℝ) / Rq.eval (s : ℝ) - (-signVal b)| < 4 / 5 := by
    let v (x : Fin L × Fin (d + 1) → Bool) : ℝ := ((dyadicSum L d x : ℝ) - (s : ℝ)) / (2 : ℝ) ^ L
    have hpt (x : Fin L × Fin (d + 1) → Bool) (hx : x ∈ dyadicFiber L d r) :
        0 < (Φq x).eval (v x) ∧
        |(Φp x).eval (v x) - signVal b * (Φq x).eval (v x)| < (4 / 5 : ℝ) * (Φq x).eval (v x) := by
      let m : ℕ := dyadicSum L d x / 2 ^ L + δ
      have hm : m ≤ d + 1 := by
        have := dyadicSum_div_lt L d x
        omega
      have heq : (dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ) = s := by
        have hdm : (2 : ℤ) ^ L * (dyadicSum L d x / 2 ^ L : ℕ) + (r : ℤ) = dyadicSum L d x := by
          exact_mod_cast (mem_filter.mp hx).2 ▸ Nat.div_add_mod (dyadicSum L d x) (2 ^ L)
        rw [show (m : ℤ) = (dyadicSum L d x / 2 ^ L : ℕ) + (δ : ℤ) from Nat.cast_add _ _, mul_add]
        linarith
      have hv : v x = (m : ℝ) := by
        rw [show v x = _ from rfl, div_eq_iff h2L_pos.ne']
        cast_linarith
      rw [hv, hΦp_eval x m (by simpa using hm), hΦq_eval x m (by simpa using hm)]
      exact layerAverage_rational_err_lt (by simpa using hm)
        (fun y => hq_pos (Sum.elim x y)) fun y hwy => by
          simpa only [dyadicBlockHalfspace_eq_decide x hwy, heq, hs] using herr (Sum.elim x y)
    obtain ⟨hRq_pos, hexp_lt⟩ := expect_rational_err_lt
      (Finset.card_pos.mp (card_dyadicFiber L d r hr ▸ Nat.two_pow_pos (L * d)))
      (fun x hx => (hpt x hx).1) (fun x hx => (hpt x hx).2)
    rw [expect_dyadicFiber_eq_of_mem_lowDegree L d r hr (hΦq_deg s), ← hRq_eval s]
      at hRq_pos hexp_lt
    rw [expect_dyadicFiber_eq_of_mem_lowDegree L d r hr (hΦp_deg s), ← hRp_eval s] at hexp_lt
    refine ⟨hRq_pos, abs_div_sub_lt_of_abs_sub_mul_lt hRq_pos ?_⟩
    rwa [Polynomial.eval_neg, show -Rp.eval (s : ℝ) - -signVal b * Rq.eval (s : ℝ) =
      -(Rp.eval (s : ℝ) - signVal b * Rq.eval (s : ℝ)) by ring, abs_neg]
  have hgrid (i : Fin (2 * d + 1)) := by
    have h32 : ((32 : ℝ) ^ 2) ^ (i : ℕ) = ((2 ^ (10 * (i : ℕ)) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
      norm_num
    set u : ℕ := 2 ^ (10 * (i : ℕ))
    have hu_pos : 1 ≤ u := Nat.one_le_two_pow
    have hu : u < 2 ^ L := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    have hpos := hfiber_eval (u : ℤ) u 0 hu (by omega) true (decide_eq_true (Nat.cast_nonneg u))
      (by ring)
    have hneg := hfiber_eval (-(u : ℤ)) (2 ^ L - u) 1 (by omega) le_rfl false
      (decide_eq_false (by omega)) (by
        rw [Nat.cast_sub hu.le]
        push_cast
        ring)
    simp only [Int.cast_natCast, Int.cast_neg, ← h32, signVal_true, signVal_false, neg_neg,
      sub_neg_eq_add] at hpos hneg
    exact And.intro hpos hneg
  have hle := le_two_mul_natDegree_of_univariate_rational_approx (R := 32) (by norm_num)
    (by simpa using hRp_deg) hRq_deg (fun i => ⟨(hgrid i).1.1, (hgrid i).2.1⟩)
    (fun i => ⟨(hgrid i).1.2, (hgrid i).2.2⟩)
  omega

/-- **Matching BRS upper bound for two disjoint copies of `dyadicBlockHalfspace L d`**
[BeigelReingoldSpielman1995]: at `L = 20 * d + 1` (`N = 2 * (20 * d + 2) * (d + 1)`), this gives
`O(d) = O(√N)` matching `not_isPTF_and_dyadicBlockHalfspace` up to a constant factor (strictly
below the trivial degree ceiling `N` from `d = 2`, `N = 252`, where `180 < 252`). -/
theorem isPTF_and_dyadicBlockHalfspace (L d : ℕ) :
    IsPTF (4 * (L + Nat.clog 2 (2 * d + 3) + 1))
      (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
        dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) := by
  have h := isPTF_and_disjoint_ltfEval (dyadicBlockWeights L d) 0 (L + Nat.clog 2 (2 * d + 3))
    fun w => by
      have hw_eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) :=
        funext fun idx => by cases idx <;> rfl
      rw [hw_eq, sub_zero, sum_dyadicBlockWeights_eq, abs_le]
      have hds : (dyadicSum L d (w ∘ Sum.inl) : ℤ) ≤ ((d : ℤ) + 1) * 2 ^ L := by
        exact_mod_cast (dyadicSum_le L d _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hwy : (weight (w ∘ Sum.inr) : ℤ) ≤ (d : ℤ) + 1 := by
        exact_mod_cast weight_le_length (w ∘ Sum.inr)
      have hclog : (2 * (d : ℤ) + 3) ≤ 2 ^ Nat.clog 2 (2 * d + 3) := by
        exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (2 * d + 3)
      have hprod : (2 * (d : ℤ) + 3) * 2 ^ L ≤ 2 ^ (L + Nat.clog 2 (2 * d + 3)) := by
        rw [pow_add, mul_comm ((2 : ℤ) ^ L)]
        exact mul_le_mul_of_nonneg_right hclog (by positivity)
      have h2L : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_two_pow (n := L)
      constructor <;> nlinarith
  rwa [Int.cast_zero] at h

/-- **Explicit `Θ(√N)` two-halfspace threshold-degree lower bound** [Sherstov2013Halfspaces]:
whenever `20 * d < L`, the intersection of two disjoint copies of `dyadicBlockHalfspace L d` on
`2 * (L + 1) * (d + 1)` bits (with integer weights in `[-2 ^ L, 2 ^ L]`) has threshold degree
strictly greater than `d`. Taking `L = 20 * d + 1` yields `N = 2 * (20 * d + 2) * (d + 1)` and
tight threshold degree `Θ(√N)` matching `isPTF_and_dyadicBlockHalfspace` (both halves sit strictly
below the trivial ceiling `N` starting at `d = 2`, `N = 252`). -/
theorem not_isPTF_and_dyadicBlockHalfspace {L d : ℕ} (hL : 20 * d < L) :
    ¬ IsPTF d (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
      dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) := by
  intro hptf
  rcases hasRationalApprox_or_of_isPTF_and hptf with h | h <;>
    exact not_hasRationalApprox_dyadicBlockHalfspace hL h

/-- Explicit computable coordinate equivalence between two disjoint copies of `DyadicBlockIdx L d`
and `Fin (2 * (L + 1) * (d + 1))`. -/
@[expose] def twoHalfspacesEquiv (L d : ℕ) :
    (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d) ≃ Fin (2 * (L + 1) * (d + 1)) :=
  let blockEquiv : DyadicBlockIdx L d ≃ Fin ((L + 1) * (d + 1)) :=
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin (d + 1)))).trans finSumFinEquiv).trans
      (finCongr (Nat.succ_mul L (d + 1)).symm)
  ((blockEquiv.sumCongr blockEquiv).trans finSumFinEquiv).trans
    (finCongr <|
      (Nat.two_mul ((L + 1) * (d + 1))).symm.trans (Nat.mul_assoc 2 (L + 1) (d + 1)).symm)

/-- Computable left integer weight vector on `Fin N` embedding `dyadicBlockWeights L d` into the
first `2 * (L + 1) * (d + 1)` coordinates via `twoHalfspacesEquiv` (and `0` on any padding
coordinates). -/
@[expose] def twoHalfspacesWeightsLeft (N L d : ℕ) (i : Fin N) : ℤ :=
  if h : (i : ℕ) < 2 * (L + 1) * (d + 1) then
    Sum.elim (dyadicBlockWeights L d) (fun _ => 0) ((twoHalfspacesEquiv L d).symm ⟨i, h⟩)
  else 0

/-- Computable right integer weight vector on `Fin N` embedding the disjoint second copy of
`dyadicBlockWeights L d` into the first `2 * (L + 1) * (d + 1)` coordinates via
`twoHalfspacesEquiv` (and `0` on any padding coordinates). -/
@[expose] def twoHalfspacesWeightsRight (N L d : ℕ) (i : Fin N) : ℤ :=
  if h : (i : ℕ) < 2 * (L + 1) * (d + 1) then
    Sum.elim (fun _ => 0) (dyadicBlockWeights L d) ((twoHalfspacesEquiv L d).symm ⟨i, h⟩)
  else 0

/-- Explicit intersection of two integer-weight halfspaces on `Fin N → Bool` with weights in
`[-2 ^ L, 2 ^ L]`. -/
@[expose] noncomputable def twoHalfspacesFin (N L d : ℕ) : (Fin N → Bool) → Bool :=
  fun x =>
    ltfEval (fun i => (twoHalfspacesWeightsLeft N L d i : ℝ)) 0 x &&
    ltfEval (fun i => (twoHalfspacesWeightsRight N L d i : ℝ)) 0 x

/-- Every coordinate weight in `twoHalfspacesWeightsLeft` and `twoHalfspacesWeightsRight` has
magnitude at most `2 ^ L`. -/
theorem abs_twoHalfspacesWeights_le (N L d : ℕ) (i : Fin N) :
    |twoHalfspacesWeightsLeft N L d i| ≤ 2 ^ L ∧ |twoHalfspacesWeightsRight N L d i| ≤ 2 ^ L := by
  have h2L : (0 : ℤ) ≤ 2 ^ L := by positivity
  constructor <;>
    (first | unfold twoHalfspacesWeightsLeft | unfold twoHalfspacesWeightsRight) <;>
    split_ifs with h <;>
    first | simp [h2L] | (cases (twoHalfspacesEquiv L d).symm ⟨i, h⟩ <;>
      simp [abs_dyadicBlockWeights_le, h2L])

/-- Helper relating `twoHalfspacesFin N L d` to `dyadicBlockHalfspace L d` under coordinate
re-indexing when `2 * (L + 1) * (d + 1) ≤ N`. -/
private theorem twoHalfspacesFin_eq_comp {N L d : ℕ} (hN : 2 * (L + 1) * (d + 1) ≤ N)
    (x : Fin N → Bool) :
    twoHalfspacesFin N L d x =
      (dyadicBlockHalfspace L d
          (fun idx => x ⟨(twoHalfspacesEquiv L d (Sum.inl idx) : ℕ),
            (twoHalfspacesEquiv L d (Sum.inl idx)).isLt.trans_le hN⟩) &&
       dyadicBlockHalfspace L d
          (fun idx => x ⟨(twoHalfspacesEquiv L d (Sum.inr idx) : ℕ),
            (twoHalfspacesEquiv L d (Sum.inr idx)).isLt.trans_le hN⟩)) := by
  have hsum (w : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → ℤ) :
      ∑ i : Fin N,
        ((if h : (i : ℕ) < 2 * (L + 1) * (d + 1) then
            w ((twoHalfspacesEquiv L d).symm ⟨i, h⟩) else 0 : ℤ) : ℝ) * (x i).toNat =
      ∑ s : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d,
        (w s : ℝ) * (x (Fin.castLE hN (twoHalfspacesEquiv L d s))).toNat := by
    rw [← Finset.sum_subset (subset_univ (univ.map (Fin.castLEEmb hN))) fun i _ hi => by
        have hnot : ¬ (i : ℕ) < 2 * (L + 1) * (d + 1) := fun h =>
          hi (Finset.mem_map.mpr ⟨⟨i, h⟩, mem_univ _, Fin.ext rfl⟩)
        simp [hnot], Finset.sum_map]
    exact (Fintype.sum_equiv (twoHalfspacesEquiv L d) _ _ fun s => by
      simp [(twoHalfspacesEquiv L d s).isLt]).symm
  simp only [twoHalfspacesFin, twoHalfspacesWeightsLeft, twoHalfspacesWeightsRight,
    ltfEval, dyadicBlockHalfspace, hsum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

/-- **BRS upper bound for `twoHalfspacesFin N L d`** [BeigelReingoldSpielman1995]. -/
theorem isPTF_twoHalfspacesFin {N L d : ℕ} (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    IsPTF (4 * (L + Nat.clog 2 (2 * d + 3) + 1)) (twoHalfspacesFin N L d) := by
  let π : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Fin N :=
    fun s => Fin.castLE hN (twoHalfspacesEquiv L d s)
  convert (isPTF_and_dyadicBlockHalfspace L d).comp_add_comp (fun _ => false) π using 1
  funext x
  rw [twoHalfspacesFin_eq_comp hN x]
  simp only [π, Pi.add_def, Bool.add_eq_xor, Bool.false_xor]
  rfl

/-- **Explicit threshold-degree lower bound for `twoHalfspacesFin N L d`**
[Sherstov2013Halfspaces]: whenever `20 * d < L` and `2 * (L + 1) * (d + 1) ≤ N`,
`twoHalfspacesFin N L d` has threshold degree strictly greater than `d`. -/
theorem not_isPTF_twoHalfspacesFin {N L d : ℕ} (hL : 20 * d < L)
    (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    ¬ IsPTF d (twoHalfspacesFin N L d) := by
  intro hptf
  let M : ℕ := 2 * (L + 1) * (d + 1)
  let embed : (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool) → (Fin N → Bool) :=
    fun z i => if h : (i : ℕ) < M then z ((twoHalfspacesEquiv L d).symm ⟨i, h⟩) else false
  obtain ⟨p, hp_fc, hp_sign⟩ := isPTF_iff.mp hptf
  have hcomp_deg :
      (fun z => p (embed z)) ∈ lowDegree ℝ (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d) d :=
    comp_mem_lowDegree (fun i => by
      by_cases hi : (i : ℕ) < M
      · simpa [embed, hi] using
          bitVal_mem_lowDegree (R := ℝ) ((twoHalfspacesEquiv L d).symm ⟨i, hi⟩)
      · simpa [embed, hi, bitVal] using const_mem_lowDegree (R := ℝ) 1 (0 : ℝ))
      (mem_lowDegree_iff_fourierCoeff_eq_zero.mpr hp_fc)
  refine not_isPTF_and_dyadicBlockHalfspace hL (isPTF_iff.mpr
    ⟨fun z => p (embed z), mem_lowDegree_iff_fourierCoeff_eq_zero.mp hcomp_deg, fun z => ?_⟩)
  convert hp_sign (embed z) using 3
  rw [twoHalfspacesFin_eq_comp hN (embed z)]
  refine congrArg₂ and ?_ ?_ <;>
    exact congrArg (dyadicBlockHalfspace L d) (funext fun idx => by
      simp [embed, M, (twoHalfspacesEquiv L d _).isLt])

/-- **Existential `Ω(min(√N, log W))` two-halfspace threshold-degree corollary of
`twoHalfspacesFin`** (`not_isPTF_twoHalfspacesFin` and `isPTF_twoHalfspacesFin`, witnessed by
`twoHalfspacesWeightsLeft` and `twoHalfspacesWeightsRight`)
[Sherstov2013Halfspaces], [BeigelReingoldSpielman1995]: for any `N, W, d` with
`2 * (20 * d + 2) * (d + 1) ≤ N` and `2 ^ (20 * d + 1) ≤ W` (where `W` is the per-coordinate
integer weight ceiling `|a_k i| ≤ W`, distinct from the odd-shifted margin bound `2 ^ M` in
`isPTF_and_ltfEval`), there exist integer weight vectors `a₁, a₂ : Fin N → ℤ` bounded in magnitude
by `W` whose halfspace intersection has threshold degree strictly greater than `d` and at most
`4 * (20 * d + 1 + Nat.clog 2 (2 * d + 3) + 1)`. Maximizing `d` subject to both hypotheses gives
`Θ(min(√N, log W))` for `W ≥ 2` (a fixed ceiling such as `W = 2` forces `d = 0` for every
admissible `N`, giving a constant upper bound), and tight `Θ(√N)` for this family in the
sufficiently large weight regime `log W = Ω(√N)` (both finite bounds sit strictly below `N`
starting at `d = 2`, `N = 252`, `W ≥ 2 ^ 41`, where `2 < deg_± ≤ 180`). -/
theorem exists_two_ltfEval_threshold_degree_bounds {N W d : ℕ}
    (hN : 2 * (20 * d + 2) * (d + 1) ≤ N) (hW : 2 ^ (20 * d + 1) ≤ W) :
    ∃ a₁ a₂ : Fin N → ℤ,
      (∀ i, |a₁ i| ≤ (W : ℤ) ∧ |a₂ i| ≤ (W : ℤ)) ∧
      ¬ IsPTF d (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) ∧
      IsPTF (4 * (20 * d + 1 + Nat.clog 2 (2 * d + 3) + 1)) (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) :=
  ⟨twoHalfspacesWeightsLeft N (20 * d + 1) d, twoHalfspacesWeightsRight N (20 * d + 1) d,
    fun i => let ⟨h1, h2⟩ := abs_twoHalfspacesWeights_le N (20 * d + 1) d i
      ⟨h1.trans (by exact_mod_cast hW), h2.trans (by exact_mod_cast hW)⟩,
    not_isPTF_twoHalfspacesFin (by omega) hN, isPTF_twoHalfspacesFin hN⟩

/-! ### Part 5: Pattern-matrix discrepancy and randomized communication lower bounds -/

/-- **Exponential discrepancy lower bound for the pattern-matrix lift of two halfspaces**
[Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: whenever `20 * d < L` and
`2 * (L + 1) * (d + 1) ≤ N`, the `(N, 4)`-pattern matrix of `twoHalfspacesFin N L d` has
discrepancy at most `1 / 2 ^ (d + 1)` (`2 ^ (-Ω(√N))` at `L = 20 * d + 1`). -/
theorem exists_discrepancy_patternFun_twoHalfspacesFin_le {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    ∃ ν : PMF ((Fin N → Fin 4 → Bool) × ((Fin N → Fin 4) × (Fin N → Bool))),
      discrepancy ν (patternFun N 4 (twoHalfspacesFin N L d)) ≤ 1 / (2 : ℝ) ^ (d + 1) :=
  exists_discrepancy_patternFun_four_le_of_not_isPTF (not_isPTF_twoHalfspacesFin hL hN)

/-- **Weakly unbounded-error (`PP`) public-coin communication lower bound for the pattern-matrix
lift of two halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: every public-coin
protocol of depth at most `c` computing `patternFun N 4 (twoHalfspacesFin N L d)` with error at
most `1 / 2 - γ` satisfies `2 * γ * 2 ^ (d + 1) ≤ 2 ^ c`. -/
theorem publicCoin_solves_patternFun_twoHalfspacesFin_bound {N L d c : ℕ} {γ : ℝ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N)
    {μ : PublicCoin (Fin N → Fin 4 → Bool) ((Fin N → Fin 4) × (Fin N → Bool)) Bool}
    (hsol : μ.Solves (1 / 2 - γ)
      (fun x y b => patternFun N 4 (twoHalfspacesFin N L d) x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ c :=
  PublicCoin.two_mul_pow_le_of_discrepancy_le_inv_two_pow
    (exists_discrepancy_patternFun_twoHalfspacesFin_le hL hN) hsol hdepth

/-- **Bounded-error public-coin communication lower bound for the pattern-matrix lift of two
halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: `d` bits are required with
error `1 / 3` (`Ω(√N)` at `L = 20 * d + 1`, `N = 2 * (20 * d + 2) * (d + 1)`). -/
theorem publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    (d : ℕ∞) ≤ PublicCoin.ecomplexityFun (1 / 3) (patternFun N 4 (twoHalfspacesFin N L d)) :=
  PublicCoin.le_ecomplexityFun_of_discrepancy_le_inv_two_pow
    (exists_discrepancy_patternFun_twoHalfspacesFin_le hL hN)

/-- **Bounded-error private-coin communication lower bound for the pattern-matrix lift of two
halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]. -/
theorem privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    (d : ℕ∞) ≤ PrivateCoin.ecomplexityFun (1 / 3) (patternFun N 4 (twoHalfspacesFin N L d)) :=
  (publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge hL hN).trans
    (PublicCoin.ecomplexityFun_le_privateCoin)

end Cslib.BitString
