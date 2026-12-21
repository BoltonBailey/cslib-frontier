/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Grigoriev's sum-of-squares degree lower bound for the knapsack problem

The unit-weight `0/1` knapsack equation `X₁ + … + Xₙ = r` with the Boolean axioms
`Xᵢ² - Xᵢ = 0` is represented in this library by
`[Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F`
([Grigoriev, equation (0.7), p. 4][Grigoriev2001Knapsack]). Over a strictly ordered field `F`
(such as `ℚ` or `ℝ`), [Grigoriev, p. 5][Grigoriev2001Knapsack] establishes the following bounds on
the degree of a static Positivstellensatz (sum-of-squares) refutation:

* **Outside `[0, n]` (`r < 0` or `n < r`):** degree `2` suffices
  (`SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero`,
  `SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt`, [Grigoriev, p. 5]
  [Grigoriev2001Knapsack]). Together with the `⌈n/2⌉` polynomial-calculus degree lower bound
  `PC.not_refutableInDegree_subsetSumPoly`, this witnesses the separation between static
  Positivstellensatz and polynomial calculus noted on p. 5 of [Grigoriev][Grigoriev2001Knapsack].
* **Inside `(0, n)` (`k < r < n - k` for `k : ℕ`):** [Grigoriev, Theorem (i) and Remark 0.8,
  p. 5][Grigoriev2001Knapsack] proves the staircase lower bound: there is no sum-of-squares
  refutation of degree at most `min n (2 * k + 3)` (`SOS.not_refutableInDegree_subsetSumPoly_one`),
  i.e., every refutation has degree at least `2 * k + 4` when `0 ≤ k ≤ (n - 3) / 2` and at least
  `n + 1` when `k ≥ (n - 2) / 2`.

In the paragraph immediately following Remark 0.8 (p. 5), Grigoriev asks how close these lower
bounds are to upper bounds. [Lee, Prakash, de Wolf and Yuen, Section 4.1, Theorem 4.3 and
Lemma 4.4, pp. 17:17–17:18][LeePrakashDeWolfYuen2016] answered this question by giving explicit
degree-`2 * k + 4` falling-factorial sum-of-squares refutations for `k < r < k + 1`. Pairing that
construction with reflection (`Xᵢ ↦ 1 - Xᵢ`), degree-`(n + 1)` Nullstellensatz completeness, and
exterior degree-`1` exclusion gives exact degree thresholds for every non-integer `r`, and adapting
the construction to explicit `0/1` box inequalities yields exact `SOS.Psatz` thresholds as well:

* **Exact degree outside `[0, n]`:** [Grigoriev, p. 5][Grigoriev2001Knapsack] states that
  equations-only degree `2` suffices outside `[0, n]` and supplies the degree-`2` identities; for
  `n ≥ 1` (`[Nonempty ι]`), evaluation at the fractional point `xᵢ = r / n` adds the explicit
  exclusion of degree `1`, yielding `RefutableInDegree … d ↔ 2 ≤ d`
  (`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`).
* **Matching interior upper bound and exact threshold (`j < r < j + 1`, `j < n`):** letting
  `k = min j (n - 1 - j)`, the degree-`2 * k + 4` falling-factorial sum-of-squares refutation of
  [Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4][LeePrakashDeWolfYuen2016] (with
  reflection `Xᵢ ↦ 1 - Xᵢ` for the upper half `j > n - 1 - j`) together with degree-`(n + 1)`
  Nullstellensatz completeness matches Grigoriev's lower bound to the exact integer
  (`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`).
* **`0/1` box-inequality Positivstellensatz (`SOS.Psatz` with `Psatz.boxIneqs ι F`):**
  Grigoriev's linear functional `knapsackLinearMap r` is nonnegative on the required squared
  polynomials multiplied by box products. It gives a degree-`d` `Psatz.PseudoExpectation`
  for `k < r < n - k` and `d ≤ k + 1`
  (`SOS.Psatz.knapsackPseudoExpectation`, `SOS.Psatz.not_refutableInDegree_subsetSumPoly_one`).
  Explicit degree-`1` exterior refutations and degree-`(k + 2)` falling-factorial box-product
  refutations (adapting [Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4]
  [LeePrakashDeWolfYuen2016] by using the box factors `Xᵢ` directly in place of squares `Xᵢ²`)
  match these lower bounds to the exact integer for every non-integer `r`: `1 ≤ d`
  outside `[0, n]` for `n ≥ 1` (`[Nonempty ι]`,
  `SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`) and
  `min j (n - 1 - j) + 2 ≤ d` for `j < r < j + 1`
  (`SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`). Compared with equations-only
  `SOS`, adding the box inequalities halves the exterior threshold (`2` vs. `1` for `n ≥ 1`) and
  halves the interior threshold (`2 * k + 4` vs. `k + 2`) whenever `2 * k + 4 ≤ n + 1`; when
  `2 * k + 4 > n + 1`, equations-only `SOS` saturates at `n + 1` (for example, `n = 1, r = 1/2`
  gives `2` in both systems, and `n = 5, j = 2` gives `4` vs. `6`).

## Proof outline

The lower bound is proved directly through Grigoriev's permutation-symmetric pseudo-expectation
`SOS.knapsackPseudoExpectation`:

1. **Symmetric moments:** Reducing each monomial `X^m` modulo `Xᵢ² - Xᵢ = 0` to its support
   `m.support : Finset ι`, the linear functional `knapsackLinearMap r` assigns
   `(r)_s / (n)_s` (`(descPochhammer F s).eval r / (descPochhammer F s).eval n`) where
   `s = #m.support`. It maps `1` to `1`, annihilates every multiple of `Xᵢ² - Xᵢ`, and
   annihilates `q * (r - ∑ᵢ Xᵢ)` whenever `deg(q * (r - ∑ᵢ Xᵢ)) ≤ n`.
2. **Johnson-scheme harmonic decomposition:** On coefficient functions `Finset ι → F`, the raising
   and lowering operators `upOp` and `downOp` satisfy
   `(downOp ∘ upOp - upOp ∘ downOp) g S = (n - 2 * #S) * g S`. Every multilinear function of
   degree at most `d` (`2 * d ≤ n`) therefore decomposes modulo the knapsack relation
   `r • g - mulSumX g` into harmonic components `H t` (`0 ≤ t ≤ d`, `downOp (H t) = 0`).
3. **Harmonic orthogonality and exact eigenvalues:** Binomial inversion on the subset lattice
   reduces the bilinear form on harmonic components to a forward difference of `knapsackMoment`,
   which evaluates by induction to `0` for distinct degrees and to
   `λ_t(r) = (r)_t (n - r)_t / (n)_{2t}` on degree-`t` harmonics. Under `k < r < n - k` and
   `t ≤ k + 1`, `2 * t ≤ n`, every factor in `λ_t(r)` is strictly positive, proving positive
   semidefiniteness up to degree `min n (2 * k + 3)`.
4. **Positivity with `0/1` box inequalities.** Each box factor `f` satisfies
   `f² - f = Xᵢ² - Xᵢ` for its variable `i`. The functional therefore agrees on
   `s² * ∏ f` and `(s * ∏ f)²`. Step 3 proves nonnegativity when the latter square
   fits the degree bound. The remaining case has `n = 2 * k + 1`, `k + 1` box factors,
   and constant `s`. The box product vanishes under the functional if both factors of
   one variable occur. Otherwise the forward-difference identity evaluates the product
   to the nonnegative falling-factorial ratio
   `(r)_{|A|} (n - r)_{|B|} / (n)_{|A| + |B|}`.

## Scope notes

* Part (i) (equations-only static Positivstellensatz `PS_>`, formalized here as
  `Cslib.Logic.PL.SOS` = `Cslib.Logic.PL.SOS.Psatz ∅`) is formalized over any strictly ordered
  field `F`, generalizing the source's `ℝ`. In `SOS.Refutation`, square terms carry nonnegative
  scalar weights `C c * s ^ 2` (`c ≥ 0`), which coincides with Grigoriev's unweighted sums of
  squares over `ℝ` (and yields at least as strong a lower bound over non-real-closed strictly
  ordered fields such as `ℚ`).
* The `0/1` box-inequality Positivstellensatz (`Cslib.Logic.PL.SOS.Psatz` with `Psatz.boxIneqs`)
  lower bound, upper bounds, and exact degree thresholds are additional library results built on
  Grigoriev's pseudo-expectation (not proved in [Grigoriev][Grigoriev2001Knapsack]).
* Part (ii) of [Grigoriev][Grigoriev2001Knapsack] (dynamic Positivstellensatz calculus `PC_>`) is
  not formalized here.

## Main definitions

* `Cslib.Logic.PL.SOS.knapsackPseudoExpectation`: Grigoriev's permutation-symmetric
  pseudo-expectation of degree `d ≤ min n (2 * k + 3)` for `k < r < n - k` (with explicit monomial
  evaluation `Cslib.Logic.PL.SOS.knapsackPseudoExpectation_monomial`).
* `Cslib.Logic.PL.SOS.Psatz.knapsackPseudoExpectation`: the same functional packaged as a
  `0/1` box-inequality Positivstellensatz pseudo-expectation of degree `d ≤ k + 1` (with explicit
  monomial evaluation `Cslib.Logic.PL.SOS.Psatz.knapsackPseudoExpectation_monomial`).

## Main results

* `Cslib.Logic.PL.SOS.not_refutableInDegree_subsetSumPoly_one`: **Grigoriev's theorem (part (i))**
  [Grigoriev, Theorem (i) and Remark 0.8, p. 5][Grigoriev2001Knapsack]: for `k < r < n - k`, there
  is no sum-of-squares refutation of degree at most `min n (2 * k + 3)`.
* `Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero`,
  `Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt`: degree-`2`
  sum-of-squares refutations for `r < 0` and `n < r`
  [Grigoriev, p. 5][Grigoriev2001Knapsack].
* `Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`,
  `Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`: exact equations-only
  degree characterizations for every non-integer `r` (`2 ≤ d` outside `[0, n]` for `n ≥ 1`, and
  `min (2 * min j (n - 1 - j) + 4) (n + 1) ≤ d` for `j < r < j + 1`).
* `Cslib.Logic.PL.SOS.Psatz.not_refutableInDegree_subsetSumPoly_one`,
  `Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`,
  `Cslib.Logic.PL.SOS.Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`: additional
  `0/1` box-inequality Positivstellensatz degree lower bound (`d ≤ k + 1`) and exact degree
  thresholds (`1 ≤ d` outside `[0, n]` for `n ≥ 1`, and `min j (n - 1 - j) + 2 ≤ d` for
  `j < r < j + 1`).

## References

* [D. Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*][Grigoriev2001Knapsack]
* [T. Lee, A. Prakash, R. de Wolf, H. Yuen, *On the sum-of-squares degree of symmetric quadratic
  functions*][LeePrakashDeWolfYuen2016]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.SOS

open MvPolynomial Finset Algebraic

section KnapsackMoment

variable {F : Type*} [Field F]

/-- Symmetric knapsack moment `(r)_s / (n)_s`. -/
private noncomputable def knapsackMoment (n : ℕ) (r : F) (s : ℕ) : F :=
  (descPochhammer F s).eval r / (descPochhammer F s).eval (n : F)

private lemma knapsackMoment_recurrence [LinearOrder F] [IsStrictOrderedRing F]
    {n s : ℕ} (r : F) (hs : s < n) :
    ((n - s : ℕ) : F) * knapsackMoment n r (s + 1) = (r - s) * knapsackMoment n r s := by
  simp only [knapsackMoment, descPochhammer_succ_eval, Nat.cast_sub hs.le]
  have hne : (n : F) - (s : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 hs).ne'
  field_simp [hne]

private lemma descPochhammer_diff_step [LinearOrder F] [IsStrictOrderedRing F]
    {n a k : ℕ} (r : F) (h : a + k < n) :
    (descPochhammer F a).eval r * (descPochhammer F k).eval ((n : F) - r) /
        (descPochhammer F (a + k)).eval (n : F) -
      (descPochhammer F (a + 1)).eval r * (descPochhammer F k).eval ((n : F) - r) /
        (descPochhammer F (a + 1 + k)).eval (n : F) =
    (descPochhammer F a).eval r * (descPochhammer F (k + 1)).eval ((n : F) - r) /
      (descPochhammer F (a + (k + 1))).eval (n : F) := by
  have h2 : (n : F) - ((a + k : ℕ) : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 h).ne'
  rw [show a + 1 + k = a + k + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
    descPochhammer_succ_eval (a + k) (n : F), descPochhammer_succ_eval a r,
    descPochhammer_succ_eval k ((n : F) - r)]
  field_simp [(descPochhammer_pos (n := a + k) (s := (n : F))
    (by linarith [Nat.cast_le (α := F).2 h.le])).ne', h2]
  push_cast
  ring

/-- Alternating forward difference `∑_{j=0}^k (-1)^j C(k, j) M(a + j)` evaluates to
`(r)_a (n - r)_k / (n)_{a + k}` whenever `a + k ≤ n`. -/
private lemma knapsackMoment_forward_diff [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (r : F) :
    ∀ k a : ℕ, a + k ≤ n →
      ∑ j ∈ range (k + 1), (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + j) =
        (descPochhammer F a).eval r * (descPochhammer F k).eval ((n : F) - r) /
          (descPochhammer F (a + k)).eval (n : F)
  | 0, a, _ => by simp [knapsackMoment]
  | k + 1, a, h => by
    let g (m b j : ℕ) : F := (-1 : F) ^ j * (Nat.choose m j : F) * knapsackMoment n r (b + j)
    have hstep : ∑ j ∈ range (k + 2), g (k + 1) a j =
        (∑ j ∈ range (k + 1), g k a j) - ∑ j ∈ range (k + 1), g k (a + 1) j := by
      rw [sum_range_succ' (g (k + 1) a), sum_range_succ (fun x => g (k + 1) a (x + 1)),
        sum_range_succ' (g k a), sum_range_succ (g k (a + 1))]
      simp only [g, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.choose_self,
        Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_add,
        Nat.cast_one, Nat.cast_zero, pow_zero, pow_succ, ← Nat.add_assoc, Nat.add_right_comm a 1]
      sum_ring
    rw [show _ = _ from hstep, knapsackMoment_forward_diff r k a (by omega),
      knapsackMoment_forward_diff r k (a + 1) (by omega)]
    exact descPochhammer_diff_step r (by omega)

end KnapsackMoment

section LinearFunctional

variable {ι F : Type*} [Field F]

private lemma support_card_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree :=
  (Finset.card_eq_sum_ones _).trans_le <| Finset.sum_le_sum fun _ hi =>
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

variable [Fintype ι]

/-- Grigoriev's permutation-symmetric linear functional on `MvPolynomial ι F`: each monomial
`X^m` is reduced modulo `Xᵢ² - Xᵢ = 0` to its support `m.support` and mapped to
`knapsackMoment (Fintype.card ι) r #m.support`. -/
private noncomputable def knapsackLinearMap (r : F) : MvPolynomial ι F →ₗ[F] F :=
  (basisMonomials ι F).constr F fun m => knapsackMoment (Fintype.card ι) r m.support.card

private lemma knapsackLinearMap_monomial (r : F) (m : ι →₀ ℕ) (c : F) :
    knapsackLinearMap r (monomial m c) = c * knapsackMoment (Fintype.card ι) r m.support.card := by
  rw [show monomial m c = c • basisMonomials ι F m by simp [smul_monomial],
    map_smul, knapsackLinearMap, Module.Basis.constr_basis, smul_eq_mul]

private lemma knapsackLinearMap_one (r : F) : knapsackLinearMap (ι := ι) r 1 = 1 := by
  simpa [knapsackMoment] using knapsackLinearMap_monomial (ι := ι) r 0 1

private lemma knapsackLinearMap_mul_boolAxiom (r : F) (q : MvPolynomial ι F) (i : ι) :
    knapsackLinearMap r (q * boolAxiom i) = 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [boolAxiom, mul_sub, X_pow_eq_monomial]
    simp [X, monomial_mul_monomial, knapsackLinearMap_monomial, Finsupp.support_add_eq_union,
      Finsupp.support_single]
  | add p q hp hq => simp [add_mul, hp, hq]

private lemma sum_knapsackMoment_insert [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) {S : Finset ι}
    (hS : S.card < Fintype.card ι) :
    ∑ i : ι, knapsackMoment (Fintype.card ι) r (insert i S).card =
      r * knapsackMoment (Fintype.card ι) r S.card := by
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_congr (s₁ := S) rfl fun i hi => by rw [insert_eq_of_mem hi],
    Finset.sum_congr (s₁ := Sᶜ) rfl fun i hi => by rw [card_insert_of_notMem (mem_compl.1 hi)],
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl,
    knapsackMoment_recurrence r hS]
  ring

private lemma totalDegree_subsetSumPoly_one [Nonempty ι] (r : F) :
    (subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree = 1 :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  totalDegree_subsetSumPoly (i₀ := i₀) one_ne_zero r

private lemma subsetSumPoly_one_ne_zero [Nonempty ι] (r : F) :
    subsetSumPoly (fun _ : ι => (1 : F)) r ≠ 0 := fun h => by
  have := totalDegree_subsetSumPoly_one (ι := ι) r
  simp [h] at this

private lemma knapsackLinearMap_mul_subsetSumPoly_one [Nonempty ι] [LinearOrder F]
    [IsStrictOrderedRing F] (r : F) (q : MvPolynomial ι F)
    (hq : (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ Fintype.card ι) :
    knapsackLinearMap r (q * subsetSumPoly (fun _ : ι => (1 : F)) r) = 0 := by
  classical
  by_cases hq0 : q = 0
  · simp [hq0]
  have hdeg : q.totalDegree < Fintype.card ι := by
    linarith [totalDegree_mul_of_isDomain hq0 (subsetSumPoly_one_ne_zero r),
      totalDegree_subsetSumPoly_one (ι := ι) r]
  rw [q.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simp only [subsetSumPoly, mul_sub, mul_sum, map_one, one_mul, map_sub, map_sum,
    C_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul, X, monomial_mul_monomial,
    knapsackLinearMap_monomial, Finsupp.support_add_eq_union,
    Finsupp.support_single _ one_ne_zero, Finset.union_singleton]
  rw [← Finset.mul_sum, sum_knapsackMoment_insert r
    ((support_card_le_degree m).trans_lt ((le_totalDegree hm).trans_lt hdeg))]
  ring

end LinearFunctional

section HarmonicPSD

variable {ι F : Type*} [Field F]

/-- Multilinearized coefficients of a polynomial modulo `Xᵢ² - Xᵢ = 0`. -/
private noncomputable def mlCoeff [DecidableEq ι] (p : MvPolynomial ι F) (S : Finset ι) : F :=
  ∑ m ∈ p.support with m.support = S, p.coeff m

private lemma mlCoeff_eq_zero_of_totalDegree_lt [DecidableEq ι] (p : MvPolynomial ι F)
    {S : Finset ι} (hS : p.totalDegree < S.card) : mlCoeff p S = 0 :=
  Finset.sum_eq_zero fun m hm => absurd ((support_card_le_degree m).trans
    (le_totalDegree (mem_filter.1 hm).1)) (not_le.2 ((mem_filter.1 hm).2.symm ▸ hS))

/-- Symmetric knapsack bilinear form on multilinear coefficient functions `Finset ι → F`. -/
private noncomputable def knapsackBilin [Fintype ι] [DecidableEq ι] (r : F) :
    (Finset ι → F) →ₗ[F] (Finset ι → F) →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun f g => ∑ S : Finset ι, ∑ T : Finset ι,
      f S * g T * knapsackMoment (Fintype.card ι) r (S ∪ T).card)
    (fun _ _ _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by sum_ring [Pi.smul_apply])

private lemma knapsackBilin_apply [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g =
      ∑ S : Finset ι, ∑ T : Finset ι, f S * g T * knapsackMoment (Fintype.card ι) r (S ∪ T).card :=
  rfl

private lemma knapsackLinearMap_mul_eq_bilin [Fintype ι] [DecidableEq ι] (r : F)
    (p q : MvPolynomial ι F) :
    knapsackLinearMap r (p * q) = knapsackBilin r (mlCoeff p) (mlCoeff q) := by
  conv_lhs =>
    rw [p.as_sum, q.as_sum, Finset.sum_mul, map_sum, ← Finset.sum_fiberwise p.support (·.support)]
  simp only [knapsackBilin_apply, mlCoeff]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, map_sum, monomial_mul_monomial,
    knapsackLinearMap_monomial, Finsupp.support_add_eq_union]
  refine Finset.sum_congr rfl fun S _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [← Finset.sum_fiberwise q.support (·.support)]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun m₂ hm₂ => by
    rw [(mem_filter.1 hm₁).2, (mem_filter.1 hm₂).2]

/-- Johnson raising operator on coefficient functions `Finset ι → F`:
`(upOp g) S = ∑ i ∈ S, g (S.erase i)`. -/
private def upOp [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := ∑ i ∈ S, g (S.erase i)
  map_add' _ _ := by ext S; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext S; simp [Finset.mul_sum]

/-- Johnson lowering operator on coefficient functions `Finset ι → F`:
`(downOp g) S = ∑ i ∉ S, g (insert i S)`. -/
private def downOp [Fintype ι] [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := ∑ i ∈ Finset.univ \ S, g (insert i S)
  map_add' _ _ := by ext S; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Action of multiplication by `∑ i, X i` on multilinear coefficients:
`(mulSumX g) S = |S| * g S + upOp g S`. -/
private def mulSumX [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := (S.card : F) * g S + upOp g S
  map_add' _ _ := by ext S; simp [map_add]; ring
  map_smul' _ _ := by ext S; simp [map_smul]; ring

/-- `upOp` and `downOp` are adjoint with respect to the standard inner product on `Finset ι → F`. -/
private lemma sum_upOp_mul [Fintype ι] [DecidableEq ι] (g φ : Finset ι → F) :
    ∑ S : Finset ι, upOp g S * φ S = ∑ U : Finset ι, g U * downOp φ U := by
  simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.univ) (t := fun S : Finset ι => S)
      (f := fun p => g (p.1.erase p.2) * φ p.1),
    ← Finset.sum_sigma (s := Finset.univ) (t := fun U : Finset ι => Finset.univ \ U)
      (f := fun p => g p.1 * φ (insert p.2 p.1))]
  exact Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    (fun ⟨_, _⟩ hp => by simp_all) (fun ⟨_, _⟩ hp => by simp_all)
    (fun ⟨_, _⟩ hp => Sigma.ext (insert_erase (mem_sigma.1 hp).2) (heq_of_eq rfl))
    (fun ⟨_, _⟩ hp => Sigma.ext (erase_insert (mem_sdiff.1 (mem_sigma.1 hp).2).2) (heq_of_eq rfl))
    (fun ⟨_, _⟩ hp => by rw [insert_erase (mem_sigma.1 hp).2])

/-- The knapsack relation `r • g - mulSumX g` is left-orthogonal to `h` whenever every pair of
supports `(S, T)` satisfies `|S ∪ T| < n`. -/
private lemma knapsackBilin_sub_mulSumX_left [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) (g h : Finset ι → F)
    (hdeg : ∀ S T : Finset ι, g S ≠ 0 → h T ≠ 0 → (S ∪ T).card < Fintype.card ι) :
    knapsackBilin r (r • g - mulSumX g) h = 0 := by
  rw [knapsackBilin_apply, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => if hT : h T = 0 then by simp [hT] else ?_
  let φ (S : Finset ι) : F := knapsackMoment (Fintype.card ι) r (S ∪ T).card
  have hfactor : ∑ S : Finset ι, (r • g - mulSumX g) S * h T * φ S =
      h T * ∑ U : Finset ι, ((r - (U.card : F)) * g U * φ U - g U * downOp φ U) := by
    rw [Finset.sum_sub_distrib, ← sum_upOp_mul g φ]
    sum_ring [Pi.sub_apply, Pi.smul_apply, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hfactor, Finset.sum_eq_zero fun U _ => if hU : g U = 0 then by simp [hU] else ?_, mul_zero]
  have hsum := sum_knapsackMoment_insert r (hdeg U T hU hT)
  rw [← Finset.sum_add_sum_compl U,
    Finset.sum_congr rfl fun i hi => by rw [insert_eq_of_mem (mem_union_left T hi)],
    Finset.sum_const, nsmul_eq_mul, compl_eq_univ_sdiff] at hsum
  simp only [φ, downOp, LinearMap.coe_mk, AddHom.coe_mk, insert_union] at hsum ⊢
  linear_combination -g U * hsum

private lemma knapsackBilin_comm [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g = knapsackBilin r g f := by
  rw [knapsackBilin_apply, knapsackBilin_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [union_comm, mul_comm (f _)]

/-- Commutator `[downOp, upOp] g S = (n - 2 |S|) * g S` on the Boolean lattice. -/
private lemma downOp_upOp_sub_upOp_downOp [Fintype ι] [DecidableEq ι]
    (g : Finset ι → F) (S : Finset ι) :
    downOp (upOp g) S - upOp (downOp g) S =
      ((Fintype.card ι : F) - 2 * (S.card : F)) * g S := by
  simp only [downOp, upOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr (s₁ := Finset.univ \ S) rfl fun i hi =>
      show ∑ j ∈ insert i S, g ((insert i S).erase j) = g S + ∑ j ∈ S, g (insert i (S.erase j)) by
        rw [Finset.sum_insert (mem_sdiff.1 hi).2, erase_insert (mem_sdiff.1 hi).2]
        exact congrArg (g S + ·) (Finset.sum_congr rfl fun j hj =>
          congrArg g (erase_insert_of_ne fun h => (mem_sdiff.1 hi).2 (h ▸ hj))),
    Finset.sum_congr (s₁ := S) rfl fun j hj => by
      rw [show univ \ S.erase j = insert j (univ \ S) from Finset.ext fun _ => by grind,
        Finset.sum_insert (by simp [hj]), insert_erase hj],
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
    Nat.cast_sub (card_le_univ S)]
  sum_ring

/-- A coefficient function `g : Finset ι → F` is homogeneous of degree `m`. -/
private def IsHomog (m : ℕ) (g : Finset ι → F) : Prop :=
  ∀ S : Finset ι, S.card ≠ m → g S = 0

/-- A coefficient function `h : Finset ι → F` is harmonic of degree `t`: homogeneous of degree
`t` and in the kernel of `downOp`. -/
private def IsHarmonic [Fintype ι] [DecidableEq ι] (t : ℕ) (h : Finset ι → F) : Prop :=
  IsHomog t h ∧ downOp h = 0

private lemma isHomog_card_mul {m : ℕ} {g : Finset ι → F} (hg : IsHomog m g) (S : Finset ι) :
    (S.card : F) * g S = (m : F) * g S :=
  if hS : S.card = m then hS ▸ rfl else by simp [hg S hS]

private lemma isHomog_upOp [DecidableEq ι] {m : ℕ} {g : Finset ι → F} (hg : IsHomog m g) :
    IsHomog (m + 1) (upOp g) := fun S hS =>
  Finset.sum_eq_zero fun _ hi => hg _ fun h => hS (by linarith [card_erase_add_one hi])

private lemma isHomog_downOp [Fintype ι] [DecidableEq ι] {m : ℕ} {g : Finset ι → F}
    (hg : IsHomog (m + 1) g) :
    IsHomog m (downOp g) := fun S hS =>
  Finset.sum_eq_zero fun _ hi => hg _ fun h =>
    hS (by linarith [card_insert_of_notMem (mem_sdiff.1 hi).2])

private lemma isHomog_pow_upOp [DecidableEq ι] {t : ℕ} {h : Finset ι → F} (hh : IsHomog t h) :
    ∀ a : ℕ, IsHomog (t + a) ((upOp ^ a) h)
  | 0 => hh
  | a + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact isHomog_upOp (isHomog_pow_upOp hh a)

/-- Eigenvalue of `downOp ∘ upOp` on `(upOp ^ a) h` for a harmonic `h` of degree `t`. -/
private lemma downOp_pow_upOp_harmonic [Fintype ι] [DecidableEq ι]
    {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ a : ℕ,
      downOp ((upOp ^ (a + 1)) h) =
        (((a + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - (a : F))) • (upOp ^ a) h
  | 0 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp h S
    simp only [hh.2, map_zero, Pi.zero_apply, sub_zero, zero_add, pow_one, pow_zero,
      one_apply_eq_self, Pi.smul_apply, smul_eq_mul, Nat.cast_one, Nat.cast_zero,
      one_mul] at hcomm ⊢
    linear_combination hcomm - 2 * isHomog_card_mul hh.1 S
  | a + 1 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp ((upOp ^ (a + 1)) h) S
    rw [pow_succ' upOp (a + 1), mul_apply_eq_comp]
    have hup := congrFun (congrArg upOp (downOp_pow_upOp_harmonic hh a)) S
    have hcard := isHomog_card_mul (isHomog_pow_upOp hh.1 (a + 1)) S
    simp only [map_smul, ← mul_apply_eq_comp, ← pow_succ'] at hup
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] at hcard hup ⊢
    linear_combination hcomm + hup - 2 * hcard

private lemma isHarmonic_zero_of_isHomog [Fintype ι] [DecidableEq ι] {g : Finset ι → F}
    (hg : IsHomog 0 g) : IsHarmonic 0 g :=
  ⟨hg, funext fun _ => Finset.sum_eq_zero fun _ hi =>
    hg _ (by linarith [card_insert_of_notMem (mem_sdiff.1 hi).2])⟩

private lemma isHomog_and_upOp_sum_pow [DecidableEq ι] {m : ℕ} {H : ℕ → Finset ι → F}
    (hH : ∀ t ≤ m, IsHomog t (H t)) :
    IsHomog m (∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t)) ∧
    ∑ t ∈ range (m + 1), (upOp ^ (m + 1 - t)) (H t) =
      upOp (∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t)) :=
  ⟨fun S hS => Finset.sum_apply S (range (m + 1)) (fun t => (upOp ^ (m - t)) (H t)) ▸
      Finset.sum_eq_zero fun t ht => isHomog_pow_upOp (hH t (Nat.lt_succ_iff.1 (mem_range.1 ht)))
        (m - t) S ((Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 ht))).symm ▸ hS),
    (map_sum (upOp (ι := ι) (F := F)) _ _).symm ▸ Finset.sum_congr rfl fun t ht => by
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 ht)), pow_succ', mul_apply_eq_comp]⟩

/-- Every homogeneous function of degree `m` with `2 * m ≤ n` decomposes into `upOp`-powers of
harmonics of degrees `0, …, m`. -/
private lemma exists_homog_harmonic_decomp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ m : ℕ, 2 * m ≤ Fintype.card ι → ∀ g : Finset ι → F, IsHomog m g →
      ∃ H : ℕ → (Finset ι → F),
        (∀ t ≤ m, IsHarmonic t (H t)) ∧
        g = ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t)
  | 0, _, g, hg =>
    ⟨fun _ => g, fun t ht => (Nat.eq_zero_of_le_zero ht) ▸ isHarmonic_zero_of_isHomog hg, by simp⟩
  | m + 1, hm, g, hg => by
    obtain ⟨H', hH', hdown⟩ :=
      exists_homog_harmonic_decomp m (by omega) (downOp g) (isHomog_downOp hg)
    let Hc (t : ℕ) : Finset ι → F :=
      ((((m - t + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F)))⁻¹) • H' t
    let u : Finset ι → F := ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (Hc t)
    have hHc (t : ℕ) (ht : t ≤ m) : IsHarmonic t (Hc t) :=
      ⟨fun S hS => by simp [Hc, (hH' t ht).1 S hS], by rw [map_smul, (hH' t ht).2, smul_zero]⟩
    have ⟨hu_hom, hu_up⟩ := isHomog_and_upOp_sum_pow fun t ht => (hHc t ht).1
    have hdu : downOp (upOp u) = downOp g := by
      rw [hdown, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm := Nat.lt_succ_iff.1 (mem_range.1 ht)
      have hlt : 2 * (t : F) + ((m - t : ℕ) : F) < (Fintype.card ι : F) := by
        exact_mod_cast (by omega : 2 * t + (m - t) < Fintype.card ι)
      rw [← mul_apply_eq_comp upOp (upOp ^ (m - t)), ← pow_succ', map_smul, map_smul,
        downOp_pow_upOp_harmonic (hH' t htm) (m - t), smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (by linarith)), one_smul]
    refine ⟨Function.update Hc (m + 1) (g - upOp u), fun t ht => if h : t = m + 1 then by
        subst h
        rw [Function.update_self]
        exact ⟨fun S hS => by simp [hg S hS, isHomog_upOp (g := u) hu_hom S hS],
          by rw [map_sub, hdu, sub_self]⟩
      else (Function.update_of_ne h _ Hc).symm ▸ hHc t (by omega), ?_⟩
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_apply_eq_self, Function.update_self,
      sum_congr rfl fun t ht => by rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.1 ht))],
      hu_up, add_sub_cancel]

/-- For homogeneous `u` of degree `m`, `upOp u = (r - m) • u - (r • u - mulSumX u)`. -/
private lemma upOp_eq_sub_knapsack_rel [DecidableEq ι] (r : F) {m : ℕ} {u : Finset ι → F}
    (hu : IsHomog m u) :
    upOp u = (r - (m : F)) • u - (r • u - mulSumX u) := by
  ext S
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination -isHomog_card_mul hu S

/-- Every coefficient function `f` supported on subsets of size `≤ d` (`2 * d ≤ n`) decomposes
modulo `r • err - mulSumX err` (with `err` supported on `< d`) into harmonic components
`H 0, …, H d`. -/
private lemma exists_knapsack_harmonic_decomp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ∀ d : ℕ, 2 * d ≤ Fintype.card ι → ∀ f : Finset ι → F,
      (∀ S, d < S.card → f S = 0) →
      ∃ (H : ℕ → (Finset ι → F)) (err : Finset ι → F),
        (∀ t ≤ d, IsHarmonic t (H t)) ∧
        (∀ S, d ≤ S.card → err S = 0) ∧
        f = (∑ t ∈ range (d + 1), H t) + (r • err - mulSumX err)
  | 0, _, f, hf => ⟨fun _ => f, 0, fun t ht => Nat.eq_zero_of_le_zero ht ▸
      isHarmonic_zero_of_isHomog fun S hS => hf S (Nat.pos_of_ne_zero hS), fun _ _ => rfl, by simp⟩
  | d + 1, hd, f, hf => by
    let ftop (S : Finset ι) : F := if S.card = d + 1 then f S else 0
    obtain ⟨Htop, hHtop, hftop_sum⟩ :=
      exists_homog_harmonic_decomp (d + 1) hd ftop fun _ h => ite_eq_right h
    have ⟨hu_hom, hu_up⟩ := isHomog_and_upOp_sum_pow (m := d) fun t ht => (hHtop t (by omega)).1
    set u : Finset ι → F := ∑ t ∈ range (d + 1), (upOp ^ (d - t)) (Htop t)
    have hftop_eq : ftop = Htop (d + 1) + upOp u := by
      rw [hftop_sum, sum_range_succ, Nat.sub_self, pow_zero, one_apply_eq_self, hu_up, add_comm]
    obtain ⟨Hlow, errlow, hHlow, herrlow, hg_eq⟩ :=
      exists_knapsack_harmonic_decomp r d (by omega) (f - ftop + (r - (d : F)) • u) fun S hS => by
        simp only [ftop, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hu_hom S (by omega), mul_zero, add_zero]
        exact if h : S.card = d + 1 then by simp [h] else by simp [h, hf S (by omega)]
    refine ⟨Function.update Hlow (d + 1) (Htop (d + 1)), errlow - u, fun t ht =>
        if h : t = d + 1 then by
          subst h
          simpa using hHtop (d + 1) le_rfl
        else (Function.update_of_ne h _ Hlow).symm ▸ hHlow t (by omega),
      fun S hS => by simp [herrlow S (by omega), hu_hom S (by omega)], ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun t ht => Function.update_of_ne (Nat.ne_of_lt (mem_range.1 ht)) _ Hlow]
    ext S
    have h1 := congrFun hg_eq S
    have h2 := congrFun hftop_eq S
    have h3 := congrFun (upOp_eq_sub_knapsack_rel r hu_hom) S
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, smul_sub]
      at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3

private lemma harmonic_superset_sum_eq_self [Fintype ι] [DecidableEq ι]
    {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) {U : Finset ι} (hU : U.card = t) :
    ∑ S ∈ Finset.univ with U ⊆ S, h S = h U :=
  Finset.sum_eq_single U (fun S hS hne => hh.1 S <| Nat.ne_of_gt <|
    hU ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hS).2, hne.symm⟩))
    (by simp)

/-- For a harmonic function `h` of degree `t`, its sum over all supersets of any strictly smaller
set `U` vanishes. -/
private lemma harmonic_subset_sum_zero [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ k : ℕ, ∀ U : Finset ι, U.card + k + 1 = t →
      ∑ T ∈ Finset.univ with U ⊆ T, h T = 0
  | k, U, hU => by
    have hswap : ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T, h T =
        ((k + 1 : ℕ) : F) * ∑ T ∈ Finset.univ with U ⊆ T, h T := by
      simp_rw [Finset.sum_filter, insert_subset_iff]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => if hUT : U ⊆ T then if hTc : T.card = t then by
        simp only [hUT, and_true, ↓reduceIte, ← Finset.sum_filter,
          show (Finset.univ \ U).filter (· ∈ T) = T \ U from Finset.ext fun _ => by simp [and_comm],
          sum_const, nsmul_eq_mul, card_sdiff_of_subset hUT, hTc, show t - U.card = k + 1 by omega]
      else by simp [hh.1 T hTc] else by simp [hUT]
    refine (mul_eq_zero.1 <| hswap.symm.trans <| match k, hU with
      | 0, hU => (Finset.sum_congr rfl fun i hi => harmonic_superset_sum_eq_self hh <|
          (card_insert_of_notMem (mem_sdiff.1 hi).2).trans (by omega)).trans (congrFun hh.2 U)
      | k + 1, hU => Finset.sum_eq_zero fun i hi => harmonic_subset_sum_zero hh k (insert i U)
          (by linarith [card_insert_of_notMem (mem_sdiff.1 hi).2])).resolve_left
      (Nat.cast_ne_zero.2 (by omega))

private lemma subsetMobius_knapsackMoment [Fintype ι] [LinearOrder F] [IsStrictOrderedRing F]
    (r : F) {t : ℕ} {U : Finset ι} (hU : U.card = t) (ht : 2 * t ≤ Fintype.card ι) :
    Cslib.BitString.subsetMobius (fun V : Finset ι =>
        knapsackMoment (Fintype.card ι) r (t + t - V.card)) U =
      (descPochhammer F t).eval r * (descPochhammer F t).eval ((Fintype.card ι : F) - r) /
        (descPochhammer F (2 * t)).eval (Fintype.card ι : F) := by
  simp only [Cslib.BitString.subsetMobius, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_powerset_apply_card (f := fun m => (-1 : F) ^ (U.card - m) *
        knapsackMoment (Fintype.card ι) r (t + t - m)), hU,
    ← Finset.sum_range_reflect (fun j => Nat.choose t j •
        ((-1 : F) ^ (t - j) * knapsackMoment (Fintype.card ι) r (t + t - j))) (t + 1)]
  convert two_mul t ▸ knapsackMoment_forward_diff (n := Fintype.card ι) r t t (by omega) using 1
  exact Finset.sum_congr rfl fun j hj => by
    have hjt := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show t + 1 - 1 - j = t - j by omega, show t - (t - j) = j by omega,
      show t + t - (t - j) = t + j by omega, Nat.choose_symm hjt,
      nsmul_eq_mul, ← mul_assoc, mul_comm (Nat.choose t j : F)]

/-- Exact evaluation of `knapsackBilin` on two harmonic functions: orthogonal for distinct degrees,
and equal to `((r)_t (n - r)_t / (n)_{2t}) * ∑_{|U|=t} g U * h U` when `t₁ = t₂ = t`. -/
private lemma knapsackBilin_harmonic_eq [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) {t₁ t₂ : ℕ} {g h : Finset ι → F}
    (hg : IsHarmonic t₁ g) (hh : IsHarmonic t₂ h) (ht : t₁ + t₂ ≤ Fintype.card ι) :
    knapsackBilin r g h =
      if t₁ = t₂ then
        ((descPochhammer F t₁).eval r * (descPochhammer F t₁).eval ((Fintype.card ι : F) - r) /
          (descPochhammer F (2 * t₁)).eval (Fintype.card ι : F)) *
          ∑ U ∈ Finset.univ with U.card = t₁, g U * h U
      else 0 := by
  let f (V : Finset ι) : F := knapsackMoment (Fintype.card ι) r (t₁ + t₂ - V.card)
  have hbilin : knapsackBilin r g h =
      ∑ U : Finset ι, Cslib.BitString.subsetMobius f U * ((∑ S ∈ Finset.univ with U ⊆ S, g S) *
        ∑ T ∈ Finset.univ with U ⊆ T, h T) := by
    trans ∑ S : Finset ι, ∑ T : Finset ι, ∑ U : Finset ι,
        Cslib.BitString.subsetMobius f U * ((if U ⊆ S then g S else 0) * (if U ⊆ T then h T else 0))
    · refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ =>
        if hS : S.card = t₁ then if hT : T.card = t₂ then by
          rw [show (S ∪ T).card = t₁ + t₂ - (S ∩ T).card from
              Nat.eq_sub_of_add_eq (hS ▸ hT ▸ card_union_add_card_inter S T),
            show knapsackMoment (Fintype.card ι) r (t₁ + t₂ - (S ∩ T).card) = f (S ∩ T) from rfl,
            ← Cslib.BitString.sum_powerset_subsetMobius f (S ∩ T),
            Finset.mul_sum, ← Finset.univ_inter (S ∩ T).powerset, ← Finset.sum_ite_mem]
          exact Finset.sum_congr rfl fun U _ => by
            simp only [mem_powerset, subset_inter_iff]
            split_ifs <;> simp_all [mul_comm]
        else by simp [hh.1 T hT] else by simp [hg.1 S hS]
    · sum_ring [Finset.sum_filter]
  have hsup {t : ℕ} {φ : Finset ι → F} (hφ : IsHarmonic t φ) (U : Finset ι) :
      ∑ S ∈ Finset.univ with U ⊆ S, φ S = if U.card = t then φ U else 0 := by
    rcases lt_trichotomy U.card t with hlt | rfl | hgt
    · simp [hlt.ne, harmonic_subset_sum_zero hφ (t - U.card - 1) U (by omega)]
    · simp [harmonic_superset_sum_eq_self hφ rfl]
    · simp only [hgt.ne', ↓reduceIte]
      exact Finset.sum_eq_zero fun S hS =>
        hφ.1 S (hgt.trans_le (card_le_card (mem_filter.1 hS).2)).ne'
  simp_rw [hbilin, hsup hg, hsup hh]
  split_ifs with hteq
  · subst hteq
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun U _ => if hU : U.card = t₁ then by
      simp [hU, f, subsetMobius_knapsackMoment r hU (by omega)]
    else by simp [hU]
  · exact Finset.sum_eq_zero fun U _ => by split_ifs <;> simp_all

private lemma cond_prefactor_nonneg [LinearOrder F] [IsStrictOrderedRing F]
    {n k a b : ℕ} {r : F} (hr₁ : (k : F) < r) (hr₂ : r < (n : F) - (k : F))
    (ha : a ≤ k + 1) (hb : b ≤ k + 1) (hab : a + b ≤ n) :
    0 ≤ (descPochhammer F a).eval r * (descPochhammer F b).eval ((n : F) - r) /
      (descPochhammer F (a + b)).eval (n : F) :=
  div_nonneg (mul_nonneg
    (descPochhammer_pos (by linarith [show (a : F) ≤ k + 1 by exact_mod_cast ha])).le
    (descPochhammer_pos (by linarith [show (b : F) ≤ k + 1 by exact_mod_cast hb])).le)
    (descPochhammer_pos (by linarith [Nat.cast_le (α := F).2 hab])).le

/-- Positive semidefiniteness of `knapsackLinearMap r` on squares of degree `≤ min n (2k + 3)`
whenever `k < r < n - k`. -/
private lemma knapsackLinearMap_sq_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (s : MvPolynomial ι F) (hs : 2 * s.totalDegree ≤ min (Fintype.card ι) (2 * k + 3)) :
    0 ≤ knapsackLinearMap r (s ^ 2) := by
  classical
  rw [sq, knapsackLinearMap_mul_eq_bilin]
  let d := s.totalDegree
  have hd_n : 2 * d ≤ Fintype.card ι := hs.trans (min_le_left _ _)
  have hd_k : d ≤ k + 1 := by linarith [hs.trans (min_le_right _ _)]
  obtain ⟨H, err, hH, herr, hdecomp⟩ := exists_knapsack_harmonic_decomp r d hd_n (mlCoeff s)
    (fun _ => mlCoeff_eq_zero_of_totalDegree_lt s)
  let Hsum : Finset ι → F := ∑ t ∈ range (d + 1), H t
  have hR_orth (g : Finset ι → F) (hg : ∀ T, d < T.card → g T = 0) :
      knapsackBilin r (r • err - mulSumX err) g = 0 :=
    knapsackBilin_sub_mulSumX_left r err g fun S T hS hT => (card_union_le S T).trans_lt <| by
      linarith [lt_of_not_ge fun h => hS (herr S h), le_of_not_gt fun h => hT (hg T h)]
  have hHdeg (S : Finset ι) (hS : d < S.card) : Hsum S = 0 := by
    simpa [Hsum] using Finset.sum_eq_zero fun t ht =>
      (hH t (Nat.lt_succ_iff.1 (mem_range.1 ht))).1 S (Nat.ne_of_gt ((mem_range.1 ht).trans_le hS))
  nth_rw 1 [hdecomp]
  rw [map_add, LinearMap.add_apply, hR_orth _ (fun _ => mlCoeff_eq_zero_of_totalDegree_lt s),
    add_zero, hdecomp, map_add, knapsackBilin_comm r Hsum (r • err - mulSumX err),
    hR_orth _ hHdeg, add_zero]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonneg fun t₂ ht₂ => Finset.sum_nonneg fun t₁ ht₁ => ?_
  rw [knapsackBilin_harmonic_eq r (hH t₁ (Nat.lt_succ_iff.1 (mem_range.1 ht₁)))
    (hH t₂ (Nat.lt_succ_iff.1 (mem_range.1 ht₂))) (by linarith [mem_range.1 ht₁, mem_range.1 ht₂])]
  exact if hteq : t₁ = t₂ then hteq ▸ ite_eq_left rfl ▸ mul_nonneg
    (two_mul t₁ ▸ cond_prefactor_nonneg hr₁ hr₂ (by linarith [mem_range.1 ht₁])
      (by linarith [mem_range.1 ht₁]) (by linarith [mem_range.1 ht₁]))
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) else (ite_eq_right hteq).ge

end HarmonicPSD

section LowerBound

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private lemma two_mul_lt_card_of_bounds {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) :
    2 * k < Fintype.card ι :=
  Nat.cast_lt (α := F).1 <| by
    push_cast
    linarith

private lemma nonempty_of_bounds {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) : Nonempty ι :=
  Fintype.card_pos_iff.1 ((Nat.zero_le _).trans_lt (two_mul_lt_card_of_bounds hr₁ hr₂))

/-- **Grigoriev's permutation-symmetric pseudo-expectation** for the unit-weight `0/1` knapsack
system `X₁ + … + Xₙ = r` (`k < r < n - k`) up to degree `d ≤ min n (2 * k + 3)`
([Grigoriev, Section 1, mapping `B` and Lemmas 1.3–1.4, p. 7; Lemma 1.4 proved in Section 2]
[Grigoriev2001Knapsack]). -/
noncomputable def knapsackPseudoExpectation {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) :
    PseudoExpectation ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d where
  toLinearMap := knapsackLinearMap r
  map_one := knapsackLinearMap_one r
  map_sq_nonneg s hs := knapsackLinearMap_sq_nonneg hr₁ hr₂ s (hs.trans hd)
  map_mul_eq_zero f hf q hq := by
    have : Nonempty ι := nonempty_of_bounds hr₁ hr₂
    rcases List.mem_append.1 hf with hf | hf
    · obtain rfl := List.mem_singleton.1 hf
      exact knapsackLinearMap_mul_subsetSumPoly_one r q (hq.trans (hd.trans (min_le_left _ _)))
    · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
      exact knapsackLinearMap_mul_boolAxiom r q i

/-- **Grigoriev's permutation-symmetric pseudo-expectation** evaluates each monomial `c * X^m` using
only the support size `#m.support`:
`c * (∏ j < #m.support, (r - j)) / (∏ j < #m.support, (n - j))`. -/
theorem knapsackPseudoExpectation_monomial {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) (m : ι →₀ ℕ) (c : F) :
    (knapsackPseudoExpectation (ι := ι) hr₁ hr₂ hd).toLinearMap (monomial m c) =
      c * ((∏ j ∈ Finset.range m.support.card, (r - j)) /
        ∏ j ∈ Finset.range m.support.card, ((Fintype.card ι : F) - j)) := by
  rw [knapsackPseudoExpectation, knapsackLinearMap_monomial, knapsackMoment,
    descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range]

/-- **Grigoriev's knapsack sum-of-squares degree lower bound**
([Grigoriev, Theorem (i), p. 5][Grigoriev2001Knapsack]): over any strictly ordered field `F`,
for `k : ℕ` with `k < r < n - k`, the unit-weight `0/1` knapsack system `X₁ + … + Xₙ = r` has
no static Positivstellensatz (sum-of-squares) refutation of degree at most `min n (2 * k + 3)`. -/
theorem not_refutableInDegree_subsetSumPoly_one {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) :
    ¬ RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d :=
  (knapsackPseudoExpectation hr₁ hr₂ hd).not_refutableInDegree

end LowerBound

section UpperBounds

variable {ι F : Type*} [Field F]

/-- Variable-complement involution `X i ↦ 1 - X i` on `MvPolynomial ι F`. -/
private noncomputable def flipAlgHom : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval fun i : ι => (1 - X i : MvPolynomial ι F)

private lemma totalDegree_flipAlgHom_le (p : MvPolynomial ι F) :
    (flipAlgHom p).totalDegree ≤ p.totalDegree := by
  total_degree [flipAlgHom]

private lemma flipAlgHom_subsetSumPoly_one [Fintype ι] (r : F) :
    flipAlgHom (subsetSumPoly (fun _ : ι => (1 : F)) r) =
      -subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r) := by
  simp only [flipAlgHom, subsetSumPoly, map_one, one_mul, map_sub, aeval_C, algebraMap_eq,
    map_sum, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, map_natCast]
  ring

private lemma setOf_subsetSumPoly_boolAxioms [Fintype ι] (r : F) :
    {g : MvPolynomial ι F | g ∈ [subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F} =
      insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F) := by
  ext g
  simp [← setOf_mem_boolAxioms]

/-- Symmetry `r ↦ n - r` of Positivstellensatz refutability via `Xᵢ ↦ 1 - Xᵢ` for any
complement-invariant inequality set `I`. -/
private theorem Psatz.refutableInDegree_subsetSumPoly_one_sub [Fintype ι] [LinearOrder F]
    {I : Set (MvPolynomial ι F)} (hI : ∀ f ∈ I, flipAlgHom f ∈ I) {r : F} {d : ℕ}
    (h : Psatz.RefutableInDegree I
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r))
        (Psatz.booleanAxioms ι F)) d) :
    Psatz.RefutableInDegree I
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d :=
  Psatz.neg_one_mem_cone_iff.1 <| by
    simpa only [map_neg, map_one] using Psatz.map_mem_cone flipAlgHom totalDegree_flipAlgHom_le hI
      (I' := I) (E' := insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F))
      (fun {q g} hg hdg => by
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · rw [map_mul, flipAlgHom_subsetSumPoly_one, sub_sub_cancel, mul_neg, ← neg_mul]
          exact Psatz.mul_mem_cone_of_mem_E (Set.mem_insert _ _) (by
            simpa [map_mul, flipAlgHom_subsetSumPoly_one, sub_sub_cancel] using
              (totalDegree_flipAlgHom_le (q * _)).trans hdg)
        · obtain ⟨i, rfl⟩ := Psatz.mem_booleanAxioms.mp hg
          have hfl : flipAlgHom (X i ^ 2 - X i : MvPolynomial ι F) = X i ^ 2 - X i := by
            simp only [flipAlgHom, map_sub, map_pow, aeval_X]
            ring
          rw [map_mul, hfl]
          exact Psatz.mul_mem_cone_of_mem_E
            (Set.mem_insert_of_mem _ (Psatz.X_sq_sub_X_mem_booleanAxioms i))
            (by simpa [map_mul, hfl] using (totalDegree_flipAlgHom_le (q * _)).trans hdg))
      (Psatz.neg_one_mem_cone_iff.2 h)

/-- Symmetry `r ↦ n - r` of sum-of-squares refutability for the unit-weight knapsack system,
derived from `Psatz.refutableInDegree_subsetSumPoly_one_sub` at `I = ∅`. -/
private theorem refutableInDegree_subsetSumPoly_one_sub [Fintype ι] [LinearOrder F] {r : F} {d : ℕ}
    (h : RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)] ++
      boolAxioms ι F) d) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d := by
  rw [← Psatz.refutableInDegree_empty_iff, setOf_subsetSumPoly_boolAxioms] at h ⊢
  exact Psatz.refutableInDegree_subsetSumPoly_one_sub (I := ∅) (fun _ hf => False.elim hf) h

private lemma C_inv_neg_mul_C {a : F} (ha : a ≠ 0) :
    (C (-a)⁻¹ : MvPolynomial ι F) * C a = -1 := by
  rw [← map_mul, inv_neg, neg_mul, inv_mul_cancel₀ ha, map_neg, map_one]

/-- **Degree-`2` refutation for `r < 0`** ([Grigoriev, p. 5][Grigoriev2001Knapsack]):
`(-r)⁻¹ * ((r - ∑ Xᵢ) - ∑ (Xᵢ² - Xᵢ) + ∑ Xᵢ²) = -1`. -/
theorem refutableInDegree_two_subsetSumPoly_one_of_lt_zero [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F} (hr : r < 0) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 2 := by
  rw [← Psatz.refutableInDegree_empty_iff, ← Psatz.neg_one_mem_cone_iff]
  refine (?_ : _ = (-1 : MvPolynomial ι F)) ▸
    (Psatz.smul_mem_cone (inv_nonneg.2 (neg_nonneg.2 hr.le)) <|
      Psatz.add_mem_cone
        (Psatz.mul_mem_cone_of_mem_E (h := 1) (g := subsetSumPoly (fun _ : ι => (1 : F)) r)
          (by simp) (by total_degree [totalDegree_subsetSumPoly_le]))
        (Psatz.sum_mem_cone univ fun i _ => Psatz.add_mem_cone
          (Psatz.mul_mem_cone_of_mem_E (h := -1)
            (List.mem_append_right _ (boolAxiom_mem_boolAxioms i))
            (by total_degree [totalDegree_boolAxiom_le]))
          (Psatz.sq_mem_cone (Nat.mul_le_mul_left 2 (totalDegree_X_le i)))))
  simp only [smul_eq_C_mul, subsetSumPoly, boolAxiom, map_one, one_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  linear_combination C_inv_neg_mul_C (ι := ι) hr.ne

/-- **Degree-`2` refutation for `n < r`** ([Grigoriev, p. 5][Grigoriev2001Knapsack]), obtained from
the `r < 0` refutation by the symmetry `Xᵢ ↦ 1 - Xᵢ`. -/
theorem refutableInDegree_two_subsetSumPoly_one_of_card_lt [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F}
    (hr : (Fintype.card ι : F) < r) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 2 :=
  refutableInDegree_subsetSumPoly_one_sub
    (refutableInDegree_two_subsetSumPoly_one_of_lt_zero (sub_neg.2 hr))

/-- For `n ≥ 1` and any `r`, there is no degree-`1` sum-of-squares refutation (the fractional
point `xᵢ = r / n` gives a degree-`1` pseudo-expectation). -/
private theorem not_refutableInDegree_one_subsetSumPoly_one [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ¬ RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 1 :=
  (Psatz.PseudoExpectation.ofEval (I := ∅) (d := 1) (fun _ : ι => r / (Fintype.card ι : F))
    (fun _ => False.elim) fun f hf q hq => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain rfl := List.mem_singleton.1 hf
        simp [subsetSumPoly, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero (R := F).2 Fintype.card_ne_zero)]
      · rw [Psatz.eq_zero_of_totalDegree_mul_le_one
            (setOf_mem_boolAxioms (σ := ι) (R := F) ▸ hf) hq,
          map_zero]).sos.not_refutableInDegree

/-- **Exact sum-of-squares degree outside `[0, n]`:** for `n ≥ 1` and `r < 0` or `n < r`, the
unit-weight `0/1` knapsack system has a sum-of-squares refutation of degree at most `d` if and only
if `2 ≤ d`. The degree-`2` upper bound is [Grigoriev, p. 5][Grigoriev2001Knapsack]; the matching
degree-`1` impossibility (via the fractional point `xᵢ = r / n`) is an additional library result
proved here. -/
theorem refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F]
    {r : F} (hr : r < 0 ∨ (Fintype.card ι : F) < r) {d : ℕ} :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d ↔ 2 ≤ d :=
  ⟨fun h => by_contra fun hd => not_refutableInDegree_one_subsetSumPoly_one r (h.mono (by omega)),
    fun hd => hr.elim (fun h => (refutableInDegree_two_subsetSumPoly_one_of_lt_zero h).mono hd)
      (fun h => (refutableInDegree_two_subsetSumPoly_one_of_card_lt h).mono hd)⟩

private lemma totalDegree_descPochhammer_sum_X_le [Fintype ι] :
    ∀ m : ℕ, ((descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i)).totalDegree ≤ m
  | 0 => by simp
  | m + 1 => by
    have := totalDegree_descPochhammer_sum_X_le m
    rw [descPochhammer_succ_eval, ← C_eq_natCast]
    total_degree

/-- `(r)_m - (∑ Xᵢ)_m` is a multiple of `subsetSumPoly (fun _ => 1) r` of total degree at most
`m`. -/
private lemma exists_mul_subsetSumPoly_eq_descPochhammer_sub [Fintype ι] (r : F) :
    ∀ m : ℕ, ∃ q : MvPolynomial ι F,
      q * subsetSumPoly (fun _ : ι => (1 : F)) r =
        C ((descPochhammer F m).eval r) -
          (descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i) ∧
      (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ m
  | 0 => ⟨0, by simp, by simp⟩
  | m + 1 => by
    obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_descPochhammer_sub r m
    refine ⟨q * ((∑ i : ι, X i) - (m : MvPolynomial ι F)) + C ((descPochhammer F m).eval r), ?_, ?_⟩
    · rw [add_mul, mul_right_comm, hq]
      simp only [subsetSumPoly, descPochhammer_succ_eval, map_one, one_mul, map_mul, map_sub,
        map_natCast]
      ring
    · rw [add_mul, mul_right_comm, ← C_eq_natCast]
      total_degree [totalDegree_subsetSumPoly_le]

private lemma totalDegree_prod_X_le {T : Finset ι} :
    (∏ i ∈ T, (X i : MvPolynomial ι F)).totalDegree ≤ T.card :=
  (totalDegree_finsetProd_le_card_mul fun i _ => totalDegree_X_le i).trans_eq (mul_one _)

/-- By the Combinatorial Nullstellensatz on `{0, 1} ^ ι`, for any `1 ≤ p`,
`(∑ Xᵢ)_m - m! * ∑_{|T|=m} (∏_{i ∈ T} Xᵢ) ^ p` is a Boolean-axiom combination of degree at most
`p * m` (`p = 2` for equations-only `SOS`, `p = 1` for box-inequality `Psatz`). -/
private lemma exists_boolAxiom_linComb_descPochhammer_sub [Fintype ι] {p : ℕ} (hp : 1 ≤ p)
    (m : ℕ) :
    ∃ b : ι → MvPolynomial ι F,
      (∀ i, (b i * boolAxiom i).totalDegree ≤ p * m) ∧
      (descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i) -
        C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, X i) ^ p =
        ∑ i : ι, b i * boolAxiom i := by
  classical
  let g : MvPolynomial ι F := (descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i) -
    C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, X i) ^ p
  have hG (z : ι → F) (hz : ∀ i, z i ∈ ({0, 1} : Finset F)) : eval z g = 0 := by
    let A := Finset.univ.filter fun i => z i = 1
    have hz_mem (i : ι) : z i = 0 ∨ z i = 1 := by simpa using hz i
    have hz0 {i} (hi : i ∉ A) : z i = 0 := (hz_mem i).resolve_right (by simpa [A] using hi)
    have hsum : ∑ i : ι, z i = (A.card : F) := by
      rw [← sum_subset (subset_univ A) fun _ _ => hz0,
        sum_congr rfl fun _ hi => (mem_filter.1 hi).2]
      simp [A]
    have hpow : ∑ T ∈ univ.powersetCard m, (∏ i ∈ T, z i) ^ p = (A.card.choose m : F) := by
      rw [← card_powersetCard, ← sum_subset (powersetCard_mono (subset_univ A)) fun T hT hTA =>
          let ⟨i, hiT, hiA⟩ :=
            not_subset.1 fun h => hTA (mem_powersetCard.2 ⟨h, (mem_powersetCard.1 hT).2⟩)
          by rw [prod_eq_zero hiT (hz0 hiA), zero_pow (by omega)],
        sum_congr rfl fun T hT => by
          rw [prod_eq_one fun _ hi => (mem_filter.1 ((mem_powersetCard.1 hT).1 hi)).2, one_pow]]
      simp
    simp only [g, map_sub, map_mul, eval_C, map_sum, map_pow, map_prod, ← Polynomial.eval_map_apply,
      descPochhammer_map, eval_X, hsum, descPochhammer_eval_eq_descFactorial, hpow, ← Nat.cast_mul,
      ← Nat.descFactorial_eq_factorial_mul_choose, sub_self]
  obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset F)) (fun _ => Finset.insert_nonempty _ _) g hG
  have hprod (i : ι) : ∏ r ∈ ({0, 1} : Finset F), (X i - C r : MvPolynomial ι F) = boolAxiom i := by
    rw [Finset.prod_pair zero_ne_one, boolAxiom, C_0, C_1, sub_zero, mul_sub_one, sq]
  simp only [hprod] at hb hbeq
  have hgdeg : g.totalDegree ≤ p * m := totalDegree_sub_le
    ((totalDegree_descPochhammer_sum_X_le m).trans (Nat.le_mul_of_pos_left m hp)) <|
    (totalDegree_C_mul_le _ _).trans <| totalDegree_finsetSum_le fun T hT =>
      totalDegree_pow_le ((mem_powersetCard.1 hT).2 ▸ totalDegree_prod_X_le)
  exact ⟨b, fun i => mul_comm (boolAxiom i) (b i) ▸ (hb i).trans hgdeg,
    by simpa [g, Finsupp.linearCombination_apply, Finsupp.sum_fintype, smul_eq_mul] using hbeq⟩

private lemma bounds_of_lt_succ_min [LinearOrder F] [IsStrictOrderedRing F] {n j : ℕ} {r : F}
    (hj : j < n) (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    ((min j (n - 1 - j) : ℕ) : F) < r ∧ r < (n : F) - ((min j (n - 1 - j) : ℕ) : F) := by
  have h : ((min j (n - 1 - j) : ℕ) : F) + (j : F) + 1 ≤ (n : F) := by
    exact_mod_cast (by omega : min j (n - 1 - j) + j + 1 ≤ n)
  exact ⟨lt_of_le_of_lt (Nat.cast_le.2 (min_le_left _ _)) hr₁, by linarith⟩

/-- Unified falling-factorial Positivstellensatz refutation of degree
`p * (min j (n - 1 - j) + 2)` for `j < r < j + 1`, shared between equations-only `SOS` (`p = 2`,
[Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4][LeePrakashDeWolfYuen2016]) and
box-inequality `Psatz` (`p = 1`). -/
private theorem Psatz.refutableInDegree_descPochhammer_min [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F]
    {I : Set (MvPolynomial ι F)} (hI : ∀ f ∈ I, flipAlgHom f ∈ I)
    {p : ℕ} (hp : 1 ≤ p)
    (hterm : ∀ {m : ℕ} {E : Set (MvPolynomial ι F)} {T : Finset ι},
      T.card = m → (∏ i ∈ T, (X i : MvPolynomial ι F)) ^ p ∈ Psatz.cone I E (p * m))
    {j : ℕ} (hj : j < Fintype.card ι) {r : F} (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    Psatz.RefutableInDegree I
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F))
      (p * (min j (Fintype.card ι - 1 - j) + 2)) := by
  classical
  have hbuild {m : ℕ} {s : F} (hs₁ : (m : F) < s) (hs₂ : s < (m + 1 : F)) :
      Psatz.RefutableInDegree I
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) s) (Psatz.booleanAxioms ι F))
        (p * (m + 2)) := by
    rw [← Psatz.neg_one_mem_cone_iff]
    have hneg : (descPochhammer F (m + 2)).eval s < 0 := descPochhammer_succ_eval (m + 1) s ▸
      mul_neg_of_pos_of_neg (descPochhammer_pos (by linarith [Nat.cast_add_one (R := F) m]))
        (by linarith [Nat.cast_add_one (R := F) m])
    obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_descPochhammer_sub (ι := ι) s (m + 2)
    obtain ⟨b, hbdeg, hb⟩ :=
      exists_boolAxiom_linComb_descPochhammer_sub (ι := ι) (F := F) hp (m + 2)
    refine (?_ : _ = (-1 : MvPolynomial ι F)) ▸
      (Psatz.smul_mem_cone (inv_pos.2 (neg_pos.2 hneg)).le <|
        Psatz.add_mem_cone (Psatz.add_mem_cone
          (Psatz.mul_mem_cone_of_mem_E (Set.mem_insert _ _)
            (hqdeg.trans (Nat.le_mul_of_pos_left _ hp)))
          (Psatz.sum_mem_cone univ fun i _ => Psatz.mul_mem_cone_of_mem_E (g := boolAxiom i)
            (Set.mem_insert_of_mem _ (Psatz.X_sq_sub_X_mem_booleanAxioms i)) (hbdeg i)))
          (Psatz.smul_mem_cone (Nat.cast_nonneg (m + 2).factorial) <|
            Psatz.sum_mem_cone (univ.powersetCard (m + 2)) fun _ hT =>
              hterm (mem_powersetCard.1 hT).2))
    simp only [smul_eq_C_mul, hq, ← hb]
    linear_combination C_inv_neg_mul_C (ι := ι) hneg.ne
  rcases le_total j (Fintype.card ι - 1 - j) with hjk | hjk
  · simpa [min_eq_left hjk] using hbuild hr₁ hr₂
  · have hF : ((Fintype.card ι - 1 - j : ℕ) : F) + (j : F) + 1 = (Fintype.card ι : F) := by
      exact_mod_cast (by omega : Fintype.card ι - 1 - j + j + 1 = Fintype.card ι)
    simpa [min_eq_right hjk] using
      Psatz.refutableInDegree_subsetSumPoly_one_sub hI (hbuild (by linarith) (by linarith))

/-- **Exact sum-of-squares degree threshold inside `(0, n)`:** over any strictly ordered field `F`,
for `j < n` and `j < r < j + 1`, letting `k = min j (n - 1 - j)`, the unit-weight `0/1` knapsack
system `X₁ + … + Xₙ = r` has a sum-of-squares refutation of degree at most `d` if and only if
`min (2 * k + 4) (n + 1) ≤ d`. The lower-bound direction is
[Grigoriev, Theorem (i) and Remark 0.8, p. 5][Grigoriev2001Knapsack]; the matching degree-`2k + 4`
falling-factorial sum-of-squares upper bound is
[Lee, Prakash, de Wolf and Yuen, Section 4.1, Theorem 4.3 and Lemma 4.4, pp. 17:17–17:18]
[LeePrakashDeWolfYuen2016], which combined with reflection (`Xᵢ ↦ 1 - Xᵢ`) for the upper half
`j > n - 1 - j` and degree-`(n + 1)` Nullstellensatz completeness yields the exact `iff`. -/
theorem refutableInDegree_subsetSumPoly_one_iff_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} (hj : j < Fintype.card ι)
    {r : F} (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) {d : ℕ} :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d ↔
      min (2 * min j (Fintype.card ι - 1 - j) + 4) (Fintype.card ι + 1) ≤ d :=
  ⟨fun h => by_contra fun hd =>
      let ⟨hk₁, hk₂⟩ := bounds_of_lt_succ_min hj hr₁ hr₂
      not_refutableInDegree_subsetSumPoly_one hk₁ hk₂ (by omega) h,
    fun hd => (le_or_gt (2 * min j (Fintype.card ι - 1 - j) + 4) (Fintype.card ι + 1)).elim
      (fun hle => (Psatz.refutableInDegree_empty_iff.1 <|
        setOf_subsetSumPoly_boolAxioms (ι := ι) r ▸
          Psatz.refutableInDegree_descPochhammer_min (ι := ι) (fun _ => False.elim)
            (by omega : 1 ≤ 2)
            (fun hT => Psatz.sq_mem_cone (Nat.mul_le_mul_left 2 (hT ▸ totalDegree_prod_X_le)))
            hj hr₁ hr₂).mono (by omega))
      fun hgt => (RefutableInDegree.of_ns <|
        NS.refutableInDegree_of_forall_not_isBoolSolution (D := 1)
          (by simpa using totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) r) fun x hx => by
            rw [isBoolSolution_subsetSumPoly_one_iff] at hx
            exact absurd (Nat.cast_lt.1 (hx ▸ hr₁))
              (not_lt.2 (Nat.lt_succ_iff.1 (Nat.cast_lt.1 (by exact_mod_cast hx ▸ hr₂))))).mono
        (by omega)⟩

end UpperBounds

section BoxInequalities

variable {ι F : Type*} [Field F]

private lemma totalDegree_eq_one_of_mem_boxIneqs {f : MvPolynomial ι F}
    (hf : f ∈ Psatz.boxIneqs ι F) : f.totalDegree = 1 :=
  (Psatz.mem_boxIneqs.mp hf).elim (fun ⟨i, hi⟩ => hi ▸ totalDegree_X i)
    (fun ⟨i, hi⟩ => hi ▸ totalDegree_one_sub_X i)

private lemma knapsackLinearMap_prod_X_mul_prod_one_sub_X [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) {A B : Finset ι} (hAB : Disjoint A B) :
    knapsackLinearMap r ((∏ i ∈ A, X i) * ∏ j ∈ B, (1 - X j)) =
      (descPochhammer F A.card).eval r * (descPochhammer F B.card).eval ((Fintype.card ι : F) - r) /
        (descPochhammer F (A.card + B.card)).eval (Fintype.card ι : F) := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.prod_empty, mul_one,
      show (∏ i ∈ A, (X i : MvPolynomial ι F)) = monomial (Finsupp.indicator A fun _ _ => 1) 1 by
        simpa using MvPolynomial.prod_X_pow (R := F) (fun _ : ι => 1) A,
      knapsackLinearMap_monomial,
      show (Finsupp.indicator A fun _ _ => (1 : ℕ)).support = A from
        Finset.ext fun _ => by simp [Finsupp.indicator_apply]]
    simp [knapsackMoment]
  | insert b B hb ih =>
    have hbA : b ∉ A := Finset.disjoint_right.1 hAB (mem_insert_self b B)
    rw [Finset.prod_insert hb, sub_mul, one_mul, mul_sub, ← mul_assoc,
      mul_comm (∏ i ∈ A, (X i : MvPolynomial ι F)) (X b), ← Finset.prod_insert hbA, map_sub,
      ih (hAB.mono_right (subset_insert b B)),
      ih (Finset.disjoint_insert_left.2 ⟨hb, hAB.mono_right (subset_insert b B)⟩),
      card_insert_of_notMem hbA, card_insert_of_notMem hb]
    exact descPochhammer_diff_step r (by
      linarith [card_union_of_disjoint hAB, card_insert_of_notMem hb,
        card_le_univ (A ∪ insert b B)])

private lemma boxIneqs_split {S : Finset (MvPolynomial ι F)} (hS : ↑S ⊆ Psatz.boxIneqs ι F) :
    ∃ A B : Finset ι, (∀ i ∈ A, (X i : MvPolynomial ι F) ∈ S) ∧
      (∀ j ∈ B, (1 - X j : MvPolynomial ι F) ∈ S) ∧
      S.card = A.card + B.card ∧ ∏ f ∈ S, f = (∏ i ∈ A, X i) * ∏ j ∈ B, (1 - X j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, rfl, by simp⟩
  | insert f S hf ih =>
    obtain ⟨A, B, hA, hB, hcard, hprod⟩ := ih fun _ hg => hS (mem_insert_of_mem hg)
    rcases Psatz.mem_boxIneqs.mp (hS (mem_insert_self f S)) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i ∉ A := fun h => hf (hA i h)
      exact ⟨insert i A, B,
        (forall_mem_insert _ _ _).2 ⟨mem_insert_self _ _, fun _ hj => mem_insert_of_mem (hA _ hj)⟩,
        fun _ hj => mem_insert_of_mem (hB _ hj),
        by rw [card_insert_of_notMem hf, card_insert_of_notMem hi, hcard, add_right_comm],
        by rw [prod_insert hf, prod_insert hi, hprod, mul_assoc]⟩
    · have hi : i ∉ B := fun h => hf (hB i h)
      exact ⟨A, insert i B, fun _ hj => mem_insert_of_mem (hA _ hj),
        (forall_mem_insert _ _ _).2 ⟨mem_insert_self _ _, fun _ hj => mem_insert_of_mem (hB _ hj)⟩,
        by rw [card_insert_of_notMem hf, card_insert_of_notMem hi, hcard, add_assoc],
        by rw [prod_insert hf, prod_insert hi, hprod, mul_left_comm]⟩

private lemma map_mul_box_prod_pow_two [Fintype ι] (r : F)
    (S : Finset (MvPolynomial ι F)) (hS : ↑S ⊆ Psatz.boxIneqs ι F)
    (q : MvPolynomial ι F) :
    knapsackLinearMap r (q * (∏ f ∈ S, f) ^ 2) =
      knapsackLinearMap r (q * ∏ f ∈ S, f) := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | insert f S hf ih =>
    rw [prod_insert hf, mul_pow, ← mul_assoc, ih (fun _ hp => hS (mem_insert_of_mem hp)),
      mul_assoc, ← sub_eq_zero, ← map_sub]
    rcases Psatz.mem_boxIneqs.mp (hS (Finset.mem_insert_self f S)) with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      (convert knapsackLinearMap_mul_boolAxiom r (q * ∏ g ∈ S, g) i using 2
       rw [boolAxiom]
       ring)

private lemma knapsackLinearMap_boxProd_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    {S : Finset (MvPolynomial ι F)} (hS : ↑S ⊆ Psatz.boxIneqs ι F) (hd : S.card ≤ k + 1) :
    0 ≤ knapsackLinearMap r (∏ f ∈ S, f) := by
  classical
  obtain ⟨A, B, _, _, hcard, hprod⟩ := boxIneqs_split hS
  rw [hprod]
  by_cases hAB : Disjoint A B
  · exact knapsackLinearMap_prod_X_mul_prod_one_sub_X r hAB ▸
      cond_prefactor_nonneg hr₁ hr₂ (by omega) (by omega)
        (by linarith [two_mul_lt_card_of_bounds hr₁ hr₂])
  · obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hAB
    rw [← Finset.mul_prod_erase A (fun j => (X j : MvPolynomial ι F)) hiA,
      ← Finset.mul_prod_erase B (fun j => (1 - X j : MvPolynomial ι F)) hiB,
      show (_ * _) * (_ * _) =
          -((∏ j ∈ A.erase i, X j) * ∏ j ∈ B.erase i, (1 - X j)) * boolAxiom i by
        rw [boolAxiom]
        ring,
      knapsackLinearMap_mul_boolAxiom]

private lemma knapsackLinearMap_sq_mul_boxProd_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (s : MvPolynomial ι F) {S : Finset (MvPolynomial ι F)} (hS : ↑S ⊆ Psatz.boxIneqs ι F)
    (hdeg : 2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ k + 1) :
    0 ≤ knapsackLinearMap r (s ^ 2 * ∏ f ∈ S, f) := by
  have hSdeg : ∑ f ∈ S, f.totalDegree = S.card := by
    simpa using Finset.sum_congr rfl fun f hf => totalDegree_eq_one_of_mem_boxIneqs (hS hf)
  rw [hSdeg] at hdeg
  have hn := two_mul_lt_card_of_bounds hr₁ hr₂
  by_cases hbudget : 2 * (s.totalDegree + S.card) ≤ Fintype.card ι
  · rw [← map_mul_box_prod_pow_two r S hS, ← mul_pow]
    have : (s * ∏ f ∈ S, f).totalDegree ≤ s.totalDegree + S.card := by
      total_degree [fun f (hf : f ∈ S) => (totalDegree_eq_one_of_mem_boxIneqs (hS hf)).le]
    exact knapsackLinearMap_sq_nonneg hr₁ hr₂ _ (by lia)
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by lia : s.totalDegree = 0), ← map_pow,
      C_mul', map_smul, smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (knapsackLinearMap_boxProd_nonneg hr₁ hr₂ hS (by lia))

/-- **Grigoriev's permutation-symmetric pseudo-expectation for the `0/1` box-inequality knapsack
system**: over any strictly ordered field `F`, for `k : ℕ` with `k < r < n - k` and `d ≤ k + 1`,
the linear functional of `SOS.knapsackPseudoExpectation` is also a `Psatz.PseudoExpectation` for
the `0/1` box inequalities `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0` together with `X₁ + … + Xₙ = r` and
`Xᵢ² - Xᵢ = 0`. This is an additional library result built on [Grigoriev, Section 1, mapping `B`
and Lemmas 1.3–1.4, p. 7][Grigoriev2001Knapsack]. -/
noncomputable def Psatz.knapsackPseudoExpectation [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) (hd : d ≤ k + 1) :
    Psatz.PseudoExpectation (Psatz.boxIneqs ι F)
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d where
  toLinearMap := knapsackLinearMap r
  map_one := knapsackLinearMap_one r
  map_sq_mul_prod_nonneg S s hS hdeg :=
    knapsackLinearMap_sq_mul_boxProd_nonneg hr₁ hr₂ s hS (hdeg.trans hd)
  map_mul_eq_zero g hg q hq := by
    have : Nonempty ι := nonempty_of_bounds hr₁ hr₂
    have h2k : 2 * k < Fintype.card ι := two_mul_lt_card_of_bounds hr₁ hr₂
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact knapsackLinearMap_mul_subsetSumPoly_one r q (hq.trans (by omega))
    · obtain ⟨i, rfl⟩ := Psatz.mem_booleanAxioms.mp hg
      exact knapsackLinearMap_mul_boolAxiom r q i

/-- `Psatz.knapsackPseudoExpectation` evaluates each monomial `c * X^m` using only `#m.support`:
`c * (∏ j < #m.support, (r - j)) / (∏ j < #m.support, (n - j))`. -/
theorem Psatz.knapsackPseudoExpectation_monomial [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) (hd : d ≤ k + 1)
    (m : ι →₀ ℕ) (c : F) :
    (Psatz.knapsackPseudoExpectation (ι := ι) hr₁ hr₂ hd).toLinearMap (monomial m c) =
      c * ((∏ j ∈ Finset.range m.support.card, (r - j)) /
        ∏ j ∈ Finset.range m.support.card, ((Fintype.card ι : F) - j)) := by
  rw [Psatz.knapsackPseudoExpectation, knapsackLinearMap_monomial, knapsackMoment,
    descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range]

/-- **Knapsack Positivstellensatz degree lower bound with `0/1` box inequalities**: over any
strictly ordered field `F`, for `k : ℕ` with `k < r < n - k`, the unit-weight `0/1` knapsack
system `X₁ + … + Xₙ = r` with the box inequalities `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0` and Boolean axioms
`Xᵢ² - Xᵢ = 0` has no Positivstellensatz refutation of degree at most `k + 1`. This is an
additional library result. It uses Boolean idempotence to apply the squares-only
positivity theorem and evaluates the remaining constant-square case by forward differences. -/
theorem Psatz.not_refutableInDegree_subsetSumPoly_one [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) (hd : d ≤ k + 1) :
    ¬ Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d :=
  (Psatz.knapsackPseudoExpectation hr₁ hr₂ hd).not_refutableInDegree

private lemma flipAlgHom_mem_boxIneqs {f : MvPolynomial ι F} (hf : f ∈ Psatz.boxIneqs ι F) :
    flipAlgHom f ∈ Psatz.boxIneqs ι F :=
  (Psatz.mem_boxIneqs.mp hf).elim
    (fun ⟨i, hi⟩ => by simpa [← hi, flipAlgHom] using Psatz.one_sub_X_mem_boxIneqs (R := F) i)
    (fun ⟨i, hi⟩ => by simpa [← hi, flipAlgHom] using Psatz.X_mem_boxIneqs (R := F) i)

/-- For `n ≥ 1` and any `r`, there is no degree-`0` box-inequality Positivstellensatz refutation. -/
private theorem Psatz.not_refutableInDegree_zero_subsetSumPoly_one [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ¬ Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) 0 :=
  (Psatz.PseudoExpectation.ofEval (d := 0) (0 : ι → F)
    (fun _ hf => by rcases Psatz.mem_boxIneqs.mp hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
    fun _ hg q hq => by
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · rw [show q = 0 from by_contra fun hne => by
          linarith [totalDegree_mul_of_isDomain hne (subsetSumPoly_one_ne_zero r),
            totalDegree_subsetSumPoly_one (ι := ι) r], zero_mul, map_zero]
      · rw [Psatz.eq_zero_of_totalDegree_mul_le_one hg (hq.trans (by omega)),
          map_zero]).not_refutableInDegree

/-- Degree-`1` box-inequality Positivstellensatz refutation for `r < 0`:
`(-r)⁻¹ * ((r - ∑ Xᵢ) + ∑ Xᵢ) = -1`. -/
private theorem Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F} (hr : r < 0) :
    Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) 1 := by
  rw [← Psatz.neg_one_mem_cone_iff]
  refine (?_ : _ = (-1 : MvPolynomial ι F)) ▸
    (Psatz.smul_mem_cone (inv_nonneg.2 (neg_nonneg.2 hr.le)) <|
      Psatz.add_mem_cone
        (Psatz.mul_mem_cone_of_mem_E (h := 1) (Set.mem_insert _ _)
          (by total_degree [totalDegree_subsetSumPoly_le]))
        (Psatz.sum_mem_cone univ fun i _ =>
          Psatz.mem_cone_of_mem_I (Psatz.X_mem_boxIneqs i) (totalDegree_X_le i)))
  simp only [smul_eq_C_mul, subsetSumPoly, map_one, one_mul]
  linear_combination C_inv_neg_mul_C (ι := ι) hr.ne

/-- **Exact `0/1` box-inequality Positivstellensatz degree outside `[0, n]`:** for `n ≥ 1` and
`r < 0` or `n < r`, the unit-weight `0/1` knapsack system with `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0` has a
Positivstellensatz refutation of degree at most `d` if and only if `1 ≤ d`. This is an additional
library result proved directly here (halving the equations-only degree `2` of
`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`). -/
theorem Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt [Fintype ι]
    [Nonempty ι] [LinearOrder F] [IsStrictOrderedRing F]
    {r : F} (hr : r < 0 ∨ (Fintype.card ι : F) < r) {d : ℕ} :
    Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d ↔ 1 ≤ d :=
  ⟨fun h => by_contra fun hd => Psatz.not_refutableInDegree_zero_subsetSumPoly_one r
      (h.mono Set.Subset.rfl Set.Subset.rfl (by omega)),
    fun hd => hr.elim
      (fun h => (Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero h).mono
        Set.Subset.rfl Set.Subset.rfl hd)
      (fun h => (Psatz.refutableInDegree_subsetSumPoly_one_sub (fun _ => flipAlgHom_mem_boxIneqs)
        (Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero (sub_neg.mpr h))).mono
        Set.Subset.rfl Set.Subset.rfl hd)⟩

/-- **Exact `0/1` box-inequality Positivstellensatz degree threshold inside `(0, n)`:** over any
strictly ordered field `F`, for `j < n` and `j < r < j + 1`, letting `k = min j (n - 1 - j)`, the
unit-weight `0/1` knapsack system `X₁ + … + Xₙ = r` with box inequalities `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0`
and Boolean axioms `Xᵢ² - Xᵢ = 0` has a Positivstellensatz refutation of degree at most `d` if and
only if `k + 2 ≤ d`. This is a library-original result whose upper bound adapts
[Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4][LeePrakashDeWolfYuen2016] using box
factors directly in place of squares, halving the equations-only interior degree `2 * k + 4` of
`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ` whenever `2 * k + 4 ≤ n + 1`. -/
theorem Psatz.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} (hj : j < Fintype.card ι)
    {r : F} (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) {d : ℕ} :
    Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d ↔
      min j (Fintype.card ι - 1 - j) + 2 ≤ d :=
  ⟨fun h => by_contra fun hd =>
      let ⟨hk₁, hk₂⟩ := bounds_of_lt_succ_min hj hr₁ hr₂
      Psatz.not_refutableInDegree_subsetSumPoly_one hk₁ hk₂ (by omega) h,
    fun hd => (Psatz.refutableInDegree_descPochhammer_min (fun _ => flipAlgHom_mem_boxIneqs) le_rfl
      (fun {m _ T} hT => by
        simpa [hT] using Psatz.prod_mem_cone T (fun _ => 1) fun i _ =>
          Psatz.mem_cone_of_mem_I (Psatz.X_mem_boxIneqs i) (totalDegree_X_le i))
      hj hr₁ hr₂).mono Set.Subset.rfl Set.Subset.rfl (by omega)⟩

end BoxInequalities

end Cslib.Logic.PL.SOS
