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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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

private lemma knapsackMoment_zero (n : ℕ) (r : F) : knapsackMoment n r 0 = 1 := by
  simp [knapsackMoment]

private lemma knapsackMoment_succ {n s : ℕ} (r : F) :
    knapsackMoment n r (s + 1) = knapsackMoment n r s * ((r - s) / ((n : F) - s)) := by
  simp only [knapsackMoment, descPochhammer_succ_eval]
  rw [div_mul_div_comm]

private lemma knapsackMoment_recurrence [LinearOrder F] [IsStrictOrderedRing F]
    {n s : ℕ} (r : F) (hs : s < n) :
    ((n - s : ℕ) : F) * knapsackMoment n r (s + 1) = (r - s) * knapsackMoment n r s := by
  rw [knapsackMoment_succ r, Nat.cast_sub hs.le]
  have hne : (n : F) - (s : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 hs).ne'
  field_simp [hne]

/-- Alternating forward difference `∑_{j=0}^k (-1)^j C(k, j) M(a + j)` evaluates to
`(r)_a (n - r)_k / (n)_{a + k}` whenever `a + k ≤ n`. -/
private lemma knapsackMoment_forward_diff [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (r : F) :
    ∀ k a : ℕ, a + k ≤ n →
      ∑ j ∈ range (k + 1), (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + j) =
        (descPochhammer F a).eval r * (descPochhammer F k).eval ((n : F) - r) /
          (descPochhammer F (a + k)).eval (n : F)
  | 0, a, h => by simp [knapsackMoment]
  | k + 1, a, h => by
    have hstep :
        ∑ j ∈ range (k + 2),
            (-1 : F) ^ j * (Nat.choose (k + 1) j : F) * knapsackMoment n r (a + j) =
          (∑ j ∈ range (k + 1),
              (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + j)) -
            ∑ j ∈ range (k + 1),
              (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + 1 + j) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ' _ k,
        Finset.sum_range_succ _ k]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
        add_zero, Nat.choose_succ_succ, Nat.cast_add]
      have hmid :
          ∑ x ∈ range k,
              (-1 : F) ^ (x + 1) * ((Nat.choose k x : F) + (Nat.choose k (x + 1) : F)) *
                knapsackMoment n r (a + (x + 1)) =
            (∑ x ∈ range k,
                (-1 : F) ^ (x + 1) * (Nat.choose k (x + 1) : F) *
                  knapsackMoment n r (a + (x + 1))) -
              ∑ x ∈ range k,
                (-1 : F) ^ x * (Nat.choose k x : F) *
                  knapsackMoment n r (a + 1 + x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show a + (x + 1) = a + 1 + x by omega, pow_succ]
        ring
      rw [hmid, show a + (k + 1) = a + 1 + k by omega, pow_succ]
      ring
    rw [hstep, knapsackMoment_forward_diff r k a (by omega),
      knapsackMoment_forward_diff r k (a + 1) (by omega)]
    have h1 : (descPochhammer F (a + k)).eval (n : F) ≠ 0 :=
      (descPochhammer_pos (by
        have : ((a + k : ℕ) : F) ≤ (n : F) := Nat.cast_le.2 (by omega)
        linarith)).ne'
    have h2 : (n : F) - ((a + k : ℕ) : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 (by omega)).ne'
    rw [show a + 1 + k = a + k + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
      descPochhammer_succ_eval (a + k) (n : F), descPochhammer_succ_eval a r,
      descPochhammer_succ_eval k ((n : F) - r)]
    field_simp [h1, h2]
    push_cast
    ring

end KnapsackMoment

section LinearFunctional

variable {ι F : Type*} [Field F]

private lemma support_card_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree := by
  change m.support.card ≤ ∑ i ∈ m.support, m i
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))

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
  rw [← C_1, ← monomial_zero', knapsackLinearMap_monomial]
  simp [knapsackMoment_zero]

private lemma knapsackLinearMap_mul_boolAxiom (r : F) (q : MvPolynomial ι F) (i : ι) :
    knapsackLinearMap r (q * boolAxiom i) = 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    have h1 : monomial m c * (X i : MvPolynomial ι F) ^ 2 =
        monomial (m + Finsupp.single i 2) c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have h2 : monomial m c * (X i : MvPolynomial ι F) =
        monomial (m + Finsupp.single i 1) c := by
      rw [X, monomial_mul_monomial, mul_one]
    rw [boolAxiom, mul_sub, h1, h2, map_sub, knapsackLinearMap_monomial,
      knapsackLinearMap_monomial]
    have hsupp : (m + Finsupp.single i 2).support = (m + Finsupp.single i 1).support := by
      ext j
      simp [Finsupp.mem_support_iff, Finsupp.single_apply]
    rw [hsupp, sub_self]
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, add_zero]

private lemma knapsackLinearMap_monomial_mul_subsetSumPoly_one [LinearOrder F]
    [IsStrictOrderedRing F] (r : F) (m : ι →₀ ℕ) (c : F)
    (hm : m.support.card < Fintype.card ι) :
    knapsackLinearMap r (monomial m c * subsetSumPoly (fun _ : ι => (1 : F)) r) = 0 := by
  classical
  rw [subsetSumPoly, mul_sub, mul_sum]
  simp only [map_one, one_mul, map_sub, map_sum]
  have hC : monomial m c * (C r : MvPolynomial ι F) = monomial m (c * r) := by
    rw [C_eq_smul_one, mul_smul_comm, mul_one, smul_monomial, smul_eq_mul, mul_comm]
  rw [hC, knapsackLinearMap_monomial]
  have hX (i : ι) :
      knapsackLinearMap r (monomial m c * X i) =
        c * knapsackMoment (Fintype.card ι) r (insert i m.support).card := by
    rw [X, monomial_mul_monomial, mul_one, knapsackLinearMap_monomial]
    have hs : (m + Finsupp.single i 1).support = insert i m.support := by
      ext j
      simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply, mem_insert]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hs]
  simp_rw [hX]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ m.support)]
  have h1 :
      ∑ i ∈ Finset.univ with i ∈ m.support,
          c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
        (m.support.card : F) * (c * knapsackMoment (Fintype.card ι) r m.support.card) := by
    have hcong :
        ∑ i ∈ Finset.univ with i ∈ m.support,
            c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
          ∑ _i ∈ m.support, c * knapsackMoment (Fintype.card ι) r m.support.card := by
      rw [show (Finset.univ.filter (· ∈ m.support)) = m.support by ext; simp]
      exact Finset.sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
    rw [hcong, Finset.sum_const, nsmul_eq_mul]
  have h2 :
      ∑ i ∈ Finset.univ with i ∉ m.support,
          c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
        ((Fintype.card ι - m.support.card : ℕ) : F) *
          (c * knapsackMoment (Fintype.card ι) r (m.support.card + 1)) := by
    have hcong :
        ∑ i ∈ Finset.univ with i ∉ m.support,
            c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
          ∑ _i ∈ Finset.univ \ m.support,
            c * knapsackMoment (Fintype.card ι) r (m.support.card + 1) := by
      rw [show (Finset.univ.filter (· ∉ m.support)) = Finset.univ \ m.support by ext; simp]
      exact Finset.sum_congr rfl fun i hi => by
        rw [card_insert_of_notMem (mem_sdiff.1 hi).2]
    rw [hcong, Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
  rw [h1, h2]
  linear_combination -c * knapsackMoment_recurrence r hm

private lemma totalDegree_subsetSumPoly_one [Nonempty ι] (r : F) :
    (subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree = 1 :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  totalDegree_subsetSumPoly (i₀ := i₀) one_ne_zero r

private lemma knapsackLinearMap_mul_subsetSumPoly_one [Nonempty ι] [LinearOrder F]
    [IsStrictOrderedRing F] (r : F) (q : MvPolynomial ι F)
    (hq : (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ Fintype.card ι) :
    knapsackLinearMap r (q * subsetSumPoly (fun _ : ι => (1 : F)) r) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hs0 : subsetSumPoly (fun _ : ι => (1 : F)) r ≠ 0 := by
    intro h
    have := totalDegree_subsetSumPoly_one (ι := ι) r
    rw [h, totalDegree_zero] at this
    omega
  have hdeg : q.totalDegree < Fintype.card ι := by
    rw [totalDegree_mul_of_isDomain hq0 hs0, totalDegree_subsetSumPoly_one] at hq
    omega
  rw [q.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  exact knapsackLinearMap_monomial_mul_subsetSumPoly_one r m (q.coeff m)
    ((support_card_le_degree m).trans_lt ((le_totalDegree hm).trans_lt hdeg))

end LinearFunctional

section HarmonicPSD

variable {ι F : Type*} [Field F]

/-- Multilinearized coefficients of a polynomial modulo `Xᵢ² - Xᵢ = 0`. -/
private noncomputable def mlCoeff [DecidableEq ι] (p : MvPolynomial ι F) (S : Finset ι) : F :=
  ∑ m ∈ p.support with m.support = S, p.coeff m

private lemma mlCoeff_eq_zero_of_totalDegree_lt [DecidableEq ι] (p : MvPolynomial ι F)
    {S : Finset ι} (hS : p.totalDegree < S.card) : mlCoeff p S = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  have ⟨hm1, hm2⟩ := mem_filter.1 hm
  subst hm2
  have := (support_card_le_degree m).trans (le_totalDegree hm1)
  omega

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
  have hsupp (m₁ m₂ : ι →₀ ℕ) : (m₁ + m₂).support = m₁.support ∪ m₂.support := by
    ext i
    simp only [Finsupp.mem_support_iff, add_apply, mem_union]
    omega
  calc
    knapsackLinearMap r (p * q)
      = knapsackLinearMap r ((∑ m₁ ∈ p.support, monomial m₁ (p.coeff m₁)) *
          ∑ m₂ ∈ q.support, monomial m₂ (q.coeff m₂)) := by rw [← p.as_sum, ← q.as_sum]
    _ = ∑ m₁ ∈ p.support, ∑ m₂ ∈ q.support,
          p.coeff m₁ * q.coeff m₂ *
            knapsackMoment (Fintype.card ι) r (m₁.support ∪ m₂.support).card := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_sum, monomial_mul_monomial, knapsackLinearMap_monomial, hsupp]
    _ = ∑ S : Finset ι, ∑ m₁ ∈ p.support with m₁.support = S,
          ∑ T : Finset ι, ∑ m₂ ∈ q.support with m₂.support = T,
            p.coeff m₁ * q.coeff m₂ * knapsackMoment (Fintype.card ι) r (S ∪ T).card := by
        rw [← Finset.sum_fiberwise p.support (fun m => m.support)]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun m₁ hm₁ => ?_
        rw [← Finset.sum_fiberwise q.support (fun m => m.support)]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
        rw [(mem_filter.1 hm₁).2, (mem_filter.1 hm₂).2]
    _ = knapsackBilin r (mlCoeff p) (mlCoeff q) := by
        sum_ring [knapsackBilin_apply, mlCoeff]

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
  have h1 (S : Finset ι) : ∑ i ∈ S, g (S.erase i) * φ S =
      ∑ i : ι, if i ∈ S then g (S.erase i) * φ S else 0 := by
    rw [← Finset.sum_filter]; simp
  have h2 (U : Finset ι) : ∑ i ∈ Finset.univ \ U, g U * φ (insert i U) =
      ∑ i : ι, if i ∉ U then g U * φ (insert i U) else 0 := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∉ U) = Finset.univ \ U by ext; simp]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.sum_filter]
  exact Finset.sum_nbij' (insert i ·) (·.erase i)
    (fun _ hU => by simp [mem_filter] at hU ⊢)
    (fun _ hS => by simp [mem_filter] at hS ⊢)
    (fun _ hU => erase_insert (mem_filter.1 hU).2)
    (fun _ hS => insert_erase (mem_filter.1 hS).2)
    (fun _ hU => by rw [erase_insert (mem_filter.1 hU).2])

/-- The knapsack relation `r • g - mulSumX g` is left-orthogonal to `h` whenever every pair of
supports `(S, T)` satisfies `|S ∪ T| < n`. -/
private lemma knapsackBilin_sub_mulSumX_left [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) (g h : Finset ι → F)
    (hdeg : ∀ S T : Finset ι, g S ≠ 0 → h T ≠ 0 → (S ∪ T).card < Fintype.card ι) :
    knapsackBilin r (r • g - mulSumX g) h = 0 := by
  rw [knapsackBilin_apply, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : h T = 0
  · simp [hT]
  let φ : Finset ι → F := fun S => knapsackMoment (Fintype.card ι) r (S ∪ T).card
  have hfactor :
      ∑ S : Finset ι, (r • g - mulSumX g) S * h T * φ S =
        h T * (∑ S : Finset ι, (r - (S.card : F)) * g S * φ S -
          ∑ S : Finset ι, upOp g S * φ S) := by
    sum_ring [Pi.sub_apply, Pi.smul_apply, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hfactor, sum_upOp_mul g φ, ← Finset.sum_sub_distrib]
  suffices hzero : ∑ U : Finset ι, ((r - (U.card : F)) * g U * φ U - g U * downOp φ U) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun U _ => ?_
  by_cases hU : g U = 0
  · simp [hU]
  have hlt : (U ∪ T).card < Fintype.card ι := hdeg U T hU hT
  have hsplit : downOp φ U =
      ((T \ U).card : F) * knapsackMoment (Fintype.card ι) r (U ∪ T).card +
        ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
          knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
    change ∑ i ∈ Finset.univ \ U, φ (insert i U) = _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ U) (· ∈ T),
      show (Finset.univ \ U).filter (· ∈ T) = T \ U by ext; simp [and_comm],
      show (Finset.univ \ U).filter (· ∉ T) = Finset.univ \ (U ∪ T) by ext; simp [not_or]]
    have hs1 : ∑ i ∈ T \ U, φ (insert i U) = ((T \ U).card : F) * φ U := by
      have hcongr : ∑ i ∈ T \ U, φ (insert i U) = ∑ _i ∈ T \ U, φ U :=
        Finset.sum_congr rfl fun i hi => by
          simp only [φ, insert_union, insert_eq_of_mem (mem_union_right U (mem_sdiff.1 hi).1)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ \ (U ∪ T), φ (insert i U) =
        ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
          knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
      have hcongr : ∑ i ∈ Finset.univ \ (U ∪ T), φ (insert i U) =
          ∑ _i ∈ Finset.univ \ (U ∪ T), knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [φ, insert_union, card_insert_of_notMem (mem_sdiff.1 hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [hs1, hs2]
  have hcardF : (U.card : F) + ((T \ U).card : F) = ((U ∪ T).card : F) := by
    exact_mod_cast show U.card + (T \ U).card = (U ∪ T).card by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
  rw [hsplit, knapsackMoment_recurrence r hlt]
  dsimp only [φ]
  linear_combination -g U * knapsackMoment (Fintype.card ι) r (U ∪ T).card * hcardF

private lemma knapsackBilin_comm [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g = knapsackBilin r g f := by
  rw [knapsackBilin_apply, knapsackBilin_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by
    rw [union_comm, mul_comm (f S)]

/-- Commutator `[downOp, upOp] g S = (n - 2 |S|) * g S` on the Boolean lattice. -/
private lemma downOp_upOp_sub_upOp_downOp [Fintype ι] [DecidableEq ι]
    (g : Finset ι → F) (S : Finset ι) :
    downOp (upOp g) S - upOp (downOp g) S =
      ((Fintype.card ι : F) - 2 * (S.card : F)) * g S := by
  have h1 :
      downOp (upOp g) S =
        ((Fintype.card ι - S.card : ℕ) : F) * g S +
          ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g (insert i (S.erase j)) := by
    simp only [downOp, upOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm (i : ι) (hi : i ∈ Finset.univ \ S) :
        ∑ j ∈ insert i S, g ((insert i S).erase j) =
          g S + ∑ j ∈ S, g (insert i (S.erase j)) := by
      have hiS : i ∉ S := (mem_sdiff.1 hi).2
      rw [Finset.sum_insert hiS, erase_insert hiS]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      have heq : (insert i S).erase j = insert i (S.erase j) := by
        ext x
        simp only [mem_erase, mem_insert]
        by_cases hx : x = i
        · subst hx; simp [hji.symm]
        · simp [hx]
      rw [heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ _), card_univ]
  have h2 :
      upOp (downOp g) S =
        (S.card : F) * g S +
          ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g (insert i (S.erase j)) := by
    simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm (j : ι) (hj : j ∈ S) :
        ∑ i ∈ Finset.univ \ S.erase j, g (insert i (S.erase j)) =
          g S + ∑ i ∈ Finset.univ \ S, g (insert i (S.erase j)) := by
      have hset : Finset.univ \ S.erase j = insert j (Finset.univ \ S) := by
        ext i; simp only [mem_sdiff, mem_univ, true_and, mem_erase, not_and, mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      rw [hset, Finset.sum_insert (by simp [hj]), insert_erase hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, Finset.sum_comm (s := Finset.univ \ S),
    Nat.cast_sub (card_le_univ S)]
  ring

/-- A coefficient function `g : Finset ι → F` is homogeneous of degree `m`. -/
private def IsHomog (m : ℕ) (g : Finset ι → F) : Prop :=
  ∀ S : Finset ι, S.card ≠ m → g S = 0

/-- A coefficient function `h : Finset ι → F` is harmonic of degree `t`: homogeneous of degree
`t` and in the kernel of `downOp`. -/
private def IsHarmonic [Fintype ι] [DecidableEq ι] (t : ℕ) (h : Finset ι → F) : Prop :=
  IsHomog t h ∧ downOp h = 0

private lemma isHomog_upOp [DecidableEq ι] {m : ℕ} {g : Finset ι → F} (hg : IsHomog m g) :
    IsHomog (m + 1) (upOp g) := by
  intro S hS
  refine Finset.sum_eq_zero fun i hi => hg _ ?_
  have := card_erase_add_one hi
  omega

private lemma isHomog_downOp [Fintype ι] [DecidableEq ι] {m : ℕ} {g : Finset ι → F}
    (hg : IsHomog (m + 1) g) :
    IsHomog m (downOp g) := by
  intro S hS
  refine Finset.sum_eq_zero fun i hi => hg _ ?_
  rw [card_insert_of_notMem (mem_sdiff.1 hi).2]
  omega

private lemma isHomog_sub {m : ℕ} {f g : Finset ι → F} (hf : IsHomog m f) (hg : IsHomog m g) :
    IsHomog m (f - g) := fun S hS => by simp [hf S hS, hg S hS]

private lemma isHomog_smul {m : ℕ} (c : F) {g : Finset ι → F} (hg : IsHomog m g) :
    IsHomog m (c • g) := fun S hS => by simp [hg S hS]

private lemma isHomog_sum {α : Type*} (s : Finset α) {m : ℕ} (f : α → Finset ι → F)
    (hf : ∀ a ∈ s, IsHomog m (f a)) : IsHomog m (∑ a ∈ s, f a) := by
  intro S hS
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha => hf a ha S hS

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
    rw [hh.2, map_zero, Pi.zero_apply, sub_zero] at hcomm
    simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]
    by_cases hS : S.card = t
    · rw [hcomm, hS]; push_cast; ring
    · rw [hcomm, hh.1 S hS]; ring
  | a + 1 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp ((upOp ^ (a + 1)) h) S
    have ih := downOp_pow_upOp_harmonic hh a
    have hhom := isHomog_pow_upOp hh.1 (a + 1)
    rw [pow_succ' upOp (a + 1), mul_apply_eq_comp]
    have hval : downOp (upOp ((upOp ^ (a + 1)) h)) S =
        upOp (downOp ((upOp ^ (a + 1)) h)) S +
          ((Fintype.card ι : F) - 2 * (S.card : F)) * ((upOp ^ (a + 1)) h) S := by
      linear_combination hcomm
    rw [hval, ih, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hS : S.card = t + (a + 1)
    · rw [hS]; push_cast; ring
    · rw [hhom S hS]; ring

/-- Every homogeneous function of degree `m` with `2 * m ≤ n` decomposes into `upOp`-powers of
harmonics of degrees `0, …, m`. -/
private lemma exists_homog_harmonic_decomp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ m : ℕ, 2 * m ≤ Fintype.card ι → ∀ g : Finset ι → F, IsHomog m g →
      ∃ H : ℕ → (Finset ι → F),
        (∀ t ≤ m, IsHarmonic t (H t)) ∧
        g = ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t)
  | 0, _, g, hg => by
    refine ⟨fun _ => g, fun t ht => ?_, by simp⟩
    obtain rfl : t = 0 := by omega
    exact ⟨hg, by
      ext S
      exact Finset.sum_eq_zero fun i hi =>
        hg _ (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega)⟩
  | m + 1, hm, g, hg => by
    obtain ⟨H', hH', hdown⟩ :=
      exists_homog_harmonic_decomp m (by omega) (downOp g) (isHomog_downOp hg)
    let coeff (t : ℕ) : F :=
      (((m - t + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F)))⁻¹
    let u : Finset ι → F := ∑ t ∈ range (m + 1), coeff t • (upOp ^ (m - t)) (H' t)
    have hcoeff_ne (t : ℕ) (ht : t ≤ m) :
        (((m - t + 1 : ℕ) : F) *
          ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F))) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
      have hltF : ((2 * t + (m - t) : ℕ) : F) < (Fintype.card ι : F) := Nat.cast_lt.2 (by omega)
      push_cast at hltF; linarith
    have hdu : downOp (upOp u) = downOp g := by
      rw [hdown, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      rw [map_smul, map_smul, ← mul_apply_eq_comp upOp (upOp ^ (m - t)), ← pow_succ',
        downOp_pow_upOp_harmonic (hH' t htm) (m - t), smul_smul,
        inv_mul_cancel₀ (hcoeff_ne t htm), one_smul]
    have hu_hom : IsHomog m u := isHomog_sum _ _ fun t ht => by
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      have := isHomog_pow_upOp (hH' t htm).1 (m - t)
      rw [show t + (m - t) = m by omega] at this
      exact isHomog_smul _ this
    let htop : Finset ι → F := g - upOp u
    have htop_harm : IsHarmonic (m + 1) htop :=
      ⟨isHomog_sub hg (isHomog_upOp hu_hom), by rw [map_sub, hdu, sub_self]⟩
    refine ⟨fun t => if t = m + 1 then htop else coeff t • H' t, fun t ht => ?_, ?_⟩
    · by_cases htm : t = m + 1
      · subst htm; simpa using htop_harm
      · have htm' : t ≤ m := by omega
        simp only [htm, ↓reduceIte]
        exact ⟨isHomog_smul _ (hH' t htm').1, by rw [map_smul, (hH' t htm').2, smul_zero]⟩
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_apply_eq_self, ↓reduceIte]
      have htail : ∑ t ∈ range (m + 1),
          (upOp ^ (m + 1 - t)) (if t = m + 1 then htop else coeff t • H' t) = upOp u := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
        rw [ite_eq_right (by omega : t ≠ m + 1), show m + 1 - t = (m - t) + 1 by omega,
          pow_succ', mul_apply_eq_comp, map_smul, map_smul]
      rw [htail]; simp [htop]

/-- Every homogeneous function `g` of degree `m + 1` with `2 * (m + 1) ≤ n` splits as
`g = h + upOp u` with `h` harmonic of degree `m + 1` and `u` homogeneous of degree `m`. -/
private lemma exists_harmonic_add_upOp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ} (hm : 2 * (m + 1) ≤ Fintype.card ι)
    {g : Finset ι → F} (hg : IsHomog (m + 1) g) :
    ∃ h u : Finset ι → F, IsHarmonic (m + 1) h ∧ IsHomog m u ∧ g = h + upOp u := by
  obtain ⟨H, hH, hsum⟩ := exists_homog_harmonic_decomp (m + 1) hm g hg
  refine ⟨H (m + 1), ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t), hH (m + 1) le_rfl, ?_, ?_⟩
  · refine isHomog_sum _ _ fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have := isHomog_pow_upOp (hH t (by omega)).1 (m - t)
    rwa [show t + (m - t) = m by omega] at this
  · rw [hsum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_apply_eq_self, add_comm,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [show m + 1 - t = (m - t) + 1 by omega, pow_succ', mul_apply_eq_comp]

/-- For homogeneous `u` of degree `m`, `upOp u = (r - m) • u - (r • u - mulSumX u)`. -/
private lemma upOp_eq_sub_knapsack_rel [DecidableEq ι] (r : F) {m : ℕ} {u : Finset ι → F}
    (hu : IsHomog m u) :
    upOp u = (r - (m : F)) • u - (r • u - mulSumX u) := by
  ext S
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hS : S.card = m
  · rw [hS]; ring
  · rw [hu S hS]; ring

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
  | 0, _, f, hf => by
    have hf0 : IsHomog 0 f := fun S hS => hf S (Nat.pos_of_ne_zero hS)
    have hharm : IsHarmonic 0 f := ⟨hf0, by
      ext S
      refine Finset.sum_eq_zero fun i hi => hf0 _ ?_
      rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega⟩
    refine ⟨fun _ => f, 0, fun t ht => by
      have : t = 0 := by omega
      subst this; exact hharm, fun _ _ => rfl, ?_⟩
    simp
  | d + 1, hd, f, hf => by
    let ftop : Finset ι → F := fun S => if S.card = d + 1 then f S else 0
    let flow : Finset ι → F := fun S => if S.card = d + 1 then 0 else f S
    have hft : IsHomog (d + 1) ftop := fun S hS => ite_eq_right hS
    have hf_split : f = ftop + flow := by
      ext S; by_cases hS : S.card = d + 1 <;> simp [ftop, flow, hS]
    obtain ⟨htop, u, htop_harm, hu_hom, hftop_eq⟩ := exists_harmonic_add_upOp hd hft
    let g : Finset ι → F := flow + (r - (d : F)) • u
    have hg_deg : ∀ S, d < S.card → g S = 0 := by
      intro S hS
      have h1 : flow S = 0 := by
        by_cases h : S.card = d + 1
        · simp [flow, h]
        · simp [flow, h, hf S (by omega)]
      have h2 : u S = 0 := hu_hom S (by omega)
      simp [g, h1, h2]
    obtain ⟨Hlow, errlow, hHlow, herrlow, hg_eq⟩ :=
      exists_knapsack_harmonic_decomp r d (by omega) g hg_deg
    refine ⟨fun t => if t = d + 1 then htop else Hlow t, errlow - u, ?_, ?_, ?_⟩
    · intro t ht
      by_cases h : t = d + 1
      · subst h; simpa using htop_harm
      · simpa [h] using hHlow t (by omega)
    · intro S hS
      simp [herrlow S (by omega), hu_hom S (by omega)]
    · rw [Finset.sum_range_succ, ite_eq_left rfl]
      have hsum_low :
          ∑ t ∈ range (d + 1), (if t = d + 1 then htop else Hlow t) =
            ∑ t ∈ range (d + 1), Hlow t :=
        Finset.sum_congr rfl fun t ht => ite_eq_right (by have := mem_range.1 ht; omega)
      have hgoal : ftop + flow = htop + g - (r • u - mulSumX u) := by
        rw [hftop_eq, upOp_eq_sub_knapsack_rel r hu_hom]
        ext S; simp [g]; ring
      rw [hsum_low, smul_sub, map_sub, hf_split, hgoal, hg_eq]
      ext S; simp; ring

/-- For a harmonic function `h` of degree `t`, its sum over all supersets of any strictly smaller
set `U` vanishes. -/
private lemma harmonic_subset_sum_zero [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ k : ℕ, ∀ U : Finset ι, U.card + k + 1 = t →
      ∑ T ∈ Finset.univ with U ⊆ T, h T = 0
  | 0, U, hU => by
    have hdown : ∑ i ∈ Finset.univ \ U, h (insert i U) = 0 := congrFun hh.2 U
    rw [← Finset.sum_filter_of_ne (p := fun T => T.card = t) fun T _ hT =>
      not_ne_iff.1 (mt (hh.1 T) hT), Finset.filter_filter, ← hdown]
    symm
    refine Finset.sum_bij (fun i _ => insert i U) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨subset_insert _ _, by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega⟩
    · intro i₁ hi₁ i₂ _ h
      exact (mem_insert.1 (h ▸ mem_insert_self i₁ U)).resolve_right (mem_sdiff.1 hi₁).2
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by rw [card_sdiff_of_subset hT.1]; omega)
      have hiT : i ∈ T \ U := hi ▸ mem_singleton_self i
      refine ⟨i, mem_sdiff.2 ⟨mem_univ i, (mem_sdiff.1 hiT).2⟩, ?_⟩
      rw [← union_sdiff_of_subset hT.1, hi, union_comm, singleton_union]
    · intro _ _; rfl
  | k + 1, U, hU => by
    have h0 : ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T, h T = 0 :=
      Finset.sum_eq_zero fun i hi =>
        harmonic_subset_sum_zero hh k (insert i U)
          (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega)
    have hswap : ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T, h T =
        ((k + 2 : ℕ) : F) * ∑ T ∈ Finset.univ with U ⊆ T, h T := by
      simp_rw [Finset.sum_filter, insert_subset_iff]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hUT : U ⊆ T
      · by_cases hTc : T.card = t
        · simp only [hUT, and_true, ↓reduceIte, ← Finset.sum_filter,
            show (Finset.univ \ U).filter (· ∈ T) = T \ U by ext; simp [and_comm],
            Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset hUT, hTc,
            show t - U.card = k + 2 by omega]
        · simp [hh.1 T hTc]
      · simp [hUT]
    rw [hswap] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (by omega))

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
  convert knapsackMoment_forward_diff (n := Fintype.card ι) r t t (by omega) using 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show t + 1 - 1 - j = t - j by omega, show t - (t - j) = j by omega,
      show t + t - (t - j) = t + j by omega, Nat.choose_symm hjt, nsmul_eq_mul]
    ring
  · rw [two_mul]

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
  let f : Finset ι → F := fun V => knapsackMoment (Fintype.card ι) r (t₁ + t₂ - V.card)
  let w : Finset ι → F := Cslib.BitString.subsetMobius f
  have hbilin : knapsackBilin r g h =
      ∑ U : Finset ι, w U * ((∑ S ∈ Finset.univ with U ⊆ S, g S) *
        ∑ T ∈ Finset.univ with U ⊆ T, h T) := by
    have h1 : knapsackBilin r g h = ∑ S : Finset ι, ∑ T : Finset ι, ∑ U : Finset ι,
        w U * ((if U ⊆ S then g S else 0) * (if U ⊆ T then h T else 0)) := by
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      by_cases hS : S.card = t₁
      · by_cases hT : T.card = t₂
        · have hcard : (S ∪ T).card = t₁ + t₂ - (S ∩ T).card := by
            have := card_union_add_card_inter S T; omega
          rw [hcard, show knapsackMoment (Fintype.card ι) r (t₁ + t₂ - (S ∩ T).card) =
            ∑ U ∈ (S ∩ T).powerset, w U from
              (Cslib.BitString.sum_powerset_subsetMobius f (S ∩ T)).symm, Finset.mul_sum,
            ← Finset.sum_filter_of_ne (p := fun U => U ⊆ S ∧ U ⊆ T) (s := Finset.univ)
              (fun _ _ h => by simp_all),
            show Finset.univ.filter (fun U => U ⊆ S ∧ U ⊆ T) = (S ∩ T).powerset by
              ext U; simp [subset_inter_iff]]
          exact Finset.sum_congr rfl fun U hU => by
            have ⟨h1, h2⟩ := subset_inter_iff.1 (mem_powerset.1 hU)
            simp [h1, h2, mul_comm]
        · simp [hh.1 T hT]
      · simp [hg.1 S hS]
    rw [h1]
    sum_ring [Finset.sum_filter]
  have hvanish {t : ℕ} {φ : Finset ι → F} (hφ : IsHarmonic t φ) {U : Finset ι} (hne : U.card ≠ t) :
      ∑ S ∈ Finset.univ with U ⊆ S, φ S = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact harmonic_subset_sum_zero hφ (t - U.card - 1) U (by omega)
    · exact Finset.sum_eq_zero fun S hS =>
        hφ.1 S (by have := card_le_card (mem_filter.1 hS).2; omega)
  have hsing {t : ℕ} {φ : Finset ι → F} (hφ : IsHarmonic t φ) {U : Finset ι} (hU : U.card = t) :
      ∑ S ∈ Finset.univ with U ⊆ S, φ S = φ U :=
    Finset.sum_eq_single U (fun S hS hne => hφ.1 S (by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hS).2, hne.symm⟩)
      omega)) (by simp)
  rw [hbilin]
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [ite_eq_left rfl, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U.card = t₁
    · rw [ite_eq_left hU, hsing hg hU, hsing hh hU]
      exact congrArg (· * (g U * h U)) (subsetMobius_knapsackMoment r hU (by omega))
    · rw [ite_eq_right hU, hvanish hg hU, zero_mul, mul_zero]
  · rw [ite_eq_right hteq]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U.card = t₁
    · rw [hvanish hh (by omega), mul_zero, mul_zero]
    · rw [hvanish hg hU, zero_mul, mul_zero]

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
  have hd_k : d ≤ k + 1 := by
    have : 2 * d ≤ 2 * k + 3 := hs.trans (min_le_right _ _)
    omega
  obtain ⟨H, err, hH, herr, hdecomp⟩ :=
    exists_knapsack_harmonic_decomp r d hd_n (mlCoeff s)
      (fun S hS => mlCoeff_eq_zero_of_totalDegree_lt s hS)
  let Hsum : Finset ι → F := ∑ t ∈ range (d + 1), H t
  have hHsum_deg (S : Finset ι) (hS : d < S.card) : Hsum S = 0 := by
    dsimp only [Hsum]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun t ht => (hH t (Nat.lt_succ_iff.1 (mem_range.1 ht))).1 S ?_
    have := mem_range.1 ht; omega
  have hR_orth (g : Finset ι → F) (hg : ∀ T, d < T.card → g T = 0) :
      knapsackBilin r (r • err - mulSumX err) g = 0 := by
    refine knapsackBilin_sub_mulSumX_left r err g fun S T hS hT => ?_
    have hSc : S.card < d := by by_contra h; exact hS (herr S (not_lt.1 h))
    have hTc : T.card ≤ d := by by_contra h; exact hT (hg T (not_le.1 h))
    exact (card_union_le S T).trans_lt (by omega)
  have hR_left : knapsackBilin r (r • err - mulSumX err) (mlCoeff s) = 0 :=
    hR_orth _ fun _ => mlCoeff_eq_zero_of_totalDegree_lt s
  have hR_right : knapsackBilin r Hsum (r • err - mulSumX err) = 0 := by
    rw [knapsackBilin_comm]; exact hR_orth Hsum hHsum_deg
  have heq : knapsackBilin r (mlCoeff s) (mlCoeff s) = knapsackBilin r Hsum Hsum := by
    calc
      knapsackBilin r (mlCoeff s) (mlCoeff s)
        = knapsackBilin r (Hsum + (r • err - mulSumX err)) (mlCoeff s) := by rw [← hdecomp]
      _ = knapsackBilin r Hsum (mlCoeff s) := by
          rw [map_add, LinearMap.add_apply, hR_left, add_zero]
      _ = knapsackBilin r Hsum (Hsum + (r • err - mulSumX err)) := by rw [← hdecomp]
      _ = knapsackBilin r Hsum Hsum := by rw [map_add, hR_right, add_zero]
  rw [heq, map_sum]
  refine Finset.sum_nonneg fun t₂ ht₂ => ?_
  rw [map_sum, LinearMap.sum_apply]
  have ht₂d : t₂ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₂)
  refine Finset.sum_nonneg fun t₁ ht₁ => ?_
  have ht₁d : t₁ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₁)
  rw [knapsackBilin_harmonic_eq r (hH t₁ ht₁d) (hH t₂ ht₂d) (by omega)]
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [ite_eq_left rfl]
    have ht₁k : (t₁ : F) ≤ (k : F) + 1 := by exact_mod_cast (by omega : t₁ ≤ k + 1)
    have h1 : 0 < (descPochhammer F t₁).eval r := descPochhammer_pos (by linarith)
    have h2 : 0 < (descPochhammer F t₁).eval ((Fintype.card ι : F) - r) :=
      descPochhammer_pos (by linarith)
    have h3 : 0 < (descPochhammer F (2 * t₁)).eval (Fintype.card ι : F) :=
      descPochhammer_pos (by
        have : ((2 * t₁ : ℕ) : F) ≤ (Fintype.card ι : F) := Nat.cast_le.2 (by omega)
        linarith)
    exact mul_nonneg (div_nonneg (mul_nonneg h1.le h2.le) h3.le)
      (Finset.sum_nonneg fun U _ => mul_self_nonneg _)
  · rw [ite_eq_right hteq]

end HarmonicPSD

section LowerBound

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private lemma two_mul_lt_card_of_bounds {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) :
    2 * k < Fintype.card ι := by
  have h : ((2 * k : ℕ) : F) < (Fintype.card ι : F) := by push_cast; linarith
  exact Nat.cast_lt.1 h

private lemma nonempty_of_bounds {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F)) : Nonempty ι :=
  Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (by have := two_mul_lt_card_of_bounds hr₁ hr₂; omega))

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

private lemma flipAlgHom_involutive (p : MvPolynomial ι F) :
    flipAlgHom (flipAlgHom p) = p := by
  have h : (flipAlgHom (ι := ι) (F := F)).comp flipAlgHom = AlgHom.id F _ :=
    MvPolynomial.algHom_ext fun i => by simp [flipAlgHom]
  exact AlgHom.congr_fun h p

private lemma flipAlgHom_injective : Function.Injective (flipAlgHom (ι := ι) (F := F)) :=
  Function.LeftInverse.injective flipAlgHom_involutive

private lemma totalDegree_flipAlgHom_le (p : MvPolynomial ι F) :
    (flipAlgHom p).totalDegree ≤ p.totalDegree := by
  total_degree [flipAlgHom]

private lemma flipAlgHom_boolAxiom (i : ι) :
    flipAlgHom (boolAxiom i : MvPolynomial ι F) = boolAxiom i := by
  simp only [flipAlgHom, boolAxiom, map_sub, map_pow, aeval_X]
  ring

private lemma flipAlgHom_subsetSumPoly_one [Fintype ι] (r : F) :
    flipAlgHom (subsetSumPoly (fun _ : ι => (1 : F)) r) =
      -subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r) := by
  simp only [flipAlgHom, subsetSumPoly, map_one, one_mul, map_sub, aeval_C, algebraMap_eq,
    map_sum, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, map_natCast]
  ring

private noncomputable def flipSummand (t : Psatz.Summand ι F) : Psatz.Summand ι F :=
  open scoped Classical in
  ⟨t.factors.image flipAlgHom, t.weight, flipAlgHom t.base⟩

private lemma flipSummand_toPoly (t : Psatz.Summand ι F) :
    (flipSummand t).toPoly = flipAlgHom t.toPoly := by
  classical
  simp only [flipSummand, Psatz.Summand.toPoly_def, map_mul, map_pow, map_prod,
    Finset.prod_image fun _ _ _ _ h => flipAlgHom_injective h]
  simp [flipAlgHom]

private lemma flipSummand_degree_le (t : Psatz.Summand ι F) :
    (flipSummand t).degree ≤ t.degree := by
  classical
  have hfac : ∑ f ∈ t.factors.image flipAlgHom, f.totalDegree ≤
      ∑ f ∈ t.factors, f.totalDegree := by
    rw [Finset.sum_image fun _ _ _ _ h => flipAlgHom_injective h]
    exact Finset.sum_le_sum fun f _ => totalDegree_flipAlgHom_le f
  simpa only [Psatz.Summand.degree_def, flipSummand] using
    Nat.add_le_add (Nat.mul_le_mul_left 2 (totalDegree_flipAlgHom_le t.base)) hfac

private lemma flipSummand_factors_subset {I : Set (MvPolynomial ι F)}
    (hI : ∀ f ∈ I, flipAlgHom f ∈ I) {t : Psatz.Summand ι F} (ht : ↑t.factors ⊆ I) :
    ↑(flipSummand t).factors ⊆ I := by
  classical
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
  exact hI g (ht hg)

/-- Symmetry `r ↦ n - r` of Positivstellensatz refutability via `Xᵢ ↦ 1 - Xᵢ` for any
complement-invariant inequality set `I`. -/
private theorem Psatz.refutableInDegree_subsetSumPoly_one_sub [Fintype ι] [LinearOrder F]
    {I : Set (MvPolynomial ι F)} (hI : ∀ f ∈ I, flipAlgHom f ∈ I) {r : F} {d : ℕ}
    (h : Psatz.RefutableInDegree I
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r))
        (Psatz.booleanAxioms ι F)) d) :
    Psatz.RefutableInDegree I
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d := by
  classical
  obtain ⟨ref⟩ := Psatz.refutableInDegree_iff.mp h
  let mapEq : MvPolynomial ι F × MvPolynomial ι F → MvPolynomial ι F × MvPolynomial ι F :=
    fun p => if p.snd = subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r) then
      (-flipAlgHom p.fst, subsetSumPoly (fun _ : ι => (1 : F)) r)
    else (flipAlgHom p.fst, p.snd)
  have hEq_mul (p : MvPolynomial ι F × MvPolynomial ι F) (hp : p ∈ ref.eqTerms) :
      (mapEq p).fst * (mapEq p).snd = flipAlgHom (p.fst * p.snd) := by
    by_cases h0 : p.snd = subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)
    · simp only [mapEq, h0, ↓reduceIte, map_mul, flipAlgHom_subsetSumPoly_one, sub_sub_cancel]
      ring
    · obtain ⟨i, hi⟩ := Psatz.mem_booleanAxioms.mp
        ((Set.mem_insert_iff.mp (ref.eqTerm_mem p hp)).resolve_left h0)
      have hbi : p.snd = boolAxiom i := hi.symm
      simp only [mapEq, h0, ↓reduceIte]
      rw [hbi, map_mul]
      exact congrArg (flipAlgHom p.fst * ·) (flipAlgHom_boolAxiom i).symm
  refine Psatz.refutableInDegree_iff.mpr
    ⟨⟨ref.eqTerms.map mapEq, ref.summands.map flipSummand, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have heq1 : (ref.eqTerms.map mapEq).map (fun p => p.fst * p.snd) =
        (ref.eqTerms.map (fun p => p.fst * p.snd)).map flipAlgHom := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => hEq_mul p hp
    have heq2 : (ref.summands.map flipSummand).map Psatz.Summand.toPoly =
        (ref.summands.map Psatz.Summand.toPoly).map flipAlgHom := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun t _ => flipSummand_toPoly t
    rw [heq1, heq2, ← map_list_sum, ← map_list_sum, ← map_add, ref.eq, map_neg, map_one]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    by_cases h0 : p.snd = subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)
    · simp [mapEq, h0]
    · simp only [mapEq, h0, ↓reduceIte]
      exact Set.mem_insert_of_mem _ ((Set.mem_insert_iff.mp (ref.eqTerm_mem p hp)).resolve_left h0)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [hEq_mul p hp]
    exact (totalDegree_flipAlgHom_le _).trans (ref.totalDegree_eqTerm_le p hp)
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact flipSummand_factors_subset hI (ref.factors_subset t ht)
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact ref.weight_nonneg t ht
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact (flipSummand_degree_le t).trans (ref.degree_le t ht)

/-- Symmetry `r ↦ n - r` of sum-of-squares refutability for the unit-weight knapsack system,
derived from `Psatz.refutableInDegree_subsetSumPoly_one_sub` at `I = ∅`. -/
private theorem refutableInDegree_subsetSumPoly_one_sub [Fintype ι] [LinearOrder F] {r : F} {d : ℕ}
    (h : RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)] ++
      boolAxioms ι F) d) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d := by
  have hset (s : F) : {g : MvPolynomial ι F |
      g ∈ [subsetSumPoly (fun _ : ι => (1 : F)) s] ++ boolAxioms ι F} =
      insert (subsetSumPoly (fun _ : ι => (1 : F)) s) (Psatz.booleanAxioms ι F) := by
    ext g
    simp [← setOf_mem_boolAxioms]
  rw [← Psatz.refutableInDegree_empty_iff, hset] at h ⊢
  exact Psatz.refutableInDegree_subsetSumPoly_one_sub (I := ∅) (fun _ hf => False.elim hf) h

/-- **Degree-`2` refutation for `r < 0`** ([Grigoriev, p. 5][Grigoriev2001Knapsack]):
`(-r)⁻¹ * ((r - ∑ Xᵢ) - ∑ (Xᵢ² - Xᵢ) + ∑ Xᵢ²) = -1`. -/
theorem refutableInDegree_two_subsetSumPoly_one_of_lt_zero [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F} (hr : r < 0) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 2 := by
  let c : F := (-r)⁻¹
  have hc : 0 < c := inv_pos.2 (neg_pos.2 hr)
  let L : List (MvPolynomial ι F × MvPolynomial ι F) :=
    (C c, subsetSumPoly (fun _ : ι => (1 : F)) r) ::
      Finset.univ.toList.map fun i => (C (-c), boolAxiom i)
  let sqs : List (F × MvPolynomial ι F) :=
    Finset.univ.toList.map fun i => (c, X i)
  refine RefutableInDegree.of_list L (fun p hp => ?_) sqs (fun p hp => ?_) (fun p hp => ?_) ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨by simp,
        (totalDegree_C_mul_le _ _).trans ((totalDegree_subsetSumPoly_le _ _).trans (by omega))⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨List.mem_append_right _ (boolAxiom_mem_boolAxioms i),
        (totalDegree_C_mul_le _ _).trans (totalDegree_boolAxiom_le i)⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact hc.le
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact Nat.mul_le_mul_left 2 (totalDegree_X (R := F) i).le
  · simp only [L, sqs, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      Finset.sum_map_toList, subsetSumPoly, boolAxiom, map_one, one_mul, map_neg, neg_mul,
      Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    have hcr : C c * C r = (-1 : MvPolynomial ι F) := by
      rw [← map_mul, show c * r = -1 by
        have h1 : (-r)⁻¹ * (-r) = 1 := inv_mul_cancel₀ (neg_ne_zero.2 hr.ne)
        dsimp only [c]; linear_combination -h1]
      simp
    rw [Finset.mul_sum]
    linear_combination hcr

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
    ¬ RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 1 := by
  let x : ι → F := fun _ => r / (Fintype.card ι : F)
  have hcard_ne : (Fintype.card ι : F) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let E : PseudoExpectation ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 1 :=
    { toLinearMap := (aeval x).toLinearMap
      map_one := by simp
      map_sq_nonneg := fun s _ => by simp [sq_nonneg]
      map_mul_eq_zero := fun f hf q hq => by
        rcases List.mem_append.1 hf with hf | hf
        · obtain rfl := List.mem_singleton.1 hf
          simp only [AlgHom.toLinearMap_apply, map_mul, aeval_eq_eval, subsetSumPoly, map_sub,
            eval_C, map_sum, map_one, one_mul, eval_X, x, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          rw [mul_div_cancel₀ _ hcard_ne, sub_self, mul_zero]
        · have hf' : f ∈ Psatz.booleanAxioms ι F := by
            rw [← setOf_mem_boolAxioms]; exact hf
          rw [Psatz.eq_zero_of_totalDegree_mul_le_one hf' hq, map_zero] }
  exact E.not_refutableInDegree

/-- **Exact sum-of-squares degree outside `[0, n]`:** for `n ≥ 1` and `r < 0` or `n < r`, the
unit-weight `0/1` knapsack system has a sum-of-squares refutation of degree at most `d` if and only
if `2 ≤ d`. The degree-`2` upper bound is [Grigoriev, p. 5][Grigoriev2001Knapsack]; the matching
degree-`1` impossibility (via the fractional point `xᵢ = r / n`) is an additional library result
proved here. -/
theorem refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F]
    {r : F} (hr : r < 0 ∨ (Fintype.card ι : F) < r) {d : ℕ} :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact not_refutableInDegree_one_subsetSumPoly_one r (h.mono (by omega))
  · intro hd
    rcases hr with hr | hr
    · exact (refutableInDegree_two_subsetSumPoly_one_of_lt_zero hr).mono hd
    · exact (refutableInDegree_two_subsetSumPoly_one_of_card_lt hr).mono hd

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
    let S : MvPolynomial ι F := ∑ i : ι, X i
    refine ⟨q * (S - (m : MvPolynomial ι F)) + C ((descPochhammer F m).eval r), ?_, ?_⟩
    · have hsub : subsetSumPoly (fun _ : ι => (1 : F)) r = C r - S := by
        simp [subsetSumPoly, S]
      rw [add_mul, mul_right_comm, hq, hsub]
      simp only [descPochhammer_succ_eval, map_mul, map_sub, map_natCast, S]
      ring
    · rw [add_mul, mul_right_comm, ← C_eq_natCast]
      total_degree [totalDegree_subsetSumPoly_le]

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
  have hG : ∀ z : ι → F, (∀ i, z i ∈ ({0, 1} : Finset F)) → eval z g = 0 := by
    intro z hz
    let A := Finset.univ.filter fun i => z i = 1
    have hz_mem (i : ι) : z i = 0 ∨ z i = 1 := by simpa using hz i
    have hsum : ∑ i : ι, z i = (A.card : F) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = 1),
        Finset.sum_congr rfl fun i hi => (mem_filter.1 hi).2, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_eq_zero fun i hi => (hz_mem i).resolve_right (mem_filter.1 hi).2,
        add_zero]
    have hfall : eval z ((descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i)) =
        (A.card.descFactorial m : F) := by
      rw [← Polynomial.eval_map_apply, descPochhammer_map, map_sum]
      simp only [eval_X, hsum, descPochhammer_eval_eq_descFactorial]
    have hpow : ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, z i) ^ p = (A.card.choose m : F) := by
      have hterm (T : Finset ι) : (∏ i ∈ T, z i) ^ p = if T ⊆ A then 1 else 0 := by
        by_cases hTA : T ⊆ A
        · rw [ite_eq_left hTA, Finset.prod_eq_one fun i hi => (mem_filter.1 (hTA hi)).2, one_pow]
        · obtain ⟨i, hiT, hiA⟩ := not_subset.1 hTA
          rw [ite_eq_right hTA,
            Finset.prod_eq_zero hiT ((hz_mem i).resolve_right (by simpa [A] using hiA)),
            zero_pow (by omega)]
      simp_rw [hterm, ← Finset.sum_filter,
        show (Finset.univ.powersetCard m).filter (· ⊆ A) = A.powersetCard m by
          ext T; simp [mem_powersetCard, and_comm],
        Finset.sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    simp only [g, map_sub, map_mul, eval_C, map_sum, map_pow, map_prod, eval_X, hfall, hpow,
      ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, sub_self]
  obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset F)) (fun _ => Finset.insert_nonempty _ _) g hG
  have hprod (i : ι) : ∏ r ∈ ({0, 1} : Finset F), (X i - C r : MvPolynomial ι F) = boolAxiom i := by
    rw [Finset.prod_pair zero_ne_one, boolAxiom, C_0, C_1, sub_zero]; ring
  simp only [hprod] at hb hbeq
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hbeq
  have hmp : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
  have hgdeg : g.totalDegree ≤ p * m := by
    have : ((descPochhammer (MvPolynomial ι F) m).eval (∑ i : ι, X i)).totalDegree ≤ p * m :=
      (totalDegree_descPochhammer_sum_X_le m).trans hmp
    total_degree
    rw [(mem_powersetCard.1 ‹_›).2]
  exact ⟨b, fun i => mul_comm (boolAxiom i) (b i) ▸ (hb i).trans hgdeg,
    by simpa [g, smul_eq_mul] using hbeq⟩

private lemma sub_bounds_of_lt_succ [LinearOrder F] [IsStrictOrderedRing F] {n j : ℕ} {r : F}
    (hj : j < n) (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    ((n - 1 - j : ℕ) : F) < (n : F) - r ∧ (n : F) - r < ((n - 1 - j : ℕ) + 1 : F) := by
  have hF : (((n - 1 - j : ℕ) + j + 1 : ℕ) : F) = (n : F) := by
    exact_mod_cast (by omega : n - 1 - j + j + 1 = n)
  push_cast at hF
  exact ⟨by linarith, by linarith⟩

private lemma descPochhammer_eval_neg_of_lt_succ [LinearOrder F] [IsStrictOrderedRing F]
    {j : ℕ} {r : F} (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    (descPochhammer F (j + 2)).eval r < 0 := by
  rw [show j + 2 = (j + 1) + 1 by rfl, descPochhammer_succ_eval]
  exact mul_neg_of_pos_of_neg (descPochhammer_pos (by push_cast; linarith))
    (by push_cast; linarith)

private lemma C_inv_neg_mul_C {a : F} (ha : a ≠ 0) :
    (C (-a)⁻¹ : MvPolynomial ι F) * C a = -1 := by
  rw [← map_mul, show (-a)⁻¹ * a = -1 by
    have h1 : (-a)⁻¹ * (-a) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr ha)
    linear_combination -h1]
  simp

/-- Normalized falling-factorial refutation identity shared between equations-only `SOS` (`p = 2`,
[Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4][LeePrakashDeWolfYuen2016]) and
box-inequality `Psatz` (`p = 1`). -/
private lemma exists_normalized_descPochhammer_certificate [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {p : ℕ} (hp : 1 ≤ p) {j : ℕ} {r : F}
    (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    ∃ (c : F) (q : MvPolynomial ι F) (b : ι → MvPolynomial ι F),
      0 < c ∧
      (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ p * (j + 2) ∧
      (∀ i, (b i * boolAxiom i).totalDegree ≤ p * (j + 2)) ∧
      q * subsetSumPoly (fun _ : ι => (1 : F)) r + ∑ i, b i * boolAxiom i +
        C (c * ((j + 2).factorial : F)) *
          ∑ T ∈ Finset.univ.powersetCard (j + 2), ∏ i ∈ T, (X i : MvPolynomial ι F) ^ p = -1 := by
  classical
  set m := j + 2
  have hneg : (descPochhammer F m).eval r < 0 := descPochhammer_eval_neg_of_lt_succ hr₁ hr₂
  let c : F := (-((descPochhammer F m).eval r))⁻¹
  have hc : 0 < c := inv_pos.mpr (neg_pos.mpr hneg)
  obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_descPochhammer_sub (ι := ι) r m
  obtain ⟨b, hbdeg, hb⟩ :=
    exists_boolAxiom_linComb_descPochhammer_sub (ι := ι) (F := F) hp m
  refine ⟨c, C c * q, fun i => C c * b i, hc, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans (hqdeg.trans (Nat.le_mul_of_pos_left m (by omega)))
  · intro i
    rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans (hbdeg i)
  · simp only [mul_assoc, ← Finset.mul_sum, map_mul, hq, ← Finset.prod_pow, ← hb]
    linear_combination C_inv_neg_mul_C (ι := ι) hneg.ne

/-- Degree-`2j + 4` falling-factorial sum-of-squares refutation for `j < r < j + 1`
([Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4][LeePrakashDeWolfYuen2016]). -/
private theorem refutableInDegree_two_mul_add_four_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} {r : F}
    (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F)
      (2 * j + 4) := by
  classical
  obtain ⟨c, q, b, hc, hqdeg, hbdeg, hid⟩ :=
    exists_normalized_descPochhammer_certificate (ι := ι) (by omega : 1 ≤ 2) hr₁ hr₂
  refine RefutableInDegree.of_sum (Option.elim' q b)
    (Option.elim' (subsetSumPoly (fun _ : ι => (1 : F)) r) boolAxiom)
    (fun o => by cases o <;> simp [boolAxiom_mem_boolAxioms])
    (fun o => by cases o <;> simp only [Option.elim'_none, Option.elim'_some] <;>
      [exact hqdeg; exact hbdeg _])
    ((Finset.univ.powersetCard (j + 2)).toList.map fun T =>
      (c * ((j + 2).factorial : F), ∏ i ∈ T, X i))
    (fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      exact mul_nonneg hc.le (Nat.cast_nonneg _))
    (fun p hp => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hp
      have hTdeg : (∏ i ∈ T, (X i : MvPolynomial ι F)).totalDegree ≤ j + 2 := by
        total_degree [(mem_powersetCard.mp (Finset.mem_toList.mp hT)).2]
      dsimp only; omega)
    ?_
  rw [Fintype.sum_option]
  simpa only [Option.elim'_none, Option.elim'_some, List.map_map, Function.comp_def,
    Finset.sum_map_toList, Finset.mul_sum, Finset.prod_pow] using hid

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
      min (2 * min j (Fintype.card ι - 1 - j) + 4) (Fintype.card ι + 1) ≤ d := by
  set n := Fintype.card ι
  set k := min j (n - 1 - j)
  constructor
  · intro h
    by_contra hd
    have hd' : d ≤ min n (2 * k + 3) := by omega
    have hk₁ : (k : F) < r := lt_of_le_of_lt (Nat.cast_le.2 (min_le_left _ _)) hr₁
    have hk₂ : r < (n : F) - (k : F) := by
      have hkn : k + j + 1 ≤ n := by omega
      have hknF : ((k + j + 1 : ℕ) : F) ≤ (n : F) := Nat.cast_le.2 hkn
      push_cast at hknF
      linarith
    exact not_refutableInDegree_subsetSumPoly_one hk₁ hk₂ hd' h
  · intro hd
    rcases le_or_gt (2 * k + 4) (n + 1) with hle | hgt
    · have h2k : 2 * k + 4 ≤ d := by omega
      rcases le_total j (n - 1 - j) with hjk | hjk
      · have hk : k = j := min_eq_left hjk
        rw [hk] at h2k
        exact (refutableInDegree_two_mul_add_four_of_lt_succ hr₁ hr₂).mono h2k
      · obtain ⟨hr₁', hr₂'⟩ := sub_bounds_of_lt_succ hj hr₁ hr₂
        rw [show k = n - 1 - j from min_eq_right hjk] at h2k
        exact (refutableInDegree_subsetSumPoly_one_sub
          (refutableInDegree_two_mul_add_four_of_lt_succ hr₁' hr₂')).mono h2k
    · have hn1 : n + 1 ≤ d := by omega
      have hnosol :
          ∀ x : ι → Bool, ¬ IsBoolSolution [subsetSumPoly (fun _ : ι => (1 : F)) r] x := by
        intro x hx
        rw [isBoolSolution_subsetSumPoly_one_iff] at hx
        set c := (Finset.univ.filter fun i => x i = true).card
        have h1 : j < c := Nat.cast_lt.1 (hx ▸ hr₁)
        have h2 : c < j + 1 := Nat.cast_lt.1 (by
          have : (c : F) < (j : F) + 1 := hx ▸ hr₂
          exact_mod_cast this)
        omega
      have hns := NS.refutableInDegree_of_forall_not_isBoolSolution (D := 1)
        (by simpa using totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) r) hnosol
      exact (RefutableInDegree.of_ns hns).mono hn1

end UpperBounds

section BoxInequalities

variable {ι F : Type*} [Field F]

private lemma totalDegree_eq_one_of_mem_boxIneqs {f : MvPolynomial ι F}
    (hf : f ∈ Psatz.boxIneqs ι F) : f.totalDegree = 1 := by
  rcases Psatz.mem_boxIneqs.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact totalDegree_X i
  · exact totalDegree_one_sub_X i

private lemma X_ne_one_sub_X (i j : ι) : (X i : MvPolynomial ι F) ≠ 1 - X j := fun h => by
  have := congrArg (eval (0 : ι → F)) h
  simp at this

private lemma one_sub_X_injective :
    Function.Injective (fun i : ι => (1 - X i : MvPolynomial ι F)) :=
  fun i j h => by
    have hX : (X i : MvPolynomial ι F) = X j := by linear_combination -h
    exact X_injective hX

private lemma knapsackLinearMap_monomial_mul_prod_X [Fintype ι] [DecidableEq ι] (r : F)
    (m : ι →₀ ℕ) (c : F) (T : Finset ι) :
    knapsackLinearMap r (monomial m c * ∏ i ∈ T, X i) =
      c * knapsackMoment (Fintype.card ι) r (m.support ∪ T).card := by
  have hprod : (∏ i ∈ T, (X i : MvPolynomial ι F)) =
      monomial (Finsupp.indicator T fun _ _ => (1 : ℕ)) 1 := by
    simpa using MvPolynomial.prod_X_pow (R := F) (fun _ : ι => 1) T
  have hsupp : (Finsupp.indicator T fun _ _ => (1 : ℕ)).support = T := by
    ext i; simp [Finsupp.indicator_apply]
  rw [hprod, monomial_mul_monomial, mul_one, knapsackLinearMap_monomial,
    Finsupp.support_add_eq_union, hsupp]

private lemma prod_one_sub_X (B : Finset ι) :
    ∏ j ∈ B, (1 - X j : MvPolynomial ι F) =
      ∑ D ∈ B.powerset, C ((-1 : F) ^ D.card) * ∏ j ∈ D, X j := by
  classical
  rw [Finset.prod_sub (fun _ => (1 : MvPolynomial ι F)) (fun j => X j) B]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp [map_pow]

private lemma knapsackLinearMap_prod_X_mul_prod_one_sub_X [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) {A B : Finset ι} (hAB : Disjoint A B) :
    knapsackLinearMap r ((∏ i ∈ A, X i) * ∏ j ∈ B, (1 - X j)) =
      (descPochhammer F A.card).eval r * (descPochhammer F B.card).eval ((Fintype.card ι : F) - r) /
        (descPochhammer F (A.card + B.card)).eval (Fintype.card ι : F) := by
  classical
  rw [prod_one_sub_X, Finset.mul_sum, map_sum]
  have hterm (D : Finset ι) (hD : D ∈ B.powerset) :
      knapsackLinearMap r ((∏ i ∈ A, X i) * (C ((-1 : F) ^ D.card) * ∏ j ∈ D, X j)) =
        (-1 : F) ^ D.card * knapsackMoment (Fintype.card ι) r (A.card + D.card) := by
    have hAD : Disjoint A D := hAB.mono_right (mem_powerset.mp hD)
    rw [show (∏ i ∈ A, X i) * (C ((-1 : F) ^ D.card) * ∏ j ∈ D, X j) =
        C ((-1 : F) ^ D.card) * (monomial (0 : ι →₀ ℕ) 1 * ∏ i ∈ A ∪ D, X i) by
      rw [Finset.prod_union hAD]
      simp [mul_left_comm], C_mul', map_smul, smul_eq_mul, knapsackLinearMap_monomial_mul_prod_X]
    simp [Finset.card_union_of_disjoint hAD]
  rw [Finset.sum_congr rfl hterm, Finset.sum_powerset_apply_card
    (f := fun j => (-1 : F) ^ j * knapsackMoment (Fintype.card ι) r (A.card + j))]
  convert knapsackMoment_forward_diff r B.card A.card
    (Finset.card_union_of_disjoint hAB ▸ Finset.card_le_univ (A ∪ B)) using 1
  sum_ring

private lemma boxIneqs_split [Finite ι] {S : Finset (MvPolynomial ι F)}
    (hS : ↑S ⊆ Psatz.boxIneqs ι F) :
    ∃ A B : Finset ι,
      S.card = A.card + B.card ∧ ∏ f ∈ S, f = (∏ i ∈ A, X i) * ∏ j ∈ B, (1 - X j) := by
  classical
  have := Fintype.ofFinite ι
  let A : Finset ι := Finset.univ.filter fun i => (X i : MvPolynomial ι F) ∈ S
  let B : Finset ι := Finset.univ.filter fun i => (1 - X i : MvPolynomial ι F) ∈ S
  have hS_eq : S = A.image X ∪ B.image fun i => (1 - X i : MvPolynomial ι F) := by
    ext f; simp only [A, B, mem_union, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun hf => ?_, fun h => by rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi⟩
    rcases Psatz.mem_boxIneqs.mp (hS hf) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, hf, rfl⟩
    · exact Or.inr ⟨i, hf, rfl⟩
  have hdisj : Disjoint (A.image X) (B.image fun i => (1 - X i : MvPolynomial ι F)) :=
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hf₁
      obtain ⟨j, _, hj⟩ := mem_image.mp hf₂
      exact X_ne_one_sub_X i j hj.symm
  refine ⟨A, B, ?_, ?_⟩
  · rw [hS_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ X_injective,
      Finset.card_image_of_injective _ one_sub_X_injective]
  · rw [hS_eq, Finset.prod_union hdisj, Finset.prod_image fun _ _ _ _ h => X_injective h,
      Finset.prod_image fun _ _ _ _ h => one_sub_X_injective h]

private lemma cond_prefactor_nonneg [LinearOrder F] [IsStrictOrderedRing F]
    {n k a b : ℕ} {r : F} (hr₁ : (k : F) < r) (hr₂ : r < (n : F) - (k : F))
    (hab : a + b ≤ k + 1) (h2k : 2 * k < n) :
    0 ≤ (descPochhammer F a).eval r * (descPochhammer F b).eval ((n : F) - r) /
      (descPochhammer F (a + b)).eval (n : F) := by
  have ha : (a : F) - 1 < r := by
    have : (a : F) ≤ (k : F) + 1 := by exact_mod_cast (by omega : a ≤ k + 1)
    linarith
  have hb : (b : F) - 1 < (n : F) - r := by
    have : (b : F) ≤ (k : F) + 1 := by exact_mod_cast (by omega : b ≤ k + 1)
    linarith
  have hle : ((a + b : ℕ) : F) - 1 < (n : F) := by
    have : ((a + b : ℕ) : F) ≤ (n : F) := Nat.cast_le.mpr (by omega)
    linarith
  exact div_nonneg (mul_nonneg (descPochhammer_pos ha).le (descPochhammer_pos hb).le)
    (descPochhammer_pos hle).le

private lemma map_mul_box_prod_pow_two [Fintype ι] (r : F)
    (S : Finset (MvPolynomial ι F)) (hS : ↑S ⊆ Psatz.boxIneqs ι F)
    (q : MvPolynomial ι F) :
    knapsackLinearMap r (q * (∏ f ∈ S, f) ^ 2) =
      knapsackLinearMap r (q * ∏ f ∈ S, f) := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | insert f S hf ih =>
    have hf' := hS (Finset.mem_insert_self f S)
    have hS' : ↑S ⊆ Psatz.boxIneqs ι F :=
      fun p hp => hS (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hf, mul_pow, ← mul_assoc, ih hS', mul_assoc]
    have hdiff := congrArg (knapsackLinearMap r)
      (show q * (f ^ 2 * ∏ g ∈ S, g) - q * (f * ∏ g ∈ S, g) =
        (q * ∏ g ∈ S, g) * (f ^ 2 - f) by ring)
    have hzero : knapsackLinearMap r ((q * ∏ g ∈ S, g) * (f ^ 2 - f)) = 0 := by
      rcases Psatz.mem_boxIneqs.mp hf' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact knapsackLinearMap_mul_boolAxiom r _ i
      · rw [show (1 - X i : MvPolynomial ι F) ^ 2 - (1 - X i) = boolAxiom i by
          unfold boolAxiom
          ring]
        exact knapsackLinearMap_mul_boolAxiom r _ i
    rw [map_sub, hzero, sub_eq_zero] at hdiff
    exact hdiff

private lemma knapsackLinearMap_boxProd_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    {S : Finset (MvPolynomial ι F)} (hS : ↑S ⊆ Psatz.boxIneqs ι F) (hd : S.card ≤ k + 1) :
    0 ≤ knapsackLinearMap r (∏ f ∈ S, f) := by
  classical
  obtain ⟨A, B, hcard, hprod⟩ := boxIneqs_split hS
  rw [hprod]
  by_cases hAB : Disjoint A B
  · rw [knapsackLinearMap_prod_X_mul_prod_one_sub_X r hAB]
    exact cond_prefactor_nonneg hr₁ hr₂ (by lia) (two_mul_lt_card_of_bounds hr₁ hr₂)
  · obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hAB
    rw [← Finset.mul_prod_erase A (fun j => (X j : MvPolynomial ι F)) hiA,
      ← Finset.mul_prod_erase B (fun j => (1 - X j : MvPolynomial ι F)) hiB]
    have hmul : ((X i : MvPolynomial ι F) * ∏ j ∈ A.erase i, X j) *
        ((1 - X i) * ∏ j ∈ B.erase i, (1 - X j)) =
          -((∏ j ∈ A.erase i, X j) * ∏ j ∈ B.erase i, (1 - X j)) * boolAxiom i := by
      rw [boolAxiom]
      ring
    rw [hmul, knapsackLinearMap_mul_boolAxiom]

private lemma knapsackLinearMap_sq_mul_boxProd_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (s : MvPolynomial ι F) {S : Finset (MvPolynomial ι F)} (hS : ↑S ⊆ Psatz.boxIneqs ι F)
    (hdeg : 2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ k + 1) :
    0 ≤ knapsackLinearMap r (s ^ 2 * ∏ f ∈ S, f) := by
  have hSdeg : ∑ f ∈ S, f.totalDegree = S.card := by
    rw [Finset.sum_congr rfl fun f hf => totalDegree_eq_one_of_mem_boxIneqs (hS hf)]; simp
  rw [hSdeg] at hdeg
  have hn := two_mul_lt_card_of_bounds hr₁ hr₂
  by_cases hbudget : 2 * (s.totalDegree + S.card) ≤ Fintype.card ι
  · rw [← map_mul_box_prod_pow_two r S hS, ← mul_pow]
    have : (s * ∏ f ∈ S, f).totalDegree ≤ s.totalDegree + S.card := by
      total_degree [fun f (hf : f ∈ S) => (totalDegree_eq_one_of_mem_boxIneqs (hS hf)).le]
    exact knapsackLinearMap_sq_nonneg hr₁ hr₂ _ (by lia)
  · have hs : s.totalDegree = 0 := by lia
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hs, ← map_pow, C_mul', map_smul,
      smul_eq_mul]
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
    flipAlgHom f ∈ Psatz.boxIneqs ι F := by
  rcases Psatz.mem_boxIneqs.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa [flipAlgHom] using Psatz.one_sub_X_mem_boxIneqs (R := F) i
  · simpa [flipAlgHom] using Psatz.X_mem_boxIneqs (R := F) i

/-- For `n ≥ 1` and any `r`, there is no degree-`0` box-inequality Positivstellensatz refutation. -/
private theorem Psatz.not_refutableInDegree_zero_subsetSumPoly_one [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ¬ Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) 0 := by
  refine (Psatz.PseudoExpectation.ofEval (d := 0) (0 : ι → F) ?_ ?_).not_refutableInDegree
  · intro f hf
    rcases Psatz.mem_boxIneqs.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  · intro g hg q hq
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · have hq0 : q = 0 := by
        by_contra hne
        have hg0 : subsetSumPoly (fun _ : ι => (1 : F)) r ≠ 0 := fun h => by
          have := totalDegree_subsetSumPoly_one (ι := ι) (F := F) r
          simp [h] at this
        rw [totalDegree_mul_of_isDomain hne hg0, totalDegree_subsetSumPoly_one] at hq
        omega
      simp [hq0]
    · rw [Psatz.eq_zero_of_totalDegree_mul_le_one hg (hq.trans (by omega)), map_zero]

/-- Degree-`1` box-inequality Positivstellensatz refutation for `r < 0`:
`(-r)⁻¹ * ((r - ∑ Xᵢ) + ∑ Xᵢ) = -1`. -/
private theorem Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F} (hr : r < 0) :
    Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) 1 := by
  let c : F := (-r)⁻¹
  have := totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) r
  refine Psatz.RefutableInDegree.of_sum (ι := Unit) (κ := ι)
    (fun _ => C c) (fun _ => subsetSumPoly (fun _ : ι => (1 : F)) r)
    (fun i => ⟨{X i}, c, 1⟩)
    (fun _ => Set.mem_insert _ _)
    (fun _ => by total_degree)
    (fun i => by simp [Psatz.X_mem_boxIneqs])
    (fun _ => inv_nonneg.mpr (neg_nonneg.mpr hr.le))
    (fun i => by simp [Psatz.Summand.degree_def, totalDegree_X])
    ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, Psatz.Summand.toPoly_def, one_pow, mul_one,
    Finset.prod_singleton, subsetSumPoly, map_one, one_mul, mul_sub, Finset.mul_sum]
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
        (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) d ↔ 1 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact Psatz.not_refutableInDegree_zero_subsetSumPoly_one r
      (h.mono Set.Subset.rfl Set.Subset.rfl (by omega))
  · intro hd
    rcases hr with hr | hr
    · exact (Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero hr).mono
        Set.Subset.rfl Set.Subset.rfl hd
    · exact (Psatz.refutableInDegree_subsetSumPoly_one_sub (fun _ => flipAlgHom_mem_boxIneqs)
        (Psatz.refutableInDegree_one_subsetSumPoly_one_of_lt_zero (sub_neg.mpr hr))).mono
        Set.Subset.rfl Set.Subset.rfl hd

/-- Degree-`(j + 2)` falling-factorial box-inequality Positivstellensatz refutation for
`j < r < j + 1`, adapting [Lee, Prakash, de Wolf and Yuen, Theorem 4.3 and Lemma 4.4]
[LeePrakashDeWolfYuen2016] by using box factors `Xᵢ` directly in place of squares `Xᵢ²`. -/
private theorem Psatz.refutableInDegree_add_two_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} {r : F}
    (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    Psatz.RefutableInDegree (Psatz.boxIneqs ι F)
      (insert (subsetSumPoly (fun _ : ι => (1 : F)) r) (Psatz.booleanAxioms ι F)) (j + 2) := by
  classical
  obtain ⟨c, q, b, hc, hqdeg, hbdeg, hid⟩ :=
    exists_normalized_descPochhammer_certificate (ι := ι) le_rfl hr₁ hr₂
  simp only [one_mul, pow_one] at hqdeg hbdeg hid
  refine Psatz.RefutableInDegree.of_sum (Option.elim' q b)
    (Option.elim' (subsetSumPoly (fun _ : ι => (1 : F)) r) boolAxiom)
    (fun T : {T : Finset ι // T ∈ Finset.univ.powersetCard (j + 2)} =>
      ⟨T.val.image X, c * ((j + 2).factorial : F), 1⟩)
    (fun o => by
      cases o
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Psatz.X_sq_sub_X_mem_booleanAxioms _))
    (fun o => by cases o <;> simp only [Option.elim'_none, Option.elim'_some] <;>
      [exact hqdeg; exact hbdeg _])
    (fun _ _ hf => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hf)
      exact Psatz.X_mem_boxIneqs i)
    (fun _ => mul_nonneg hc.le (Nat.cast_nonneg _))
    (fun T => by
      simp only [Psatz.Summand.degree_def, totalDegree_one, mul_zero, zero_add,
        Finset.sum_image fun _ _ _ _ h => X_injective h, totalDegree_X, Finset.sum_const,
        smul_eq_mul, mul_one, (mem_powersetCard.mp T.property).right, le_rfl])
    ?_
  rw [Fintype.sum_option]
  have hsumT :
      ∑ T : {T : Finset ι // T ∈ Finset.univ.powersetCard (j + 2)},
        (⟨T.val.image X, c * ((j + 2).factorial : F), 1⟩ : Psatz.Summand ι F).toPoly =
        C (c * ((j + 2).factorial : F)) *
          ∑ T ∈ Finset.univ.powersetCard (j + 2), ∏ i ∈ T, (X i : MvPolynomial ι F) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.univ.powersetCard (j + 2))]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Psatz.Summand.toPoly_def, one_pow, mul_one,
      Finset.prod_image fun _ _ _ _ h => X_injective h]
  simpa only [Option.elim'_none, Option.elim'_some, hsumT] using hid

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
      min j (Fintype.card ι - 1 - j) + 2 ≤ d := by
  set n := Fintype.card ι
  set k := min j (n - 1 - j)
  constructor
  · intro h
    by_contra hd
    have hk₁ : (k : F) < r := lt_of_le_of_lt (Nat.cast_le.mpr (min_le_left _ _)) hr₁
    have hk₂ : r < (n : F) - (k : F) := by
      have hknF : ((k + j + 1 : ℕ) : F) ≤ (n : F) := Nat.cast_le.mpr (by omega)
      push_cast at hknF
      linarith
    exact Psatz.not_refutableInDegree_subsetSumPoly_one hk₁ hk₂ (by omega) h
  · intro hd
    rcases le_total j (n - 1 - j) with hjk | hjk
    · rw [show k = j from min_eq_left hjk] at hd
      exact (Psatz.refutableInDegree_add_two_of_lt_succ hr₁ hr₂).mono
        Set.Subset.rfl Set.Subset.rfl hd
    · obtain ⟨hr₁', hr₂'⟩ := sub_bounds_of_lt_succ hj hr₁ hr₂
      rw [show k = n - 1 - j from min_eq_right hjk] at hd
      exact (Psatz.refutableInDegree_subsetSumPoly_one_sub (fun _ => flipAlgHom_mem_boxIneqs)
        (Psatz.refutableInDegree_add_two_of_lt_succ hr₁' hr₂')).mono
          Set.Subset.rfl Set.Subset.rfl hd

end BoxInequalities

end Cslib.Logic.PL.SOS
