/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Sparse polynomial equations over `𝔽₂`, common-zero counting, and heavy-variable branching

A sparse degree-`k` polynomial over `𝔽₂` on the Boolean cube `ι → Bool` is represented by a finite
family `𝓜 : Finset (Finset ι)` of monomials `M ⊆ ι` of size at most `k`, evaluated in any
commutative ring `R` via `Cslib.BitString.monomialSum R 𝓜 x = ∑ M ∈ 𝓜, monomial R M x` and lifted
to `MvPolynomial ι R` via `Cslib.BitString.monomialSumPoly R 𝓜`.

Over `ZMod 2`, `monomialSum (ZMod 2) 𝓜 x = 0` holds if and only if the integer evaluation
`monomialSum ℤ 𝓜 x` is even (`Cslib.BitString.monomialSum_zmod_two_eq_zero_iff_even`). Consequently,
the number of common zeros `Cslib.BitString.commonZeroCount I P` of a system `{P i}_{i ∈ I}` of
polynomial equations over `𝔽₂` equals the sum over the Boolean cube of the product of evenness
indicators of their integer evaluations
(`Cslib.BitString.sum_prod_even_monomialSum_eq_commonZeroCount`).

Combining this identity with the Beigel–Tarui parity-amplifying polynomials and shared-`V`
truncation from `CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier` [Toda][Toda1991],
[Arora and Barak, Section 17.4][AroraBarak09]:
* Substituting any family of polynomials `q : ι → MvPolynomial σ R` of total degree at most `d₀`
  into `monomialSumPoly R (P i)` of degree at most `k` produces a lifted polynomial of total degree
  at most `k * d₀` (`Cslib.BitString.totalDegree_eval₂_monomialSumPoly_le`), so the truncated
  shared-`V` product `S_ℓ(∏ i ∈ I, B_i(V))` has total degree at most `(k * d₀) * (#I + 2 * (ℓ - 1))`
  (`Cslib.BitString.totalDegree_sumCoeffsBelow_prod_parityFactor_eval₂_le`).
* Summing the truncated product over `x : ι → Bool` recovers `commonZeroCount I P` modulo `2 ^ ℓ`
  (`Cslib.BitString.sum_sumCoeffsBelow_prod_parityFactor_modEq_commonZeroCount`), and recovers
  `commonZeroCount I P` on the nose via `(· % 2 ^ ℓ)` whenever `Fintype.card ι < ℓ`
  (`Cslib.BitString.emod_sum_sumCoeffsBelow_prod_parityFactor_eq_commonZeroCount`).

Finally, for any system of equations with variable scopes `scope : κ → Finset ι`, candidate
variable set `V` and positive incidence threshold `1 ≤ b₀`, the set
`Cslib.BitString.heavyVars V F scope b₀` of variables in `V` appearing in more than `b₀` scopes has
cardinality at most `totalIncidence F scope / b₀` (`Cslib.BitString.card_heavyVars_le_div`). When
the scopes lie in `V` (`∀ i ∈ F, scope i ⊆ V`), every remaining variable in
`V \ heavyVars V F scope b₀` (and in any post-branching restricted equation scope when
`∀ i ∈ I, equationScope (P i) ⊆ V`) has incidence at most `b₀`. Branching on all
`2 ^ #S` assignments to a variable subset `S` and simplifying each equation via
`Cslib.BitString.restrictMonomials` preserves degree bounds, never increases the number of
monomials per equation, and decomposes `commonZeroCount` additively across the branches
(`Cslib.BitString.commonZeroCount_eq_sum_branches`).

## Main definitions

* `Cslib.BitString.monomialSum`: evaluation `∑ M ∈ 𝓜, monomial R M x` of a family of monomials.
* `Cslib.BitString.monomialPoly`, `Cslib.BitString.monomialSumPoly`: formal multilinear polynomial
  lifts in `MvPolynomial ι R`.
* `Cslib.BitString.IsCommonZero`, `Cslib.BitString.commonZeroCount`: common zeros of a system of
  `𝔽₂` polynomial equations on `ι → Bool` and their count.
* `Cslib.BitString.varIncidence`, `Cslib.BitString.totalIncidence`, `Cslib.BitString.heavyVars`:
  variable-equation incidence counts and heavy-variable set above threshold `b₀`.
* `Cslib.BitString.restrictMonomials`: reducing a monomial family modulo `2` after specializing
  the variables in `S`.
* `Cslib.BitString.parityBaseDigitCleared`, `Cslib.BitString.hPolyCleared`,
  `Cslib.BitString.parityFactorCleared`, `Cslib.BitString.clearedMonomialPoly`,
  `Cslib.BitString.clearedMonomialSumPoly`: cleared-denominator parity factors and degree-`k`
  homogenized monomial sums from §5.4 and Appendix B.2.

## Main results

* `Cslib.BitString.monomialSum_zmod_two_eq_zero_iff_even`: `𝔽₂` vanishing iff even `ℤ` evaluation.
* `Cslib.BitString.sum_prod_even_monomialSum_eq_commonZeroCount`: equation (5.1) expressing
  `commonZeroCount` as the cube sum of products of evenness indicators.
* `Cslib.BitString.totalDegree_sumCoeffsBelow_prod_parityFactor_eval₂_le`: total-degree bound
  `(k * d₀) * (#I + 2 * (ℓ - 1))` for the truncated product under degree-`d₀` replacements.
* `Cslib.BitString.emod_sum_sumCoeffsBelow_prod_parityFactor_eq_commonZeroCount`: exact recovery of
  `commonZeroCount` modulo `2 ^ ℓ` when `Fintype.card ι < ℓ`.
* `Cslib.BitString.card_heavyVars_le_div` and `Cslib.BitString.varIncidence_sdiff_heavyVars_le`:
  heavy-variable cardinality bound and light-variable incidence bound.
* `Cslib.BitString.monomialSum_zmod_two_restrictMonomials` and
  `Cslib.BitString.commonZeroCount_eq_sum_branches`: exact `𝔽₂` specialization and additive branch
  decomposition of `commonZeroCount`.
* `Cslib.BitString.prod_parityFactorCleared_mul`,
  `Cslib.BitString.coeffNorm1_clearedMonomialSumPoly_le`, and
  `Cslib.BitString.coeffNorm1_coeff_parityFactorCleared_le`: cleared-denominator homogenization
  ($\Delta = d_{\text{den}}^k$, $\Gamma = \Delta^{2\ell-1}$, $\Omega = \Gamma^{\#I}$) and numerator
  `ℓ₁`-norm bounds from §5.4 and Appendix B.2.

## References

* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
  (Sections 5.1, 5.3, 5.4, 5.5, and Appendix B.2)
-/

@[expose] public noncomputable section

namespace Cslib.BitString

open Finset MvPolynomial

variable {ι κ σ R : Type*}

/-! ### 1. Monomial sums, integer lifts, and `commonZeroCount` -/

/-- The sum of the monomials in `𝓜 : Finset (Finset ι)` evaluated at `x : ι → Bool` in `R`. -/
def monomialSum (R : Type*) [CommRing R] (𝓜 : Finset (Finset ι)) (x : ι → Bool) : R :=
  ∑ M ∈ 𝓜, monomial R M x

/-- The empty family of monomials evaluates to `0`. -/
@[simp]
theorem monomialSum_empty (R : Type*) [CommRing R] (x : ι → Bool) :
    monomialSum R (∅ : Finset (Finset ι)) x = 0 := by
  simp only [monomialSum, sum_empty]

/-- A singleton family `{M}` evaluates to `monomial R M x`. -/
@[simp]
theorem monomialSum_singleton (R : Type*) [CommRing R] (M : Finset ι) (x : ι → Bool) :
    monomialSum R {M} x = monomial R M x := by
  simp only [monomialSum, sum_singleton]

/-- `monomialSum R 𝓜 x` equals the cast to `R` of the number of monomials `M ∈ 𝓜` satisfied by
`x`. -/
theorem monomialSum_eq_card_filter (R : Type*) [CommRing R] (𝓜 : Finset (Finset ι))
    (x : ι → Bool) :
    monomialSum R 𝓜 x = (#{M ∈ 𝓜 | ∀ v ∈ M, x v = true} : R) := by
  simp only [monomialSum, monomial_apply, sum_boole]

/-- A monomial sum vanishes in `ZMod 2` at `x` if and only if its integer lift `monomialSum ℤ 𝓜 x`
is even. -/
theorem monomialSum_zmod_two_eq_zero_iff_even (𝓜 : Finset (Finset ι)) (x : ι → Bool) :
    monomialSum (ZMod 2) 𝓜 x = 0 ↔ Even (monomialSum ℤ 𝓜 x) := by
  rw [monomialSum_eq_card_filter (ZMod 2), monomialSum_eq_card_filter ℤ,
    ZMod.natCast_eq_zero_iff_even, Int.even_natCast]

/-- An assignment `x : ι → Bool` is a common zero of the family `{P i}_{i ∈ I}` over `𝔽₂` if every
equation `P i` (`i ∈ I`) evaluates to `0` in `ZMod 2` at `x`. -/
def IsCommonZero (I : Finset κ) (P : κ → Finset (Finset ι)) (x : ι → Bool) : Prop :=
  ∀ i ∈ I, monomialSum (ZMod 2) (P i) x = 0

instance instDecidableIsCommonZero (I : Finset κ) (P : κ → Finset (Finset ι))
    (x : ι → Bool) : Decidable (IsCommonZero I P x) := by
  unfold IsCommonZero
  infer_instance

/-- `x` is a common zero over `𝔽₂` if and only if all integer evaluations `monomialSum ℤ (P i) x`
(`i ∈ I`) are even. -/
theorem isCommonZero_iff_forall_even (I : Finset κ) (P : κ → Finset (Finset ι)) (x : ι → Bool) :
    IsCommonZero I P x ↔ ∀ i ∈ I, Even (monomialSum ℤ (P i) x) :=
  forall₂_congr fun i _ => monomialSum_zmod_two_eq_zero_iff_even (P i) x

/-- The number of common zeros `x : ι → Bool` of the polynomial system `{P i}_{i ∈ I}` over `𝔽₂`. -/
def commonZeroCount [Fintype ι] [DecidableEq ι] (I : Finset κ) (P : κ → Finset (Finset ι)) : ℕ :=
  #{x : ι → Bool | IsCommonZero I P x}

/-- At any assignment `x`, the product of the evenness indicators of `monomialSum ℤ (P i) x` over
`i ∈ I` is `1` if `IsCommonZero I P x` and `0` otherwise. -/
theorem prod_even_monomialSum_eq_ite (I : Finset κ) (P : κ → Finset (Finset ι)) (x : ι → Bool) :
    (∏ i ∈ I, if Even (monomialSum ℤ (P i) x) then (1 : ℤ) else 0) =
      if IsCommonZero I P x then 1 else 0 := by
  simp only [prod_boole, isCommonZero_iff_forall_even]

/-- **Equation (5.1)**: the common-zero count of `{P i}_{i ∈ I}` over `𝔽₂` equals the sum over the
Boolean cube of the product of evenness indicators of the integer lifts `monomialSum ℤ (P i) x`. -/
theorem sum_prod_even_monomialSum_eq_commonZeroCount [Fintype ι] [DecidableEq ι] (I : Finset κ)
    (P : κ → Finset (Finset ι)) :
    (∑ x : ι → Bool, ∏ i ∈ I, if Even (monomialSum ℤ (P i) x) then (1 : ℤ) else 0) =
      commonZeroCount I P := by
  simp only [prod_even_monomialSum_eq_ite, commonZeroCount, sum_boole]

/-- An empty system of equations has `2 ^ Fintype.card ι` common zeros. -/
@[simp]
theorem commonZeroCount_empty [Fintype ι] [DecidableEq ι] (P : κ → Finset (Finset ι)) :
    commonZeroCount (∅ : Finset κ) P = 2 ^ Fintype.card ι := by
  simp [commonZeroCount, IsCommonZero]

/-- If some equation `i ∈ I` is the constant polynomial `1` (`P i = {∅}`), there are no common
zeros. -/
theorem commonZeroCount_eq_zero_of_singleton_empty [Fintype ι] [DecidableEq ι] {I : Finset κ}
    {P : κ → Finset (Finset ι)} {i : κ} (hi : i ∈ I) (hP : P i = {∅}) :
    commonZeroCount I P = 0 := by
  simp only [commonZeroCount, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ hcz => by simpa [hP] using hcz i hi

/-- `commonZeroCount I P` is at most `2 ^ Fintype.card ι`. -/
theorem commonZeroCount_le_two_pow [Fintype ι] [DecidableEq ι] (I : Finset κ)
    (P : κ → Finset (Finset ι)) :
    commonZeroCount I P ≤ 2 ^ Fintype.card ι := by
  simpa [commonZeroCount, Fintype.card_fun] using
    card_filter_le (univ : Finset (ι → Bool)) (IsCommonZero I P)

/-! ### 2. Formal multilinear lifts and replacement total-degree bounds -/

/-- The formal multilinear monomial `∏ v ∈ M, X v` in `MvPolynomial ι R`. -/
def monomialPoly (R : Type*) [CommSemiring R] (M : Finset ι) : MvPolynomial ι R :=
  ∏ v ∈ M, X v

/-- The formal multilinear polynomial `∑ M ∈ 𝓜, ∏ v ∈ M, X v` in `MvPolynomial ι R`. -/
def monomialSumPoly (R : Type*) [CommSemiring R] (𝓜 : Finset (Finset ι)) : MvPolynomial ι R :=
  ∑ M ∈ 𝓜, monomialPoly R M

/-- Evaluating `monomialPoly R M` at `v ↦ bitVal R (x v)` gives `monomial R M x`. -/
@[simp]
theorem aeval_bitVal_monomialPoly (R : Type*) [CommRing R] (M : Finset ι) (x : ι → Bool) :
    aeval (fun v => bitVal R (x v)) (monomialPoly R M) = monomial R M x := by
  simp only [monomialPoly, monomial, map_prod, aeval_X]

/-- Evaluating `monomialSumPoly R 𝓜` at `v ↦ bitVal R (x v)` gives `monomialSum R 𝓜 x`. -/
@[simp]
theorem aeval_bitVal_monomialSumPoly (R : Type*) [CommRing R] (𝓜 : Finset (Finset ι))
    (x : ι → Bool) :
    aeval (fun v => bitVal R (x v)) (monomialSumPoly R 𝓜) = monomialSum R 𝓜 x := by
  simp only [monomialSumPoly, monomialSum, map_sum, aeval_bitVal_monomialPoly]

/-- Evaluating `monomialPoly R M` via `eval₂ f q` gives `∏ v ∈ M, q v`. -/
theorem eval₂_monomialPoly {S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : ι → S) (M : Finset ι) :
    (monomialPoly R M).eval₂ f q = ∏ v ∈ M, q v := by
  simp only [monomialPoly, eval₂_prod, eval₂_X]

/-- Substituting polynomials `q v` of total degree at most `d₀` into `monomialPoly R M` produces a
polynomial of total degree at most `#M * d₀`. -/
theorem totalDegree_eval₂_monomialPoly_le [CommSemiring R] (f : R →+* MvPolynomial σ R)
    (q : ι → MvPolynomial σ R) {M : Finset ι} {d₀ : ℕ}
    (hq : ∀ v ∈ M, (q v).totalDegree ≤ d₀) :
    ((monomialPoly R M).eval₂ f q).totalDegree ≤ #M * d₀ :=
  eval₂_monomialPoly f q M ▸ totalDegree_finsetProd_le_card_mul hq

/-- Substituting polynomials `q v` of total degree at most `d₀` into `monomialSumPoly R 𝓜` of
degree at most `k` produces a polynomial of total degree at most `k * d₀`. -/
theorem totalDegree_eval₂_monomialSumPoly_le [CommSemiring R] (f : R →+* MvPolynomial σ R)
    (q : ι → MvPolynomial σ R) {𝓜 : Finset (Finset ι)} {k d₀ : ℕ}
    (hk : ∀ M ∈ 𝓜, #M ≤ k)
    (hq : ∀ M ∈ 𝓜, ∀ v ∈ M, (q v).totalDegree ≤ d₀) :
    ((monomialSumPoly R 𝓜).eval₂ f q).totalDegree ≤ k * d₀ := by
  rw [monomialSumPoly, eval₂_sum]
  exact totalDegree_finsetSum_le fun M hM =>
    (totalDegree_eval₂_monomialPoly_le f q (hq M hM)).trans (Nat.mul_le_mul_right d₀ (hk M hM))

/-! ### 3. Truncated parity-factor degree bound (eq. 5.5) and count recovery (eq. 5.4) -/

/-- **Equation (5.5) (truncated product degree bound under variable replacement)**: under the same
hypotheses, the truncated sum `S_ℓ(∏ i ∈ I, B_i(V))` has total degree at most
`(k * d₀) * (#I + 2 * (ℓ - 1))`. -/
theorem totalDegree_sumCoeffsBelow_prod_parityFactor_eval₂_le [CommRing R] (I : Finset κ)
    {P : κ → Finset (Finset ι)} (ℓ : ℕ) {k d₀ : ℕ}
    (f : R →+* MvPolynomial σ R) (q : κ → ι → MvPolynomial σ R)
    (hk : ∀ i ∈ I, ∀ M ∈ P i, #M ≤ k)
    (hq : ∀ i ∈ I, ∀ M ∈ P i, ∀ v ∈ M, (q i v).totalDegree ≤ d₀) :
    (Polynomial.sumCoeffsBelow ℓ
      (∏ i ∈ I, Polynomial.parityFactor ℓ ((monomialSumPoly R (P i)).eval₂ f (q i)))).totalDegree ≤
      (k * d₀) * (#I + 2 * (ℓ - 1)) :=
  Polynomial.totalDegree_sumCoeffsBelow_prod_parityFactor_le I ℓ fun i hi =>
    totalDegree_eval₂_monomialSumPoly_le f (q i) (hk i hi) (hq i hi)

/-- `Polynomial.sumCoeffsBelow ℓ` commutes with finite sums. -/
theorem sumCoeffsBelow_sum {α A : Type*} [Semiring A] (s : Finset α) (ℓ : ℕ)
    (F : α → Polynomial A) :
    Polynomial.sumCoeffsBelow ℓ (∑ a ∈ s, F a) =
      ∑ a ∈ s, Polynomial.sumCoeffsBelow ℓ (F a) := by
  simp only [Polynomial.sumCoeffsBelow, Polynomial.finsetSum_coeff]
  exact sum_comm

/-- **Equation (5.4) (congruence modulo `2 ^ ℓ`)**: summing the truncated product of parity factors
of `monomialSum ℤ (P i) x` over `x : ι → Bool` recovers `commonZeroCount I P` modulo `2 ^ ℓ`. -/
theorem sum_sumCoeffsBelow_prod_parityFactor_modEq_commonZeroCount [Fintype ι] [DecidableEq ι]
    (I : Finset κ) (P : κ → Finset (Finset ι)) (ℓ : ℕ) :
    (∑ x : ι → Bool,
      Polynomial.sumCoeffsBelow ℓ (∏ i ∈ I, Polynomial.parityFactor ℓ (monomialSum ℤ (P i) x))) ≡
      (commonZeroCount I P : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
  rw [← sum_prod_even_monomialSum_eq_commonZeroCount I P]
  exact Int.ModEq.sum fun x _ =>
    Polynomial.sumCoeffsBelow_prod_parityFactor_modEq I ℓ (fun i => monomialSum ℤ (P i) x)

/-- **Equation (5.4) (exact recovery via `% 2 ^ ℓ`)**: when `Fintype.card ι < ℓ` (in particular for
`ℓ = Fintype.card ι + 1`), reducing the cube sum of truncated parity-factor products modulo
`2 ^ ℓ` recovers `commonZeroCount I P` on the nose. -/
theorem emod_sum_sumCoeffsBelow_prod_parityFactor_eq_commonZeroCount [Fintype ι] [DecidableEq ι]
    (I : Finset κ) (P : κ → Finset (Finset ι)) {ℓ : ℕ} (hℓ : Fintype.card ι < ℓ) :
    (∑ x : ι → Bool,
      Polynomial.sumCoeffsBelow ℓ (∏ i ∈ I, Polynomial.parityFactor ℓ (monomialSum ℤ (P i) x))) %
      ((2 : ℤ) ^ ℓ) = commonZeroCount I P := by
  rw [(sum_sumCoeffsBelow_prod_parityFactor_modEq_commonZeroCount I P ℓ).eq,
    Int.emod_eq_of_lt (Nat.cast_nonneg _)]
  exact_mod_cast (commonZeroCount_le_two_pow I P).trans_lt
    (Nat.pow_lt_pow_right (by omega) hℓ)

/-! ### 4. Heavy-variable incidence bounds (§5.5) -/

/-- The number of constraints `i ∈ F` whose scope `scope i` contains variable `v`. -/
def varIncidence [DecidableEq ι] (F : Finset κ) (scope : κ → Finset ι) (v : ι) : ℕ :=
  #{i ∈ F | v ∈ scope i}

/-- The total variable-constraint incidence `∑ i ∈ F, #(scope i)`. -/
def totalIncidence (F : Finset κ) (scope : κ → Finset ι) : ℕ :=
  ∑ i ∈ F, #(scope i)

/-- Double counting over any universe `U`: the incidences of variables in `U` are the sizes of the
scopes cut down to `U`. -/
private theorem sum_varIncidence_eq_sum_card_inter [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) :
    ∑ v ∈ U, varIncidence F scope v = ∑ i ∈ F, #(U ∩ scope i) :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun v i => v ∈ scope i).trans <| by
    simp only [bipartiteBelow, filter_mem_eq_inter]

/-- Double-counting variable-constraint incidences over a universe `U` containing all scopes. -/
theorem sum_varIncidence_eq_totalIncidence [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) (hU : ∀ i ∈ F, scope i ⊆ U) :
    ∑ v ∈ U, varIncidence F scope v = totalIncidence F scope := by
  rw [sum_varIncidence_eq_sum_card_inter, totalIncidence]
  exact sum_congr rfl fun i hi => by rw [inter_eq_right.mpr (hU i hi)]

/-- Over any universe `U`, the incidences of variables in `U` are at most the total incidence. -/
theorem sum_varIncidence_le_totalIncidence [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) : ∑ v ∈ U, varIncidence F scope v ≤ totalIncidence F scope := by
  rw [sum_varIncidence_eq_sum_card_inter, totalIncidence]
  exact sum_le_sum fun i _ => card_le_card inter_subset_right

/-- If every constraint in `F` has scope size at most `k`, then `totalIncidence F scope` is at
most `k * #F`. -/
theorem totalIncidence_le_mul_card (F : Finset κ) (scope : κ → Finset ι) {k : ℕ}
    (hk : ∀ i ∈ F, #(scope i) ≤ k) :
    totalIncidence F scope ≤ k * #F := by
  simpa only [totalIncidence, smul_eq_mul, mul_comm] using
    sum_le_card_nsmul F (fun i => #(scope i)) k hk

/-- The set of heavy variables in `U` whose incidence in `F` strictly exceeds `b₀`. -/
def heavyVars [DecidableEq ι] (U : Finset ι) (F : Finset κ) (scope : κ → Finset ι)
    (b₀ : ℕ) : Finset ι :=
  {v ∈ U | b₀ < varIncidence F scope v}

/-- Markov / counting bound: `#(heavyVars U F scope b₀) * (b₀ + 1) ≤ totalIncidence F scope`. -/
theorem card_heavyVars_mul_succ_le_totalIncidence [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) (b₀ : ℕ) :
    #(heavyVars U F scope b₀) * (b₀ + 1) ≤ totalIncidence F scope :=
  (card_nsmul_le_sum _ _ _ fun _ hv => (mem_filter.mp hv).2).trans <|
    (sum_le_sum_of_subset (filter_subset _ U)).trans
      (sum_varIncidence_le_totalIncidence U F scope)

/-- `#(heavyVars U F scope b₀) * b₀ ≤ totalIncidence F scope`. -/
theorem card_heavyVars_mul_le_totalIncidence [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) (b₀ : ℕ) :
    #(heavyVars U F scope b₀) * b₀ ≤ totalIncidence F scope :=
  (Nat.mul_le_mul_left _ (Nat.le_succ b₀)).trans
    (card_heavyVars_mul_succ_le_totalIncidence U F scope b₀)

/-- **§5.5 (heavy-variable cardinality bound)**: for `b₀ > 0`, the number of heavy variables is at
most `totalIncidence F scope / b₀`. -/
theorem card_heavyVars_le_div [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) {b₀ : ℕ} (hb₀ : 0 < b₀) :
    #(heavyVars U F scope b₀) ≤ totalIncidence F scope / b₀ :=
  (Nat.le_div_iff_mul_le hb₀).mpr (card_heavyVars_mul_le_totalIncidence U F scope b₀)

/-- Every variable in `U \ heavyVars U F scope b₀` has incidence at most `b₀`. -/
theorem varIncidence_le_of_mem_sdiff_heavyVars [DecidableEq ι] {U : Finset ι} {F : Finset κ}
    {scope : κ → Finset ι} {b₀ : ℕ} {v : ι} (hv : v ∈ U \ heavyVars U F scope b₀) :
    varIncidence F scope v ≤ b₀ := by
  rw [mem_sdiff, heavyVars, mem_filter, not_and] at hv
  exact Nat.le_of_not_lt (hv.2 hv.1)

/-- Removing `heavyVars U F scope b₀` from every scope reduces the incidence of **every** variable
`v : ι` to at most `b₀`. -/
theorem varIncidence_sdiff_heavyVars_le [DecidableEq ι] (U : Finset ι) (F : Finset κ)
    (scope : κ → Finset ι) (b₀ : ℕ) (hU : ∀ i ∈ F, scope i ⊆ U) (v : ι) :
    varIncidence F (fun i => scope i \ heavyVars U F scope b₀) v ≤ b₀ := by
  by_cases hv : v ∈ U \ heavyVars U F scope b₀
  · exact (card_le_card fun _ hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_sdiff.mp (mem_filter.mp hi).2).1⟩).trans
      (varIncidence_le_of_mem_sdiff_heavyVars hv)
  · suffices varIncidence F (fun i => scope i \ heavyVars U F scope b₀) v = 0 by omega
    rw [varIncidence, card_eq_zero, filter_eq_empty_iff]
    exact fun i hi hvi => hv (mem_sdiff.mpr ⟨hU i hi (mem_sdiff.mp hvi).1, (mem_sdiff.mp hvi).2⟩)

/-! ### 5. Exact branching on a variable subset `S` (§5.5)

The assignment that takes values from a branch `b` on `S` and from `y` outside `S` is Mathlib's
`S.piecewise b y`. -/

/-- A monomial `M` evaluated on `S.piecewise b y` factors into the indicator that `b` is all
`true` on `M ∩ S` times `monomial R (M \ S) y`. -/
theorem monomial_piecewise (R : Type*) [CommRing R] [DecidableEq ι] (S : Finset ι)
    (b y : ι → Bool) (M : Finset ι) :
    monomial R M (S.piecewise b y) =
      (if ∀ v ∈ M ∩ S, b v = true then 1 else 0) * monomial R (M \ S) y := by
  rw [← monomial_apply (R := R) (M ∩ S) b, monomial, monomial, monomial,
    ← prod_inter_mul_prod_sdiff M S]
  congr 1
  · exact prod_congr rfl fun v hv => by simp [Finset.piecewise, (mem_inter.mp hv).2]
  · exact prod_congr rfl fun v hv => by simp [Finset.piecewise, (mem_sdiff.mp hv).2]

/-- The reduced family of monomials in the remaining variables after specializing `S` to `b` and
combining duplicate restricted monomials `M \ S` modulo `2`. -/
def restrictMonomials [DecidableEq ι] (S : Finset ι) (b : ι → Bool)
    (𝓜 : Finset (Finset ι)) : Finset (Finset ι) :=
  {M' ∈ 𝓜.image (· \ S) | Odd #{M ∈ 𝓜 | M \ S = M' ∧ ∀ v ∈ M ∩ S, b v = true}}

/-- Every monomial in `restrictMonomials S b 𝓜` is disjoint from `S`. -/
theorem disjoint_of_mem_restrictMonomials [DecidableEq ι] {S : Finset ι} {b : ι → Bool}
    {𝓜 : Finset (Finset ι)} {M' : Finset ι} (hM' : M' ∈ restrictMonomials S b 𝓜) :
    Disjoint M' S := by
  rcases mem_image.mp (mem_filter.mp hM').1 with ⟨_, _, rfl⟩
  exact sdiff_disjoint

/-- Specializing `S` never increases the degree of any monomial: if `∀ M ∈ 𝓜, #M ≤ k`, then
`∀ M' ∈ restrictMonomials S b 𝓜, #M' ≤ k`. -/
theorem card_le_of_mem_restrictMonomials [DecidableEq ι] {S : Finset ι} {b : ι → Bool}
    {𝓜 : Finset (Finset ι)} {k : ℕ} (hk : ∀ M ∈ 𝓜, #M ≤ k)
    {M' : Finset ι} (hM' : M' ∈ restrictMonomials S b 𝓜) :
    #M' ≤ k := by
  rcases mem_image.mp (mem_filter.mp hM').1 with ⟨M, hM, rfl⟩
  exact (card_le_card sdiff_subset).trans (hk M hM)

/-- Specializing `S` and reducing modulo `2` never increases the number of monomials:
`#(restrictMonomials S b 𝓜) ≤ #𝓜`. -/
theorem card_restrictMonomials_le [DecidableEq ι] (S : Finset ι) (b : ι → Bool)
    (𝓜 : Finset (Finset ι)) :
    #(restrictMonomials S b 𝓜) ≤ #𝓜 :=
  (card_filter_le _ _).trans card_image_le

/-- Over any commutative ring `R`, `monomialSum R 𝓜 (S.piecewise b y)` groups by restricted
monomials `M' ∈ 𝓜.image (· \ S)`. -/
theorem monomialSum_piecewise_eq_sum_image (R : Type*) [CommRing R] [DecidableEq ι]
    (S : Finset ι) (b y : ι → Bool) (𝓜 : Finset (Finset ι)) :
    monomialSum R 𝓜 (S.piecewise b y) =
      ∑ M' ∈ 𝓜.image (· \ S),
        (#{M ∈ 𝓜 | M \ S = M' ∧ ∀ v ∈ M ∩ S, b v = true} : R) * monomial R M' y := by
  rw [monomialSum, ← sum_fiberwise_of_maps_to (fun M hM => mem_image_of_mem (· \ S) hM)]
  refine sum_congr rfl fun M' _ => ?_
  rw [← filter_filter, ← sum_boole, sum_mul]
  exact sum_congr rfl fun M hM => by rw [monomial_piecewise, (mem_filter.mp hM).2]

/-- **§5.5 (exact `𝔽₂` specialization)**: over `ZMod 2`, evaluating `restrictMonomials S b 𝓜` at
`y` equals evaluating the original family `𝓜` at `S.piecewise b y`. -/
theorem monomialSum_zmod_two_restrictMonomials [DecidableEq ι] (S : Finset ι) (b y : ι → Bool)
    (𝓜 : Finset (Finset ι)) :
    monomialSum (ZMod 2) (restrictMonomials S b 𝓜) y =
      monomialSum (ZMod 2) 𝓜 (S.piecewise b y) := by
  rw [monomialSum_piecewise_eq_sum_image, monomialSum, restrictMonomials, sum_filter]
  refine sum_congr rfl fun M' _ => ?_
  rcases Nat.even_or_odd #{M ∈ 𝓜 | M \ S = M' ∧ ∀ v ∈ M ∩ S, b v = true} with he | ⟨m, hm⟩
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), ZMod.natCast_eq_zero_iff_even.mpr he, zero_mul]
  · rw [ite_eq_left ⟨m, hm⟩, hm]
    simp [CharTwo.two_eq_zero]

/-- `S.piecewise b y` is a common zero of `P` if and only if `y` is a common zero of the
specialized system `fun i => restrictMonomials S b (P i)`. -/
theorem isCommonZero_piecewise_iff [DecidableEq ι] (S : Finset ι) (b y : ι → Bool)
    (I : Finset κ) (P : κ → Finset (Finset ι)) :
    IsCommonZero I P (S.piecewise b y) ↔
      IsCommonZero I (fun i => restrictMonomials S b (P i)) y :=
  forall₂_congr fun i _ => by rw [monomialSum_zmod_two_restrictMonomials]

/-- Canonical branch assignments supported on `S` (`false` outside `S`). -/
def branchAssignments [Fintype ι] [DecidableEq ι] (S : Finset ι) : Finset (ι → Bool) :=
  {b : ι → Bool | ∀ v ∉ S, b v = false}

/-- Canonical subproblem assignments supported outside `S` (`false` on `S`). -/
def subproblemAssignments [Fintype ι] [DecidableEq ι] (S : Finset ι) : Finset (ι → Bool) :=
  {y : ι → Bool | ∀ v ∈ S, y v = false}

/-- There are `2 ^ #S` canonical branch assignments in `branchAssignments S`. -/
theorem card_branchAssignments [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    #(branchAssignments S) = 2 ^ #S := by
  trans #(univ : Finset (S → Bool))
  · refine card_nbij' (fun b (v : S) => b v.val)
      (fun g v => if hv : v ∈ S then g ⟨v, hv⟩ else false)
      (fun _ _ => by simp)
      (fun _ _ => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun _ hv => dite_eq_right hv⟩))
      (fun b hb => funext fun v => by
        simp only [mem_coe, branchAssignments, mem_filter, mem_univ, true_and] at hb
        by_cases hv : v ∈ S <;> simp [hv, hb])
      (fun _ _ => funext fun ⟨_, hv⟩ => dite_eq_left hv)
  · simp

/-- The variable scope `⋃ M ∈ 𝓜, M` of a family `𝓜` of monomials. -/
def equationScope [DecidableEq ι] (𝓜 : Finset (Finset ι)) : Finset ι :=
  𝓜.biUnion id

/-- If every monomial in `𝓜` has size at most `k`, then `#(equationScope 𝓜) ≤ k * #𝓜`. -/
theorem card_equationScope_le [DecidableEq ι] {𝓜 : Finset (Finset ι)} {k : ℕ}
    (hk : ∀ M ∈ 𝓜, #M ≤ k) :
    #(equationScope 𝓜) ≤ k * #𝓜 := by
  simpa only [equationScope, mul_comm] using card_biUnion_le_card_mul 𝓜 id k hk

/-- After specializing `S`, the variable scope of `restrictMonomials S b 𝓜` is contained in
`equationScope 𝓜 \ S`. -/
theorem equationScope_restrictMonomials_subset_sdiff [DecidableEq ι] (S : Finset ι)
    (b : ι → Bool) (𝓜 : Finset (Finset ι)) :
    equationScope (restrictMonomials S b 𝓜) ⊆ equationScope 𝓜 \ S := by
  intro v hv
  simp only [equationScope, restrictMonomials, mem_biUnion, mem_filter, mem_image,
    id_eq, mem_sdiff] at hv ⊢
  rcases hv with ⟨_, ⟨⟨M, hM, rfl⟩, _⟩, hvM⟩
  exact ⟨⟨M, hM, (mem_sdiff.mp hvM).1⟩, (mem_sdiff.mp hvM).2⟩

/-- **§5.5 (post-branching incidence bound)**: after branching on the heavy variables
`S = heavyVars U F (fun i => equationScope (P i)) b₀`, every variable `v : ι` appears in at most
`b₀` reduced scopes `equationScope (restrictMonomials S b (P i))` (`i ∈ F`). -/
theorem varIncidence_equationScope_restrictMonomials_heavyVars_le [DecidableEq ι]
    (U : Finset ι) (F : Finset κ) (P : κ → Finset (Finset ι)) (b₀ : ℕ)
    (hU : ∀ i ∈ F, equationScope (P i) ⊆ U) (b : ι → Bool) (v : ι) :
    varIncidence F
      (fun i => equationScope
        (restrictMonomials (heavyVars U F (fun i => equationScope (P i)) b₀) b (P i))) v ≤
      b₀ :=
  (card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    equationScope_restrictMonomials_subset_sdiff _ b (P i) (mem_filter.mp hi).2⟩).trans
    (varIncidence_sdiff_heavyVars_le U F (fun i => equationScope (P i)) b₀ hU v)

/-- **§5.5 (heavy-variable branch count bound)**: for `b₀ > 0`, the number of canonical branches on
`heavyVars U F scope b₀` is at most `2 ^ (totalIncidence F scope / b₀)`. -/
theorem card_branchAssignments_heavyVars_le [Fintype ι] [DecidableEq ι] (U : Finset ι)
    (F : Finset κ) (scope : κ → Finset ι) {b₀ : ℕ} (hb₀ : 0 < b₀) :
    #(branchAssignments (heavyVars U F scope b₀)) ≤ 2 ^ (totalIncidence F scope / b₀) := by
  rw [card_branchAssignments]
  exact Nat.pow_le_pow_right (by omega) (card_heavyVars_le_div U F scope hb₀)

/-- **§5.5 (additive branch decomposition of `commonZeroCount`)**: branching over all canonical
assignments `b ∈ branchAssignments S` to `S` partitions `commonZeroCount I P` into the sum of
common-zero counts on `subproblemAssignments S` of the reduced systems
`fun i => restrictMonomials S b (P i)`. -/
theorem commonZeroCount_eq_sum_branches [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (I : Finset κ) (P : κ → Finset (Finset ι)) :
    commonZeroCount I P =
      ∑ b ∈ branchAssignments S,
        #{y ∈ subproblemAssignments S |
          IsCommonZero I (fun i => restrictMonomials S b (P i)) y} := by
  classical
  simp only [commonZeroCount, card_filter, ← isCommonZero_piecewise_iff, ← sum_product']
  have hinv (x : ι → Bool) :
      S.piecewise (S.piecewise x fun _ => false) (S.piecewise (fun _ => false) x) = x :=
    funext fun v => by by_cases hv : v ∈ S <;> simp [Finset.piecewise, hv]
  refine sum_nbij' (fun x => (S.piecewise x fun _ => false, S.piecewise (fun _ => false) x))
    (fun p => S.piecewise p.1 p.2)
    (fun _ _ => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, fun _ hv => ite_eq_right hv⟩,
       mem_filter.mpr ⟨mem_univ _, fun _ hv => ite_eq_left hv⟩⟩)
    (fun _ _ => mem_univ _) (fun x _ => hinv x) (fun p hp => ?_) (fun x _ => by rw [hinv x])
  simp only [mem_product, branchAssignments, subproblemAssignments, mem_filter,
    mem_univ, true_and] at hp
  ext v <;> by_cases hv : v ∈ S <;> simp [Finset.piecewise, hv, hp.1, hp.2]

/-! ### 6. Cleared-denominator homogenization and `ℓ₁`-norm bounds (§5.4 & Appendix B.2) -/

/-- Cleared-denominator evaluation `a_j * Δ + b_j * A_i` of `parityBaseDigit ℓ j = a_j + b_j X` at
`L_i = A_i / Δ`. -/
def parityBaseDigitCleared {A : Type*} [CommRing A] (ℓ j : ℕ) (Δ A_i : A) : A :=
  ((Polynomial.parityBaseDigit ℓ j).coeff 0 : A) * Δ +
    ((Polynomial.parityBaseDigit ℓ j).coeff 1 : A) * A_i

/-- Homogenization of `parityBaseDigit ℓ j`: `parityBaseDigitCleared ℓ j Δ (Δ * y) =
Δ * evalInt y (parityBaseDigit ℓ j)`. -/
theorem parityBaseDigitCleared_mul {A : Type*} [CommRing A] (ℓ j : ℕ) (Δ y : A) :
    parityBaseDigitCleared ℓ j Δ (Δ * y) =
      Δ * Polynomial.evalInt y (Polynomial.parityBaseDigit ℓ j) := by
  conv_rhs =>
    rw [Polynomial.evalInt, Polynomial.parityBaseDigit_eq_C_add_C_mul_X ℓ j,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  simp only [parityBaseDigitCleared, eq_intCast]
  ring

/-- Cleared-denominator evaluation `A_i * (A_i - Δ)` of `hPoly = X ^ 2 - X` at `L_i = A_i / Δ`. -/
def hPolyCleared {A : Type*} [CommRing A] (Δ A_i : A) : A :=
  A_i * (A_i - Δ)

/-- Homogenization of `hPoly`: `hPolyCleared Δ (Δ * y) = Δ ^ 2 * evalInt y hPoly`. -/
theorem hPolyCleared_mul {A : Type*} [CommRing A] (Δ y : A) :
    hPolyCleared Δ (Δ * y) = Δ ^ 2 * Polynomial.evalInt y Polynomial.hPoly := by
  rw [hPolyCleared, Polynomial.evalInt_hPoly]
  ring

/-- The cleared-denominator parity factor `Γ B_i(V)` with uniform factor denominator
`Γ = Δ ^ (2 * ℓ - 1)`:
`∑ j ∈ range ℓ, C (Δ ^ (2 * (ℓ - 1 - j)) * parityBaseDigitCleared ℓ j Δ A_i *
  hPolyCleared Δ A_i ^ j) * X ^ j`. -/
def parityFactorCleared {A : Type*} [CommRing A] (ℓ : ℕ) (Δ A_i : A) : Polynomial A :=
  ∑ j ∈ range ℓ,
    Polynomial.C
      (Δ ^ (2 * (ℓ - 1 - j)) * parityBaseDigitCleared ℓ j Δ A_i * hPolyCleared Δ A_i ^ j) *
      Polynomial.X ^ j

/-- The `s`-th coefficient of `parityFactorCleared ℓ Δ A_i`. -/
theorem coeff_parityFactorCleared {A : Type*} [CommRing A] (ℓ : ℕ) (Δ A_i : A) (s : ℕ) :
    (parityFactorCleared ℓ Δ A_i).coeff s =
      if s < ℓ then
        Δ ^ (2 * (ℓ - 1 - s)) * parityBaseDigitCleared ℓ s Δ A_i * hPolyCleared Δ A_i ^ s
      else 0 := by
  rw [parityFactorCleared, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]

/-- **§5.4 & Appendix B.2 (single-factor denominator clearing, $\Gamma = \Delta^{2\ell-1}$)**: for
`ℓ ≥ 1`, `parityFactorCleared ℓ Δ (Δ * y) = C (Δ ^ (2 * ℓ - 1)) * parityFactor ℓ y`. -/
theorem parityFactorCleared_mul {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Δ y : A) :
    parityFactorCleared ℓ Δ (Δ * y) =
      Polynomial.C (Δ ^ (2 * ℓ - 1)) * Polynomial.parityFactor ℓ y := by
  rw [parityFactorCleared, Polynomial.parityFactor, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [parityBaseDigitCleared_mul, hPolyCleared_mul, mul_pow, ← pow_mul,
    ← mul_assoc (Polynomial.C _), ← Polynomial.C_mul]
  congr 2
  rw [← show 2 * (ℓ - 1 - j) + 1 + 2 * j = 2 * ℓ - 1 by omega]
  simp only [pow_add, pow_one]
  ring

/-- **§5.4 & Appendix B.2 (product denominator clearing, $\Omega = \Gamma^{\#I}$)**: for `ℓ ≥ 1`,
the product of cleared factors over `i ∈ I` equals `C ((Δ ^ (2 * ℓ - 1)) ^ #I)` times the product
of `parityFactor ℓ (y i)`. -/
theorem prod_parityFactorCleared_mul {A : Type*} [CommRing A] (I : Finset κ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (Δ : A) (y : κ → A) :
    (∏ i ∈ I, parityFactorCleared ℓ Δ (Δ * y i)) =
      Polynomial.C ((Δ ^ (2 * ℓ - 1)) ^ #I) * ∏ i ∈ I, Polynomial.parityFactor ℓ (y i) := by
  simp only [parityFactorCleared_mul hℓ, prod_mul_distrib, prod_const, map_pow]

/-- Scaling a polynomial by `C c` scales `sumCoeffsBelow m` by `c`. -/
theorem sumCoeffsBelow_C_mul {A : Type*} [CommRing A] (c : A) (p : Polynomial A) (m : ℕ) :
    (Polynomial.C c * p).sumCoeffsBelow m = c * p.sumCoeffsBelow m := by
  simp only [Polynomial.sumCoeffsBelow, Polynomial.coeff_C_mul, mul_sum]

/-- **§5.4 (truncated cleared-denominator product)**: for `ℓ ≥ 1`, the sum of the first `m`
coefficients of `∏ i ∈ I, parityFactorCleared ℓ Δ (Δ * y i)` equals `(Δ ^ (2 * ℓ - 1)) ^ #I`
times the sum of the first `m` coefficients of `∏ i ∈ I, parityFactor ℓ (y i)`. -/
theorem sumCoeffsBelow_prod_parityFactorCleared_mul {A : Type*} [CommRing A] (I : Finset κ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Δ : A) (y : κ → A) (m : ℕ) :
    (∏ i ∈ I, parityFactorCleared ℓ Δ (Δ * y i)).sumCoeffsBelow m =
      (Δ ^ (2 * ℓ - 1)) ^ #I * (∏ i ∈ I, Polynomial.parityFactor ℓ (y i)).sumCoeffsBelow m := by
  rw [prod_parityFactorCleared_mul I hℓ Δ y, sumCoeffsBelow_C_mul]

/-- The cleared-denominator monomial `C (d_den ^ (k - #M)) * ∏ v ∈ M, θ v` in `ℤ[X]` for a monomial
`M` of degree at most `k` when each input has denominator `d_den`. -/
def clearedMonomialPoly (d_den : ℤ) (k : ℕ) (θ : ι → Polynomial ℤ) (M : Finset ι) : Polynomial ℤ :=
  Polynomial.C (d_den ^ (k - #M)) * ∏ v ∈ M, θ v

/-- The cleared-denominator monomial sum `A_i = ∑ M ∈ 𝓜, clearedMonomialPoly d_den k θ M` in
`ℤ[X]`. -/
def clearedMonomialSumPoly (d_den : ℤ) (k : ℕ) (θ : ι → Polynomial ℤ)
    (𝓜 : Finset (Finset ι)) : Polynomial ℤ :=
  ∑ M ∈ 𝓜, clearedMonomialPoly d_den k θ M

/-- **Appendix B.2 (monomial numerator norm bound)**: if `d_den.natAbs ≤ B₀`, `#M ≤ k`, and every
`θ v` (`v ∈ M`) has `coeffNorm1 (θ v) ≤ B₀`, then
`coeffNorm1 (clearedMonomialPoly d_den k θ M) ≤ B₀ ^ k`. -/
theorem coeffNorm1_clearedMonomialPoly_le {d_den : ℤ} {k B₀ : ℕ} {θ : ι → Polynomial ℤ}
    {M : Finset ι} (hd : d_den.natAbs ≤ B₀) (hM : #M ≤ k)
    (hθ : ∀ v ∈ M, Polynomial.coeffNorm1 (θ v) ≤ B₀) :
    Polynomial.coeffNorm1 (clearedMonomialPoly d_den k θ M) ≤ B₀ ^ k := by
  refine (Polynomial.coeffNorm1_C_mul_le _ _).trans <|
    (Nat.mul_le_mul (Int.natAbs_pow _ _ ▸ Nat.pow_le_pow_left hd _)
      ((Polynomial.coeffNorm1_prod_le M θ).trans (prod_le_prod hθ))).trans_eq ?_
  rw [prod_const, ← pow_add, Nat.sub_add_cancel hM]

/-- **Appendix B.2 (equation numerator norm bound `∥Δ L_i∥₁ ≤ #𝓜 * B₀ ^ k`)**: under the same
hypotheses for all `M ∈ 𝓜`, `coeffNorm1 (clearedMonomialSumPoly d_den k θ 𝓜) ≤ #𝓜 * B₀ ^ k`. -/
theorem coeffNorm1_clearedMonomialSumPoly_le {d_den : ℤ} {k B₀ : ℕ} {θ : ι → Polynomial ℤ}
    {𝓜 : Finset (Finset ι)} (hd : d_den.natAbs ≤ B₀) (hk : ∀ M ∈ 𝓜, #M ≤ k)
    (hθ : ∀ M ∈ 𝓜, ∀ v ∈ M, Polynomial.coeffNorm1 (θ v) ≤ B₀) :
    Polynomial.coeffNorm1 (clearedMonomialSumPoly d_den k θ 𝓜) ≤ #𝓜 * B₀ ^ k := by
  simpa only [clearedMonomialSumPoly, smul_eq_mul] using (Polynomial.coeffNorm1_sum_le 𝓜 _).trans
    (sum_le_card_nsmul _ _ _ fun M hM => coeffNorm1_clearedMonomialPoly_le hd (hk M hM) (hθ M hM))

/-- **Appendix B.2 (`∥Δ e_j(L_i)∥₁` bound)**: if `coeffNorm1 A_i ≤ B`, then
`coeffNorm1 (parityBaseDigitCleared ℓ j (C Δ) A_i) ≤ coeffNorm1 (parityBaseDigit ℓ j) *
(B + Δ.natAbs)`. -/
theorem coeffNorm1_parityBaseDigitCleared_le (ℓ j : ℕ) (Δ : ℤ) {A_i : Polynomial ℤ} {B : ℕ}
    (hA : Polynomial.coeffNorm1 A_i ≤ B) :
    Polynomial.coeffNorm1 (parityBaseDigitCleared ℓ j (Polynomial.C Δ) A_i) ≤
      Polynomial.coeffNorm1 (Polynomial.parityBaseDigit ℓ j) * (B + Δ.natAbs) := by
  rw [parityBaseDigitCleared, ← eq_intCast Polynomial.C, ← eq_intCast Polynomial.C]
  refine (Polynomial.coeffNorm1_add_le _ _).trans <| (add_le_add
    (Polynomial.coeffNorm1_C_mul_le _ _)
    ((Polynomial.coeffNorm1_C_mul_le _ _).trans (Nat.mul_le_mul_left _ hA))).trans ?_
  rw [Polynomial.coeffNorm1_C, add_comm B, mul_add]
  gcongr <;> exact Polynomial.natAbs_coeff_le_coeffNorm1 _ _

/-- **Appendix B.2 (`∥A_i (A_i - Δ)∥₁` bound)**: if `coeffNorm1 A_i ≤ B`, then
`coeffNorm1 (hPolyCleared (C Δ) A_i) ≤ B * (B + Δ.natAbs)`. -/
theorem coeffNorm1_hPolyCleared_le (Δ : ℤ) {A_i : Polynomial ℤ} {B : ℕ}
    (hA : Polynomial.coeffNorm1 A_i ≤ B) :
    Polynomial.coeffNorm1 (hPolyCleared (Polynomial.C Δ) A_i) ≤ B * (B + Δ.natAbs) :=
  (Polynomial.coeffNorm1_mul_le _ _).trans <| Nat.mul_le_mul hA <|
    (Polynomial.coeffNorm1_sub_le _ _).trans <|
      Polynomial.coeffNorm1_C Δ ▸ Nat.add_le_add_right hA _

/-- **Appendix B.2 (`∥[V ^ s] (Γ B_i)∥₁` bound)**: if `coeffNorm1 A_i ≤ B`, then every `V ^ s`-
coefficient of `parityFactorCleared ℓ (C Δ) A_i` has `coeffNorm1` at most
`coeffNorm1 (parityBaseDigit ℓ s) * (B + Δ.natAbs) ^ (2 * ℓ - 1)`. -/
theorem coeffNorm1_coeff_parityFactorCleared_le (ℓ : ℕ) (Δ : ℤ) {A_i : Polynomial ℤ} {B : ℕ}
    (hA : Polynomial.coeffNorm1 A_i ≤ B) (s : ℕ) :
    Polynomial.coeffNorm1 ((parityFactorCleared ℓ (Polynomial.C Δ) A_i).coeff s) ≤
      Polynomial.coeffNorm1 (Polynomial.parityBaseDigit ℓ s) * (B + Δ.natAbs) ^ (2 * ℓ - 1) := by
  rw [coeff_parityFactorCleared]
  split_ifs with hs
  · refine (Polynomial.coeffNorm1_mul_le _ _).trans <| (Nat.mul_le_mul
      ((Polynomial.coeffNorm1_mul_le _ _).trans (Nat.mul_le_mul
        ((Polynomial.coeffNorm1_pow_le _ _).trans (show _ ≤ (B + Δ.natAbs) ^ _ from by
          rw [Polynomial.coeffNorm1_C]
          exact Nat.pow_le_pow_left (Nat.le_add_left Δ.natAbs B) _))
        (coeffNorm1_parityBaseDigitCleared_le ℓ s Δ hA)))
      ((Polynomial.coeffNorm1_pow_le _ s).trans <| Nat.pow_le_pow_left
        ((coeffNorm1_hPolyCleared_le Δ hA).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_right B Δ.natAbs))) s)).trans_eq ?_
    rw [← show 2 * (ℓ - 1 - s) + 1 + 2 * s = 2 * ℓ - 1 by omega, ← sq, ← pow_mul]
    ring
  · exact Nat.zero_le _

/-- **Appendix B.2 (explicit `∥[V ^ s] (Γ B_i)∥₁` bound)**: combining
`coeffNorm1_coeff_parityFactorCleared_le` with `coeffNorm1_parityBaseDigit_le` yields the explicit
exponential bound `2 * ((2 * ℓ) ^ s * 2 ^ (3 * ℓ)) * (B + Δ.natAbs) ^ (2 * ℓ - 1)` for every
`V ^ s`-coefficient of `parityFactorCleared ℓ (C Δ) A_i`. -/
theorem coeffNorm1_coeff_parityFactorCleared_le_explicit (ℓ : ℕ) (Δ : ℤ)
    {A_i : Polynomial ℤ} {B : ℕ} (hA : Polynomial.coeffNorm1 A_i ≤ B) (s : ℕ) :
    Polynomial.coeffNorm1 ((parityFactorCleared ℓ (Polynomial.C Δ) A_i).coeff s) ≤
      2 * ((2 * ℓ) ^ s * 2 ^ (3 * ℓ)) * (B + Δ.natAbs) ^ (2 * ℓ - 1) :=
  (coeffNorm1_coeff_parityFactorCleared_le ℓ Δ hA s).trans
    (Nat.mul_le_mul_right _ (Polynomial.coeffNorm1_parityBaseDigit_le ℓ s))

end Cslib.BitString
