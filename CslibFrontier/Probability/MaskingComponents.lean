/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
import CslibFrontier.Foundations.Algebra.BigOperators.SignedCauchySchwarz
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian
import CslibFrontier.Probability.Divergence.ChiSquareDensity
import CslibFrontier.Probability.MaskingWholeTrace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases

/-!
# Leakage components whose views have secret-independent marginals

A clock cycle of a masked circuit leaks through several **components**: the registers and the
glitch-extended combinational cones of each share domain, and the cross-domain cones whose outputs
are refreshed with fresh randomness before they are stored. A secret `s` determines the joint law
`P s` of the components' *views* (the values each component depends on); given the views, the
components leak independently: component `i` with view `u` leaks with density `f i u`
(`Cslib.Probability.compDensity`). The hypothesis is **component-level first-order security**: the
marginal law `π i` of every single component's view is the same for every secret. This is what a
domain-oriented masked gadget is designed to satisfy under glitches (each cone sees at most one
share of every secret, or values refreshed by fresh randomness).

**Only pairs and larger sets of components leak.** With `f̄ i = ∑ u, π i u · f i u`, expand
`∏ i, f i (v i) = ∏ i, (f̄ i + (f i (v i) - f̄ i))` over the subsets `T` of components. Under the
difference `P s - P s'` the empty set cancels (equal total mass) and so does every singleton
(equal marginals), so only subsets of at least two components remain
(`Cslib.Probability.sq_compDensity_sub_le`). Given a positive product lower bound `∏ i, F i` of
the density of `s'`, the second moment of the density of `s` with respect to that of `s'` is at
most `1 + 4 K ∑_{|T| ≥ 2} ∏_{i ∈ T} A i ∏_{i ∉ T} B i`, with `∫ (f i u - f̄ i)² / F i ≤ A i` and
`∫ f̄ i² / F i ≤ B i` (`Cslib.Probability.integral_sq_div_compDensity_le`; `K` is the number of
subsets `T`).

**Gaussian components.** Every sample of a trace is the sum of the components' contributions plus
Gaussian noise of variance `v`. Splitting the noise into `m` independent parts of variance `v / m`
(the sum of independent Gaussian vectors is Gaussian), the trace is the sum of `m` noisy component
leakages, a measurable function of them, so closeness of the component laws gives closeness of the
traces. Jensen's inequality for `exp` with the joint weights gives the product lower bound, which
depends on the marginals only; completing the square bounds `A i` and `B i`. The result
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components`): `N` traces are
`(N c + log (1 / δ), δ)`-pairwise close over all secrets, with `c` of second order in the
components' signal-to-noise ratios. This is the order-2 (pairwise closeness) form consumed by the
guessing bounds of `Privacy/DifferentialPrivacy/PairwiseClose`.

The statements and proofs are ours. They concern first-order security (every single component's
view law is secret-independent, for any number of components); the noise split costs a factor `m`
in each component's signal-to-noise ratio. Compared with
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace`, which needs only the
total radius `∑ i, |A i|`, the cost here has a factor exponential in `m` for many equal components
but vanishes for one component and is much smaller when one component is loud and the others
quiet.

## Main definitions

* `Cslib.Probability.compDensity`: the leakage density of components with a joint view law.
* `Cslib.Probability.compMean`: a component's mean density over its view law.
* `Cslib.Probability.pairsUp`: the subsets of at least two components.
* `Cslib.Probability.componentCost`: the per-trace cost of Gaussian components.

## Main results

* `Cslib.Probability.sq_compDensity_sub_le`: only subsets of at least two components leak.
* `Cslib.Probability.integral_sq_div_compDensity_le`: the order-2 moment from a lower bound.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_components`: Gaussian traces of components
  are pairwise close.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  {X : ι → Type*}

/-- **The leakage density of `m` components.** The views `w i` of the components have the joint
law `P`; given them, component `i` leaks with density `f i (w i)`, independently of the others. -/
@[expose] noncomputable def compDensity (P : (∀ i, U i) → ℝ) (f : ∀ i, U i → X i → ℝ)
    (y : ∀ i, X i) : ℝ :=
  ∑ w, P w * ∏ i, f i (w i) (y i)

/-- The mean `∑ u, π i u · f i u` of component `i`'s densities over its view law. -/
@[expose] noncomputable def compMean (π : ∀ i, U i → ℝ) (f : ∀ i, U i → X i → ℝ) (i : ι)
    (y : X i) : ℝ :=
  ∑ u, π i u * f i u y

/-- The subsets of at least two components. -/
@[expose] def pairsUp (ι : Type*) [Fintype ι] : Finset (Finset ι) :=
  univ.powerset.filter fun T => 2 ≤ T.card

variable {P P' : (∀ i, U i) → ℝ} {π : ∀ i, U i → ℝ}

/-- A single-component marginal of a view law of total mass `1` has total mass `1`. -/
private theorem sum_marginal_eq_one
    (hm : ∀ i (h : U i → ℝ), ∑ w, P w * h (w i) = ∑ u, π i u * h u) (h1 : ∑ w, P w = 1) (i : ι) :
    ∑ u, π i u = 1 := by
  simpa [h1] using (hm i fun _ => 1).symm

/-- `(∑ (P - P') a)² ≤ 2 ∑ (P + P') a²` for nonnegative weights of total mass `1` each. -/
private theorem sq_sum_sub_mul_le {κ : Type*} [Fintype κ] {P P' : κ → ℝ} (hP : ∀ w, 0 ≤ P w)
    (hP' : ∀ w, 0 ≤ P' w) (h1 : ∑ w, P w = 1) (h1' : ∑ w, P' w = 1) (a : κ → ℝ) :
    (∑ w, (P w - P' w) * a w) ^ 2 ≤ 2 * ∑ w, (P w + P' w) * a w ^ 2 := by
  have habs (w : κ) : |P w - P' w| ≤ P w + P' w :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hP w), abs_of_nonneg (hP' w)])
  calc (∑ w, (P w - P' w) * a w) ^ 2
      ≤ (∑ w, |P w - P' w|) * ∑ w, |P w - P' w| * a w ^ 2 := by
        simpa using Cslib.ForMathlib.Finset.sq_sum_mul_mul_le univ
          (fun w => P w - P' w) (fun _ => 1) a
    _ ≤ 2 * ∑ w, (P w + P' w) * a w ^ 2 := by
        gcongr with w _
        · calc ∑ w, |P w - P' w| ≤ ∑ w, (P w + P' w) := by gcongr with w _; exact habs w
            _ = 2 := by rw [sum_add_distrib, h1, h1']; norm_num
        · exact habs w

/-- **The difference of two component densities** with the same view marginals. Only the terms
of at least two components survive, since every single component has the same law under both:
`(p - p')² ≤ 2 K ∑_{|T| ≥ 2} ∑ w, (P w + P' w) ∏_{i ∈ T} (f i (w i) - f̄ i)² ∏_{i ∉ T} f̄ i²`,
with `K` the number of such subsets `T`. -/
theorem sq_compDensity_sub_le (hP : ∀ w, 0 ≤ P w) (hP' : ∀ w, 0 ≤ P' w)
    (hm : ∀ i (h : U i → ℝ), ∑ w, P w * h (w i) = ∑ u, π i u * h u)
    (hm' : ∀ i (h : U i → ℝ), ∑ w, P' w * h (w i) = ∑ u, π i u * h u)
    (h1 : ∑ w, P w = 1) (h1' : ∑ w, P' w = 1) (f : ∀ i, U i → X i → ℝ) (y : ∀ i, X i) :
    (compDensity P f y - compDensity P' f y) ^ 2 ≤
      2 * (pairsUp ι).card * ∑ T ∈ pairsUp ι, ∑ w, (P w + P' w) *
        ((∏ i ∈ T, (f i (w i) (y i) - compMean π f i (y i)) ^ 2) *
          ∏ i ∈ univ \ T, compMean π f i (y i) ^ 2) := by
  set fb := fun i => compMean π f i (y i)
  set α : (∀ i, U i) → ι → ℝ := fun w i => f i (w i) (y i) - fb i
  set Δ := fun w => P w - P' w
  -- the coefficient of each subset
  set c : Finset ι → ℝ := fun T => ∑ w, Δ w * ∏ i ∈ T, α w i
  have hexp (w : ∀ i, U i) : ∏ i, f i (w i) (y i) =
      ∑ T ∈ univ.powerset, (∏ i ∈ T, α w i) * ∏ i ∈ univ \ T, fb i := by
    rw [← prod_add]; exact prod_congr rfl fun i _ => by simp only [α]; ring
  have hD : compDensity P f y - compDensity P' f y =
      ∑ T ∈ univ.powerset, c T * ∏ i ∈ univ \ T, fb i := by
    simp only [compDensity, ← sum_sub_distrib, ← sub_mul, hexp, mul_sum, c, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun w _ => by ring
  have hc0 : c ∅ = 0 := by
    simp only [c, Δ, prod_empty, mul_one, sum_sub_distrib, h1, h1', sub_self]
  have hc1 (i : ι) : c {i} = 0 := by
    simp only [c, Δ, prod_singleton, sub_mul, sum_sub_distrib]
    rw [hm i fun u => f i u (y i) - fb i, hm' i fun u => f i u (y i) - fb i, sub_self]
  have hsmall (T : Finset ι) (hT : ¬ 2 ≤ T.card) : c T = 0 := by
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with h | h
    · rw [card_eq_zero.mp h, hc0]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      exact hc1 i
  have hD' : compDensity P f y - compDensity P' f y =
      ∑ T ∈ pairsUp ι, c T * ∏ i ∈ univ \ T, fb i := by
    rw [hD, pairsUp, sum_filter]
    exact sum_congr rfl fun T _ => by split_ifs with h <;> simp [hsmall T, h]
  have hT (T : Finset ι) : (c T * ∏ i ∈ univ \ T, fb i) ^ 2 ≤
      2 * ∑ w, (P w + P' w) * ((∏ i ∈ T, α w i ^ 2) * ∏ i ∈ univ \ T, fb i ^ 2) := by
    have hcT : c T ^ 2 ≤ 2 * ∑ w, (P w + P' w) * ∏ i ∈ T, α w i ^ 2 := by
      simpa only [← prod_pow] using sq_sum_sub_mul_le hP hP' h1 h1' fun w => ∏ i ∈ T, α w i
    rw [mul_pow, ← prod_pow]
    calc c T ^ 2 * ∏ i ∈ univ \ T, fb i ^ 2
        ≤ (2 * ∑ w, (P w + P' w) * ∏ i ∈ T, α w i ^ 2) * ∏ i ∈ univ \ T, fb i ^ 2 := by gcongr
      _ = 2 * ∑ w, (P w + P' w) * ((∏ i ∈ T, α w i ^ 2) * ∏ i ∈ univ \ T, fb i ^ 2) := by
          simp only [mul_assoc, sum_mul]
  rw [hD']
  calc (∑ T ∈ pairsUp ι, c T * ∏ i ∈ univ \ T, fb i) ^ 2
      ≤ (pairsUp ι).card * ∑ T ∈ pairsUp ι, (c T * ∏ i ∈ univ \ T, fb i) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (pairsUp ι).card * ∑ T ∈ pairsUp ι,
          2 * ∑ w, (P w + P' w) * ((∏ i ∈ T, α w i ^ 2) * ∏ i ∈ univ \ T, fb i ^ 2) := by
        gcongr with T _
        exact hT T
    _ = _ := by rw [← mul_sum]; ring

/-- Products over `T` and its complement, divided by a product over all components, combine into
one product of a function of each component. -/
private theorem prod_div_prod_eq (T : Finset ι) (a b F : ι → ℝ) :
    (∏ i ∈ T, a i) * (∏ i ∈ univ \ T, b i) / ∏ i, F i =
      ∏ i, (if i ∈ T then a i / F i else b i / F i) := by
  rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_div_distrib,
    prod_div_distrib, div_mul_div_comm, ← compl_eq_univ_sdiff, prod_mul_prod_compl]

variable [∀ i, MeasurableSpace (X i)] {ρ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (ρ i)]
  {f : ∀ i, U i → X i → ℝ}

/-- The component density is integrable when the component densities are (its integral is
`Cslib.Probability.integral_compDensity`). -/
theorem integrable_compDensity (hf : ∀ i u, Integrable (f i u) (ρ i)) :
    Integrable (compDensity P f) (Measure.pi ρ) :=
  integrable_finsetSum _ fun w _ =>
    (Integrable.fintype_prod_dep (f := fun i => f i (w i)) fun i => hf i (w i)).const_mul _

/-- The component density has integral `1` when the component densities do and the view law has
total mass `1`. -/
theorem integral_compDensity (hf : ∀ i u, Integrable (f i u) (ρ i))
    (hf1 : ∀ i u, ∫ x, f i u x ∂ρ i = 1) (h1 : ∑ w, P w = 1) :
    ∫ y, compDensity P f y ∂Measure.pi ρ = 1 := by
  simp only [compDensity]
  rw [integral_finsetSum _ fun w _ =>
    (Integrable.fintype_prod_dep (f := fun i => f i (w i)) fun i => hf i (w i)).const_mul _]
  simp [integral_const_mul, integral_fintype_prod_eq_prod, hf1, h1]

/-- The final weighting of the subset terms: each subset's view-averaged product is at most its
bound, and `P + P'` has total mass `2`. -/
private theorem weighted_subsets_le {P P' : (∀ i, U i) → ℝ} (hP : ∀ w, 0 ≤ P w)
    (hP' : ∀ w, 0 ≤ P' w) (h1 : ∑ w, P w = 1) (h1' : ∑ w, P' w = 1) {K : ℝ} (hK0 : 0 ≤ K)
    {S : Finset (Finset ι)} {a : Finset ι → (∀ i, U i) → ℝ} {c : Finset ι → ℝ}
    (hle : ∀ T w, a T w ≤ c T) :
    2 * K * ∑ T ∈ S, ∑ w, (P w + P' w) * a T w + 1 ≤ 1 + 4 * K * ∑ T ∈ S, c T := by
  calc 2 * K * ∑ T ∈ S, ∑ w, (P w + P' w) * a T w + 1
      ≤ 2 * K * ∑ T ∈ S, ∑ w, (P w + P' w) * c T + 1 := by
        gcongr with T _ w _
        · exact add_nonneg (hP w) (hP' w)
        · exact hle T w
    _ = 1 + 4 * K * ∑ T ∈ S, c T := by
        simp only [← sum_mul, sum_add_distrib, h1, h1', ← mul_sum]
        ring

/-- **The Rényi order-2 moment of `m` components.** Let `P` be a view law of total mass `1` and `P'`
one with the same single-component marginals `π i` (so also of total mass `1` when there is a
component), let the component densities integrate to `1`, and let `∏ i, F i` be a positive lower
bound of the density of `P'`. If
`∫ (f i u - f̄ i)² / F i ≤ A i` for every view `u` and `∫ f̄ i² / F i ≤ B i`, the second moment of
the density of `P` with respect to that of `P'` is at most
`1 + 4 K ∑_{|T| ≥ 2} ∏_{i ∈ T} A i ∏_{i ∉ T} B i`, `K` the number of such subsets. -/
theorem integral_sq_div_compDensity_le (hP : ∀ w, 0 ≤ P w) (hP' : ∀ w, 0 ≤ P' w)
    (hm : ∀ i (h : U i → ℝ), ∑ w, P w * h (w i) = ∑ u, π i u * h u)
    (hm' : ∀ i (h : U i → ℝ), ∑ w, P' w * h (w i) = ∑ u, π i u * h u)
    (h1 : ∑ w, P w = 1) (hf : ∀ i u, Integrable (f i u) (ρ i))
    (hf1 : ∀ i u, ∫ x, f i u x ∂ρ i = 1)
    {F : ∀ i, X i → ℝ} (hF : ∀ i x, 0 < F i x) {A B : ι → ℝ}
    (hA : ∀ i u, Integrable (fun x => (f i u x - compMean π f i x) ^ 2 / F i x) (ρ i) ∧
      ∫ x, (f i u x - compMean π f i x) ^ 2 / F i x ∂ρ i ≤ A i)
    (hB : ∀ i, Integrable (fun x => compMean π f i x ^ 2 / F i x) (ρ i) ∧
      ∫ x, compMean π f i x ^ 2 / F i x ∂ρ i ≤ B i)
    (hlow : ∀ y, ∏ i, F i (y i) ≤ compDensity P' f y) :
    Integrable (fun y => compDensity P f y ^ 2 / compDensity P' f y) (Measure.pi ρ) ∧
      ∫ y, compDensity P f y ^ 2 / compDensity P' f y ∂Measure.pi ρ ≤
        1 + 4 * (pairsUp ι).card * ∑ T ∈ pairsUp ι, ∏ i, (if i ∈ T then A i else B i) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- no components: the densities are the constants `1` and `∑ w, P' w ≥ 1`
    have hp (y : ∀ i, X i) : compDensity P f y = 1 := by simpa [compDensity] using h1
    have hq (y : ∀ i, X i) : compDensity P' f y = ∑ w, P' w := by simp [compDensity]
    have hq1 : 1 ≤ ∑ w, P' w := by simpa [hq] using hlow isEmptyElim
    simp only [hp, hq, Measure.pi_of_empty ρ, pairsUp, univ_eq_empty, powerset_empty]
    refine ⟨integrable_const _, ?_⟩
    simpa [Finset.filter_singleton] using inv_le_one_of_one_le₀ hq1
  have h1' : ∑ w, P' w = 1 := by
    simpa [sum_marginal_eq_one hm h1 i₀] using hm' i₀ fun _ => 1
  set S := pairsUp ι
  set K : ℝ := (S.card : ℝ)
  -- the subset term of component `i`, divided by the lower bound
  set ψ : Finset ι → (∀ i, U i) → ∀ i, X i → ℝ := fun T w i x =>
    if i ∈ T then (f i (w i) x - compMean π f i x) ^ 2 / F i x
    else compMean π f i x ^ 2 / F i x with hψ
  have hψi (T : Finset ι) (w : ∀ i, U i) (i : ι) :
      Integrable (ψ T w i) (ρ i) ∧ ∫ x, ψ T w i x ∂ρ i ≤ if i ∈ T then A i else B i := by
    simp only [hψ]
    split_ifs
    · exact hA i (w i)
    · exact hB i
  have hψ0 (T : Finset ι) (w : ∀ i, U i) (i : ι) (x : X i) : 0 ≤ ψ T w i x := by
    have := hF i x
    simp only [hψ]
    split_ifs <;> positivity
  have hprod (T : Finset ι) (w : ∀ i, U i) :
      Integrable (fun y : ∀ i, X i => ∏ i, ψ T w i (y i)) (Measure.pi ρ) :=
    Integrable.fintype_prod_dep (f := ψ T w) fun i => (hψi T w i).1
  have hS : Integrable (fun y => ∑ T ∈ S, ∑ w, (P w + P' w) * ∏ i, ψ T w i (y i))
      (Measure.pi ρ) :=
    integrable_finsetSum _ fun T _ => integrable_finsetSum _ fun w _ => (hprod T w).const_mul _
  have hSint : ∫ y, ∑ T ∈ S, ∑ w, (P w + P' w) * ∏ i, ψ T w i (y i) ∂Measure.pi ρ =
      ∑ T ∈ S, ∑ w, (P w + P' w) * ∏ i, ∫ x, ψ T w i x ∂ρ i := by
    rw [integral_finsetSum _ fun T _ => integrable_finsetSum _ fun w _ => (hprod T w).const_mul _]
    refine sum_congr rfl fun T _ => ?_
    rw [integral_finsetSum _ fun w _ => (hprod T w).const_mul _]
    simp only [integral_const_mul, integral_fintype_prod_eq_prod]
  have hpt (y : ∀ i, X i) : (compDensity P f y - compDensity P' f y) ^ 2 / compDensity P' f y ≤
      2 * K * ∑ T ∈ S, ∑ w, (P w + P' w) * ∏ i, ψ T w i (y i) := by
    have hF0 : 0 < ∏ i, F i (y i) := prod_pos fun i _ => hF i _
    calc (compDensity P f y - compDensity P' f y) ^ 2 / compDensity P' f y
        ≤ (compDensity P f y - compDensity P' f y) ^ 2 / ∏ i, F i (y i) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hF0 (hlow y)
      _ ≤ (2 * K * ∑ T ∈ S, ∑ w, (P w + P' w) *
            ((∏ i ∈ T, (f i (w i) (y i) - compMean π f i (y i)) ^ 2) *
              ∏ i ∈ univ \ T, compMean π f i (y i) ^ 2)) / ∏ i, F i (y i) :=
          div_le_div_of_nonneg_right (sq_compDensity_sub_le hP hP' hm hm' h1 h1' f y) hF0.le
      _ = _ := by
          rw [mul_div_assoc, sum_div]
          refine congrArg _ (sum_congr rfl fun T _ => ?_)
          rw [sum_div]
          exact sum_congr rfl fun w _ => by rw [mul_div_assoc, prod_div_prod_eq]
  have hq0 (y : ∀ i, X i) : 0 < compDensity P' f y :=
    (prod_pos fun i _ => hF i (y i)).trans_le (hlow y)
  obtain ⟨hI, hle0⟩ := integral_sq_div_le_of_le (integrable_compDensity hf)
    (integrable_compDensity hf) (integral_compDensity hf hf1 h1)
    (integral_compDensity hf hf1 h1') hq0 (hS.const_mul _) hpt
  refine ⟨hI, hle0.trans ?_⟩
  rw [integral_const_mul, hSint, add_comm]
  exact weighted_subsets_le hP hP' h1 h1' (by positivity) fun T w =>
    prod_le_prod₀ (fun i _ => integral_nonneg (hψ0 T w i)) fun i _ => (hψi T w i).2

end Abstract

/-! ### Gaussian components -/

section Gaussian

variable {d : ℕ} {V : Type*} [Fintype V]

/-- The variance of the leakage vector over a view law `q`. -/
private noncomputable def varLeakW (q : V → ℝ) (ℓ : V → Fin d → ℝ) : ℝ :=
  ∑ u, q u * ∑ k, (ℓ u k - mixMean q ℓ k) ^ 2

/-- The vector form of `Cslib.Probability.sum_mul_sq_sub`. -/
private theorem wmean_sum_sq {q : V → ℝ} (hq : ∑ u, q u = 1) (ℓ : V → Fin d → ℝ)
    (x : Fin d → ℝ) :
    ∑ u, q u * ∑ k, (x k - ℓ u k) ^ 2 = ∑ k, (x k - mixMean q ℓ k) ^ 2 + varLeakW q ℓ := by
  have hc (F : V → Fin d → ℝ) : ∑ u, q u * ∑ k, F u k = ∑ k, ∑ u, q u * F u k := by
    simp only [mul_sum]; exact sum_comm
  rw [varLeakW, hc, hc, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_mul_sq_sub hq (fun u => ℓ u k) (x k)

/-- A convex combination of values at most `B` is at most `B`. -/
private theorem sum_mul_le_of_le {q : V → ℝ} (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1)
    {g : V → ℝ} {B : ℝ} (hg : ∀ u, g u ≤ B) : ∑ u, q u * g u ≤ B :=
  (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg u) (hq0 u)).trans_eq (by
    rw [← sum_mul, hq, one_mul])

/-- Jensen for the square: `(c - ∑ q a)² ≤ ∑ q (c - a)²` for weights of total `1`. -/
private theorem sq_sub_wmean_le {q : V → ℝ} (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1)
    (a : V → ℝ) (c : ℝ) : (c - ∑ v, q v * a v) ^ 2 ≤ ∑ v, q v * (c - a v) ^ 2 := by
  rw [sum_mul_sq_sub hq a c]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => mul_nonneg (hq0 v) (sq_nonneg _))

variable {q : V → ℝ} {ℓ : V → Fin d → ℝ} {w : ℝ≥0} {A : ℝ}

/-- The χ² term `(φ_{ℓ v} - φ)² / φ` of view `v` against the Gaussian `φ` at the mean leakage. -/
private noncomputable def chiGauss (q : V → ℝ) (ℓ : V → Fin d → ℝ) (w : ℝ≥0) (v : V)
    (x : Fin d → ℝ) : ℝ :=
  (gaussProd (ℓ v) w x - gaussProd (mixMean q ℓ) w x) ^ 2 / gaussProd (mixMean q ℓ) w x

/-- **The χ² terms of a Gaussian component.** When every leakage vector is within `A` of the
mean, the χ² term of every view, and their mean over `q`, are integrable with integral at most
`exp (A² / w) - 1` (`Cslib.Probability.integral_sq_sub_div_gaussProd`). -/
private theorem chiGauss_le (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1) (hw : w ≠ 0)
    (hA : ∀ u, ∑ k, (ℓ u k - mixMean q ℓ k) ^ 2 ≤ A ^ 2) :
    (∀ v, Integrable (chiGauss q ℓ w v) ∧ ∫ x, chiGauss q ℓ w v x ≤ Real.exp (A ^ 2 / w) - 1) ∧
      Integrable (fun x => ∑ v, q v * chiGauss q ℓ w v x) ∧
        ∫ x, ∑ v, q v * chiGauss q ℓ w v x ≤ Real.exp (A ^ 2 / w) - 1 := by
  have hT (v : V) : Integrable (chiGauss q ℓ w v) ∧ ∫ x, chiGauss q ℓ w v x =
      Real.exp ((∑ k, (ℓ v k - mixMean q ℓ k) ^ 2) / w) - 1 :=
    integral_sq_sub_div_gaussProd (ℓ v) (mixMean q ℓ) hw
  have hTle (v : V) : ∫ x, chiGauss q ℓ w v x ≤ Real.exp (A ^ 2 / w) - 1 := by
    rw [(hT v).2]
    gcongr
    exact hA v
  refine ⟨fun v => ⟨(hT v).1, hTle v⟩, integrable_finsetSum _ fun v _ => (hT v).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun v _ => (hT v).1.const_mul _]
  simp only [integral_const_mul]
  exact sum_mul_le_of_le hq0 hq hTle

/-- **Jensen for the mixture**: `(f̄ - φ)² / φ` is at most the mean of the χ² terms. -/
private theorem sq_sub_div_le_chiGauss (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1)
    (x : Fin d → ℝ) : (mixDensity q ℓ w x - gaussProd (mixMean q ℓ) w x) ^ 2 /
      gaussProd (mixMean q ℓ) w x ≤ ∑ v, q v * chiGauss q ℓ w v x := by
  have h1 := sq_sub_wmean_le hq0 hq (fun v => gaussProd (ℓ v) w x) (gaussProd (mixMean q ℓ) w x)
  rw [show (mixDensity q ℓ w x - gaussProd (mixMean q ℓ) w x) ^ 2 =
    (gaussProd (mixMean q ℓ) w x - ∑ v, q v * gaussProd (ℓ v) w x) ^ 2 by rw [mixDensity]; ring]
  refine (div_le_div_of_nonneg_right h1 (gaussProd_nonneg _ _ x)).trans_eq ?_
  rw [sum_div]
  exact sum_congr rfl fun v _ => by rw [chiGauss, mul_div_assoc, ← neg_sub, neg_sq]

/-- Dividing by the lower bound `exp (-V / (2 w)) φ_{ℓ̄}` is dividing by `φ_{ℓ̄}` and multiplying by
`exp (V / (2 w))`. -/
private theorem div_gauss_floor (g : ℝ) (x : Fin d → ℝ) :
    g / (Real.exp (-varLeakW q ℓ / (2 * w)) * gaussProd (mixMean q ℓ) w x) =
      Real.exp (varLeakW q ℓ / (2 * w)) * (g / gaussProd (mixMean q ℓ) w x) := by
  rw [neg_div, Real.exp_neg, div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm]

/-- **The variation term of a Gaussian component.** With the lower bound
`F = exp (-V / (2 w)) φ_{ℓ̄}` and every leakage vector within `A` of the mean,
`∫ (f u - f̄)² / F ≤ 4 exp (A² / (2 w)) (exp (A² / w) - 1)` for every view `u`. -/
private theorem gauss_term_A (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1) (hw : w ≠ 0)
    (hA : ∀ u, ∑ k, (ℓ u k - mixMean q ℓ k) ^ 2 ≤ A ^ 2) (u : V) :
    Integrable (fun x => (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 /
        (Real.exp (-varLeakW q ℓ / (2 * w)) * gaussProd (mixMean q ℓ) w x)) ∧
      ∫ x, (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 /
        (Real.exp (-varLeakW q ℓ / (2 * w)) * gaussProd (mixMean q ℓ) w x) ≤
        4 * (Real.exp (A ^ 2 / (2 * w)) * (Real.exp (A ^ 2 / w) - 1)) := by
  obtain ⟨hT, hS, hSle⟩ := chiGauss_le hq0 hq hw hA
  simp only [div_gauss_floor]
  have hpt (x : Fin d → ℝ) :
      (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 / gaussProd (mixMean q ℓ) w x ≤
        2 * chiGauss q ℓ w u x + 2 * ∑ v, q v * chiGauss q ℓ w v x := by
    set a := gaussProd (ℓ u) w x - gaussProd (mixMean q ℓ) w x
    set b := mixDensity q ℓ w x - gaussProd (mixMean q ℓ) w x
    have key : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have : (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by ring
      linarith [sq_nonneg (a + b)]
    calc (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 / gaussProd (mixMean q ℓ) w x
        = (a - b) ^ 2 / gaussProd (mixMean q ℓ) w x := by simp only [a, b, sub_sub_sub_cancel_right]
      _ ≤ (2 * a ^ 2 + 2 * b ^ 2) / gaussProd (mixMean q ℓ) w x :=
          div_le_div_of_nonneg_right key (gaussProd_nonneg _ _ x)
      _ = 2 * chiGauss q ℓ w u x +
            2 * ((mixDensity q ℓ w x - gaussProd (mixMean q ℓ) w x) ^ 2 /
              gaussProd (mixMean q ℓ) w x) := by
          dsimp only [a, b]
          rw [add_div, mul_div_assoc, mul_div_assoc, chiGauss]
      _ ≤ _ := by linarith [sq_sub_div_le_chiGauss (w := w) hq0 hq (ℓ := ℓ) x]
  have hb : Integrable fun x => 2 * chiGauss q ℓ w u x + 2 * ∑ v, q v * chiGauss q ℓ w v x :=
    ((hT u).1.const_mul 2).add (hS.const_mul 2)
  have hI : Integrable fun x =>
      (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 / gaussProd (mixMean q ℓ) w x :=
    hb.mono' (by fun_prop : Measurable _).aestronglyMeasurable <| ae_of_all _ fun x =>
      (Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (gaussProd_nonneg _ _ x))).trans_le (hpt x)
  refine ⟨hI.const_mul _, ?_⟩
  rw [integral_const_mul, ← mul_assoc, mul_comm 4, mul_assoc]
  have hV : varLeakW q ℓ ≤ A ^ 2 := sum_mul_le_of_le hq0 hq hA
  have h0 : 0 ≤ Real.exp (A ^ 2 / w) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hint : ∫ x, (gaussProd (ℓ u) w x - mixDensity q ℓ w x) ^ 2 / gaussProd (mixMean q ℓ) w x ≤
      4 * (Real.exp (A ^ 2 / w) - 1) := by
    refine (integral_mono hI hb hpt).trans ?_
    simp only [integral_add ((hT u).1.const_mul 2) (hS.const_mul 2), integral_const_mul]
    linarith [(hT u).2, hSle]
  gcongr
  exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (gaussProd_nonneg _ _ x)

/-- **The mean term of a Gaussian component.** With the lower bound of `gauss_term_A`,
`∫ f̄² / F ≤ exp (A² / (2 w)) exp (A² / w)`: by Jensen, `(f̄ - φ)² / φ` is at most the mean of
the χ² terms, and `Cslib.Probability.integral_sq_div_le_of_le`. -/
private theorem gauss_term_B (hq0 : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1) (hw : w ≠ 0)
    (hA : ∀ u, ∑ k, (ℓ u k - mixMean q ℓ k) ^ 2 ≤ A ^ 2) :
    Integrable (fun x => mixDensity q ℓ w x ^ 2 /
        (Real.exp (-varLeakW q ℓ / (2 * w)) * gaussProd (mixMean q ℓ) w x)) ∧
      ∫ x, mixDensity q ℓ w x ^ 2 /
        (Real.exp (-varLeakW q ℓ / (2 * w)) * gaussProd (mixMean q ℓ) w x) ≤
        Real.exp (A ^ 2 / (2 * w)) * Real.exp (A ^ 2 / w) := by
  obtain ⟨-, hS, hSle⟩ := chiGauss_le hq0 hq hw hA
  obtain ⟨hI, hle⟩ := integral_sq_div_le_of_le (integrable_mixDensity q ℓ w)
    (integrable_gaussProd (mixMean q ℓ) w) (integral_mixDensity hq ℓ hw) (integral_gaussProd _ hw)
    (gaussProd_pos _ hw) hS (sq_sub_div_le_chiGauss hq0 hq)
  simp only [div_gauss_floor]
  refine ⟨hI.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hV : varLeakW q ℓ ≤ A ^ 2 := sum_mul_le_of_le hq0 hq hA
  have hle' : ∫ x, mixDensity q ℓ w x ^ 2 / gaussProd (mixMean q ℓ) w x ≤ Real.exp (A ^ 2 / w) := by
    linarith
  gcongr
  exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (gaussProd_nonneg _ _ x)

end Gaussian

section GaussianComponents

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)] {d : ℕ}
  {P' : (∀ i, U i) → ℝ} {π : ∀ i, U i → ℝ}

/-- **The geometric-mean lower bound for Gaussian components.** By Jensen's inequality for `exp`
with the joint weights `P'`, the density of Gaussian components of variance `w` is at least the
product over the components of the Gaussian at the mean leakage, damped by `exp (-V / (2 w))`. It
depends only on the single-component marginals. -/
private theorem le_compDensity_gaussProd (hP' : ∀ v, 0 ≤ P' v)
    (hm' : ∀ i (h : U i → ℝ), ∑ v, P' v * h (v i) = ∑ u, π i u * h u) (h1' : ∑ v, P' v = 1)
    (ℓ : ∀ i, U i → Fin d → ℝ) (w : ℝ≥0) (y : ι → Fin d → ℝ) :
    ∏ i, (Real.exp (-varLeakW (π i) (ℓ i) / (2 * w)) *
        gaussProd (mixMean (π i) (ℓ i)) w (y i)) ≤
      compDensity P' (X := fun _ => Fin d → ℝ) (fun i u => gaussProd (ℓ i u) w) y := by
  have hπ := sum_marginal_eq_one hm' h1'
  set K := (√(2 * Real.pi * w))⁻¹ ^ d
  set u : (∀ i, U i) → ℝ := fun v => ∑ i, -(∑ k, (y i k - ℓ i (v i) k) ^ 2) / (2 * w)
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := P') (p := u) (fun v _ => hP' v) h1'
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hu : ∑ v, P' v * u v = ∑ i, -((∑ k, (y i k - mixMean (π i) (ℓ i) k) ^ 2 +
      varLeakW (π i) (ℓ i)) / (2 * w)) := by
    simp only [u, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hm' i fun a => -(∑ k, (y i k - ℓ i a k) ^ 2) / (2 * w)]
    simp only [← wmean_sum_sq (hπ i) (ℓ i) (y i), neg_div, mul_neg, sum_neg_distrib,
      mul_div_assoc', ← sum_div]
  calc ∏ i, (Real.exp (-varLeakW (π i) (ℓ i) / (2 * w)) *
        gaussProd (mixMean (π i) (ℓ i)) w (y i))
      = K ^ Fintype.card ι * Real.exp (∑ v, P' v * u v) := by
        rw [hu, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [gaussProd_eq, Fintype.card_fin, ← mul_assoc, mul_comm _ K, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ K ^ Fintype.card ι * ∑ v, P' v * Real.exp (u v) := by gcongr
    _ = _ := by
        simp only [compDensity, gaussProd_eq, Fintype.card_fin, mul_sum, u, Real.exp_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [prod_mul_distrib, prod_const, card_univ]
        ring

/-- **The sum of `n + 1` independent Gaussian vectors** with independent coordinates of variance
`w` each is Gaussian with the means added and variance `(n + 1) w`. -/
private theorem map_sum_pi_pi_gaussianReal (n : ℕ) (c : Fin (n + 1) → Fin d → ℝ) (w : ℝ≥0) :
    (Measure.pi fun i => Measure.pi fun k => gaussianReal (c i k) w).map
        (fun y : Fin (n + 1) → Fin d → ℝ => ∑ i, y i) =
      Measure.pi fun k => gaussianReal (∑ i, c i k) ((n + 1 : ℕ) * w) := by
  induction n with
  | zero =>
    have he : (fun y : Fin 1 → Fin d → ℝ => ∑ i, y i) =
        MeasurableEquiv.piUnique (fun _ : Fin 1 => Fin d → ℝ) :=
      funext fun y => Fin.sum_univ_one y
    rw [he, (measurePreserving_piUnique _).map_eq]
    simp
  | succ n ih =>
    have hsum : (fun y : Fin (n + 2) → Fin d → ℝ => ∑ i, y i) =
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) ∘
          Prod.map id (fun y : Fin (n + 1) → Fin d → ℝ => ∑ i, y i) ∘
            MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0 :=
      funext fun y => Fin.sum_univ_succ y
    rw [hsum, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
      (measurePreserving_piFinSuccAbove _ 0).map_eq,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    simp only [Fin.succAbove_zero]
    rw [ih (fun i => c i.succ), map_add_prod_pi_gaussianReal]
    congr 1
    funext k
    congr 1
    · exact (Fin.sum_univ_succ (fun i => c i k)).symm
    · push_cast
      ring

/-- **A trace of Gaussian components as a sum of noisy components.** With the noise split as
`n + 1` copies of `w`, the law of a trace whose mean is `∑ i, ℓ i (v i)` with the views `v` of law
`μ` is the image under the sum of the law with the component density. -/
private theorem gaussianMixture_comp_eq_map {n : ℕ} {U : Fin (n + 1) → Type*}
    [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]
    (μ : Measure (∀ i, U i)) [IsFiniteMeasure μ] (ℓ : ∀ i, U i → Fin d → ℝ) {w : ℝ≥0}
    (hw : w ≠ 0) :
    gaussianMixture μ (fun v => ∑ i, ℓ i (v i)) ((n + 1 : ℕ) * w) =
      ((Measure.pi fun _ : Fin (n + 1) => (volume : Measure (Fin d → ℝ))).withDensity fun y =>
        ENNReal.ofReal (compDensity (fun v => μ.real {v}) (X := fun _ => Fin d → ℝ)
          (fun i u => gaussProd (ℓ i u) w) y)).map (fun y => ∑ i, y i) := by
  have hmeas : Measurable fun y : Fin (n + 1) → Fin d → ℝ => ∑ i, y i := by fun_prop
  have hpt (y : Fin (n + 1) → Fin d → ℝ) : ENNReal.ofReal (compDensity (fun v => μ.real {v})
      (X := fun _ => Fin d → ℝ) (fun i u => gaussProd (ℓ i u) w) y) =
      ∑ v, μ {v} * ∏ i, ENNReal.ofReal (gaussProd (ℓ i (v i)) w (y i)) := by
    rw [compDensity, ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg measureReal_nonneg
      (prod_nonneg fun i _ => gaussProd_nonneg _ _ _)]
    refine sum_congr rfl fun v _ => ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _),
      ENNReal.ofReal_prod_of_nonneg fun i _ => gaussProd_nonneg _ _ _]
  ext B hB
  rw [gaussianMixture_eq_sum, Measure.map_apply hmeas hB, withDensity_apply _ (hmeas hB)]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hpt]
  rw [lintegral_finsetSum _ fun v _ => by fun_prop]
  refine sum_congr rfl fun v _ => ?_
  have hwd (i : Fin (n + 1)) : SigmaFinite ((volume : Measure (Fin d → ℝ)).withDensity
      fun x => ENNReal.ofReal (gaussProd (ℓ i (v i)) w x)) := by
    rw [← pi_gaussianReal_eq_withDensity _ hw]; infer_instance
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  have hs := map_sum_pi_pi_gaussianReal n (fun i k => ℓ i (v i) k) w
  rw [← hs, Measure.map_apply hmeas hB]
  simp only [pi_gaussianReal_eq_withDensity _ hw]
  rw [Measure.pi_withDensity fun i => by fun_prop, withDensity_apply _ (hmeas hB)]

/-- **`N` traces of Gaussian components as sums of noisy components.** With the noise variance
split as `n + 1` copies of `w`, the law of `N` independent traces of `n + 1` components is the
image, under summing the components of every trace, of the product of the component-density laws
(`Cslib.Probability.compDensity` with Gaussian densities of variance `w`). -/
theorem pi_gaussianMixture_comp_eq_map {n N : ℕ} {U : Fin (n + 1) → Type*}
    [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]
    (μ : Measure (∀ i, U i)) [IsFiniteMeasure μ] (ℓ : Fin N → ∀ i, U i → Fin d → ℝ)
    {w : ℝ≥0} (hw : w ≠ 0) :
    (Measure.pi fun j => gaussianMixture μ (fun v => ∑ i, ℓ j i (v i)) ((n + 1 : ℕ) * w)) =
      ((Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin (n + 1) =>
        (volume : Measure (Fin d → ℝ))).withDensity fun y =>
        ENNReal.ofReal (∏ j, compDensity (fun v => μ.real {v}) (X := fun _ => Fin d → ℝ)
          (fun i u => gaussProd (ℓ j i u) w) (y j))).map (fun y j => ∑ i, y j i) := by
  set q : Fin N → (Fin (n + 1) → Fin d → ℝ) → ℝ := fun j =>
    compDensity (fun v => μ.real {v}) (X := fun _ => Fin d → ℝ)
      (fun i u => gaussProd (ℓ j i u) w) with hq
  have hqi (j : Fin N) : Integrable (q j) (Measure.pi fun _ => volume) :=
    integrable_compDensity (X := fun _ => Fin d → ℝ) fun i u => integrable_gaussProd _ _
  have : ∀ j, SigmaFinite (((Measure.pi fun _ : Fin (n + 1) =>
      (volume : Measure (Fin d → ℝ))).withDensity fun z => ENNReal.ofReal (q j z)).map
        fun z => ∑ i, z i) := fun j => by
    rw [hq, ← gaussianMixture_comp_eq_map μ _ hw]; infer_instance
  have : ∀ j, IsFiniteMeasure ((Measure.pi fun _ : Fin (n + 1) =>
      (volume : Measure (Fin d → ℝ))).withDensity fun z => ENNReal.ofReal (q j z)) :=
    fun j => isFiniteMeasure_withDensity_ofReal (hqi j).2
  simp only [gaussianMixture_comp_eq_map μ _ hw]
  rw [← Measure.pi_map_pi (f := fun _ (z : Fin (n + 1) → Fin d → ℝ) => ∑ i, z i)
    (fun _ => by fun_prop)]
  refine congrArg (Measure.map _) ((Measure.pi_withDensity
    (f := fun j z => ENNReal.ofReal (q j z)) fun j => by unfold q compDensity; fun_prop).trans ?_)
  congr 1
  funext y
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ => sum_nonneg fun v _ =>
    mul_nonneg measureReal_nonneg (prod_nonneg fun i _ => gaussProd_nonneg _ _ _)).symm

/-- The exponents of the component terms grow as the noise floor `σsq ≤ m w` shrinks. -/
private theorem comp_exponents_le {m : ℕ} {A σsq : ℝ} {w : ℝ≥0} (hσ : 0 < σsq)
    (hw2 : σsq ≤ m * (w : ℝ)) :
    A ^ 2 / (2 * w) ≤ m * A ^ 2 / (2 * σsq) ∧ A ^ 2 / w ≤ m * A ^ 2 / σsq := by
  have hw' : (0 : ℝ) < w := pos_of_mul_pos_right (hσ.trans_le hw2) (Nat.cast_nonneg m)
  have h : A ^ 2 / w ≤ m * A ^ 2 / σsq := by
    rw [div_le_div_iff₀ hw' hσ]
    calc A ^ 2 * σsq ≤ A ^ 2 * (m * w) := by gcongr
      _ = m * A ^ 2 * w := by ring
  refine ⟨?_, h⟩
  calc A ^ 2 / (2 * w) = A ^ 2 / w / 2 := by ring
    _ ≤ m * A ^ 2 / σsq / 2 := by gcongr
    _ = _ := by ring

/-- The factor of one component in a subset term, `4 eˣ (eʸ - 1)` inside the subset and
`eˣ eʸ` outside, is nonnegative for `y ≥ 0` and monotone in `x` and `y`. -/
private theorem comp_factor_le (p : Prop) [Decidable p] {x y x' y' : ℝ} (hy : 0 ≤ y)
    (hx : x ≤ x') (hy' : y ≤ y') :
    0 ≤ (if p then 4 * (Real.exp x * (Real.exp y - 1)) else Real.exp x * Real.exp y) ∧
      (if p then 4 * (Real.exp x * (Real.exp y - 1)) else Real.exp x * Real.exp y) ≤
        if p then 4 * (Real.exp x' * (Real.exp y' - 1)) else Real.exp x' * Real.exp y' := by
  have h0 : 0 ≤ Real.exp y - 1 := sub_nonneg.2 (Real.one_le_exp hy)
  split_ifs <;> exact ⟨by positivity, by gcongr⟩

/-- The cost per trace of `m = n + 1` components whose leakages deviate by at most `A i` from
their means, with noise variance at least `σsq` (the bound of
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components`). -/
@[expose] noncomputable def componentCost (n : ℕ) (A : Fin (n + 1) → ℝ) (σsq : ℝ) : ℝ :=
  4 * (pairsUp (Fin (n + 1))).card * ∑ T ∈ pairsUp (Fin (n + 1)),
    ∏ i, (if i ∈ T then 4 * (Real.exp ((n + 1 : ℕ) * A i ^ 2 / (2 * σsq)) *
      (Real.exp ((n + 1 : ℕ) * A i ^ 2 / σsq) - 1))
    else Real.exp ((n + 1 : ℕ) * A i ^ 2 / (2 * σsq)) * Real.exp ((n + 1 : ℕ) * A i ^ 2 / σsq))

/-- One trace of Gaussian components (noise `w` each, `σsq ≤ (n + 1) w`) has Rényi order-2
moment at most `exp (componentCost n A σsq)`. -/
private theorem lintegral_ofReal_sq_div_compDensity_le {n : ℕ} {U : Fin (n + 1) → Type*}
    [∀ i, Fintype (U i)] {P P' : (∀ i, U i) → ℝ} {π : ∀ i, U i → ℝ} (hP : ∀ v, 0 ≤ P v)
    (hP' : ∀ v, 0 ≤ P' v) (hm : ∀ i (h : U i → ℝ), ∑ v, P v * h (v i) = ∑ u, π i u * h u)
    (hm' : ∀ i (h : U i → ℝ), ∑ v, P' v * h (v i) = ∑ u, π i u * h u)
    (h1 : ∑ v, P v = 1) (ℓ : ∀ i, U i → Fin d → ℝ) {A : Fin (n + 1) → ℝ}
    (hA : ∀ i u, ∑ k, (ℓ i u k - ∑ u', π i u' * ℓ i u' k) ^ 2 ≤ A i ^ 2) {σsq : ℝ} {w : ℝ≥0}
    (hσ : 0 < σsq) (hw2 : σsq ≤ (n + 1 : ℕ) * (w : ℝ)) :
    ∫⁻ y, ENNReal.ofReal (compDensity P (X := fun _ => Fin d → ℝ)
        (fun i u => gaussProd (ℓ i u) w) y ^ 2 / compDensity P' (X := fun _ => Fin d → ℝ)
          (fun i u => gaussProd (ℓ i u) w) y) ∂(Measure.pi fun _ => volume) ≤
      ENNReal.ofReal (Real.exp (componentCost n A σsq)) := by
  have hπ := sum_marginal_eq_one hm h1
  have h1' : ∑ v, P' v = 1 := by simpa [hπ 0] using hm' 0 fun _ => 1
  have hw : w ≠ 0 := NNReal.coe_ne_zero.mp
    (pos_of_mul_pos_right (hσ.trans_le hw2) (Nat.cast_nonneg _)).ne'
  have hπ0 (i : Fin (n + 1)) (u : U i) : 0 ≤ π i u := by
    classical
    have := hm i fun u' => if u' = u then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    rw [← this]
    exact sum_nonneg fun v _ => by split_ifs <;> simp [hP v]
  obtain ⟨hI, hle⟩ := integral_sq_div_compDensity_le (X := fun _ => Fin d → ℝ)
    (ρ := fun _ => volume) (f := fun i u => gaussProd (ℓ i u) w) hP hP' hm hm' h1
    (fun _ _ => integrable_gaussProd _ _)
    (fun _ _ => integral_gaussProd _ hw)
    (F := fun i x => Real.exp (-varLeakW (π i) (ℓ i) / (2 * w)) *
      gaussProd (mixMean (π i) (ℓ i)) w x)
    (fun i x => mul_pos (Real.exp_pos _) (gaussProd_pos _ hw x))
    (A := fun i => 4 * (Real.exp (A i ^ 2 / (2 * w)) * (Real.exp (A i ^ 2 / w) - 1)))
    (B := fun i => Real.exp (A i ^ 2 / (2 * w)) * Real.exp (A i ^ 2 / w))
    (fun i u => gauss_term_A (hπ0 i) (hπ i) hw (hA i) u)
    (fun i => gauss_term_B (hπ0 i) (hπ i) hw (hA i))
    (le_compDensity_gaussProd hP' hm' h1' ℓ w)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun y => div_nonneg (sq_nonneg _)
    (sum_nonneg fun v _ => mul_nonneg (hP' v) (prod_nonneg fun i _ => gaussProd_nonneg _ _ _)))]
  refine ENNReal.ofReal_le_ofReal (hle.trans (le_trans ?_ (Real.add_one_le_exp _)))
  have key (T : Finset (Fin (n + 1))) (i : Fin (n + 1)) :=
    comp_factor_le (i ∈ T) (by positivity)
      (comp_exponents_le (A := A i) hσ hw2).1 (comp_exponents_le (A := A i) hσ hw2).2
  rw [componentCost, add_comm 1]
  gcongr with T _ i _
  · exact fun i _ => (key T i).1
  · exact (key T i).2

/-- **Gaussian traces of components with secret-independent view marginals are pairwise close
(Rényi order 2).** A trace has `n + 1` leakage components. Under secret `s` the views `v` of the
components have the law `μ s`, drawn afresh for every trace; the single-component marginals `π i`
are the same for every secret. In trace `j` of `N`, sample `k` is `∑ i, ℓ j i (v i) k` plus Gaussian
noise of variance `v ≥ σsq > 0`, independent across samples and traces. If every leakage vector of
component `i` is within `A i` of its mean, then for every `0 < δ` the record laws of all secrets are
`(N c + log (1 / δ), δ)`-pairwise close, where `c = 4 K ∑_{|T| ≥ 2} ∏_{i ∈ T} αᵢ ∏_{i ∉ T} βᵢ`,
`K` the number of such subsets, `αᵢ = 4 exp (m Aᵢ² / (2 σsq)) (exp (m Aᵢ² / σsq) - 1)` and
`βᵢ = exp (m Aᵢ² / (2 σsq)) exp (m Aᵢ² / σsq)`, `m = n + 1`. For small signal-to-noise ratios
`αᵢ ≈ 4 m Aᵢ² / σsq` and `βᵢ ≈ 1`, so `c` is of second order: no single component's leakage
appears alone. -/
theorem pairwiseClose_pi_gaussianMixture_components {S : Type*} {n : ℕ} {U : Fin (n + 1) → Type*}
    [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]
    (μ : S → Measure (∀ i, U i)) [∀ s, IsProbabilityMeasure (μ s)] (π : ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, π i u * h u)
    {N : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A : Fin (n + 1) → ℝ} {σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', π i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun s => Measure.pi fun j => gaussianMixture (μ s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost n A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  set w : ℝ≥0 := v / (n + 1 : ℕ) with hwv
  have hn : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hvw : v = (n + 1 : ℕ) * w := by rw [hwv, mul_div_cancel₀ _ hn]
  have hw2 : σsq ≤ (n + 1 : ℕ) * (w : ℝ) := by
    have : (v : ℝ) = (n + 1 : ℕ) * (w : ℝ) := by rw [hvw]; push_cast; ring
    linarith
  have hw : w ≠ 0 := by
    rintro h; rw [h, NNReal.coe_zero, mul_zero] at hw2; linarith
  have h1 (s : S) : ∑ x, (μ s).real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  set q : S → Fin N → (Fin (n + 1) → Fin d → ℝ) → ℝ := fun s j =>
    compDensity (fun x => (μ s).real {x}) (X := fun _ => Fin d → ℝ)
      (fun i u => gaussProd (ℓ j i u) w)
  have hlow (s : S) (j : Fin N) (y) : 0 < q s j y :=
    lt_of_lt_of_le (prod_pos fun i _ => mul_pos (Real.exp_pos _) (gaussProd_pos _ hw _))
      (le_compDensity_gaussProd (fun _ => measureReal_nonneg) (hμ s) (h1 s) (ℓ j) w y)
  have hqm (s : S) (j : Fin N) : Measurable (q s j) := by
    unfold q compDensity
    fun_prop
  simp only [hvw, pi_gaussianMixture_comp_eq_map _ ℓ hw]
  refine Cslib.Privacy.PairwiseClose.map (fun s s' B _ => ?_) (by fun_prop)
  simpa only [Fintype.card_fin] using Cslib.Privacy.withDensity_pi_le_of_lintegral_sq_div_le
    (q := q s) (q' := q s') (fun j y => (hlow s j y).le) (hlow s') (hqm s) (hqm s')
    (fun j => lintegral_ofReal_sq_div_compDensity_le (fun _ => measureReal_nonneg)
      (fun _ => measureReal_nonneg) (hμ s) (hμ s') (h1 s) (ℓ j) (hA j) hσ hw2) hδ _

end GaussianComponents


/-! ### A witness: a masked bit as two components -/

/-- The views `(r, x - r)` of the two shares. -/
private def bitShares (x r : ZMod 2) : Fin 2 → ZMod 2 := ![r, x - r]

/-- The law of the share views of secret `x`: the mask `r` is uniform. -/
private noncomputable def bitViewLaw (x : ZMod 2) : Measure (Fin 2 → ZMod 2) :=
  (2⁻¹ : ENNReal) • (Measure.dirac (bitShares x 0) + Measure.dirac (bitShares x 1))

private instance (x : ZMod 2) : IsProbabilityMeasure (bitViewLaw x) :=
  ⟨by simp [bitViewLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Every single share is uniform, whatever the secret. -/
private theorem bitViewLaw_marginal (x : ZMod 2) (i : Fin 2) (h : ZMod 2 → ℝ) :
    ∑ v, (bitViewLaw x).real {v} * h (v i) =
      ∑ u : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u * h u := by
  classical
  have hd (a v : Fin 2 → ZMod 2) : ((Measure.dirac a) {v}).toReal = if v = a then 1 else 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton v), Set.indicator, eq_comm,
      apply_ite ENNReal.toReal]
  have hreal (v : Fin 2 → ZMod 2) : (bitViewLaw x).real {v} =
      2⁻¹ * ((if v = bitShares x 0 then 1 else 0) + (if v = bitShares x 1 then 1 else 0)) := by
    rw [measureReal_def, bitViewLaw, smul_apply, add_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hd, hd]
    simp
  simp only [hreal, mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  fin_cases i <;> rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
    simp [bitShares, show (0 : ZMod 2) - 1 = 1 from rfl, add_comm]

/-- Each share leaks its value in one sample. -/
private def bitLeak {N : ℕ} (_ : Fin N) (_ : Fin 2) (u : ZMod 2) : Fin 1 → ℝ :=
  fun _ => if u = 0 then 0 else 1

private theorem bitLeak_dev {N : ℕ} (j : Fin N) (i : Fin 2) (u : ZMod 2) :
    ∑ k, (bitLeak j i u k - ∑ u' : ZMod 2, (fun _ _ => (1 / 2 : ℝ)) i u' * bitLeak j i u' k) ^ 2 ≤
      (1 / 2) ^ 2 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases ZMod.eq_zero_or_one u with rfl | rfl <;> norm_num [bitLeak, h10]

/-- A masked bit as two components, each leaking its share into one sample with noise of
variance `100`: the hypotheses are satisfiable. -/
private example {N : ℕ} {v : ℝ≥0} (hv : (100 : ℝ) ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun x => Measure.pi fun j : Fin N =>
        gaussianMixture (bitViewLaw x) (fun y => ∑ i, bitLeak j i (y i)) v)
      (N * componentCost 1 (fun _ => 1 / 2) 100 + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  have : ∀ x, IsProbabilityMeasure (bitViewLaw x) := fun x => inferInstance
  exact pairwiseClose_pi_gaussianMixture_components (n := 1) bitViewLaw (fun _ _ => 1 / 2)
    (fun x i h => bitViewLaw_marginal x i h) (by norm_num) hv bitLeak_dev hδ

end Cslib.Probability
