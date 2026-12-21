/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BernoulliPMF
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.Spread.Talagrand
import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.MonotoneCoupling
import Mathlib.Tactic.Positivity

/-!
# Stochastic domination after independent thinning

Fang and Wang's Theorem 1.2, STOC 2027 submission 1278, PDF page 2 [FangWang2026],
states that the independent `t`-thinning of a `q`-spread random set is stochastically dominated
by a Bernoulli product set of density `p` whenever `t q (1 - p) ≤ p (1 - t)`.

`thinning_le_bernoulli` proves this comparison for every increasing event on a finite ground
set. `pmf_thinning_le_bernoulli` specializes the parent weights to a probability mass function.
The left side is an iterated expectation: the retention mask is independent of the parent,
whose coordinates need not be independent. The exact density is `t q / (1 - t + t q)`,
and Corollary 1.3 uses the algebraic threshold `α² ≤ 1 - α`.

`thin` is the actual law of independent retention and `bernoulliSubsetPMF` the actual product law.
`exists_thinning_coupling` proves the source's containing-coupling conclusion: a joint PMF
with these marginals, supported on pairs `(A, B)` with `A ⊆ B`. The proof uses the general
finite upper-event characterization in `Probability/PMF/MonotoneCoupling`, proved by convex
separation rather than assumed. The exact-density and `α` variants also produce actual couplings.
All results are uniform over finite coordinate types, including the empty type. The source uses
`[N]` with positive dimension; this is a harmless generalization. No sampler runtime is claimed.

The proof follows the source's signed kernel, zero pattern, square majorant and biased Parseval
argument (Lemmas 2.1–3.2, Proposition 3.3 and Section 4, PDF pages 3–5). Centered products
are left unnormalized, avoiding square roots without changing the Fourier argument. The kernel
may be negative when `p < t`; no positivity or probabilistic interpretation of it is assumed.

## Main definitions

* `retain`: restriction of a deterministic parent to a Boolean retention mask.
* `thin`, `bernoulliSubsetPMF`: the actual independent thinning and product Bernoulli laws.
* `coordinateKernel`, `kernel`, `lift`: the signed kernel and its action on real scores.

## Main results

* `indicator_retain_le_lift_sq`: pointwise square majorant for increasing events.
* `pmf_thinning_le_bernoulli`: domination after independent thinning, in increasing-event form.
* `exists_thinning_coupling`: Theorem 1.2 with an actual containing joint PMF.
* `exists_thinning_coupling_explicit_density`: the coupling at density `t q / (1 - t + t q)`.
* `exists_thinning_coupling_of_alpha`: Corollary 1.3 with an actual containing joint PMF.
* `conjecture78At_of_alpha_sq_le`: Corollary 1.3 stated in the existing Talagrand API.

## References

* [X. Fang and T. Wang, *A Note on a Result of Chen Li: the Thinning Problem via the
  Kernel Method*][FangWang2026], Theorem 1.2 and Corollary 1.3.
-/

public section

namespace Cslib.Probability.Thinning

open Finset
open scoped BigOperators

/-- The one-coordinate signed kernel. The four entries are those of Lemma 2.1. -/
@[expose] noncomputable def coordinateKernel (t p : ℝ) (x w : Bool) : ℝ :=
  match x, w with
  | false, false => 1 / (1 - t)
  | false, true => (p - t) / (p * (1 - t))
  | true, false => 0
  | true, true => 1 / p

/-- Averaging in the target bit normalizes each row, including signed rows. -/
private theorem coordinateKernel_average {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0) (x : Bool) :
    (1 - p) * coordinateKernel t p x false + p * coordinateKernel t p x true = 1 := by
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  cases x <;> simp only [coordinateKernel] <;> field_simp <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restrict the product kernel to coordinates in the deterministic parent `j`. -/
@[expose] noncomputable def kernel (t p : ℝ) (j : Finset ι) (x w : ι → Bool) : ℝ :=
  ∏ i ∈ j, coordinateKernel t p (x i) (w i)

/-- Independently retaining the coordinates selected by a mask. -/
@[expose] def retain (j : Finset ι) (x : ι → Bool) : Finset ι := j.filter fun i => x i

omit [DecidableEq ι] in
/-- A nonzero product kernel forces containment of the retained parent in the target mask. -/
private theorem retain_subset_of_kernel_ne_zero {t p : ℝ} {j : Finset ι} {x w : ι → Bool}
    (h : kernel t p j x w ≠ 0) : retain j x ⊆ univ.filter (fun i => w i) := by
  intro i hi
  obtain ⟨hij, hxi⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false fun hwi =>
    h (prod_eq_zero hij (by simp [coordinateKernel, hxi, hwi]))⟩

/-- The product kernel has total target average one, although it may take negative values. -/
private theorem kernel_average {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0)
    (j : Finset ι) (x : ι → Bool) :
    BitString.bernoulliAverage p (kernel t p j x) = 1 := by
  rw [show kernel t p j x = fun w => ∏ i, if i ∈ j then coordinateKernel t p (x i) (w i) else 1
    from funext fun _ => (Fintype.prod_ite_mem j _).symm,
    BitString.bernoulliAverage_prod p fun i b => if i ∈ j then coordinateKernel t p (x i) b else 1]
  exact prod_eq_one fun i _ => by
    split_ifs <;> [exact coordinateKernel_average ht hp (x i); ring]

/-- Apply the signed kernel to a real score on sets. -/
@[expose] noncomputable def lift (t p : ℝ) (j : Finset ι)
    (f : Finset ι → ℝ) (x : ι → Bool) : ℝ :=
  BitString.bernoulliAverage p fun w => kernel t p j x w * f (univ.filter fun i => w i)

/-- The lifted indicator is exactly one when the retained parent belongs to an increasing event. -/
private theorem lift_indicator_eq_one {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0)
    {U : Set (Finset ι)} (hU : IsUpperSet U) {j : Finset ι} {x : ι → Bool}
    (hx : retain j x ∈ U) : lift t p j (U.indicator 1) x = 1 := by
  rw [lift, ← kernel_average ht hp j x]
  refine congrArg _ (funext fun w => ?_)
  by_cases hk : kernel t p j x w = 0
  · simp [hk]
  · simp [Set.indicator_of_mem (hU (retain_subset_of_kernel_ne_zero hk) hx)]

/-- **Pointwise square majorant**, Lemma 3.1 of [FangWang2026]. No positivity of the
signed kernel is required. -/
theorem indicator_retain_le_lift_sq {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0)
    {U : Set (Finset ι)} (hU : IsUpperSet U) (j : Finset ι) (x : ι → Bool) :
    U.indicator (1 : Finset ι → ℝ) (retain j x) ≤ lift t p j (U.indicator 1) x ^ 2 := by
  by_cases hx : retain j x ∈ U
  · simp [hx, lift_indicator_eq_one ht hp hU hx]
  · simp [hx, sq_nonneg]

/-- The unnormalized centered product on a set of coordinates. -/
private noncomputable def centeredProduct (p : ℝ) (s : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ s, if x i then 1 - p else -p

omit [Fintype ι] [DecidableEq ι] in
private theorem centeredProduct_eq_scaled_chi {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (s : Finset ι) (x : ι → Bool) :
    centeredProduct p s x = (-√(p * (1 - p))) ^ s.card * BitString.biasedChi p s x := by
  have hn : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp (sub_pos.2 hp'))).ne'
  rw [← prod_const, BitString.biasedChi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;>
    simp only [BitString.biasedBasis, BitString.biasedStd, BitString.signVal_false,
      BitString.signVal_true, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring

private theorem centeredProduct_orthogonal {p : ℝ} (s r : Finset ι) :
    BitString.bernoulliAverage p (fun x => centeredProduct p s x * centeredProduct p r x) =
      if s = r then (p * (1 - p)) ^ s.card else 0 := by
  let g (t : Finset ι) (i : ι) (b : Bool) : ℝ := if i ∈ t then if b then 1 - p else -p else 1
  rw [show (fun x => centeredProduct p s x * centeredProduct p r x) = fun x =>
      ∏ i, g s i (x i) * g r i (x i) from funext fun _ => by
      rw [centeredProduct, centeredProduct, ← Fintype.prod_ite_mem s, ← Fintype.prod_ite_mem r,
        ← prod_mul_distrib],
    BitString.bernoulliAverage_prod p fun i b => g s i b * g r i b]
  simp only [g, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · subst h
    conv_rhs => rw [← prod_const, ← Fintype.prod_ite_mem]
    exact prod_congr rfl fun i _ => by split_ifs <;> ring
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ r) := by simpa [Finset.ext_iff] using h
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hs : i ∈ s <;> simp [hs, ← not_iff.1 hi] <;> ring

/-- Biased, unnormalized Fourier coefficients. -/
private noncomputable def centeredCoefficient (p : ℝ) (f : Finset ι → ℝ)
    (s : Finset ι) : ℝ :=
  BitString.bernoulliAverage p fun w => f (univ.filter fun i => w i) * centeredProduct p s w

/-- The kernel as a constant plus a product of centered coordinates. -/
private theorem coordinateKernel_eq_centered {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0) (x w : Bool) :
    coordinateKernel t p x w =
      1 + (if x then 1 - t else -t) * (if w then 1 - p else -p) / (p * (1 - t)) := by
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  cases x <;> cases w <;> simp only [coordinateKernel, Bool.false_eq_true, ite_false, ite_true] <;>
    field_simp <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- Expansion of the restricted product kernel in centered products. -/
private theorem kernel_eq_sum {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0)
    (j : Finset ι) (x w : ι → Bool) :
    kernel t p j x w = ∑ s ∈ j.powerset,
      (1 / (p * (1 - t))) ^ s.card * centeredProduct t s x * centeredProduct p s w := by
  simp only [kernel, coordinateKernel_eq_centered ht hp, prod_one_add]
  refine sum_congr rfl fun s _ => ?_
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, centeredProduct]
  ring

/-- The lifted function has the biased centered-product expansion. -/
private theorem lift_eq_sum {t p : ℝ} (ht : t ≠ 1) (hp : p ≠ 0)
    (j : Finset ι) (f : Finset ι → ℝ) (x : ι → Bool) :
    lift t p j f x = ∑ s ∈ j.powerset,
      (1 / (p * (1 - t))) ^ s.card * centeredCoefficient p f s * centeredProduct t s x := by
  simp only [lift, kernel_eq_sum ht hp, sum_mul, BitString.bernoulliAverage_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [centeredCoefficient, mul_right_comm, ← BitString.bernoulliAverage_const_mul]
  exact congrArg _ (funext fun _ => by ring)

/-- Orthogonality computes the second moment of a finite centered expansion. -/
private theorem bernoulliAverage_centered_sum_sq {p : ℝ}
    (j : Finset ι) (c : Finset ι → ℝ) :
    BitString.bernoulliAverage p (fun x =>
      (∑ s ∈ j.powerset, c s * centeredProduct p s x) ^ 2) =
      ∑ s ∈ j.powerset, c s ^ 2 * (p * (1 - p)) ^ s.card := by
  simp only [sq, sum_mul, mul_sum, BitString.bernoulliAverage_sum,
    show ∀ (a b c d : ℝ), a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ => by ring,
    BitString.bernoulliAverage_const_mul, centeredProduct_orthogonal]
  exact sum_congr rfl fun s hs => by simp [hs]

/-- The squared norm of the lifted score, the unnormalized form of Lemma 3.2. -/
private theorem bernoulliAverage_lift_sq {t p : ℝ} (ht' : t < 1) (hp : p ≠ 0)
    (j : Finset ι) (f : Finset ι → ℝ) :
    BitString.bernoulliAverage t (fun x => lift t p j f x ^ 2) =
      ∑ s ∈ j.powerset,
        centeredCoefficient p f s ^ 2 * (t / (p ^ 2 * (1 - t))) ^ s.card := by
  simp_rw [lift_eq_sum ht'.ne hp]
  rw [bernoulliAverage_centered_sum_sq]
  refine sum_congr rfl fun s _ => ?_
  have ht₀ : 1 - t ≠ 0 := sub_ne_zero.mpr ht'.ne'
  rw [mul_pow, pow_right_comm _ s.card 2, mul_comm (_ ^ s.card), mul_assoc, ← mul_pow]
  congr 2
  field_simp

private theorem centered_parseval {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (f : Finset ι → ℝ) :
    (∑ s : Finset ι, centeredCoefficient p f s ^ 2 *
      (1 / (p * (1 - p))) ^ s.card) =
      BitString.bernoulliAverage p (fun x => f (univ.filter fun i => x i) ^ 2) := by
  have hv : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp')
  rw [BitString.bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp']
  refine sum_congr rfl fun s _ => ?_
  simp only [centeredCoefficient, BitString.biasedFourierCoeff,
    centeredProduct_eq_scaled_chi hp hp', ← mul_left_comm ((-√(p * (1 - p))) ^ s.card),
    BitString.bernoulliAverage_const_mul]
  rw [mul_pow, pow_right_comm _ s.card 2, neg_sq, Real.sq_sqrt hv.le, mul_right_comm, ← mul_pow,
    mul_one_div_cancel hv.ne', one_pow, one_mul]

/-- The positive coefficient majorant of Proposition 3.3. -/
private theorem bernoulliAverage_indicator_retain_le_sum {t p : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hp : p ≠ 0) {U : Set (Finset ι)} (hU : IsUpperSet U) (j : Finset ι) :
    BitString.bernoulliAverage t (fun x => U.indicator (1 : Finset ι → ℝ) (retain j x)) ≤
      ∑ s ∈ j.powerset, centeredCoefficient p (U.indicator 1) s ^ 2 *
        (t / (p ^ 2 * (1 - t))) ^ s.card := by
  rw [← bernoulliAverage_lift_sq ht' hp]
  exact BitString.bernoulliAverage_mono ht ht'.le (indicator_retain_le_lift_sq ht'.ne hp hU j)

/-- **Domination after thinning**, the upper-event formulation of Theorem 1.2 of
[FangWang2026]. The parent weights may even form a subprobability law: the spread hypothesis
on the empty set already bounds their total mass by one. The retention mask is independent
of the parent, as expressed by the iterated finite expectation. -/
theorem thinning_le_bernoulli {t p q : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q)
    (hcond : t * q * (1 - p) ≤ p * (1 - t))
    (μ : Finset ι → ℝ) (hμ : ∀ j, 0 ≤ μ j) (hspread : Spread.IsSpread q μ)
    {U : Set (Finset ι)} (hU : IsUpperSet U) :
    (∑ j : Finset ι, μ j * BitString.bernoulliAverage t
      (fun x => U.indicator (1 : Finset ι → ℝ) (retain j x))) ≤
      BitString.bernoulliAverage p (fun w =>
        U.indicator (1 : Finset ι → ℝ) (univ.filter fun i => w i)) := by
  let a := t / (p ^ 2 * (1 - t))
  let b := 1 / (p * (1 - p))
  let c (s : Finset ι) := centeredCoefficient p (U.indicator 1) s ^ 2 * a ^ s.card
  have ht1 : 0 < 1 - t := sub_pos.2 ht'
  have hp1 : 0 < 1 - p := sub_pos.2 hp'
  have hab : a * q ≤ b := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcond hp.le]
  calc _ ≤ ∑ j : Finset ι, μ j * ∑ s ∈ j.powerset, c s :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (bernoulliAverage_indicator_retain_le_sum ht ht' hp.ne' hU j) (hμ j)
    _ = ∑ s : Finset ι, c s * ∑ j : Finset ι, if s ⊆ j then μ j else 0 := by
        simp_rw [← Finset.filter_subset_univ, sum_filter, mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        simp only [mul_comm]
    _ ≤ ∑ s : Finset ι, centeredCoefficient p (U.indicator 1) s ^ 2 * b ^ s.card :=
        sum_le_sum fun s _ =>
          (mul_le_mul_of_nonneg_left (hspread s) (by positivity)).trans <| by
            rw [show c s * q ^ s.card =
                centeredCoefficient p (U.indicator 1) s ^ 2 * (a * q) ^ s.card
              by simp only [c, mul_assoc, mul_pow]]
            gcongr
    _ = _ := by
        rw [centered_parseval hp hp']
        exact congrArg _ (funext fun w => by
          by_cases hw : (univ.filter fun i => w i) ∈ U <;> simp [hw])

/-- The probability-law specialization of `thinning_le_bernoulli`. Both expectations use
ordinary finite PMF probabilities; no assumption about the parent coordinates being independent
is made. Only the retention mask is sampled independently. -/
theorem pmf_thinning_le_bernoulli {t p q : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q)
    (hcond : t * q * (1 - p) ≤ p * (1 - t))
    (μ : PMF (Finset ι)) (hspread : Spread.IsSpreadLaw q μ)
    {U : Set (Finset ι)} (hU : IsUpperSet U) :
    (∑ j : Finset ι, (μ j).toReal * BitString.bernoulliAverage t
      (fun x => U.indicator (1 : Finset ι → ℝ) (retain j x))) ≤
      BitString.bernoulliAverage p (fun w =>
        U.indicator (1 : Finset ι → ℝ) (univ.filter fun i => w i)) :=
  thinning_le_bernoulli ht ht' hp hp' hq hcond _
    (fun _ => ENNReal.toReal_nonneg) hspread hU

/-- The squared alpha threshold implies the density inequality at `t = α, q = α * p`. -/
private theorem alpha_density_condition {α p : ℝ} (hαsq : α ^ 2 ≤ 1 - α) (hp : 0 ≤ p) :
    α * (α * p) * (1 - p) ≤ p * (1 - α) := by
  nlinarith [mul_nonneg hp (sq_nonneg α), mul_le_mul_of_nonneg_left hαsq hp]

/-- Fang and Wang's Corollary 1.3, STOC submission 1278, PDF p. 2, gives Talagrand's
thinning assertion at every `α` within the golden-ratio threshold. -/
theorem conjecture78At_of_alpha_sq_le {α : ℝ} (hα : 0 ≤ α)
    (hαsq : α ^ 2 ≤ 1 - α) : Spread.Conjecture78At α :=
  fun _ _ hp hp' ν hν _ hA => pmf_thinning_le_bernoulli hα (by nlinarith [sq_nonneg (α - 1)])
    hp hp' (mul_nonneg hα hp.le) (alpha_density_condition hαsq hp.le) ν hν hA

/-! ### Actual laws and containing couplings -/

/-- Independent thinning of a parent law. The two draws explicitly express independence;
the parent coordinates themselves need not be independent. -/
@[expose] noncomputable def thin (μ : PMF (Finset ι))
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : PMF (Finset ι) := do
  let j ← μ
  let x ← BitString.bernoulliPMF t ht ht'
  pure (retain j x)

/-- Scores under independent thinning are the iterated parent/mask expectation. -/
theorem sum_thin_mul (μ : PMF (Finset ι)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : Finset ι → ℝ) :
    (∑ j, (thin μ t ht ht' j).toReal * f j) =
      ∑ j, (μ j).toReal * BitString.bernoulliAverage t (fun x => f (retain j x)) := by
  change (∑ j, (μ.bind (fun j =>
    (BitString.bernoulliPMF t ht ht').map (retain j)) j).toReal * f j) = _
  rw [PMF.sum_bind_mul]
  simp_rw [PMF.sum_map_mul, BitString.sum_bernoulliPMF_mul]

/-- **Theorem 1.2 of [FangWang2026], PDF page 2, in its containing-coupling form.**
The left marginal is independent thinning of an arbitrary `q`-spread parent law; the right
marginal is the product Bernoulli set law. Every supported pair satisfies containment.
The multiplicative condition is exactly the source's `η ≤ 1`, with positive denominators.
Our hypotheses also allow `t = 0`, `q = 0`, `q ≥ 1`, and empty ground types. No runtime bound
or independence of the two coupled output sets is claimed. -/
theorem exists_thinning_coupling {t p q : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q)
    (hcond : t * q * (1 - p) ≤ p * (1 - t))
    (μ : PMF (Finset ι)) (hspread : Spread.IsSpreadLaw q μ) :
    ∃ γ : PMF (Finset ι × Finset ι),
      PMF.IsCoupling γ (thin μ t ht ht'.le)
        (bernoulliSubsetPMF ⟨p, hp.le, hp'.le⟩) ∧
      ∀ z ∈ γ.support, z.1 ⊆ z.2 := by
  classical
  refine PMF.exists_monotone_coupling fun U hU => ?_
  rw [← ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _),
    PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite]
  change (∑ j, (thin μ t ht ht'.le j).toReal * U.indicator (1 : Finset ι → ℝ) j) ≤
    ∑ j, (bernoulliSubsetPMF ⟨p, hp.le, hp'.le⟩ j).toReal * U.indicator (1 : Finset ι → ℝ) j
  rw [sum_thin_mul, sum_bernoulliSubsetPMF_mul ⟨p, hp.le, hp'.le⟩]
  exact pmf_thinning_le_bernoulli ht ht' hp hp' hq hcond μ hspread hU

/-- **Theorem 1.2, equation (1.4)** of [FangWang2026], PDF page 2: an actual containing
coupling at the exact density `t q / (1 - t + t q)`, uniformly in finite dimension. -/
theorem exists_thinning_coupling_explicit_density {t q : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hq : 0 < q) (μ : PMF (Finset ι)) (hspread : Spread.IsSpreadLaw q μ) :
    ∃ (hp : 0 ≤ t * q / (1 - t + t * q)) (hp' : t * q / (1 - t + t * q) ≤ 1)
      (γ : PMF (Finset ι × Finset ι)),
      PMF.IsCoupling γ (thin μ t ht.le ht'.le)
        (bernoulliSubsetPMF ⟨t * q / (1 - t + t * q), hp, hp'⟩) ∧
      ∀ z ∈ γ.support, z.1 ⊆ z.2 := by
  have hd : 0 < 1 - t + t * q := by positivity
  have hp := div_pos (mul_pos ht hq) hd
  have hp' : t * q / (1 - t + t * q) < 1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨hp.le, hp'.le, exists_thinning_coupling ht.le ht' hp hp' hq.le ?_ μ hspread⟩
  field_simp
  nlinarith

/-- **Corollary 1.3** of [FangWang2026], PDF page 2, with an actual containing coupling.
`α² ≤ 1 - α` is the golden-ratio threshold for nonnegative `α`. Unlike the source we also
allow `α = 0` and the empty ground type. -/
theorem exists_thinning_coupling_of_alpha {α p : ℝ} (hα : 0 ≤ α)
    (hαsq : α ^ 2 ≤ 1 - α) (hp : 0 < p) (hp' : p < 1)
    (μ : PMF (Finset ι)) (hspread : Spread.IsSpreadLaw (α * p) μ) :
    ∃ γ : PMF (Finset ι × Finset ι),
      PMF.IsCoupling γ (thin μ α hα (by linarith [sq_nonneg α]))
        (bernoulliSubsetPMF ⟨p, hp.le, hp'.le⟩) ∧
      ∀ z ∈ γ.support, z.1 ⊆ z.2 :=
  exists_thinning_coupling hα (by nlinarith [sq_nonneg (α - 1)]) hp hp' (mul_nonneg hα hp.le)
    (alpha_density_condition hαsq hp.le) μ hspread

end Cslib.Probability.Thinning
