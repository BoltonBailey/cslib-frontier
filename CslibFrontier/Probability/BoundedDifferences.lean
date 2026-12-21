/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.AzumaPi
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# McDiarmid's bounded-differences inequality

A real function of several coordinates has bounded differences `c` when changing coordinate `i`
alone changes its value by at most `c i`. If the coordinates are independent, such a function
concentrates around its mean: it exceeds the mean by `ε`, or falls short of it by `ε`, each with
probability at most `exp (-2 ε² / ∑ i, c i ^ 2)` [McDiarmid, Lemma 1.2][McDiarmid1989]. For a sum
of bounded independent scores this is Hoeffding's inequality [Hoeffding1963].

The proof bounds the moment generating function of `f - 𝔼 f` by `exp (t² ∑ i, c i ^ 2 / 8)`, by
induction on the set of coordinates already averaged out. Averaging out one more coordinate `i`
changes the partial average by a mean-zero amount that lies in an interval of length `c i`, so
Hoeffding's lemma (Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) bounds its
contribution by `exp (t² c i ^ 2 / 8)`. This is the Doob martingale argument, with the martingale
written as iterated finite averages. The tail bounds are finite-PMF event probabilities;
`HasBoundedDifferences.hasSubgaussianMGF_pi` records the sub-Gaussian bound in Mathlib's form.

## Main definitions

* `Cslib.Probability.HasBoundedDifferences`: changing one coordinate changes the value boundedly.

## Main results

* `Cslib.Probability.hasBoundedDifferences_sum`,
  `Cslib.Probability.hasBoundedDifferences_sum_of_mem_Icc`,
  `Cslib.Probability.hasBoundedDifferences_sum_div`,
  `Cslib.Probability.hasBoundedDifferences_expect_coord`,
  `Cslib.Probability.hasBoundedDifferences_expect_coord_of_mem_Icc`: sums and empirical averages of
  bounded coordinate scores.
* `Cslib.Probability.HasBoundedDifferences.mono`, `.const_sub`, `.div_const`, `.add`, `.sub`,
  `.ciSup`, `.expect`: algebraic, supremum, and averaging combinators for bounded differences.
* `Cslib.Probability.HasBoundedDifferences.abs_sub_le_sum`,
  `Cslib.Probability.HasBoundedDifferences.eq_of_zero`: total variation bound across all
  coordinates and constancy when every coordinate difference vanishes.
* `Cslib.Probability.HasBoundedDifferences.sum_pi_mul_exp_le`: the moment generating function
  bound.
* `Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi`: the sub-Gaussian form.
* `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`,
  `Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub`,
  `Cslib.Probability.HasBoundedDifferences.pi_abs_sub_mean_ge`,
  `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add_const_sqrt_le`,
  `Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub_const_sqrt_le`: McDiarmid's upper,
  lower, two-sided, and confidence-`δ` constant-step inequalities on `PMF.pi`.
* `Cslib.Probability.hoeffding_pi_avg_ge`, `Cslib.Probability.hoeffding_pi_avg_le`,
  `Cslib.Probability.hoeffding_pi_uniform_avg_ge`, `Cslib.Probability.hoeffding_pi_uniform_avg_le`:
  canonical `PMF.pi` Hoeffding inequalities for empirical averages (general and uniform).
* `Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi`,
  `Cslib.Probability.measureReal_ge_integral_add_of_boundedDifferences_pi`,
  `Cslib.Probability.measureReal_ge_integral_add_of_const_boundedDifferences_pi`,
  `Cslib.Probability.measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi`: McDiarmid's
  sub-Gaussian and upper-tail bounds on arbitrary product probability spaces `Measure.pi μ`.
* `Cslib.Probability.expect_exp_sum_pi`, `Cslib.Probability.expect_exp_mul_sum_pi_le`,
  `Cslib.Probability.expect_ite_ge_le_exp_mul_expect_exp`,
  `Cslib.Probability.expect_ite_ge_le_of_expect_exp_le`,
  `Cslib.Probability.expect_ite_abs_ge_le_of_expect_exp_le`,
  `Cslib.Probability.expect_ite_abs_gt_le_of_expect_exp_le`: finite-expectation sub-Gaussian MGF
  factorization and Chernoff tail bounds.

## References

* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
-/

@[expose] public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Cslib.Probability.PMF
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*}

/-- A function of several coordinates has bounded differences `c` if changing coordinate `i`
alone changes its value by at most `c i`. -/
def HasBoundedDifferences (f : (∀ i, α i) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ x i (a : α i), |f (Function.update x i a) - f x| ≤ c i

namespace HasBoundedDifferences

variable {f : (∀ i, α i) → ℝ} {c : ι → ℝ}

/-- Monotonicity of bounded differences in the coordinate bounds. -/
theorem mono {d : ι → ℝ} (hf : HasBoundedDifferences f c) (h : ∀ i, c i ≤ d i) :
    HasBoundedDifferences f d :=
  fun x i a => (hf x i a).trans (h i)

/-- Negation preserves bounded differences. -/
theorem neg (hf : HasBoundedDifferences f c) : HasBoundedDifferences (fun x => -f x) c :=
  fun x i a => by simpa only [neg_sub_neg, abs_sub_comm] using hf x i a

/-- Subtracting a bounded-differences function from a constant preserves its bounds. -/
theorem const_sub (hf : HasBoundedDifferences f c) (a : ℝ) :
    HasBoundedDifferences (fun x => a - f x) c :=
  fun x i b => by simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hf x i b

/-- Dividing a bounded-differences function by a nonnegative constant `k` divides its bounds by
`k`. -/
theorem div_const (hf : HasBoundedDifferences f c) {k : ℝ} (hk : 0 ≤ k) :
    HasBoundedDifferences (fun x => f x / k) (fun i => c i / k) :=
  fun x i a => by
    simpa only [← sub_div, abs_div, abs_of_nonneg hk] using div_le_div_of_nonneg_right (hf x i a) hk

/-- The sum of two bounded-differences functions has coordinatewise summed bounds. -/
theorem add {g : (∀ i, α i) → ℝ} {d : ι → ℝ} (hf : HasBoundedDifferences f c)
    (hg : HasBoundedDifferences g d) :
    HasBoundedDifferences (fun x => f x + g x) (fun i => c i + d i) :=
  fun x i a => by
    rw [show f (Function.update x i a) + g (Function.update x i a) - (f x + g x) =
      (f (Function.update x i a) - f x) + (g (Function.update x i a) - g x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hf x i a) (hg x i a))

/-- The difference of two bounded-differences functions has coordinatewise summed bounds. -/
theorem sub {g : (∀ i, α i) → ℝ} {d : ι → ℝ} (hf : HasBoundedDifferences f c)
    (hg : HasBoundedDifferences g d) :
    HasBoundedDifferences (fun x => f x - g x) (fun i => c i + d i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A pointwise supremum of a family of functions with bounded differences `c` has bounded
differences `c`, provided the family is bounded above at every point. -/
theorem ciSup {κ : Type*} {g : κ → (∀ i, α i) → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ k, HasBoundedDifferences (g k) c) (hbdd : ∀ x, BddAbove (Set.range fun k => g k x)) :
    HasBoundedDifferences (fun x => ⨆ k, g k x) c := by
  intro x i a
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa only [Real.iSup_of_isEmpty, sub_self, abs_zero] using hc i
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · refine ciSup_le fun k => ?_
    linarith [(abs_sub_le_iff.1 (hg k x i a)).1, le_ciSup (hbdd x) k]
  · refine ciSup_le fun k => ?_
    linarith [(abs_sub_le_iff.1 (hg k x i a)).2, le_ciSup (hbdd (Function.update x i a)) k]

/-- A uniform average of functions with bounded differences `c` has bounded differences `c`. -/
theorem expect {κ : Type*} [Fintype κ] {g : κ → (∀ i, α i) → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ k, HasBoundedDifferences (g k) c) :
    HasBoundedDifferences (fun x => 𝔼 k, g k x) c := by
  intro x i a
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa only [Finset.univ_eq_empty, Finset.expect_empty] using hc i
  · exact Finset.expect_le Finset.univ_nonempty fun k _ => hg k x i a

/-- A function with bounded differences `c` on a finite index type varies by at most
`∑ i, c i` between any two points. -/
theorem abs_sub_le_sum [Fintype ι] (hf : HasBoundedDifferences f c) (x y : ∀ i, α i) :
    |f x - f y| ≤ ∑ i, c i := by
  have hstep : ∀ (s : Finset ι) (w : ∀ i, α i),
      (∀ i, i ∉ s → w i = y i) → |f w - f y| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      have hwy : w = y := funext fun i => hw i (Finset.notMem_empty i)
      simp [hwy]
    | insert j s hj ih =>
      intro w hw
      have hupd : ∀ i, i ∉ s → Function.update w j (y j) i = y i := fun i hi => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; exact hw i (by simp [hij, hi])
      rw [Finset.sum_insert hj]
      calc |f w - f y|
          ≤ |f (Function.update w j (y j)) - f w| + |f (Function.update w j (y j)) - f y| := by
            rw [abs_sub_comm (f (Function.update w j (y j))) (f w)]
            exact abs_sub_le _ _ _
        _ ≤ c j + ∑ i ∈ s, c i := add_le_add (hf w j (y j)) (ih _ hupd)
  exact hstep Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- A function with zero bounded differences on a finite index type is constant. -/
theorem eq_of_zero [Finite ι] (hf : HasBoundedDifferences f c) (hc : ∀ i, c i = 0)
    (x y : ∀ i, α i) : f x = f y := by
  have := Fintype.ofFinite ι
  have h := hf.abs_sub_le_sum x y
  simp only [hc, Finset.sum_const_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end HasBoundedDifferences

/-- A sum of coordinate scores whose `i`-th score varies by at most `c i` has bounded
differences `c`. -/
theorem hasBoundedDifferences_sum [Fintype ι] {score : ∀ i, α i → ℝ} {c : ι → ℝ}
    (hscore : ∀ i a b, |score i a - score i b| ≤ c i) :
    HasBoundedDifferences (fun x => ∑ i, score i (x i)) c := by
  intro x i a
  have hrest : ∑ j ∈ Finset.univ.erase i, score j (Function.update x i a j) =
      ∑ j ∈ Finset.univ.erase i, score j (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change |∑ j, score j (Function.update x i a j) - ∑ j, score j (x j)| ≤ c i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hrest,
    add_sub_add_right_eq_sub]
  exact hscore i a (x i)

/-- A sum of coordinate scores with `score i x ∈ [a i, b i]` has bounded differences
`fun i => b i - a i`. -/
theorem hasBoundedDifferences_sum_of_mem_Icc [Fintype ι] {score : ∀ i, α i → ℝ}
    {a b : ι → ℝ} (hscore : ∀ i x, score i x ∈ Set.Icc (a i) (b i)) :
    HasBoundedDifferences (fun x => ∑ i, score i (x i)) (fun i => b i - a i) :=
  hasBoundedDifferences_sum fun i x y =>
    abs_sub_le_iff.mpr ⟨by linarith [(hscore i x).2, (hscore i y).1],
      by linarith [(hscore i y).2, (hscore i x).1]⟩

/-- Dividing a sum of bounded coordinate scores by a nonnegative `k` gives bounded differences
`fun i => c i / k`. -/
theorem hasBoundedDifferences_sum_div [Fintype ι] {score : ∀ i, α i → ℝ} {c : ι → ℝ}
    (hscore : ∀ i a b, |score i a - score i b| ≤ c i) {k : ℝ} (hk : 0 ≤ k) :
    HasBoundedDifferences (fun x => (∑ i, score i (x i)) / k) (fun i => c i / k) :=
  (hasBoundedDifferences_sum hscore).div_const hk

/-- An empirical average `𝔼 i, score i (x i)` of coordinate scores varying by at most `c i` has
bounded differences `fun i => c i / Fintype.card ι`. -/
theorem hasBoundedDifferences_expect_coord [Fintype ι] {score : ∀ i, α i → ℝ} {c : ι → ℝ}
    (hscore : ∀ i a b, |score i a - score i b| ≤ c i) :
    HasBoundedDifferences (fun x => 𝔼 i, score i (x i)) (fun i => c i / Fintype.card ι) := by
  simpa only [Fintype.expect_eq_sum_div_card] using
    hasBoundedDifferences_sum_div hscore (Nat.cast_nonneg _)

/-- An empirical average `𝔼 i, score i (x i)` of coordinate scores in `[a i, b i]` has bounded
differences `fun i => (b i - a i) / Fintype.card ι`. -/
theorem hasBoundedDifferences_expect_coord_of_mem_Icc [Fintype ι] {score : ∀ i, α i → ℝ}
    {a b : ι → ℝ} (hscore : ∀ i x, score i x ∈ Set.Icc (a i) (b i)) :
    HasBoundedDifferences (fun x => 𝔼 i, score i (x i))
      (fun i => (b i - a i) / Fintype.card ι) := by
  simpa only [Fintype.expect_eq_sum_div_card] using
    (hasBoundedDifferences_sum_of_mem_Icc hscore).div_const (Nat.cast_nonneg _)

/-! ### Partial averages -/

/-- The coordinates of `y` outside `s` do not affect `s.piecewise y z`. -/
private theorem piecewise_update_left {s : Finset ι} {i : ι} (hi : i ∉ s) (y z : ∀ i, α i)
    (v : α i) : s.piecewise (Function.update y i v) z = s.piecewise y z :=
  s.piecewise_congr (fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..)
    fun _ _ => rfl

variable [Fintype ι] [∀ i, Fintype (α i)]

/-- Averaging over a product while overwriting the coordinates in `insert i s` is averaging
first over coordinate `i` and then over the coordinates in `s`. -/
private theorem sum_pi_piecewise_insert (p : ∀ i, PMF (α i)) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (x : ∀ i, α i) (F : (∀ i, α i) → ℝ) :
    ∑ y, (pi p y).toReal * F ((insert i s).piecewise y x) =
      ∑ v, (p i v).toReal *
        ∑ y, (pi p y).toReal * F (s.piecewise y (Function.update x i v)) := by
  have hsplit (y : ∀ i, α i) :
      (insert i s).piecewise y x = s.piecewise y (Function.update x i (y i)) := by
    rw [Finset.piecewise_insert, Finset.update_piecewise_of_notMem _ _ _ hi]
  simp only [hsplit]
  conv_lhs => rw [← pi_bind_update p i]
  rw [sum_bind_mul]
  refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  rw [pi_update_pure, sum_map_mul]
  simp only [Function.update_self, piecewise_update_left hi]

/-- The moment generating function bound after averaging out the coordinates in `s`, with the
remaining coordinates fixed to those of `x`. -/
private theorem sum_mul_exp_piecewise_le {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) (t : ℝ) (s : Finset ι)
    (x : ∀ i, α i) :
    ∑ y, (pi p y).toReal * Real.exp (t * (f (s.piecewise y x) -
      ∑ z, (pi p z).toReal * f (s.piecewise z x))) ≤
        Real.exp (t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.piecewise_empty, ← Finset.sum_mul, sum_toReal, one_mul, sub_self,
      mul_zero, Real.exp_zero, Finset.sum_empty, zero_div, le_refl]
  | insert i s hi ih =>
    let g (v : α i) := ∑ z, (pi p z).toReal * f (s.piecewise z (Function.update x i v))
    have hrange (v w : α i) : g v ≤ g w + c i := by
      have hdiff : g v - g w = ∑ z, (pi p z).toReal *
          (f (s.piecewise z (Function.update x i v)) -
            f (s.piecewise z (Function.update x i w))) := by
        simp only [g, ← Finset.sum_sub_distrib, mul_sub]
      rw [← sub_le_iff_le_add', hdiff]
      refine sum_mul_le _ _ _ fun z => ?_
      rw [← Finset.update_piecewise_of_notMem _ _ _ hi,
        ← Finset.update_piecewise_of_notMem _ _ _ hi,
        ← Function.update_idem w v (s.piecewise z x)]
      exact (le_abs_self _).trans (hf _ i v)
    obtain ⟨least, -, hleast⟩ := Finset.univ.exists_min_image g
      (Finset.univ_nonempty_iff.mpr ⟨(p i).support_nonempty.some⟩)
    have hhoeffding := sum_mul_exp_sub_mean_le (p i) g
      (fun v _ => ⟨hleast v (Finset.mem_univ v), hrange v least⟩) t
    rw [add_sub_cancel_left] at hhoeffding
    have hstep (v : α i) : ∑ y, (pi p y).toReal * Real.exp (t * (f (s.piecewise y
        (Function.update x i v)) - ∑ w, (p i w).toReal * g w)) ≤
          Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) *
            Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
      calc
        _ = Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) * ∑ y, (pi p y).toReal *
            Real.exp (t * (f (s.piecewise y (Function.update x i v)) - g v)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (Function.update x i v)) (Real.exp_pos _).le
    rw [sum_pi_piecewise_insert p hi x f,
      sum_pi_piecewise_insert p hi x fun z => Real.exp (t * (f z - ∑ v, (p i v).toReal * g v))]
    calc
      _ ≤ ∑ v, (p i v).toReal * (Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) *
          Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hstep v) ENNReal.toReal_nonneg
      _ = (∑ v, (p i v).toReal * Real.exp (t * (g v - ∑ w, (p i w).toReal * g w))) *
          Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ ≤ Real.exp (t ^ 2 * c i ^ 2 / 8) * Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) :=
        mul_le_mul_of_nonneg_right hhoeffding (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Finset.sum_insert hi]
        ring_nf

/-! ### McDiarmid's inequality -/

namespace HasBoundedDifferences

variable {f : (∀ i, α i) → ℝ} {c : ι → ℝ}

/-- **The bounded-differences moment bound.** For independent coordinates, a function with
bounded differences `c` has centered moment generating function at most
`exp (t² ∑ i, c i ^ 2 / 8)`. -/
theorem sum_pi_mul_exp_le (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) (t : ℝ) :
    ∑ x, (pi p x).toReal * Real.exp (t * (f x - ∑ y, (pi p y).toReal * f y)) ≤
      Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  obtain ⟨x, -⟩ := (pi p).support_nonempty
  simpa only [Finset.piecewise_univ] using sum_mul_exp_piecewise_le hf p t Finset.univ x

/-- A function of independent coordinates with bounded differences `c` is sub-Gaussian about
its mean with variance proxy `∑ i, (c i / 2) ^ 2`. -/
theorem hasSubgaussianMGF_pi [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) :
    HasSubgaussianMGF (fun x => f x - ∑ y, (pi p y).toReal * f y)
      (∑ i, (‖c i‖₊ / 2) ^ 2) (pi p).toMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    rw [mgf, PMF.integral_eq_sum]
    refine (hf.sum_pi_mul_exp_le p t).trans_eq (congrArg Real.exp ?_)
    simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
      Real.norm_eq_abs, NNReal.coe_ofNat, div_pow, sq_abs, ← Finset.sum_div]
    ring

/-- **McDiarmid's inequality**, upper tail [McDiarmid, Lemma 1.2][McDiarmid1989]: a function of
independent coordinates with bounded differences `c` satisfying `0 < ∑ i, c i ^ 2` exceeds its mean
by `ε` with probability at most `exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_ge_mean_add (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | (∑ y, (pi p y).toReal * f y) + ε ≤ f x}).toReal ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  have h := (hf.hasSubgaussianMGF_pi p).measure_ge_le hε
  simp only [le_sub_iff_add_le'] at h
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    ((Set.to_countable _).measurableSet)] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, div_pow, sq_abs, ← Finset.sum_div]
  exact (div_eq_div_iff (by linarith) hc.ne').mpr (by ring)

/-- **McDiarmid's inequality**, lower tail: a function of independent coordinates with bounded
differences `c` satisfying `0 < ∑ i, c i ^ 2` falls below its mean by `ε` with probability at most
`exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_le_mean_sub (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | f x ≤ (∑ y, (pi p y).toReal * f y) - ε}).toReal ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have h := hf.neg.pi_ge_mean_add p hc hε
  have hevent : {x : ∀ i, α i | (∑ y, (pi p y).toReal * -f y) + ε ≤ -f x} =
      {x | f x ≤ (∑ y, (pi p y).toReal * f y) - ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, mul_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rwa [hevent] at h

/-- **McDiarmid's inequality**, two-sided: a function of independent coordinates with bounded
differences `c` satisfying `0 < ∑ i, c i ^ 2` deviates from its mean by `ε` with probability at most
`2 exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_abs_sub_mean_ge (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | ε ≤ |f x - ∑ y, (pi p y).toReal * f y|}).toReal ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p) f (∑ y, (pi p y).toReal * f y) ε,
    hf.pi_ge_mean_add p hc hε, hf.pi_le_mean_sub p hc hε]

omit [DecidableEq ι] [Fintype ι] [∀ i, Fintype (α i)] in
private theorem exp_neg_two_mul_sqrt_le {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) :
    Real.exp (-2 * ((n * c) * Real.sqrt (Real.log (1 / δ) / (2 * n))) ^ 2 / (n * c ^ 2)) ≤
      δ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show -2 * ((n * c) ^ 2 * (Real.log (1 / δ) / (2 * n))) / (n * c ^ 2) = Real.log δ by
        rw [one_div, Real.log_inv]; field_simp,
      Real.exp_log hδ]
  · rw [Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by positivity) ((div_le_one hδ).2 hδ1.le)) (by positivity))]
    simpa only [mul_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero] using hδ1.le

/-- **Constant-step McDiarmid upper tail at confidence `δ`**: if `f` has constant bounded
differences `c > 0` on a nonempty index set, then `f` exceeds its mean by
`(card ι * c) * √(log (1 / δ) / (2 * card ι))` with probability at most `δ`. -/
theorem pi_ge_mean_add_const_sqrt_le [Nonempty ι] {c : ℝ}
    (hf : HasBoundedDifferences f (fun _ => c)) (p : ∀ i, PMF (α i))
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ((pi p).toOuterMeasure {x | (∑ y, (pi p y).toReal * f y) +
      (Fintype.card ι * c) * Real.sqrt (Real.log (1 / δ) / (2 * Fintype.card ι)) ≤
        f x}).toReal ≤ δ := by
  have hsum : ∑ _i : ι, c ^ 2 = Fintype.card ι * c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (hf.pi_ge_mean_add p (hsum ▸ by positivity) (by positivity)).trans
    (hsum ▸ exp_neg_two_mul_sqrt_le Fintype.card_pos hc hδ)

/-- **Constant-step McDiarmid lower tail at confidence `δ`**: if `f` has constant bounded
differences `c > 0` on a nonempty index set, then `f` falls below its mean by
`(card ι * c) * √(log (1 / δ) / (2 * card ι))` with probability at most `δ`. -/
theorem pi_le_mean_sub_const_sqrt_le [Nonempty ι] {c : ℝ}
    (hf : HasBoundedDifferences f (fun _ => c)) (p : ∀ i, PMF (α i))
    (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ((pi p).toOuterMeasure {x | f x ≤ (∑ y, (pi p y).toReal * f y) -
      (Fintype.card ι * c) * Real.sqrt (Real.log (1 / δ) / (2 * Fintype.card ι))}).toReal ≤ δ := by
  have hsum : ∑ _i : ι, c ^ 2 = Fintype.card ι * c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (hf.pi_le_mean_sub p (hsum ▸ by positivity) (by positivity)).trans
    (hsum ▸ exp_neg_two_mul_sqrt_le Fintype.card_pos hc hδ)

end HasBoundedDifferences

/-! ### Hoeffding's inequality for `PMF.pi` empirical averages -/

section HoeffdingPi

private theorem sum_pi_mul_sum_div (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ) (k : ℝ) :
    ∑ y, (pi p y).toReal * ((∑ i, g i (y i)) / k) =
      (∑ i, ∑ x, (p i x).toReal * g i x) / k := by
  simp_rw [Finset.sum_div]
  rw [sum_pi_mul_sum p (fun i x => g i x / k)]
  simp only [mul_div_assoc]

omit [DecidableEq ι] [∀ i, Fintype (α i)] in
private theorem hoeffding_avg_exp_eq [Nonempty ι] {a b ε : ℝ} (hab : a < b) :
    -2 * ε ^ 2 / ∑ _i : ι, ((b - a) / Fintype.card ι) ^ 2 =
      -2 * Fintype.card ι * ε ^ 2 / (b - a) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hba : 0 < b - a := sub_pos.2 hab
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq ι] in
/-- **Hoeffding's inequality (upper tail)** for an empirical average `(∑ i, g i (x i)) / card ι`
of independent coordinate scores in `[a, b]` under `PMF.pi p` [Hoeffding1963]. -/
theorem hoeffding_pi_avg_ge [Nonempty ι] (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ)
    {a b : ℝ} (hab : a < b) (hg : ∀ i x, g i x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | (∑ i, ∑ y, (p i y).toReal * g i y) / Fintype.card ι + ε ≤
      (∑ i, g i (x i)) / Fintype.card ι}).toReal ≤
      Real.exp (-2 * Fintype.card ι * ε ^ 2 / (b - a) ^ 2) := by
  classical
  have hba : 0 < b - a := sub_pos.2 hab
  have hV : 0 < ∑ _i : ι, ((b - a) / Fintype.card ι) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; positivity
  simpa only [sum_pi_mul_sum_div, hoeffding_avg_exp_eq (ι := ι) hab] using
    ((hasBoundedDifferences_sum_of_mem_Icc hg).div_const
      (Nat.cast_nonneg (Fintype.card ι))).pi_ge_mean_add p hV hε

omit [DecidableEq ι] in
/-- **Hoeffding's inequality (lower tail)** for an empirical average `(∑ i, g i (x i)) / card ι`
of independent coordinate scores in `[a, b]` under `PMF.pi p` [Hoeffding1963]. -/
theorem hoeffding_pi_avg_le [Nonempty ι] (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ)
    {a b : ℝ} (hab : a < b) (hg : ∀ i x, g i x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | (∑ i, g i (x i)) / Fintype.card ι ≤
      (∑ i, ∑ y, (p i y).toReal * g i y) / Fintype.card ι - ε}).toReal ≤
      Real.exp (-2 * Fintype.card ι * ε ^ 2 / (b - a) ^ 2) := by
  have h := hoeffding_pi_avg_ge p (fun i x => -g i x) (neg_lt_neg hab)
    (fun i x => ⟨neg_le_neg (hg i x).2, neg_le_neg (hg i x).1⟩) hε
  have hevent : {x : ∀ i, α i | (∑ i, ∑ y, (p i y).toReal * -g i y) / Fintype.card ι + ε ≤
      (∑ i, -g i (x i)) / Fintype.card ι} =
      {x | (∑ i, g i (x i)) / Fintype.card ι ≤
        (∑ i, ∑ y, (p i y).toReal * g i y) / Fintype.card ι - ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, mul_neg, Finset.sum_neg_distrib, neg_div]
    constructor <;> intro hx <;> linarith
  simpa only [hevent, neg_sub_neg] using h

omit [DecidableEq ι] [∀ i, Fintype (α i)] in
/-- **Uniform empirical-average Hoeffding inequality (upper tail)** [Hoeffding1963]: for
independent uniform draws from `Ω` and coordinate scores in `[a, b]`, the empirical average exceeds
its expectation by `ε ≥ 0` with probability at most `exp (-2 * card ι * ε² / (b - a)²)`. -/
theorem hoeffding_pi_uniform_avg_ge [Nonempty ι] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : ι → Ω → ℝ) {a b : ℝ} (hab : a < b) (hg : ∀ i ω, g i ω ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi fun _ : ι => PMF.uniformOfFintype Ω).toOuterMeasure
      {y | (∑ i, (∑ ω, g i ω) / Fintype.card Ω) / Fintype.card ι + ε ≤
        (∑ i, g i (y i)) / Fintype.card ι}).toReal ≤
      Real.exp (-2 * Fintype.card ι * ε ^ 2 / (b - a) ^ 2) := by
  simpa only [PMF.sum_uniformOfFintype_toReal_mul_eq_div] using
    hoeffding_pi_avg_ge (fun _ : ι => PMF.uniformOfFintype Ω) g hab hg hε

omit [DecidableEq ι] [∀ i, Fintype (α i)] in
/-- **Uniform empirical-average Hoeffding inequality (lower tail)** [Hoeffding1963]: for
independent uniform draws from `Ω` and coordinate scores in `[a, b]`, the empirical average falls
below its expectation by `ε ≥ 0` with probability at most `exp (-2 * card ι * ε² / (b - a)²)`. -/
theorem hoeffding_pi_uniform_avg_le [Nonempty ι] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : ι → Ω → ℝ) {a b : ℝ} (hab : a < b) (hg : ∀ i ω, g i ω ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi fun _ : ι => PMF.uniformOfFintype Ω).toOuterMeasure
      {y | (∑ i, g i (y i)) / Fintype.card ι ≤
        (∑ i, (∑ ω, g i ω) / Fintype.card Ω) / Fintype.card ι - ε}).toReal ≤
      Real.exp (-2 * Fintype.card ι * ε ^ 2 / (b - a) ^ 2) := by
  simpa only [PMF.sum_uniformOfFintype_toReal_mul_eq_div] using
    hoeffding_pi_avg_le (fun _ : ι => PMF.uniformOfFintype Ω) g hab hg hε

end HoeffdingPi

/-! ### Product-measure McDiarmid inequality -/

section MeasurePi

open scoped NNReal

/-- Prefix-spliced Doob average of a measurable function on a product probability space. -/
private noncomputable def prefixAvg {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (k : ℕ) (v : ∀ i, α i) : ℝ :=
  ∫ w, f (fun j => if j.val < k then v j else w j) ∂Measure.pi μ

private theorem prefixAvg_update_of_le {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) {k : ℕ} {j : Fin m} (hk : k ≤ j.val)
    (v : ∀ i, α i) (z : α j) :
    prefixAvg μ f k (Function.update v j z) = prefixAvg μ f k v :=
  integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg f (funext fun r => by
    by_cases hr : r.val < k
    · have hne : r ≠ j := fun h => by subst h; omega
      simp only [hr, ↓reduceIte, Function.update_of_ne hne]
    · simp only [hr, ↓reduceIte]))

private theorem integral_prefixAvg_succ_update {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (i : Fin m) (v : ∀ j, α j)
    (hint : Integrable (fun w => f (fun j => if j.val < i.val then v j else w j)) (Measure.pi μ)) :
    (∫ z, prefixAvg μ f (i.val + 1) (Function.update v i z) ∂μ i) = prefixAvg μ f i.val v := by
  have hupd (z : α i) (w : ∀ j, α j) :
      (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z j else w j) =
        fun j : Fin m => if j.val < i.val then v j else Function.update w i z j := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hji (Fin.ext e); omega
      by_cases hj : j.val < i.val
      · simp only [hiff.mpr hj, hj, ↓reduceIte, Function.update_of_ne hji]
      · simp only [mt hiff.mp hj, hj, ↓reduceIte, Function.update_of_ne hji]
  simp_rw [prefixAvg, hupd]
  exact integral_integral_update_swap μ hint i

/-- **McDiarmid's bounded-differences sub-Gaussian inequality on general product probability
spaces** [McDiarmid, Lemma 1.2][McDiarmid1989], extending
`Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi` from finite PMFs to arbitrary
product probability measures `Measure.pi μ` via `ProbabilityTheory.hasSubgaussianMGF_sum_pi`. -/
theorem hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ≥0} (hf : Measurable f)
    (hdiff : HasBoundedDifferences f fun i => (c i : ℝ)) :
    HasSubgaussianMGF (fun v => f v - ∫ w, f w ∂Measure.pi μ)
      (∑ i : Fin m, (c i / 2) ^ 2) (Measure.pi μ) := by
  let v₀ : ∀ i, α i := fun i => (nonempty_of_isProbabilityMeasure (μ i)).some
  let B : ℝ := |f v₀| + ∑ i : Fin m, (c i : ℝ)
  have hB (v : ∀ i, α i) : |f v| ≤ B := by
    have h := hdiff.abs_sub_le_sum v v₀
    linarith [abs_sub_abs_le_abs_sub (f v) (f v₀)]
  have hsplice_meas (k : ℕ) :
      Measurable (fun p : (∀ i, α i) × (∀ i, α i) =>
        f (fun j => if j.val < k then p.1 j else p.2 j)) :=
    hf.comp (Measurable.of_eval fun j => by
      by_cases hj : j.val < k
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.1 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_fst
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.2 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_snd)
  have havg_meas (k : ℕ) : Measurable (prefixAvg μ f k) :=
    (hsplice_meas k).stronglyMeasurable.integral_prod_right'.measurable
  have hsplice_int (k : ℕ) (v : ∀ i, α i) :
      Integrable (fun w => f (fun j => if j.val < k then v j else w j)) (Measure.pi μ) :=
    Integrable.of_bound
      ((hsplice_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
  let Y (i : Fin m) (v : ∀ j, α j) : ℝ := prefixAvg μ f (i.val + 1) v - prefixAvg μ f i.val v
  have hadapted : ∀ i j : Fin m, i < j → ∀ v z, Y i (Function.update v j z) = Y i v :=
    fun i j hij v z => by
      simp only [Y, prefixAvg_update_of_le μ f hij v z,
        prefixAvg_update_of_le μ f (Nat.le_of_lt hij) v z]
  have hmean : ∀ i v, ∫ z, Y i (Function.update v i z) ∂μ i = 0 := fun i v => by
    have hint1 : Integrable (fun z => prefixAvg μ f (i.val + 1) (Function.update v i z)) (μ i) :=
      Integrable.of_bound (((havg_meas _).comp
        (measurable_update'.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun _ => (norm_integral_le_integral_norm _).trans
          ((integral_mono (hsplice_int _ _).norm (integrable_const B)
            fun _ => by simpa [Real.norm_eq_abs] using hB _).trans_eq (by simp)))
    simp_rw [Y, prefixAvg_update_of_le μ f le_rfl v]
    rw [integral_sub hint1 (integrable_const _),
      integral_prefixAvg_succ_update μ i v (hsplice_int i.val v), integral_const]
    simp
  have hrange : ∀ i v, ∃ a : ℝ, ∀ z, Y i (Function.update v i z) ∈ Set.Icc a (a + c i) :=
    fun i v => by
      have : Nonempty (α i) := nonempty_of_isProbabilityMeasure (μ i)
      have hstep (z₁ z₂ : α i) :
          |Y i (Function.update v i z₁) - Y i (Function.update v i z₂)| ≤ c i := by
        dsimp only [Y]
        rw [prefixAvg_update_of_le μ f le_rfl v, prefixAvg_update_of_le μ f le_rfl v,
          sub_sub_sub_cancel_right]
        dsimp only [prefixAvg]
        rw [← integral_sub (hsplice_int _ _) (hsplice_int _ _), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono ((hsplice_int _ _).sub (hsplice_int _ _)).norm
            (integrable_const (c i : ℝ)) fun w => ?_).trans_eq (by simp))
        have heq : (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z₁ j else w j) =
            Function.update
              (fun j : Fin m =>
                if j.val < i.val + 1 then Function.update v i z₂ j else w j) i z₁ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp only [Function.update_of_ne hji]
        rw [Real.norm_eq_abs, Pi.sub_apply, heq]; exact hdiff _ i z₁
      let z₀ : α i := Classical.arbitrary (α i)
      have hbdd : BddBelow (Set.range fun z => Y i (Function.update v i z)) :=
        ⟨Y i (Function.update v i z₀) - c i, by
          rintro _ ⟨z, rfl⟩; linarith [(abs_le.mp (hstep z z₀)).1]⟩
      refine ⟨⨅ z, Y i (Function.update v i z), fun z => ⟨ciInf_le hbdd z, ?_⟩⟩
      linarith [show Y i (Function.update v i z) - c i ≤ ⨅ z', Y i (Function.update v i z') from
        le_ciInf fun z' => by linarith [(abs_le.mp (hstep z z')).2]]
  have htel : (fun v => f v - ∫ w, f w ∂Measure.pi μ) = fun v => ∑ i : Fin m, Y i v := by
    ext v
    rw [Fin.sum_univ_eq_sum_range (fun k => prefixAvg μ f (k + 1) v - prefixAvg μ f k v) m,
      Finset.sum_range_sub (fun k => prefixAvg μ f k v) m]
    simp [prefixAvg]
  exact htel ▸ ProbabilityTheory.hasSubgaussianMGF_sum_pi (μ := μ) (c := c)
    (fun _ => (havg_meas _).sub (havg_meas _)) hadapted hmean hrange

/-- **McDiarmid's inequality on `Measure.pi`, upper tail** [McDiarmid1989, Lemma 1.2]: a measurable
function with bounded differences `c` exceeds its integral by `ε ≥ 0` with probability at most
`exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem measureReal_ge_integral_add_of_boundedDifferences_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ≥0} (hf : Measurable f)
    (hdiff : HasBoundedDifferences f fun i => (c i : ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {v | (∫ w, f w ∂Measure.pi μ) + ε ≤ f v} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, (c i : ℝ) ^ 2) := by
  have h :=
    (hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ) hf hdiff).measure_ge_le hε
  simp only [le_sub_iff_add_le'] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  push_cast
  simp only [div_pow, ← Finset.sum_div]
  ring

/-- **Constant-step McDiarmid upper tail on `Measure.pi`**: for constant coordinate difference
bound `c`, `f` exceeds its integral by `ε ≥ 0` with probability at most
`exp (-2 ε² / (m * c²))`. -/
theorem measureReal_ge_integral_add_of_const_boundedDifferences_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ℝ}
    (hdiff : HasBoundedDifferences f fun _ => c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {v | (∫ w, f w ∂Measure.pi μ) + ε ≤ f v} ≤
      Real.exp (-2 * ε ^ 2 / (m * c ^ 2)) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coe_nnNorm,
    Real.norm_eq_abs, sq_abs]
    using measureReal_ge_integral_add_of_boundedDifferences_pi (μ := μ)
      (c := fun _ => ‖c‖₊) hf
      (hdiff.mono fun _ => by simpa only [coe_nnNorm, Real.norm_eq_abs] using le_abs_self c) hε

/-- **Confidence-`δ` constant-step McDiarmid upper tail on `Measure.pi`**: for `m > 0`,
constant bounded differences `c`, and `δ > 0`, `f` strictly exceeds its integral by
`(m * c) * √(log (1 / δ) / (2 * m))` with probability at most `δ`. -/
theorem measureReal_gt_integral_add_sqrt_of_const_boundedDifferences_pi {m : ℕ} (hm : 0 < m)
    {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {c : ℝ} (hdiff : HasBoundedDifferences f fun _ => c) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi μ).real
      {v | (∫ w, f w ∂Measure.pi μ) + (m * c) * Real.sqrt (Real.log (1 / δ) / (2 * m)) < f v} ≤
      δ := by
  have hc : 0 ≤ c :=
    (abs_nonneg _).trans <|
      hdiff (fun i => (nonempty_of_isProbabilityMeasure (μ i)).some) ⟨0, hm⟩
        (nonempty_of_isProbabilityMeasure (μ ⟨0, hm⟩)).some
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hempty : {v : ∀ i, α i | (∫ w, f w ∂Measure.pi μ) +
        (m * (0 : ℝ)) * Real.sqrt (Real.log (1 / δ) / (2 * m)) < f v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv => by
        have hint : (∫ w, f w ∂Measure.pi μ) = f v := by
          simpa only [integral_const, probReal_univ, one_smul] using
            integral_congr_ae (μ := Measure.pi μ) (Filter.Eventually.of_forall fun w =>
              hdiff.eq_of_zero (fun _ => rfl) w v)
        simp only [Set.mem_ofPred_eq, hint, mul_zero, zero_mul, add_zero, lt_self_iff_false] at hv
    simp only [hempty, measureReal_empty, hδ.le]
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ hv => hv.le)).trans <|
      (measureReal_ge_integral_add_of_const_boundedDifferences_pi (μ := μ) hf hdiff
        (by positivity)).trans (HasBoundedDifferences.exp_neg_two_mul_sqrt_le hm hc_pos hδ)

end MeasurePi

/-! ### Finite-expectation sub-Gaussian MGF factorization and Chernoff tails -/

section FiniteExpectSubGaussian

/-- **MGF factorization on finite product spaces**: the uniform average of `exp (∑ i, g i (x i))`
over `ι → α` factors as the product of the coordinate averages `∏ i, 𝔼 a, exp (g i a)`. -/
theorem expect_exp_sum_pi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (g : ι → α → ℝ) :
    𝔼 x : ι → α, Real.exp (∑ i : ι, g i (x i)) = ∏ i : ι, 𝔼 a : α, Real.exp (g i a) := by
  simp_rw [Real.exp_sum]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [← Fintype.prod_sum (fun i a => Real.exp (g i a)), Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]

/-- **Sub-Gaussian MGF bound for partial sums of independent uniform coordinates**: if each
coordinate `i ∈ s` has uniform MGF at most `exp (lam² * v i / 2)`, then `∑ i ∈ s, g i (x i)` has
uniform MGF at most `exp (lam² * (∑ i ∈ s, v i) / 2)`. -/
theorem expect_exp_mul_sum_pi_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : Finset ι) (g : ι → α → ℝ) (v : ι → ℝ) (lam : ℝ)
    (hg : ∀ i ∈ s, 𝔼 a : α, Real.exp (lam * g i a) ≤ Real.exp (lam ^ 2 * v i / 2)) :
    𝔼 x : ι → α, Real.exp (lam * ∑ i ∈ s, g i (x i)) ≤
      Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / 2) := by
  have hsplit (x : ι → α) :
      lam * ∑ i ∈ s, g i (x i) = ∑ i : ι, if i ∈ s then lam * g i (x i) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hsplit]
  rw [expect_exp_sum_pi (g := fun i a => if i ∈ s then lam * g i a else 0)]
  calc ∏ i : ι, 𝔼 a : α, Real.exp (if i ∈ s then lam * g i a else 0)
      ≤ ∏ i : ι, if i ∈ s then Real.exp (lam ^ 2 * v i / 2) else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => (Real.exp_pos _).le)
          fun i _ => ?_
        by_cases hi : i ∈ s
        · simpa only [hi, ↓reduceIte] using hg i hi
        · rcases isEmpty_or_nonempty α with _ | _
          · simp only [hi, ↓reduceIte, Finset.univ_eq_empty, Finset.expect_empty, zero_le_one]
          · simp only [hi, ↓reduceIte, Real.exp_zero, Fintype.expect_const, le_rfl]
    _ = Real.exp (lam ^ 2 * (∑ i ∈ s, v i) / 2) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
          Finset.univ_inter, ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]

/-- **Finite-expectation exponential Markov (Chernoff) bound**: for `lam ≥ 0` and any threshold
`t`, `𝔼 ω, 𝟙_{t ≤ X ω} ≤ exp (-lam * t) * 𝔼 ω, exp (lam * X ω)`. -/
theorem expect_ite_ge_le_exp_mul_expect_exp {Ω : Type*} [Fintype Ω] (X : Ω → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    (𝔼 ω : Ω, if t ≤ X ω then (1 : ℝ) else 0) ≤
      Real.exp (-lam * t) * 𝔼 ω : Ω, Real.exp (lam * X ω) := by
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun ω _ => ?_
  by_cases h : t ≤ X ω
  · simp only [h, ↓reduceIte, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  · simp only [h, ↓reduceIte]
    positivity

/-- **One-sided finite-expectation sub-Gaussian tail**: if `𝔼 ω, exp ((t / v) * X ω) ≤
exp ((t / v)² * v / 2)` for `v > 0` and `t ≥ 0`, then `𝔼 ω, 𝟙_{t ≤ X ω} ≤ exp (-t² / (2 * v))`. -/
theorem expect_ite_ge_le_of_expect_exp_le {Ω : Type*} [Fintype Ω] {X : Ω → ℝ} {v t : ℝ}
    (hv : 0 < v) (ht : 0 ≤ t)
    (hmgf : 𝔼 ω : Ω, Real.exp ((t / v) * X ω) ≤ Real.exp ((t / v) ^ 2 * v / 2)) :
    (𝔼 ω : Ω, if t ≤ X ω then (1 : ℝ) else 0) ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
  refine (expect_ite_ge_le_exp_mul_expect_exp X (div_nonneg ht hv.le) t).trans ?_
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp [hv.ne']
  ring

/-- **Two-sided finite-expectation sub-Gaussian tail**: if `𝔼 ω, exp (±(t / v) * X ω) ≤
exp ((t / v)² * v / 2)` for `v > 0` and `t ≥ 0`, then
`𝔼 ω, 𝟙_{t ≤ |X ω|} ≤ 2 * exp (-t² / (2 * v))`. -/
theorem expect_ite_abs_ge_le_of_expect_exp_le {Ω : Type*} [Fintype Ω] {X : Ω → ℝ} {v t : ℝ}
    (hv : 0 < v) (ht : 0 ≤ t)
    (hpos : 𝔼 ω : Ω, Real.exp ((t / v) * X ω) ≤ Real.exp ((t / v) ^ 2 * v / 2))
    (hneg : 𝔼 ω : Ω, Real.exp (-(t / v) * X ω) ≤ Real.exp ((t / v) ^ 2 * v / 2)) :
    (𝔼 ω : Ω, if t ≤ |X ω| then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(t ^ 2 / (2 * v))) := by
  have hle : (𝔼 ω : Ω, if t ≤ |X ω| then (1 : ℝ) else 0) ≤
      (𝔼 ω : Ω, if t ≤ X ω then (1 : ℝ) else 0) + (𝔼 ω : Ω, if t ≤ -X ω then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun ω _ => ?_
    by_cases h1 : t ≤ X ω <;> by_cases h2 : t ≤ -X ω <;>
      simp only [le_abs, h1, h2, or_true, true_or, or_self, ↓reduceIte] <;> norm_num
  linarith [expect_ite_ge_le_of_expect_exp_le hv ht hpos,
    expect_ite_ge_le_of_expect_exp_le (X := fun ω => -X ω) hv ht
      (by simpa only [mul_neg, neg_mul] using hneg)]

/-- **Strict two-sided finite-expectation sub-Gaussian tail**: if `𝔼 ω, exp (±(t / v) * X ω) ≤
exp ((t / v)² * v / 2)` for `v > 0` and `t ≥ 0`, then
`𝔼 ω, 𝟙_{t < |X ω|} ≤ 2 * exp (-t² / (2 * v))`. -/
theorem expect_ite_abs_gt_le_of_expect_exp_le {Ω : Type*} [Fintype Ω] {X : Ω → ℝ} {v t : ℝ}
    (hv : 0 < v) (ht : 0 ≤ t)
    (hpos : 𝔼 ω : Ω, Real.exp ((t / v) * X ω) ≤ Real.exp ((t / v) ^ 2 * v / 2))
    (hneg : 𝔼 ω : Ω, Real.exp (-(t / v) * X ω) ≤ Real.exp ((t / v) ^ 2 * v / 2)) :
    (𝔼 ω : Ω, if t < |X ω| then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(t ^ 2 / (2 * v))) :=
  (Finset.expect_le_expect fun ω _ => by split_ifs <;> linarith).trans
    (expect_ite_abs_ge_le_of_expect_exp_le hv ht hpos hneg)

end FiniteExpectSubGaussian

end Cslib.Probability
