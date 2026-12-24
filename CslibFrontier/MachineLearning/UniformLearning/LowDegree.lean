/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sample-complexity step for the low-degree algorithm

This module formalizes the sample-complexity (statistical uniform-learning) step on the
noncomputable `UniformLearning.lowDegreeLearner` toward the low-degree algorithm of Linial, Mansour
and Nisan [LinialMansourNisan1993] and [O'Donnell, Section 3.4 (The Low-Degree Algorithm and
Theorem 3.29)][ODonnell2014]; it is not the cited running-time theorem, whose machine-level
`poly(n ^ t, 1 / ε)` running-time certification (and arbitrary concentrating family `ℱ` in Theorem
3.29) remains open on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131).

From `m` labeled examples `(x_j, y_j)`, `UniformLearning.empiricalCoeff` averages `y_j χ_S(x_j)`
over `ℝ` (reading labels as signs) for each set `S` with `#S ≤ t`, and
`UniformLearning.lowDegreeHypothesis` / `UniformLearning.lowDegreeLearner` outputs the sign of the
truncated expansion `∑_{#S ≤ t} c̃(S) χ_S`. Each `c̃(S)` is an average of `m` independent values in
`[-1, 1]` with mean `f̂(S)`, so by Hoeffding's inequality
(`Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le`) it deviates by at least `γ` with
probability at most `2 exp (-m γ² / 2)` (`UniformLearning.uniform_abs_empiricalCoeff_sub_ge_le`,
the sample-tail step in the proof of [O'Donnell, Proposition 3.30][ODonnell2014]). Let `N` be the
number of sets of at most `t` coordinates, at most `(n + 1) ^ t` for `n` coordinates
(`BitString.card_filter_card_le_le_pow`). By a union bound, all `N` estimates lie within
`γ = √(ε / (2 N))` except with probability at most `2 N exp (-m ε / (4 N))`
(`UniformLearning.uniform_exists_abs_empiricalCoeff_sub_ge_le`), and rounding the truncated
expansion then misclassifies at most a fraction `N γ² + W = ε / 2 + W` of inputs, where `W` is the
Fourier weight of `f` above degree `t` (`BitString.hammingDist_signRound_sum_mul_chi_div_le`, from
[O'Donnell, Proposition 3.31][ODonnell2014]). When `W ≤ ε / 2`, the hypothesis has error above `ε`
with probability at most `2 N exp (-m ε / (4 N))`
(`UniformLearning.uniform_lt_uniformError_lowDegreeHypothesis_le`), which is at most `δ` once
`m ≥ (4 N / ε) log (2 N / δ)` (`UniformLearning.lowDegreeLearner_learns`). This gives the
sample-complexity step after [O'Donnell, Theorem 3.29][ODonnell2014] specialized to the sets of at
most `t` coordinates.

**Scope and open runtime gap.** `empiricalCoeff`, `lowDegreeHypothesis` and `lowDegreeLearner` are
`noncomputable` definitions over `ℝ`, and `Learns` bounds only the sample failure probability on
uniform random examples; machine-level running-time certification and hypothesis representation stay
open on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.empiricalCoeff`: noncomputable empirical Fourier
  coefficient over `ℝ` of a sample of labeled examples.
* `Cslib.MachineLearning.UniformLearning.lowDegreeHypothesis`,
  `Cslib.MachineLearning.UniformLearning.lowDegreeLearner`: noncomputable low-degree hypothesis and
  uniform-distribution learner.

## Main results

* `Cslib.MachineLearning.UniformLearning.uniform_abs_empiricalCoeff_sub_ge_le`: Hoeffding
  sample-tail step for one empirical Fourier coefficient (toward Proposition 3.30; runtime open on
  [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).
* `Cslib.MachineLearning.UniformLearning.uniform_exists_abs_empiricalCoeff_sub_ge_le`: union-bound
  tail estimate across a finite family of sets.
* `Cslib.MachineLearning.UniformLearning.uniform_lt_uniformError_lowDegreeHypothesis_le`:
  failure-probability bound for `lowDegreeHypothesis` on uniform random examples.
* `Cslib.MachineLearning.UniformLearning.lowDegreeLearner_learns`: sample-complexity step on
  `lowDegreeLearner` for classes with Fourier weight at most `ε / 2` above degree `t` (runtime open
  on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability
open scoped BigOperators ENNReal

variable {ι : Type*} {m : ℕ}

/-! ### The algorithm -/

variable [Fintype ι] [DecidableEq ι]

/-- The empirical Fourier coefficient on `S` of a sample of labelled examples `(x_j, y_j)`: the
average of `y_j χ_S(x_j)` over the examples, reading the labels as signs. -/
@[expose] noncomputable def empiricalCoeff (e : LabeledSample (ι → Bool) Bool m)
    (S : Finset ι) : ℝ :=
  (∑ j, signVal (e j).2 * chi ℝ S (e j).1) / m

/-- The hypothesis of the low-degree algorithm of degree `t`: the sign of the empirical Fourier
expansion `∑_{#S ≤ t} c̃(S) χ_S` truncated at degree `t`. -/
noncomputable def lowDegreeHypothesis (t : ℕ) (e : LabeledSample (ι → Bool) Bool m) :
    (ι → Bool) → Bool :=
  signRound fun x => ∑ S with #S ≤ t, empiricalCoeff e S * chi ℝ S x

variable (ι) in
/-- Noncomputable low-degree learner of degree `t` from `m` examples: average the real Fourier
characters on sets of at most `t` coordinates empirically and output the sign of the truncated
expansion. Only statistical sample behavior is modeled; machine running-time certification stays
open on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
noncomputable def lowDegreeLearner (t m : ℕ) : Learner (ι → Bool) Bool m :=
  lowDegreeHypothesis t

/-- Hoeffding sample-tail step in the proof of [O'Donnell, Proposition 3.30][ODonnell2014] on the
noncomputable `empiricalCoeff` (not Proposition 3.30's `poly(n, 1 / γ) log (1 / δ)`-time estimator,
which stays open on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)): from
`m > 0` uniform random examples of `f`, the empirical coefficient on `S` deviates from `f̂(S)` by at
least `γ` with probability at most `2 exp (-m γ² / 2)`. -/
theorem uniform_abs_empiricalCoeff_sub_ge_le (hm : 0 < m) (f : (ι → Bool) → Bool) (S : Finset ι)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → ι → Bool)).toOuterMeasure
      {x | γ ≤ |empiricalCoeff (examples f x) S - fourierCoeff (fun x => signVal (f x)) S|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) :=
  PMF.uniform_abs_sum_div_sub_expect_ge_le hm (fun x => signVal (f x) * chi ℝ S x)
    (fun x => by rw [abs_mul, abs_signVal, abs_chi, one_mul]) hγ

/-- Union-bound tail estimate across `T` for the noncomputable `empiricalCoeff`: from `m > 0`
uniform random examples of `f`, some empirical coefficient on a set in `T` deviates by at least `γ`
with probability at most `#T · 2 exp (-m γ² / 2)`. -/
theorem uniform_exists_abs_empiricalCoeff_sub_ge_le (hm : 0 < m) (f : (ι → Bool) → Bool)
    (T : Finset (Finset ι)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → ι → Bool)).toOuterMeasure
      {x | ∃ S ∈ T, γ ≤ |empiricalCoeff (examples f x) S - fourierCoeff (fun x => signVal (f x)) S|}
        ≤ ENNReal.ofReal (#T * (2 * Real.exp (-(m * γ ^ 2) / 2))) := by
  have hU : {x : Fin m → ι → Bool | ∃ S ∈ T, γ ≤ |empiricalCoeff (examples f x) S -
      fourierCoeff (fun x => signVal (f x)) S|} =
        ⋃ S ∈ T, {x : Fin m → ι → Bool | γ ≤ |empiricalCoeff (examples f x) S -
          fourierCoeff (fun x => signVal (f x)) S|} := by
    ext x
    simp
  rw [hU]
  refine (MeasureTheory.measure_biUnion_finset_le T _).trans
    ((sum_le_sum fun S _ => uniform_abs_empiricalCoeff_sub_ge_le hm f S hγ).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-! ### The low-degree algorithm -/

/-- If every estimated coefficient `c S` for `S ∈ T` is within `γ` of `f̂(S)`, then rounding the
truncated expansion `∑ S ∈ T, c S * χ_S` has uniform error at most `#T * γ ^ 2` plus the Fourier
weight of `f` off `T`. -/
theorem uniformError_signRound_sum_mul_chi_le (f : (ι → Bool) → Bool) (T : Finset (Finset ι))
    (c : Finset ι → ℝ) {γ : ℝ}
    (hc : ∀ S ∈ T, |c S - fourierCoeff (fun x => signVal (f x)) S| ≤ γ) :
    uniformError f (signRound fun x => ∑ S ∈ T, c S * chi ℝ S x) ≤
      #T * γ ^ 2 + ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  refine (hammingDist_signRound_sum_mul_chi_div_le f T c).trans (add_le_add ?_ le_rfl)
  calc ∑ S ∈ T, (fourierCoeff (fun x => signVal (f x)) S - c S) ^ 2
      ≤ ∑ _S ∈ T, γ ^ 2 := sum_le_sum fun S hS => by
        rw [← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc S hS) 2
    _ = #T * γ ^ 2 := by rw [sum_const, nsmul_eq_mul]

/-- Failure-probability bound for the noncomputable `lowDegreeHypothesis` on uniform random examples
(statistical error step, with machine running time open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)). If the Fourier weight of
`f`, read as signs, on the sets of more than `t` coordinates is at most `ε / 2`, then from `m > 0`
uniform random examples `lowDegreeHypothesis` of degree `t` has error above `ε` with probability at
most `2 N exp (-m ε / (4 N))`, where `N` is the number of sets of at most `t` coordinates. -/
theorem uniform_lt_uniformError_lowDegreeHypothesis_le (f : (ι → Bool) → Bool) (t m : ℕ)
    (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε / 2) :
    (PMF.uniformOfFintype (Fin m → ι → Bool)).toOuterMeasure
      {x | ε < uniformError f (lowDegreeHypothesis t (examples f x))} ≤
        ENNReal.ofReal (2 * #{S : Finset ι | #S ≤ t} *
          Real.exp (-(m * ε) / (4 * #{S : Finset ι | #S ≤ t}))) := by
  set T : Finset (Finset ι) := {S : Finset ι | #S ≤ t} with hT
  set N : ℝ := (#T : ℝ)
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (card_filter_card_le_pos t)
  have hN : 0 < N := one_pos.trans_le hN1
  set μ := (PMF.uniformOfFintype (Fin m → ι → Bool)).toOuterMeasure
  set γ := Real.sqrt (ε / (2 * N))
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  have hγsq : γ ^ 2 = ε / (2 * N) := Real.sq_sqrt (by positivity)
  -- if every estimate is within `γ`, the hypothesis has error at most `ε`
  have hsub :
      {x : Fin m → ι → Bool | ε < uniformError f (lowDegreeHypothesis t (examples f x))} ⊆
        {x | ∃ S ∈ T, γ ≤ |empiricalCoeff (examples f x) S - fourierCoeff F S|} := by
    intro x hx
    by_contra hgood
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hgood
    have herr := uniformError_signRound_sum_mul_chi_le f T (empiricalCoeff (examples f x))
      fun S hS => (hgood S hS).le
    rw [hT, compl_filter] at herr
    simp only [not_le] at herr
    have hest : (#T : ℝ) * γ ^ 2 = ε / 2 := by
      rw [hγsq]
      change N * (ε / (2 * N)) = ε / 2
      field_simp
    exact absurd hx (not_lt.2 (herr.trans (by linarith)))
  refine (μ.mono hsub).trans ((uniform_exists_abs_empiricalCoeff_sub_ge_le hm f T hγ).trans_eq ?_)
  rw [hγsq]
  congr 1
  change N * (2 * Real.exp (-(m * (ε / (2 * N))) / 2)) = 2 * N * Real.exp (-(m * ε) / (4 * N))
  rw [show -(m * (ε / (2 * N))) / 2 = -(m * ε) / (4 * N) by field_simp; ring]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Turn a positive-sample exponential tail bound `K * exp (-(m / b))` into a confidence bound `δ`
once `m ≥ b * log (K / δ)` with `1 ≤ K`, handling `δ ≥ 1` automatically and deriving `0 < m`
when `δ < 1`. -/
theorem toOuterMeasure_le_ofReal_of_mul_log {α : Type*} {μ : PMF α} {S : Set α} {m : ℕ}
    {K b δ : ℝ} (hK : 1 ≤ K) (hb : 0 < b) (hδ : 0 < δ)
    (hm : b * Real.log (K / δ) ≤ m)
    (htail : 0 < m → μ.toOuterMeasure S ≤ ENNReal.ofReal (K * Real.exp (-((m : ℝ) / b)))) :
    μ.toOuterMeasure S ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (PMF.toOuterMeasure_le_one μ S).trans (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  have hKpos : 0 < K := one_pos.trans_le hK
  have hlog : 0 < Real.log (K / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  refine (htail hm_pos).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show -((m : ℝ) / b) = -(b⁻¹ * m) by ring]
  exact Real.mul_exp_neg_le_of_log le_rfl hKpos (inv_pos.2 hb) hδ
    (by rwa [div_inv_eq_mul, mul_comm])

/-- Sample-complexity (statistical uniform-learning) step on the noncomputable `lowDegreeLearner`
toward the low-degree algorithm of [LinialMansourNisan1993] and [O'Donnell, Section 3.4 (The
Low-Degree Algorithm and Theorem 3.29)][ODonnell2014]; the cited `poly(n ^ t, 1 / ε)` running-time
theorem is not proved here and stays open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). Let `N` be the number of
sets of at most `t` coordinates (at most `(n + 1) ^ t`, `BitString.card_filter_card_le_le_pow`).
From `m ≥ (4 N / ε) log (2 N / δ)` uniform random examples, `lowDegreeLearner` of degree `t`
learns, with error `ε` and confidence `1 - δ`, every class of Boolean functions whose Fourier
weight, read as signs, on the sets of more than `t` coordinates is at most `ε / 2`; only the number
of examples, the error and the confidence are certified. -/
theorem lowDegreeLearner_learns {t m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 4 * #{S : Finset ι | #S ≤ t} / ε * Real.log (2 * #{S : Finset ι | #S ≤ t} / δ) ≤ m)
    {C : ConceptClass (ι → Bool) Bool}
    (hC : ∀ f ∈ C, ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε / 2) :
    Learns (lowDegreeLearner ι t m) C ε δ := by
  rw [learns_iff]
  intro f hf
  have hN1 : (1 : ℝ) ≤ #{S : Finset ι | #S ≤ t} := Nat.one_le_cast.2 (card_filter_card_le_pos t)
  refine ENNReal.toReal_le_of_le_ofReal hδ.le
    (toOuterMeasure_le_ofReal_of_mul_log (by linarith) (by positivity) hδ hm fun hm_pos =>
      (uniform_lt_uniformError_lowDegreeHypothesis_le f t m hm_pos hε.le (hC f hf)).trans_eq ?_)
  congr 3
  field_simp

end Cslib.MachineLearning.UniformLearning
