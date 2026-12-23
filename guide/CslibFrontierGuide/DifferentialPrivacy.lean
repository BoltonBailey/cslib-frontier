/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Privacy.DifferentialPrivacy.AboveThreshold
import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingLowerBound
import CslibFrontier.Privacy.DifferentialPrivacy.Packing
import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePAC
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.Reconstruction
import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Differential Privacy" =>
%%%
tag := "differential-privacy"
%%%

Suppose `n` people answer a sensitive yes/no question, and we want to publish how many said yes.
Publishing the exact count can expose someone: anyone who already knows the other `n - 1` answers
can subtract them and read off the last one. Differential privacy limits what such an observer
can learn. It asks that the published output be almost as likely whichever answer any one person
gave.

This chapter follows that survey through the library's definition of privacy and two ways to
satisfy it: each person randomizes their own answer, or a trusted curator adds noise to the count.
It then combines several private results, chooses an option privately, and shows what no private
mechanism can do.

```
import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.Reconstruction

open Cslib Cslib.Privacy
open scoped ENNReal
```

```lean -show
open Cslib Cslib.Privacy
open scoped ENNReal
```

# What Privacy Means
%%%
tag := "dp-definition"
%%%

A dataset for the survey is a function `Fin n → Bool`, with one answer per person. Two datasets
are neighbors when they differ in at most one person's answer, which is
{name}`Cslib.Privacy.HammingAdjacent`:

```lean
example : HammingAdjacent ![true, false, true] ![true, true, true] := by
  rw [hammingAdjacent_iff_hammingDist_le_one]
  decide

example : ¬ HammingAdjacent ![true, false] ![false, true] := by
  rw [hammingAdjacent_iff_hammingDist_le_one]
  decide
```

A _mechanism_ `M : D → PMF R` takes a dataset to a probability distribution over outputs. It is
{name}`Cslib.Privacy.DifferentiallyPrivate` with parameters `ε` and `δ` when, for all neighboring
datasets `x` and `y` and every set `S` of outputs,

> `Pr[M x ∈ S] ≤ exp ε * Pr[M y ∈ S] + δ`.

The _privacy loss_ `ε` bounds how much one person can change the likelihood of an output, so
smaller is more private. The slack `δ` allows a small additive failure. The case `δ = 0` is called
pure differential privacy, and there the condition only needs checking one output at a time
({name}`Cslib.Privacy.DifferentiallyPrivate.iff_apply_le`). The notion of neighbor is an argument
of the definition, so a theorem always says which one it uses.

Two extreme mechanisms show what the definition accepts. One that ignores its input is private
with no loss at all. One that publishes a person's answer unchanged is not private for any `ε`,
unless `δ` is at least one:

```lean
example {D R : Type} (Adj : D → D → Prop) (p : PMF R) :
    DifferentiallyPrivate Adj (fun _ => p) 0 0 :=
  DifferentiallyPrivate.of_apply_le fun _ _ _ r => by simp

example (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ DifferentiallyPrivate (fun _ _ => True)
      (fun answer : Bool => PMF.pure answer) ε δ := by
  intro h
  -- Output `true` is certain for one answer, impossible for the other.
  have := h (x := true) (y := false) trivial {true}
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, ite_true,
    Bool.false_eq_true, ite_false, mul_zero, zero_add] at this
  exact absurd hδ (not_lt.mpr this)
```

Here `fun _ _ => True` makes any two answers neighbors, because one person's answer may change
arbitrarily. The condition `δ < 1` matters: since no probability exceeds one, every mechanism
satisfies the inequality when `δ` is one or more. To state a guarantee that cannot be empty in this
way, use {name}`Cslib.Privacy.DifferentiallyPrivateWithValidBudget`, which also records `0 ≤ ε` and
`δ < 1`.

# Randomized Response
%%%
tag := "dp-randomized-response"
%%%

In _randomized response_, nobody else has to be trusted with the true answer. Each person flips a
coin in private. On one side they answer truthfully; on the other they flip again and let the second
coin choose the answer. {name}`Cslib.Privacy.randomizedResponse` is this protocol, written as a
program over fair coins. The reported answer is the truth with probability `3/4`:

```lean
example :
    ProbComp.eval (randomizedResponse true) true = 3 / 4 := by
  rw [eval_randomizedResponse_apply]; rfl

example :
    ProbComp.eval (randomizedResponse true) false = 1 / 4 := by
  rw [eval_randomizedResponse_apply]; rfl
```

{name}`ProbComp.eval` turns the program into its output distribution, which is what the definition
of privacy talks about. A reported "yes" is three times as likely from someone whose true answer is
yes as from someone whose true answer is no, and `exp (ln 3) = 3`, so the privacy loss is `ln 3`.
The library proves that this is exact:

```lean
example {ε : ℝ} :
    DifferentiallyPrivate (fun _ _ => True)
      (fun truth => ProbComp.eval (randomizedResponse truth)) ε 0 ↔
      Real.log 3 ≤ ε :=
  differentiallyPrivate_randomizedResponse_iff
```

When all `n` people do this independently, the whole list of reported answers has the same
guarantee, however many people take part. Changing one person's true answer affects only their
own report:

```lean
example (n : ℕ) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x))
      (Real.log 3) 0 where
  epsilon_nonneg := Real.log_nonneg (by norm_num)
  delta_lt_one := zero_lt_one
  privateAtBudget := differentiallyPrivate_randomizedResponseSurvey n
```

The reports are still useful. On average a quarter of the people say yes because of the coins
alone, plus half of those whose true answer is yes. Doubling the reported fraction and
subtracting `1/2` therefore gives an estimate whose average is the true fraction
({name}`Cslib.Privacy.sum_eval_randomizedResponseSurvey_mul_estimator`).

Computing that estimate costs no extra privacy. This is _post-processing_: a function of a private
output is just as private, as long as it does not look at the data again.

```lean
example {n : ℕ} {R : Type} (f : (Fin n → Bool) → R) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool =>
        (ProbComp.eval (randomizedResponseSurvey x)).map f)
      (Real.log 3) 0 :=
  (differentiallyPrivate_randomizedResponseSurvey n).map f
```

# Adding Noise to a Count
%%%
tag := "dp-noisy-count"
%%%

If people trust a curator with their true answers, the curator can compute the exact count and
publish it with random noise. The noise has to hide the effect of one person, so the first question
is how far one person can move the count. That distance is the query's _sensitivity_:
{name}`Cslib.Privacy.Sensitivity` `Adj q Δ` says that `|q x - q y| ≤ Δ` for all neighbors `x`
and `y`. For a count it is one, because the count changes by at most the number of answers that
differ:

```lean
/-- The number of people who answered yes. -/
def countYes {n : ℕ} (x : Fin n → Bool) : ℤ :=
  ∑ i, if x i then 1 else 0

theorem sensitivity_countYes {n : ℕ} :
    Sensitivity HammingAdjacent
      (fun x : Fin n → Bool => (countYes x : ℝ)) 1 := by
  intro x y hxy
  calc |(countYes x : ℝ) - countYes y|
      = |∑ i, ((if x i then 1 else 0) - (if y i then 1 else 0) : ℝ)| := by
        simp [countYes, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |((if x i then 1 else 0) - (if y i then 1 else 0) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = hammingDist x y := by
        rw [hammingDist, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x i <;> cases y i <;> simp
    _ ≤ 1 := by
        exact_mod_cast hammingAdjacent_iff_hammingDist_le_one.mp hxy
```

The noise here is {name}`Cslib.Privacy.discreteLaplace`, a distribution on the integers that is
symmetric around zero. Each step away from zero makes a value less likely by the same factor,
`exp (-1 / t)`, where `t` is the _scale_. Moving the count by one therefore changes the
likelihood of any published value by at most `exp (1 / t)`. Taking `t = 1 / ε` gives privacy
loss `ε`:

```lean
example {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (addNoise (countYes (n := n))
        (discreteLaplace (1 / ε) (by positivity))) ε 0 :=
  differentiallyPrivate_addNoise_discreteLaplace one_pos
    sensitivity_countYes hε
```

The theorem applies to any integer-valued query: for `Δ > 0` and `ε > 0`, supply a proof that the
query has sensitivity `Δ`, and use noise of scale `Δ / ε`.

The error can also be stated exactly. This is the probability that the published count is off by
`m` or more:

```lean
example {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin n → Bool)
    {m : ℕ} (hm : m ≠ 0) :
    (addNoise countYes (discreteLaplace (1 / ε) (by positivity)) x
      ).toOuterMeasure {r | m ≤ (r - countYes x).natAbs} =
    ENNReal.ofReal
      (2 * Real.exp (-m / (1 / ε)) / (1 + Real.exp (-1 / (1 / ε)))) := by
  rw [addNoise_toOuterMeasure_le_natAbs_sub,
    discreteLaplace_toOuterMeasure_le_natAbs _ _ hm]
```

With `ε = 1`, the count is off by five or more about one time in a hundred. The number of people
does not appear in the formula, so the same error matters less in a larger survey. In exchange,
everyone has to trust the curator, which randomized response avoids.

The discrete Laplace distribution can produce arbitrarily large values, so it is a mathematical
distribution rather than a program over finitely many coins. These theorems describe the ideal
mechanism, not a particular sampler.

# Combining Mechanisms
%%%
tag := "dp-composition"
%%%

Publishing a noisy count once is private. Publishing it again every day with fresh noise is less so:
the average of many noisy counts gets close to the true one. _Composition_ theorems say how privacy
losses add up. For two mechanisms run on the same data with independent randomness, the losses are
summed, and so are the `δ`s when they are not zero:

```lean
example {n : ℕ} {R₁ R₂ : Type} {ε₁ ε₂ : ℝ}
    {M₁ : (Fin n → Bool) → PMF R₁} {M₂ : (Fin n → Bool) → PMF R₂}
    (h₁ : DifferentiallyPrivate HammingAdjacent M₁ ε₁ 0)
    (h₂ : DifferentiallyPrivate HammingAdjacent M₂ ε₂ 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ x
        return (r₁, r₂)) (ε₁ + ε₂) 0 := by
  simpa using h₁.prod h₂
```

An analyst often decides what to ask next after seeing the earlier answers.
{name}`Cslib.Privacy.adaptiveComposition` models this: `M history` is the mechanism for the next
round, chosen from the list of outputs so far. The losses still add up. For example, ten thousand
rounds with loss `1/1600` each have total loss `25/4`:

```lean
example {n : ℕ} {R : Type} {M : List R → (Fin n → Bool) → PMF R}
    (h : ∀ history,
      DifferentiallyPrivate HammingAdjacent (M history) (1 / 1600) 0) :
    DifferentiallyPrivate HammingAdjacent
      (adaptiveComposition M 10000) (25 / 4) 0 := by
  have := DifferentiallyPrivate.adaptiveComposition
    (ε := fun _ => 1 / 1600) (δ := fun _ => 0) h 10000
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this.mono (by norm_num) (by simp)
```

Adding the losses allows for every round leaking as much as possible in the same direction, which is
unlikely. _Advanced composition_ uses this: allowing a tiny `δ` makes the total grow roughly like
the square root of the number of rounds when the individual losses are small. The same ten thousand
rounds then have total loss `1`, with `δ = exp (-32)`, which is about one in a hundred trillion:

```lean
example {n : ℕ} {R : Type} {M : List R → (Fin n → Bool) → PMF R}
    (h : ∀ history,
      DifferentiallyPrivate HammingAdjacent (M history) (1 / 1600) 0) :
    DifferentiallyPrivate HammingAdjacent (adaptiveComposition M 10000)
      1 (ENNReal.ofReal (Real.exp (-32))) := by
  have hlog : Real.log (1 / Real.exp (-32)) = 32 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hsqrt :
      √(2 * (10000 : ℕ) * Real.log (1 / Real.exp (-32))) = 800 := by
    rw [hlog, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have := DifferentiallyPrivate.advancedComposition_of_target
    (fun _ _ => HammingAdjacent.symm) (M := M) (ε₀ := 1) (δ := 0) 10000
    (by decide) (δ' := Real.exp (-32)) zero_le_one (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by norm_num)) (by rw [hlog]; norm_num)
    fun history => by
      rw [hsqrt]
      norm_num
      simpa using h history
  simpa using this
```

This is the version to use when the total loss is fixed in advance;
{name}`Cslib.Privacy.DifferentiallyPrivate.advancedComposition` gives the general formula.

# Choosing an Option
%%%
tag := "dp-exponential"
%%%

Suppose the survey asks people to vote for one of several options, and we want to publish a popular
one. Now the output is a choice, and there is no number to add noise to. Instead, give each option a
score, here its number of votes:

```lean
/-- The number of people who voted for option `r`. -/
def votes {n : ℕ} {R : Type} [DecidableEq R]
    (x : Fin n → R) (r : R) : ℝ :=
  countYes fun i => decide (x i = r)
```

The {name}`Cslib.Privacy.exponentialMechanism` chooses an option at random, favoring high scores: it
picks `r` with probability proportional to `exp (ε * score / (2 * Δ))`, where `Δ` bounds how much
one person can change any single score. Changing one vote moves each option's count by at most one,
so `Δ = 1`, and the choice has privacy loss `ε`:

```lean
example {n : ℕ} {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent
      (exponentialMechanism (votes (n := n) (R := R)) 1 ε) ε 0 :=
  differentiallyPrivate_exponentialMechanism one_pos hε
    fun x y hxy r => sensitivity_countYes <|
      -- If the yes/no answers differ, then so do the votes.
      hxy.anti fun i hi hvote => hi (by simp only [hvote])
```

The chosen option is unlikely to be far behind the winner. With `k` options and `ε > 0`, the
probability that it trails by `(2 / ε) * (ln k + t)` votes or more is at most `exp (-t)`:

```lean
example {n : ℕ} {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → R) (t : ℝ) :
    (exponentialMechanism votes 1 ε x).toOuterMeasure
        {r | votes x r ≤ optUtility votes x -
          2 * 1 / ε * (Real.log (Fintype.card R) + t)} ≤
      ENNReal.ofReal (Real.exp (-t)) :=
  exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
    one_pos hε x t
```

Here {name}`Cslib.Privacy.optUtility` is the highest score. With four options and `ε = 1`, taking
`t = 3` shows that the choice trails the winner by nine votes or more at most five times in a
hundred, however many people vote.

# What Privacy Rules Out
%%%
tag := "dp-reconstruction"
%%%

Return to the yes/no survey. The error of one noisy count does not depend on the number of people.
Could we also publish the count for _every_ group of people, each with a small error? No: together,
those answers give away almost the whole dataset, whatever method produced them.

{name}`Cslib.Privacy.SubsetCountsWithin` `r x E` says that for every group `S`, the answer `r S` is
within `E` of the true number of people in `S` who said yes. The attack is simple: look for any
dataset that fits all the answers this well. The true dataset fits, so the search succeeds, and
{name}`Cslib.Privacy.hammingDist_reconstruct_le` shows that whatever it finds is wrong about at most
`4 * E` people. If a thousand people are surveyed and every answer is within `10`, the attacker
recovers at least `960` of their answers:

```lean
example {r : Finset (Fin 1000) → ℝ} {x : Fin 1000 → Bool}
    (h : SubsetCountsWithin r x 10) :
    hammingDist (reconstruct 10 r) x ≤ 40 := by
  have : (hammingDist (reconstruct 10 r) x : ℝ) ≤ (40 : ℕ) :=
    (hammingDist_reconstruct_le h).trans (by norm_num)
  exact Nat.cast_le.mp this
```

The attack searches all datasets, so it is not efficient. It still limits every private mechanism,
because the definition of privacy does not restrict the observer's computing power. If a mechanism
with privacy loss `ε` answers every group count within `E` with probability one, whatever the
dataset, then for a fixed `ε` the error `E` must grow in proportion to the number of people:

```lean
example {n : ℕ} {R : Type} {M : (Fin n → Bool) → PMF R} {ε E : ℝ}
    (h : DifferentiallyPrivate HammingAdjacent M ε 0)
    (answer : R → Finset (Fin n) → ℝ)
    (hE : ∀ x, (M x).toOuterMeasure
      {o | SubsetCountsWithin (answer o) x E} = 1) :
    n ≤ 4 * E * (1 + Real.exp ε) := by
  simpa using h.card_mul_one_sub_le_of_subsetCountsWithin
    ENNReal.zero_ne_top answer hE
```

For `ε = 1`, the error `E` must be at least about `n / 15`. Privacy therefore limits not only how
accurate one answer can be, but also how many accurate answers can be published.

# Where to Go Next
%%%
tag := "dp-next"
%%%

The same definition supports the rest of the library's differential privacy development:

* *Many queries, few answers.*
  {name}`Cslib.Privacy.differentiallyPrivate_aboveThreshold_discreteLaplace` reports the
  first query whose noisy value meets or exceeds a noisy threshold, or `none` if there is no such
  query. When all the queries have the same sensitivity bound, the privacy loss does not depend on
  how many there are.
* *Other measures of privacy loss.* {name}`Cslib.Privacy.RenyiDifferentiallyPrivate` and
  {name}`Cslib.Privacy.ZeroConcentratedDP` bound Rényi divergences between neighboring output
  distributions.
* *Private learning.* {name}`Cslib.Privacy.isPrivatePACLearner_privateERM_of_finite` learns any
  nonempty finite hypothesis class privately, given enough samples, provided that each hypothesis
  has a measurable set of misclassified examples.
* *More limits.* {name}`Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals` and
  {name}`Cslib.Privacy.DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals` bound how many people
  are needed to publish many statistics accurately.

The [area guide][privacy-guide] lists the main modules, and the [test clients][privacy-tests] apply
these results to small examples. The mechanisms and most of the terminology here follow Dwork and
Roth's _The Algorithmic Foundations of Differential Privacy_; the discrete Laplace theorems follow
Canonne, Kamath and Steinke's _The Discrete Gaussian for Differential Privacy_. The library's
docstrings give the exact theorem numbers.

[privacy-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Privacy/AGENTS.md
[privacy-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Privacy/DifferentialPrivacy.lean
