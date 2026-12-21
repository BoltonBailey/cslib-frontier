/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration for independent finite samples

The finite-PMF form of Hoeffding's inequality exposes ordinary sums and event probabilities.
Its proof specializes McDiarmid's bounded-differences inequality
(`CslibFrontier.Probability.BoundedDifferences`) to sums of bounded coordinate scores via linearity
of expectation (`sum_pi_mul_sum`). No measurable-space choices appear in the client-facing
statements.

## Main results

* `Cslib.Probability.PMF.pi_sum_le_mean_sub`: lower-tail concentration of bounded scores.
* `Cslib.Probability.PMF.pi_sum_ge_mean_add`: the corresponding upper-tail bound.
* `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`: the two-sided bound.
* `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`,
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` and
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`: the three bounds for `[0, 1]`-valued
  scores at deviation `card ι * γ`, with the exponent `-2 card ι γ²` already normalized.
* `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`: the two-sided bound for the
  empirical average of a `[-1, 1]`-valued function at independent samples of any distribution.
* `Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le`: its special case at independent
  uniform points.
* `Cslib.Probability.PMF.iid_bool_count_far_le`: two-sided finite Hoeffding bound for the count of
  `true` draws in `N` i.i.d. Boolean trials.
* `Cslib.Probability.PMF.pi_iid_freq_hoeffding_union`: simultaneous two-sided finite Hoeffding
  union bound for empirical frequencies across a finite family of independent i.i.d. trials.
* `Cslib.Probability.PMF.card_abs_avg_sub_mean_ge_le` and
  `Cslib.Probability.PMF.exists_samples_avg_close`: finite-sample counting form of two-sided
  Hoeffding's inequality (`[Hoeffding1963]`, Section 2, Theorem 2, eq. (2.6)) and the resulting
  union-bound existence of deterministic samples for a finite family of Boolean predicates.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963].
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 3.3 and Proposition 1.
  These bounded-score estimates support repetition in entropy extraction; they do not assert
  the full smoothed conditional-entropy statement of that proposition.

Adapted from Probability/Concentration.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, reusing Mathlib's sub-Gaussian estimates.

-/

public section

namespace Cslib.Probability.PMF

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

omit [Fintype ι] [∀ i, Fintype (α i)] in
open Classical in
/-- Clamp each coordinate score to `0` outside the support of `p i`, so that it lies in
`[0, bound]` everywhere while preserving the score and its mean on the support of `pi p`. -/
private noncomputable def clampScore (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (i : ι) (a : α i) : ℝ :=
  if a ∈ (p i).support then score i a else 0

private theorem pi_sum_tail_le [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (P : ℝ → ℝ → Prop)
    (hP : ∀ [DecidableEq ι] (f : (∀ i, α i) → ℝ), HasBoundedDifferences f (fun _ => bound) →
      0 < ∑ _i : ι, bound ^ 2 →
      ((pi p).toOuterMeasure {x | P (f x) (∑ y, (pi p y).toReal * f y)}).toReal ≤
        Real.exp (-2 * ε ^ 2 / ∑ _i : ι, bound ^ 2)) :
    ((pi p).toOuterMeasure {outcome |
      P (∑ i, score i (outcome i)) (∑ i, ∑ a, (p i a).toReal * score i a)}).toReal ≤
        Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) := by
  classical
  have hmem (i : ι) (a : α i) : clampScore p score i a ∈ Set.Icc 0 bound :=
    if ha : a ∈ (p i).support then by simpa only [clampScore, ite_eq_left ha] using hscore i a ha
    else by simpa only [clampScore, ite_eq_right ha] using Set.left_mem_Icc.mpr hbound.le
  have hmean : ∑ y, (pi p y).toReal * ∑ i, clampScore p score i (y i) =
      ∑ i, ∑ a, (p i a).toReal * score i a :=
    (sum_pi_mul_sum _ _).trans <| Finset.sum_congr rfl fun i _ =>
      sum_toReal_mul_congr_support (p i) fun _ ha => ite_eq_left ha
  rw [toOuterMeasure_congr_on_support (pi p)
    (t := {x | P (∑ i, clampScore p score i (x i))
      (∑ y, (pi p y).toReal * ∑ i, clampScore p score i (y i))}) fun x hx => by
    simp only [Set.mem_ofPred_eq, hmean,
      show ∑ i, clampScore p score i (x i) = ∑ i, score i (x i) from
        Finset.sum_congr rfl fun i _ => ite_eq_left ((mem_support_pi_iff p x).mp hx i)]]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    hP _ (hasBoundedDifferences_sum fun i a b => abs_sub_le_iff.mpr
      ⟨by linarith [(hmem i a).2, (hmem i b).1], by linarith [(hmem i b).2, (hmem i a).1]⟩)
      (Finset.sum_pos (fun _ _ => sq_pos_of_pos hbound) Finset.univ_nonempty)

/-- The sum of independent bounded scores over a nonempty index type falls below its mean only with
exponentially small probability. The scores and their means are finite sums; all probabilities are
ordinary PMFs, and `0 < bound` ensures the Hoeffding denominator is strictly positive. -/
theorem pi_sum_le_mean_sub [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      ∑ i, score i (outcome i) ≤ (∑ i, ∑ a, (p i a).toReal * score i a) - ε}).toReal ≤
        Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) :=
  pi_sum_tail_le p score hbound hscore (fun s m => s ≤ m - ε) fun _ hbd hc =>
    hbd.pi_le_mean_sub p hc hε

/-- The upper-tail counterpart of `pi_sum_le_mean_sub`, obtained by clamping scores outside the
support and applying `HasBoundedDifferences.pi_ge_mean_add`. -/
theorem pi_sum_ge_mean_add [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      (∑ i, ∑ a, (p i a).toReal * score i a) + ε ≤ ∑ i, score i (outcome i)}).toReal ≤
        Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) :=
  pi_sum_tail_le p score hbound hscore (fun s m => m + ε ≤ s) fun _ hbd hc =>
    hbd.pi_ge_mean_add p hc hε

/-- The two-sided finite Hoeffding bound on a nonempty index set `[Nonempty ι]` with positive score
bound `0 < bound`, with an explicit factor of two for the two tails. -/
theorem pi_sum_abs_sub_mean_ge [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      ε ≤ |(∑ i, score i (outcome i)) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun outcome => ∑ i, score i (outcome i)) (∑ i, ∑ a, (p i a).toReal * score i a) ε,
    pi_sum_ge_mean_add p score hbound hscore hε, pi_sum_le_mean_sub p score hbound hscore hε]

private theorem card_mul_of_nonempty {β : Type*} {μ : PMF β} {E : Set β} {γ : ℝ}
    (hne : [Nonempty ι] → (μ.toOuterMeasure E).toReal ≤
      Real.exp (-2 * ((Fintype.card ι : ℝ) * γ) ^ 2 / (Fintype.card ι * 1 ^ 2))) :
    (μ.toOuterMeasure E).toReal ≤ Real.exp (-2 * Fintype.card ι * γ ^ 2) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      ← ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
  · refine hne.trans_eq (congrArg Real.exp ?_)
    have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

/-- `pi_sum_le_mean_sub` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the exponent
in normalized form: the sum falls `card ι * γ` below its mean with probability at most
`exp (-2 card ι γ²)`. -/
theorem pi_sum_le_mean_sub_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | ∑ i, score i (outcome i) ≤
      (∑ i, ∑ a, (p i a).toReal * score i a) - Fintype.card ι * γ}).toReal ≤
        Real.exp (-2 * Fintype.card ι * γ ^ 2) :=
  card_mul_of_nonempty fun {_} => pi_sum_le_mean_sub p score zero_lt_one hscore (by positivity)

/-- `pi_sum_ge_mean_add` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the exponent
in normalized form. -/
theorem pi_sum_ge_mean_add_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | (∑ i, ∑ a, (p i a).toReal * score i a) +
      Fintype.card ι * γ ≤ ∑ i, score i (outcome i)}).toReal ≤
        Real.exp (-2 * Fintype.card ι * γ ^ 2) :=
  card_mul_of_nonempty fun {_} => pi_sum_ge_mean_add p score zero_lt_one hscore (by positivity)

/-- `pi_sum_abs_sub_mean_ge` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the
exponent in normalized form: the sum is `card ι * γ` away from its mean with probability at most
`2 exp (-2 card ι γ²)`. -/
theorem pi_sum_abs_sub_mean_ge_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | Fintype.card ι * γ ≤
      |(∑ i, score i (outcome i)) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-2 * Fintype.card ι * γ ^ 2) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p) (fun x => ∑ i, score i (x i))
    (∑ i, ∑ a, (p i a).toReal * score i a) (Fintype.card ι * γ),
    pi_sum_ge_mean_add_card_mul p score hscore hγ, pi_sum_le_mean_sub_card_mul p score hscore hγ]

section Average

open Finset
open scoped BigOperators

private theorem le_abs_div_sub_iff {m : ℕ} (hm : 0 < m) (S μ γ : ℝ) :
    γ ≤ |S / m - μ| ↔ m * γ ≤ |S - m * μ| := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show S - m * μ = m * (S / m - μ) by field_simp, abs_mul, abs_of_pos hmR,
    mul_le_mul_iff_right₀ hmR]

/-- **Hoeffding's inequality for an empirical average** under any distribution: the average of a
function with values in `[-1, 1]` at `m > 0` independent samples of `p` is off from its mean by at
least `γ` with probability at most `2 exp (-m γ² / 2)`. -/
theorem pi_abs_sum_div_sub_sum_mul_ge_le {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α] (p : PMF α)
    (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    (pi fun _ : Fin m => p).toOuterMeasure
      {ω | γ ≤ |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have h := pi_sum_abs_sub_mean_ge (fun _ : Fin m => p) (fun _ a => 1 + s a) (bound := 2)
    (ε := m * γ) two_pos (fun _ a _ => ⟨by linarith [(abs_le.1 (hs a)).1],
      by linarith [(abs_le.1 (hs a)).2]⟩) (by positivity)
  simp only [mul_add, mul_one, sum_add_distrib, PMF.sum_toReal, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_sub_add_left_eq_sub, ← le_abs_div_sub_iff hm] at h
  exact h.trans_eq (congrArg (2 * Real.exp ·) (by field_simp [Nat.cast_ne_zero.mpr hm.ne']))

/-- **Hoeffding's inequality for an empirical average**: the average of a function with values in
`[-1, 1]` at `m > 0` independent uniform points is off from its mean by at least `γ` with
probability at most `2 exp (-m γ² / 2)`. This is `pi_abs_sum_div_sub_sum_mul_ge_le` for the
uniform distribution. -/
theorem uniform_abs_sum_div_sub_expect_ge_le {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α]
    [Nonempty α] (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → α)).toOuterMeasure
      {ω | γ ≤ |(∑ j, s (ω j)) / m - 𝔼 a, s a|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  have h := pi_abs_sum_div_sub_sum_mul_ge_le (m := m) hm (PMF.uniformOfFintype α) s hs hγ
  rwa [pi_uniformOfFintype, sum_uniformOfFintype_toReal_mul] at h

/-- Two-sided finite Hoeffding bound on the `true` count under `N > 0` i.i.d. Boolean trials,
stated directly with `PMF.pi (fun _ : Fin N => μ)` (so this module does not import `PMF.iid`). -/
theorem iid_bool_count_far_le {N : ℕ} (hN : 0 < N) (μ : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi fun _ : Fin N => μ).toOuterMeasure
      {x | ε ≤
        |((Finset.univ.filter fun t => x t = true).card : ℝ) - N * (μ true).toReal|}).toReal ≤
        2 * Real.exp (-2 * ε ^ 2 / N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  simpa [Finset.sum_boole] using
    pi_sum_abs_sub_mean_ge (fun _ : Fin N => μ) (fun _ b => if b then (1 : ℝ) else 0)
      (bound := 1) zero_lt_one (fun _ b _ => by cases b <;> simp) hε

/-- Simultaneous two-sided finite Hoeffding bound for empirical frequencies across a finite family
of independent i.i.d. trials: if each coordinate `i : ι` draws `m > 0` independent samples from
`q i`, the probability that any empirical frequency of `target i` deviates from
`(q i (target i)).toReal` by at least `γ` is at most `2 * card ι * exp (-2 * m * γ ^ 2)`. -/
theorem pi_iid_freq_hoeffding_union {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) (q : ι → PMF α) (target : ι → α) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi fun i : ι => pi fun _ : Fin m => q i).toOuterMeasure
      {ω | ∃ i : ι, γ ≤ |(∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) / (m : ℝ) -
        (q i (target i)).toReal|}).toReal ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
  let bad (i : ι) : Set (ι → Fin m → α) :=
    {ω | γ ≤ |(∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) / (m : ℝ) -
      (q i (target i)).toReal|}
  refine (toOuterMeasure_toReal_le_card_mul _ Finset.univ bad (E := {ω | ∃ i : ι, ω ∈ bad i})
    (c := 2 * Real.exp (-2 * (m : ℝ) * γ ^ 2))
    (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩) fun i _ => ?_).trans_eq
    (by rw [Finset.card_univ, mul_left_comm, ← mul_assoc])
  let μ : PMF Bool := (q i).map fun a => decide (a = target i)
  have hμ : μ true = q i (target i) := by
    rw [map_decide_apply_true, show {a | a = target i} = {target i} from rfl,
      PMF.toOuterMeasure_apply_singleton]
  have h := iid_bool_count_far_le hm μ (by positivity : 0 ≤ (m : ℝ) * γ)
  rw [pi_map (fun _ : Fin m => q i) (fun _ a => decide (a = target i)),
    PMF.toOuterMeasure_map_apply, ← pi_map_eval (fun i' : ι => pi fun _ : Fin m => q i') i,
    PMF.toOuterMeasure_map_apply] at h
  simp only [Set.preimage_ofPred_eq, hμ, ← Finset.sum_boole, decide_eq_true_eq,
    ← le_abs_div_sub_iff hm] at h
  exact h.trans_eq (congrArg (2 * Real.exp ·) (by field_simp [Nat.cast_ne_zero.mpr hm.ne']))

/-- **Finite-sample two-sided Hoeffding tail bound** ([Hoeffding1963], Section 2, Theorem 2,
eq. (2.6), p. 16): for a Boolean predicate `f : Ω → Bool` on a nonempty finite sample space `Ω`,
the number of `T`-tuples (`1 ≤ T`) whose empirical average deviates from the true mean `p` by at
least `δ ≥ 0` is at most `2 * |Ω| ^ T * exp (-2 * T * δ ^ 2)`. -/
theorem card_abs_avg_sub_mean_ge_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 ≤ δ) :
    let p : ℝ := ((Finset.univ.filter fun r : Ω => f r = true).card : ℝ) / (Fintype.card Ω : ℝ)
    ((Finset.univ.filter fun rs : Fin T → Ω =>
        δ ≤ |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) / (T : ℝ) - p|).card : ℝ) ≤
      2 * (Fintype.card Ω : ℝ) ^ T * Real.exp (-2 * (T : ℝ) * δ ^ 2) := by
  classical
  intro p
  have hmean : ∑ r : Ω, ((uniformOfFintype Ω) r).toReal * ((f r).toNat : ℝ) = p := by
    simp only [sum_uniformOfFintype_toReal_mul, Finset.expect_eq_sum_div_card, Finset.card_univ, p,
      show ∀ b : Bool, (b.toNat : ℝ) = if b = true then 1 else 0 from fun b => by cases b <;> simp,
      Finset.sum_boole]
  have hprob := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin T => uniformOfFintype Ω)
    (fun _ r => ((f r).toNat : ℝ)) (fun _ r _ => by cases f r <;> simp) hδ
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← le_abs_div_sub_iff hT] at hprob
  simpa only [Fintype.card_fin, mul_left_comm, mul_assoc] using
    card_filter_pi_le_of_toOuterMeasure_le _ hprob

/-- **Finite-sample two-sided Hoeffding union bound** ([Hoeffding1963], Section 2, Theorem 2,
eq. (2.6), p. 16): given a finite index type `X`, a nonempty finite sample space `Ω`, a predicate
`F : X → Ω → Bool`, and `1 ≤ T`, `δ ≥ 0` satisfying `2 * |X| * exp (-2 * T * δ ^ 2) < 1`, there
exist `T` deterministic samples `rs : Fin T → Ω` whose empirical averages approximate the true
means of `F x` within `< δ` simultaneously for every `x : X`. -/
theorem exists_samples_avg_close {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω]
    (F : X → Ω → Bool) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 ≤ δ)
    (hunion : 2 * (Fintype.card X : ℝ) * Real.exp (-2 * (T : ℝ) * δ ^ 2) < 1) :
    ∃ rs : Fin T → Ω, ∀ x : X,
      |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
        ((Finset.univ.filter fun r : Ω => F x r = true).card : ℝ) / (Fintype.card Ω : ℝ)| < δ := by
  classical
  let bad (x : X) := Finset.univ.filter fun rs : Fin T → Ω =>
    δ ≤ |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
      ((Finset.univ.filter fun r : Ω => F x r = true).card : ℝ) / (Fintype.card Ω : ℝ)|
  have hlt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin T → Ω)).card := by
    rw [← Nat.cast_lt (α := ℝ), Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hle : ((Finset.univ.biUnion bad).card : ℝ) ≤
        Fintype.card X * (2 * (Fintype.card Ω : ℝ) ^ T * Real.exp (-2 * (T : ℝ) * δ ^ 2)) :=
      ((Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum ..)).trans <| by
        simpa only [bad, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) fun x _ => card_abs_avg_sub_mean_ge_le (F x) hT hδ
    nlinarith [pow_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω)) : (0 : ℝ) < Fintype.card Ω) T]
  obtain ⟨rs, _, hrs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨rs, fun x => lt_of_not_ge fun hge => hrs (by simpa [bad] using ⟨x, hge⟩)⟩

end Average

end Cslib.Probability.PMF
