/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Markov's inequality for discrete distributions

For a discrete distribution `p` and an extended nonnegative score `f`, the probability that `f` is
at least `t`, scaled by `t`, is at most the expectation `∑' i, p i * f i`. The statement needs no
measurable structure. Mathlib's `MeasureTheory.mul_meas_ge_le_lintegral` is the measure-theoretic
form, and `Fintype.mul_dens_filter_le_expect` the uniform finite form.

## Main results

* `Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum`: `t · Pr[t ≤ f] ≤ E[f]`.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_tsum_div`: `Pr[t ≤ f] ≤ E[f] / t` for a real
  score with values in `[0, 1]`.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_tsum_div_of_summable`: `Pr[t ≤ f] ≤ E[f] / t`
  for any nonnegative summable real score `f`.
* `Cslib.Probability.PMF.sum_toReal_mul_le_toOuterMeasure_mul`: finite expectation bound
  `E[f] ≤ Pr[S] · B` for a real score nonpositive outside `S` and bounded above by `B` on `S`.
* `Cslib.Probability.PMF.markov_truncation_toReal`,
  `Cslib.Probability.PMF.markov_truncation_nat_toReal`,
  `Cslib.Probability.PMF.markov_truncation_half_loss`: expected-runtime to worst-case Markov
  truncation bounds (`Pr[S] - T / M ≤ Pr[S ∩ {time ≤ M}]` and half-loss `ε / 2`).
* `Cslib.Probability.PMF.toOuterMeasure_bind_le_tsum_nat`: one-step integer Markov bound when
  `f = 0` absorbs away from `bad`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {ι : Type*}

/-- **Markov's inequality** for a probability mass function and an extended nonnegative score:
`t · Pr[t ≤ f] ≤ E[f]`. -/
theorem mul_toOuterMeasure_le_tsum (p : PMF ι) (f : ι → ℝ≥0∞) (t : ℝ≥0∞) :
    t * p.toOuterMeasure {i | t ≤ f i} ≤ ∑' i, p i * f i := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ {i | t ≤ f i}
  · rw [Set.indicator_of_mem hi, mul_comm]
    exact mul_le_mul_of_nonneg_left hi zero_le
  · simp [Set.indicator_of_notMem hi]

/-- **Markov's inequality** for a discrete distribution and any nonnegative summable real score:
`Pr[t ≤ f] ≤ E[f] / t`. -/
theorem toOuterMeasure_toReal_le_tsum_div_of_summable (p : PMF ι) {f : ι → ℝ}
    (hf₀ : ∀ i ∈ p.support, 0 ≤ f i) (hf_sum : Summable fun i => (p i).toReal * f i)
    {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {i | t ≤ f i}).toReal ≤ (∑' i, (p i).toReal * f i) / t := by
  have hmarkov := mul_toOuterMeasure_le_tsum p (fun i => ENNReal.ofReal (f i)) (ENNReal.ofReal t)
  have hset : {i | ENNReal.ofReal t ≤ ENNReal.ofReal (f i)} = {i | t ≤ f i} := by
    ext i
    by_cases hf : 0 ≤ f i
    · simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff hf]
    · have hlt : f i < t := lt_of_lt_of_le (lt_of_not_ge hf) ht.le
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_of_nonpos (le_of_not_ge hf),
        nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, not_le.mpr ht, not_le.mpr hlt]
  have hpt : (fun i => p i * ENNReal.ofReal (f i)) =
      fun i => ENNReal.ofReal ((p i).toReal * f i) := funext fun i => by
    by_cases hsup : i ∈ p.support
    · conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top i)]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    · simp only [(p.apply_eq_zero_iff i).mpr hsup, ENNReal.toReal_zero, zero_mul,
        ENNReal.ofReal_zero]
  have hnonneg : ∀ i, 0 ≤ (p i).toReal * f i := fun i => by
    by_cases hsup : i ∈ p.support
    · exact mul_nonneg ENNReal.toReal_nonneg (hf₀ i hsup)
    · simp only [(p.apply_eq_zero_iff i).mpr hsup, ENNReal.toReal_zero, zero_mul, le_refl]
  have htsum_eq : (∑' i, p i * ENNReal.ofReal (f i)) =
      ENNReal.ofReal (∑' i, (p i).toReal * f i) := by
    rw [hpt, ENNReal.ofReal_tsum_of_nonneg hnonneg hf_sum]
  have hne : (∑' i, p i * ENNReal.ofReal (f i)) ≠ ∞ := htsum_eq ▸ ENNReal.ofReal_ne_top
  rw [hset] at hmarkov
  ennreal_to_real at hmarkov
  rw [le_div_iff₀ ht, mul_comm]
  refine hmarkov.trans_eq (tsum_congr fun i => ?_)
  by_cases hsup : i ∈ p.support
  · rw [ENNReal.toReal_ofReal (hf₀ i hsup)]
  · rw [(p.apply_eq_zero_iff i).mpr hsup, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- **Markov's inequality** for a real score with values in `[0, 1]`:
`Pr[t ≤ f] ≤ E[f] / t`. -/
theorem toOuterMeasure_toReal_le_tsum_div (p : PMF ι) {f : ι → ℝ} (hf₀ : ∀ i, 0 ≤ f i)
    (hf₁ : ∀ i, f i ≤ 1) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {i | t ≤ f i}).toReal ≤ (∑' i, (p i).toReal * f i) / t :=
  toOuterMeasure_toReal_le_tsum_div_of_summable p (fun i _ => hf₀ i)
    ((summable_toReal p).of_nonneg_of_le
      (fun i => mul_nonneg ENNReal.toReal_nonneg (hf₀ i))
      (fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf₁ i))) ht

/-- If a real score is nonpositive outside `S` on `p.support` and bounded above by `B` on
`p.support ∩ S`, then its finite expectation under `p` is at most
`(p.toOuterMeasure S).toReal * B`. -/
theorem sum_toReal_mul_le_toOuterMeasure_mul [Fintype ι] (p : PMF ι) (f : ι → ℝ) (S : Set ι)
    {B : ℝ} (hoff : ∀ a ∈ p.support, a ∉ S → f a ≤ 0) (hon : ∀ a ∈ p.support, a ∈ S → f a ≤ B) :
    ∑ a, (p a).toReal * f a ≤ (p.toOuterMeasure S).toReal * B := by
  classical
  refine (sum_toReal_mul_mono_support p (g := fun a => if a ∈ S then B else 0)
    fun a ha => ?_).trans_eq ?_
  · by_cases hS : a ∈ S
    · simpa only [hS, ↓reduceIte] using hon a ha hS
    · simpa only [hS, ↓reduceIte] using hoff a ha hS
  · rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp

/-- **One-step integer Markov bound**: if an integer potential `f : ι → ℕ` vanishes on supported
states only where the next step `step` never lands in `bad`, then the probability of `bad` after
`p.bind step` is at most the expected value of `f` under `p`. -/
theorem toOuterMeasure_bind_le_tsum_nat {β : Type*} (p : PMF ι) (step : ι → PMF β)
    (bad : Set β) (f : ι → ℕ)
    (hzero : ∀ a ∈ p.support, f a = 0 → ∀ b ∈ (step a).support, b ∉ bad) :
    (p.bind step).toOuterMeasure bad ≤ ∑' a, p a * (f a : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_mul_mono_support p fun a ha => ?_
  rcases Nat.eq_zero_or_pos (f a) with h0 | hpos
  · simp [h0, (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 (hzero a ha h0))]
  · exact (toOuterMeasure_le_one _ _).trans (Nat.one_le_cast.2 hpos)

/-- **Expected-time to worst-case Markov truncation** (real-valued runtime): an event `S` under
`p : PMF ι` with nonnegative summable runtime `E[time] ≤ T` succeeds within worst-case cap `M > 0`
with probability at least `Pr[S] - T / M`. -/
theorem markov_truncation_toReal (p : PMF ι) (S : Set ι) {time : ι → ℝ}
    (ht₀ : ∀ i ∈ p.support, 0 ≤ time i) (ht_sum : Summable fun i => (p i).toReal * time i)
    {T M : ℝ} (hT : ∑' i, (p i).toReal * time i ≤ T) (hM : 0 < M) :
    (p.toOuterMeasure S).toReal - T / M ≤
      (p.toOuterMeasure (S ∩ {i | time i ≤ M})).toReal := by
  have hcov : S ⊆ (S ∩ {i | time i ≤ M}) ∪ {i | M ≤ time i} := fun i hi =>
    if hle : time i ≤ M then Or.inl ⟨hi, hle⟩ else Or.inr (le_of_not_ge hle)
  have hreal : (p.toOuterMeasure S).toReal ≤
      (p.toOuterMeasure (S ∩ {i | time i ≤ M})).toReal +
        (p.toOuterMeasure {i | M ≤ time i}).toReal :=
    ENNReal.toReal_le_add
      ((MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_union_le _ _))
      (toOuterMeasure_ne_top p _) (toOuterMeasure_ne_top p _)
  have hm := (toOuterMeasure_toReal_le_tsum_div_of_summable p ht₀ ht_sum hM).trans
    (div_le_div_of_nonneg_right hT hM.le)
  linarith

/-- **Expected-runs to worst-case Markov truncation** (`ℕ`-valued run count): for `1 ≤ maxRuns`
and `E[runs] ≤ T`, truncating at `maxRuns` succeeds with probability at least
`Pr[S] - T / maxRuns`. -/
theorem markov_truncation_nat_toReal (p : PMF ι) (S : Set ι) {runs : ι → ℕ}
    (hr_sum : Summable fun i => (p i).toReal * (runs i : ℝ))
    {T : ℝ} (hT : ∑' i, (p i).toReal * (runs i : ℝ) ≤ T) {maxRuns : ℕ} (hM : 1 ≤ maxRuns) :
    (p.toOuterMeasure S).toReal - T / maxRuns ≤
      (p.toOuterMeasure (S ∩ {i | runs i ≤ maxRuns})).toReal := by
  have hset : S ∩ {i | (runs i : ℝ) ≤ (maxRuns : ℝ)} = S ∩ {i | runs i ≤ maxRuns} :=
    Set.ext fun i => by simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le]
  rw [← hset]
  exact markov_truncation_toReal p S (fun _ _ => Nat.cast_nonneg _) hr_sum hT
    (Nat.cast_pos.mpr hM)

/-- **Half-loss Markov truncation corollary**: choosing `maxRuns ≥ 2 * T / ε` (with `0 < ε`) yields
worst-case truncated success probability at least `ε / 2`. -/
theorem markov_truncation_half_loss (p : PMF ι) (S : Set ι) {runs : ι → ℕ}
    (hr_sum : Summable fun i => (p i).toReal * (runs i : ℝ))
    {T ε : ℝ} (hε0 : 0 < ε) (hS : ε ≤ (p.toOuterMeasure S).toReal)
    (hT : ∑' i, (p i).toReal * (runs i : ℝ) ≤ T)
    {maxRuns : ℕ} (hcap : 2 * T / ε ≤ maxRuns) :
    ε / 2 ≤ (p.toOuterMeasure (S ∩ {i | runs i ≤ maxRuns})).toReal := by
  rcases Nat.eq_zero_or_pos maxRuns with rfl | hM
  · have hT0 : T ≤ 0 := by
      have hmul : 2 * T ≤ 0 * ε := by simpa only [Nat.cast_zero] using (div_le_iff₀ hε0).mp hcap
      linarith
    have hnn : ∀ i, 0 ≤ (p i).toReal * (runs i : ℝ) := fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hsum0 : ∑' i, (p i).toReal * (runs i : ℝ) = 0 :=
      le_antisymm (hT.trans hT0) (tsum_nonneg hnn)
    have hzero : ∀ i ∈ p.support, runs i = 0 := fun i hi => by
      have hterm : (p i).toReal * (runs i : ℝ) = 0 :=
        le_antisymm (hsum0 ▸ hr_sum.le_tsum i fun j _ => hnn j) (hnn i)
      have hp0 : (p i).toReal ≠ 0 :=
        (ENNReal.toReal_pos ((p.mem_support_iff i).mp hi) (p.apply_ne_top i)).ne'
      exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hp0)
    have hEq : p.toOuterMeasure (S ∩ {i | runs i ≤ 0}) = p.toOuterMeasure S := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun i => ?_
      by_cases hi : i ∈ p.support
      · by_cases hSi : i ∈ S
        · have hmem : i ∈ S ∩ {i | runs i ≤ 0} := ⟨hSi, by simp [hzero i hi]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hSi]
        · have hnot : i ∉ S ∩ {i | runs i ≤ 0} := fun h => hSi h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hSi]
      · simp only [Set.indicator, (p.apply_eq_zero_iff i).mpr hi, ite_self]
    rw [hEq]
    linarith
  · have htrunc := markov_truncation_nat_toReal p S hr_sum hT hM
    have hmul : 2 * T ≤ (maxRuns : ℝ) * ε := (div_le_iff₀ hε0).mp hcap
    have hdiv : T / maxRuns ≤ ε / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr (by linarith)
    linarith

end Cslib.Probability.PMF
