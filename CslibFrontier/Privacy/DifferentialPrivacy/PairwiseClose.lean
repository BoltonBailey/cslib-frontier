/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.Lebesgue.Multiplicity

/-!
# Pairwise closeness and guessing a secret

Let `S` be a type of secrets and `P : S → Measure Ω` the law of an observation given each secret.
The family is `(ε, δ)`-*pairwise close* when `P s A ≤ exp ε · P s' A + δ` for all secrets `s`,
`s'` and every measurable event `A` (`Cslib.Privacy.PairwiseClose`). This is the event inequality
of `(ε, δ)`-differential privacy [DworkRoth2014, Definition 2.4], which is stated there for
databases at `ℓ¹` distance one, adapted to measure-valued laws, so that it covers continuous
observations such as sampled traces, and to the total adjacency relation, in which every pair of
secrets is adjacent. For probability mass functions on a discrete space it is
`Cslib.Privacy.DifferentiallyPrivate` with the total adjacency relation
(`Cslib.Privacy.pairwiseClose_toMeasure_iff`).

The guessing theorem is original packaging of this inequality, not a cited result. Let the secret
space `S` be finite and let the secret have weights `π s` of total at most `1`, so a
subprobability (a prior is the case of total `1`), with no weight above `m`. Let a strategy turn
each observation into a set of at most `q` candidate secrets, measurably in the sense that each
event "`s` is a candidate" is measurable. Then `∑ s, π s · P s {s is a candidate}`, the
probability that the candidates contain the secret, is at most `m · q · exp ε + δ`
(`Cslib.Privacy.PairwiseClose.sum_mul_measure_mem_le`). For the uniform prior on a nonempty `S`
this is `q · exp ε / |S| + δ` (`Cslib.Privacy.PairwiseClose.sum_inv_card_mul_measure_mem_le`).
The proof compares every law with the law `P s₀` of one fixed secret: under `P s₀`, the events
"`s` is a candidate" have total probability at most `q`, since every observation has at most `q`
candidates (`MeasureTheory.sum_measure_le_mul_measure_of_card_le`).

Such a bound scales with the largest prior weight `m`. Mutual information also bounds guessing,
but leakage that reveals the whole secret with small probability has small mutual information and
still defeats any bound proportional to `m`. Pairwise closeness does not rule such leakage out; the
theorem charges it to the additive term `δ`. For example, a mechanism that reveals the secret with
probability `δ` and otherwise emits a common symbol is `(0, δ)`-pairwise close, and against a
uniform prior on `n` secrets one guess then succeeds with probability `δ + (1 - δ) / n`, within the
bound `1 / n + δ`. Whether a concrete leakage model is pairwise close depends on its own
hypotheses: for Gaussian trace noise these are stated in the next layer.

## Main definitions

* `Cslib.Privacy.PairwiseClose`: `(ε, δ)`-pairwise closeness of a family of measures.

## Main results

* `Cslib.Privacy.pairwiseClose_toMeasure_iff`: on a discrete space, pairwise closeness of
  probability mass functions is differential privacy with every pair adjacent.
* `Cslib.Privacy.PairwiseClose.sum_mul_measure_mem_le`: the guessing bound for weights of total
  at most `1`, none above `m`, on a finite secret space.
* `Cslib.Privacy.PairwiseClose.sum_inv_card_mul_measure_mem_le`: the guessing bound for a uniform
  secret.
* `Cslib.Privacy.PairwiseClose.mixture`, `Cslib.Privacy.PairwiseClose.mixture_prodMk`: mixtures of
  pairwise-close laws over a mixing law that does not depend on the secret are pairwise close,
  also when the mixing variable is revealed.

## References

* [DworkRoth2014]
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Cslib.Privacy

variable {S Ω : Type*} [MeasurableSpace Ω]

/-- A family of laws `P : S → Measure Ω` is `(ε, δ)`-pairwise close when, for all `s`, `s'` and
every measurable event `A`, `P s A ≤ exp ε · P s' A + δ`: the event inequality of differential
privacy [DworkRoth2014, Definition 2.4], adapted to measures and to the total adjacency relation,
in which every pair of secrets is adjacent. -/
@[expose] def PairwiseClose (P : S → Measure Ω) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ s s' (A : Set Ω), MeasurableSet A → P s A ≤ ENNReal.ofReal (Real.exp ε) * P s' A + δ

/-- On a discrete measurable space, laws given by probability mass functions are pairwise close
exactly when the mechanism is differentially private with every pair of inputs adjacent. -/
theorem pairwiseClose_toMeasure_iff {R : Type*} [MeasurableSpace R] [DiscreteMeasurableSpace R]
    {M : S → PMF R} {ε : ℝ} {δ : ℝ≥0∞} :
    PairwiseClose (fun s => (M s).toMeasure) ε δ ↔
      DifferentiallyPrivate (fun _ _ => True) M ε δ := by
  simp only [PairwiseClose, DifferentiallyPrivate, forall_const,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    MeasurableSet.of_discrete]

namespace PairwiseClose

variable {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}

/-- **Post-processing.** The images of pairwise-close laws under a measurable map are pairwise
close with the same parameters. -/
theorem map {Ω' : Type*} [MeasurableSpace Ω'] (h : PairwiseClose P ε δ) {f : Ω → Ω'}
    (hf : Measurable f) : PairwiseClose (fun s => (P s).map f) ε δ := fun s s' A hA => by
  simpa only [Measure.map_apply hf hA] using h s s' _ (hf hA)

/-- **Guessing a secret after pairwise-close leakage.** Let the secret have prior masses `π s`, of
total at most `1` and each at most `m`, and let the observation given `s` have law `P s`, the
family being `(ε, δ)`-pairwise close. A strategy that turns each observation `o` into at most `q`
candidates `g o` (each event "`s` is a candidate" measurable) contains the secret with probability
at most `m · q · exp ε + δ`. -/
theorem sum_mul_measure_mem_le [Fintype S] [∀ s, IsProbabilityMeasure (P s)]
    (h : PairwiseClose P ε δ) {π : S → ℝ≥0∞} (hπ1 : ∑ s, π s ≤ 1) {m : ℝ≥0∞}
    (hπ : ∀ s, π s ≤ m) {g : Ω → Finset S}
    (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, π s * P s {o | s ∈ g o} ≤ m * q * ENNReal.ofReal (Real.exp ε) + δ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · simp
  set c := ENNReal.ofReal (Real.exp ε)
  calc ∑ s, π s * P s {o | s ∈ g o}
      ≤ ∑ s, (m * (c * P s₀ {o | s ∈ g o}) + π s * δ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        calc π s * P s {o | s ∈ g o} ≤ π s * (c * P s₀ {o | s ∈ g o} + δ) :=
              mul_le_mul_right (h s s₀ _ (hg s)) _
          _ = π s * (c * P s₀ {o | s ∈ g o}) + π s * δ := mul_add _ _ _
          _ ≤ m * (c * P s₀ {o | s ∈ g o}) + π s * δ := by gcongr; exact hπ s
    _ = m * c * ∑ s, P s₀ {o | s ∈ g o} + (∑ s, π s) * δ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ m * c * ∑ s, P s₀ {o | s ∈ g o} + δ := by
        gcongr
        exact (mul_le_mul_left hπ1 δ).trans_eq (one_mul δ)
    _ ≤ m * c * q + δ := by
        classical
        gcongr
        simpa using sum_measure_le_mul_measure_of_card_le (P s₀) (fun s _ => hg s)
          (fun _ _ => Set.subset_univ _) (q := q) fun o _ => by simpa using hq o
    _ = m * q * c + δ := by rw [mul_right_comm]

/-- **Guessing a uniform secret after pairwise-close leakage.** If the laws of the observation are
`(ε, δ)`-pairwise close and the secret is uniform on a finite type `S`, a strategy with at most
`q` measurable candidates per observation contains the secret with probability at most
`q · exp ε / |S| + δ`. -/
theorem sum_inv_card_mul_measure_mem_le [Fintype S] [Nonempty S]
    [∀ s, IsProbabilityMeasure (P s)] (h : PairwiseClose P ε δ) {g : Ω → Finset S}
    (hg : ∀ s, MeasurableSet {o | s ∈ g o}) {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, (Fintype.card S : ℝ≥0∞)⁻¹ * P s {o | s ∈ g o} ≤
      q * ENNReal.ofReal (Real.exp ε) / Fintype.card S + δ := by
  have h1 : ∑ _s : S, (Fintype.card S : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)).le
  have := h.sum_mul_measure_mem_le h1 (fun _ => le_rfl) hg hq
  rwa [ENNReal.div_eq_inv_mul, ← mul_assoc]

variable {C : Type*} [MeasurableSpace C] {ν : Measure C}

/-- **Mixtures.** If the laws `K s c` are `(ε, δ)`-pairwise close across secrets for `ν`-almost
every `c`, their mixtures `ν.bind (K s)` over a measure `ν` of total mass at most `1` that does
not depend on the secret are `(ε, δ)`-pairwise close. The observer sees only the mixture, not
`c`; `Cslib.Privacy.PairwiseClose.mixture_prodMk` also reveals `c`. -/
theorem mixture (hν : ν Set.univ ≤ 1) {K : S → C → Measure Ω} (hK : ∀ s, AEMeasurable (K s) ν)
    (h : ∀ᵐ c ∂ν, PairwiseClose (fun s => K s c) ε δ) :
    PairwiseClose (fun s => ν.bind (K s)) ε δ := fun s s' A hA => by
  rw [Measure.bind_apply hA (hK s), Measure.bind_apply hA (hK s')]
  calc ∫⁻ c, K s c A ∂ν ≤ ∫⁻ c, ENNReal.ofReal (Real.exp ε) * K s' c A + δ ∂ν :=
        lintegral_mono_ae (h.mono fun c hc => hc s s' A hA)
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ c, K s' c A ∂ν + δ * ν Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ c, K s' c A ∂ν + δ := by
        gcongr
        exact (mul_le_mul_right hν δ).trans_eq (mul_one δ)

/-- **Mixtures with the mixing variable revealed.** If the laws `K s c` are `(ε, δ)`-pairwise
close across secrets for `ν`-almost every `c`, the joint laws of `(c, o)`, with `c ~ ν` not
depending on the secret and `o ~ K s c`, are `(ε, δ)`-pairwise close: a distinguisher may
branch on `c`. Post-processing by `Prod.snd` recovers `Cslib.Privacy.PairwiseClose.mixture`. -/
theorem mixture_prodMk (hν : ν Set.univ ≤ 1) {K : S → C → Measure Ω}
    (hK : ∀ s, AEMeasurable (fun c => (K s c).map (Prod.mk c)) ν)
    (h : ∀ᵐ c ∂ν, PairwiseClose (fun s => K s c) ε δ) :
    PairwiseClose (fun s => ν.bind fun c => (K s c).map (Prod.mk c)) ε δ :=
  mixture hν hK (h.mono fun _ hc => hc.map measurable_prodMk_left)

end PairwiseClose

end Cslib.Privacy
