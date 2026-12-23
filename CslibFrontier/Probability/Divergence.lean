/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Pinsker
import CslibFrontier.Probability.Product
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Kullback–Leibler divergence of finite distributions

The library has one divergence notion, Mathlib's `InformationTheory.klDiv`, and one entropy
notion, `Cslib.Probability.PMF.entropy`. This file bridges them. For PMFs on a finite type with
a discrete measurable structure, `klDiv p.toMeasure q.toMeasure` is finite exactly when the
support of `p` is contained in that of `q`, and is then the finite sum
`∑ a, p a * log (p a / q a)` in nats. Consequences:

* Gibbs' inequality: the sum is nonnegative and vanishes only at `p = q`. Equivalently, the
  entropy of `p` is at most its cross-entropy `∑ a, p a * surprisal q a`.
* Entropy is the logarithm of the alphabet size minus the divergence from uniform.
* Mutual information, `H(X) + H(Y) - H(X, Y)`, is the divergence of the joint law from the
  product of its marginals. Entropy is subadditive and conditioning cannot increase it; by the
  equality case of Gibbs' inequality, subadditivity is an equality exactly for independent
  pairs.
* Pinsker's inequality `2 δ(p, q)² ≤ D(p ‖ q)` for the statistical distance `δ`, from the form
  for arbitrary probability measures and events in `Probability/Pinsker`. Statistical distance
  is half of Mathlib's total variation distance `tvDist`.

Divergences are in nats and entropies in bits, so the bridges divide by `log 2`.

## Main results

* `Cslib.Probability.PMF.toReal_klDiv_toMeasure`: the finite-sum formula.
* `Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff`: finiteness is support inclusion.
* `Cslib.Probability.PMF.klDiv_toMeasure_eq_efDiv`: identification with `efDiv klFun ⊤`.
* `Cslib.Probability.PMF.klDiv_toMeasure_bind_le`,
  `Cslib.Probability.PMF.klDiv_toMeasure_map_le`: data processing under Markov kernels and
  deterministic maps.
* `Cslib.Probability.PMF.sum_mul_log_div_nonneg`, `.sum_mul_log_div_eq_zero_iff`: Gibbs.
* `Cslib.Probability.PMF.entropy_le_sum_mul_surprisal`: entropy is at most cross-entropy.
* `Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset`: entropy is at most the
  logarithm of the support size.
* `Cslib.Probability.PMF.entropy_map_le_logb_card_image`,
  `Cslib.Probability.PMF.exists_entropy_map_eq_logb_card_image`: a statistic has entropy at most
  the logarithm of the number of values it takes, and some distribution reaches it.
* `Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv`: entropy and divergence from uniform.
* `Cslib.Probability.PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy`: mutual information.
* `Cslib.Probability.PMF.entropy_le_entropy_map_fst_add_entropy_map_snd`: subadditivity, with
  equality exactly for independent pairs
  (`Cslib.Probability.PMF.entropy_eq_entropy_map_fst_add_entropy_map_snd_iff`).
* `Cslib.Probability.PMF.conditionalEntropy_le_entropy_map_snd`: conditioning reduces entropy.
* `Cslib.Probability.PMF.ofReal_two_mul_dist_sq_le_klDiv`,
  `Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two`: Pinsker's inequality.
* `Cslib.Probability.PMF.kl_change_of_measure_lower`: KL change-of-measure lower bound on an
  event holding mass at least `c > 0` under `Q`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006],
  Theorems 2.6.3 (Gibbs), 2.6.4 (uniform maximizes entropy), 2.6.5 (conditioning reduces
  entropy), 2.6.6 (independence bound on entropy, here for two variables), Section 2.3 and
  Theorem 2.4.1 (mutual information) and Lemma 11.6.1 (Pinsker).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory

variable {α β : Type*}

namespace PMF

/-! ### The finite-sum formula -/

section Bridge

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A PMF measure on a countable type is absolutely continuous with respect to another exactly
when its support is contained in the other's support. -/
theorem toMeasure_absolutelyContinuous_iff [Countable α] {p q : PMF α} :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun h a ha => by_contra fun hq => ha ?_, fun h s hs => ?_⟩
  · simpa [PMF.toMeasure_apply_singleton] using
      h (s := {a}) (by simpa [PMF.toMeasure_apply_singleton] using (PMF.apply_eq_zero_iff q a).2 hq)
  · rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable s).measurableSet] at hs ⊢
    exact hs.mono_left h

private theorem rnDeriv_toMeasure_ae [Countable α] {p q : PMF α} (h : p.support ⊆ q.support) :
    p.toMeasure.rnDeriv q.toMeasure =ᵐ[q.toMeasure] fun a => p a / q a :=
  (Measure.ext_of_singleton fun a => by
    simp only [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact (eq_or_ne (q a) 0).elim (fun hq => by simp [by_contra fun hp => h hp hq, hq])
      fun hq => (ENNReal.div_mul_cancel hq (q.apply_ne_top a)).symm :
    p.toMeasure = q.toMeasure.withDensity (fun a => p a / q a)) ▸
  Measure.rnDeriv_withDensity q.toMeasure (measurable_of_countable _)

/-- The finite-sum formula for the Kullback–Leibler divergence of finite distributions, in
nats. Null outcomes of `p` contribute zero. -/
theorem toReal_klDiv_toMeasure [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hac := toMeasure_absolutelyContinuous_iff.2 h
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (Filter.Eventually.mono (hac.ae_le (rnDeriv_toMeasure_ae h))
      fun _ ha => by rw [llr, ha]), PMF.integral_eq_sum]
  simp [ENNReal.toReal_div]

/-- The divergence of finite distributions is finite exactly when the support of the first is
contained in the support of the second. -/
theorem klDiv_toMeasure_ne_top_iff [Finite α] {p q : PMF α} :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ↔ p.support ⊆ q.support :=
  ⟨fun h => toMeasure_absolutelyContinuous_iff.mp (klDiv_ne_top_iff.mp h).1,
    fun h => klDiv_ne_top (toMeasure_absolutelyContinuous_iff.mpr h) Integrable.of_finite⟩

/-- The divergence of finite distributions with nested supports, as an extended real. -/
theorem klDiv_toMeasure_eq_ofReal [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) := by
  rw [← toReal_klDiv_toMeasure h, ENNReal.ofReal_toReal (klDiv_toMeasure_ne_top_iff.mpr h)]

/-- Identification of Kullback–Leibler divergence on finite discrete distributions with the
Csiszár `f`-divergence for `InformationTheory.klFun` and recession slope `⊤`. -/
theorem klDiv_toMeasure_eq_efDiv [Finite α] (p q : PMF α) :
    klDiv p.toMeasure q.toMeasure = efDiv InformationTheory.klFun ⊤ p q := by
  by_cases h : p.support ⊆ q.support
  · rw [klDiv_eq_lintegral_klFun_of_ac (toMeasure_absolutelyContinuous_iff.2 h),
      lintegral_congr_ae ((rnDeriv_toMeasure_ae h).mono fun _ ha => by rw [ha, ENNReal.toReal_div]),
      lintegral_countable', efDiv_eq_tsum]
    refine tsum_congr fun a => (eq_or_ne (q a) 0).elim (fun hq => ?_) fun hq => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm,
        efDivTerm_of_ne_zero _ _ hq]
    simp [PMF.toMeasure_apply_singleton, hq, by_contra fun hp => h hp hq]
  · obtain ⟨a, hap, haq⟩ := Set.not_subset.1 h
    rw [klDiv_of_not_ac (mt toMeasure_absolutelyContinuous_iff.1 h), eq_comm, efDiv_eq_tsum]
    exact top_unique <| by
      simpa [(PMF.apply_eq_zero_iff q a).2 haq, ENNReal.top_mul hap] using
        le_tsum (f := fun x => efDivTerm InformationTheory.klFun ⊤ (p x) (q x)) a

/-- **Data processing** for Kullback–Leibler divergence under a Markov kernel on a countable
domain `α`, derived from Mathlib's `InformationTheory.klDiv_comp_right_le`. -/
theorem klDiv_toMeasure_bind_le [Countable α] [MeasurableSpace β]
    (p q : PMF α) (K : α → PMF β) :
    klDiv (p.bind K).toMeasure (q.bind K).toMeasure ≤ klDiv p.toMeasure q.toMeasure := by
  let κ : Kernel α β := ⟨fun a => (K a).toMeasure, measurable_of_countable _⟩
  have : IsMarkovKernel κ := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (K a).toMeasure)⟩
  have hbind (r : PMF α) : κ ∘ₘ r.toMeasure = (r.bind K).toMeasure := by
    ext s hs
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs,
      _root_.PMF.toMeasure_bind_apply r K s hs]
    simp [κ, _root_.PMF.toMeasure_apply_singleton r _ (measurableSet_singleton _)]
  exact hbind p ▸ hbind q ▸ klDiv_comp_right_le p.toMeasure q.toMeasure κ

/-- **Data processing**: a deterministic map cannot increase the divergence of distributions on
a countable type. -/
theorem klDiv_toMeasure_map_le [Countable α] [MeasurableSpace β] (p q : PMF α) (f : α → β) :
    klDiv (p.map f).toMeasure (q.map f).toMeasure ≤ klDiv p.toMeasure q.toMeasure := by
  simpa only [_root_.PMF.toMeasure_map f _ (measurable_of_countable f)] using
    klDiv_map_le p.toMeasure q.toMeasure (measurable_of_countable f)

end Bridge

/-! ### Gibbs' inequality -/

section Gibbs

variable [Fintype α]

/-- **Gibbs' inequality**: the divergence sum of finite distributions is nonnegative. -/
theorem sum_mul_log_div_nonneg {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  let : MeasurableSpace α := ⊤
  exact toReal_klDiv_toMeasure h ▸ ENNReal.toReal_nonneg

/-- The equality case of Gibbs' inequality: the divergence sum vanishes only for equal
distributions. -/
theorem sum_mul_log_div_eq_zero_iff {p q : PMF α} (h : p.support ⊆ q.support) :
    ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) = 0 ↔ p = q := by
  let : MeasurableSpace α := ⊤
  rw [← toReal_klDiv_toMeasure h, ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_toMeasure_ne_top_iff.2 h), klDiv_eq_zero_iff, PMF.toMeasure_injective.eq_iff]

/-- In bits, the divergence sum is the cross-entropy minus the entropy. -/
private theorem sum_mul_log_div_div_log_two {p q : PMF α} (h : p.support ⊆ q.support) :
    (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 =
      (∑ a, (p a).toReal * surprisal q a) - entropy p := by
  rw [entropy_eq_sum_surprisal, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ =>
    (eq_or_ne (p a) 0).elim (fun hp => by simp [hp]) fun hp => ?_
  rw [surprisal, surprisal, Real.logb, Real.logb, Real.log_div
    (ENNReal.toReal_ne_zero.2 ⟨hp, p.apply_ne_top a⟩)
    (ENNReal.toReal_ne_zero.2 ⟨h hp, q.apply_ne_top a⟩)]
  ring

/-- **Gibbs' inequality** in entropy form: the entropy of `p` is at most its cross-entropy
relative to any `q` whose support contains that of `p`. -/
theorem entropy_le_sum_mul_surprisal {p q : PMF α} (h : p.support ⊆ q.support) :
    entropy p ≤ ∑ a, (p a).toReal * surprisal q a :=
  sub_nonneg.1 <| sum_mul_log_div_div_log_two h ▸
    div_nonneg (sum_mul_log_div_nonneg h) (by positivity)

private theorem sum_surprisal_uniformOfFinset (p : PMF α) {s : Finset α}
    (hs : s.Nonempty) (h : p.support ⊆ s) :
    ∑ a, (p a).toReal * surprisal (uniformOfFinset s hs) a = Real.logb 2 s.card := by
  rw [← one_mul (Real.logb 2 s.card), ← sum_toReal p, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => (eq_or_ne (p a) 0).elim (fun ha => by simp [ha])
    fun ha => by simp [surprisal, Finset.mem_coe.1 (h ha), Real.logb_inv]

omit [Fintype α] in
/-- The uniform distribution on a nonempty finite set has the logarithm of its size as
entropy. -/
theorem entropy_uniformOfFinset [Finite α] (s : Finset α) (hs : s.Nonempty) :
    entropy (uniformOfFinset s hs) = Real.logb 2 s.card := by
  let := Fintype.ofFinite α
  rw [entropy_eq_sum_surprisal]
  exact sum_surprisal_uniformOfFinset _ hs fun a ha => (mem_support_uniformOfFinset_iff hs a).1 ha

omit [Fintype α] in
/-- A distribution supported on a finite set `s` has entropy at most `log₂ |s|`. This is Gibbs'
inequality against the uniform distribution on `s`. -/
theorem entropy_le_logb_card_of_support_subset [Finite α] (p : PMF α) {s : Finset α}
    (h : p.support ⊆ s) : entropy p ≤ Real.logb 2 s.card := by
  let := Fintype.ofFinite α
  have hs : s.Nonempty := ⟨_, h p.support_nonempty.choose_spec⟩
  exact (entropy_le_sum_mul_surprisal fun b hb =>
    (mem_support_uniformOfFinset_iff hs b).2 (h hb)).trans_eq
    (sum_surprisal_uniformOfFinset p hs h)

/-- A statistic `f` has entropy at most `log₂` of the number of values it takes. -/
theorem entropy_map_le_logb_card_image [DecidableEq β] [Finite β] (p : PMF α) (f : α → β) :
    entropy (p.map f) ≤ Real.logb 2 (Finset.univ.image f).card :=
  entropy_le_logb_card_of_support_subset _ fun b hb => by
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact Finset.mem_image_of_mem f (Finset.mem_univ a)

/-- The bound of `entropy_map_le_logb_card_image` is reached: one sample of each value of `f`,
drawn uniformly, makes `f` uniform. -/
theorem exists_entropy_map_eq_logb_card_image [Nonempty α] [DecidableEq β] [Finite β]
    (f : α → β) : ∃ p : PMF α, entropy (p.map f) = Real.logb 2 (Finset.univ.image f).card := by
  have hs : (Finset.univ.image f).Nonempty := Finset.univ_nonempty.image f
  classical
  let g : β → α := fun b => if h : ∃ a, f a = b then h.choose else Classical.arbitrary α
  refine ⟨(uniformOfFinset _ hs).map g, ?_⟩
  rw [PMF.map_comp, map_congr_on_support _ (f ∘ g) id fun b hb => ?_, PMF.map_id,
    entropy_uniformOfFinset]
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ((mem_support_uniformOfFinset_iff hs b).1 hb)
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  simp only [Function.comp_apply, g, h, ↓reduceDIte, id]
  exact h.choose_spec

/-- Entropy is the logarithm of the alphabet size minus the divergence from the uniform
distribution, converted to bits. -/
theorem entropy_eq_logb_card_sub_klDiv [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    entropy p = Real.logb 2 (Fintype.card α) -
      (klDiv p.toMeasure (PMF.uniformOfFintype α).toMeasure).toReal / Real.log 2 := by
  rw [toReal_klDiv_toMeasure fun _ _ => by simp [PMF.mem_support_iff],
    sum_mul_log_div_div_log_two fun _ _ => by simp [PMF.mem_support_iff]]
  simp only [surprisal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.logb_inv, neg_neg, ← Finset.sum_mul, sum_toReal, one_mul, sub_sub_cancel]

end Gibbs

/-! ### Mutual information and subadditivity -/

section MutualInformation

/-- A joint law is supported where the product of its marginals is. -/
theorem support_subset_bind_map_prodMk (joint : PMF (α × β)) :
    joint.support ⊆
      ((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)).support :=
  fun pair hpair => (PMF.mem_support_iff ..).2 <| bind_map_prodMk_apply .. ▸ mul_ne_zero
    ((PMF.mem_support_map_iff ..).2 ⟨pair, hpair, rfl⟩)
    ((PMF.mem_support_map_iff ..).2 ⟨pair, hpair, rfl⟩)

/-- **Mutual information** `I(X; Y) = H(X) + H(Y) - H(X, Y)`, in bits, is the divergence of
the joint law from the product of its marginals. -/
theorem entropy_map_fst_add_entropy_map_snd_sub_entropy [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (joint : PMF (α × β)) :
    entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint =
      (klDiv joint.toMeasure
        ((joint.map Prod.fst).toMeasure.prod (joint.map Prod.snd).toMeasure)).toReal /
          Real.log 2 := by
  rcases And.intro (nonempty_fintype α) (nonempty_fintype β) with ⟨⟨_⟩, ⟨_⟩⟩
  rw [← toMeasure_bind_pair, toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint),
    sum_mul_log_div_div_log_two (support_subset_bind_map_prodMk joint),
    entropy_map_eq_sum, entropy_map_eq_sum, ← Finset.sum_add_distrib]
  refine congrArg (· - entropy joint) (Finset.sum_congr rfl fun pair _ =>
    (eq_or_ne (joint pair) 0).elim (fun hp => by simp [hp]) fun hp => ?_)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (bind_map_prodMk_apply .. ▸
    (PMF.mem_support_iff ..).1 (support_subset_bind_map_prodMk joint hp))
  simp only [surprisal, bind_map_prodMk_apply, ENNReal.toReal_mul, Real.logb_mul
    (ENNReal.toReal_ne_zero.2 ⟨h1, PMF.apply_ne_top _ _⟩)
    (ENNReal.toReal_ne_zero.2 ⟨h2, PMF.apply_ne_top _ _⟩)]
  ring

variable [Finite α] [Finite β]

/-- **Conditioning reduces entropy**: the entropy of the second component given the first is
at most its unconditional entropy. -/
theorem conditionalEntropy_le_entropy_map_snd (joint : PMF (α × β)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) := by
  simpa only [show joint.map (fun pair => ((), pair.2)) = (joint.map Prod.snd).map ((), ·) from
      (PMF.map_comp ..).symm, conditionalEntropy_map_const] using
    conditionalEntropy_map_fst_ge joint fun _ => ()

/-- **Subadditivity of entropy**: the joint entropy is at most the sum of the marginal
entropies ([CoverThomas2006], Theorem 2.6.6 for two variables). -/
theorem entropy_le_entropy_map_fst_add_entropy_map_snd (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) :=
  sub_le_iff_le_add'.1 (conditionalEntropy_le_entropy_map_snd joint)

/-- Subadditivity of entropy is an equality exactly for independent pairs, whose joint law is
the product of its marginals. -/
theorem entropy_eq_entropy_map_fst_add_entropy_map_snd_iff (joint : PMF (α × β)) :
    entropy joint = entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) ↔
      joint = (joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [eq_comm, ← sub_eq_zero, entropy_map_fst_add_entropy_map_snd_sub_entropy,
    ← toMeasure_bind_pair, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_toMeasure_ne_top_iff.2 (support_subset_bind_map_prodMk joint)),
    klDiv_eq_zero_iff, PMF.toMeasure_injective.eq_iff]

end MutualInformation

/-! ### Pinsker's inequality -/

section Pinsker

variable [Fintype α]

/-- **Pinsker's inequality** for finite distributions: twice the squared statistical distance
is at most the Kullback–Leibler divergence, in nats. -/
theorem ofReal_two_mul_dist_sq_le_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) : ENNReal.ofReal (2 * dist p q ^ 2) ≤ klDiv p.toMeasure q.toMeasure := by
  rw [dist_eq_tvDist_toMeasure_div_two, show 2 * (tvDist p.toMeasure q.toMeasure / 2) ^ 2 =
    tvDist p.toMeasure q.toMeasure ^ 2 / 2 by ring]
  exact ofReal_tvDist_sq_div_two_le_klDiv p.toMeasure q.toMeasure

/-- **Pinsker's inequality** with a finite-sum divergence. -/
theorem two_mul_dist_sq_le_sum_mul_log_div {p q : PMF α} (h : p.support ⊆ q.support) :
    2 * dist p q ^ 2 ≤ ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  let : MeasurableSpace α := ⊤
  exact (ENNReal.ofReal_le_ofReal_iff (sum_mul_log_div_nonneg h)).mp
    (klDiv_toMeasure_eq_ofReal h ▸ ofReal_two_mul_dist_sq_le_klDiv p q)

/-- **Pinsker's inequality** in its usual form: statistical distance is at most
`sqrt (D(p ‖ q) / 2)`, the divergence in nats. -/
theorem dist_le_sqrt_toReal_klDiv_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt ((klDiv p.toMeasure q.toMeasure).toReal / 2) := by
  rw [toReal_klDiv_toMeasure h]
  exact Real.le_sqrt_of_sq_le (by linarith [two_mul_dist_sq_le_sum_mul_log_div h])

end Pinsker

/-! ### Change of measure -/

section ChangeOfMeasure

/-- Change-of-measure lower bound for finite distributions: if `Q.support ⊆ P.support` and
`Q(E) ≥ c` with `0 < c`, then `P(E) ≥ exp (-(KL(Q ‖ P) + log 2) / c)`. -/
theorem kl_change_of_measure_lower [Fintype α] (Q P : PMF α)
    (hsupp : Q.support ⊆ P.support) (E : Finset α) {c : ℝ} (hc : 0 < c)
    (hQE : c ≤ ∑ a ∈ E, (Q a).toReal) :
    Real.exp (-(∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) + Real.log 2) / c) ≤
      ∑ a ∈ E, (P a).toReal := by
  classical
  let _ : MeasurableSpace α := ⊤
  set pE := ∑ a ∈ E, (P a).toReal
  obtain ⟨a₀, ha₀E, ha₀Q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_le hQE).ne'
  have hpE_pos : 0 < pE := lt_of_lt_of_le
    (ENNReal.toReal_pos (hsupp (ENNReal.toReal_ne_zero.1 ha₀Q).1) (P.apply_ne_top a₀))
    (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) ha₀E)
  have hcomp := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E) fun a => (P a).toReal
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, sum_toReal] at hcomp
  have hcm := integral_le_toReal_klDiv_add_log_integral_exp (klDiv_toMeasure_ne_top_iff.2 hsupp)
    (Integrable.of_finite (μ := Q.toMeasure) (f := fun a => if a ∈ E then -Real.log pE else 0))
    Integrable.of_finite
  simp only [toReal_klDiv_toMeasure hsupp, PMF.integral_eq_sum, smul_eq_mul, mul_ite, mul_zero,
    apply_ite Real.exp, Real.exp_neg, Real.exp_log hpE_pos, Real.exp_zero, mul_one, Finset.sum_ite,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, Finset.sum_const_zero,
    add_zero, show (∑ a ∈ E, (P a).toReal) * pE⁻¹ = 1 from mul_inv_cancel₀ hpE_pos.ne'] at hcm
  set rem := ∑ a ∈ Finset.univ.filter (· ∉ E), (P a).toReal
  have hrem : 0 ≤ rem := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hlog2 : Real.log (1 + rem) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  rw [← Real.exp_log hpE_pos, Real.exp_le_exp, div_le_iff₀ hc]
  nlinarith [Real.log_nonpos hpE_pos.le (show pE ≤ 1 by linarith)]

end ChangeOfMeasure

end PMF

end Cslib.Probability
